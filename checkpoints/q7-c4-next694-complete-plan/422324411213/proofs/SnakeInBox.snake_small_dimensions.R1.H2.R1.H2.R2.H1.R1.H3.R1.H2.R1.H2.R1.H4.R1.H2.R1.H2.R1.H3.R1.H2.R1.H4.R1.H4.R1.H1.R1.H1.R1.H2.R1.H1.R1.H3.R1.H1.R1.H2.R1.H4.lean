import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2475392 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (node (lf 32438613270563) (lf 16912449626) (lf 32438613270563) (lf 32438613270563)) (lf 9371806279240076607646) (lf 68727060930637)) (node (node (lf 270353) (lf 3408255) (lf 270353) (lf 270353)) (lf 91880723694654925561987088) (lf 1044949476249731208) (lf 1657386792527724592)) (node (node (lf 1946378261) (lf 15704342535) (lf 1946378261) (lf 1946378261)) (lf 66524279136297) (lf 1080978823360118928) (lf 141304224751857)) (node (node (lf 11476983971) (lf 136350717116456) (lf 11476983971) (lf 11476983971)) (lf 35738221977629) (lf 7181459523) (lf 3227941))) (node (node (node (lf 73735) (lf 3391845) (lf 73735) (lf 73735)) (node (lf 3020251173) (lf 139654889193596) (lf 3020251173) (lf 3020251173)) (lf 141300197728441) (lf 1957999)) (node (node (lf 46731190509587) (lf 12080685108) (lf 46731190509587) (lf 46731190509587)) (lf 3691405331) (lf 7315497035) (lf 811059)) (node (node (lf 14832345237) (lf 12214255633) (lf 14832345237) (lf 14832345237)) (lf 101717107974313) (lf 991257) (lf 3326211)) (node (node (lf 810742502000967812) (lf 105565330604086) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115557138605) (lf 13208364209366475784230) (lf 3375413))) (node (node (node (lf 368657) (lf 3309935) (lf 368657) (lf 368657)) (lf 15906349229) (lf 4899512387) (lf 69826438291503)) (node (node (lf 10671562903) (lf 15704563818) (lf 10671562903) (lf 10671562903)) (lf 103366442524836) (lf 15906611405) (lf 1711436585126035516)) (node (node (lf 12819112095) (lf 16107044881) (lf 12819112095) (lf 12819112095)) (lf 136902151184553) (lf 8389369941) (lf 3326221)) (node (node (lf 100617059377319) (lf 131953878499386) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211743) (lf 1117024664621465768) (lf 3178813))) (node (node (node (lf 253969) (lf 3408249) (lf 253969) (lf 253969)) (lf 16040468655) (lf 127007486189767) (lf 140203773485231)) (node (node (lf 828750302635262088) (lf 12080021511) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579666835849238) (lf 13893198023) (lf 1720444884026638398)) (node (node (lf 87045020344130017658339344) (lf 126454038577176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104466222637226) (lf 17114587343) (lf 3277079)) (node (node (lf 10920724719606218145828) (lf 128656283091016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 140200686117051) (lf 130857723322538) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 10994520702001000833058) (lf 136354877866086) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738356162593) (lf 110016824881924623630434348)) (node (node (lf 1319057) (lf 3539327) (lf 1319057) (lf 1319057)) (lf 132504104607919) (lf 58829040083011) (lf 141303419363505)) (node (node (lf 6241394717) (lf 16643981319) (lf 6241394717) (lf 6241394717)) (lf 66524816023605) (lf 1827015) (lf 1157564759124410608)) (node (node (lf 2751766563) (lf 102266661453876) (lf 2751766563) (lf 2751766563)) (lf 68723570810909) (lf 195720318304324) (lf 3408169))) (node (node (node (lf 1122439) (lf 3539301) (lf 1122439) (lf 1122439)) (lf 4094042157) (lf 7121298999747529801888) (lf 62129856929839)) (node (node (lf 46732801187861) (lf 12483338298) (lf 46732801187861) (lf 46732801187861)) (lf 31339638579221) (lf 7315497029) (lf 141303956185273)) (node (node (lf 2214846487) (lf 12885426193) (lf 2214846487) (lf 2214846487)) (lf 106115288719513) (lf 1558296054712582170) (lf 3482023)) (node (node (lf 56627600613411) (lf 126456051843126) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472861) (lf 1071984270166769830) (lf 3506485))) (node (node (node (lf 630829) (lf 3441009) (lf 630829) (lf 630829)) (lf 3288719399) (lf 5704851525) (lf 140203907735787)) (node (node (lf 1253401) (lf 16644087928) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 6376005711) (lf 140754468831452)) (node (node (lf 14966579355) (lf 16912449553) (lf 14966579355) (lf 14966579355)) (lf 9150449853405433495704) (lf 68725718556701) (lf 3260687)) (node (node (lf 127005338427555) (lf 109964048269376) (lf 127005338427555) (lf 127005338427555)) (lf 34638576148527) (lf 61030211084387) (lf 3326271))) (node (node (node (lf 1302673) (lf 3539321) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 1646665) (lf 9372026984762365821102)) (node (node (lf 50029725442067) (lf 12482723847) (lf 50029725442067) (lf 50029725442067)) (lf 101167352037526) (lf 16040714439) (lf 140203773386943)) (node (node (lf 864779649745649808) (lf 138548666662936) (lf 864779649745649808) (lf 864779649745649808)) (lf 104466155389082) (lf 778321) (lf 3277083)) (node (node (lf 10920724719606218129416) (lf 139651399532616) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200686117039) (lf 1941613) (lf 3342663)))) (node (node (node (node (lf 73733) (lf 3318163) (lf 73733) (lf 73733)) (node (lf 102816082649251) (lf 136355146301546) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238511067168) (lf 139104127639757)) (node (node (lf 1812111379) (lf 1106053) (lf 1812111379) (lf 1812111379)) (lf 8855234388183685070992) (lf 58829979607107) (lf 141303419347121)) (node (node (lf 10805813403) (lf 17046683655) (lf 10805813403) (lf 10805813403)) (lf 35737953443865) (lf 14899789974) (lf 1157563659344281792)) (node (node (lf 3020234789) (lf 12080332852) (lf 3020234789) (lf 3020234789)) (lf 106115557187757) (lf 1892455) (lf 3162411))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (lf 11879686315) (lf 9445602264933327044768) (lf 69826572574799)) (node (node (lf 85772108734596) (lf 13422862408) (lf 85772108734596) (lf 85772108734596)) (lf 33538930286629) (lf 13758980293) (lf 16712007864)) (node (node (lf 4228112411) (lf 688145) (lf 4228112411) (lf 4228112411)) (lf 136901614297241) (lf 6241869901) (lf 3178761)) (node (node (lf 56628003266595) (lf 138550679928886) (lf 56628003266595) (lf 56628003266595)) (lf 9298023808194401632412) (lf 132506789404841) (lf 3424567))) (node (node (node (lf 1679505) (lf 3359091) (lf 1679505) (lf 1679505)) (lf 4228243499) (lf 13691822212) (lf 132507192058063)) (node (node (lf 84122774184073) (lf 17046741118) (lf 84122774184073) (lf 84122774184073)) (lf 31339772698647) (lf 7449731147) (lf 139104060407996)) (node (node (lf 8191210140627843104918) (lf 92369177608216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064487963) (lf 1826911) (lf 3424531)) (node (node (lf 8486285992611741450374) (lf 128655746220096) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69823216705567) (lf 61030076604459) (lf 3440961))) (node (node (node (lf 1433735) (lf 3391869) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 44535120437257) (lf 62129856946225)) (node (node (lf 50031738707987) (lf 13422362631) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558581) (lf 7583965263) (lf 1153061708313116862)) (node (node (lf 3422855203) (lf 102265856147496) (lf 3422855203) (lf 3422855203)) (lf 35738222026781) (lf 663585) (lf 3522845)) (node (node (lf 128104447402121) (lf 16107044948) (lf 128104447402121) (lf 128104447402121)) (lf 140200551866551) (lf 8389501035) (lf 3293515)))) (node (node (node (node (lf 1122437) (lf 3490145) (lf 1122437) (lf 1122437)) (node (lf 837765199746654370) (lf 138554572243056) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744829) (lf 1135039063399416012)) (node (node (lf 3422773267) (lf 10201636888) (lf 3422773267) (lf 3422773267)) (lf 3557187619) (lf 13826097355) (lf 8892402629997261095088)) (node (node (lf 10805813397) (lf 11274616849) (lf 10805813397) (lf 10805813397)) (lf 94300641436780481776877592) (lf 8120868937) (lf 3219847)) (node (node (lf 99517145063587) (lf 136351522422836) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 1612349146651181094) (lf 3178801))) (node (node (node (lf 6198790635083801870468) (lf 3441003) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 5033746499) (lf 61030076833839)) (node (node (lf 30238650327059) (lf 1089626) (lf 30238650327059) (lf 30238650327059)) (lf 11363446580124630417428) (lf 14832771277) (lf 208915598770268)) (node (node (lf 6375858207) (lf 15435874321) (lf 6375858207) (lf 6375858207)) (lf 101716973658265) (lf 68725718605909) (lf 3195149)) (node (node (lf 88859811120685952352403462) (lf 12482936890) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738356244527) (lf 136905372803273) (lf 3359035))) (node (node (node (lf 1417373) (lf 3506547) (lf 1417373) (lf 1417373)) (lf 7449600047) (lf 56630151028807) (lf 140203773485287)) (node (node (lf 720660063086346376) (lf 10200743943) (lf 720660063086346376) (lf 720660063086346376)) (lf 93694038668630720082395158) (lf 14027448523) (lf 210015244632126)) (node (node (lf 4362346527) (lf 105563317338136) (lf 4362346527) (lf 4362346527)) (lf 11584834534455803985946) (lf 8523604047) (lf 3227925)) (node (node (lf 1384489) (lf 139650862661696) (lf 1384489) (lf 1384489)) (lf 96114251527134608856825886) (lf 13355938164155175485482) (lf 3178821))) (node (node (node (lf 1695919) (lf 3506557) (lf 1695919) (lf 1695919)) (lf 35737416605737) (lf 1044949476249747652) (lf 1657386792662171696)) (node (node (lf 102815008792731) (lf 737287) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558569) (lf 114912858317001) (lf 141304359002305)) (node (node (lf 6644129827) (lf 11275026472) (lf 6644129827) (lf 6644129827)) (lf 68723570860085) (lf 811075) (lf 3457315)) (node (node (lf 8560118005452542083208) (lf 15435874394) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551833759) (lf 68726792478765) (lf 3457357))))) (node (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 58827831877675) (lf 17046683738) (lf 58827831877675) (lf 58827831877675)) (lf 1581121) (lf 68727060930605)) (node (node (lf 401425) (lf 3441023) (lf 401425) (lf 401425)) (lf 91882494582086001678942224) (lf 1663051) (lf 132507192107241)) (node (node (lf 4093878299) (lf 15704580202) (lf 4093878299) (lf 4093878299)) (lf 66524279136281) (lf 6241820741) (lf 141304224751809)) (node (node (lf 93469629776035) (lf 138549740404776) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311925) (lf 7181459491) (lf 3309861))) (node (node (node (lf 188423) (lf 3424613) (lf 188423) (lf 188423)) (lf 4094009387) (lf 106115557105825) (lf 62129856929895)) (node (node (lf 46732801122323) (lf 12214255621) (lf 46732801122323) (lf 46732801122323)) (lf 3959840803) (lf 5436448837) (lf 24831082546)) (node (node (lf 14832607389) (lf 12215001142) (lf 14832607389) (lf 14832607389)) (lf 101717107974297) (lf 1558297154291458122) (lf 3350935)) (node (node (lf 810742502202318980) (lf 109963377180726) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115557138589) (lf 130857454854342) (lf 3391797))) (node (node (node (lf 630801) (lf 3342703) (lf 630801) (lf 630801)) (lf 8707709976289488486564) (lf 5167947843) (lf 110620845065368920025317422)) (node (node (lf 12282175639) (lf 16107044869) (lf 12282175639) (lf 12282175639)) (lf 103366442524820) (lf 1695823) (lf 1711436585126035516)) (node (node (lf 14966595743) (lf 16107315312) (lf 14966595743) (lf 14966595743)) (lf 136902151184537) (lf 6241820701) (lf 3162383)) (node (node (lf 127005338443943) (lf 136351925076026) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956087) (lf 1080992019110232232) (lf 3277117))) (node (node (node (lf 385041) (lf 3424633) (lf 385041) (lf 385041)) (lf 11745452199) (lf 15503794375) (lf 140203773452495)) (node (node (lf 1269787) (lf 12080701492) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 14966972619) (lf 141304358887647)) (node (node (lf 106113677910169) (lf 128653061865496) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637210) (lf 17114587295) (lf 3424537)) (node (node (lf 10920688686960707141640) (lf 131954818023496) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691372719) (lf 1071986469458493610) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 10994736874783114616866) (lf 138553901154406) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238779568176) (lf 139104396091627)) (node (node (lf 1450129) (lf 57349) (lf 1450129) (lf 1450129)) (lf 106114751766697) (lf 58829979623499) (lf 141303419347177)) (node (node (lf 4093878293) (lf 16644104312) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 1826967) (lf 1157564759124410560)) (node (node (lf 3020202019) (lf 105565196386356) (lf 3020202019) (lf 3020202019)) (lf 95507501207548606221221916) (lf 195720318304292) (lf 3424553))) (node (node (node (lf 1237127) (lf 3359079) (lf 1237127) (lf 1237127)) (lf 7315267629) (lf 9445602264933595545776) (lf 69826572574823)) (node (node (lf 83417800140907063963435012) (lf 12885426181) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661834789) (lf 7315628109) (lf 17181909224)) (node (node (lf 4228128799) (lf 12886089792) (lf 4228128799) (lf 4228128799)) (lf 136902151184567) (lf 1558297154224209946) (lf 3514795)) (node (node (lf 30239724216359) (lf 128655075131446) (lf 30239724216359) (lf 30239724216359)) (lf 139100905971885) (lf 130857387475110) (lf 3522869))) (node (node (node (lf 9887797121271134814212) (lf 3457393) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228259887) (lf 5704884293) (lf 132507192090831)) (node (node (lf 2214797335) (lf 16912449541) (lf 2214797335) (lf 2214797335)) (lf 1499191) (lf 7449747535) (lf 140754468831420)) (node (node (lf 12819095703) (lf 16912621692) (lf 12819095703) (lf 12819095703)) (lf 9150449853405299277976) (lf 16913244364) (lf 3293455)) (node (node (lf 127005875298467) (lf 12885590080) (lf 127005875298467) (lf 127005875298467)) (lf 34638576148511) (lf 59930565173323) (lf 3350935))) (node (node (node (lf 1433745) (lf 3187075) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 44535120453701) (lf 9372026984762097385646)) (node (node (lf 50031738724379) (lf 12483354682) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 16040845519) (lf 140754603065566)) (node (node (lf 1335331) (lf 139648178307096) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 778273) (lf 3375389)) (node (node (lf 101716168335525) (lf 737364) (lf 101716168335525) (lf 101716168335525)) (lf 140200686117023) (lf 7584194667) (lf 3162443)))) (node (node (node (node (lf 172037) (lf 3375457) (lf 172037) (lf 172037)) (node (lf 129204361715875) (lf 138554169589866) (lf 129204361715875) (lf 129204361715875)) (lf 11806208974138999439392) (lf 139104127639725)) (node (node (lf 3422724115) (lf 1187845) (lf 3422724115) (lf 3422724115)) (lf 8855301943827497320592) (lf 12175256455500821782594) (lf 141303419314353)) (node (node (lf 10537361557) (lf 17046757502) (lf 10537361557) (lf 10537361557)) (lf 66524816023593) (lf 696393) (lf 3162371)) (node (node (lf 3557105701) (lf 126455917625396) (lf 3557105701) (lf 3557105701)) (lf 106115557187741) (lf 61029808365607) (lf 3195179))) (node (node (node (lf 40134926082057) (lf 3539303) (lf 40134926082057) (lf 40134926082057)) (lf 11611234469) (lf 9445602263833815416992) (lf 69826572574767)) (node (node (lf 98966516703364) (lf 688133) (lf 98966516703364) (lf 98966516703364)) (lf 31339638464533) (lf 14832738507) (lf 140754200363192)) (node (node (lf 6375596059) (lf 1187924) (lf 6375596059) (lf 6375596059)) (lf 106115288703145) (lf 8389369947) (lf 3211529)) (node (node (lf 56628540137507) (lf 139650191573046) (lf 56628540137507) (lf 56628540137507)) (lf 9298023808193998979228) (lf 136904835915977) (lf 3473719))) (node (node (node (lf 1286277) (lf 3391859) (lf 1286277) (lf 1286277)) (lf 7449468971) (lf 112163609419908) (lf 132507192058031)) (node (node (lf 101715094462601) (lf 139271) (lf 101715094462601) (lf 101715094462601)) (lf 34638307680295) (lf 6375989319) (lf 2089087)) (node (node (lf 1318945) (lf 98966247473176) (lf 1318945) (lf 1318945)) (lf 34638576115739) (lf 6376087631) (lf 3522835)) (node (node (lf 8486322021408760414342) (lf 131954281152576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 69823216672815) (lf 13355938164705535475786) (lf 3473729))) (node (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (lf 35737416622121) (lf 128106595147973) (lf 62129856716849)) (node (node (lf 10404224882845128286226) (lf 13422878792) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813353) (lf 7583965261) (lf 140203706269886)) (node (node (lf 2886000675) (lf 105564391079976) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 1585318752055590944) (lf 3490079)) (node (node (lf 6789194545579406164104) (lf 16643981396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551866543) (lf 7315742797) (lf 3342667)))) (node (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 1053937981860438178) (lf 139654083887216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197744825) (lf 1135039063399415980)) (node (node (lf 10109040946669330530323) (lf 11274616837) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 3557187603) (lf 1679437) (lf 9445818464107209818288)) (node (node (lf 12684894365) (lf 11275477032) (lf 12684894365) (lf 12684894365)) (lf 94300641405253634983526424) (lf 5704851481) (lf 3227907)) (node (node (lf 99517413499043) (lf 138550545711156) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021045) (lf 13208364209366475784230) (lf 3211569))) (node (node (node (lf 7379382255801213173892) (lf 3457387) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906250925) (lf 6644392003) (lf 69826438324303)) (node (node (lf 10256524826167014998022) (lf 15435874309) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11363464594523139899412) (lf 15906513101) (lf 208915598770236)) (node (node (lf 86441664369572614550798358) (lf 15436226662) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614280873) (lf 68725718605901) (lf 3244301)) (node (node (lf 96218610196643) (lf 12482986042) (lf 96218610196643) (lf 96218610196643)) (lf 35738356244511) (lf 136905372803241) (lf 3391803))) (node (node (node (lf 1679517) (lf 3539315) (lf 1679517) (lf 1679517)) (lf 11879702699) (lf 56630151012419) (lf 131407411994831)) (node (node (lf 828750302635278484) (lf 10201653272) (lf 828750302635278484) (lf 828750302635278484)) (lf 11437260579666835947558) (lf 14027448519) (lf 210015244501054)) (node (node (lf 35736342732825) (lf 109961363914776) (lf 35736342732825) (lf 35736342732825)) (lf 11584825526706189451290) (lf 8523603999) (lf 3162391)) (node (node (lf 26940786663461) (lf 13422461000) (lf 26940786663461) (lf 26940786663461)) (lf 106115691405495) (lf 131407546245323) (lf 3195205))) (node (node (node (lf 927837191354318982) (lf 3539325) (lf 927837191354318982) (lf 927837191354318982)) (lf 62125695672361) (lf 936859236700815496) (lf 13577312605488510795824)) (node (node (lf 10604478619) (lf 1106010) (lf 10604478619) (lf 10604478619)) (lf 35737953558553) (lf 132505178595529) (lf 141304358969585)) (node (node (lf 87650737709102135901454371) (lf 126455112319016) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860077) (lf 811043) (lf 3522851)) (node (node (lf 8560118009301034123400) (lf 15704342618) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7084410014100092207262) (lf 8389533805) (lf 3178833))))) (node (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (node (lf 58827831894059) (lf 128658296356966) (lf 58827831894059) (lf 58827831894059)) (lf 35738356260913) (lf 8389501005)) (node (node (lf 663569) (lf 3473791) (lf 663569) (lf 663569)) (lf 91882494649641645491191824) (lf 50033081294923) (lf 132507192107185)) (node (node (lf 6241361947) (lf 16107044871) (lf 6241361947) (lf 6241361947)) (lf 35737953542185) (lf 5704818709) (lf 141304224686273)) (node (node (lf 1351717) (lf 139649252048936) (lf 1351717) (lf 1351717)) (lf 68723839311901) (lf 6644342821) (lf 3227943))) (node (node (node (lf 319495) (lf 3457381) (lf 319495) (lf 319495)) (lf 7315234859) (lf 141300197728417) (lf 69826572574827)) (node (node (lf 29139004497941) (lf 12214902838) (lf 29139004497941) (lf 29139004497941)) (lf 3959840787) (lf 6241787981) (lf 2039929)) (node (node (lf 1302559) (lf 12482723857) (lf 1302559) (lf 1302559)) (lf 136901614297269) (lf 12765570287955624935450) (lf 3416479)) (node (node (lf 1368103) (lf 12214501430) (lf 1368103) (lf 1368103)) (lf 139101174472885) (lf 130857454854310) (lf 3424565))) (node (node (node (lf 368645) (lf 3375473) (lf 368645) (lf 368645)) (lf 1433647) (lf 5704818755) (lf 110621361578709332567638062)) (node (node (lf 12282224791) (lf 16107217008) (lf 12282224791) (lf 12282224791)) (lf 101167217803412) (lf 5436465227) (lf 141304224653533)) (node (node (lf 10671579287) (lf 16643981329) (lf 10671579287) (lf 10671579287)) (lf 136901614182553) (lf 8389369933) (lf 3211535)) (node (node (lf 127005875314855) (lf 138550948364346) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956079) (lf 1117020816129196200) (lf 3309885))) (node (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (lf 12819226795) (lf 15503843527) (lf 140203773452463)) (node (node (lf 50029859676187) (lf 12214255623) (lf 50029859676187) (lf 50029859676187)) (lf 104465954168998) (lf 16040714443) (lf 141304358887615)) (node (node (lf 106113677893785) (lf 131951596797976) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 139652943691934) (lf 3195163)) (node (node (lf 10920724715757726105608) (lf 136352864600136) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691372703) (lf 129758144315562) (lf 3211591)))) (node (node (node (node (lf 10872733828) (lf 3440987) (lf 10872733828) (lf 10872733828)) (node (lf 102815948431523) (lf 139653412798566) (lf 102815948431523) (lf 102815948431523)) (lf 11806208975238779568160) (lf 132507057873101)) (node (node (lf 1712273) (lf 1105925) (lf 1712273) (lf 1712273)) (lf 132504104607913) (lf 58829174300739) (lf 132507057856721)) (node (node (lf 6241624093) (lf 16912449543) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 1630359) (lf 1157564759124345024)) (node (node (lf 3557072931) (lf 109963242962996) (lf 3557072931) (lf 3557072931)) (lf 95509714830349899919622172) (lf 195719646969892) (lf 3457321))) (node (node (node (lf 1368199) (lf 3408231) (lf 1368199) (lf 1368199)) (lf 4094009381) (lf 9445602264933595545760) (lf 62129856897103)) (node (node (lf 83418980732527781374738436) (lf 12885991488) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538661834773) (lf 100344827939109294114947140) (lf 140754200363192)) (node (node (lf 6375612447) (lf 13422362641) (lf 6375612447) (lf 6375612447)) (lf 101717107875993) (lf 1810525) (lf 3547567)) (node (node (lf 56628003282983) (lf 131953610063926) (lf 56628003282983) (lf 56628003282983)) (lf 139100905971869) (lf 136905372803303) (lf 3359031))) (node (node (node (lf 1286289) (lf 3482023) (lf 1286289) (lf 1286289)) (lf 7449485359) (lf 97926090784102505085681668) (lf 132507192090799)) (node (node (lf 84626873552489231146975240) (lf 16912523388) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 34638441930791) (lf 5302214727) (lf 140754468700348)) (node (node (lf 14966579351) (lf 17046683665) (lf 14966579351) (lf 14966579351)) (lf 1531963) (lf 14832730268) (lf 3326223)) (node (node (lf 127005875364007) (lf 12885639232) (lf 127005875364007) (lf 127005875364007)) (lf 69823216705591) (lf 61030076801099) (lf 3375425))) (node (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 40136939708425) (lf 1974385)) (node (node (lf 50029859659795) (lf 12885426183) (lf 50029859659795) (lf 50029859659795)) (lf 104465886920854) (lf 8781650092566125297862) (lf 140754603065534)) (node (node (lf 2617548835) (lf 98967321215016) (lf 2617548835) (lf 2617548835)) (lf 35738222026805) (lf 6376005665) (lf 3391773)) (node (node (lf 101716705222823) (lf 15435874388) (lf 101716705222823) (lf 101716705222823)) (lf 105015911309487) (lf 68727060930667) (lf 3195211)))) (node (node (node (node (lf 303109) (lf 3408225) (lf 303109) (lf 303109)) (node (lf 129205167055019) (lf 139653681234026) (lf 129205167055019) (lf 129205167055019)) (lf 106115691421881) (lf 139104396091597)) (node (node (lf 1812127763) (lf 1187973) (lf 1812127763) (lf 1812127763)) (lf 3691421747) (lf 12175328513094859710530) (lf 9445818464107210014928)) (node (node (lf 12684861595) (lf 10200743953) (lf 12684861595) (lf 12684861595)) (lf 66524816023577) (lf 991317) (lf 3187075)) (node (node (lf 3557138469) (lf 128654940913716) (lf 3557138469) (lf 3557138469)) (lf 139101174472891) (lf 61029808136231) (lf 3244331))) (node (node (node (lf 79791760533807327459983364) (lf 3359083) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992683) (lf 4765294659) (lf 69826438324327)) (node (node (lf 1237015) (lf 1089620) (lf 1237015) (lf 1237015)) (lf 11363464596172608782372) (lf 15906480331) (lf 140754200363192)) (node (node (lf 4228112407) (lf 737297) (lf 4228112407) (lf 4228112407)) (lf 106115288703129) (lf 6241869853) (lf 3227913)) (node (node (lf 56628540203047) (lf 105565599039546) (lf 56628540203047) (lf 56628540203047)) (lf 1564735) (lf 136904835915945) (lf 3522871))) (node (node (node (lf 1417349) (lf 3424627) (lf 1417349) (lf 1417349)) (lf 4228243495) (lf 1630279) (lf 140203907735759)) (node (node (lf 88520954912905) (lf 1187847) (lf 88520954912905) (lf 88520954912905)) (lf 30239992635415) (lf 7449731143) (lf 69826438225983)) (node (node (lf 35736342749213) (lf 100065759117336) (lf 35736342749213) (lf 35736342749213)) (lf 11584834534455804051498) (lf 8523604059) (lf 3178773)) (node (node (lf 8486322024707362447494) (lf 136352327729216) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 69823216672799) (lf 13355938164705535475754) (lf 3522881))) (node (node (node (lf 1433759) (lf 3441021) (lf 1433759) (lf 1433759)) (lf 62125695688745) (lf 128106595147913) (lf 62129722499121)) (node (node (lf 10404368998033204142098) (lf 688135) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813337) (lf 7583965257) (lf 141304359002361)) (node (node (lf 3422871587) (lf 109962437656616) (lf 3422871587) (lf 3422871587)) (lf 33539064504365) (lf 843875) (lf 3211553)) (node (node (lf 8560118009301034123428) (lf 16912449620) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200551866527) (lf 7315742765) (lf 3391821)))) (node (node (node (node (lf 1351813) (lf 3539297) (lf 1351813) (lf 1351813)) (node (lf 1053944579064430763) (lf 138555109113976) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 141300197744817) (lf 1080994218401956012)) (node (node (lf 1220629) (lf 11275378728) (lf 1220629) (lf 1220629)) (lf 3959873587) (lf 5436448843) (lf 9445818464106941382832)) (node (node (lf 14832378013) (lf 12080021521) (lf 14832378013) (lf 14832378013)) (lf 94300641436780481776779288) (lf 991305) (lf 3260675)) (node (node (lf 99517413531813) (lf 139650057355316) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021037) (lf 1612345298024710182) (lf 3244337))) (node (node (node (lf 7379454313395251101828) (lf 3342701) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992677) (lf 1613893) (lf 69826438324271)) (node (node (lf 10256632912558071889926) (lf 15436128358) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 11363464596172608667668) (lf 14832738501) (lf 208915598639164)) (node (node (lf 10805829787) (lf 15704342545) (lf 10805829787) (lf 10805829787)) (lf 136901614280857) (lf 68725718605853) (lf 3260685)) (node (node (lf 100616656707747) (lf 126456320278586) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956091) (lf 132506789159081) (lf 3440955))) (node (node (node (lf 1679533) (lf 3252619) (lf 1679533) (lf 1679533)) (lf 11879702695) (lf 12027628456416746422278) (lf 131407411994799)) (node (node (lf 828746454143238280) (lf 11274616839) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437260579666835947542) (lf 14966989007) (lf 1720444884026638398)) (node (node (lf 4362346525) (lf 10201235480) (lf 4362346525) (lf 4362346525)) (lf 11584834533905444192282) (lf 69825364451407) (lf 3211543)) (node (node (lf 31338833174565) (lf 13422510152) (lf 31338833174565) (lf 31338833174565)) (lf 106115691405487) (lf 130307900137643) (lf 3227973))) (node (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (lf 62126769446957) (lf 1044945627757707400) (lf 13577312605488510795824)) (node (node (lf 12483526811) (lf 15435874311) (lf 12483526811) (lf 12483526811)) (lf 66524816023607) (lf 132505178579145) (lf 141304358969537)) (node (node (lf 11208532131) (lf 128654135607336) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 7181492323) (lf 3178789)) (node (node (lf 8560118009301034107016) (lf 16107044954) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588751483038) (lf 7584194637) (lf 3211601))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490133) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831861283) (lf 131956831289446) (lf 58827831861283) (lf 58827831861283)) (lf 35738356228145) (lf 8389500973)) (node (node (lf 1187977) (lf 3506559) (lf 1187977) (lf 1187977)) (lf 106114751783081) (lf 50032947060803) (lf 141303419363561)) (node (node (lf 4093911069) (lf 16107233392) (lf 4093911069) (lf 4093911069)) (lf 35737953542169) (lf 1531274456545656852) (lf 141303956250817)) (node (node (lf 29139809902627) (lf 100067638165556) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810925) (lf 7315431461) (lf 3375401))) (node (node (node (lf 581639) (lf 3506533) (lf 581639) (lf 581639)) (lf 3288703013) (lf 141300197630113) (lf 62129856929871)) (node (node (lf 46732801155093) (lf 12482723845) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 6241755205) (lf 25233924152)) (node (node (lf 2214846491) (lf 12483436602) (lf 2214846491) (lf 2214846491)) (lf 106115288719529) (lf 1558297154291458074) (lf 3449251)) (node (node (lf 30239321546787) (lf 12214550582) (lf 30239321546787) (lf 30239321546787)) (lf 139101174472877) (lf 127558852591782) (lf 3473717))) (node (node (node (lf 368669) (lf 3408241) (lf 368669) (lf 368669)) (lf 3288719403) (lf 5167980613) (lf 132507192090855)) (node (node (lf 819742003801809030) (lf 16643981317) (lf 819742003801809030) (lf 819742003801809030)) (lf 103366241058964) (lf 5436465223) (lf 139104127525053)) (node (node (lf 12819095707) (lf 16644186232) (lf 12819095707) (lf 12819095707)) (lf 7084382990303170461848) (lf 8389369885) (lf 3244303)) (node (node (lf 100617059360931) (lf 139650460008506) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956063) (lf 1925227) (lf 3277119))) (node (node (node (lf 9961593105864873607174) (lf 3473785) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 1035941177416278150) (lf 8855513644349823500462)) (node (node (lf 32437539397651) (lf 12214919222) (lf 32437539397651) (lf 32437539397651)) (lf 104465954168982) (lf 14966972615) (lf 141304358756543)) (node (node (lf 725166411895472272) (lf 136349643374616) (lf 725166411895472272) (lf 725166411895472272)) (lf 103366643761306) (lf 6376104017) (lf 3244315)) (node (node (lf 10920724719606218145800) (lf 138551887888456) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 140200686117047) (lf 130857655943338) (lf 3227975)))) (node (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 131957099724906) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779502624) (lf 132507057873069)) (node (node (lf 1543675923) (lf 1089543) (lf 1543675923) (lf 1543675923)) (lf 7084346957107568115856) (lf 58829979639883) (lf 141303419347153)) (node (node (lf 85837127663781805736280084) (lf 16912539772) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279119897) (lf 14966907031) (lf 1157564758855909568)) (node (node (lf 29140078370853) (lf 12080283700) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 195720318058532) (lf 3522857))) (node (node (node (lf 1630343) (lf 3424615) (lf 1630343) (lf 1630343)) (lf 7315365933) (lf 9445602264933595480224) (lf 62129856897071)) (node (node (lf 99516339658901) (lf 13422362629) (lf 99516339658901) (lf 99516339658901)) (lf 29140480991253) (lf 14027432139) (lf 17181909176)) (node (node (lf 2080595991) (lf 13422960712) (lf 2080595991) (lf 2080595991)) (lf 136901614297257) (lf 6241869909) (lf 3383707)) (node (node (lf 56628540153895) (lf 136351656640566) (lf 56628540153895) (lf 56628540153895)) (lf 7084401006900703232156) (lf 132506789404873) (lf 3408183))) (node (node (node (lf 1417361) (lf 3539313) (lf 1417361) (lf 1417361)) (lf 3154468903) (lf 13423386756) (lf 140203907735783)) (node (node (lf 88520954929301) (lf 17046683653) (lf 88520954929301) (lf 88520954929301)) (lf 34638441930775) (lf 6375989323) (lf 1153060608667254972)) (node (node (lf 14966841503) (lf 17046839422) (lf 14966841503) (lf 14966841503)) (lf 34638710399003) (lf 16913244316) (lf 3391763)) (node (node (lf 6715398561535624495238) (lf 126456722931776) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 69823216705583) (lf 61030076801067) (lf 3408193))) (node (node (node (lf 1302663) (lf 3375485) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 5436416071) (lf 62129856946257)) (node (node (lf 50031738740763) (lf 12886007872) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 1712209) (lf 140754602934462)) (node (node (lf 2885984291) (lf 100066832859176) (lf 2885984291) (lf 2885984291)) (lf 35738222026797) (lf 761937) (lf 3490077)) (node (node (lf 101716168335497) (lf 15704342612) (lf 101716168335497) (lf 101716168335497)) (lf 105015911309471) (lf 62129722712109) (lf 3244363)))) (node (node (node (node (lf 565253) (lf 3473761) (lf 565253) (lf 565253)) (node (lf 129205167022243) (lf 136355548954736) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421873) (lf 139104396091565)) (node (node (lf 3422740499) (lf 10200743941) (lf 3422740499) (lf 3422740499)) (lf 3959857203) (lf 129206509478091) (lf 9445818464107210014896)) (node (node (lf 14832345243) (lf 10201735192) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 696345) (lf 3195139)) (node (node (lf 88253503491431971867082756) (lf 131953475846196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 1612349146651181126) (lf 3309867))) (node (node (node (lf 110512261243017) (lf 3391851) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 5033730115) (lf 61030076833871)) (node (node (lf 30238650343447) (lf 737285) (lf 30238650343447) (lf 30238650343447)) (lf 11363464596172608782356) (lf 14027432133) (lf 2072701)) (node (node (lf 6375596055) (lf 1187930) (lf 6375596055) (lf 6375596055)) (lf 136902151184565) (lf 51133398294605) (lf 3178765)) (node (node (lf 88859811084653856798556166) (lf 109963645616186) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356244535) (lf 128108608430249) (lf 3178809))) (node (node (node (lf 1679493) (lf 3473779) (lf 1679493) (lf 1679493)) (lf 7449468967) (lf 56629748359235) (lf 140203907735727)) (node (node (lf 101715094446217) (lf 1187975) (lf 101715094446217) (lf 101715094446217)) (lf 34638307581975) (lf 7449862223) (lf 210015244632158)) (node (node (lf 2214846489) (lf 102264782405656) (lf 2214846489) (lf 2214846489)) (lf 11584834534455804051482) (lf 6376087583) (lf 3195157)) (node (node (lf 8486322024707295297670) (lf 138551351017536) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96114251527134608856891438) (lf 13355929156955920744490) (lf 3547567))) (node (node (node (lf 1695903) (lf 3473789) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 128107132035269) (lf 1657386792662171728)) (node (node (lf 10404369013426501148690) (lf 1106004) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 66524279136309) (lf 101553901283135817486237712) (lf 141304359002353)) (node (node (lf 6644097059) (lf 11274977320) (lf 6644097059) (lf 6644097059)) (lf 33539064504349) (lf 876643) (lf 3277089)) (node (node (lf 8560081976655523119240) (lf 17046683732) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551833775) (lf 68726792478797) (lf 3440973)))) (node (node (node (node (lf 1613957) (lf 3375461) (lf 1613957) (lf 1613957)) (node (lf 3288703019) (lf 139654620758136) (lf 3288703019) (lf 3288703019)) (lf 141300197744801) (lf 1135039063399170220)) (node (node (lf 29138736029715) (lf 12080021509) (lf 29138736029715) (lf 29138736029715)) (lf 3691405347) (lf 5167996997) (lf 9445818463007429755056)) (node (node (lf 12684861589) (lf 12080783412) (lf 12684861589) (lf 12684861589)) (lf 106115288719541) (lf 598041) (lf 3293443)) (node (node (lf 774711505958748292) (lf 102266795671606) (lf 774711505958748292) (lf 774711505958748292)) (lf 139100906021021) (lf 1612349146650951718) (lf 3309873))) (node (node (node (lf 237585) (lf 3285391) (lf 237585) (lf 237585)) (lf 15906218149) (lf 42336097181763) (lf 69826438291535)) (node (node (lf 100615985504407) (lf 15704342533) (lf 100615985504407) (lf 100615985504407)) (lf 103915996881045) (lf 15906480325) (lf 1711436585126035516)) (node (node (lf 10805829783) (lf 15704662122) (lf 10805829783) (lf 10805829783)) (lf 106115288604825) (lf 6241820749) (lf 3293453)) (node (node (lf 127004935774371) (lf 128655343566906) (lf 127004935774371) (lf 127004935774371)) (lf 35738356211759) (lf 136904835670185) (lf 3522875))) (node (node (node (lf 918828892453732484) (lf 3375481) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819243183) (lf 13893181639) (lf 140203773485263)) (node (node (lf 828750302635278472) (lf 11275395112) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437233557518980268054) (lf 16040730831) (lf 1720444884026638398)) (node (node (lf 4362346521) (lf 10201284632) (lf 4362346521) (lf 4362346521)) (lf 105016045559979) (lf 69825364451359) (lf 3227927)) (node (node (lf 26940786647049) (lf 126457259802696) (lf 26940786647049) (lf 26940786647049)) (lf 106115691405471) (lf 130857723322570) (lf 3293509))) (node (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (lf 62126769446953) (lf 1044949476249747592) (lf 1657386792661942320)) (node (node (lf 1286173) (lf 15436144742) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 941365585509941392) (lf 141304358904001)) (node (node (lf 11476967587) (lf 131952670539816) (lf 11476967587) (lf 11476967587)) (lf 35738221977645) (lf 6913024035) (lf 3195173)) (node (node (lf 1400875) (lf 16643981402) (lf 1400875) (lf 1400875)) (lf 9371810785588483047582) (lf 7584194605) (lf 3342673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x288e17b82fd1315 0x288c4d08309130d 0x289e17782c1144b 0x2684514c31312dd) (w 0x28b618489a09457 0x217a517c1bf0b4d 0x1a8c353885110fe 0x1c9c43a4a3185fa)) (q (w 0x19a51ac6b91467 0x21b43a24a378e8a 0x28e600380670e2e 0x1aea51dc1b3036a) (w 0x28fe2fd8a3d8706 0xd8a520c3cd0db1 0x184402f4a43871e 0x21fc3d64a458c26))) (q (q (w 0xb6c524c85f148f 0x1c4c43587369497 0x293e0038a4d8096 0x28c389c713000d) (w 0x188c2cc4a518e2a 0x12c38c873894a7 0x17a52bc74514ab 0x17842f38241096a)) (q (w 0x296e1cf8a4494b3 0x293600381951499 0x209252ec1af05b5 0x29862c48a5f8e52) (w 0x298e1fa85630de5 0x1ecc532c84d1061 0x29a6439886094cf 0x1bdc3754a6b9042)))) (q (q (q (w 0xfcc03d4a6d8caa 0x12d43644a6f87ea 0x29ce43f878694e3 0x176253ac1e11056) (w 0x1bec3754a778aee 0x29ee136807a94f3 0x21bc41ac87f1069 0x15dc2f885d294fb)) (q (w 0x2a0632385e694ff 0x1752541c65100f5 0x179a542c5770bd6 0x13a453d4a87842e) (w 0x2a26123820894f7 0x1c6438b8579000d 0x29c62598a708e33 0x1632545c5750b15))) (q (q (w 0x21fc4154a8d8892 0x1674548c7a1151f 0xa5417981af0572 0xa5c1bc82b49527) (w 0x118c2d985a6952b 0x2a661d286ca952f 0x10ca54dc32505d1 0x29a43d14a9d874a)) (q (w 0x1d1c42e87e694d3 0x2a7e23185a68fcf 0x2a8619b87070d59 0x1aba551c8651105) (w 0x1cbc3dc4aa58656 0x1ab2553c3550f73 0x1e12554c7030656 0x15d42c6478590ba))))) (q (q (q (q (w 0x2ab629986bc9557 0x217c557c87f10f9 0x2ace52f87a69563 0x200255ac33b0d61) (w 0x2134402480190e6 0x1c0c3574805904a 0x2ae63958806956f 0x218443987a30571)) (q (w 0x2af61d3805e9577 0x2afe2b1865700f5 0x16923d5c72d0f55 0xc7c1734ac18c42) (w 0x2b162aa86da9587 0x1664563c7251059 0xf845214ac99042 0x2b3652387a09597))) (q (q (w 0x1eb4397878703c9 0x2b46539887c959f 0x21c435e4ad383ca 0x21c256ac5330e4a) (w 0x193c3764ad790e6 0x16d41a086ac95b3 0x2b760f2889a95b7 0x1a8c3d0887f10a1)) (q (w 0x2b86394878c95bf 0xb9a571c3730d79 0x29942cc4ae5864a 0x211433c4ae790ce) (w 0xd8a574c87d0e5e 0xc7c2164aeb8736 0x21f436d4aed874a 0x2a2a577c7a10e5e)))) (q (q (q (w 0xe541b14af18bf6 0x1d96436876495e7 0x2bd636d84d70db1 0x1a9a57bc5bf1569) (w 0x226a57cc72710c6 0x2bee45d85bf035e 0x1cbc57ec85f0d4d 0x1b64580c87d15ff)) (q (w 0x2c1628b88b29607 0x2bea583c72710c5 0x1f3257dc1a5152e 0x1442584c7ad10fe) (w 0x16e43554b0b88c6 0x2c3e55186d8961b 0x17a588c3410d61 0x21cc4104b138c2e))) (q (q (w 0x2c5e58086d6962b 0x1a9a58cc8730f45 0xcdc3574abb9576 0x442df8adc9637) (w 0x1f041c64add802a 0x2c7e26586d6963b 0x1aba590cb190f9d 0x16b43554b23864a)) (q (w 0x2c9e134807a964b 0x2afe3768abf0ddd 0x2ca636b8aaf1025 0x1baa595c4630b45) (w 0x2cbe2b08b2d8cc6 0xd8a598cb150f11 0x7142d24b3387e2 0x2cde1ed82e6966b)))))) (q (q (q (q (q (w 0x2ce62ba862b0b31 0x165a59dc5750b39 0x2cfe3158b3d8aea 0x2b0a5a0ca330f49) (w 0x18545894b4387ce 0x5c00a8aaa9627 0x2d1e5a086bc968b 0x7925a4c17d0019)) (q (w 0x9a41fe4b4b834a 0x2abc40f4b4d829e 0x1e2e432878a969f 0x1e3a5a8c63f0dad) (w 0xe94366478f8e5a 0x1cbc4158b3a96a7 0x2cc45a24afd95fa 0x2d5e2fd86b896ab))) (q (q (w 0x22ea5acc295113d 0x1c8c3a64b5b968a 0xe3c160472380ce 0x2c7e2648b1e8e9b) (w 0xdcc5aec5fb0d75 0x1d2441f87c696bf 0x2d862dd870c8f8f 0x7945aacb551175)) (q (w 0x1b64394888496c7 0x2d963158825904a 0x2d9e2da88bb168a 0x2bec2d98b631135) (w 0x22cc28988af15ee 0xcf435880150022 0x2b725b1cb05112e 0x22ca56ec5b316aa)))) (q (q (q (w 0x2b745aac8af0a26 0x2d8c4518a9b034a 0x225c19e86b1016a 0x2b245a24b63960a) (w 0x22ec16b85750c56 0x1ac2564c5b516ce 0xcf43574b69867a 0x2db61e186da96d7)) (q (w 0x22cc283852f116d 0x1cac40380170026 0x228c14a82b90f52 0x227c00a80130662) (w 0x1cae582889716c6 0x228a403c87f103d 0x2b740d28afb05d2 0x2b7428988ae95bb))) (q (q (w 0x1cac05a86b11166 0x21cc3c4472b918e 0x2bee3248a7895bb 0xbe444d8af716a9) (w 0x4640a0816896c7 0x16e401e80df01ba 0x2d4449888d001e 0x2d6a446cb05112e)) (q (w 0x20845aa8b6f8b66 0x9fc0f187890e4a 0xc6c0ec888d1186 0x1d6c0d287150f6e) (w 0x228c05e8ae51536 0x4445840316c6 0x2c1405a80150022 0x1cac177889f0d62))))) (q (q (q (q (w 0x2d9445d431b918e 0xb3c5aa85b316de 0x1c1c46186fd119e 0x1d6c43587b6859f) (w 0x22ac16780bd0632 0x2c14000888b0636 0x231c39582ef0d62 0x2f6557886e8003)) (q (w 0x1ae2167c2ef0d61 0x101c5b34319817a 0x233c31584f50cfe 0x21d451f88cb0dea) (w 0x208c3928727108e 0x22bc4618b451042 0x16d42df85bb1176 0x226a18dc3051136))) (q (q (w 0x22ca203c2f31592 0x1c9c43a86bd0a82 0xa5c1bc82bb0f4a 0x101c4518b37114e) (w 0x1c1c46588cf1186 0xc6c45587030dfa 0x2d400a8013059e 0x1cac463800105de)) (q (w 0xc6e17786ae8003 0x6463872b0002 0x1b2c16181211489 0x218435344078d9a) (w 0x6942d2472b8e4a 0x222e1e186d88eb7 0xba2446c5f1117d 0x6942d54ac98396)))) (q (q (q (w 0x1cae39587a2960b 0x14425aac6510b45 0x6f41744b6388be 0x2d9e0be82c096cb) (w 0x1a9a5b8c1bb03f1 0x1ca63c6872910ce 0x2a0a3c6c5af0b49 0x2b743d14a838ca6)) (q (w 0x2dce23085a295bb 0x1bba5bac3a50585 0x194c34e4b7787ce 0x2dee25e845096f3) (w 0x12625aac46516a9 0xc9c1724b7d94e2 0x194c0e485a496ff 0x2af61d48abc9703))) (q (q (w 0x28425c1c1c503f5 0x15d42bb8a090c8e 0x12c62588450970b 0x1b723f5c86b0fd5) (w 0x122c52746dd877a 0x148c07580f10922 0x2e1e10182070a4e 0x190c3a588111081)) (q (w 0x28d4411464380ce 0x11245c4c5891083 0x2e3605382b69717 0x1ae25c7c3830d79) (w 0x1c543894b918be2 0x1c5622485888e27 0x12a51aca3510c5 0x16dc2d147378e6e))))))) (q (q (q (q (q (q (w 0xa5c1b682b49727 0x6942cc4b958612 0x2e661b6840c972f 0x10425cdc0a5056d) (w 0x124a5cec1590782 0x17662ec85d50942 0x19a5cfc29505b9 0x21b438b4a5794ae)) (q (w 0x2e862f585888e2f 0x220c36c4ba38aee 0xb6c58787b0974b 0x2ea61b582c0974f) (w 0x16225d5c5f10d75 0x2eb62bb85f30896 0x1ae25d7c1af0b39 0xedc16e4bb18a82))) (q (q (w 0x2ed622385889767 0x16625dbc1db0815 0x18d42cc4bb98c42 0x2ef627a86809777) (w 0xb025dfc4f50ced 0x28cc4114bc1864a 0x2f0e0ed86789467 0x2eaa5e2c29d05b9)) (q (w 0x208c2c54bc79466 0x2f2e43a8bc98e4e 0x162a5e6c6350b2d 0x21f43978bcf903e) (w 0x1cb639687d497a3 0x1bdc36447d5881a 0x2f5637b86ca97a7 0x162a5ebc3bd1589)))) (q (q (q (w 0x20842c54bd98aee 0x169a5edc8610e4a 0x72c2d54bdd8396 0x2f8619d86ac97bf) (w 0x1b6a5f1c36b0da1 0x189436b4be5876a 0x2fa61b582b497cf 0xfea5f5c27f0cf1)) (q (w 0x1ac034839b1646 0x79a5f6c6af082a 0xdac35e4bef84fe 0x2fce0d7891a97e3) (w 0x2fd639788510d45 0xdb41ab4bf7852a 0x15d40d9859897f3 0x2ff606180de97f7))) (q (q (w 0x1a9a5ffc09d0a0d 0x2acc5464c0185ee 0x20ba546c193056a 0x30164418c0390ca) (w 0x220c603c8650f61 0xf0c5b682db1813 0x166456388529817 0x1662563c1af0d46)) (q (w 0x29c15c4c0d835e 0x118c2d9847e981f 0x24ba608c08d010e 0x304e49d8c110a26) (w 0x19a60ac515128d 0x1b5a3f3c45d0fce 0x1c9e41787271106 0x22c38085ad0d39))))) (q (q (q (q (w 0x14744974c17811a 0x201e40387ac9833 0x1bb260dc1931515 0x307e1da8c1d8c42) (w 0x30861da8c1d0cf1 0xdac611c5e90d95 0x309e14a82b4984b 0x30a6311857d0b2d)) (q (w 0x37a615c1930569 0x21c616c0c30662 0xcac3864c2f8112 0x2be443a4c318d62) (w 0x1a9a619c6bd15f3 0x2f436b4c35946a 0x1af261cc6b9186f 0x17ec4a14c3b817a))) (q (q (w 0x30fe43f8844987b 0x310633b887d90fa 0x64c43d87ab0569 0x2a3c4374c438d7a) (w 0x311e2ba8bae988b 0x28d635385fb1469 0x1a8c0f28a7310a1 0x1c9443886b890a3)) (q (w 0x24fc324869a94e7 0x1cbc43786b89893 0x16ec355472f9056 0x1c944388b8e9897) (w 0x31361bc86bc8e4b 0x2241f3832b0861 0xad2627c6fd0116 0x14544994b47968e)))) (q (q (q (w 0x29f653e85d498a3 0x2062629c5ed0d71 0x1be45bb48199036 0x2134418859698ab) (w 0x1d1e3a3806698af 0x22c04483371539 0x31662f58bd8953b 0x166262dc3bd0db1)) (q (w 0x21344254bf397e6 0x317e20c82c098bb 0x318659f8c050db5 0x2152617cc2f122d) (w 0x2a8e35186d71546 0x2fca631c5750c56 0x31743e94bf38b76 0x319e1cd83fa98cb))) (q (q (w 0x18d434d860b127d 0x31a6046808b0c42 0x31ae37b864f0dd5 0x14602680510a99) (w 0x1c52636c3b50db1 0x19da38ac5750bf6 0x1f5c3da4c6f8bf6 0x1eb657f87ac8f6b)) (q (w 0x1cbe2fd872f167d 0x2c9257fc7071635 0x1bf43574c718e0e 0x315e62b888498e7) (w 0x208a3b1c8650ec5 0x2f2c35c4c7590ca 0x29ce539884698ef 0x19643754c798cee)))))) (q (q (q (q (q (w 0x200e432880298f7 0x1baa63ec27f0d01 0xfc41764c7f8dea 0x320e14b82b49903) (w 0x215a642cab30569 0x21ac3a14a6194c2 0x321e59881e48e87 0x32262ba85771409)) (q (w 0x32160c98c851835 0xfe4645c5630ddd 0x23ac4cf807b191b 0x1ec5378c8a991f) (w 0xb464088e69923 0x324e6478c910056 0x246c14a82f11909 0xfc449d85bb1246))) (q (q (w 0x1bec3768c170d3a 0x1aaa64ac08d0116 0x247c64a8c978d06 0x17a41ca839b1256) (w 0x144366836b17a6 0x1bec64b4c958df6 0x1445f686cc9933 0x3214179892297db)) (q (w 0x247c1d78297189e 0x24ec2dd891b17da 0x32643768c170d3a 0x17a41b58c95124e) (w 0x2340288bd30d9a 0x1bec026804f0116 0x1b2425c869a924f 0x1ec4488b1300be)))) (q (q (q (w 0xfa41d383a9082e 0x13fc25c86c8874f 0x2984351468d8d1a 0x25dc5f6c44914c3) (w 0x277a627cc8912ea 0x325664289ed151a 0x325418282f31341 0x267a64acc89189e)) (q (w 0x325464cc297052a 0x97c34d85e90c16 0x23da64dc36b07f6 0x15d4546c305151a) (w 0x23fc47788f311be 0xfdc647807b052e 0x16ec3468c9b0596 0xe9c1b585ad0b72))) (q (q (w 0x1bb437585610ac6 0x13fa1d3c6fb124e 0x323e34b869d0c2a 0xe9e37d83a70d55) (w 0x324e14b82951925 0x1bec1d38c9717a5 0x1bbc20a86ae992f 0x144c47b44158df6)) (q (w 0x158c64dc07b11e6 0xa9c49383af082a 0x48c1d386570caa 0x2a3446f4415992e) (w 0x1532546c8ef11e6 0x325c091841500ba 0x325e28989b6882b 0x144c4e44c9d9372))))) (q (q (q (q (w 0xdb4650c9cb193f 0xfdc64c8c95193a 0x15842b18c9b07d2 0x16ec34186eb0dda) (w 0x17a44938b250d56 0x2c3420a8bd50c16 0x2fb447b4c958df6 0x29b264dcc8911e6)) (q (w 0x326c6484ca38ac2 0xfcc3764c9b9926 0x325464d8ca58cae 0x328c37d8b0d124e) (w 0x32446258a8c992b 0x10541ca8ca51926 0x32542f48bd506d6 0x328c37d8b0d124e))) (q (q (w 0x2df42f144159912 0x2f5437683a706be 0x328c37d860b0c92 0x2a360168b26874f) (w 0x1052593c6fb1649 0x14421d3cb27074e 0x1bec5868b2708ce 0x249c03d814b0ac6)) (q (w 0x214c35144159946 0x214e3d7846790e6 0x182c64483b505b6 0x2c34647868d0d36) (w 0x195c37d89271946 0x6bc593841504be 0x313a5bec6fb0636 0xa745be860b0bd2)))) (q (q (q (w 0x97c647868d0d36 0x328c59384150cae 0x327437d8927161a 0x249c5868ca314de) (w 0x144c4d2468d8df6 0x1a345bec9a314df 0x1bec586841507ee 0x277c28989ec8d1b)) (q (w 0x2c34593868d1897 0x97c64785bb0df6 0x2c3449384150cae 0x1bec55f8ca30df6) (w 0x2f8220acca3124e 0x1bec355468d8b76 0x2f861db82da957f 0x323e17c8c4f853a))) (q (q (w 0xe941cd88ef11d6 0x1ecc55f868317aa 0x15f42cc8831109a 0x1bb431086491206) (w 0x1bec34688df035e 0xe9c4718a9b11ce 0x105447f802b005a 0xe946334683964e)) (q (w 0x2c0cf82c69207 0x185c58981211122 0x1a0c48186cd17aa 0x22444718a9b0d1a) (w 0xac016806f00e2 0x1bec49383a7082a 0x26fc1b989d0874f 0xf9405f82e6882b)))))))) (q (q (q (q (q (q (q (w 0xb0408f80b08d07 0x17b433b468d858a 0x2d32481c4f50c46 0x144417382e90dce) (w 0x5a40a082e6924f 0x249c3574c678232 0x30c63380df08ea 0x1741d749278662)) (q (w 0x10641724c6780b6 0x29a415a4c938842 0x2c3e587882e94d3 0x32563508c570db1) (w 0x1872620cc411481 0xbb264dc05b00b2 0xef44d04ca38396 0x32a652086d9194f))) (q (q (w 0x32ae14e83cd06ad 0x32b6432882f0b31 0x1132657c1c505c9 0x32c62c5858f0af2) (w 0x15dc33c81db0b15 0x27b432c89ef0bf6 0x1f8a659c621035e 0x11743cc8cb590d6)) (q (w 0x10d426382270502 0x16242cb86770cf2 0x27b42ba85fb0b16 0x23d465989770b6e) (w 0x27c431089db1262 0x272c37c89f50dfe 0x1b343458c9a9967 0x269265bc1210da2)))) (q (q (q (w 0xc2417b89cb07b6 0x186402e861a9973 0xd8408a8a588c33 0x2b5c423461b86d2) (w 0x32f633c86bb1977 0x1a6265fc5750b31 0x1aec02f85e909fa 0xdac1c9839113ea)) (q (w 0x22d421884290e0a 0x17ec4f84cc19266 0x3316290895c9987 0x331e47b88b50019) (w 0x331a664c5bf0d65 0x332e19382e5037a 0x19dc415cc3f1055 0x17ec65e4c3f9672))) (q (q (w 0x333e277847a999b 0x59a668c74d131d 0x1132669c13d0222 0x2cfc33b84a3086a) (w 0x208c417884b0b12 0x220c4428865109a 0x333a66ac62b0aea 0x1172667c43d08aa)) (q (w 0x19dc3f18435098e 0x212c4358589167e 0x21343ec8823105e 0x220c4428cd510ca) (w 0x1ac23f1c62b0aea 0x85430d4cd58b7e 0x1bcc4f7856100f6 0x24cc45a86210c46))))) (q (q (q (q (w 0x15bc35c4cd791ee 0x219442388750cee 0x17ec410882310e6 0x9c40d281f28adf) (w 0x20c433c859919b3 0x1a9c433884d1096 0x6143a6898f05ee 0x17ec2ba856f0b16)) (q (w 0x1bfc4f886f913ea 0x16640c28cd88adf 0x212c418858b0cf2 0x219c439884d1042) (w 0x15ba66cc57510c2 0x2694060803719ae 0x15be37f89f11996 0x332c47b8a63018d))) (q (q (w 0x69465981f499af 0x19e42cc82710492 0x162c0c28cd70c42 0x2134410884b1062) (w 0x1a9c430886710e6 0x17ec2b7895d0606 0x1bfc37c89f113ea 0x27cc2ba84690806)) (q (w 0x15be66589a519aa 0x27d417b85331469 0x27c41c78395131e 0x27ac13086570856) (w 0x1bb437785611922 0x27cc47b89330ade 0x15be66589a519aa 0x32ce33686b70e11)))) (q (q (q (w 0x382600cc01131d 0x3ec0fc8cb702ca 0x3410b818102fe 0x23dc45a836106c6) (w 0x27d41ca80370182 0x32ce2b78cd51966 0x1a9c1668569187d 0x1f8c66c86d90dae)) (q (w 0x2d240fd42cd8c56 0xa342de87e383fa 0x22d401b8cb313e2 0x6140fa4b4991ee) (w 0x263c0d282d3056a 0xdac1c785990db2 0x21c466084290c42 0x20c443088730f46))) (q (q (w 0x21944418867109a 0x332c4d286a710c6 0x33120fac5bd051a 0x1e8e66a89f31692) (w 0x22cc47a85fb0599 0x1b3a166cccb134a 0x13e423d8b7b097e 0x59403d805f08be)) (q (w 0x10ac21682870516 0x23dc49988b5072a 0x5f40d046cf806e 0x7f40fd838f0722) (w 0x27c414685bd0856 0x1b3c4fa82cd1693 0x11a445a80c1006e 0x15bc4fb8cd513e6)))))) (q (q (q (q (q (w 0xdac2154c3f8f46 0x17ec33c86bb04e2 0x10b409f80c69967 0x18ac6594cb7872a) (w 0x4fc1c981669967 0x27c414681f50856 0x212c65b89f51966 0x219c439884d10e2)) (q (w 0x257418186a710c2 0x15bc4fb87a3187e 0x24cc2ba8cd513e6 0x7d666589a511ee) (w 0x27aa2b7c5ed13dd 0x30fe51a87a38a66 0xbdc4c780fb1485 0x1be44fa8c3f1967))) (q (q (w 0x37408c8ccb134a 0xa0265bc0df02c6 0x13bc42e867f0f3a 0x10d4226847b0fba) (w 0x7cc0c2858d087a 0x2cfc0d281b508aa 0x208442588311672 0x21cc42685fd0bfe)) (q (w 0x764430886719b2 0x1e76315857508d2 0x27dc3ce8cb30d4d 0x24c445989f1196e) (w 0x58c66589a50806 0x46466a89f3084e 0x1e7601b80dd01be 0x5f40eb826306c1)))) (q (q (q (w 0x1e742de81fb03fa 0x164447b8427084a 0x109601b80df1996 0xa1c4c7838f0855) (w 0x158461f8c9105ee 0x24cc16689f70dde 0x2d2466589a511ee 0x1b3c4fa8cc913e6)) (q (w 0xdc06f8163084a 0x7d60fa8469116a 0x1b5a166c21706c1 0x1b3e2aa84258c6a) (w 0x7d466a8cc513e5 0x19c3e383d883eb 0x1f8a1ecc62d0c5e 0x323cec5b7006e))) (q (q (w 0x18842d147c7945e 0x118c2db87c68fc7 0x22d447b81f513da 0x1f1e05e86ba83eb) (w 0x37a410c5330d71 0x6041b04831806e 0x30fe2f589ee9693 0x27d4648c3950d95)) (q (w 0x1f6a659c5e90bf6 0x8541b047db90da 0x330619f8cc4996f 0x7d4665c34113e6) (w 0x92c12482da83eb 0x33662998c5299af 0x1e7c22688110fbd 0x19e433b82810946))))) (q (q (q (q (w 0x1c5e38b80068fbf 0x323efc4350fbd 0x27b42da85a5037e 0x1c1c4fb89f10c56) (w 0x188447b88b50dfa 0x33762da86b299b7 0x27dc1a0862b13da 0x17a66fc6210dda)) (q (w 0x1a741c983910976 0x16ec14686970856 0x188466d8cdf13e2 0xe461a08933116a) (w 0x21cc43887a30d71 0x27c42fd8677108e 0xe4e38189f50e0e 0x215643288550d45))) (q (q (w 0x314a66dc6771092 0xe4a66fcbe7017a 0x276c38389f109ea 0x1aba1c8c39103ea) (w 0xe461c883938682 0x205a670c5bb0d65 0x276a40bc84b109a 0x17b435d4ce38a3a)) (q (w 0x27cc0fa8ce299cb 0x8a414041f58722 0x1cfa1c8c6bb0cf2 0xada39fc04b1022) (w 0x1b6a052c0a50712 0x33a61ea8ce78ab6 0x33ae12c825705b5 0xe241c385450095)))) (q (q (q (w 0x1af2676c6bb0d72 0x19a677c5470712 0x183c02f47438e86 0x5241b14cf18c1a) (w 0x33d609e836299e7 0x33b42fc85f70095 0x19c3a2886d0e72 0x10b22fcccef0c76)) (q (w 0x21cc41b41118222 0x1e9643287a48e8b 0xdc0704837856a 0x20ee426883a99db) (w 0x1aec11684f50fbd 0x2cfc0da86770b12 0x2ce42ba85fb1516 0x20bc438884b0c56))) (q (q (w 0x2194439884d1046 0x1b644418881110a 0x1c0c4f889f50c56 0x76449888b30e0e) (w 0xf844fb83b50806 0x27b40fa83db134a 0x1d340cc800c8fbf 0x7d420d88f7116a)) (q (w 0x263c17b8b0299ef 0xf6c4d283b519ee 0x27dc31587df13e6 0x27c44f681f507c2) (w 0x257401b847e99ef 0x16f427d852108be 0x33dc67ccce313e6 0x24cc1ee83df00f6))))))) (q (q (q (q (q (q (w 0x7d43ef89f311ee 0xa541588cd68fbf 0x1f741c583911962 0x21b442e87c30f36) (w 0x1cf439c873b107e 0x43433c82290096 0xac62fd86b90d76 0x1f7c1c8c5b50d61)) (q (w 0x257239cc1f50836 0x218c35383030f3a 0x1f8c36c888310ca 0x23dc45a84610b6e) (w 0x1ec1da8ce313e6 0x23dc49983dd07be 0xf6c4d283e113ee 0x7d420d87df083a))) (q (q (w 0x19da20ec73913e6 0x212c35c82b1094a 0x213441187b110e2 0x2204442886510e6) (w 0x16dc3f186d91106 0x24c4459846908c2 0x19da158c5fb03b2 0x162459f84a588d6)) (q (w 0x2134411882f1096 0x1b64441888510ca 0xf844fb862b076a 0x1074659857503ea) (w 0x1ce466489da8e73 0x334239cc41d0682 0x162c35381851972 0x2e94432882310c6)))) (q (q (q (w 0x10741da85751966 0x7d41f089f70c56 0x27b44f8873913e6 0x27c439c89f31982) (w 0x137c34f473993da 0x1074670479d8d2e 0x15544f547b18e72 0x1f7e1da86db0fbb)) (q (w 0x10ca411ccf913e5 0x1ec4411482f82ca 0x24cc1ee83df00f6 0x1ce639c81f511ee) (w 0x1ce23d8c60b0d95 0x21f436c47399996 0x1ce420e8cdc9047 0xd341588ce29097))) (q (q (w 0xf7c03d83b50806 0x269447b893307ba 0xf844fb873907b6 0x3002158c9f303ea) (w 0x220c4328863080e 0x22d431289ef0fbe 0x67402f47df9266 0x1b343a68c9b0982)) (q (w 0x6761ca84070d96 0x263c17b8b0118d9 0x27d41ca87df033a 0x27dc49988b50562) (w 0x7d41ed89a507c2 0x212c4f989f1083a 0xac623285aa833b 0x27ca0cecccb0339))))) (q (q (q (q (w 0x13ec4ed8adb0a3a 0xa3454185b10d3a 0x1ec20e8739033a 0x23dc49983dd07be) (w 0x1741d9419d83ea 0x57c183840c83eb 0x107600f84b0880f 0x67a258c08919a5)) (q (w 0x740d0419f803a 0x114e00f84528343 0x742228c01f08a1 0xb40eb41d1805a) (w 0x74e01681d283af 0x68a0b4c08902d1 0x22c14941a3803a 0x73e01681ce8527))) (q (q (w 0x31a0eac02d03a9 0xbc53d40c78056 0x59e04481668e73 0xea10fc21f1511) (w 0xa401c403b8052 0xa3e045828e8073 0x2ca148c08b0521 0x6c05840b38036)) (q (w 0x140604685008163 0xf227fc08d09fd 0x7c227403d8052 0x1f7e00f8b7a889f) (w 0x1d32425c7031539 0x1c0c6484863866e 0x2ae00980aa90e3 0xd227bc08509ed)))) (q (q (q (w 0x5c22640358022 0x1176013845c889b 0x6da0dcc0250371 0x540cb41b7804a) (w 0xa060418280832f 0x582056c0130159 0x20c14141618102 0xa1604182848507)) (q (w 0x1a0a05dc0230175 0xd1466448f78652 0x28ee0128a3a94f7 0xf62541c5fb18ed) (w 0x15dc5f643d98c56 0x1c6e38d80069513 0x1a38ec71d000d 0x1c84003471f8e3e))) (q (q (w 0x1c8639e804a800f 0x12a39dc73b0095 0x1d24033404b8e82 0x19e3a580668e7b) (w 0x26a3a0c7530135 0x1d3c04d47498ea2 0x1d2e3b7810e8137 0x43a3a7c771021d)) (q (w 0x1dac08747518eda 0x4ee3b9813a821f 0x5ea3a9c77b02f5 0x1fdc256417b8ef2) (w 0x1db63fa84ac8ed7 0x1a8a256c7f90959 0x2164351476f90ae 0x1a8e42d86a28ee3)))))) (q (q (q (q (q (w 0x12b20bdc84d02f5 0x206c40744ad909a 0x1d2e40d874a8ee7 0x1efa09dc81b0275) (w 0x1f5c3a047798fae 0x1d3e3eb874e8e83 0x20223a9c7d70ea5 0x21cc3dd477b90fe)) (q (w 0x1efe439880a8f77 0x1d4204dc8730135 0x21cc3b6475190e6 0x1d2643287488edb) (w 0x1d5a3c8c86b0f21 0x21b43bf475790da 0x1e4e43687928eff 0x1cd23ebc86d0fd9))) (q (q (w 0x21743ac473590ba 0x1d7e42e875e8eb3 0x1c6a3c0c85d0f01 0x20fc38e471b90ba) (w 0x1c8641f87208e3b 0x1fc239ec83f0e79 0x204438f47ed9022 0x19e40880668e3f)) (q (w 0x1a3e4c7cb0f91 0x1f2c02540078f96 0xae015800c8097 0x32039c0730019) (w 0xb400640298052 0xbe017800c805b 0x32037c06f0019 0x235c006407180e2)))) (q (q (q (w 0x1fc647d800c8f97 0x323fac8eb0019 0x23fc00647f791be 0x202646d800c8ff3) (w 0x32405c8e30019 0x244c006480f91e6 0x206e485800c9023 0x3241fc90f0019)) (q (w 0x23bc006484d91ce 0x36483800c90af 0x1ea005c00b00f5 0x8401a407b9122) (w 0x6401d403580fe 0xe600c80388077 0xa201ec0190079 0x22543e540298032))) (q (q (w 0x1ee44a807a8f97 0x1fc242cc3db15e5 0x22a43fa47f19172 0x1fde44e87f68feb) (w 0x20223fcc8bd0ff1 0x228440548099132 0x203e458880e9017 0x206a408c8d11021)) (q (w 0x233441f481b9192 0x2136452884c907f 0x3242bc8ad10ad 0x205c340400d918a) (w 0x64454548178ae6 0x217629989ba90b7 0x6bc16d8b090815 0x219614e83b705f2))))) (q (q (q (q (w 0x21ae0af83110825 0x21b62ef82370bcd 0x21ce1db82f90815 0x21fe14b83051855) (w 0x1ae2448c5b30d61 0x8f40cf489590ba 0x2a5245cc2c50586 0xcc44c348c58326)) (q (w 0xb42d548cd92a6 0x2d0435d48d7805e 0xde42fd88c511b7 0x238e29987f091bf) (w 0x2642473c2310bc1 0x1aec1bc88eb8a66 0x1ae2479cb5711df 0x23ca44ac89511de))) (q (q (w 0xbe44aa48ef8bf6 0xbec4a848f38622 0xf2479c8f312de 0x14844ad403d810e) (w 0x6c16248fb8a3a 0x311c4d948ff803a 0x27a2483c985141a 0x1b6a485c96b0a3e)) (q (w 0x17c4507490f879a 0x15dc2c449138bf6 0x26d45b6899e953b 0x32242f8858895e7) (w 0x2e9631185d296f7 0x329a5f6c5f11429 0x2682600c6db121e 0x2bca623c3bd079a)))) (q (q (q (w 0x14cc4fd4af39802 0x2eee2be8bba98ef 0x2552653c15f0ae5 0x168a658c957121e) (w 0x243c50f4cb38b5e 0x16aa65cc9af1386 0x14cc5014cc18392 0x33460a480fa9997)) (q (w 0x25aa669c5f11355 0x13c452b4cb19962 0x85c30d4cd789e6 0xedc1b9840a8c37) (w 0x1374273847e99ef 0x33ee29989fe99f3 0x21fa67ec29d05b5 0xbdc4b7487f86da))) (q (q (w 0xc344c34cff92da 0x1a9c67fccff0602 0x25cc186898a9a03 0xc4c184896c9a07) (w 0x15ec51c4d039a06 0x341e3b28a369a0b 0x2bbe1de8aef10fd 0x27b2682c5791a09)) (q (w 0x342e2338d098aea 0x1fa2686c575158d 0x119c4404d0f800e 0x1aba689c90f1a23) (w 0x1d7c3a34d158686 0x1b341d48a449a2f 0x1c6c3b34d198d92 0x341e68380f29a37))))))))) (q (q (q (q (q (q (q (q (w 0x1dec41a8b870ba9 0x347e14b84669a3b 0x1fc2690c27f10c9 0x1aaa49bc9370016) (w 0x3c45274d238b66 0x349e19886ae9a4b 0x1abc195833112b1 0x34ae68a896a9a53)) (q (w 0x2732696c5ad0d59 0xc343534d2f954a 0xf441e78a569a63 0x17cc2fa83771a67) (w 0x34d636d86d70c76 0x2ef269bc4db09fd 0x220436b4d3984fe 0x15f431a8aa29a77))) (q (q (w 0x34f61e682dc9547 0x102a35ac3430d69 0x222269fc27f060a 0x1c743b04d418e5a) (w 0x1d86091854c8e3b 0x1ef44068b8706a9 0x283c27a89e09a87 0x351e0d78bba9a8b)) (q (w 0x1f626a4c27f10d5 0x63c15a4cb5996a 0xb9a6a6c3751a97 0x9fc2054d4f8186) (w 0x6b40d48a389aa3 0x25ac19889b29aa7 0x295a6aac86b10e6 0x19da6abc93911fa)))) (q (q (q (w 0x320a6acc4f50c4a 0x2c64557858b1a6a 0x1a9c430885f162a 0x34d60c98577061a) (w 0x26c26adcd030d4d 0x25a26aec9d7154a 0x12c41e4d5f8a3e 0xb744b746098c12)) (q (w 0x2ec41ec2ef0662 0x254438b875d0d5e 0x3c407781790876 0xd5c1aa8523080e) (w 0x21543dd87bf0e5a 0x220c4408889180e 0xa5c1de836d0db6 0x35862aa88dd1136))) (q (q (w 0x25426b1c51312e9 0x25cc35783430a2e 0x25e44bb852f1ac2 0x36e06180da9ac3) (w 0x25dc6b085151301 0x31d4611858a9ac3 0x147c4ed4c239106 0xd0c6918d6592ba)) (q (w 0x327a6b3c9cb13da 0x35a62ba89cf1a46 0x348c6b5c51312b5 0x29c6b4834312c2) (w 0xa5c15c86af1ace 0x308c2ba88830f4a 0x220c3d28c8306d6 0x308e577831b0326))))) (q (q (q (q (w 0x273428b8d1512bd 0x27ac44187a510fe 0x1252611cc230aaa 0x5842b9849d098a) (w 0x1c5c00387750fe6 0x10ec57785770af6 0x3ac6b3c0f101de 0x145c6b4c5270a46)) (q (w 0x14bc2aa88551adb 0x27cc463890913fe 0x1efc44182971846 0x308e44388191102) (w 0x243c4e58aa51349 0x2bca6b7c6db077a 0x145c6948cb10686 0xef41a68d6f0d5e))) (q (q (w 0xca41734cb18db6 0x145c4b38d298186 0x32c44f98cb913aa 0x1b6c1de83b5069a) (w 0x2b36566887e9963 0x15ec51b80950e2d 0xb7467583570af2 0x1e8452387b917ea)) (q (w 0x2734623887f06da 0xcc41a189a71952 0x145c4af86af05de 0x22dc2ac855b052e) (w 0x32e62aa893511f2 0x27fa6b7c62b1481 0x32c42aa89eb1972 0x20646b64c239846)))) (q (q (q (w 0x220444388550f7e 0x243414b8cb19106 0x32e62aa852f1196 0x1b6c48783bd1ab9) (w 0x280450e85551972 0x149a611cc2313ea 0xd3c4f78d190a5a 0xc340c98c831a6a)) (q (w 0x24c445988b51266 0x1b6c1de89cb11ea 0x217c58c87bf155e 0x27ac4fa86a710c2) (w 0xd3e28a8d61061a 0x295265cc2971a99 0x27aa29fc5430a7e 0x308c1a785550a2a))) (q (q (w 0x16b450d434f9ac2 0x15d42058a0d04fe 0x1e8458c8bf50f9e 0x27641db887f06da) (w 0xbbc19883431366 0x145c4b586ab0d5e 0x9c433f4c23852e 0x27dc61189849a6b)) (q (w 0x308c28a8a1e9847 0x29021a7c34f13ee 0x191c2d14c238c4a 0x262c0d78c0a9a9b) (w 0x16cc1a1829d1326 0x1abc4c68953119a 0xc6c28985170d56 0xc6e4c88555131e)))))) (q (q (q (q (q (w 0x25b418d85151331 0xc6e1a7899d131e 0x163a1a7ca450d95 0x1cac6414d5d8326) (w 0x13cc33b472b8326 0x24407a4d618bfa 0x1d943c9820b06b6 0xadc08083569adb)) (q (w 0x35ce05482b69ae3 0x10326bac29706ee 0xada6bbc36d02b2 0x35e605384071642) (w 0x335a6bdc58110a9 0x9d633c867704ea 0x22626bec4f30ae5 0x18ac4e74d7f9a2a))) (q (q (w 0x360e224858e9b03 0x2ea617cc2f1245 0x345e16e8ceb1a2e 0x95e126825703c1) (w 0x7a26c2c5771421 0xb26c3c07f0106 0x2fd45e74d898396 0x27641db89b2979f)) (q (w 0x35e61b68d789b17 0x792695cd2b13b1 0x363639a81a9006a 0x25a210cc1810431) (w 0x15ec38c4d8f8a2e 0x36462d78b2a8e33 0x264a6c9c51712a5 0x23126cac9970c56)))) (q (q (q (w 0x366643a8d978f4a 0x29943b74d9b989a 0x64c05482ba9b3b 0x36862e7820a9b3f) (w 0x1e826d1c30d0e55 0x89665c8225154e 0x3d4553c0a30575 0x173c1058047031e)) (q (w 0x1ee41ab835502f2 0x21d443787a510aa 0x365c3de45cf852e 0xa5c1bc825306aa) (w 0xc2c6958a1e9b2f 0x3d2695c30d060a 0xadc39080910ed2 0x3726d2c2971972))) (q (q (w 0x345446c4da78186 0x16042e94da991da 0x29546b684890bee 0x1b543a38a370e36) (w 0xf4414b83790ab2 0x63c15d4489879e 0x17de31a8a088b03 0x26026d5c1930575)) (q (w 0xa5c1124dad954a 0x1eec6d28356844b 0x1b6444188810f4a 0x89452a8a371b2e) (w 0xde462686bb0a8a 0x8962ac855b052e 0x365e6778b410149 0x21bc3d287b91ae1))))) (q (q (q (q (w 0xa5c1bc8cef10ea 0x36be3dd83569ae3 0x1fda6d8c00b1035 0xde43954db38016) (w 0x36960988da48e57 0x36d6097809501e9 0x1fcc02588d3000d 0x18ac4f848d3892a)) (q (w 0x14cc6cd4db793da 0x313405e86da9b73 0x27fa6ddc5330aaa 0x474070472b8e56) (w 0x1cae6dc872a9b7b 0x31342998d2f134d 0x1cac46287ab10f6 0x1b6a395c3cd077a))) (q (q (w 0x1eac557887b044a 0x23e449a88c50f42 0x1cac6b88dbb116e 0x14544bb42258636) (w 0x25bc4b98dad0e57 0x25e46dd83cd077a 0x15ca112c31b044a 0x1ddc24a8161093a)) (q (w 0x3ac391873d0fe6 0x1b5c26885cd0876 0x2abc40c85230a4e 0x21bc43c88550ef6) (w 0x25142aa8c4d10ea 0xa5c4ff8cfb1212 0x1e8a24ec3cf07a2 0x1abc24e47a38a82)))) (q (q (q (w 0xc14186830b0636 0x257a24ec22505de 0x36ec4d389ff1a4e 0xbcc186830b093a) (w 0xc7224ec2250636 0x134428a87430f6e 0x155436b85170a46 0x21bc3bd8aaf12ee)) (q (w 0xf441e683cf077a 0x25e42998dbb189a 0x89424e891911ba 0x332c6cd42258636) (w 0x2614695831d930a 0x261a112c31b044a 0x2c405449d99fa 0x57c20647b7923e))) (q (q (w 0x13fa695c373118b 0x144c4c644ff895e 0x28dc26187b69a5f 0x10ac52a828902c6) (w 0xdac1be8997085a 0x1af4477822f0c0a 0x238444f834d112a 0x2152144c32b123a)) (q (w 0x3c41a984d11a0a 0x21bc3bd85270a46 0xa246c9435390ea 0xf3c1de898b06a6) (w 0x1b5c4c383b507a2 0x238444f890f0db6 0x26442aa8541123a 0x15cc28b81608513))))))) (q (q (q (q (q (q (w 0x10ec2e58495098a 0x1c8442a87f30eee 0xdf407783510096 0x149c291822f0942) (w 0x206444a86bd15c6 0x22044438ad70f7e 0x14544cc82891106 0xd342a089910aaa)) (q (w 0x1a9a144c91d113e 0x1aea1a8c1af1496 0x172e1bd84c38c0e 0x34aa44ac52112a5) (w 0xa7469e48ef877a 0x216e303885a9497 0x34161e883cf146d 0x8944ce8289131d))) (q (q (w 0xa5c6bc42258636 0xa5c1bb8b9a8513 0x145c29089f28637 0x34f628a89a49737) (w 0x27fa255c4ab14a9 0x15544f58d718a2a 0x259c69489d49af3 0xed44878515135e)) (q (w 0x353a694c6db077a 0xef44e58329076a 0x243c4d2895d0db6 0x2e6e6bc8b9b1a52) (w 0x6bc3538a4919f9 0x36b63dd87ce9a53 0x177a6dcc1c705c9 0x64c0f24dbf8906)))) (q (q (q (w 0x1dda6e0c021004a 0x149a3bbc1610e7a 0x1eb416e4dc381d6 0x37161b684068f5b) (w 0x14d46e14dc7877a 0x149c6b385228a6b 0x2c1c698872a9acf 0x359c2334dc39106)) (q (w 0x35e44ff852f0a2e 0x220c3d282971aea 0x221c40c88810f7e 0x27cc48488c71302) (w 0x119a6b3cb9b1b86 0xa5c4ff852f1ad2 0x221c40c88810f7e 0x27cc48488c71302))) (q (q (w 0x26046b3830b1af2 0x1caa5cdcb9b1b86 0xdd42c04d67861a 0x54c5fe4375852e) (w 0x2ff626d85008b03 0x21526b4c3bd0db5 0xdb469f4d758aea 0x35e628b89ca9a7f)) (q (w 0x327a6e1c1a5152d 0x1f9422e4dc99122 0x274c2aa8aee9b97 0xcc46e44dcd93fa) (w 0x145c3158959139e 0x15541a686d715e6 0x23b42aa852f1962 0xa5c4e589cd1156))))) (q (q (q (q (w 0x24d46b68a369b93 0x1554319862511f2 0x2bd408081870266 0x32e41ab86db0db2) (w 0x1eec55782b71906 0x1f443e787cd0f4a 0xdb4182827f0816 0x1c046e68dc9077a)) (q (w 0x20fa641c2970e06 0x35b62d985a50396 0x35b46e4c51313cd 0x26c4310862b1416) (w 0x1c1c50c890f0dae 0x37362d98b2a9adb 0x35b26e7c3431121 0x15542978cb10aaa))) (q (q (w 0x232c48682971402 0x35b62aa8a009963 0x27d465889d715de 0x2bbe5cd82251906) (w 0x37406f811902d1 0x2ec41e88909907 0x1c5c3ae857512f6 0x148c0bc89750876)) (q (w 0x3c407788550a26 0x371c4a889790a5e 0x1efc396835706aa 0x22044448c070f76) (w 0x226c14b86db1106 0x25cc1b683bd11ba 0xc1c144483d8e06 0x32c62aa89788513)))) (q (q (q (w 0x2bbc4c18977107a 0x278a41ecb9b044a 0xde45ae4aef8a3e 0xd6c0c3820a96bb) (w 0x371e0428cd6830f 0x374604280810ae5 0x374e00980150575 0x375613d86030cf1)) (q (w 0x18fc22c8c5716a1 0x2a546d2818688b3 0x220c44087a50f76 0x1cfc31887970dae) (w 0x27c42f686031a66 0x14cc459893111ea 0x313435d85450a82 0xc2c6cb83cf06f2))) (q (q (w 0x61e1858d99052e 0x313435d85411985 0x18c44f84c5786f2 0x365e2a285411a66) (w 0x366649885411ba1 0x15ca6cbc5471b2d 0x1dd468281610996 0xaec05188550e32)) (q (w 0x374c1de83d10326 0x1b5c14b83790f4a 0x374c6cb89eb1b3e 0xa5c1bc88750f4a) (w 0x36644378aaf0dae 0x58662b88791032 0x78a265c63113f9 0x18ac13d82010372)))))) (q (q (q (q (q (w 0x3d401a84f706b6 0x1ffc39a87850ae6 0x1c8c3a387770eca 0x28c28984cb1a0a) (w 0x63c1ba87a313d6 0xa5c0b080470092 0xf3c1e683d106f2 0x21d43d2878b077a)) (q (w 0x21bc55786d70f72 0x315c43c88191b32 0xaec2828d5c82c3 0x23d448285fb0326) (w 0x21d43d28c7502c2 0x58662b829706f2 0x374c1e783d106a5 0x1b5c14b88750f4a))) (q (q (w 0x23c20dcc86f155e 0x144c47e82019b9a 0x9c47a8905167e 0x36640b085330372) (w 0x2abc40c86d70c42 0x21d443788791806 0x5861bc818718ae 0x21520c3cb41056d)) (q (w 0x21dc41d848902f2 0xd6c43a87a51ba6 0x1d942aa80a301ea 0xf4405485591a0a) (w 0x313443787b906f2 0x15a433e40f5852e 0x36ac07a860304f6 0x1e9443b8c5d0daa)))) (q (q (q (w 0xa5c1bc8c4d10ea 0x24d447c855513fa 0x5842aa87a313d6 0xc2c5c640f58e0e) (w 0x5e62dc86b082c3 0x6e619885131392 0x21d43d2816112b2 0x272c6238541189a)) (q (w 0xa5c1de80f50e1a 0x313207ac3790d6e 0x36ec4f543539682 0x1e5c3b485ce86b7) (w 0xd5412980670e7a 0x24d414b886f0f72 0x2bd436c813311f2 0x1ee455783570db6))) (q (q (w 0xd6c2a08c4d10de 0xa5c11280f51b76 0x3d641e83791736 0x18ac4ba8dcd12f5) (w 0x32c436b85130c42 0xef44b9870712fe 0x4cc6dd89788267 0x1504626886f155e)) (q (w 0x89441e80f512ee 0x2a9c38c40f59736 0x23c05d41338326 0xd6e28a89f684a7) (w 0x122607a8375943e 0x25aa265c72d1039 0x355401889b30b02 0x7a4439886b0826))))) (q (q (q (q (w 0x1e9c58c8ae10f9e 0xc141b6819310fe 0x27643808a1b04fe 0x288424489850e06) (w 0x368a244c0f5044a 0x9cc51b45cf86f2 0x78a139ca5502b2 0x375413d86210eb6)) (q (w 0x1c6c2d980350e76 0x2a405189e90e66 0x27dc224844b0266 0xaec50685790af6) (w 0x317460d8d5d0b16 0x21dc63a878b0f4a 0x64c2fd86bb10ea 0xc2c4ec87071436))) (q (q (w 0x173c50f831d060a 0x25344c2848906f2 0xa5c07a88cf1222 0x6a42cc4133844a) (w 0x14544c7431d8afe 0x173e09989990913 0x1cf6188815f0821 0x371c52a85fd0d01)) (q (w 0x227c3198631146e 0x264a3adc91d11c2 0x6ac0d688cd1122 0x2954399803503ce) (w 0x1d6c33f84f319ae 0x2474470889f131a 0x221462e88830f16 0x102c1b783710e7a)))) (q (q (q (w 0x25b413f841102b2 0xef436d88890e5a 0x28dc2fe8a548eb7 0x2ef433f86330c62) (w 0xdbc0ac875b09ea 0x227c205841106e2 0x25b413f891d11c2 0x2224396888518ba)) (q (w 0xd5a3adc3bd0db6 0x354c1b880e7054a 0x39e27881ad19ae 0x1cdc38982a510a9) (w 0x39c0ac840f06e2 0x7742ff8aab086a 0x358459c8beb0cfe 0x18ac18e8c610aea))) (q (q (w 0x227c4c688911326 0x300c63a891d11c2 0x317444087bb1106 0x1b6c444872d110a) (w 0x262c17783bd04fe 0x103c2968be281cf 0x2ef42f485810ae6 0x39c23484f5007a)) (q (w 0x1d6c17782f9130e 0x2064396873d12a6 0x2214443888918ba 0x262c13f83bd0db6) (w 0x15544c840e792da 0x1c044cb80e70b03 0x8944cd85cf0e06 0x235a073c133133a)))))))) (q (q (q (q (q (q (q (w 0x264c2d985a50396 0x1d6e45086210c56 0x2d5c2a385fb04e9 0x221456b8c5d1baa) (w 0x261c3ad86d71102 0x238444f83d1079a 0xcac24e475b923a 0x694448849d85de)) (q (w 0x18ac4c985b30b4a 0x2f0c54547698c42 0x264c3bacb390bf6 0x22446e1849c8fff) (w 0x300c62e87690ffe 0x220c4428c75180e 0x12764c6875b0db6 0x180e1bd86030d75))) (q (q (w 0x265c24e8513131d 0x4cc2e7899d12da 0x89407386b70e1a 0x151c1be86bc893b) (w 0x26742c0849c8eb7 0xc44477449d8266 0x1ffe2d686b08ed3 0x220456b88eb15c5)) (q (w 0x1c1c4c583bd0db6 0x39c2e7849d0b02 0x39e1128133133a 0x2752099c36d1aa1) (w 0x272a112c30d060a 0x17f46ae449d8a32 0x294439b45818896 0x20762be84668b9f)))) (q (q (q (w 0x1b6241ec7310069 0x15dc5fa48eb8c4a 0x29460c98d8691df 0x1b62553c4491745) (w 0x2e6e1e78b578c66 0x2f0e04280830cfd 0x2f9a5f1ca5f0edd 0x31625a7cba3169e)) (q (w 0x316663a8c578326 0x31863d38a5f18ad 0x2e32658c241075d 0xca406d4b8d860e) (w 0x1de63bc887a81b7 0x335e437877b0a45 0x341629d853d1a65 0x1d2a699c5fb0d01))) (q (q (w 0x8841054d5181d6 0x157436b420b82de 0x355632385a49aa7 0xaa6cbc55d16a1) (w 0x15f45294d998016 0x27c14d82b694a7 0xb7412a82de9b3f 0x134c09c8a369b47)) (q (w 0x36ae0a280c69b4b 0x1d326e1c6fd1a29 0x20ac33c474d866a 0x17ec12a824b1672) (w 0x1c544984dd18c56 0x374e5e1884918ea 0x4346e88a551b49 0x1aec36c822d088e))))) (q (q (q (q (w 0x2a2c2c48b450d72 0x211463a8ad7155e 0x15d42fd8849108e 0x19da223c0270c56) (w 0x18ac2fd844708de 0x1622223c62b1ba6 0x221463a8c5d094a 0x17ec22386d71106)) (q (w 0x65a223c62b0aea 0x1e6c3c18281147a 0x9240868a550e7e 0x19e4116816d094e) (w 0x1dd435c86bb1786 0x2a2c2c48b451672 0x31d46018ad718ba 0x17ec4418881110a))) (q (q (w 0x1172086c62b0aea 0x11be2698281886a 0x297c43b85670d71 0x1c8c3f4846f0b12) (w 0x15d42fd8bc30cee 0x9c36c8dd10272 0x43436b84d3088e 0xc94172446f8c56)) (q (w 0x1f6c281844c894b 0x1ae421a8dcb094e 0x211c63a8ad70b12 0x111c269846f1092) (w 0x43436b85750bf6 0x159c33b44478c56 0x165c3978c031092 0x18ac08686d7088e)))) (q (q (q (w 0x119a086c5fb0aea 0x130a223c57b0532 0x634526446f870e 0x140e24f844c8987) (w 0x2faa2b3c3f106c1 0xad2397c6dd10fa 0x1e0e2c587758d42 0x104a3cdcc750f4a)) (q (w 0x315a0adc38502b6 0x211a3edc57717c6 0x2d165f58a4d962a 0x36962bb86250b12) (w 0xe0c18281930f35 0x93c0b982089ba3 0xb6c09a83d8849f 0x2a3c523859905be))) (q (q (w 0x32140d7881f0706 0xf6614a85751836 0x374e1b1823506d1 0x17a6eac11706cd) (w 0x2f626ebc3ab075a 0x50c0b44bd9832a 0x376637a86ae8287 0x1fda6edcbf510dd)) (q (w 0x11145274ddd84fe 0x37860548ddf8896 0x15c23e8bfd0901 0x5a200fc01f0032) (w 0x2ff607080dd027e 0x21ca6f1c5b31179 0x236c15b4de584fe 0x379e62e8bbc91b7)))))) (q (q (q (q (q (w 0x369e00d80191b4d 0x158c2b083e900f5 0x37ae13f81e09bd3 0x1c4a6f6c3450d5d) (w 0x2ff26f7c5790af6 0x37c6029801b0032 0x64c5edcbdb0d4d 0x37d6353881a9be7)) (q (w 0x22626fbc3c305b5 0x6c00c80cb01b2 0x1782065c153016a 0x33ac36c4df9842a) (w 0x156436b4ceb87a6 0x41c2054dfb8c62 0x32c2064dfd8822 0x339e1e88ce68197))) (q (q (w 0xa426bbc3bb1aed 0x15f45634dff84c2 0xbbc0f94e018c46 0x227433c86a704e2) (w 0x2fd4700884910be 0x15f400c801d10aa 0x22a414e8e038bd6 0x3431088a507c2)) (q (w 0x2446081d70ff2 0x1ec32f86550cc6 0x381e1c783609c0b 0xa7414a87f51142) (w 0x22947018e098012 0x86c0eb86211c0a 0x3433187f900aa 0x197c46080090caa)))) (q (q (q (w 0x11ac33d4e0580f6 0x16fc0f988b104e2 0x20b41a0859703f2 0x119c530889d1092) (w 0x6400e8e0110aa 0xa74138c5eb0afa 0x1bf437783e11152 0x18844528e051192)) (q (w 0x1fe432a800d09d6 0x2304004866303ae 0x1fd2235c07b0cbe 0x2414e8e0907c2) (w 0x381619b82c4913b 0xf84704c39506c1 0xc0457386a69c17 0x9c44644ae7835e))) (q (q (w 0x1fe400688a51c06 0x230444e86210012 0x99c332826b0cc2 0x9c6452846b0cae) (w 0x206a235c5151169 0x74702489d8a2a 0x1bf464548c18036 0x238c51a4e0387d6)) (q (w 0x1be437f883f001a 0xfac17b85630dde 0x241388e031036 0x10841634e03914a) (w 0x381600d801d058a 0x1c8639087c30715 0xfac2b18e050ddd 0x9c61388e031142))))) (q (q (q (q (w 0x206c3e1c515198d 0x2437586fd1c07 0x1bf43764e0584e2 0x383e235881a9c1b) (w 0x9c600482711c1a 0x9c2706c4370925 0x2022138ce051bd2 0x37a640d83350a42)) (q (w 0x2400e88c1058a 0x36ec3f848c18036 0xf3400488c11016 0x9c446888a9114a) (w 0x20fc3818d7e9017 0x331a405c0091016 0x2440588c18a2e 0x35fe0048cc69017))) (q (q (w 0x202e004880b1c1d 0xd8a6ddc14501f5 0x1b6c29383b501c6 0x244714e058aaa) (w 0x129e25386b891c7 0xf5416e81370db5 0xf5631d8742826f 0x384638385b90d65)) (q (w 0x3400f810d1bc5 0x7e1a180091c22 0x7c6f1c5171011 0x23440048513101e) (w 0x7e23588c904e2 0x331a138c1931505 0x153200fc009003e 0x1c0c366805300ae)))) (q (q (q (w 0x20fc1ca846b1192 0x7e4058009003e 0x334403d826706d1 0x1bb437785610ac6) (w 0xf0c3fa88d10dea 0x14c00483b5076e 0x202e00f88ad114a 0x2e3a460c0091181)) (q (w 0x150415b87a510ea 0x86a668c383014e 0x1ee133807b0cbe 0x2e6617883b71731) (w 0x102a6b9c3811ae5 0x38560ed8e138706 0x1f3a70bc26d07fd 0x1ec37947258e4a))) (q (q (w 0xed41db87f506c2 0x22b445280550012 0x2edc16c407b803e 0x1e94603872d056a) (w 0xa54178887510f6 0x22d43fb8541171e 0x22644528009068a 0x7c45683831182)) (q (w 0xb643d6881a85b3 0x246f880d9016a 0xa54178801b0032 0x22b44608899114a) (w 0x20fc1d9807b003e 0x5a415380550012 0x377203dc01f00a6 0xe9c6f8800d068a))))))) (q (q (q (q (q (q (w 0x102c70788ad0012 0x22b40048c070fa2 0xb7405a80d885b3 0xbc400d801905b2) (w 0x229414a801f115a 0x165a16cc8c11132 0x202c70747ad89a6 0x14c0b4800905b2)) (q (w 0x1b3216cc07b003e 0x11ac46486f50a9a 0x14c02b82d906d6 0x142c06c405780f6) (w 0xda203dc01b0032 0x1ec02b42d9842a 0x226400f805302d2 0x15543f840579182))) (q (q (w 0xb7460388830db6 0x6c00c80d9016a 0x230444c829505e2 0x23441e1805302d2) (w 0x7c45688a500ae 0x346c07940578012 0x149c5cc843b012a 0xb7416d81770a46)) (q (w 0x21543df872d1ae6 0x220444487a5180e 0xf0c2aa8b6d1106 0x22b4178888f001e) (w 0x54c09288a5052a 0x6c06c87f10a5e 0x30445a80090032 0x7c460889900ae)))) (q (q (q (w 0xecc37a8df4801f 0x154029800906c6 0x20fc37a889c80f7 0x2b5c03d88a9189a) (w 0xa9c3e887cf160e 0x4f445688a505e2 0x22d400487f10a5e 0x50c00788d10dde)) (q (w 0x3640a08053003e 0x226406080190036 0x1fe21d9c0571182 0x219c32c8a65167a) (w 0x1fd41b4807b0436 0x1bcc31083b31732 0x115400788d10dde 0x50c0a0813d0a22))) (q (q (w 0x6400480d902a6 0xa9c02a80530036 0x1d445688a505e2 0x230444c80570182) (w 0x1924388400f803e 0x14e05187408033 0x352a02ac2270815 0x13d433f405786fe)) (q (w 0xdac065407b84fe 0x22b400d801d058e 0xb7400788a1003e 0x231440440cb914a) (w 0xb14163833d06d6 0x1c04592413d9192 0xece29c86bc8287 0x2a5c458851b1169))))) (q (q (q (q (w 0x1fdc40481af117a 0x74162833b067a 0x3c450801b0012 0x37d445282db034a) (w 0x2406587d1160e 0x21a4353813c8197 0x32c60387b50fa2 0x22b400d8009003a)) (q (w 0x32e00788a1003e 0x3c45082ef11fd 0x378a065c0cb027b 0x1a9c464846b867a) (w 0xb1409e8875160e 0x2400d801d116a 0x238c5f8800f1142 0x1fd4163839b107e))) (q (q (w 0x2400e80cb076e 0x7c45688a50036 0xb1a00fc00f1142 0x6c00e86bd06d6) (w 0xb12065c00f1142 0x2c1c35388c908d6 0x6c00e80cb10ea 0x2409e800f1142)) (q (w 0xb1a065c009198e 0x6c00e813d8736 0x20fc47180ca8037 0x7c14e87f50036) (w 0x2400788a1114a 0x6e1508466801f 0x1f3a00ec6230cf1 0x32e35d801f95ae)))) (q (q (q (w 0x2cda235c26903a1 0xa4a3a0c3290186 0x4b436d47f184be 0x1c0c356412d8256) (w 0x20fe6d3800e9017 0x1b62447c6f70ddd 0x6440f048a18c6a 0x65415e427984f2)) (q (w 0x118c23e48a586fe 0x2fac60f840a9153 0x196437648ad84fe 0x22d632e8df89163) (w 0x20fa1a9c3531529 0x3c28b88990662 0x246bf889d1afe 0x3e1978ce08013))) (q (q (w 0xae241fc32705d5 0x32ba44cc18d0532 0x293a45ec32707b6 0x1662460c1910312) (w 0x130a12bc1ad04ae 0x1b0a261c44b088a 0x5cc0db48c58706 0x1b3409082c2836f)) (q (w 0x206c19b87031193 0x1f4a40dc3ad0f86 0x11ec39e880f1bce 0x1fdc13f84510a02) (w 0x1cc19e833b1012 0x24006802f0052 0x18ac27a8c408fef 0x16d42df87f9101e)))))) (q (q (q (q (w 0x67c57581fb0fea 0x1fdc16182c10226 0xffc42b82930786 0x1c401488111036) (w 0x184430985e900de 0x29141d6860b001a 0xb454d884d0f96 0x67a149c0090056)) (q (w 0x1fd616182c70676 0x1bd436687f78242 0x29141d686130526 0xa4e70180090f96) (w 0xbdc14a8a690d4d 0x244648b129023 0x1f2c38283a50d96 0x232608b80fa9037))) (q (q (w 0x206c468c3371bd1 0xe9408e86cc9037 0x238c468843291c7 0x119c43048e3874a) (w 0x187411f82c091ff 0xd3c40d86cb0982 0xe9446887cb11c6 0x1f2e1d286cd0012)) (q (w 0xa4c11d84c10c39 0x206c1d28b530d96 0x1c0c70142938f96 0xbcc1ec42938526) (w 0x18760048a5a87b3 0x29623e5c0091489 0x2402f481b8012 0x23460048abc80bf)))) (q (q (q (w 0x1a32471c0091625 0x24678468d8012 0x235e00488d6948b 0xb2017c009005d) (w 0x24039402d8012 0xae004802a80e7 0x1c2037c00900dd 0x2430d40718012)) (q (w 0x29660048d188c37 0xd3a52dc0091b11 0x246cc434f8012 0x260048dd694d3) (w 0x265254ac27d14ad 0xbc416d4abd8c46 0x2c4044b13852a 0x18845824809922e))) (q (w 0x2c961e68a4105b6 0x29ae3538a6b1745 0x2e8e00d829f0e35 0x163e00b80150b1d) (w 0x275c4e28be11361 0x4b41268a36976f 0x1a7a5f0c6d915ea 0x34fc705051a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8053252101),(3,15089733908562725355524),(4,1139522868595826832),(5,927837191689978000),(6,16107454576),(7,1153058409979240617),(12,77682892884760977926348992),(13,229254751510547),(14,13577312604388932247600),(15,3121473),(20,1327241),(21,1327255),(22,1368226),(23,1630370),(26,145140366901257),(28,92369178460297),(29,109961364504713),(30,13423149193),(37,15089778950057228369924),(40,1810577),(41,130869356158494408572059667),(42,96716463925156082222473253),(43,93089686439286748240781353),(47,112161730035856),(51,14942214005766452543494),(55,1327263),(56,1433762),(57,1695906),(61,13577312605486161862697),(77,15384809751750262292499),(82,93091900048575593386844185),(85,10182836931263069331474),(86,10182981046451145187346),(88,10470228117),(89,12080873621),(93,1252017190694215698),(94,3137917),(99,100066162573463),(101,176480005750844),(109,869295344135118996),(115,139650057699387),(122,9371756729744878952501),(134,69827377897575),(135,124522753891449939326877716),(136,77378373754336014710841499),(150,210015244001311),(153,792315779695403474408115183657),(155,115463853326510728799469599),(157,129660762420795607546544150),(158,1139513522209980564),(161,139104932995303),(173,96718677547953526690521113),(176,93090424327064095132295193),(179,88521290514584),(180,105563922088092),(188,136905372541112),(189,128451984121095870547787811),(195,14056689230934203318292),(203,10773132750418941878306),(206,106115422822484),(207,94569275629730),(208,98967590576290),(209,98967590600869),(219,10847144907794861588519),(220,75264524466445938166767680),(231,819750800968704162),(232,1035923583082487970),(233,1035927981128999074),(234,1035927981531660455),(235,1035927981531652258),(250,9298082356639026282652),(256,1121527164601696263),(261,1342130966160039973),(268,837765199746654375),(271,1342104578082299938),(274,1116998264529788969),(295,1342104577746755623),(297,1252017190694215701),(299,886454532439454422123831173156),(312,4612194979067524980777),(313,106180727463770712962270805918442837819396),(314,500914421684394344904658361086213282119684),(316,10920765256401179451430),(320,1468216364308684869),(321,11216124826914795126824),(322,11216124835161333678124),(324,3136239260595223175193),(327,864788446912544936),(328,1080961229026328744),(329,139101174407330),(344,130857387548838),(358,1058450378654703779),(359,16712007737),(364,1058450378587496602),(396,210564866211932),(397,11363460092572981239833),(398,1612349146650714147),(423,9445872505650249171088),(424,36573806351875683616440361),(425,4612100382032457539620),(429,17046683769),(442,17047683198),(456,136904701313193),(457,140754200043689),(467,140204713124081),(473,1711436583985127484),(490,963155738054457713162245505030),(492,20771479613850703618447147105358315526),(515,11806208975238779543577),(522,8633941019887496151101),(526,1663173),(530,1720444883825385566),(547,27984830499),(550,11953868503918762827842),(551,1638597),(552,1671365),(553,13691846853),(556,4685936919366223913033),(558,1468216364308684866),(563,27985199154),(565,1035932928931324066),(567,208915598319661),(580,12080586804),(590,105561237037120),(594,1121500773102297254),(595,1711436585125912645),(597,118780983586204341577580548),(598,128452353245149422426865732),(600,10805797016),(609,1724175668055445663579429754945540),(613,2892097),(635,12396716465226540220488),(639,114912791191752),(640,131955422773452),(641,11953868503369007013954),(666,1558297154224087069),(671,14499559723433250127876),(691,1148521271623344298),(695,1053911039865626708),(704,13134590733973505613865),(711,23891640325),(741,208915598368813),(743,115708633757849303062952971453800430747652),(748,7343049350197241128486661276581930),(763,9150620958301275152491),(764,517250301749835605489713145393023891324932),(769,1711436585461309485),(772,2515296122368746694291070814126084),(780,138554573168874),(781,8781708629464333967504),(782,9335119983614021296272),(801,2271904730338006148787891343589382),(833,869295895434485913),(838,101167217803416),(847,76473450484245892672528553),(849,28991832114),(858,1153058409375342745),(871,1720444883825385563),(878,14093884489946221781051),(905,14351864145614343290884),(906,13134644792563941941321),(907,14499438098204019703812),(908,1769969080590188548),(909,14647012050793696116740),(910,10293580449398241935364),(911,14942159955973048942596),(912,1541621604640814286542195166150660),(913,15089787958356128956422),(914,1445724206037213237),(915,197370860912734),(916,19932323896),(917,11275280424),(918,3547457),(919,314470926191660839755829436457),(922,3252489),(923,14315015698961427202052),(924,1076469725167599760),(925,14610163604140780027908),(926,11806208975237974138905),(927,14942204997467551956996),(928,106115422937241),(929,14351918195407746891782),(930,3416427),(931,14610172612439680614406),(932,15532383704339938705427),(933,129660688624812113319378964),(934,869297544567750809),(935,130869614444426742494085140),(936,126033911165968225795260436),(937,130869835760325128897200163),(939,3219733),(940,3252501),(941,208915598368797),(943,3252503),(944,14832730301),(945,3449113),(946,3219739),(948,96718751605150747711578137),(949,126941195970631135958483012),(950,126034501605920164077453380),(951,28454961202),(952,28723396658),(953,3514715),(954,11363640238757300838436),(955,1582186419313723367543556622385158),(956,3121467),(957,3383643),(959,3219749),(960,3252517),(961,107605761626473150496022564),(962,3252519),(965,3449129),(966,1085498367583789222),(967,3547433),(968,3186987),(969,3219755),(973,15532644931812305838116),(974,9445818463007429746864),(977,1024093),(978,3449141),(981,3547445),(982,13208364209366475989071),(984,1153060609002922172),(986,3547447),(987,927840490963058740),(988,3383611),(989,3416379),(991,3416411),(993,1327225),(995,210564866211900),(996,3350847),(997,1139541013624488080),(1002,15975173135897138233376),(1003,3219787),(1005,508965585322131497),(1006,8523604052),(1007,1810629),(1009,127558852591727),(1011,193140409413007307542351708166),(1013,3187019),(1014,3318091),(1016,1080969476504428716),(1018,9187325324954648723604),(1019,75263786578667493039292573),(1020,15436365926),(1023,136905372786872),(1024,3416405),(1025,3449173),(1026,2924885),(1027,2924855),(1028,927837191354384408),(1029,1139547610493231288),(1031,13423099976),(1032,544968543952085028),(1035,34156139324222143325405216),(1036,3514721),(1037,8781708628913437245584),(1038,229255355883570),(1040,208915598770267),(1041,202868419051582),(1042,196271349284926),(1045,3023207),(1047,77378373745326615895974041),(1048,7416419872882147139734),(1050,3383659),(1051,15532428756830967447588),(1053,3481963),(1054,213310087823369),(1055,7121298996997744017558),(1056,196271215050844),(1061,1139547607875887249),(1062,12215140406),(1064,29620748841097194157408264),(1065,20871659570),(1066,28253634610),(1067,12886229056),(1068,1139516821147672730),(1069,1603350193733214249),(1070,102262970753082),(1073,1121502422638174372),(1074,31132238202054700417024041),(1077,11806208974138462511129),(1078,130857655943341),(1080,1139547610761666747),(1081,96716463916148333144834089),(1086,3137905),(1087,1387144423317872681),(1093,1720444884026400823),(1094,128651249950725),(1095,1148557009375445182),(1096,136904701452472),(1098,98966248038452),(1100,1387139475112747028),(1102,16644325461),(1104,1720444883825385534),(1106,11363487114170745593876),(1108,1044962120633450632),(1110,61150978811081671992676506407816069161),(1112,1153061708111863998),(1114,1062978720179380399),(1116,828761848514101396),(1118,1040437629345521833),(1120,1541626550355567458638367574507524),(1122,14020088505352482988085),(1124,14832353435),(1126,9187311813598091051032),(1128,1139522868864327824),(1129,17613853160288775911932482322849480708),(1131,15973802146),(1133,37782916629923850497703956),(1135,4612194957624632320041),(1137,1139543212781961360),(1139,1071986469458288813),(1141,1720444884228071486),(1143,27716837426),(1145,819747501359243321),(1147,106115154305177),(1149,13423018105),(1151,25300844594),(1153,13577366650333239763017),(1155,108208232837426736717086790),(1157,139651399745662),(1159,1720444882952609847),(1161,131957099831405),(1171,5050896932123179745900535332642960),(1179,113261375897690),(1297,864790092622274615),(1298,864791196093849657),(1299,7084396501100978446393),(1300,6715371514092491055158),(1301,7084369471803746623542),(1302,7084369445960928378933),(1303,1044962120431902883),(1304,544989435344117810),(1305,3121509),(1306,563016481458847800),(1307,14462598659850004201478),(1308,1582191371073917402547305542893572),(1309,2089281327771555914135819929124868),(1310,1711436585125814325),(1311,1711436585461358645),(1312,1720444884026351671),(1313,869299194237984922),(1314,1085497818096042128),(1315,3383607),(1316,3088695),(1317,11437553315291949621270),(1318,3023205),(1319,1541626551262151142884897198227460),(1320,1333096279584350225),(1321,1612350796187099174),(1322,14499483139698522718212),(1323,1582216129875072045039775274549252),(1324,9445872505652396957840),(1325,15503646887),(1326,93695551328666912121307177),(1327,3481957),(1328,59380205125682),(1329,140203705983135),(1330,3481959),(1331,2941239),(1332,927837191354376336),(1333,544997684500004920),(1334,1148557009375445199),(1335,12214411318),(1336,140754468577483),(1337,202868284817500),(1338,13245014472893621649444),(1339,1630363545428901930),(1340,1148554810352320734),(1341,1153058407294771353),(1342,14056914439506498437162),(1343,1630371791967707210),(1344,1085496718316355754),(1345,563012082405703716),(1346,1630365194897940522),(1347,1071985917487964323),(1348,486447589332951090),(1349,195720318345252),(1350,927846537807249552),(1351,3383655),(1352,2941237),(1353,255045269358160792482652389396),(1354,153820591362847165308878712191096675418116),(1355,136904701452454),(1356,1153060608667033781),(1357,1121496924677259414),(1358,195720318378052),(1359,127558852616358),(1360,1121528813937238197),(1361,572015983461122098),(1362,140754200043703),(1363,1603343596932210761),(1364,1139547610493231287),(1365,195719982514212),(1366,208915598630972),(1367,3383679),(1368,3137913),(1369,2924853),(1370,136904768397481),(1371,139104932602040),(1372,3514709),(1373,4464364296557258113044),(1374,8633886936558853742644),(1375,140204444623080),(1376,127558852329583),(1377,869299193969549462),(1378,210015244476478),(1379,4058747620857481674793),(1380,1040432681274597526),(1381,1148524020402397338),(1382,1400655222199984169),(1383,11474127037969012654088),(1384,3137833),(1385,14130458184583188086792),(1386,229256563744828),(1387,3416445),(1388,1153061708514517182),(1389,1153058409308233897),(1390,2531625),(1391,20737441842),(1392,3481897),(1393,1711436584052072507),(1394,1121500773102297238),(1395,4464607518428148195369),(1396,1724940787072729136),(1397,1139515171880214682),(1398,77380587377136758183862432),(1399,131954818023449),(1400,1603350194404778020),(1401,14094177265709348806750),(1402,210015244378174),(1403,136902688022697),(1404,25569468472),(1405,1148554810352296158),(1406,544992184458739750),(1407,136905372475573),(1408,25703686200),(1409,572023680512016440),(1410,130857387474983),(1411,3449209),(1412,2629943),(1413,127008492822678),(1414,140754200436937),(1415,197370860912702),(1416,136904768495785),(1417,11437274093764252966950),(1418,3416421),(1419,572023680512278584),(1420,3416373),(1421,140754200043701),(1422,117270379583413225064333340),(1423,210015244394575),(1424,2629941),(1425,140754199961781),(1426,7748648061242066603105903297617970),(1427,140204444623079),(1428,194072326029406),(1429,130857454854345),(1430,1153061707843354831),(1431,140754603008207),(1432,2924841),(1433,1148521271623344282),(1434,1071984270166646953),(1435,869297544769233046),(1436,1612358493171146790),(1437,196819494158374),(1438,196819964190790),(1439,1612358493171146822),(1440,3121461),(1441,1148524020133961878),(1442,13171484235866900537385),(1443,37782326334113491792052260),(1444,855787295844130979),(1445,10921224623562902765576),(1446,9371950397727291424935),(1447,572019282264440900),(1448,1720444883556876367),(1449,1153060607593291957),(1450,132506722296015),(1451,1720444884227702831),(1452,98959737905157),(1453,23892639749),(1454,1711436585461309493),(1455,1711436585461358651),(1456,77682855991273379860054185),(1457,122059683864726),(1458,828762948092846230),(1459,846777897163481251),(1460,136904768397465),(1461,140754199945369),(1462,1720444882952658999),(1463,1603418372179566597),(1464,70124486727690471777525896),(1465,1071984270166843593),(1466,1139516820946329748),(1467,1153061707239137463),(1468,77380144830941916288123055),(1469,13135135749246232125508),(1470,13423263798),(1471,869299193969451174),(1472,1085495069048692899),(1473,70126220762173494508462216),(1474,1117025214779031651),(1475,57491281268285738268900803298793144324),(1476,563009333626634308),(1477,4612172461069388390473),(1478,93090424349585941761245209),(1479,1711436584052072501),(1480,208915598762076),(1481,1071983718397690025),(1482,11363739320698083385380),(1483,1612380483202375778),(1484,11806208973589176557600),(1485,1720444884227678255),(1486,11806208971939909074975),(1487,11437260579666835972118),(1488,1603343596932317252),(1489,1032561982267463007473930125316),(1490,109411956125732189210689610),(1491,38387453335714659312222246),(1492,101167217803325),(1493,208915598762044),(1494,195720251088973),(1495,13208332681418425950249),(1496,208915598770261),(1497,93694149362606511313272854),(1498,1603340847549096009),(1499,6288170956947120013103123057229862),(1500,1612420065151172646),(1501,1612358492768493606),(1502,1657386792527667248),(1503,1657386792662171721),(1504,1121499673590669476),(1505,202317723713553),(1506,11437260581316170539030),(1507,196271215042620),(1508,231454446207012),(1509,209464213651492),(1510,13208440772759500111942),(1511,59380204978212),(1512,210563725279268),(1513,1148557009375559900),(1514,1148557009375559868),(1515,1720444882751332411),(1516,1603340848152879149),(1517,544994935116857380),(1518,1044962120432017571),(1519,1071983718196240547),(1520,970660447901263577446470516742),(1521,23958667314),(1522,210019539738718),(1523,1720444884228071518),(1524,11364045560524539576356),(1525,13577312605488510672937),(1526,1144042956669296749),(1527,89464679908407982143356936),(1529,7261719205093239598752198172622903),(1530,27716763698),(1531,227055728255029),(1532,94903075195733588503314458),(1533,1612349146650828835),(1534,7084378472408079827080),(1535,1531305793096949828),(1536,14094177263506634293307),(1537,3449191),(1538,3137895),(1539,3449143),(1540,3137847),(1541,38386863053415099488682022),(1542,13208364209366475661353),(1543,93090424309049696622772249),(1544,136904701452433),(1545,136898929279061),(1546,16644186197),(1547,9335174030111373320337),(1548,13422960761),(1549,1603340847884443689),(1550,140754602672239),(1551,140754602025023),(1552,111230621285991657998114864),(1553,14093884491596361588791),(1554,140754467790909),(1555,11363464596172743024676),(1556,1612350796187099206),(1557,11363464596172608782377),(1558,1121496923267866760),(1559,136898928885784),(1560,77682855991273380330143927),(1561,563016480049299512),(1562,563016481123303480),(1563,209465488818270),(1564,4686036005156035477596),(1565,210564866080828),(1566,131951127142509),(1567,128650444644436),(1568,38387564232380472663433271),(1569,37782326334113491792052265),(1570,3121511),(1571,864791192536604731),(1572,633902378027508740759324074090),(1573,15436677222),(1574,1711436584052023349),(1575,11437274092115052650534),(1576,1187961),(1577,1711436585461702748),(1578,1148557008100139191),(1579,1603343596931948585),(1580,1896077572711030825),(1581,1720444884026400827),(1582,3481969),(1583,9482495753630502002852),(1584,1391674414445535273),(1585,572019281996005426),(1586,3023169),(1587,923343489412317364),(1588,77380587593284797527351399),(1589,1148557009375518942),(1590,210019539738734),(1591,1657393389933281360),(1592,136905372786881),(1593,140204444229816),(1594,3449189),(1595,128651249926237),(1596,4612194985665668808784),(1597,1153061708111864030),(1598,13577312604387119996969),(1599,1148557009912447198),(1600,1148520721598955670),(1601,7084378473507591471240),(1602,32644797429120939409686569),(1603,13171227492750291402760),(1604,15705358435),(1605,140754602672287),(1606,140754602614943),(1607,11437274092114985426982),(1608,1153060608667033787),(1609,1157531219791372454),(1610,4685968447310783823923),(1611,109963645722682),(1612,102266795630643),(1613,131957302050973),(1614,13423296570),(1615,109964048375872),(1616,13423345728),(1617,1040435979809480854),(1618,1153061708514156719),(1619,12986931216839401283609),(1620,14094177263506634424379),(1621,11585127268431583174682),(1622,1896075923175522342),(1623,1040435979876753577),(1624,8744621485983115149468),(1625,1085498367583789254),(1626,2679109),(1627,1058450378654703791),(1628,11363460092572981370921),(1629,3121521),(1630,4612194985665668546608),(1631,196819964190758),(1632,1071983718196175011),(1633,131949784834132),(1634,10201538644),(1635,1327188),(1636,1153058407294894249),(1637,139646433468509),(1638,563012083210747952),(1639,905298297328558149),(1640,37782068102214457995182105),(1641,1053942376752324662),(1642,136902688047273),(1643,1715923141249425482),(1644,1711436585461702747),(1645,4169459615997574643762),(1646,1153058409308160169),(1647,4686036006805235810396),(1648,1153058409979248809),(1649,13422764116),(1650,1711436585461702716),(1651,210015244214303),(1652,210015244181535),(1653,115463853326510728799469615),(1654,7416419872882147139732),(1655,208915598319645),(1657,1004407183126257823),(1658,855787295844081823),(1659,96718677547955176495046704),(1660,1044957722989633672),(1661,136347831435357),(1662,11437260581316170539046),(1663,819754099503210553),(1664,1693453527530406009),(1665,864790095776915513),(1666,172884213469760300553041749172905796747268),(1667,1582171564033141253508066162376710),(1668,15435849812),(1669,229263610118194),(1670,495452587550982185),(1671,12064467880474358890500),(1672,25703497778),(1673,4685914399166714798130),(1674,140754200043673),(1675,3456766604104390090580079209756419800803966982),(1678,4605253625684767295239665572372161529819217924),(1679,229254751543349),(1680,34155954726159423440871465),(1681,140754200355017),(1682,123875410563966681466545386598760192196612),(1683,140754199961753),(1684,36573806351877332951031849),(1685,96718677547956825963823129),(1686,1153058409979633848),(1687,109963243069492),(1688,206716306628649),(1689,1657393389933035568),(1690,1657421977235603536),(1691,114912656949447),(1692,13577312604386650234921),(1693,228706942304350),(1694,12214804534),(1695,96718234826099056934559785),(1696,3137857),(1697,4683302148164768178864988335905138314336845828),(1698,1080992566852010065),(1699,13208440772759499759657),(1700,11806425149670160670745),(1702,1085496718383702214),(1703,104465954168985),(1704,1062180362358285082164988190740),(1705,1720444884026613839),(1706,1085496718383702182),(1707,4665206772184756009858194104090628),(1708,13577375657532561645641),(1709,1693459025088544889),(1710,1603340845535633449),(1711,138548666662985),(1712,202317723713613),(1713,109962437763112),(1714,13423018068),(1715,92367097372725),(1716,1720444882952659003),(1717,109961364021272),(1718,138546988941407),(1719,14093884491596093153335),(1720,16643735637),(1721,93090424349583742737989661),(1722,28253675570),(1723,11806208973589243666463),(1724,12885426201),(1725,231454378844210),(1726,12987016786332638355488),(1728,8486367034861421453376),(1729,1603340846676647972),(1730,136355146301539),(1731,1333096278779002897),(1733,9371810780636921716795),(1734,8052849504285466541877236003528728),(1735,138548666662997),(1736,132507124949193),(1737,98966247743540),(1738,8855473082259450224692),(1739,1720444883556851791),(1741,4612100382032457539625),(1742,24092885042),(1743,11363464596172608577555),(1744,90069069184355891866329122),(1745,11437233557518980341782),(1746,38387564223372722847621161),(1748,1153058398099668999),(1749,100065961246871),(1750,2629947),(1751,15384863813639971684378),(1752,9150512897751291920504),(1753,7600842277073078845480),(1754,1270064574820999191),(1755,1080990362929848404),(1756,855785096552505507),(1757,10470252695),(1758,8154289629232989634696),(1759,130857723322443),(1760,1333096279584350215),(1761,140204444229785),(1762,11806208975238712434713),(1763,279798931323641768027426439172),(1764,138551887888469),(1765,1765453939715137602),(1766,136905171460297),(1767,1121523314298724505),(1768,15532721519394854182953),(1769,104466155413658),(1770,995398884292640925),(1772,140204713124024),(1773,25569280050),(1775,1724175665335251888982071854546948),(1776,14124447072712326717601454937149063172),(1778,96718234826097957422948393),(1781,89464679908407982143356964),(1782,140754199847065),(1783,1751954682080706564),(1785,4464598508477295796265),(1787,93696436785893249061896230),(1789,210015244656719),(1790,11806208975238511067165),(1791,1080995314088116392),(1792,4169446102447027535913),(1794,115465181766875636000587867),(1795,869299194237984938),(1796,1139516821349032106),(1797,1148557006153932970),(1798,12175256455500821782597),(1800,1121528811856863416),(1801,96718677547956825762471984),(1802,6490680577825688097965428208623653),(1803,9372022455321329320094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475392,get4 s2475392 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475392 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2136491800b1099 0x1bb25f8c6fd15b5 0x1be43328cf187d2 0x346e1f586ee9a33) (w 0x16325dac6051769 0x1dd663a87a50eea 0x352e3e583ad0d99 0x1b34364839f11c5)) (q (w 0x4c40828d069aff 0x221a082c52b0a46 0x1cda683c5270ee6 0x1ae435e860106fa) (w 0x2d5e1258b568c03 0x17a120c24100bd 0xb046c4c3970732 0xb0408f82409b33))) (q (q (w 0x85c2f24241858a 0x21cc6d683549b4f 0xb9a439c3b7053a 0x26fa6d6c2e908d6) (w 0x375e4cf89c71a8e 0xd826eec5eb0ba5 0xa3434b4de38736 0x163435082b89bcf)) (q (w 0xd042dd81fa9bd3 0x21c0d281af1236 0xbcc6424df18116 0x17a42f88c489beb) (w 0x2e2a624c08d0116 0x2c3c5f94b8b8a82 0x19dc526858897e7 0x314a6fcc4f50892)))) (q (q (q (w 0x7c2064e038a82 0x386660185969c1f 0x2e2270dc5390d71 0x181435c4b898bf6) (w 0x387e2f8858a9c3b 0x19c4368836b0815 0x1c145a94e218bd2 0x389613f84129c47)) (q (w 0x19da610cc210815 0x1aea264c4c909ae 0xc9c6574e2786e6 0x18cc1e986d89c53) (w 0x28f46e888749c57 0x38be05a8ae49c5b 0x1ac254ac2771529 0x2cc0704e318662))) (q (q (w 0x1360448087009a 0x14ee29e853b14a9 0x24ca29ec1090819 0x8640f94e338a2e) (w 0x178436882bf0736 0x37e42f485eb127e 0x24ec335862b0aea 0x2bdc38685b5125e)) (q (w 0x3840268b6b156a 0x24cc7198917068a 0x1ac027806d00a2 0x1b4c0458089010e) (w 0x2caa027c66d0806 0x18ac49d80e18b6e 0xf0c36c8c190c42 0xbf4353885f155e))))) (q (q (q (q (w 0x222c49142bf928e 0x248c02782be9833 0xf0c17e8b02809f 0xd146078916857f) (w 0x6940fb81fb030a 0x21c17882951626 0x7de60387a50116 0x24ca581c5bb1569)) (q (w 0x2ad448f41f783ee 0x248c1e1888303ee 0x7de02789430b76 0x1b6248fc60b0d91) (w 0x7de49183c303ee 0x30625cbcb970305 0x251c17e8b019602 0x2db20fbc92303ee))) (q (q (w 0x38d649b8c198aaa 0xbf4353885f155e 0x1a4035806d1246 0x7ec0be81a09c6f) (w 0xc6460c4e3983fa 0x24de49b8e3b8a66 0x1c042f48e3d9296 0x251c2dd869d0d32)) (q (w 0x250c0fb86211c6e 0x1ac034806d009e 0x13e491808d0116 0x15d40fbc1af1959) (w 0x191c36c893b1106 0x1b449b4e378c42 0x248c2f4806900d6 0x208c5f549379296)))) (q (q (q (w 0x1b471e89229047 0x208a71ec06900d6 0x2fcc49d4e3f8c4a 0x2dc3a34bf38b5a) (w 0x115c06f871b122e 0x167414f82a1016a 0x301c6018df705c2 0x224043807d1126)) (q (w 0x38d203ec3c311aa 0x18fc320807d1106 0x24bc2ba81af17e6 0x16b435485b91276) (w 0x38dc34c869b0e16 0x17ec2f88943127e 0x1b44a589371c7a 0x234045806b00d2))) (q (q (w 0xbe41e184030da6 0x1f6491804f1236 0x1ac034806d1c69 0x304449744579246) (w 0x9fc7108bbd0e17 0x1441e18c171286 0x1cb44428c5d0c42 0x2c1c35389471112)) (q (w 0x246c17c84571106 0x224e03e8923009e 0x18ac4a1870118d1 0x2354449893a91ab) (w 0x220c58386a7128e 0x13c48d82f908ae 0x208a22bc07d1246 0x102c1b586d10bd2)))))) (q (q (q (q (q (w 0x14449182f90786 0x246c13f845700fa 0x13d43854823809e 0x208c3e98c5d0cfe) (w 0x115c027891b04fe 0x1f603e81431286 0x15d40d78b0f0b31 0x17fc39b470b8786)) (q (w 0x1f458089469047 0xbe422b870b1276 0x13e491804f1236 0x67a03ec3130d4d) (w 0x614160445782fa 0x15dc5d5858b06d6 0x38cc61748938be2 0x155436b49378596))) (q (q (w 0x2c061e386da927f 0x8a41414bf38ab6 0x251e62889469823 0x24ba027c04f126e) (w 0x1a742f485b91716 0x250c4a587070d36 0x22c310862b11aa 0x15d4027892b011a)) (q (w 0xdac61d86d891ab 0x2242188433076a 0x2a4465f49378116 0x64c6f88a91981e) (w 0x248c48d8917052a 0xcac1a083430f6e 0x1c1c49b82ef066e 0x1b408685411286)))) (q (q (q (w 0x13c495806b00d2 0x2a94200493791aa 0x2242188433072a 0x24dc4a587030116) (w 0x1ac034804f1256 0x64c548408b8da6 0x246c48b81af052a 0xcac1a083431246)) (q (w 0x212c3db808b05de 0x1b446a89371296 0x13c495806b00d2 0x1c1c586404f9826) (w 0x212e60286de8117 0xb7a027c04f1265 0x13c60a48d5959e 0x16bc6a6404f9266))) (q (q (w 0x95465f492388c6 0x1e3212ac6410db2 0xf9c5bf478d8c9e 0x2a46364894a926f) (w 0x5b62bd816d0b15 0x2b3e22485411711 0x1a32609c29505bd 0x1be45a94c1582fa)) (q (w 0x305e19d86ae96a7 0x1bfc617c3e10dd9 0x92c1414c518c92 0xf62125c40d0826) (w 0x31244a142838bf6 0xf66027894f0bf6 0xb925e2c3b71789 0x85c2f04c49837a))))) (q (q (q (q (w 0x37c61cd86d098d3 0x252a710c17f033d 0x253c37a86fb187a 0x2a4261ec947009e) (w 0x1442f48c3d07b2 0x38cc5b5891687b3 0x37b448b4a91928e 0x251a61ec9471c66)) (q (w 0x21244564e358d5e 0xd0c3cd892b0fa2 0x246c0c98e3505de 0xf647198917187a) (w 0x253c02886cd06d6 0x2a443db8947009e 0x1b403580691286 0x251c027894f074e))) (q (q (w 0x64c3cd887480a3 0x24ac48d8383118a 0x15041778343068a 0x38cc48b8933009a) (w 0x1a454887b707b2 0x252c4a3806d00d6 0x374448d405180a2 0x134462834510ea)) (q (w 0x1ac034806d0f6e 0x24ac1ec8e33122e 0x252c49985410dfa 0x253c4a380510dea) (w 0x143423d404d809e 0x24ec2ba8589087a 0x2345de892f0b66 0x22404380df07b2)))) (q (q (q (w 0x38cc48b833d0d62 0x24ac37d894304fe 0x13c4a780510dfa 0x15041ec8a73128e) (w 0x14437a894b1266 0x251c026804f129e 0x24cc2a083d91082 0x253c02886f51296)) (q (w 0x2e2a034c947009e 0x24bc49d806b8aea 0x1a448d85bf0b6a 0x24cc026833d0d62) (w 0x252c1ec8e33122e 0x253c4a380510dea 0x1bf4355404d809e 0x1460d28ac0809f))) (q (q (w 0x1a6116822903c1 0x1aea036c3c31625 0x15645a8408786f2 0x2361b98de48113) (w 0x29e05382f5056d 0xba21ecc37911b5 0xb92286c0c30646 0x14cc571484187e2)) (q (w 0x23161788c26915b 0xf3467e49178706 0x24ae1ca86cc9237 0x2a32497c00b0059) (w 0x2c46b4933809a 0x250e5b9893b809a 0x215e026800b10ad 0x1fe6026800b0ff1))))))) (q (q (q (q (q (q (w 0x140a10cc2630431 0x19642d54503886e 0x252e2be8bcc928f 0x334202bc30500ad) (w 0x15dc6ee494f860e 0x2a3645d8d5694e7 0x37ca3bbc0810eed 0x1b4c07a4a91861a)) (q (w 0x130e00a84c281eb 0x39a460c0151181 0x1a845d14ac18da6 0x152c02d854e96e7) (w 0x134089805e8a97 0x2e2e2fa8bd88a9f 0x3d25bdc5c716f5 0x17ac6d240f5854e))) (q (q (w 0x2b060ec8ac09747 0x1ae2592c29d1649 0xac1764bcd8f46 0x2c426802d17b3) (w 0x24ba613c04d0ac6 0x30f6135892f809a 0x7f2668c03703f5 0x52c39c4d57806e)) (q (w 0x17a42ef89129b4b 0x11fc25b84509bbb 0x19843764df388fa 0x158432f86ea9c67) (w 0x38de1fb8e329c6b 0x4ce43f8b210265 0x74271ec14d1879 0x390619783690302)))) (q (q (q (w 0x30a2721c1c105c9 0x12bc2804e459b3a 0x144c4ef4e4789b2 0x265c55e89929c93) (w 0x392e28b8960957b 0x2312726c5750b11 0x1345344e4f8326 0x35e66bc895894d3)) (q (w 0x394617d83b71a55 0x265a729c5fb1381 0x52c1fd4e558bf6 0xbc4182896e87f7) (w 0x39660c989709caf 0x24944cf88e90505 0x396e4e08971137a 0x2eca72ecddb0d71))) (q (q (w 0xa744c34bb385e2 0x13443214e5f9312 0x1b6c36b852304b2 0x35a2730caaf0ef6) (w 0x15b43a54e63817a 0x3c4050853506fa 0x1f5c38b821f0926 0x91c6e38a370f26)) (q (w 0x11140b7822109e2 0x2eb42c586770cf2 0x21e42f885771712 0x1dec62e887518ea) (w 0x20ec5428a7f10de 0x15b62a08b9110ee 0x1b82732cc371721 0xf34370c4671102))))) (q (q (q (q (w 0x39a65578c5a9ccf 0x1752735c1bf03f1 0x5646e34e6d83fe 0x39c608088d29cdf) (w 0x33b226cc4d909fd 0x195437544ff868a 0xc0e18189869ce7 0x2a7a668c5bd19a1)) (q (w 0x138424c4e758b6e 0xd043838ce09cef 0x1346a586c899c3 0x1d5e3ab875c9a97) (w 0x2ce273cc3c30dbd 0x32fa425c62b1096 0x39ee36f8c05980a 0x17fc21a8b730e75))) (q (q (w 0x16342ce82db0bfa 0x2c545478a471516 0x6140f087890f0e 0x232c2ba81af0582) (w 0xdac6fe8949121a 0x1cf44b4833d0816 0x9ac0e74b7384fe 0x42c3a18b1c9cfb)) (q (w 0x135409a8229080a 0x95c0f082b50572 0x32fc2ce82db05be 0x2a3c523878f0f56) (w 0x64c2c6881f1052 0x4d617981af0aea 0x33ca12bcc871555 0x99c3794405829e)))) (q (q (q (w 0x169258ec3f306c2 0x13417485a71b4a 0x36960268db299e7 0x36ce02687cb0bc1) (w 0xb0a73fc5411721 0x389a740c0af066a 0x1346c44e83803e 0x286c1e189d29b13)) (q (w 0x1bb461e82ec9d0b 0x36c60268db09d0f 0x387a744c32d1a9d 0x6640154e1f8aee) (w 0x3a3637c8c909d17 0xd9c1b081471191 0x1876026861c9193 0x206a3e5c04d0f95))) (q (q (w 0x13402f481b809a 0x1ce6026873880bf 0xe201dc04d0075 0x1344684039809a) (w 0x238e02688e291a3 0x249a522c04d1489 0x1340054927809a 0x186e026861a8017)) (q (w 0xd3a52cc04d14b1 0x134004434f809a 0x35fe0268d7e8013 0x9026ccc04d1b31) (w 0x69c6fb404d809a 0x152120c2f9053e 0x2bd43214055845a 0xf6c17246438db2)))))) (q (q (q (q (q (w 0x1bcc27385aa9d1f 0x17c453e4e918cc6 0x187a53ec5771756 0x122c52b4e93896a) (w 0xe7c1ce805e9d2b 0xd9c1fa80fa873b 0x51c07d4e9786c2 0x1bb274dc3671d33)) (q (w 0x84c0054e9d8cca 0x3a7e2fd88208427 0x1d0c51b853b0c01 0x180c36d8af50abe) (w 0x2abc5cd886115ae 0x1d0c300453b90be 0x18061e886031a0a 0x14ec30086311aa5))) (q (q (w 0x217c56b8aaf1736 0x15d456f453b90c2 0x1854004460190fe 0xb02301c6cd0d92) (w 0x2e6e1b586158332 0x2eea682c27f0e79 0x371a393c6350e4e 0xdec5274d53973a)) (q (w 0xd6415182a506fa 0x71449b435986ba 0x24de2dc8abe86fb 0x2afe2df832f0d61) (w 0x2c862058b210569 0x3a862f3886d0431 0x8ac5f081090955 0x384c2068a3d171e)))) (q (q (q (w 0xe0c3e888751106 0xe8c1d0805e8457 0xb0c05788e28743 0x28f605782c28957) (w 0x29a2255c6c70955 0x2f8665286ed0caa 0xd8a1eac63d07a9 0x130411d805f022e)) (q (w 0x8dc25883649c27 0x10ac08e834300be 0x13043818e13085e 0x12c6594857286cb) (w 0x29a2594c3f10de5 0xa42709c6630cca 0x7344a14ea38472 0x2b5c41049438b4a))) (q (q (w 0x2c402c819e9d4b 0x197c3794ea78d1a 0xfdc61e86f29d53 0x2b543e74eab94d2) (w 0xac256ac3731a56 0x34ae0e5800b0cc6 0x32ba756c27f1979 0x1e0439d4eaf8642)) (q (w 0x1a5411d828e9d63 0x29a41744eb38d3a 0xf94499831f07c6 0x53c136800a9d6b) (w 0x33cc7144eb789d6 0x3aee1ed83629d73 0x16ac32886530015 0x3afe1c1840c9d7b))))) (q (q (q (q (w 0x7ca760c0c51c25 0x7041754ec3850e 0x30c19482ea8383 0xed469f89bc85d7) (w 0x21c3bc83569d8b 0x1ce42884ec786f2 0x1bbc37583f91d82 0x34ac039893a9d93)) (q (w 0x34ae1fb83f90dca 0x328e651802d05d9 0x3b2469586f31d82 0x19943748c269a57) (w 0x24ea374cd2b0ac2 0x158c37486ed07ee 0x3302374cd2b0ac2 0x7341768bd90a1e))) (q (q (w 0x1b9c3718c2717b3 0x1ba669585610dd2 0x2d12613c01f1a7d 0x24ba764cc570bd6) (w 0x73a765c5630ac2 0x3ac6924ecd84d2 0x39be73784109a4b 0x369a767c6590de5)) (q (w 0x6647354ed18966 0x17c1d08a3c9cd7 0xeac30b86ca9da7 0xa342d881fa8757) (w 0xa1c1f184308c2f 0x39162be8e448863 0xf261e483cb146d 0xf2e0c9830503c9)))) (q (q (q (w 0x3b560a5814506d1 0x3b5e35c85411395 0x2c276ccc5712ed 0xb041638edb8672) (w 0x265c2bb8a909dbb 0x3b7e507897f142e 0x288450987271415 0x281c3938a0e9dc3)) (q (w 0xa5409a4ee39436 0x260c4d8899b026b 0x3b9648689491416 0x2842773c33b0581) (w 0xc7c16045f78bee 0x3bae39389ec9dd3 0x282c311857d15cd 0x286450989831362))) (q (q (w 0xa244b24ae7943a 0xa264e089d3132e 0x273c4c98dc512c1 0x15f42cc4eed937a) (w 0x37c08c80b29ddf 0x39c4e14ef181ba 0x3bd607389c49de7 0x270277bc19b00bd)) (q (w 0x271c4de8ef9821a 0x2a77dcef501ce 0x285277ec3f907ee 0x3bfe51089f71cfe) (w 0x3c0613682650bc1 0x244c50985eb1431 0xfcc1fa800a9e07 0x3c1e10881829e0b)))))))) (q (q (q (q (q (q (q (w 0x113a3b4cd410ed1 0x1741d8444f88e6 0x12dc229447380b6 0x14544fa445388ee) (w 0x35060868a1688ef 0x26e4784c51712ad 0x284c5d08a189e17 0x3c36382869a9743)) (q (w 0x288450d8577159d 0x3c3e4fb8a1513d2 0x26e2788c0e71371 0x3c560738f138a2a) (w 0x2752511ca231459 0x288e51189af05e2 0x1b6a516c1af14a5 0xce41614f179102))) (q (q (w 0x270c53589c09e33 0x1da46b44f1b937e 0x3c763838aa48ed3 0x3c7e4d982f71339) (w 0x27025fcc29717f1 0x25c2790c9bd0c56 0x3b1a6ebc9bd1bae 0x35045044ec7852e)) (q (w 0x1a9a6a0ca1f143a 0xbc2884f2385fa 0x36241634f258056 0x3ca63818d149e4f) (w 0x260a795c7031549 0x275c5058a191a42 0xb0a796c9c51362 0x1c345914f2f863e)))) (q (q (q (w 0x3cce78084009e63 0x282c50e8d291305 0x262a694c9c51362 0xd5279ac37906e6) (w 0x3cb23bccc4d0ef2 0xa747004f2d86da 0x48409182c69e6f 0x27dc45089ec9e73)) (q (w 0x145c4b54f3b93de 0x271a79fc9f71e7b 0x147c4ae4f4181ce 0xd4618083509e87) (w 0x1de27a2c6fd1635 0x2c2468247799e6a 0x3d260a58a689e8f 0xb0a7a5c51d1345))) (q (q (w 0x18d45074f4d866e 0x18945024f4f940e 0x10527a7cf4f0c56 0x27ba7a8c6bd1722) (w 0xedc6944f538a2a 0x260c4d889d70602 0x266a694c9c5143a 0x334c54e4f558326)) (q (w 0x145c4f94f579356 0x64c4b74f5992ce 0x3d761e689a49eb7 0x267a72fcc991cbd) (w 0x274a7afc9b50786 0x3d864e789d7021a 0x19aa7b1c10d1359 0x243c4d44f6580ea))))) (q (q (q (q (w 0x243c4e04f67937a 0x3d9e7b3862b135a 0x3da617b830f12a9 0x3dae2ef82670bc9) (w 0x235a7b6c3b71395 0x3dbe49d88d79982 0x26927b8c29d135d 0x3ac40cb4f6d9eda)) (q (w 0x44608a81109d63 0x25ea7b9c3831369 0x272a712c9cf1c4a 0x3dd64ae89771a92) (w 0x20fa6c0cd8113a5 0x26d2016c02b005a 0x21744e2483f8786 0x362e6c589c690bb))) (q (q (w 0x27b27bbc5ed0cf1 0x360436b4f798a2a 0x2fc5344d819ad2 0x3cd47b989889ef7) (w 0x26245c789b49ee7 0x323a79ac6bd1e6a 0x398c5714c8f835e 0xb0419e80b09cc7)) (q (w 0x15045054f7d858e 0x3cb679689d69eff 0x3e064e783b71351 0xbe460387d116e5) (w 0x21fc4c94b73876e 0x26227c1c97b139e 0x34844be4e5b9cb6 0x3e164e889ab140a)))) (q (q (q (w 0x1c2a0e6c1cd05c9 0x3dac3354f878c56 0x3c1c0054f6b8bbe 0x3e2612a8a569e0f) (w 0x2faa5e3cbc716f5 0x17c44e84f8b8c46 0x3e3e10b83689f1b 0x26a2672c38319c9)) (q (w 0x26b27c8c9cf0786 0x18945104f939d0a 0xa543ed4f959432 0x3d567aa89829f2f) (w 0x26144d982951c01 0x3d3c61b4f999436 0x7260e4800a986f 0x3e6e27384eb0b55))) (q (q (w 0x2ba65f3862515d1 0x2f1e5088bc71439 0x1bb27cecf4f0dad 0x32927cfc6fb0c92) (w 0x13ac34d4fa18df6 0x73c7cd469b89ba 0xbf418089729f47 0x14540ce4a2b9456)) (q (w 0x26bc1e189d49f4b 0x279428989f29f4f 0x263c0c989769f53 0x338e28a8ce29f57) (w 0x10aa7d6c5771425 0x25f27d7c36104b6 0x26527d8ca9d1aba 0x27c27d8cfb1153a)))))) (q (q (q (q (q (w 0x363c4fa4fb38a26 0x3ed627586689b1f 0x263a7dbc3370581 0x25dc4f789cb1d92) (w 0x26b40d78ee29f73 0x323a771c97f140e 0x26cc4e38a2d14ce 0x28344c28a1513b2)) (q (w 0x25dc0d789a49f77 0x3efe27a89da9f7b 0x2662623cc471b15 0x28127e0c9d50706) (w 0x1e641424b919722 0xcd476942858e86 0xc6618c86d88f33 0x351c14a8a671bed))) (q (q (w 0xfb40054ed3835e 0x3e9c50f4fc387de 0x3f167a786d89f4f 0x1b5c7c9862b1f21) (w 0xbdc4d24fc78db6 0xbdc4d14fc9931e 0x252a7e5c51d131a 0x132426988491806)) (q (w 0x3ab61b98eac9f9b 0x28ea7e7c83b1109 0x2fe45d9812f012a 0x351433b4bb3853a) (w 0x316c4e54bf9941e 0xc544a84d459372 0x3ad41734fd18626 0xd2e061834a9fa7)))) (q (q (q (w 0x119a7eac1931c3d 0xe042064fd7852a 0x3f6e18f82e49fb3 0x224e58a8ad71125) (w 0x1c9e39381a50a19 0x16227eec4cf1c19 0x38827efc44b0c0a 0x151470e4e218466)) (q (w 0x9c012859c8a8b 0x18142538e4c9c3b 0x1af2253cad7162a 0x218456b83850a7a) (w 0x32fa29ec8690e5a 0x1af20d6c1ad0c82 0x28dc52a8547070a 0x24c22a3c5590ab6))) (q (q (w 0x1fec27b4fe18a2a 0x3f8e26385968ff7 0x3f9604080830821 0x2ec27f3c03503d1) (w 0x18147ef8fe99466 0x13dc0ac85729fbf 0xfb46d844f7946e 0x181c7f44feb87de)) (q (w 0x1ff427b4fe990b6 0x26f457189ce89ef 0x127624e89c88ffb 0xb2084c1090495) (w 0x207a016c3271892 0x9941b1424b906a 0x15d46ce8d469fdb 0x4344fa4fef852a))))) (q (q (q (q (w 0x46c1614ff193e2 0x85c0c141198232 0x3b0e0dd8ec29fe7 0x1f2a3c0c781032d) (w 0x3fd63688f19015e 0x267a7fbc51513e1 0x222e65489b51116 0x34ea654c5151395)) (q (w 0x14546624d1f9a3e 0x2a2c2618588998b 0x3fe630e86cc9a77 0x117269dc5751a75) (w 0x28c2614d0f9a1e 0x32fc12486789ff7 0x9265328c5d0c5e 0x17c47138e7f1395))) (q (q (w 0x39fe7a8885d18ee 0x25da7a8c3f70dd9 0xb545fa4ffd90fe 0x2f8474342d58b3a) (w 0x195c6784be187e2 0x1bb2743c6ff19e3 0xde46fa4fff8cae 0x386443a4df5853a)) (q (w 0x3ef467e89a49c33 0xfa437850019372 0xdcc4e946f18cae 0x1ae435e8e530bf6) (w 0x5040a580dea007 0x206c11a83b0a00b 0x2e962be8ba4a00f 0x402603b80750ccd)))) (q (q (q (w 0x264a805c4151f09 0x145c4aa500d8aea 0x25f2808c9a5201f 0x28144e889ab191e) (w 0x26b4647897ea027 0x405e503901593a6 0x27044b88beb1369 0x9dc3178ccca033)) (q (w 0xfa41f58db0999b 0x407641a8844a037 0x26627fdc0a91ff5 0x18d44fb501f85e6) (w 0x3d744dc502193de 0x37266e489f49ebb 0x27a2584cb09191d 0x144c4fb50238a26))) (q (q (w 0x3be44e3502593d2 0x25dc75689ca9df3 0x2fac4158c0ca04f 0x402e80589be9057) (w 0x2852006c00b0019 0x3d92814cf4f0c46 0x18ac5104f6580ee 0x144c4f1502b9432)) (q (w 0x36e61fb8db8a05b 0x2eca796cf2d1389 0x15bc8134bb3876e 0x38fe2f58e3e8adf) (w 0x27c2813c5eb17d5 0x2fac4c542898512 0x17ac4ca502f92da 0x26d476489bea063))))))) (q (q (q (q (q (q (w 0x4052819c9711312 0x281c4cb89d3159a 0x2562566c97f1382 0xcdc35950158a2e) (w 0x40de14e8ddaa06b 0x1ac281cc3450d61 0x44c058503b864a 0xa744298c8ea07b)) (q (w 0x27c446f8976a07f 0xbd44ac48df931e 0x3fc44fb504185e2 0x25641db89549fe3) (w 0x1ab61a286aca087 0x254a822c5e90ced 0x1aaa823d04105f6 0x1c0435550498dea))) (q (q (w 0x37e62f58df8a097 0x2722826c3bd0511 0x119a827c9d11bf2 0x6d477750519912) (w 0x6c42cc4eef8c72 0x20c20941b18c5e 0xcfc6ab50538102 0x28dc0d887129aaf)) (q (w 0x383282aca550e6e 0xc7c5ba4e0d893e 0x288e1538a22a0af 0x1bc27eec49f1fb9) (w 0x100c82346f18dfe 0x311e1a68c46a08f 0x40a2218c3270861 0xa5c1ec50298b22)))) (q (q (q (w 0x6c62bf81b087b3 0xd922bfc2a71581 0x19945ec43658d8e 0x2b061ee8fae8d8f) (w 0xa125ecc3051da5 0xa5c3bc42858106 0x9d65e182748ef3 0x179c78084b51ced)) (q (w 0x24cc2d5893b04ca 0x22c459786eb0ac6 0x19b4814493b8cb2 0x14e14d80529da7) (w 0x21c21d1c3a31d01 0xfdc363436586ca 0x1de615387788d8f 0x17e2740c0c51d55))) (q (q (w 0x65454545f98c7a 0x20ec3b74eab8bfe 0x1ab62dd86ac9f5f 0xa5c5c6887f12a1) (w 0x188c4f74b8d86da 0x203e005880ea053 0x3ffa82cc6231bf1 0x2f44874fff8df6)) (q (w 0x41761a18e10a0b7 0x3322719c3e91c65 0xcb40e0505f8682 0x3ffe1fb8ffe8383) (w 0x344a664c33b1991 0x41862ba8d13853a 0x203a7b1cf631361 0xcc40bc5063926e))))) (q (q (q (q (w 0xed4310861aa0cb 0xbb2833c6db0dae 0x40e2720c2e71c82 0x9dc33c50698b7e) (w 0x2d165a28c1a84ef 0x26947de82951bed 0x1bba835c977060a 0x63c0f4506d87ea)) (q (w 0x63e3988737006a 0x41be27a8a950cfd 0x86a838c3831a91 0x3fc44f650739ba6) (w 0x27bc71f89769fe3 0x41d64e589f113ee 0x21aa83bc2a10e35 0x188c4155079803e))) (q (q (w 0x275c50989b11306 0x5741c287d4a0f7 0x28dc2a38a5510f6 0x151e1e18ce916da) (w 0xd823eac3b51cf5 0x61c35e4e7b9c42 0x46e08d8166830f 0x2d9283ec93305d1)) (q (w 0x16fc3554b658186 0x27a482c8a14a0ff 0x41666448a0d1436 0x265a5cfc2f1173d) (w 0x413c4e95031a062 0xbc417c896ca09f 0x281c813897aa103 0x421628989e0a107)))) (q (q (q (w 0x27c2721c3ed1c85 0x41644fb50879f72 0x28647648982a113 0x422e509899b13ae) (w 0x42364db851f12ad 0x423e19285c30d61 0x263a848c5131345 0x2692849c9cb173e)) (q (w 0x42564e5895d05f6 0x3d9c6008f5f0dbd 0xb74525883e8dbf 0x3d747de884a907f) (w 0x300680b89c09097 0x11fc23e84b70a01 0x14062898f42896f 0x14044ed851712b5))) (q (q (w 0x405e65688749ecf 0x265284bc0c514d1 0x3fb41b350998be2 0x426e2dd90389fdb) (w 0x30c198907d1a9d 0x1c0c1b2892aa0fb 0x303e17a8c0ea13b 0x22fc480893d14ad)) (q (w 0x295e81089ec917f 0x187a61bcc370d71 0x3d9a810c05b00b2 0xf84377509f9a2a) (w 0xa541788186a143 0x26cc7b189a8a147 0x258408689649ec7 0x29e14a80a6a14b)))))) (q (q (q (q (q (w 0x3e6650a8f991339 0x2682853c5c30d55 0x25cc4c589d11fde 0x1f1c36d50a9939e) (w 0x6bc3158ba68f8f 0x42b614a8d10a157 0x275c4cd8b451305 0x1752857ca0b1432)) (q (w 0x42944b450b18afa 0x390e1978e42a167 0x3c0c6448bcb0d85 0x169427485a68d87) (w 0x169c61e85a29797 0x27442bb904ea16b 0x42de1978caea09f 0x24aa85cc62513dd))) (q (q (w 0xd041c850bb8e06 0x2b6e3818adaa17b 0x15dc2e98fcf0db1 0x19a27e7c6250bd6) (w 0x1ce42d2466984da 0xd9a39cd0b51266 0x13845ef420d841a 0x16c0fa50b589ca)) (q (w 0x278c31289e083eb 0x286c5f58984a17f 0x42e44f850c193b2 0x259428d89e2a173) (w 0x98c13385a4a187 0x98412e85a4a18b 0x41ce839836884c3 0x431e4eb83c31361)))) (q (q (q (w 0x86a864ce2106cd 0x30ec36b50cb8462 0x43365c0800a9877 0x2a9a5cfcc07173d) (w 0x3dd44f850cf949a 0x434665d8c7c9eeb 0x5a26fcc5771bf1 0xcf444850d38232)) (q (w 0x435e3328cc0a1ab 0x22e286cc65d0bcd 0x33cc65748b99d4e 0x436e0e2832f1d4f) (w 0x2bc286ec51f13bd 0xe0c85150df98ea 0x43861828950a147 0x266a871c51f1319))) (q (q (w 0x275c4c189c50266 0x9c62bb82708267 0x34b253cc64f14f1 0x57420650e58df6) (w 0x3186630887ea1cf 0x43a650885f11439 0x25d2875cbbd1319 0x43b64e489a31bca)) (q (w 0xa2c21481eb0485 0x90e64d8cb083d7 0x2c1088f0506c1 0x32c619182e68517) (w 0x20c2782c2f3135d 0xc0c4a94831867e 0x28944cc43039ed2 0x311459d4a259446))))) (q (q (q (q (w 0x43be59e8a0a9ed3 0x17ec2ba8e190d71 0x247452889189c33 0xfdc0e382eca1e3) (w 0x1e063c08794838f 0x90e36682430d91 0x2ef27dfcfbf13e1 0x3dfc5c84a4d949a)) (q (w 0x3dfe13f8fe69723 0x17a42f585e113dd 0x43ce1b78a549fcf 0x28a2828c29d20a1) (w 0x2e445054a2985fa 0x272c79189a49723 0x144c4f250f58a2a 0x112622489e4a1ef))) (q (q (w 0x43e64df83b71355 0x2a1205fc0bf1961 0x18a41028beb203a 0x6d465f4cb18bd6) (w 0x9f42f78678a03b 0x43ee119821a8bdf 0x2e426fecdfd1cdd 0x32244d489bd206e)) (q (w 0x355c0be81d69723 0x39be0c081ce83af 0x1bba80ec62f2039 0x1ba200cc6f30032) (w 0x3e0477646e98596 0x40de84989a49ddb 0x31e2849c45f21ed 0x3df287bc9f11f7e)))) (q (q (q (w 0x15bc4fa50fd9e72 0x23400f86be8adf 0x27c44bb86bf86e6 0x43fe4fa89b9134a) (w 0x3d4246fc8df1371 0x199437551018cae 0x25cc18b89588ccb 0x44161f886eea207)) (q (w 0x1a5a5ffcbff0589 0x401a473c60f11ce 0x15bc4f85107823e 0x3c8c5588e788adf) (w 0x39e622489f29563 0x220c884cb0721e9 0x4ac09482dca217 0x4ae3128a728253))) (q (q (w 0xf664e183d91331 0x21e4cf8087130d 0x1cb415a8e151bed 0x8ac43d87a5180e) (w 0x38561c183c3171e 0xe0c13f87250815 0x2bcc05e8f348e4b 0x44361a28f3e9e6b)) (q (w 0xbe40d78a751819 0x443e3d186bc94eb 0x70e0e1828703f5 0xcfc01b8e6b00dd) (w 0x137c5954e6b8b6e 0x39ac534846108fe 0xcfc01b85b70386 0x2c22f8df29cd7))))))))) (q (q (q (q (q (q (q (q (w 0xdc015819916e2 0x3b725b8c0c1067e 0x3d5a888c199074a 0x397443a829d18ea) (w 0x3c4c23b87a3221e 0x3224781836b178e 0x1584754874d0582 0x3fc428a8d40978f)) (q (w 0x3b0c5348bc71d53 0xcfc01b802b0332 0x39ac06180c10b7a 0x2f1e5b8843d0b7e) (w 0x11ec27c83a10581 0x6647618a6908be 0x443c5d043a18056 0x284227ccb1515ae))) (q (q (w 0x2e8650b8a0914a6 0xcfc01b8bc70741 0x5946764bc78182 0x27b27abc33f015e) (w 0x13e44168b971722 0x13b476e862106d6 0x3aa41f08561043a 0x1144761805d14d2)) (q (w 0x10f4229844f083a 0x322401583a10332 0x3042de833f006e 0x2dc42df8e6b0186) (w 0xaa10ecbc71eae 0x29a471a84190c2a 0x1d3420043a187d2 0xcfc01581991d86)))) (q (q (q (w 0xdc1d080c10186 0x2f1c10e80c1067e 0xe86260854c843b 0x444401544018d96) (w 0xa4a10ecf57043a 0x2272149cf572222 0xdc6638df30b7e 0x664761800a889f)) (q (w 0x20c40b1844f08a7 0xbc01b833f043a 0x58c01b833f08a6 0x3aa2227c21d1062) (w 0x16f42db85bf0ac2 0xa4c01b844f19f2 0xa4c10e8b628527 0x113c2298f24889f))) (q (q (w 0xdc41881630526 0x7ea10ec21d067e 0x75e19f803703ae 0x185c6ab81bf0341) (w 0xdc10e828d067e 0x8f480281ea8343 0x58c0d0823f0466 0xa3430b8d57125e)) (q (w 0x68601b833f0386 0x119a0e1c5b521b5 0xe0439b41eb8b06 0x111c15e829b0e26) (w 0xf211ecb1908ce 0x14bc4fa429388ea 0x3ac2227c7a31402 0x19e40b6822703b6))))) (q (q (q (q (w 0x17ec3cd416d9516 0x71473a44538326 0x13e60618ef088eb 0x34522c1c5fd1045) (w 0x2cfc4de46158e0e 0x15544d346179382 0xf0c5cf88829047 0x40ac36b483196da)) (q (w 0x9845bc489d9442 0x269c1e189cc84c3 0x28042f889fa96e3 0x2e465f68a2096f3) (w 0x3d7a5cbccd31361 0x385a5cfcd8b188e 0x2f1e1b38361028e 0x238c79c81172191))) (q (q (w 0x1c046bf839b0d96 0x148c3238dbe97db 0x355e28b89f499a7 0x27bc6a684631ecd) (w 0x145c4f58e3b0be2 0x145c4d24d7f8b5a 0x35fe2d68b691afe 0x17c43df8cd312c5)) (q (w 0x306471d88810bd2 0x35fc4aa895f0aaa 0x35e422785ad16d2 0x3cfc2d68b691542) (w 0x2a862d68b691b1e 0x2abc60c41438286 0x332e6658a2099a7 0x43ca6b6cd6d1441)))) (q (q (q (w 0x8141aa4d7f86e2 0x39ae2aa8e629b17 0x2772754c51f13c1 0x2c9c5504eb18a3e) (w 0x1adc550c7ff064a 0x26cc315893e9d87 0x40c209493f9352 0x18dc2e94edd82ba)) (q (w 0x39f42d34f57891e 0x33de7418cf69cfb 0x30b46a7814121a5 0xc940a14c2d867a) (w 0xdac1d94e838ffe 0x12940e588b89ebf 0xe82869c3372193 0x15e42e750db9936))) (q (q (w 0xdfc1c085810572 0x69c63a87a510aa 0xa5460588831642 0x9fc0c983c316da) (w 0xa744d845cf860a 0x11fa5dbcbb7138a 0x1ac2879c4b709be 0xb9a5b0c6af16c2)) (q (w 0x44461988d270dce 0x36ca3d8c7050f61 0x1f0a107c059041e 0x36923e1cdb10016) (w 0x203c42b8cd505f2 0x21342b2851318e6 0x29a449782ef05d2 0x36c600587c31e4a)))))) (q (q (q (q (q (w 0x145c6398c831011 0x3c940148a690aca 0x2c4a534c00b0f86 0x188452386ed076a) (w 0x64c0f08a750f0e 0x1edc0d7827f0aea 0x1fe46d28857109a 0xd0c83e833d0d52)) (q (w 0x202425b8a9720d2 0x15942898517101e 0xa4497866d14d2 0x2c3e18f25005e) (w 0x144c83140299b62 0x2c3e18f250aca 0x2c6638029001a 0x301c3e884108017))) (q (q (w 0xa614b8600801b 0x2e9c44186a103ed 0xad2017c1af0db2 0x1f2c36841f7984a) (w 0x18fc269859e8c03 0x17ac4f0459f96a2 0x7c414985108f6f 0x2da4616850d0186)) (q (w 0x2c1f58c8a83e3 0x1bf43e1ce331c6a 0x256428d89ca8ff3 0x388416048099392) (w 0x2abc3bd8e04901f 0x215e67c84b6909b 0x24be1cd8e9b1bc5 0x1cc03785651e49)))) (q (q (q (w 0x1c4037800a94d3 0x1bd4534406f80e6 0xb04057892f02fe 0x1c61cd833d0586) (w 0x1c436584c10d99 0x2bc497823300be 0xe6c19e82c10586 0x4840bf87f480e3)) (q (w 0x232411b805f21fa 0xe6c36586cd0982 0x8de02c87f680e7 0x8cc11b80b10fe9) (w 0xe6c46490fd02fe 0x1e424c423380e2 0x16c64d83ff0bce 0xd9c5e3892f028e))) (q (q (w 0x8de1cd8e211bc6 0xd9c3fac21700dd 0x232681e8c9b0fef 0xc9411b82c71efa) (w 0x1c0c038839b0676 0x8cc6f887010dea 0x2324058423780e6 0x8cc6f882370586)) (q (w 0x1cc38080710736 0x8ce19282c280e7 0x286a11bc07907fd 0xcdc55b48c99f76) (w 0x29a681489f0925f 0xdb415a8b8d1f55 0xfe40054a97854e 0x13d42998c7887f3))))) (q (q (q (q (w 0x1b5c12c86da971b 0x9460988e484b3 0x15840054c258046 0x1dec4374c8b8ac6) (w 0x369610c85e6998f 0x4126d8c17d039d 0xa7c150871b0922 0x38ce3278d90820b)) (q (w 0x18842d381a5174d 0x3c961918d4e9d37 0x7e5c7801f20e1 0x2bf27bec4611965) (w 0x19440054afd835e 0x176c2d146538ca6 0x3eee3128a168bb7 0x2a814c52f134d))) (q (q (w 0x1974005506387be 0xf7c1b0465d8cb6 0x41f62aa89e8a0e3 0x416a30fc23f0c3d) (w 0x39dc2ed505b8aaa 0x36944a345db896a 0x8fc0cf4da58cb2 0x3e8e7d1800a833f)) (q (w 0x2a662ccc51eb1 0x20827acc3eb07d2 0x444e29990fd99ae 0x59a88ac21706cd) (w 0x227450541198232 0x227614a8c0e82cf 0xe4a607c5551871 0x30e62a583938e06)))) (q (q (q (w 0x41fc88bcded1ecd 0x446e1c08a94a233 0x2a88ec6611915 0x2cbc3778e9d0ac6) (w 0xfd41f9800aa23f 0x2cbe597911f2243 0x1b2a891c51712bd 0x12cc73b51259936)) (q (w 0x44a60e189eca24f 0xffa895c3450721 0x44b61b38361028e 0x1cb4203911b0821) (w 0x30644188889016e 0x13c455f89a50786 0x23d46b28ca709e6 0x57c2aa88b31262))) (q (q (w 0x44a205bc95d060e 0x306436b89a50c56 0x14b405b8813155e 0x1c044f88c391396) (w 0x446437a89f70aaa 0x41ba05bc9eb0a96 0x5744428c5d1ac2 0x116425886d702b2)) (q (w 0xe444f685750c56 0xd1483489db1f7e 0x27c44fb8555016e 0x24c445989cb13d6) (w 0x1c0461c852d11ea 0x2de2a591190dea 0x133421c829b1a1d 0x15d459f844710aa))))))) (q (q (q (q (q (q (w 0x144c47888af13be 0x1efc29188831806 0x1ba22cd02d1102 0x11647ce84b1a0ce) (w 0x329e28989dc88b3 0x329a22cd02308b2 0xe4422c90230aaa 0x1c04296834520d2)) (q (w 0x2dc2a591190dea 0x11662aa91228723 0x2ea687cb6d201d 0x10ec09780950e3a) (w 0x1efc0bb85230a4e 0x220c4408c0b10aa 0x404468782951062 0x225c66a8abf05de))) (q (q (w 0x25647b3851711b2 0x1bd479e84590a2e 0x30e488c80b70722 0xe44891852d0a96) (w 0x41a46c940b7816e 0x2dc4c78513131a 0x277a05bc54b00e6 0xe464f189e7021a)) (q (w 0x5b675585ff02d9 0x2ba45428b87043d 0x1e543f784950bd6 0x2f0c04c84cd0e36) (w 0x1d1462e85270a46 0x5d444088850f7e 0x2cfc42a8e1d0dae 0x5c6018b390c56)))) (q (q (q (w 0x11662ba84450896 0x280a2a5d10d19a9 0x43cc2d1471d8a5e 0x16cc86a84630072) (w 0x19b428989e90a96 0x1e41fe4c39933a 0xfb416c4d0f80ee 0x41be5868f6685b3)) (q (w 0x2cc65788b311bd5 0x1bb4652814f0015 0x42b45b650f38dd6 0xb0c81e8366a21b) (w 0xe3c19b91199c42 0x13842f3511b90c6 0x2c2b0865f0a22 0xd9c89681471b56))) (q (q (w 0x446c19287f506c2 0x51c88c82c0828f 0x179c25a8498828f 0xd841368dab8bc2) (w 0x51e0a38079042a 0x1792158c65b0561 0x33f288cc5e109ca 0x2972429c29d10a6)) (q (w 0x201e14a8c1b100e 0x110e38b844314a9 0x8da67ec2f3100d 0x3f8c33b423780ee) (w 0x2d340f84fe38c5a 0x2d361988d4f0a1a 0x26cc19880c305d1 0x8f288dc1a5035e))))) (q (q (q (q (w 0x163445284a9088a 0x15d458a8b191836 0x377a11ec3050326 0x377a6c6c73b1b1a) (w 0x226415e829b0702 0x2a44cc8a50572 0x1c32326c64b0c9a 0x229635886af0b72)) (q (w 0x3a9e0e285b11d4d 0xc9416289270d19 0x1ec43e8c5aa253 0x44be0908f4c90fb) (w 0x10b4219825f0521 0x28f619e8a3ca263 0x1a62899c03108f5 0x2d404d5135851e))) (q (q (w 0x1b243b086ca8137 0x44de64789f88ec3 0x31a89ccf85137d 0x215c25b851100ee) (w 0x215e0578dbc818f 0x202a6dec61b00dd 0x3234005513b8686 0xd3a646ce351c6e)) (q (w 0x1c0c1d28a59225e 0x44961d6912494b3 0x31a200c4010d99 0x39f42d1512f8072) (w 0x44f63128c409cfb 0x46289fc5f112f9 0x2bb61738aed027e 0x450637783eb0015)))) (q (q (q (w 0x3f725e4cbc91091 0x1e5c3f680670abe 0x263a267c4cf0412 0x353a3f6c98d154e) (w 0xdac4358953119a 0xf0c4c3827f06c2 0x26644c48e3f076a 0x1f4427872d1d92)) (q (w 0x2a140ff8849160e 0x17ac5f588470e8a 0x30be37e8c2e919b 0xd1a7eec27f21d5) (w 0x14447608e130182 0x118c38686e30d62 0x1a5a760cd230b66 0x25ba875c26b04ba))) (q (q (w 0x11e2615c9871856 0x53c375445188a2 0x146c4f551438dda 0x277a8a2c9dd12be) (w 0x26dc4ba89c90052 0x2fa43655147931a 0x201c3d785e91632 0xbcc0d783c31bee)) (q (w 0x277c4f482950326 0x26344ba89c91346 0xf2c2368aaa900f 0x15d40d78baf0326) (w 0x299457087af162a 0x1934786446d8f66 0x27da211c42302c6 0x2dac8a3464d9eba)))))) (q (q (q (q (q (w 0x2fb46938806975f 0x16b42dd8701175e 0x41bc82585b90a26 0xedc42948078e02) (w 0x201e1d38806975f 0x2fa63658c670ec1 0x41ba341c6830015 0x201e40387011a2a)) (q (w 0xc2c019829510a1 0x263c7d58fbd0aea 0x25dc4f689a512ba 0x16e42d685bb13b6) (w 0x1932019c8072096 0x15d417f8853074e 0x26944ae89b91f7a 0x201c82585bb12ee))) (q (q (w 0x4372019c03300e6 0x412c2d689610b72 0x16b44f640338066 0xca428c8072096) (w 0x11b48354bed9e52 0xe9c5b589f7131e 0x276c4bb89a51396 0x412c2dc85bb0e02)) (q (w 0x2fb44288033100e 0x412c2dc8d648067 0x1c040198d27100e 0xe9e2478e948067) (w 0x2cba236cecb1f69 0x1bd42a547018dea 0x41044c54807a0fe 0x15547714851a08e)))) (q (q (q (w 0x1c744fb4bed93fa 0x1fb63f689968e3b 0x90e12190db17d1 0x359677e846517bd) (w 0x14242b186e31edd 0x197c330800a9d2b 0x1bc1098daa9d97 0x3b8e2f68b8c8427)) (q (w 0x39ca77ec2951ae9 0x34fc4a84e738ac2 0x32341214d3f9b8a 0x262c188896c9e1b) (w 0xc2c18389729ebb 0x43844a94f5d9eba 0x26327b7cf5d12b2 0x42cc4b54fb58a36))) (q (q (w 0x262c71f89969f7b 0xe0c4c75041932a 0x146e28d8962a08f 0x21d2663ccc70a4d) (w 0xc1451f838308a6 0xa541828e14a097 0x13e619884f89c2b 0xba835c3b50ddd)) (q (w 0x25b44ce8d950786 0x2742017c5911316 0xf26cac9731c02 0x1bc19884f916ca) (w 0x144c1c844f99ece 0x277483e85cea167 0x144c47888af125a 0x40b48488d631a5e))))) (q (q (q (q (w 0x3f9a2e7cc9f204a 0xdac10b8bbd178e 0x2c84788907518ba 0x64c13f83c3110a) (w 0x269460c8e57052a 0x276c4f5898f12ee 0x40942e789f11396 0x75613481d48b9f)) (q (w 0x13e403786f50b9d 0x173e7b38f290cda 0x358e4c582951b29 0x36564b68e011329) (w 0x29742cc86f5183d 0x15f43d7882d1436 0xa5440e81af17b2 0x265c4bf8a0f2102))) (q (q (w 0x3ea5ecc03313a6 0x99c2b38369073e 0x1bb427590090cce 0xd921cfc3f1220a) (w 0xd9637a892b07c2 0x9fc2f58a4d18ad 0x19941fa800a9257 0x3372332c6ef165a)) (q (w 0x41344e046ef868a 0x2672526c9d31436 0x268260fc98b0786 0x21444aa8987060e) (w 0x1ac41a0870c90a3 0x155c29a43418d56 0x1e443a1804b043e 0x353a10fc7d90fc2)))) (q (q (q (w 0x145c4f8479187e2 0x118c5ee806e8fb3 0x1ce60a787388fc3 0x2f7619281c32191) (w 0xcc40618ac900dd 0x395e7d989e29c03 0x3a6c5954fb39122 0x395c74dc5b308c6)) (q (w 0x265c14a8a1b1d0a 0x2cac37a8ec09caf 0x40b4742c5b31a46 0xd0c4f889ad1cae) (w 0x44ac7d982ef067a 0xe0c41b4e579c02 0xa54621422b8456 0x16cc35948378706))) (q (q (w 0xa540c98bce9887 0x8ae0c9822a979f 0x9e21d6c3ad0585 0x9e6182805715ba) (w 0x1cd45458035190d 0x2504461873b0c12 0x12e489983ca95bb 0xe743648ae108aa)) (q (w 0xd3c3e587a71526 0x2b7407f8d730152 0x11a42e389f10896 0x28640c98575060a) (w 0x24141a68135087a 0xa540d782791282 0x349c4d68acd17b2 0xa9c72b8a070192)))))))) (q (q (q (q (q (q (q (w 0x2864834897f13a6 0x2b766048a5c9527 0x281c4d68f931f8e 0x119c78b4bd99436) (w 0xcc417383b50aea 0xc145038bd90186 0x1554834897f13a6 0x1bd450d8e5713fa)) (q (w 0x1b6a604ca191526 0x694018819315a6 0xb9c1748ef1076a 0xa544d680c30662) (w 0xa9c4fe85551812 0x41a44bf89d3060a 0x286454986f51436 0x2b4e2aa89fc9527))) (q (q (w 0x26b414e82f917b2 0x1bd44e08b4d1436 0x2a4c4cb8b6b00e2 0x395c50c906912fe) (w 0x1adc452407193a6 0x3d44cb833d0da6 0x2702549c0711382 0x27f403889d3115a)) (q (w 0x395c60087af15ae 0x395c0148a06915b 0xa64bf89c113a6 0x265c061911103e1) (w 0x2a4c50d88ad0052 0x3c941f888a48053 0x1c435b88ad8662 0x10dc5274a938052)))) (q (q (q (w 0x293e29385230202 0x293c2aa87911435 0x1dec42d82bd0c0a 0x31d43d28dd10eea) (w 0x21d443782990536 0x230c2998b8f168e 0xc141c18941120a 0x395c50389fd0326)) (q (w 0xcc4014897f13a6 0x1816549899700e2 0x8aa3c8cde10579 0x2292115c2f9052a) (w 0x230c1158997067a 0x26b44e98941120a 0x1c435b8a1b12fe 0x9ca549c6051f26))) (q (q (w 0x103420584d502ba 0x1cb442d8c0d1676 0x21d443d8c751806 0x15d40d782f90d7a) (w 0x216e7108e9684e7 0x126c139836b0582 0x28f442d4bd980b6 0x14cc5ec8d891b32)) (q (w 0x250448288c3067a 0x25fc4e98e57140e 0x27f430289ad0052 0x393a42dc0711526) (w 0xe0c58987af1632 0x6bc4e9885b132e 0x395c5038605135a 0x20da42dc07112fe))))) (q (q (q (q (w 0x414322483785f2 0x1c8c3a385511086 0x2cec31084d50de6 0x300c42a877b197e) (w 0x2414461887510de 0xed44fe86d31282 0x39ec16046458aea 0x27c432283b306d6)) (q (w 0xd3441b8997067a 0x2a4c4fe8029035e 0x216c1df83c1076a 0x1c44e98605135a) (w 0x14cc4bf8e57140e 0xa6834807113fa 0x2adc0618b371df5 0x2afc15380290686))) (q (q (w 0x10645b340719cae 0x30c2868d4f1b5a 0x1c44cb8d2720d2 0xa41a18e571b86) (w 0x1d3468989c080e3 0x74e0be81d28833 0xe3c1b3907101f5 0x3be41d184191c42)) (q (w 0x28642ba85551a26 0x26b472b8a07156e 0x286c4cb821d00e2 0x1066014834318e6) (w 0x4dc0d6859f0509 0x1ebc416888103c2 0x119c142c1af0f12 0xbcc0c98b47070e)))) (q (q (q (w 0x24142ba906912fe 0x31cc50d82950806 0x395c5038071135a 0x286429984190686) (w 0xa468a80290e06 0x14cc607402993fa 0x10661a186b080e3 0x40b22cfc6f5214d)) (q (w 0x3bc2014c9f10052 0x30c198803d185a 0x191612f8ea28c0b 0x1b2a421c0af20ad) (w 0x3692260cb530982 0x196c25b485b90da 0x348c6e7870c896f 0x21747138ed690db))) (q (q (w 0x10cc322842c90bb 0x257456a89ca8c8b 0x230e4fa89eb1372 0x268251ed0ed136d) (w 0x23cc4ac897305fe 0x2a4e1db8ad491e7 0x2722589d0ff1395 0x2a925b3cbbf17d6)) (q (w 0x57c4b44bd98dfa 0x32ec5de4c0993ae 0x322c836800a981f 0x25bc69c89a2990f) (w 0x307e60f89869a73 0x27e26ccd0c71441 0x25926d2c9792156 0x360479049658052)))))) (q (q (q (q (q (w 0x35b40b34d818dae 0x158c2b0821282cf 0x9b41094de18a22 0x15ba713cd0f07fa) (w 0x15be4f689b914d2 0x3d5a727c6590bbd 0x196442d4e578afa 0x1c96182872490b7)) (q (w 0x3f8a415c5751055 0x1adc73f4e7b8aea 0x3a5e77689bc9cff 0x41ea42ec6b710b9) (w 0x1adc3614ec18aea 0x5b6024816c8d87 0x4152527c013149d 0x1bd43764ed79c3a))) (q (q (w 0x282c56789ec9ddb 0x18945c64ef193be 0xf246c54efb8bda 0xa7438d87170e8e) (w 0x16240c684428793 0xae26c5c7190b16 0x1b6278bc29b0146 0x1e0a790c633078a)) (q (w 0x1e0e2ff837f032a 0x10aa7abc4a71f11 0x31a7c4c3e7064e 0xe42d984632076) (w 0x56c6a94f9395ee 0x354e62e872d18fa 0x6145e091070589 0x31d44c48af1064a)))) (q (q (q (w 0x271474f88752096 0x18844dd84030dea 0x26e27d9c623137e 0x21d463a89b70e2a) (w 0x26f44e289c1147e 0x39ec6c58a368e2b 0x267c72f83c1014a 0xc1c2038d9f157e)) (q (w 0x229c49288e912ae 0x41a47558383054e 0x300c62e872d0e2a 0x21ec4b88c750f4a) (w 0x412c666887510ee 0x27147298383147e 0x2262052c9bd1382 0x3c5c2c68d8d0152))) (q (q (w 0x25c472c83050b02 0x1e2c3d28eab20d2 0x229c49288e918ea 0x11a44de89c10aea) (w 0x360238ac9b90192 0x15d45e748a78aaa 0x17a453d8971147f 0x1bd46938be9133e)) (q (w 0x220a6c6c2a70806 0x36344e388a70e2a 0x1c564de84031376 0x37b2453d0691939) (w 0x2adc4e24d8d8dea 0x325c1a1905d1df2 0x1bd45b58f089b3f 0x1c547854e599372))))) (q (q (q (q (w 0x1fe44c48033136a 0x3c2a72ccc9d1cb2 0xc944cf4fe39e52 0x17ac4b890331056) (w 0x3f9e4da89bf0c46 0x1abc7f38cc90485 0x1bd44e08e591fc6 0x332664e89bd0066)) (q (w 0x29272cc33d1e11 0x2964da8989126e 0x332464e89b91cb2 0x2e743f38b3a9cb3) (w 0x18b44cf82f9035e 0x40647d9827f0c5e 0x31743968af712e2 0x21dc43d84451806))) (q (q (w 0x394c8018b8910ea 0x29435786fb1382 0x249447489b51cb2 0x327423489bd0aea) (w 0x26e466489c50a72 0x22c72d40a59376 0x1bf458d8bd920be 0x327466489c5014a)) (q (w 0x2d3438a8988814b 0x26d401988a70c0a 0x5e484d86048e2b 0xcc438a89c51df2) (w 0x26f44dc8d9f133e 0x16e44db4715814a 0x3e1c5b485131382 0x229c88689711312)))) (q (q (q (w 0x367c4da87150aaa 0x26e44dd89bd0aea 0x29678580a5138e 0x423238ac32f16c1) (w 0x1f9e3838d150116 0x26de52e86a11819 0x33264dc852f1375 0x26e26cfc5b30b49)) (q (w 0x38c44cf4e538a2e 0x25c272cc0a50b5a 0x271466488372256 0x255c72c89b50066) (w 0x1f9e3f380a51ca6 0x2943f38ec31311 0x25c23f3c033138a 0x10644da904b114e))) (q (q (w 0x3272453c7e71382 0x1bd44e38b9f1d36 0xa5416580a50d56 0x26d417888a7138a) (w 0x229e45389c52276 0x229e4538b691311 0x7bc73a4989a11a 0x262423180c70072)) (q (w 0x229c16587e7014a 0x42f401c41ef8d62 0x325a165c463018e 0x26e405281ef0b66) (w 0x373401c84b683df 0x12de2d98e0108c6 0x1f9e2d98c311a45 0x3c24453c3311121))))))) (q (q (q (q (q (q (w 0x2940f7899f193a 0x3c4c4e140a59372 0x157c58041ef814a 0xbdc14a81368abf) (w 0x26d667982e49313 0x1eb65a8863f0f59 0xbfc4e0c5f112c5 0xbfc4b449c7a27e)) (q (w 0x2c8a4e3c9c71306 0x266c4eb90e90e0e 0x25a41858311062e 0x271c5cb8f031306) (w 0x43a478e8f029603 0x2c044e0913f062e 0xc447c689c7172e 0x271e580913f1382))) (q (q (w 0x2c060bc803d1859 0xc148748b972132 0x17c44e8831305f2 0x44fc4e382ef1e06) (w 0x2e5c580899a96a3 0xc4c17c830521d2 0x3c0c5a8898313ae 0x2daa580c9c705de)) (q (w 0xf9c7924b518e0e 0x325e75a8f249863 0xf8e1f183e50015 0x3c0c5a8847721d1) (w 0x43a264ecb01138e 0x266c30ac30d0c2a 0x271c7818983193a 0x17c44f04c9d9602)))) (q (q (q (w 0x33ce2f889ee9993 0x3c0c89f86152131 0x185664e89c71602 0x2c044e38b511e05) (w 0x2d8c2e24b518c2a 0xb0234dc79d0d36 0x325c061869b082e 0x1434792846b02fa)) (q (w 0x1434235817d18be 0xbbc78185e91e4a 0xc045cb8b01138e 0x327489f8b5121d2) (w 0x296c28644178c2a 0xc045cb84170d37 0x185489f8b5121d2 0x1a6220bcc9d138e))) (q (q (w 0x28bc03746158ca6 0x7ae14f81ea8f3b 0x1f824e3c0e70149 0x2f7c0374a2f8b5e) (w 0x2d4628a8cf29603 0x1bec33284dd21e5 0x2f7e669886e8ccb 0x29e14a8adf014d)) (q (w 0x317e1938b6500dd 0x145c35983431381 0x43a467989130e0e 0x3322359c6b716a2) (w 0x244c35985b90a26 0x33cc35b8b5121d2 0x32762898cf28d67 0x321a46ac19311a9))))) (q (q (q (q (w 0x334e37d8fa11ce6 0x33ca707ce0f0d79 0x24dc4894cf38a2e 0x2d448748c9d1992) (w 0x38c45cb4e538d6e 0x16e45b44b978b72 0x270464e8cc91226 0x1adc5a890e919e6)) (q (w 0x8ac834913e9cb3 0x22341e18e592132 0x327466486b31f1a 0x27042f8893d1202) (w 0x43a47298b9119e6 0x27045cb86b716a2 0x33245a890e919e6 0x1ace35b8913193a))) (q (q (w 0x25d44e48e2d1319 0x220c67485f8911b 0x6bc5d745f990ea 0x24f66138ce49227) (w 0x3d22429c57510a5 0x40c4415426d84da 0x420401749c192da 0xbe4c58993130e)) (q (w 0x36ea5c8d04b1309 0x2e4450d4b978226 0x25ea5c8ca2113b2 0x2e444ce4c27a096) (w 0x3326825897c9723 0xba679c51712c9 0x299c52e402f8da6 0x6441248d529ca7)))) (q (q (q (w 0x2cc42fd887710f6 0x1bd44c8899b1d3e 0x265c13f8f87133a 0x238435886af0b72) (w 0x42044b681af113e 0xd1c4a989871316 0x263c4a98fb51326 0x254c44890e29663)) (q (w 0x2662598c3471662 0x322a44acb31112a 0x2cc637586ed07e6 0x354e1d286450581) (w 0x16325c1c5b71705 0x2b5c74f4e59888a 0x3adc27185e69cb7 0x36b410b8fc316c6))) (q (q (w 0x8aa73ac0c31a9e 0x24e445d89a91f22 0x185a115c9cf11fa 0x299455789071482) (w 0x282a30bc86710be 0x188c5094eb5a056 0x249a77cca0b1432 0x21ac4b088ad915a)) (q (w 0xdac7a289cf04fe 0x25ec1928bc1058a 0x3a7c43d872d0b7e 0x3892784c5b313f2) (w 0x2e746e3815d070a 0x273c17c827f18fa 0x3d144bd88fd1176 0x6140c88f091352)))))) (q (q (q (q (q (w 0x1cb47ea8e1f157a 0x21dc43d8c7518ba 0x25ec4fc8e9f10ea 0x16fc3118629141a) (w 0x3c0c2d98ef91e9e 0x79c27791329c4b 0x274417c8c7d04fe 0x6bc2ce84551e8a)) (q (w 0x32245c4843d1356 0x3174601878b18ee 0x31d460d899510ee 0x25f44fd8e9f10ea) (w 0x3c262d98a050b7e 0x9fc43588ad12c5 0xdac2df897d13a2 0x2f6419282c51782))) (q (q (w 0x306c0c289951e12 0x21ec63a872d0b16 0x25f44fd8e9f10ea 0x16fc7128a15140a) (w 0x16cc77c8c891e9e 0x38bc0664e259e06 0x21ac20681df076a 0xb14160809d06d6)) (q (w 0x1cb41928e1f030a 0x21ec4cb8c750ec6 0x38b40af831110ea 0x3c0c5ec89d30d72) (w 0x16fc4bf8a0f12ca 0x286c77c89fd0a66 0x77e71285b31e9e 0x13bc39185570ae5)))) (q (q (q (w 0x10d422e847b0fd2 0x162459d843d08aa 0x21e463a8c031032 0x274c35c815f10ea) (w 0x25944a0890508d2 0x3d144cb4e2f8a66 0x38bc61780a51bea 0x27f40ef89ad035e)) (q (w 0x281c01c86390c6e 0xa45078a1b12fe 0x322477c8f031c4a 0x18842d985bf1e9e) (w 0x18de577896483bf 0x188c4f04df583be 0x32247784e2593be 0x38bc5678a689c5f))) (q (q (w 0x37d46448e251df2 0x3b4c5064df583be 0x2e7476e8dc69c5f 0x38042938d3905f2) (w 0x2ef44788c7d0ad2 0x277470f819104fe 0x1dec396858f177a 0x21bc43d8c7518ba)) (q (w 0x9fc5e6887510ee 0x3bc627a90d09da7 0x257c4ad8f099d3e 0x2f041e08d389e17) (w 0x6140c8836b1b8e 0x31f4682886b02b6 0x31d462e872d1c3e 0x3a7c43a887710f6))))) (q (q (q (q (w 0x147c47889dd115e 0x9fc7698f0b0622 0x3c0c6e487a31942 0x34e628f895082b7) (w 0x25d42bb8acf12ed 0x18a40ad8acf9306 0x56e6fa81df0b6a 0x303e4468c0f18a5)) (q (w 0x314e4f3892b1335 0x262a607c27f181e 0x9c660789d704e2 0x303e4e6853313ad) (w 0x2234299892b1321 0x9c61388c0f18a6 0x77c31b815b159e 0x56e6fa8f030b6a))) (q (q (w 0x25f44fd8f0913a1 0x56c5078a1313c2 0x37d478185b503be 0x2b3e0ef8f0e82b7) (w 0x77c56786250c6d 0x2b3e6e1895e8c6f 0x64c6e18f4512a5 0x259456785331506)) (q (w 0x2a0e0ad86370a3e 0x31d462b8f451319 0x278c4ee8e9f10ea 0x56c31b81df1506) (w 0x370c69c4a838aee 0x77c31b8a8312ea 0x18de0ad8df50b6a 0x279c7ca8dc31abd)))) (q (q (q (w 0x56e0ad81df0c6e 0x56c4f0851313dd 0x16cc812415b83be 0x4620efca1b1c5e) (w 0xf965768d5307ca 0x322a31bc36d1641 0x31fc37a8a839ea2 0x2b3e0ef815b0c42)) (q (w 0x235a121c6f50485 0x77c63f8c8b0a12 0x27b246bc15b0c42 0x188c7c24aed94d2) (w 0x25fc48989ac981f 0x10041b58e4b181e 0xd1c89288f315da 0x2b3c7b385bf0d5e))) (q (q (w 0xfa437a8b31014a 0x18847768c7f1916 0x235c64481df02b6 0x274431189ce98a7) (w 0x31844bd4d3993a6 0x2af41b68f85181e 0x314c0148ded16d6 0x1bd459880a5159e)) (q (w 0x31fc64583e91a72 0x77c0ad86211dda 0xa4861415b91ae 0xa4312908483bf) (w 0x235e0ad8f4f0b66 0x3d3c2d9862503bd 0x27820efc15b2172 0x16cc46b81df0a36)))))))))) (w 0x56e0ad90b91e9e 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8053252101),(3,15089733908562725355524),(4,139101912670389),(5,13825851550),(6,11474167581911739138080),(7,1153058409979240617),(12,77078319276467674605420734),(13,229254751510547),(14,13577312604388932247600),(15,37783101241484723471327257),(20,136905305038960),(21,1327255),(22,106115624263849),(23,594280739175979851533096312884),(25,16980582641),(26,145140366901257),(28,11275534473),(29,13423018121),(30,13423149193),(37,15089778950057228369924),(38,1067465274222354596),(39,140204444549313),(40,127558851878951),(41,15975263202939601338387),(42,11806208975238511042597),(43,11363487112521276825641),(47,13691617436),(51,14942214005766452543494),(52,10920747242002669969446),(53,563009333962121289),(54,11437553318590417379366),(55,162),(56,572025879535648859),(57,139104932552885),(61,13577312605486161862697),(62,206716306726953),(67,114854815871939288167710774),(68,210015244574799),(69,136905372541121),(70,96718677764131257345040425),(77,15385264628507034681363),(82,16711630906),(83,3615944677404438863897),(85,10182836931263069331474),(86,10182981046451145187346),(88,10470228117),(89,12080873621),(91,136904030249129),(93,1252017190694215698),(94,3137917),(95,855784546662342809),(99,72544109371460340681998472),(101,176480005750844),(109,869295344135118996),(112,130857387499689),(115,139650057699387),(122,92367500042293),(130,297102274976553760954261195456652486054482152874098692),(132,53175285961242823747539360430483111965),(134,69827377897575),(135,124522753891449939326877716),(136,9445602264933326889115),(140,828761848044306584),(141,103914654646424),(148,11437233557518980227103),(149,1630372891680661578),(150,210015244001311),(153,5111642645316998729479975353172024),(154,2515273827054778924394453972156422),(155,115463853326510728799469599),(157,129660762420795607546544150),(158,1139513522209980564),(161,9372067518258322260149),(163,75264303087504856045650072),(173,1121528264315969647),(176,93090424327064095132295193),(179,14094456525174022652028),(180,105563922088092),(182,61151708623732728287013357033615392772),(188,136905372541112),(189,128451984121095870547787811),(195,37782326334113491792052244),(199,4326747475466501712712138131430251301357879300),(203,10773132750418941878306),(206,106115422822484),(207,130303403532450),(208,596757225156414555084433989785),(209,98967590600869),(214,1612358492499599401),(216,1612350795918204963),(219,10847144907794861588519),(220,75264524466445938166767680),(224,7010587002960048496790),(225,136904701305001),(227,1148518522038804630),(228,1040444774828761246),(230,1040435979876753583),(231,819750800968704162),(232,1035923583082487970),(233,1035927981128999077),(234,1035932929870856359),(235,4706088541220902511881684694409369),(245,229255355490339),(247,1523770),(248,9187478453390031626393),(250,1135019818925662388),(251,762648444786793010051340976164),(256,1121527164601696263),(261,1342130966160039973),(262,846779545894019226),(263,1139541563380555949),(265,130857655976094),(268,102266125508775),(270,905329640121639065),(271,31608596902251279906180149597785447089935535357956),(274,1116998264529788969),(277,569510453225803297363258155049),(281,1121499673590669460),(283,1144028117692047542),(286,69288098578947369675787524435060244484),(288,11437553318590417281059),(289,631425893781194106767526019252),(292,1914091971288031279),(293,2974053),(295,1342104577746755623),(297,1252017190694215701),(298,1720571878760570927),(299,31132348864494847419252744),(300,210015244501039),(304,9445818460808339390639),(310,131405465510039),(312,5111662454171016024980269852090409),(313,1393936786530998948600285038885257521756422148),(314,61146779990770794055744428843531812868),(315,13577312605488510672943),(316,2398315447853303275558),(320,1468216364308684869),(321,2535581006037317224051904484605958),(322,4638727883348046637830119157088732219263188998),(324,72542633564370551889068094),(325,9408767322481753350302),(327,864788446912544936),(328,1080961229026328744),(329,128106460676233),(344,129208120107174),(351,572023680512041015),(357,616566683673625946879272861848),(358,1058450378654703779),(359,16712007737),(362,124834799207891880714362903),(364,1058448729051619482),(373,869299193969426585),(385,819754098429468729),(396,4686036005156035461182),(397,11363460092572981239833),(398,1612349146650714147),(416,9372081033455855272105),(421,74960485199097861758058647),(423,1153060608599883932),(424,4464575970687882510377),(425,4612100382032457539620),(428,427415423581759406123752360328824545656836),(429,17046683769),(434,1148557009912078523),(442,17047683198),(446,1148544911525994665),(456,9298240003517442941000),(457,139104932602025),(462,139101912670395),(463,633902378470248627224138178743),(464,15906611356),(465,106115020071065),(467,17780270328602092265278209970992627716),(469,1153060609002479789),(470,1139511872942481556),(473,1711436583985127484),(484,28683162828666156985474082927229408600369316020228),(485,10920765254751643549704),(490,117572721930475793989894150),(492,614074481177551579073395228692),(497,113262651236535),(498,5192923328737376479802746553565336),(508,1148531167496429742),(509,7084410014100092207255),(512,140754468438172),(514,122608164495519),(515,11806208975238779543577),(522,8633941019887496151101),(523,1135035760232996921),(524,136904768495769),(526,1663173),(529,5132046388158102434383758800199833),(530,1720444883825385566),(536,9445602261084432310432),(545,7971157823259966379557825250639876),(547,27984830499),(548,1117002666804420677),(550,11953868503918762827842),(551,2064477),(552,1044949476451098822),(553,127244054709397895025958953),(555,94569275646117),(556,8539208914063286591853024137355333),(558,1468216364308684866),(563,27985199154),(565,1035932928931324066),(566,8855513644349353476263),(567,208915598319661),(569,1135019818925662394),(570,127007083389097),(571,16912449657),(580,12080586804),(590,109964048670784),(594,1121500773102297254),(595,229256563843149),(597,76473450488743443375235225),(598,128452353245149422426865732),(600,1720504262822191198),(603,75264487766638966225690792),(608,77380661434337277672652981),(609,210470662604424519479910858758),(612,1657386792527847503),(613,2892097),(615,172879228499638258845803380607088704225286),(620,14027415752),(635,4371425195095725532393666776781342634942791686),(636,136902620930228),(639,9187383865151929393300),(640,1245257),(641,1459212463790161989),(646,100617462005913),(666,1558297154224087069),(669,7646782895129759473395760938139652),(670,13909408017268712341533),(671,14499559723433250127876),(674,25502392397),(675,34894767858749558841734676570284561398380527403012),(677,1144051208040030334),(679,112161730027669),(687,1720444882751332383),(691,1148521271623344298),(694,2535581008154745324392071835992068),(695,623994323983120696275606241364),(703,69822948220969),(704,13134590733973505613865),(705,14315182367881767813124),(711,23891640325),(719,77078356174462170967900328),(741,208915598368813),(743,77682819084247491966992497),(748,7343049350197241128486661276581930),(749,1067482319874220235),(759,13577312605488443564077),(763,9150639029325103300719),(764,69787045954246308550284045541491916804),(768,1139539913106489500),(769,1153060609002799285),(770,9187379374198229368985),(772,2515296122368746694291070814126084),(778,72846488539946319787458718),(779,62645021627684226989498506365157031991),(780,138554573168874),(781,1071985916682657955),(782,1139541013624758459),(783,1135039063399170213),(795,160950945634271493906367905828),(801,63473212942080005790860637184259653638),(802,633897842784581568847011946656),(806,1144016572147990591),(809,132507192058014),(814,131407411994782),(818,77078208564479684828078267),(820,9372026984762365821119),(833,7600927854263769874585),(838,101167217803416),(845,127005875413145),(847,76473450484245892672528553),(849,28991832114),(854,1153058409979125913),(857,15704498285),(858,1153058409375342745),(863,309519165960660268824035516457),(865,72544183289000886498983972),(867,1148544913539260591),(871,1720444883825385563),(878,14093884489946221781051),(879,945858734049574475075058393182),(880,4685968444563615367218),(884,17114652855),(887,1153058409308037273),(888,1148550411030372527),(896,1148557009912389819),(901,4685968447310448222249),(905,14351864145614343290884),(906,9372081033452633645225),(907,14499438098204019703812),(908,1769969080590188548),(909,14647012050793696116740),(910,17046683741),(911,14942159955973048942596),(912,1541621604640814286542195166150660),(913,15089787958356128956422),(914,37783101241484724075405353),(915,55315034657844536758034526),(916,19932323896),(917,11275280424),(918,3547457),(919,314470926191660839755829436457),(922,3252489),(923,14315015698961427202052),(924,1044962122109927615),(925,14610163604140780027908),(926,11806208975237974138905),(927,14942204997467551956996),(928,106115422937241),(929,14351918195407746891782),(930,3416427),(931,14610172612439680614406),(932,15532383704339938705427),(933,129660688624812113319378964),(934,869297544567750809),(935,130869614444426742494085140),(936,126033911165968225795260436),(937,130869835760325128897200163),(939,2285845),(940,3252501),(941,208915598368797),(943,3252503),(944,140754468831436),(945,3449113),(946,3219739),(948,38388006882157006745313305),(949,126941195970631135958483012),(950,126034501605920164077453380),(951,28454961202),(952,28723396658),(953,3514715),(954,15532464787827211018276),(955,193137990638882247014594314246),(956,58033051441885882312204330),(957,3383643),(959,3219749),(960,11031387167450875600930),(961,107605761648993897411944493),(962,3252519),(965,3449129),(966,1148550411634417830),(967,3547433),(968,28134854394218722342998023830923334404558232272900),(969,3219755),(972,918840439003775129),(973,15532644931812305838116),(974,127558852591785),(977,1024093),(978,3449141),(981,3547445),(982,14094924830806597451855),(984,1139543212648046780),(986,3547447),(987,1053952271551668296),(988,3383611),(989,3416379),(991,3416411),(993,140754603040961),(995,4686036004055584063548),(996,3350847),(997,139104127639708),(1002,7047228253789777281062),(1003,3219787),(1004,16107044889),(1005,508965585322131497),(1006,8523604052),(1007,1810629),(1008,127558852616375),(1009,127558852591727),(1011,76776087826070366322237623),(1013,3187019),(1014,13135162754355012919348),(1016,1080969476504428716),(1018,15772115115),(1019,129205234262170),(1020,140204444573889),(1021,14315177848892333588552),(1022,114856439230457069416792156),(1023,136905372786872),(1024,3416405),(1025,3449173),(1026,2924885),(1027,1139547608412659838),(1028,109964048924736),(1029,1139547610493231288),(1031,846777897163514024),(1032,544968543952085028),(1035,34156139324222143325405216),(1036,3514721),(1037,1071985916615409820),(1038,229255355883570),(1040,208915598770267),(1041,100064081731638),(1042,196271349284926),(1045,34156213174254879254175785),(1047,77378373745326615895974041),(1048,4685896368825018261526),(1050,3383659),(1051,4612100385330925314089),(1053,3481963),(1054,213310087823369),(1055,767580859659038056000489144342),(1056,1148520721666203814),(1057,9334921796642577555609),(1061,460568706937631955938328690772),(1062,15237857384426896064603),(1064,864791196094103609),(1065,3800308534800416170022),(1066,28253634610),(1067,8154289642427397644424),(1068,1139516821147672730),(1069,9408897950511454011578),(1070,14020390289410685239389),(1073,1121502422638174372),(1074,31132238202054700417024041),(1077,11806208974138462511129),(1078,76776087826070366322237593),(1080,1139547610761666747),(1081,19647258443769187041361961),(1086,38387564232361230203314217),(1087,1387144423317872681),(1093,14094177265709348806766),(1094,60453375341196063496044616),(1095,1148557009375445182),(1096,136904701452472),(1097,1878102211830980715),(1098,7084369478403971285044),(1100,419242000493698613502016469611255573823492),(1102,11363577185613537116185),(1104,1720444883825385534),(1106,9372081033453237698744),(1107,1121523314298642585),(1108,1044962120633450632),(1110,5111783784687130514673133671358613),(1112,1153061708111863998),(1114,1062978720179380399),(1116,828761848514101400),(1118,1040437629345521833),(1119,579387977797812130688010534940),(1120,188186834760201105790816354310),(1121,76169411023199041686585400),(1122,11363487116369903132708),(1124,5152326321277028084737661772038270),(1126,445696801706969278885585698857),(1128,139101912703165),(1129,17613853160288775911932482322849480708),(1130,138665909085562366276973805576),(1133,37782916629923850497703956),(1135,72542412176413470728290360),(1137,139104396091548),(1139,9445818464107142906029),(1141,1720444884228071486),(1143,27716837426),(1145,864791195288797241),(1147,106115154305177),(1149,13423018105),(1151,25300844594),(1153,13577366650333239763017),(1155,108208232837426736717086790),(1157,139651399745662),(1159,1720444882952609847),(1161,31133455709681563451449385),(1163,11363757335096324431908),(1165,11437553315291949621286),(1167,1153060609002922204),(1169,132506923622601),(1171,616564566909567840075748941973),(1173,4169446085955024232489),(1175,139104932602037),(1177,113262516822174),(1179,140204444623049),(1181,140754603040999),(1182,309519165923645181837409951785),(1183,115461787755114508074049590),(1185,8781695141206379913374),(1187,1148547113099509926),(1189,1612358492768493638),(1191,4612068860133399478297),(1202,136905304703000),(1220,115463853326546462927396895),(1242,1044962119492493478),(1243,886458763938100011655152197673),(1248,39881586403103923874613742100814422068),(1251,1144051207033487528),(1297,1116998272918429749),(1298,1116998272919437369),(1299,7084396501100978446393),(1300,819747499278868537),(1301,864791195288543289),(1302,13208377722364716572713),(1303,132506654941367),(1304,544989435344117810),(1305,3121509),(1306,563016481458847800),(1307,14462598659850004201478),(1308,1582191371073917402547305542893572),(1309,2089281327771555914135819929124868),(1310,6490866307219551037818199142367292),(1311,486445388296265769),(1312,1720444884026351671),(1313,869299194237984922),(1314,132507057873052),(1315,3383607),(1316,3088695),(1317,11437553315291949621270),(1318,76775644847477728295977072),(1319,3858156880803727915336147895655687836254994438),(1320,1333096279584350225),(1321,1612350796187099174),(1322,14499483139698522718212),(1323,1144042963648503892),(1324,1139547610694557877),(1325,15503646887),(1326,93695551328666912121307177),(1327,3481957),(1328,59380205125682),(1329,140203705983135),(1330,3481959),(1331,2941239),(1332,1080992560879296596),(1333,544997684500004920),(1334,1148557009375445199),(1335,12214411318),(1336,140754468577483),(1337,1630365194897940554),(1338,272377942098493339841698537508),(1339,1630363545428901930),(1340,1148554810352263390),(1341,1153058407294771353),(1342,563010433741979690),(1343,1630371791967707210),(1344,1085496718316355754),(1345,1153061708313125047),(1346,1630365194897940522),(1347,1071985917487964323),(1348,486447589332951090),(1349,195720318345252),(1350,569483248557709473859642834972),(1351,3383655),(1352,544994935116832809),(1353,37782289463144991978610713),(1354,18776927656597554358921924727409786884),(1355,762621844692321028586032504882),(1356,1153060608667033781),(1357,1121496924677259414),(1358,195720318378052),(1359,127558852616358),(1360,1135044011470151861),(1361,572015983461122098),(1362,140754200043703),(1363,1603343596932210761),(1364,1139547610493231287),(1365,195719982514212),(1366,208915598630972),(1367,3383679),(1368,4686017990756586233911),(1369,2924853),(1370,136904768397481),(1371,139104932602040),(1372,3514709),(1373,4464364296557258113044),(1374,8855491124149307170868),(1375,136902688039081),(1376,9445602263834016809135),(1377,869299193969549462),(1378,210015244476478),(1379,4058747620857481674793),(1380,1040432681274597526),(1381,1148524020402397338),(1382,594280739175997867031923064944),(1384,3137833),(1385,131949919076447),(1386,37782289463146641447387161),(1387,3416445),(1388,1153061708514517182),(1389,1139547610426122409),(1390,115758447536633894559694889),(1391,20737441842),(1392,3481897),(1393,1711436584052072507),(1394,1121500773102297238),(1395,623996742056138889707432247420),(1396,4685981960860928294960),(1397,1139515171880214682),(1398,1080992568865316948),(1399,131954818023449),(1400,1603350194404778020),(1401,14094177265709348806750),(1402,210015244378174),(1403,136902688022697),(1404,25569468472),(1405,1148554810352296158),(1406,4464575975085996171305),(1407,136905372475573),(1408,130857387475127),(1409,136905372377257),(1410,130857387474983),(1411,3449209),(1412,11843273601821239074857),(1413,127008492822678),(1414,140754200436937),(1415,197370860912702),(1416,136904768495785),(1417,5111761489374380279411777649475668),(1418,3416421),(1419,572023680512278584),(1420,3416373),(1421,140754200043701),(1422,1148539963388158127),(1423,210015244394575),(1424,160950945671164982053787009060),(1425,140754199961781),(1426,945879890288338208386951086135),(1427,140204444623079),(1428,1148548761762881719),(1429,130857454854345),(1430,1153061707843354831),(1431,140754603008187),(1432,140754603065531),(1433,1148521271623344282),(1434,1071984270166646953),(1435,869297544769233046),(1436,1612358493171146790),(1437,196819494158374),(1438,196819964190790),(1439,1612358493171146822),(1440,3121461),(1441,1148524020133961878),(1442,34156213174254879254159401),(1443,37782326334113491792052260),(1444,855787295844130979),(1445,10921224623562902765576),(1446,76775976888871055269470361),(1447,572019282264440900),(1448,128651250049133),(1449,1148557007965921461),(1450,132506722296015),(1451,1720444884227596335),(1452,98959737905157),(1453,23892639749),(1454,1711436585461309493),(1455,1711436585461358651),(1456,9372081033452633653417),(1457,122059683864726),(1458,828762948092846233),(1459,111228554966928626138578985),(1460,136904768397465),(1461,140754199945369),(1462,1720444882952658999),(1463,1603418372179566597),(1464,864791192536825919),(1465,423353140182282836482791560910560020586537),(1466,1139516820946329748),(1467,1153061707239137463),(1468,138554169466970),(1469,1603407919570575428),(1470,13423263798),(1471,869299193969451174),(1472,1085495069048692899),(1473,69822882502625414641688712),(1474,1117025214779031651),(1475,57491281268285738268900803298793144324),(1476,563012082405703748),(1477,195720250826797),(1478,4612194985665668800585),(1479,1711436584052072501),(1480,76776087785511577974014078),(1481,1071983718397690025),(1482,11363739320698083385380),(1483,10403111061),(1484,11806208973589176557600),(1485,828761848581218365),(1486,11806208971939909074975),(1487,1144019870952112191),(1488,108208011521562439939194918),(1489,4685981960308554997801),(1490,13355951675504417628234),(1491,38387453335714659312222246),(1492,101167217803325),(1493,208915598762044),(1494,195720251088973),(1495,3615854604862202765350),(1496,208915598770261),(1497,3501638963419682434023411454451053763412230148),(1498,1603350193397932105),(1499,767598993767958985974502326310),(1500,1612420065151172646),(1501,1612358492768493606),(1502,1657386792527667248),(1503,1657386792662171721),(1504,1121499673590669476),(1505,202317723713553),(1506,11437274092115052650518),(1507,76775607953990680858509482),(1508,202867143884836),(1509,127558852665510),(1510,25502392428),(1511,486442639517196329),(1512,210563725279268),(1513,1148557009375559900),(1514,1148557009375559868),(1515,1720444882751332411),(1516,140204444229815),(1517,544994935116857380),(1518,9187518984687166333080),(1519,1715941283123961911),(1520,77380661380294631497326750),(1521,23958667314),(1522,210019539738718),(1523,1720444884228071518),(1524,9445872506200273666228),(1525,13577312605488510672937),(1526,628946084140262211876436303984),(1527,89464679908407982143356936),(1528,1148554809680863401),(1529,210015244263455),(1530,27716763698),(1531,227055728255029),(1532,111230030895653536008077418),(1533,1612349146650828835),(1534,7084378472408079827080),(1535,102765483884304303647268932),(1536,767595368392479715489584840816),(1537,3449191),(1538,210563859537958),(1539,3449143),(1540,1135012669415194657),(1541,38386863053415099488682022),(1542,13208364209366475661353),(1544,11216124833512066236456),(1545,11437233557519181594646),(1546,828761848447000728),(1547,140754199945385),(1548,1720444882751332407),(1549,1603340847884443689),(1550,140754602672239),(1551,9371810780640545595444),(1552,61150978811081671992676506407816069168),(1553,14093884491596361588791),(1554,1396215943801511943),(1555,69519433296862026628866101),(1556,1612350796187099206),(1557,762626076966171219227253850162),(1558,9187343340453273739400),(1559,1148554810150625467),(1560,1148524020133961881),(1561,563016480049299512),(1562,563016481123303480),(1563,594281949503504287544094998620),(1564,76775977064478450689679412),(1565,4686036005155095937084),(1566,131405465313438),(1567,128650444644436),(1568,38387564232380472663433271),(1569,1153058409308299448),(1570,3121511),(1571,1144019870682701883),(1572,855785096552456355),(1573,15436677222),(1574,1711436584052023349),(1575,11437274092115052650534),(1576,1148550411902787771),(1578,1148557008100139191),(1579,1603343596931948585),(1580,1896077572711030825),(1581,1720444884026400827),(1582,3481969),(1583,106115154387097),(1585,572019281996005426),(1586,3023169),(1587,923343489412317364),(1588,1071986469458370723),(1589,1148557009375518942),(1590,210019539738734),(1591,1657393389933281360),(1592,136905372786881),(1593,140204444229816),(1594,3449189),(1595,128651249926237),(1596,4612194985665668808784),(1597,1153061708111864030),(1598,13577312604387119996969),(1599,1148557009912447198),(1600,1148520721598955670),(1601,7084378473507591471240),(1602,32644797429120939409686569),(1603,1153061706165346478),(1604,15705358435),(1605,17114587310),(1606,140754603040951),(1607,11437445232199628939305),(1608,1153060608667033787),(1609,1157531219791372454),(1610,4685968447310783823923),(1611,927847638392807577),(1612,102266795630643),(1613,131957302050973),(1614,128651249950793),(1615,109964048375872),(1616,13423345728),(1617,127006345191574),(1618,1153061708514156719),(1619,13422510165),(1620,12885893184),(1621,11585127268431583174682),(1622,1896075923175522342),(1623,1040435979876753577),(1624,4169446081556575019049),(1625,1085498367583789254),(1626,2679109),(1627,1058450378654703791),(1628,11363460092572981370921),(1629,3121521),(1630,4612194985665668546608),(1631,196819964190758),(1632,1071983718196175011),(1633,131949784834132),(1634,2031768),(1635,1715923141249425434),(1636,70728359116476656072007733),(1637,139654889193565),(1638,4612194981814492168239),(1639,905298297328558149),(1640,72845197051658138817970329),(1641,140204444623035),(1642,136902688047273),(1643,1715923141249425482),(1644,1711436585461702747),(1645,4169459615997574643762),(1646,1153058409308160169),(1647,4686036006805235810396),(1648,136905372475561),(1649,1638521),(1650,14020088508102268690485),(1651,210015244214303),(1652,210015244181535),(1653,115463853326510728799469615),(1654,7416419872882147139732),(1655,208915598319645),(1656,1153061708514205871),(1657,136905304703061),(1658,855787295844081823),(1659,37782916652443498103365680),(1660,1044957722989633672),(1661,136347831435357),(1662,3984960624771434192937),(1663,819754099503210553),(1664,1693453527530406009),(1665,864790095776915513),(1666,11806425149670294888473),(1667,1724930340504166426),(1668,15435849812),(1669,229263610118194),(1670,495452587550982185),(1671,1144028117692047546),(1672,25703497778),(1673,572011035054530615),(1674,140754200043673),(1675,3456766604104390090580079209756419800803966982),(1676,1148557008704118959),(1677,1153061707239137439),(1678,4605253625684767295239665572372161529819217924),(1679,4685968444563615342645),(1680,34155954726159423440871465),(1681,140754200355017),(1682,15121510078609214046209153087049875460),(1683,140754199961753),(1684,623996741687014832859635843196),(1685,140203236507831),(1686,1153058409979633848),(1687,109963243069492),(1688,206716306628649),(1689,1657393389933035568),(1690,1657421977235603536),(1691,114912656949447),(1692,8855491124150112477248),(1693,7220805245081456353340006162628614),(1694,12214804534),(1695,792332405635386331264662855733),(1696,9372081032906099441784),(1697,4683302148164768178864988335905138314336845828),(1698,14094177265705657679956),(1699,13208440772759499759657),(1700,11806425149670160670745),(1701,1153060608600146101),(1702,1085496718383702214),(1703,104465954168985),(1704,1062180362358285082164988190740),(1705,633901773527511777319536885920),(1706,1085496718383702182),(1707,16912449561),(1708,13577375657532561645641),(1709,1693459025088544889),(1710,1603340845535633449),(1712,202317723713613),(1713,579413973466484004255332565047),(1714,9408911461309597802659),(1715,92367097372725),(1716,1720444882952659003),(1717,109961364021272),(1718,139654889177183),(1719,14093884491596093153335),(1720,16643735637),(1721,93090424349583742737989661),(1722,28253675570),(1723,11806208973589243666463),(1724,12886147136),(1725,231454378844210),(1726,12987016786332638355488),(1727,118779765975004035110010884),(1728,115461271246285946663985246),(1729,1603340846676647972),(1730,136355146301539),(1731,1333096278779002897),(1732,112162871140533),(1733,65305546098163960627262069445190795268),(1734,1148557009911881881),(1735,16912679036),(1736,132507124949193),(1737,98966247743540),(1738,579410346246055599118494367794),(1739,1720444883556851791),(1740,9372081002115880681535),(1741,4612100382032457539625),(1742,24092885042),(1743,1121527164602753190),(1744,90069069184355891866329122),(1745,11437233557518980341782),(1746,4665370195080648227563423639461938),(1747,1062978718233223331),(1748,1153058398099668999),(1749,130857655976106),(1750,8486331036854419472534),(1751,15384863813639971684378),(1752,819750800968704165),(1753,1139541563380416668),(1754,1270064574820999191),(1755,1080990362929848404),(1756,1148519072331587747),(1757,10470252695),(1758,130857655845051),(1759,130857723322443),(1760,1333096279584350215),(1761,140204444229785),(1762,11806208975238712434713),(1763,279798931323641768027426439172),(1764,16913072252),(1765,1765453939715137602),(1766,136905171460297),(1767,1121523314298724505),(1768,15532721519394854182953),(1769,104466155413658),(1770,995398884292640925),(1771,886441843551989962457528729658),(1772,140204713124024),(1773,25569280050),(1774,1080994766009639021),(1775,1724175665335251888982071854546948),(1776,1148548762635387030),(1777,1139515171880214698),(1778,96718234826097957422948393),(1779,77380144857966264442167465),(1780,107605761446326966176481300),(1781,89464679908407982143356964),(1782,140754199847065),(1783,1751954682080706564),(1784,1139540462862295221),(1785,127556839325832),(1787,93696436785893249061896230),(1788,508967238213738569),(1789,210015244656719),(1790,435580206647277824011133123123935522635780),(1791,1080995314088116392),(1792,136904701304985),(1793,1711436585461702741),(1794,115465181766875636000587867),(1795,869299194237984938),(1796,1139516821349032106),(1797,1148557006153932970),(1798,1486237360290619461),(1799,37782326356634788933599264),(1800,1121528811856863416),(1801,1148549312122437783),(1802,21104029962086610243610200223252529156),(1803,9372022455321329320094),(1804,4612194985665333264454),(1805,1711436585126027349),(1806,196819494387719),(1807,195721459228708),(1808,11476992165),(1809,1139543211641413813),(1810,8634112164369112358984),(1811,9372004440922819870878),(1812,1040437629546848425),(1813,1720444884227645487),(1814,563009331411722281),(1815,9371999958209550753903),(1816,136904768413849),(1817,140203907670217),(1818,140754603040975),(1819,1153061708111470767),(1820,70124486750212318741995656),(1821,4686036004055382761527),(1822,1076482920313839767),(1823,4685981960308353646633),(1824,616563659809352239834249511062),(1825,1121499123834806441),(1826,508965588677738546),(1827,16107839691),(1828,126457259802709),(1829,126454038577237),(1830,195720318345284),(1831,1148547663124029642),(1832,11806479192865622122521),(1833,108504892618946119511457833),(1834,1080962875004919860),(1835,13355929156956256428111),(1836,1603335349118459940),(1837,229256563925083),(1838,563009333626634290),(1839,102266796671027),(1840,562167573919715776909369589954830655422470),(1841,4686035996358868475963),(1842,4686036005155968368732),(1843,38387453497865136886964274),(1844,1860056472474886203),(1845,4686035995259289739323),(1846,13356212885382383886434),(1847,819750801170038951),(1848,144292685089085652270550895188233391587332),(1849,140754603090127),(1850,581901339115189962309044076697),(1851,13691871431),(1852,136352864600133),(1853,13578415989046484197455),(1854,8560329690579020873890),(1855,1711496514147663997),(1856,9408839389971127525527),(1857,1144051210724892853),(1858,631424684523292548272991142056),(1859,140203907358895),(1860,104465886945433),(1861,99517145063575),(1862,1148557009039663291),(1863,869297544769233062),(1864,1148544912465576102),(1865,1135039063399162028),(1866,1157565307470733518),(1867,792351145461658711015782809702),(1868,12819071131),(1869,616563962446365230607137955890),(1870,1153061707843092655),(1871,208915598811227),(1872,1071985917487956135),(1873,1080961229026295973),(1874,229256563884123),(1875,1085494516138827945),(1876,128656283090969),(1877,1603343596663513133),(1878,37783101322573157069447209),(1879,1040435979809628329),(1880,13422510105),(1881,633898146676441610717519790248),(1882,9372081028507380973679),(1883,131406606360739),(1884,70126220802706441380372646),(1885,869298094726373530),(1886,8892371083904719020190),(1887,96718677547956825762471968),(1888,5111746634093761217821305480249447),(1889,1121528813870030973),(1890,6490940583319676394946374402482217),(1891,4612172441275964235802),(1892,4169459615445604016169),(1893,140203773485214),(1894,860287595661549730),(1895,1148547113099706558),(1896,8707921670213134147747),(1898,102815747006615),(1899,32702359267595289571606092986163790208524798263300),(1900,13134838447348187299893),(1901,833265448208531605),(1902,11806208971939439157275),(1903,74962256307203669542961260),(1904,76776087758510867172016166),(1905,4612194985665601691721),(1906,623991299749885082857206480954),(1907,1121499673456353444),(1908,869298094457921700),(1909,8486074289889250803750),(1910,1148557009912447166),(1911,1612347497383387183),(1912,14056927950303098576937),(1913,9372062984418702459000),(1914,9372080998817211940988),(1915,918833840860192924),(1916,9298240005718479437935),(1917,4686036006805235785801),(1918,231454110310453),(1919,1711507513290866814),(1920,129758144225455),(1921,138554573144173),(1922,9150404781666642337833),(1923,7600900822769125843102),(1926,633902378470248604131441172660),(1928,1144016572014461012),(1929,12483239994),(1930,1144016572014461049),(1931,11363577186163292930067),(1932,846776247090618516),(1933,74962256307206961366515768),(1934,136905372475575),(1935,9371765743541136859193),(1936,1720444884227727407),(1937,206716306726967),(1938,104465887043737),(1939,918837140468826260),(1940,139104932602009),(1941,139104932602039),(1942,5111761500859396944701738441474101),(1943,869298094457921684),(1944,76776087826070363704844469),(1945,76775497467182671778463902),(1946,475425196851623666408468758620),(1947,4169446102447296012329),(1948,121508182917277),(1949,14094456515277745717310),(1950,139648178307157),(1951,17046896766),(1952,1144016572014461054),(1953,10201235529),(1954,140204444229813),(1955,11474383756343522959385),(1957,109963377582134),(1958,1121502422705283220),(1959,1080992568865448047),(1961,15704465514),(1962,1135006073419169829),(1963,38094646352575030115476774174121510233378448785412),(1964,140201558548671),(1965,819747494782476325),(1966,864790095776391193),(1967,1711471770638966869),(1968,9298240003516906070080),(1969,9372081028507381448758),(1970,1144046262788341919),(1971,1638552),(1972,209463877877798),(1973,76775645045663053291045066),(1974,864791189650923579),(1975,864790095777169465),(1976,1116992771199557683),(1977,864793395117137981),(1978,96722920871109212194373692),(1979,13577366650333441122352),(1980,15436030054),(1981,927842140230459543),(1982,1085498367583838409),(1983,6004246909176448154298186335551512),(1984,8486367065097252626491),(1985,93095774477390448622878779),(1988,77380661164111953510400169),(1989,111225344855154132972478505),(1991,1058450378587398298),(1992,8486367065098930667583),(1993,9187559539625008996504),(1995,508965585456373801),(1996,628946084140046037994810884199),(1997,127008559980710),(1998,14094393464882962882654),(1999,1148554810352296126),(2000,1148554810351902895),(2001,69823694150352510267965598),(2002,106115422822521),(2003,9372062987717371166783),(2004,16644636792),(2005,98967321477157),(2006,138554169589859),(2007,24361320498),(2008,13135135721761327120452),(2011,1121502422705283236),(2012,70729244807920410675757140),(2013,9150665994297548857451),(2014,9372081028507381202968),(2015,131954817794129),(2016,9150449850652828827709),(2017,927846539149631651),(2018,14094393464882962882622),(2019,945862965659049147835735859294),(2020,819754096348790841),(2021,900819993112813625),(2022,38387564223372725196677199),(2023,572019282264277054),(2024,756688308402659385),(2025,7600927854263769931926),(2026,1603350194001715241),(2027,229254751510581),(2028,96716463925153882997784605),(2029,869299193969549478),(2030,911184321846357446455812587561),(2031,68726054101069),(2032,991249),(2034,1441187619047669777),(2036,563006583974764585),(2037,9150512907099087233144),(2038,103366643802266),(2039,4685954936510895005737),(2040,1144052859925217364),(2041,1058448727910678691),(2042,76473229051235223052034201),(2043,16107118704),(2044,9445872506752915439803),(2045,25692219556204164505796614),(2046,11363951000326332964917),(2047,1148554810351870127),(2048,767579046122919354892242370616),(2049,14020606465495427686492),(2050,860288694569083016),(2051,76171108344352201986490524),(2052,1080995317913796767),(2053,4746653357707864504175230284865642),(2054,126455917600820),(2055,100065759371318),(2056,12215058486),(2057,767593555003750291345859493947),(2058,105563317510208),(2059,1715931938080702502),(2061,9408956483562110443640),(2062,1612350795918270511),(2063,9150395774467387613225),(2064,138554573168797),(2065,139651399532629),(2066,17047289982),(2067,13577312605488443564073),(2068,100061799948342),(2070,131954818023509),(2071,911181903994965917928767979572),(2074,1153058409375342773),(2075,93698835389612159373131798),(2076,136904768299161),(2077,136904768413877),(2078,10403119253),(2079,3800470667685737717801),(2080,594281948101790429818843988009),(2081,7084369463003761303576),(2082,1657454962584436816),(2083,810716658041102397),(2084,140204713124072),(2085,563012080190791721),(2087,72544183153929732525563968),(2088,1878129702909468727),(2089,1441187618913452049),(2092,76775645036653103243313237),(2093,1715941283123912759),(2094,1121528811856863385),(2096,572013783833600055),(2097,927847638929727662),(2098,1121528811856781465),(2099,14094370921041806483550),(2100,136902687924377),(2101,140754602934335),(2103,140754200436888),(2104,869298094726267039),(2105,8633932013241286017178),(2107,119988322814695694584037380),(2108,14056711751131027808281),(2110,1144024262890971208),(2111,140754200109225),(2112,810740296265965623),(2113,911196412949475699200350797889),(2115,72544183117894342329352276),(2116,9372026982013318267006),(2117,623994323982949552891488075886),(2119,75264487744103924450631848),(2120,109963377287222),(2121,1117006520397004885),(2122,864791194214498361),(2123,113261980008599),(2125,136905372278937),(2126,1139547607875961019),(2127,140754200101057),(2128,1153061707239137467),(2129,4612100385330925314068),(2130,8855473066866287550488),(2132,579425458704555288234306822208),(2134,210563053838389),(2135,5111761500859396917672441142952044),(2136,13355938164705535516714),(2137,9298240003517442941013),(2138,1040445327000658083),(2139,1121523313560445097),(2140,1080992561953103956),(2141,1139547609687924923),(2143,8855491107653075984456),(2144,911200644558887350154822533228),(2146,127558852403371),(2149,1053939631262097570),(2150,8892375605648972603550),(2151,1661890392088027209),(2153,616563962151501118733152485528),(2154,1121523314298626201),(2155,1148544911861473443),(2156,1058472919582498986),(2159,1896084170183860260),(2162,1148554810352263352),(2163,11806208975238779568157),(2164,1135043461243666541),(2165,9445818463007429484711),(2167,13209003790334295916614),(2168,1333164457022914577),(2169,9445881516151394648251),(2170,206721072414841),(2171,72542928437517668112367700),(2172,8633913996089433268287),(2173,1053937981793280162),(2174,4612172458870365184074),(2176,1153061708514123951),(2177,7084306412612870471737),(2178,1153061707239088311),(2180,231460084039801),(2181,210569363112057),(2182,4685914399167117451317),(2183,25502392380),(2185,563009333358190666),(2186,1058449279075770522),(2187,140754200101033),(2188,129758144356522),(2189,76775976713197679083331623),(2190,140203773485279),(2191,140754603008190),(2192,140201558532283),(2193,10201284693),(2194,9445872508402115453085),(2195,14832722119),(2196,616564566909567840075749171364),(2197,136904701190297),(2198,76773873942032803559751850),(2199,72544109371460340682129560),(2200,633897842784581568847280406688),(2202,4888650045273935996549749370355880),(2203,93700236927767371984592937),(2204,4746653357707864504175229479501884),(2206,38387564223372723652878391),(2208,9445881505703886594222),(2209,140754603065503),(2210,13423018074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475392 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18846e68513217d 0x1ac20efd0b91e9e 0x56c358451b866e 0x1f663ec896491af) (w 0x19cc37985510ae5 0x57c75f8413076a 0x2bb2567c6210706 0x56c31089db1656)) (q (w 0x20643968ace981f 0x303a567c87910f6 0x2b3a607c5170a3e 0x26544e88b8f060e) (w 0x169423281c8959f 0x298c0ad806f0b46 0x188c4fc41c98c42 0x2582629cc770a66))) (q (q (w 0x188c0ad9039181e 0xa2c0374c0f8fb2 0xdac0638a6308be 0x2342098e25137a) (w 0x188443d872d0a3e 0xc4413f815f02b6 0x1f640ef8e2f12c2 0x235c1928e9f1352)) (q (w 0x25ec01c801f157a 0x27e46298961181e 0x23669c87d90c46 0x25ec3ec904b1a71) (w 0x56c5b48abc82bf 0x57c1a288d68517 0x236502808d0516 0x1f64717815b009d)))) (q (q (q (w 0x2afc87c415f83be 0xc1c00f8ad512fa 0x34e428f89e113f6 0x258c0af80a518a6) (w 0x44e200fc7d90c46 0x2bb2145caf72076 0xa2c55e4ad58a2e 0x27840ad8415003e)) (q (w 0x188c4b1815f0a3e 0x2da44b1401f8fb2 0x1f64311815b15aa 0x1ac41a28cc882bf) (w 0x57c55e8acf12c6 0x56c3108c2f1a72 0x188c0ef8e2f18a6 0xcc4805415f8fb2))) (q (q (w 0x7c3588dc3068a 0x188c0ad81df1c5e 0x23200fc15f0fb2 0x38bc0ad801f009e) (w 0x412200fc7d903be 0x7c77c808d82b6 0x7e0ef87d91c5e 0x2360ef808d1429)) (q (w 0x2b5c0468e9f1425 0x2364fd87d90f9e 0x258c00f8f931d51 0x258c63b8ace82bf) (w 0xed46e280a48517 0x284c7768701011a 0x258c0af89950516 0x28544e8801f0c42))))) (q (q (q (q (w 0x1c92046c7d903be 0x284c63b81c921f2 0xcf44be89952092 0x27440468e01068a) (w 0x1f640ef815b142a 0x3bc44d1408d803e 0x2941db896f010e 0x57e0e4801e810f)) (q (w 0x24f42058c651fb9 0x12b20e4c5ed04fe 0x2a543dc83c9087e 0x81c09380f101d6) (w 0x33dc43b886f0ba2 0x33943bc8ec71c1e 0x25bc4b6853309ea 0x246446e897912ea))) (q (q (w 0x3dcc04381c91136 0x189c177815f014a 0x188400f8dcd1c02 0x1f642f6833d068a) (w 0x24ac4c14087811a 0x1f6404389e71336 0x37341a2833d011a 0x9c2043c621003e)) (q (w 0x21c4eb89730bda 0xd1419e808d0fb2 0x2e44310801f1b9a 0x21e19e834503be) (w 0x27644f4892b1309 0xcf40439049133a 0x1f640ef8dcd068a 0x23400f815b0c42)))) (q (q (q (w 0x21c6e68f66810f 0x21e46b801f0c42 0xb2c35586fd1215 0x21c46b832b0686) (w 0x7e00f81df02b6 0x4302043c70d1a45 0x211c28b896b1e52 0x2364c28c1b162a)) (q (w 0x15440c281f10d19 0x211463a8d1d0b16 0x24444ec8beb1092 0x286c2f5894d119e) (w 0x261438e8a030aee 0x3ca41f24127864a 0xc9405281270e06 0x2834046899d00e6))) (q (q (w 0x17ac28989e90b66 0x16fc844408d9436 0x1cc052415b8b6a 0x16cc5068f991e6e) (w 0x23428989b313d2 0x2f34510815b130a 0x285450d85eb003e 0x286c7018a20811b)) (q (w 0x57e86a8f3c82b7 0x3b244ec8f291e79 0x152c4c2815f133a 0x286c00f8df913d2) (w 0x2aa47cc415f942a 0x41620e4c703206a 0x1cc7cc41df82be 0x2920f8ca0d1192)))))) (q (q (q (q (q (w 0x2d144ce8073024e 0x261400f89d903e2 0x285450d85eb141a 0x28340ef854b0392) (w 0x2854046815b02be 0x2a9c4fb408d93ee 0x286c66a89e902b7 0x23443a8c75142a)) (q (w 0x2fac4ec415f8676 0x49c0f841c99436 0xa9c4fb892f1872 0x7c50a8a1b02be) (w 0x3472093c073014a 0x332c2b68a030aae 0x2534467891113ee 0x29451085770bd6))) (q (q (w 0x72470f818510c6 0x26142f581271442 0x285450d801f02be 0x21dc62e887518ea) (w 0x2612093c08d10de 0x56c50d415f98ae 0x23443a8c75142a 0x27a42a5815e82b7)) (q (w 0x31d4093899d02b6 0x286c50a808d10ea 0xfbc1f6800a811b 0x41044b6412786c2) (w 0x1794272849882b7 0x2fdc4d9415f8bc2 0x77e4108a028393 0x2920f8c5fb10de)))) (q (q (q (w 0x1f944318717054a 0x2bc422e81850312 0x32fc2228c7509aa 0x2fd45c488750b3a) (w 0x27dc38e8bcd151e 0x233c488911b03e2 0x17ec506857508d2 0x22c50d892f1442)) (q (w 0x55c2ab813a83e3 0x26404b82a107ae 0x1c5c3e48723054a 0x2bc43f287e90312) (w 0x21e421a8c7508ba 0x332c74f8b8910ea 0x253446789111406 0x13543178a210aea))) (q (q (w 0x15d44c2859d197e 0x4ee86f8874812f 0x280c5e08e9f030a 0x6940d789b31926) (w 0x286c58d8a0d130a 0x40944978a210116 0x20b456b81de82af 0x28342348157012e)) (q (w 0x286c51085fb0806 0x24bc04581f112d6 0x397204bc985204a 0x28842fd85751996) (w 0x24bc0458a1b141a 0x389a04bc097204a 0x305454d84a5018a 0x1cc0468b4d00de))))) (q (q (q (q (w 0x25c81288a50066 0x2ebc0524157864a 0x276419e88a500e6 0x6bc4ec82f91e7e) (w 0x25c0ab89b3130a 0x25e8128a0d0aea 0x3e4c0198ec31441 0x25e812809721aa)) (q (w 0x1c0c43687e7225d 0x16cc69184630e0e 0x3e3c0524157a04a 0x2c6439c814910fe) (w 0x37ac06087890a22 0x196c79f81a5187a 0x12dc59585a71cfa 0x40942d9819308c6))) (q (q (w 0x26140ab89d9060a 0x23450d8097133a 0x26cc7008f3c83bf 0x28844fb8ccb106e) (w 0x55c4ec81df0066 0x55e4c28097133a 0xa643d287910ee9 0x2d1c43a86070536)) (q (w 0xc141c18b8f1c5a 0x4ec74f41df8326 0x286c82e8f3e8277 0x24440ef89d90276) (w 0x28340c9894d119e 0x7c638e8a0313ee 0x78441686711819 0x6bc2338bcf0f0e)))) (q (q (q (w 0x64c4d981c9052a 0x3d020e4ca0d0aea 0x26144ce81c91cea 0x3cf419889f71e7a) (w 0xcc50d81c9011a 0x27dc81281f11442 0x261404b899d02ae 0x2764794896a811b)) (q (w 0x288404683050616 0x25c4ce902503e2 0x1002046c157130a 0x1c0c52c8097a24a) (w 0x4344fc4157874a 0x72656985551ada 0x59c5a784591105 0x28645098a011416))) (q (q (w 0x113c7f88f03186e 0x146c2d981570392 0x24c73841f1811a 0x35840c88439099a) (w 0xc7428385270a46 0x1efc62e8aab21de 0x200c601885508b2 0x220c440888518ea)) (q (w 0x282c75a81670aea 0x232c4c18a191402 0x141c04887188323 0x111424a42719712) (w 0x28dc3eb8271093e 0x1b6c12c86310262 0x2abc43a88030dae 0x149c2fd86b910de))))))) (q (q (q (q (q (q (w 0x43f4437877b0263 0x22ec49c88fd0d72 0x33cc08685fb13f2 0x7240f885c70322) (w 0x16cc0ab8ff1089e 0x12920c8c08d0a36 0x2c3a0f8cc151c4e 0x6b60d68641078a)) (q (w 0x3fc4138c5171f79 0x6443868d2316d6 0x1c642428a368323 0xa2e2bc80f11a4a) (w 0x25e44c8857f1375 0x7347bd82e68677 0x1cd47bf838c8793 0xf5e39f873b0f8a))) (q (q (w 0x8221f2cff90d91 0x10dc53985d70c52 0x1cfc39d87970e36 0x134c29143ed8aee) (w 0x113220ac45d099a 0xdcc619443f996a 0x14342358d4e889b 0x1216556893488d7)) (q (w 0x2d72256cad706f2 0x113c62644b795ae 0x28e2269cad70d6e 0x408a26ac909118e) (w 0x23604689f70a96 0x2452272c3351989 0x144c498454b8a1a 0x25142bfc5b3125a)))) (q (q (q (w 0x2f0449045d19fc2 0x2b5c74f89348baf 0x1ca4528471d908e 0x1ec2394c945061a) (w 0x96c257828f11a2 0x177c34b869511ce 0x96e323860b0bc2 0x2b840f381a51aa9)) (q (w 0x1fc353828f90ce 0x24a418985d10106 0xcc4a2825b0e0a 0x79a257c5d103b2) (w 0x2b84028cbc300a2 0x1ce6353886718ba 0x1744041807f0626 0x1ce23bcc4af1282))) (q (q (w 0x25042e8808300fe 0x12cc2f24739895e 0x18041608e210a9a 0x247442183a50f96) (w 0xc0418689151242 0x76439c82ef062e 0x245218bc7791252 0xd0c39cc9310a2e)) (q (w 0x449c2ef47799016 0x17a431086d10b46 0x414c3408bc306d6 0x2b843c587d31092) (w 0x764041808521e2 0x1de449484af1282 0x1e462e88317128a 0xef42b984cb1fc9))))) (q (q (q (q (w 0x14b437a808d0aaa 0x20404286d10d96 0x175a265c073124a 0x10440c285d7876e) (w 0x213c3c5872d1b0e 0x132c2f486811092 0x24940418081010a 0x317402844cb80e6)) (q (w 0x1fc3e887d30f16 0x24d2028c5d10106 0x144829836b0996 0x24a425789410f22) (w 0x174418b89450ef2 0x174418b8945059e 0x20c03f81e280a3 0x176c2f043178326))) (q (q (w 0x12be2e886471502 0xc5c3c48ad70909 0x25241b58d55034a 0x121648e85d100a2) (w 0x2b843e9830520a5 0x4460888dba8997 0x25141958707166e 0x219c1ed8ebb1a62)) (q (w 0x1e24256892515c2 0x17446aa81a5062e 0x132a256c0511292 0xc5c25689290706) (w 0x43140d28181039e 0x25242e881d91aaa 0x1214257891d00a2 0x2f2c1f182e4862f)))) (q (q (q (w 0xbbc17981a51242 0x374452881e31252 0x20c03f88490f16 0x25040c985fb0ba2) (w 0x1444a4891d062e 0xc5c4a085fb0d02 0x1444a48083010a 0x17ec38e868083c7)) (q (w 0x20c0428ec31282 0xb9602881e31292 0x1fc2e8828f00f9 0x24a417289450626) (w 0x34cc4a0428f8106 0x1f44338c5d051e 0x1444a48083010a 0x14617289451252))) (q (q (w 0x146c147cfe11289 0x1462e881e300a2 0xdac1d290531251 0x7c867867e83c7) (w 0x1ffc49689311282 0x20c042833d1122 0x18c01f8061117e 0x251402080650086)) (q (w 0x19f2172c0511fc2 0x20c04283178bd6 0x18445f866d003e 0x1940218063007e) (w 0xe947db44858082 0x3f940f185d6895b 0x1214188884f0e5a 0x12b44a089251252)))))) (q (q (q (q (q (w 0x2514028803300e6 0xb5c0f341e39fc2 0x3f941b58bc11242 0x24a418880cd20a6) (w 0x1d8c041807f0102 0x213c39688490f16 0x25247618941090a 0x15fc35842d780a2)) (q (w 0x24540f182d7066e 0x3f844a2809d05ca 0x3b0c242894085af 0x78c3e9894918ba) (w 0xdac494891520a6 0xb1c1778337067a 0x3f844a282d7058a 0x32c82941e380a2))) (q (q (w 0x2122065c383060a 0x7c33e82d798b2 0x22fc04180851282 0x10c031803f00c2) (w 0x31c4028804100ca 0x22fc2f880cb1252 0x10c031803f00c2 0x78c48e804100ca)) (q (w 0xb5c24240cb80a2 0x18c01f8061117e 0x247402080650086 0xcc4a0805103c6) (w 0x247439480cb1292 0x2f2433d40cb83c6 0x16b44a0801f0bd6 0x6140418085059e)))) (q (q (q (w 0x14445f85770196 0x10c031803f00c2 0xc5a0f1c04100ca 0x25240198941003e) (w 0x1e2c58a88491c3e 0x20c0428d870f12 0x18c01f8061117e 0x78c02080650086)) (q (w 0xa3c02880cb030a 0x32e3838d2c80a3 0x414c3e8878b21e1 0x76415383050706) (w 0x274066854a83c7 0xc9454d82c5016a 0x6140d281af1242 0x1fc0408d8703ce))) (q (q (w 0x10c0288a8d0106 0x18c0208065007e 0x1e2c3b1891d00c2 0x49a03fc1e30fa2) (w 0x5f40e8807904c6 0x2532066cbc1094a 0x33449083c319a6 0xdac1b983b5124a)) (q (w 0x76403f90531fca 0x1fe0f1891d00a2 0x2f04235817d0a19 0xbbc02881d906d6) (w 0xbe44908311122a 0x103c1da8f24819b 0x3341d9887b0e5a 0x24544908931126a))))) (q (q (q (q (w 0x247403f831105f2 0x1fe041808103c6 0x22c066c707213d 0x211a03fc07f1252) (w 0x2142fd86811cb6 0x1fc4a089350106 0x78e63684a480ff 0x24942f488711251)) (q (w 0x43c407a8c1b060a 0x69449081e3123a 0x7642ba8b39181a 0x2124601878b18ea) (w 0x18ac5e18845155e 0x1fc4a480331282 0xfc0218051151a 0x184031804100ca))) (q (q (w 0x2f647ae90f083c7 0x248469389151646 0x1e2c6018575181a 0x25040ec8bc31092) (w 0x10c0288a8d0066 0x18c0208065007e 0x78c4a686f500c2 0x177a01fc07f1292)) (q (w 0x205c2f4876114e2 0x31fc2a889310a5e 0x21401f8621003e 0xcc4a080830102) (w 0x78c4a686f5126a 0xfe147807f1292 0x1632020c3a51dd1 0xcfc6684043832e)))) (q (q (q (w 0xa742334051851a 0x18e289892c80c3 0x251401f8cd51231 0x18e49880631fc2) (w 0x246403183450e71 0xfe7f08945007e 0x19642d281bf00dd 0xcc4ff40638b6a)) (q (w 0x379c12d406593fa 0x282450885af0c16 0xcc5c285750aee 0x16f46f3407f8e0a) (w 0x27421180da8103 0x182c0b082bb12ce 0x270c14b836b13e6 0x234427e8033072a))) (q (q (w 0x2fd43d082b51e0a 0xe544e1829706d6 0x1fe0c9807f0066 0x1fc4c085bd0d3d) (w 0x2344305803309fa 0x20e0198fa880ff 0x2664041807f0d95 0x182c01987051532)) (q (w 0x1dc093912c80ff 0xb34037408380ea 0x27aa06dc3f5010b 0x36544c94161a246) (w 0xa7c83b41bf932e 0x23b43838da883c7 0x23741e58dc10616 0x79e01280210b76)))))))) (q (q (q (q (q (q (q (w 0x17ec46c8f291219 0x370460d830b11da 0x9401088dd0796 0x401a0f3c1e7120a) (w 0x3a7a12dc81b042e 0x23e448689051ed2 0x9401386f50df6 0x23b462d88e8851f)) (q (w 0x29943818073110a 0x4343158b39121a 0xaee1478911004a 0x1b5c167c55511f1) (w 0x9c2d08a65110a 0x419a16bc575004a 0x23e2167c06f059e 0x221416788e917ae))) (q (q (w 0x240459d891114ca 0x1c1c47682d70c6a 0x9c47082bb120a 0xaee1478911004a) (w 0x1b446e871511c9 0x20cc3c787b50796 0x9401080271676 0xcc38388ed1222)) (q (w 0x23c2013c2bb051e 0xcbc47a8cd50a26 0xf2c03688dd11ca 0x1c0c3c787b511da) (w 0x43459c890d1066 0x244415d8027120a 0x9e0128021051e 0x1b6484851511e9)))) (q (q (q (w 0xcb45b24027804e 0x42845608c8a851f 0x440464542bb871e 0x334c48842cf96ee) (w 0x23b45f783c3120a 0xa740c280a510c6 0xbfc16f82e103ca 0x1e3c01280210046)) (q (w 0x1b45b588d90f6a 0x2c8c47242d7804e 0x20cc01388dd05ae 0x305c03688e11c3a) (w 0xb5e036802711c2 0xb8603680270d5d 0xb84177832f1849 0x387441987b500da))) (q (q (w 0x1ad446c42e185ae 0x37041e5830b11da 0xb5c17088dd03ce 0x20b44198b150f1e) (w 0x9c01280211c3a 0x3c04645402780da 0x9a036c6ed0dd6 0x20c447040278aea)) (q (w 0x2ef4310820083cf 0x208443b8c5d17d6 0x9c47e827f11f2 0xb2a100c90d0bf6) (w 0xb5e2d98dcf0fce 0x23d2170c51f11e1 0x1bf416b88f10a26 0x9c47e820111da))))) (q (q (q (q (w 0x18c1a042018cda 0x17ec3368b8d003e 0x243401388fd0b6a 0xbfe231879c85cb) (w 0x16d447c82e511e2 0x9c47e820111ba 0x70c1e588dc8403 0x20c443a88e50f16)) (q (w 0x8c2998555171e 0x9c47e80250042 0x244447688e111f2 0x241437d87071d86) (w 0x243401388fd0402 0x30645688bee8403 0x44ac47288dd05f2 0x8428f88d91c02))) (q (q (w 0x241401388fd004a 0x23b437a89110066 0x2392172c2010e06 0x8c70090d503ce) (w 0x1c0c476802711fa 0x80437a89110aaa 0x23920f3c2e511e2 0x3e4c47088310fc2)) (q (w 0xb9447885b303ce 0x9c47e80230aaa 0x23b437a89110066 0x79e47c82010e06) (w 0x1bbc46e82f311a9 0x2dac47288e1052a 0x9401080231c02 0x8601388fd03ce)))) (q (q (q (w 0x23f40f38d2305c1 0x8601088d9004e 0xbfa011c3431885 0x145448440258b6e) (w 0x250a010c8f50042 0x79e47b80278ca6 0x2a100cb511041 0x87439542e18de2)) (q (w 0x10cc11d913085cb 0x1dec5f381308477 0x43f435c886f155e 0xfc01085390bf6) (w 0xb941808d3c8263 0x1b5469a842885cb 0x40c6da4301876a 0x1002188c35506ba))) (q (q (w 0x180218bc7050746 0x8ea1a0c3a50746 0xc5c20086cb02ca 0x8ee1d283350df2) (w 0x108e27585ab0b81 0x11e423d80d116c6 0x10ce03c845f1b62 0x11ae6ff86690851)) (q (w 0x115c71085ab0bca 0xe9410e833508c6 0x12b62e08478890b 0x3e747e285690601) (w 0x12b422a890717da 0x217c62e8a65155e 0x1a947b586a710ce 0xe94172821d066a)))))) (q (q (q (q (q (w 0x12f42598433090a 0x2bc2a6805d0972 0x1a943688b750582 0x87411d83a5066a) (w 0x6146448bda8603 0x118c23585aa890b 0x12fc25d8433090a 0xb0411f879908ae)) (q (w 0xe9417286a516ea 0x1b141a085e90476 0xc0410e83351aa6 0x1a9c31086168603) (w 0x1bc0bf8de304de 0x118c20f842703a6 0x2c288840108aa 0x8ec69e82e50aca))) (q (q (w 0xb040b18165043a 0xcd45ba80cf074a 0x108c67c41d38602 0x1e422f8b631b62) (w 0xb0406a80cf03a6 0x87419a86a516ea 0xe9418b8301074a 0x144406782c283a7)) (q (w 0xd741118da0819f 0x2543cb84671956 0x4dc26b8d1700ce 0x243c1e68a4b19d6) (w 0x843dd829d1482 0x2bf44b84223807e 0xc68b423b937a 0xf34111813709ae)))) (q (q (q (w 0x8ec14e8a41121e 0x29945578a47120e 0x1a9c430886710be 0x118c001c03f0042) (w 0x88c77f426f88aa 0x29944308ad71bae 0x217c5238aaf10ce 0x1a4c21442238d4e)) (q (w 0x37fc3794301885a 0xb040cd8798862f 0x88a20fc33500de 0x138c2758f9b0bce) (w 0x3a5474e44238aca 0x322c74383e90b82 0x37cc1b384230ac2 0x1a940b180d501f6))) (q (q (w 0x1424037816b0192 0x2b9c7818c3481ab 0x19143718e950426 0x158464585631d0e) (w 0x108a213c44f0d4a 0x108e0b580fb06ce 0x1a246c885e10445 0x10b421487090d22)) (q (w 0x109c211814f20e2 0x5ac06486a501aa 0x356037817d02fe 0x304838826f0a21) (w 0x1834799414f8192 0x3446f985c10602 0x88c00184550a22 0x1912111c6a50192))))) (q (q (q (q (w 0x88c2318ebd0e12 0x1a940a780fb06ce 0x5f40bf816b00b6 0x16ac7098510829f) (w 0x39cc170422388c6 0x3446f9426f8dfe 0x10a2068c45f16c6 0x17040688f59062e)) (q (w 0x346352822304de 0x30483880fd02a1 0x16c0a780d107d6 0x1760be817f00ba) (w 0x8ec330905110c1 0xc1f486f30d4e 0x118c22f83670016 0x58c06780fb08aa))) (q (q (w 0xb0c0bf80d500ba 0xcd4064806f0582 0x74c69e82e5043a 0x322a001c41f00b6) (w 0x30cc23b405d9982 0x74c001836b089e 0x1f74487400385ca 0x25a067c9a51372)) (q (w 0x36aa04bc3a50df2 0x26ba068c5e709c6 0x287c4e18a0920c2 0x3f67b889c281ab) (w 0x53e1cd8dd50801 0x27544c0903f135d 0x28242ba8a091386 0x369c259815e82a3)))) (q (q (q (w 0x58e514844c82bf 0x282a0e9c85d0d71 0x88e4c9897b0456 0x8ae4bd810d12fd) (w 0x2e1a11dc03f1475 0x1cda170c021007e 0xfc52a42e5807e 0xc5e01f873a8603)) (q (w 0x1cfa025c03f0095 0xfc03343e9807e 0xfc39140678042 0x843a143eb8042) (w 0xfc3a3441f807e 0xfc51b44238042 0x8438944278042 0x1136010871a8867))) (q (q (w 0x115e01f80211a85 0x1a235c0210e2d 0x8438f40078042 0x12b60108dc6890b) (w 0x9d2257c0210eed 0x8438c42758042 0x12fe01f853e8977 0xa0e010803f0505)) (q (w 0x130e010803f0985 0x132e010803f1181 0x135e010803f1a39 0x1426010803f1cc1) (w 0x4d601f80210269 0x146e01f80210ad9 0x14ee01f80210a75 0xf56010803f07a9))))))) (q (q (q (q (q (q (w 0x349229fc0211bdd 0xd622a5c021007e 0x190a1acc03f0042 0x13da2b1c03f0042) (w 0x2eca27bc021007e 0xfc390456d807e 0xfc0108d3a8aff 0xfc0108ffa8ba3)) (q (w 0x8401f8a948baf 0x8401f85468be3 0x63e01f818e8a8f 0x3b5a300c03f0c11) (w 0x846fe4609807e 0x8401f8dde8c2f 0xfc01088988c87 0x8401f823c8c8b))) (q (q (w 0xfc0108442847b 0x160e01f85828887 0x412329c03f1afd 0x5b2082c03f0042) (w 0xfc267416d807e 0x8413944cf8042 0xfc70a4273807e 0xfc52746698042)) (q (w 0x847ab467b8042 0x84142467d807e 0xfc0108d8a850b 0xfc01083a68d13) (w 0x8401f821e874f 0x8401f85f8843f 0xfc01081de8bf3 0x8401f828a83bf)))) (q (q (q (w 0xf5e01f83d68517 0xfb601f802107d9 0x78a01fc03f09a9 0x27c22640218042) (w 0x1a84656409f862e 0x107c17241e39106 0x1a4621982e489ab 0x1a4e5478a47136d)) (q (w 0x108a34fc38121cd 0x203c2f046b5889a 0x260480f89ae8d8b 0x14d41d346d599fe) (w 0x1c2607e8bf48de3 0xae191802b1b59 0x63402580e908d5 0x12e3f487e51d56))) (q (q (w 0x1f52074c62f04ed 0x9de17482e7034a 0x2872389c2951eb5 0x3eec50847179756) (w 0x1c6e35986b88e33 0x28444ca82f71355 0x1c6600f871885ef 0x1d142cb84cd1749)) (q (w 0x1b5c44188811806 0x165e2be862b1f9a 0xfe238ec1590be1 0x196c2f343f787ee) (w 0xd5e329835687f3 0x1c7e03c86552269 0x232390ce531459 0x1c8e310862b1dda))))) (q (q (q (q (w 0xfdc37286e709d9 0xed47cf808c8e53 0x1cde0d78a5d1bee 0x273a39cc3cd0149) (w 0x282c4b0897b0ed2 0x1cfe74084a48e77 0x1d0e1028203074d 0xb223a3c1210759)) (q (w 0x207c545818509ca 0x2822164c5750e12 0x3cbc56582c91276 0x45c09086cb0bd2) (w 0xb2637c86cd069e 0x406c27184e710b5 0x139663d88b107c2 0xcfc4b347638df2))) (q (q (w 0x26bc5e785171302 0xa423b4ca090aea 0x10bc3b48e37064e 0x38d47ac4291885a) (w 0x26643b189f30522 0xd3c309811d0592 0x1be436686cb0bd2 0x1b2c64d84008523)) (q (w 0xa4614886f90593 0x27e48a2865b1b3d 0x445467e8343039e 0x45c08e89792262) (w 0xcc1a78613016e 0x17a40398991072a 0x2c1ed89a7076a 0x21c484e83dd07be)))) (q (q (q (w 0x348c6d2434fa176 0x3ca44af82f520fe 0xf7e14a89ff00ca 0x31741ef8d5913b9) (w 0xd3c4fd88eb110a 0x42741da83db134e 0x21c44c8808d0bd2 0x27fc032807306ca)) (q (w 0xa741e68da4869f 0x5340a48e4086cb 0x1bb42758fff17c2 0x1a4c3e6414d87e2) (w 0x1b621efc2fb1a0a 0x2dc40d78da503c6 0x27e43158979134e 0x10b660286d883c7))) (q (q (w 0x145c4af9069194d 0x3ca4302469393d6 0x1a4c234851712be 0x233473a89fa8ec7) (w 0x27e431580e70676 0x1a4c4bc8e010662 0x27343528065011a 0x1d8c4ee91231e56)) (q (w 0x448c7948b4c8ec7 0x18123b1c76300e6 0x4344fe85b90e0e 0xcc469386b113f2) (w 0x448c04686931c02 0x27e23b1c7631402 0xa123b4c9dd05ae 0x22c653477788ce)))))) (q (q (q (q (q (w 0x43428987688ef3 0x234500877913fa 0x1a4c0c88ca68ed3 0x32405585068ef3) (w 0x51c3ac82410c86 0xc5c4018c070036 0xe144418881014a 0x27ec2a3836b06e6)) (q (w 0x3f7c31a863f04e6 0x15d47f481ad0e16 0x26443bc814313f2 0x27345b8866905f2) (w 0x1a4c4bc88b70ed2 0x28042278763134e 0x1c0c1a74143811a 0x185c63e42418d4a))) (q (q (w 0x100408b87f684e7 0xdac71f89fb07ca 0xbcc14a8b711642 0x27344bc819304fe) (w 0x1a94032833b0482 0x2343b189a70d26 0x173a1a7c9910286 0x2dc40f1834f1d36)) (q (w 0xcec14a82f30482 0x1d8c4d389791322 0x1a940a180650d26 0x55c4e641e3811a) (w 0x1a4c4bc89fb1c7e 0x55e35280650066 0x354c6a5811d0801 0xcc3818337074a)))) (q (q (q (w 0xd9486a8ca68677 0xcec4e682f92246 0x1cc05283cd02ae 0x269c349897903c6) (w 0x1a940a180650ec6 0x18c42134065811a 0x55e03289ea8287 0x3ac20f1cb791c59)) (q (w 0x1c1c68a895f0116 0xd9608980fa869f 0xb0471083670106 0x44475d45478586) (w 0x4461958b3707b6 0x321458c86070509 0x64c14a82f3056a 0x185e08a82d8850b))) (q (q (w 0x18c60198ec31401 0x257a334cb091ca1 0x334c0ab470b96d6 0x25e4334870a8ec7) (w 0x28040ab86fb0d26 0x29431889f90066 0x2c8c4d346318ec6 0x55c37d89cd0c62)) (q (w 0x1e8c1a9463195fe 0x1cda334c3050326 0x16b43d089f9148e 0x269c7598295122e) (w 0x329487983f109ba 0x2bec3768669014a 0x28040ab86fb0c92 0x273418281930066))))) (q (q (q (q (w 0x25e43188991069e 0xd3c4e681e30d26 0xcc50086311322 0x2f320f1c69312f2) (w 0x25e462b8a5f10ee 0x27ec4fe85fb0d26 0x1bf415d434f83c6 0x3d140ab42bb866e)) (q (w 0x2f3219bc34f1322 0x27345f5884715ae 0x1a4c4bc801f066e 0xcde0f189fd0bf6) (w 0x1ba1a7d0790d75 0xb1405784dd84b6 0x31745f58621066e 0x27e4578818510ee))) (q (q (w 0x1adc28989dd1122 0x412c4c8833d13d6 0x31d43498979139a 0x27f42fd8bcd10ea) (w 0x2bc40c282c103c6 0x264419e889113f2 0x1a4c4bc89cd2096 0x31d44f5851313ba)) (q (w 0x27f42fd8bcd10ea 0x27ac28b895f03c6 0xcde19b81570ff2 0x269a04bc33b012d) (w 0x1bd415a82f3154a 0x90405282970326 0x27ec62b88290f56 0x280404b899112f2)))) (q (q (q (w 0x27f43498157066e 0xdac164409783c6 0x280437a81e3012e 0x55c3fc8157066e) (w 0x2c841da8722812f 0xc1413f829514ea 0x269c69381608483 0x1a4c4bc81930482)) (q (w 0x78c4fe8097139a 0x393c4fc857506d6 0x280437a876114e2 0x269a0b0c157066e) (w 0x1cc0528865191a 0x393c4fc81611322 0x280437a876114e2 0x273413f8157066e))) (q (q (w 0x27f43498979012e 0x30820b0c36b03c6 0x9063cd87d11092 0x244c88193060a) (w 0xdac0b085e90c22 0x55c19b8a010dea 0x25e404b89cd04fe 0x5860f189fd0d26)) (q (w 0x2fac15ac6211661 0x9041b680a51092 0x1b2c2f48193060a 0x27f4349897904fe) (w 0x58404b89cd03c6 0xcdc50081570dea 0x360c44e83d68677 0x31d43c587a50b02))))))))) (q (q (q (q (q (q (q (q (w 0x29459989a70676 0xc14120836d06fe 0x273413f88b70326 0x27f43498979012e) (w 0x1b2c2f489eb03c6 0x1b34200811701fe 0x28040ab86f502c2 0x24ec89b433b866e)) (q (w 0x257c39e87d1180e 0x2944d3833d076e 0x264403982330586 0x1b3420081210676) (w 0xcdc50086f502c2 0x25c4e6827f02ae 0x78c4fe869312f2 0xdac435870a82c3))) (q (q (w 0x213c892872d0802 0x17ac76486791322 0x9fc0b089fb003e 0x280437a8097139a) (w 0x55c0f189fd066e 0x7ea04bc69312f2 0x140a0b0c1f90472 0x42c46b08679043e)) (q (w 0x2aea0f1c623174a 0xfa43cf41f98326 0x16f427e848083f7 0x7e618681f8843f) (w 0x8e619381c51d71 0xc365b38bbf12e9 0xc9e05180a90d21 0xfc45998b9715c9)))) (q (q (q (w 0xdac1b98233014a 0xcde08a8dba8467 0x39a19dc793084d 0x211c18644fd99c2) (w 0x3ab44c544b7896e 0x422a25bc4b712da 0x2c8c6468503803e 0x18466e485b90b7e)) (q (w 0x16342cd8ccf0cfd 0x1e2c58a8a8f1092 0x6946f587890f0e 0x15d473a88410072) (w 0x574256463184fe 0x31743e7867f0826 0xeec1dc87a71632 0x294099836d10fe))) (q (q (w 0x232c85785ff0c62 0x286413f85b31416 0x3d5430886a90b72 0x16fc4c1899b060a) (w 0x20f21dcc9d71b92 0x1f3c20f81e91a92 0x1e9c58c83bb15c2 0xd341b6887f0266)) (q (w 0x266c1828f5504fe 0x36f2099c9d71306 0x18bc09989c507e2 0x11a41dc86210c5a) (w 0x28642d98a0b0b7e 0x186a099cdc90b72 0x3a4c2f043b987e2 0x44a4710819b0bce))))) (q (q (q (q (w 0x66e2df85b90772 0x1b9432f873f05cd 0x4cc037819b0dc6 0x4ce30886a91b92) (w 0xdac6a488ad12d1 0x162c0c28bc1058a 0x21244278c750e5a 0x284c78185031f16)) (q (w 0x15d450c85bf1306 0x16e44eb85b31416 0x4cc30886a91b92 0x8d424c85e48267) (w 0x401c1d8804d0cbe 0x2f04162811f08e6 0x66e0be81d0809b 0x179c2f084b50c3d))) (q (q (w 0x38840cd84a50dca 0x7446dd8f8e8763 0x47c1f8884115ca 0xec45e082c5009a) (w 0x4ce5ec8132823f 0x3d5479682b514e9 0x26c450585751336 0x260c50c89d704fe)) (q (w 0xed40068bb6856b 0x364eb86ed1662 0x19841ef8c8b20d5 0x25a4604800d0c42) (w 0x6bc35482b516d6 0x286413f85b31416 0x1fe44eb82f90b72 0x16fc4c181331362)))) (q (q (q (w 0x23c304400d9b92 0x2e742fe8381086a 0x231415c859d1826 0x2a3c52387d31836) (w 0x2b847728b151632 0x9e431687890f0e 0xa5453a8deb069a 0x232c4cd8f551e5a)) (q (w 0x9fc50581af0aea 0x26c44eb82f91432 0x3bdc0c142799306 0x17840ea84972042) (w 0x85c30d8a871b56 0x2dcc5db418380de 0x275c17c81af014a 0x20045ff41d59362))) (q (q (w 0x29d44168587030a 0x27d43108c0d1056 0x9e40ea8183089e 0x26c42d98a0b0aea) (w 0x1fe44eb827f0266 0x16fc4c185b91432 0x3b02006c00d1b92 0x2c5462b899b1e8a)) (q (w 0x26c45098a2d105a 0x16fc4c18a190266 0x3478185b31416 0x3722006cdc90b72) (w 0x98c73741339a46 0x168c2308dab03ab 0x41a428186590b4a 0x1bf437d800d114e)))))) (q (q (q (q (q (w 0x37246c790d50266 0x39ec2f781e28267 0x9243b9826397f6 0x298441688471076) (w 0x15d4233876f0ee2 0xb162358dca856b 0x211c59e8bfb1cf6 0xcc46c743b1905a)) (q (w 0x9e21dcc00d0d62 0x1aac35886fd067a 0xee46ab896920d2 0x24dc099800d1b92) (w 0x8dc6d5400d9b92 0x9e620f87fa8267 0x9e21dcc53f0b19 0x6ac5d34279963e))) (q (q (w 0x96421343bb8c66 0x3eb488643df8abe 0x141411e44139362 0x2afc6e444619556) (w 0x59c2ba8d1088e7 0x26c414a800d1416 0x372457b899b08e6 0x21e16b808688e7)) (q (w 0x3d5463a84591555 0x55c22788830322 0x282c0b381c908e6 0x345108a19010e) (w 0x26c20abcdc913ea 0x16e46c782951c62 0x363a0b3cdc902ae 0x55c2dc899b16d2)))) (q (q (q (w 0x59e0b381c99b92 0x41746cc83311ce9 0x220c4b48a130db6 0x59c42a85171546) (w 0x55c6e48a211dea 0x35b44fa8a0b0aea 0x59e0e482a7001a 0x59c28b906912d1)) (q (w 0x348a0b3c9f51b92 0x55c0b38dc90e0e 0x248c70084128393 0x59c741899b1b92) (w 0x3451089d702ae 0x55e6ab89690392 0x360ab800d1ad9 0x273c4b9829d0e41))) (q (q (w 0x55e4e889d31342 0x124424582030d21 0x4461ca811082cf 0x7264ca88250fd9) (w 0x3a3c59b84eb1c79 0x30bc37e832b220a 0x2e3c5ef900e85af 0x2bdc6c944138a82)) (q (w 0x15540324473a0d2 0x104e20990148933 0x140e0468ce12136 0x16fc2818b111f8d) (w 0x23404b855508e6 0x41a48524503804a 0x273c77e89a08b3b 0x145c5c7859d19c2))))) (q (q (q (q (w 0x140c441888115ae 0x2342398541004a 0x1884359807088e7 0x21c6e68d4d012e) (w 0x16cc04686b708c6 0x16760c08daa8a07 0x4c2138c6b704e1 0x9c4014810d1176)) (q (w 0x43604680970aaa 0x17a42418da700dd 0x1efc35c871b0a46 0x155436b888115ae) (w 0xffc09284268c13 0x40c1b18fed0602 0x149c117836b01c6 0x1efc35c83b30a8a))) (q (q (w 0x15542a0888115ae 0xffe0c98776824b 0x26844b9829505e6 0x18462ba8383070e) (w 0xa544b781df1341 0x18441d9887510aa 0x3cd409286db183e 0x4962ba85410aaa)) (q (w 0x22ac45190a3113d 0x190431f81250026 0x2da41118f350c12 0x155435b854120ba) (w 0x16e4336808d012e 0x104c6c94125821a 0x43404680970116 0x49480741df8a06)))) (q (q (q (w 0x51a111c4730a06 0x22043598ad71ebe 0x29480a8c191c76 0x77c57f82231a26) (w 0x23404b85550aea 0x11cc2818125021a 0x11cc28181251c96 0x49619e8546821b)) (q (w 0x145c4c6895b2136 0x144c1c889c90706 0x220456b86bd06d6 0x3a0c35b8541011a) (w 0xe0c731898d014a 0x144c74f89c913c6 0x220456b86bd0aaa 0x77e04b8541011a))) (q (q (w 0x144c4d18c191391 0x43403281df011a 0x77e74f902c80cb 0x1ce2111c88115ae) (w 0x144c07189a31486 0x3a7c437877b0a4e 0x88c36d83b5205a 0x2342aa85411d06)) (q (w 0x144c45781308827 0x11ce0468555205a 0x13640e781810bc5 0x191c6aa869521d6) (w 0x1ae438d85e919c2 0x271a26cc7070b5a 0x34dc13081cf150e 0x35346aa85df0c1a))))))) (q (q (q (q (q (q (w 0x1c1c2d68ce10c8e 0x21545ac8104839f 0x142426885cd0846 0x243c03886db04b2) (w 0x73c359909119d2 0x2abc3bd85230906 0x19b426c887510de 0x15042c8841308e6)) (q (w 0x25c2aa8065021a 0x18ac8164105811a 0x155436b80cd1c92 0xa541c540cd811a) (w 0x15d43e288551a26 0x144c45789df07d2 0x149c2508103045e 0x1efc35c86bd0a46))) (q (q (w 0x334441888115ae 0x2342aa84030a82 0x19404b81052122 0x4040794065821a) (w 0x145c6b540cd8122 0x41470090b2820b 0x1adc1978cd5011a 0x21c27c410d80ca)) (q (w 0x271a0e7c0650d6e 0x9c4693870d0e82 0x43403286b7039e 0x73e24c808c821b) (w 0x88c3868be521a5 0x21c0e780971646 0x23435b81c31c02 0x423a043c065021a)))) (q (q (q (w 0x42ca0c8c6b70322 0xc94043819119aa 0x19404686b7021a 0xa6c4778494810f) (w 0x141c0798437093e 0x1f5c02f80cd01fe 0x7d42138dd30eca 0x38141da84d101c6)) (q (w 0x9642af85230a4e 0x200c557877b0db6 0xe0c43a886f1876 0x15542a086b7171e) (w 0x1940dc8d78821b 0x4340524191810e 0x64404b85551cc6 0x254a086c541011a))) (q (q (w 0x144c28b898d20ca 0x4360438065021a 0x1c54452860512b5 0x43419285130a2e) (w 0x19478e80650d6e 0x5348824065810e 0x115439440878df6 0x262c2cd848315ca)) (q (w 0x274460d81db14fe 0x1bec00f89cf12e6 0x3b407283ec821b 0x5bc2ab852705c2) (w 0x25ec4be90b10a36 0x2e24113810d17d6 0x13cc5b786790b16 0x317441d877b09de))))) (q (q (q (q (w 0x21bc63c8c751806 0x1c6c359887510ee 0x25c2a0801f1912 0x1442076c0650df6) (w 0x3741498de10dc6 0x41a40768e75124e 0xcc43588dc30186 0x19469386fb0052)) (q (w 0x3b6147806e81bb 0x1946e180dd0c0a 0x3952086c10501bb 0x25420a6c821171e) (w 0x364c1c1851708a6 0x15040a6887519e6 0x4ea0c8cf6f012e 0x273c4c589730326))) (q (q (w 0x64604b819113a6 0x6e64e9813b139d 0x1b0c08f8db900dd 0x1a340c281b90466) (w 0x2afc0c883251646 0x25c2a086b7021a 0x4360328bd901ba 0x37408686fb20dd)) (q (w 0xaac72e40dd80ca 0x273c0dc85fb0aea 0x3594037410d8706 0x47e5ee83f70cc6) (w 0x6460328d2b01b9 0x1940c886c71915 0x1acc18640dd81ba 0x1acc00f84b68323)))) (q (q (q (w 0xa4052893b16d6 0x1bbc6918065165e 0x19459380651b86 0x1c6c65d81908387) (w 0x73e2da8191803e 0x5341b585e90d89 0x5362a083b30d72 0x44520edc7f50bc1)) (q (w 0x37c0378dbb04b6 0x5a60ed902102d2 0x2941b985131479 0x53443d872d02d2) (w 0x327c01e9005039e 0x150435b85b50d52 0x1b9437e80dd012e 0x1940e186fb0052))) (q (q (w 0x6042328daa83eb 0x88e2d185a51d9a 0x2da43598b8d1119 0x15041118190845f) (w 0xa437286fd01ba 0x7d403281c30df6 0x1b946e681f52072 0x2b620c8c0650386)) (q (w 0x8bc04b41f58df6 0x70c37e866d003e 0x342111d03900ca 0x19647678c8b218a) (w 0x88e03281910446 0x377435f8dbd0149 0x148c289848312ea 0x1544437877b2122)))))) (q (q (q (q (q (w 0x327c32c8ecf029a 0x88c2da86a9039e 0x25c2a081c30dfa 0x19b40c880dd00ca) (w 0x5345938028829b 0x1bf4011414d80ca 0x8c0128e848047 0x1940a690d5164e)) (q (w 0x118c37d80c68047 0xe408285b31a46 0x31e03280dd0046 0x3d9c082c5b505fd) (w 0x444a011c023018e 0x109c3118557092a 0x11ac73d83b10fe6 0xa84222844b000e))) (q (q (w 0x5c46018c5d0492 0x21dc56b8e5d1712 0x144c2fd813b10ea 0x34ba003c5411d3e) (w 0x1c4cb86fb161a 0x261c4c9889f201a 0x8c06e8065012e 0x1fe449b89c8818f)) (q (w 0xde436085130d66 0x21d45c78cd3014a 0x536032854110aa 0x179c360848319ad) (w 0x1bb41328f730bd2 0x15446458b3100da 0x32243fc8afb0c92 0x3262036c6fb012e)))) (q (q (q (w 0x1504036814d19a6 0x31c01180dd00ca 0x29ec61389ce80db 0x39746448e4b0ff2) (w 0xa5428985fb13be 0x1942a089a9140e 0x31c036802301ba 0x4ec3898e5c829b)) (q (w 0x150467985750bf6 0x1b40b8c0dd012e 0x64683f814d018e 0x70e42a82952121) (w 0x15d40e1887503bd 0x25c0a681910387 0x53603680c701ba 0x155c21380bb1b45))) (q (q (w 0x25920c8c75d0aa6 0x150428b8e5d0bf6 0x3fc0598bfc839f 0x40442618345006e) (w 0xa6c4d6813b1712 0x5c40e181cf052a 0x53437e85410aea 0x25c06e80c700da)) (q (w 0x6446be40ff80ca 0x13fc344832702a6 0x31d46038819032a 0x28c4b0857b0af2) (w 0x2d1c4bd809d0152 0x73c43a887913be 0x412c17890a3129e 0x3a7c28985fb021a))))) (q (q (q (q (w 0x22ec50389cf052a 0x1bf42a080ff1352 0x8c063806d029a 0x1b6032809701ba) (w 0x31e4a88a9312e5 0x41ba07fc1af10a5 0x19403686fb16d6 0xe5c74c820c821b)) (q (w 0x62c219414d80b2 0x14fc5c4858b086e 0x171c24a41718b1e 0x32f4226801f0fde) (w 0x103a0c5c2270316 0x6e454585f11f02 0x2ac28384370316 0x15041bd81710eaa))) (q (q (w 0x1b4153802301ba 0x21ec3968803021a 0x2f3443a8c750b1e 0x18a426b4171812e) (w 0x14fc5c48437092a 0x5c417284ad0fd6 0x1b47a285170b1e 0x3c429a887518ea)) (q (w 0x21bc3bd852701de 0x13cc0528541179a 0x19404b9113098a 0x2dbc45741718ae2) (w 0x13142688c788317 0x9343ac84228323 0x141c63c86810156 0x15040c8849f09e6)))) (q (q (q (w 0x17c412684ae8157 0x5c463785730d02 0x2da40c581910156 0x145c289806d054e) (w 0x21d44018c752226 0x21e440c887718ba 0x149c07780f10a6a 0x15045e6886f0ef6)) (q (w 0x2542055c097014a 0x25544ac8af70d7e 0x3742a080ab1ece 0x1947a28517014a) (w 0x1a055c5fb00da 0x268445580078aea 0x37404b8171939e 0x2ac03282bb0046))) (q (q (w 0x1c4d1419180da 0x60c00f41b99c92 0x1c4bd41838c42 0x60c5f581c392de) (w 0x31740c581b920d2 0x17ec43a887718ea 0x2da40c885131d3e 0x8c06e80970d6e)) (q (w 0x2ae03680ab021a 0x25544b08897000d 0x8c06e80970156 0x60c63740ab8a2e) (w 0x3a7c43b8c5d0ad2 0x37435b8373014a 0x2bdc04b810d0046 0x70a0c1c06d0156)))))))) (q (q (q (q (q (w 0x31742b485fb18fa 0x62e2a086bd10ee 0x64600b80130a0d 0x2bdc01180dd0315) (w 0x200c0c8806d0156 0x25c0c186bd10ea 0x25c7a281710a82 0x1b401180dd00ca)) (q (w 0x277c457800680cb 0x19428989a30a26 0x33cc01180dd012e 0x23c16e4023821a) (w 0x1b622687ee80cb 0x23e2af8d97083d 0x3340c3829b01e5 0xe0c1ef87650a4e))) (q (q (w 0x21bc3bd86db078e 0x1c1454c40ab971e 0x43619f882e81bb 0x5c624585370a45) (w 0x231402b8d7307ad 0x1e2c3d285811f06 0x64c4e788bb18ea 0x60e4c9829512f6)) (q (w 0x102c598911d20d5 0x1b2c3b0836b18ce 0x3b245028beb0bd2 0x27b40118a0b0dea) (w 0x62e4e7827f1326 0x188460e8b311d89 0x60c3e888490316 0x412417785c308d2)))) (q (q (q (w 0x1abc4c9897b1352 0x281c5b58ded1a4e 0x282c37a80c9139e 0x7a20c1c9ed0046) (w 0x263a008c011002a 0xefc16d418b9e4a 0x3f4488141b9836a 0x3ce419c8e208387)) (q (w 0x2f5420084ab029e 0x321a0a7c6030736 0x1b2a0e7ce73194a 0x29b427185e306be) (w 0xfcc00586550c16 0x215422b41df87ea 0x78e72b81e2841b 0x30ec08084d10155))) (q (q (w 0xd4c15e85270a46 0x2ae5c78b410706 0x2a7a111c5b316f9 0x144c4d18deb034a) (w 0x2b844d08223134a 0xcc4d6893f0f4e 0x3b22111c9a70da6 0x8be4d689ab0e32)) (q (w 0x267c5cf8e5f0c6d 0x88a126c9a1130e 0xbbc4d887a1155e 0x8c1a2896f0686) (w 0x17fc33d4223934a 0x1dd43cd87bf0b02 0x64c441888118ea 0x16cc2318e7c84b7))))) (q (q (q (w 0xa6412d893f20ce 0x8bc4d68c2b057a 0x64c78b86a51366 0x269401189b10066) (w 0x37a212dc98712de 0xab43218507100a 0x1fda130cf170532 0x9c6293826581c6)) (q (w 0x208c814881f0ef6 0xa3e4d389b3134a 0x16042c68579064d 0x1a941178643051e) (w 0x98415c836b1e2e 0x93412d837f0702 0x269c4d689a104fe 0x64c11188a32052))) (w 0xd0c41185131346 0x269401189b10066 0x261c4d9834512de 0x149c2ef067a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8053252101),(1,7416460412427028340857),(3,37783101291038615171162116),(4,139101912670389),(5,13825851550),(6,16913473660),(7,1153058409979240617),(8,1333096279248805893),(12,77078319276467674605420734),(13,229254751510547),(14,13577312604388932247600),(15,136905305702511),(16,1787965339641208836),(17,16711131221),(18,15503794345),(19,8892375605648637223070),(20,136905305038960),(21,8486326532155280474265),(22,106115624263849),(23,594280739175979851533096312884),(25,16980582641),(26,145140366901257),(28,11275534473),(29,13423018121),(30,13423149193),(31,614054530138126393590352691218),(32,1139516820879220900),(33,881501563171890735469918748706),(37,484616424981911408774748528937828031356932),(38,42374254149429484710164916120048804004),(39,140204444549313),(40,8892235973167320187033),(41,15975263202939601338387),(42,11806208975238511042597),(43,11363487112521276825641),(46,9408911461311745409187),(47,13691617436),(48,229254751543351),(49,1148554809949610153),(50,93694038668630720082255891),(51,222656339492894),(52,10920747242002669969446),(53,563009333962121289),(54,1490727762825199620),(55,162),(56,572025879535648859),(57,139104932552885),(61,13577312605486161862697),(62,206716306726953),(63,1139543212648046712),(64,77380144857966262361792681),(65,9371810783939551117471),(66,129205368488123),(67,9408961006405674295479),(68,210015244574799),(69,136905372541121),(70,17047691390),(71,117582129842008784969932846),(75,2039898),(77,15385264628507034681363),(79,1541626553982603198926382958813188),(82,16711630906),(83,3615944677404438863897),(85,520008948342187202870274350437776786628644),(86,10182981046451145187346),(88,10470228117),(89,12080873621),(91,136904030249129),(93,1252017190694215698),(94,3137917),(95,855784546662342809),(99,3894638637698113850404579821674536),(101,1121528813870129336),(102,1270046982769172501),(103,1720477324451766356),(104,130857656115370),(106,76775940166519693622837342),(109,1148547110213738655),(110,1139543212715155637),(112,130857387499689),(115,139650057699387),(116,13577312604388663500847),(118,12282306713),(122,92367500042293),(126,1116994974384062515),(127,3800308534800416170025),(130,136904701452457),(132,53175285961242823747539360430483111965),(134,77378373745322217379700889),(135,124522753891449939326877716),(136,9445872513347166363831),(140,828761848044306584),(141,103914654646424),(143,9408961000904961990808),(146,628948802673640694165779316889),(147,927844889882189994),(148,11437233557518980227103),(149,1630372891680661578),(150,210015244001311),(152,38388006967741344731799556),(153,76775571254159516708028586),(154,37480500743609352773345321),(155,115463853326510728799469599),(157,563012082741239844),(158,1139513522209980564),(161,14462819373070820950046),(163,75264303087504856045650072),(166,860290345313083555),(167,77380661434357068479242393),(168,74961887183174310477234296),(171,39881586526905183903981326875402657848),(173,594281948101790452363194515508),(175,8707921670211926048931),(176,8560118007651766681736),(177,55012323461490873907814459),(179,2170443155347414701820859834843140),(180,41875550234860216573507038655596929160),(182,7464808181607999058473310184767492),(184,12765628835850292469837),(188,136905372541112),(189,128451984121095870547787811),(193,77078208559971684536492134),(195,37782326334113491792052244),(197,855784544782680116),(199,528167416438781947352555924246856848310276),(200,186923151433733),(203,10773132750418941878306),(205,1035923583082487973),(206,106115422822484),(207,130303403532450),(208,596757225156414555084433989785),(209,98967590600869),(214,572013781887344681),(216,1612350795918204963),(219,10847144907794861588519),(220,93695551342177711003418671),(223,594281949503743001960288518194),(224,7010587002960048496790),(225,864783497633407033),(227,1148518522038804630),(228,594281948396938335001418121268),(230,1040435979876753583),(231,140754603090107),(232,1035923583082487970),(233,1711473424000327788),(234,100067035119783),(235,4706088541220902511881684694409369),(237,130857723322555),(239,77380661434357071700549819),(241,2256104348320290904778213977691630479967569563546630242308),(243,72846340961473636802683033),(245,229255355490339),(247,1523770),(248,345768261779883966440400705956223334465688),(250,1148554810352263358),(251,762648444786793010051340976164),(252,544964695325745172),(253,1373639670742876164),(256,1711496509650837595),(261,1342130966160039973),(262,17780412352524943700879271995273265156),(263,1139541563380555949),(265,130857655976094),(268,102266125508775),(270,905329640121639065),(271,8892253991965688144008),(273,765122206736751067079662551076),(274,1116998264529788969),(277,8855473075662380572712),(279,4868357715825597265644035810697257),(281,77078208303239563244478525),(283,1144028117692047542),(284,1044962120096473257),(285,255039224581488759049782706180),(286,1032473125740101481613330907140),(288,42540468159373331382852445942734782500),(289,631425893781194106767526019252),(292,1914091971288031279),(293,2974053),(294,5152207464524375911309972867514404),(295,1342104577746755623),(297,1252017190694215701),(298,1720571878760570927),(299,31132348864494847419252744),(300,210015244501039),(301,1888224594458567393176273127440657980590686236080093986870),(304,419243163892703575441517771750580039155716),(305,151404599954969168486840524179548485603948552883699056696237604868),(306,129205234262043),(310,131405465510039),(311,1148550411030372510),(312,104580754213159607693181019),(313,4103772696736829560925881890391869028408041476),(314,7464206541842137946257864849063940),(315,55617339886213690209132638),(316,945824577541238800366258470942),(320,1468216364308684869),(321,37783101291020471216021545),(322,2576175538527306755662191945752617),(324,72542633564370551889068094),(325,16451042332821105475138180444626051076),(327,107906001405044377370673206),(328,77078356169958568857403512),(329,76775976857343656840314914),(344,129208120107174),(346,1260141845905173836387801234730528809911992324),(349,1148554807130677429),(351,572023680512041015),(354,23576710133423742791073796),(356,1153060608935805116),(357,616566683673625946879272861848),(358,1058450378654703779),(359,1153061708514205879),(362,124834799207891880714362903),(363,1148554807130677431),(364,1058448729051619482),(368,856686849419560108615469981700),(370,1747438439814627332),(373,869299193969426585),(379,9150639002940380889145),(384,1769956437951479812),(385,819754098429468729),(390,111228554966958862909685868),(392,777511577262194832877031866391),(395,1783467236833591300),(396,4686036005156035461182),(397,11363460092572981239833),(398,1612349146650714147),(403,210472778704296257388619669508),(411,12684845207),(413,164382223220766),(416,9335110968168697733273),(421,74960485199097861758058647),(423,37782916652444047322193945),(424,4464575970687882510377),(427,7971764423551766624087058812190724),(428,6368986123528471680339460973871108),(429,17046683769),(434,10604470421),(442,17047683198),(446,1148544911525994665),(456,9298240003517442941000),(457,139104932602025),(462,139101912670395),(463,633902378470248627224138178743),(464,15906611356),(465,106115020071065),(467,264946674236686412472698241028),(469,1153060609002479789),(470,1139511872942481556),(472,69122147965480291470022703284410793988),(473,1711436583985127484),(476,14353170208199186464772),(477,314470924420539200057605742633),(484,8523323608043005337753),(485,10920765254751643549704),(490,1751970081485447198),(492,614074481177551579073395228692),(495,118488824206714809048744001),(497,113262651236535),(498,1153060608600146107),(500,1823999633479925764),(501,224855362748446),(507,140201558532279),(508,1058472919918264490),(509,7084410014100092207255),(511,172882053677108573030316338972071471448105),(514,122608164495519),(515,11806208975238779543577),(522,104584111088182680569307202),(523,1135035760232996921),(524,136904768495769),(526,1663173),(527,213860246470686),(529,217708537167902),(530,1720444883825385566),(531,215509513912350),(534,572017632728301606),(536,9445602261084432310432),(537,1751936541212688388),(543,12064548968361020137538),(545,118779507625996565514174468),(547,27984830499),(548,1117002666804420677),(550,1787965338231652356),(551,2064477),(552,1044949476451098822),(553,127244054709397895025958953),(556,8539208914063286591853024137355333),(558,1468216364308684866),(560,8458646249163693851874079424151556),(563,27985199154),(565,1769950939722170372),(566,8855513644349353476263),(567,208915598319661),(570,127007083389097),(571,16912449657),(578,1823994135250616324),(580,12080586804),(590,109964048670784),(594,1121500773102297254),(595,229256563843149),(598,34155142983842989261160452),(600,1720504262822191198),(605,216060678782980),(607,1769965786551910404),(608,77380661434337277672652981),(612,1657386792527847503),(613,2804202359321729925138),(615,2576101250941131395784070798860322),(617,229256563482677),(618,23576857594774246886965252),(619,68623626614880074489707731788935684100),(622,9298230999066430906524),(626,77380661411835774760394872),(635,65139311478968345111514132868965605422),(636,136902620930228),(638,9372067518255772106811),(640,1245257),(646,100617462005913),(653,37783101322572608655572996),(666,1558297154224087069),(669,113945944534685603877838852),(670,13909408017268712341533),(671,213861655527428),(674,25502392397),(677,225328059175747842285173432324),(679,112161730027669),(687,1720444882751332383),(689,945824577541351404649922805790),(691,1148521271623344298),(694,427446162526816703371998468560919648854020),(695,623994323983120696275606241364),(703,188186231035255650212670308356),(704,13134590733973505613865),(705,1747458785141817348),(715,4685981960860928368719),(718,1071985917756235939),(719,77078356174462170967900328),(741,208915598368813),(743,77682819084247491966992497),(744,107598382906339412232339474),(747,382843905034723349),(748,7343049350197241128486661276581930),(749,1067482319874220235),(759,13577312605488443564077),(760,279798025736176287515788148740),(763,9150639029325103300719),(764,1039908021006678172205150806020),(768,307042983687591149205452980228),(769,1153060609002799285),(770,9187379374198229368985),(778,72846488539946319787458718),(779,8670820997789681836189),(780,138554573168874),(782,1139541013624758459),(801,25692219515670119061798916),(802,6247192628587761722535140359569412),(806,1144016572147990591),(809,14499483151245609754628),(814,131407411994782),(818,77078208564479684828078267),(830,567654465922341199449848743887566182514692),(833,7600927854263769874585),(840,22972025741072761161400324),(845,127005875413145),(847,11806208975238511108125),(849,28991832114),(854,1153058409979125913),(857,15704498285),(858,23576488659887275137712132),(863,309519165960660268824035516457),(871,1720444883825385563),(874,1116992775226982457),(878,14093884489946221781051),(879,945858734049574475075058393182),(880,4685968444563615367218),(884,17114652855),(888,57491281268285435447150090933940502532),(896,1148557009912389819),(900,15238127599858473697378),(907,14020660539472852377660),(908,1080992561953177711),(909,208922913775708),(910,279798025736176287515989475332),(911,5172611207365295094774907828273320),(914,37783101241484724075405353),(915,55315034657844536758034526),(917,11275280424),(918,3547457),(919,314470926191660839755829436457),(922,3252489),(925,5111736730572930353889096911011899),(928,106115422937241),(929,264946674236744958718098243588),(930,3416427),(931,1139532214109118621),(932,15532383704339938705427),(933,129660688624812113319378964),(934,869297544567750809),(935,130869614444426742494085140),(936,126033911165968225795260436),(937,130869835760325128897200163),(939,2285845),(941,208915598368797),(943,3252503),(946,3219739),(949,126941195970631135958483012),(950,126034501605920164077453380),(951,28454961202),(952,28723396658),(953,3514715),(954,15532464787827211018276),(955,172882053677108573030316338970421801328676),(957,3383643),(959,3219749),(960,11031387167450875600930),(961,107605761648993897411944493),(962,3252519),(965,3449129),(966,1148550411634417830),(967,3547433),(969,3219755),(973,15532644931812305838116),(977,1024093),(978,3449141),(981,3547445),(982,14094924830806597451855),(984,1139543212648046780),(986,3547447),(987,1053952271551668296),(988,3383611),(989,3416379),(991,3416411),(993,140754603040961),(995,4686036004055584063548),(997,139104127639708),(1003,3219787),(1004,16712073328),(1005,508965585322131497),(1006,8523604052),(1007,1810629),(1008,127558852616375),(1009,127558852591727),(1016,1080969476504428716),(1020,140204444573889),(1022,114856439230457069416792156),(1024,3416405),(1025,3449173),(1027,1139547608412659838),(1028,109964048924736),(1032,544968543952085028),(1036,3514721),(1037,1071985916615409820),(1038,229255355883570),(1040,208915598770267),(1041,100064081731638),(1045,34156213174254879254175785),(1048,4685896368825018261526),(1050,3383659),(1053,3481963),(1055,767580859659038056000489144342),(1056,1148520721666203814),(1061,460568706937631955938328690772),(1062,15237857384426896064603),(1064,864791196094103609),(1066,28253634610),(1067,8154289642427397644424),(1068,1139516821147672730),(1069,9408897950511454011578),(1073,1121502422638174372),(1077,11806208974138462511129),(1080,1139547610761666747),(1081,19647258443769187041361961),(1086,38387564232361230203314217),(1087,1387144423317872681),(1093,14094177265709348806766),(1095,1148557009375445182),(1096,136904701452472),(1097,1878102211830980715),(1098,7084369478403971285044),(1104,1720444883825385534),(1106,9372081033453237698744),(1108,1044962120633450632),(1112,1153061708111863998),(1114,1062978720179380399),(1116,828761848514101400),(1118,1040437629345521833),(1121,76169411023199041686585400),(1122,11363487116369903132708),(1126,445696801706969278885585698857),(1128,139101912703165),(1129,17613853160288775911932482322849480708),(1133,37782916629923850497703956),(1135,72542412176413470728290360),(1137,139104396091548),(1141,1720444884228071486),(1145,864791195288797241),(1149,13423018105),(1151,25300844594),(1153,13577366650333239763017),(1159,1720444882952609847),(1161,31133455709681563451449385),(1165,11437553315291949621286),(1167,1153060609002922204),(1169,132506923622601),(1175,139104932602037),(1177,113262516822174),(1179,140204444623049),(1181,140754603040999),(1183,115461787755114508074049590),(1187,1148547113099509926),(1189,1612358492768493638),(1202,136905304703000),(1220,115463853326546462927396895),(1242,1044962119492493478),(1248,39881586403103923874613742100814422068),(1251,1144051207033487528),(1297,1116998272918429749),(1298,1116998272919437369),(1299,7084396501100978446393),(1300,819747499278868537),(1301,864791195288543289),(1302,13208377722364716572713),(1303,132506654941367),(1304,544989435344117810),(1305,3121509),(1306,563016481458847800),(1311,486445388296265769),(1312,1720444884026351671),(1314,132507057873052),(1315,3383607),(1316,3088695),(1317,11437553315291949621270),(1318,76775644847477728295977072),(1321,1612350796187099174),(1323,1144042963648503892),(1325,15503646887),(1326,93695551328666912121307177),(1327,3481957),(1328,59380205125682),(1329,140203705983135),(1330,3481959),(1331,2941239),(1332,1080992560879296596),(1333,544997684500004920),(1334,1148557009375445199),(1335,12214411318),(1337,1630365194897940554),(1339,1630363545428901930),(1340,1148554810352263390),(1342,563010433741979690),(1344,1085496718316355754),(1345,1153061708313125047),(1346,1630365194897940522),(1347,1071985917487964323),(1348,486447589332951090),(1349,195720318345252),(1351,3383655),(1352,544994935116832809),(1353,37782289463144991978610713),(1355,762621844692321028586032504882),(1356,1153060608667033781),(1358,195720318378052),(1360,1135044011470151861),(1361,572015983461122098),(1363,1603343596932210761),(1366,208915598630972),(1367,3383679),(1368,4686017990756586233911),(1369,2924853),(1370,136904768397481),(1371,139104932602040),(1372,3514709),(1375,136902688039081),(1376,9445602263834016809135),(1377,869299193969549462),(1378,210015244476478),(1379,4058747620857481674793),(1380,1040432681274597526),(1381,1148524020402397338),(1382,594280739175997867031923064944),(1387,3416445),(1389,1139547610426122409),(1390,115758447536633894559694889),(1391,20737441842),(1392,3481897),(1393,1711436584052072507),(1396,4685981960860928294960),(1397,1139515171880214682),(1399,131954818023449),(1400,1603350194404778020),(1401,14094177265709348806750),(1402,210015244378174),(1403,136902688022697),(1404,25569468472),(1407,136905372475573),(1408,130857387475127),(1409,136905372377257),(1410,130857387474983),(1411,3449209),(1413,127008492822678),(1417,5111761489374380279411777649475668),(1418,3416421),(1419,572023680512278584),(1420,3416373),(1421,140754200043701),(1422,1148539963388158127),(1425,140754199961781),(1426,945879890288338208386951086135),(1427,140204444623079),(1428,1148548761762881719),(1429,130857454854345),(1430,1153061707843354831),(1431,140754603008187),(1432,140754603065531),(1434,1071984270166646953),(1435,869297544769233046),(1436,1612358493171146790),(1437,196819494158374),(1438,196819964190790),(1439,1612358493171146822),(1441,1148524020133961878),(1443,37782326334113491792052260),(1444,855787295844130979),(1445,10921224623562902765576),(1446,76775976888871055269470361),(1447,572019282264440900),(1449,1148557007965921461),(1450,132506722296015),(1451,1720444884227596335),(1453,23892639749),(1455,1711436585461358651),(1456,9372081033452633653417),(1457,122059683864726),(1460,136904768397465),(1461,140754199945369),(1462,1720444882952658999),(1463,1603418372179566597),(1469,1603407919570575428),(1471,869299193969451174),(1472,1085495069048692899),(1473,69822882502625414641688712),(1474,1117025214779031651),(1476,563012082405703748),(1477,195720250826797),(1478,4612194985665668800585),(1479,1711436584052072501),(1481,1071983718397690025),(1482,11363739320698083385380),(1484,11806208973589176557600),(1485,828761848581218365),(1486,11806208971939909074975),(1487,1144019870952112191),(1488,108208011521562439939194918),(1489,4685981960308554997801),(1490,13355951675504417628234),(1492,101167217803325),(1494,195720251088973),(1495,3615854604862202765350),(1496,208915598770261),(1498,1603350193397932105),(1500,1612420065151172646),(1501,1612358492768493606),(1502,1657386792527667248),(1503,1657386792662171721),(1504,1121499673590669476),(1506,11437274092115052650518),(1507,76775607953990680858509482),(1510,25502392428),(1511,486442639517196329),(1512,210563725279268),(1513,1148557009375559900),(1514,1148557009375559868),(1515,1720444882751332411),(1516,140204444229815),(1517,544994935116857380),(1521,23958667314),(1523,1720444884228071518),(1524,9445872506200273666228),(1525,13577312605488510672937),(1528,1148554809680863401),(1529,210015244263455),(1530,27716763698),(1532,111230030895653536008077418),(1533,1612349146650828835),(1536,767595368392479715489584840816),(1537,3449191),(1539,3449143),(1541,38386863053415099488682022),(1542,13208364209366475661353),(1544,11216124833512066236456),(1545,11437233557519181594646),(1546,828761848447000728),(1548,1720444882751332407),(1549,1603340847884443689),(1550,140754602672239),(1553,14093884491596361588791),(1556,1612350796187099206),(1558,9187343340453273739400),(1559,1148554810150625467),(1560,1148524020133961881),(1561,563016480049299512),(1562,563016481123303480),(1565,4686036005155095937084),(1567,128650444644436),(1568,38387564232380472663433271),(1570,3121511),(1571,1144019870682701883),(1572,855785096552456355),(1573,15436677222),(1575,11437274092115052650534),(1576,1148550411902787771),(1578,1148557008100139191),(1579,1603343596931948585),(1581,1720444884026400827),(1582,3481969),(1583,106115154387097),(1585,572019281996005426),(1586,3023169),(1588,1071986469458370723),(1589,1148557009375518942),(1591,1657393389933281360),(1592,136905372786881),(1593,140204444229816),(1594,3449189),(1596,4612194985665668808784),(1598,13577312604387119996969),(1600,1148520721598955670),(1601,7084378473507591471240),(1604,15705358435),(1605,17114587310),(1606,140754603040951),(1607,11437445232199628939305),(1608,1153060608667033787),(1610,4685968447310783823923),(1611,927847638392807577),(1613,131957302050973),(1614,128651249950793),(1616,13423345728),(1617,127006345191574),(1620,12885893184),(1623,1040435979876753577),(1624,4169446081556575019049),(1625,1085498367583789254),(1627,1058450378654703791),(1628,11363460092572981370921),(1633,131949784834132),(1634,2031768),(1635,1715923141249425434),(1638,4612194981814492168239),(1639,905298297328558149),(1641,140204444623035),(1642,136902688047273),(1644,1711436585461702747),(1645,4169459615997574643762),(1646,1153058409308160169),(1647,4686036006805235810396),(1648,136905372475561),(1649,1638521),(1651,210015244214303),(1652,210015244181535),(1653,115463853326510728799469615),(1654,7416419872882147139732),(1655,208915598319645),(1656,1153061708514205871),(1658,855787295844081823),(1661,136347831435357),(1664,1693453527530406009),(1665,864790095776915513),(1666,11806425149670294888473),(1667,1724930340504166426),(1668,15435849812),(1669,229263610118194),(1670,495452587550982185),(1671,1144028117692047546),(1673,572011035054530615),(1676,1148557008704118959),(1677,1153061707239137439),(1679,4685968444563615342645),(1680,34155954726159423440871465),(1681,140754200355017),(1684,623996741687014832859635843196),(1694,12214804534),(1695,792332405635386331264662855733),(1696,9372081032906099441784),(1698,14094177265705657679956),(1699,13208440772759499759657),(1701,1153060608600146101),(1703,104465954168985),(1704,1062180362358285082164988190740),(1705,633901773527511777319536885920),(1706,1085496718383702182),(1709,1693459025088544889),(1710,1603340845535633449),(1712,202317723713613),(1713,579413973466484004255332565047),(1715,92367097372725),(1716,1720444882952659003),(1719,14093884491596093153335),(1720,16643735637),(1721,93090424349583742737989661),(1722,28253675570),(1723,11806208973589243666463),(1725,231454378844210),(1728,115461271246285946663985246),(1729,1603340846676647972),(1730,136355146301539),(1732,112162871140533),(1734,1148557009911881881),(1736,132507124949193),(1739,1720444883556851791),(1741,4612100382032457539625),(1742,24092885042),(1747,1062978718233223331),(1749,130857655976106),(1750,8486331036854419472534),(1751,15384863813639971684378),(1752,819750800968704165),(1753,1139541563380416668),(1755,1080990362929848404),(1757,10470252695),(1758,130857655845051),(1759,130857723322443),(1761,140204444229785),(1766,136905171460297),(1772,140204713124024),(1773,25569280050),(1776,1148548762635387030),(1777,1139515171880214698),(1778,96718234826097957422948393),(1780,107605761446326966176481300),(1781,89464679908407982143356964),(1784,1139540462862295221),(1788,508967238213738569),(1789,210015244656719),(1792,136904701304985),(1795,869299194237984938),(1796,1139516821349032106),(1797,1148557006153932970),(1798,1486237360290619461),(1799,37782326356634788933599264),(1800,1121528811856863416),(1801,1148549312122437783),(1803,9372022455321329320094),(1804,4612194985665333264454),(1805,1711436585126027349),(1807,195721459228708),(1808,11476992165),(1809,1139543211641413813),(1812,1040437629546848425),(1813,1720444884227645487),(1817,140203907670217),(1818,140754603040975),(1819,1153061708111470767),(1820,70124486750212318741995656),(1821,4686036004055382761527),(1823,4685981960308353646633),(1825,1121499123834806441),(1826,508965588677738546),(1827,16107839691),(1828,126457259802709),(1830,195720318345284),(1835,13355929156956256428111),(1836,1603335349118459940),(1838,563009333626634290),(1839,102266796671027),(1842,4686036005155968368732),(1843,38387453497865136886964274),(1844,1860056472474886203),(1845,4686035995259289739323),(1846,13356212885382383886434),(1849,140754603090127),(1850,581901339115189962309044076697),(1851,13691871431),(1852,136352864600133),(1853,13578415989046484197455),(1855,1711496514147663997),(1857,1144051210724892853),(1860,104465886945433),(1861,99517145063575),(1862,1148557009039663291),(1863,869297544769233062),(1864,1148544912465576102),(1865,1135039063399162028),(1867,792351145461658711015782809702),(1868,12819071131),(1869,616563962446365230607137955890),(1871,208915598811227),(1872,1071985917487956135),(1873,1080961229026295973),(1874,229256563884123),(1875,1085494516138827945),(1877,1603343596663513133),(1879,1040435979809628329),(1881,633898146676441610717519790248),(1883,131406606360739),(1892,4169459615445604016169),(1893,140203773485214),(1895,1148547113099706558),(1896,8707921670213134147747),(1898,102815747006615),(1900,13134838447348187299893),(1901,833265448208531605),(1902,11806208971939439157275),(1903,74962256307203669542961260),(1904,76776087758510867172016166),(1905,4612194985665601691721),(1907,1121499673456353444),(1909,8486074289889250803750),(1910,1148557009912447166),(1911,1612347497383387183),(1913,9372062984418702459000),(1917,4686036006805235785801),(1918,231454110310453),(1920,129758144225455),(1921,138554573144173),(1923,7600900822769125843102),(1926,633902378470248604131441172660),(1928,1144016572014461012),(1929,12483239994),(1930,1144016572014461049),(1931,11363577186163292930067),(1932,846776247090618516),(1933,74962256307206961366515768),(1935,9371765743541136859193),(1936,1720444884227727407),(1937,206716306726967),(1938,104465887043737),(1939,918837140468826260),(1941,139104932602039),(1944,76776087826070363704844469),(1948,121508182917277),(1949,14094456515277745717310),(1953,10201235529),(1955,11474383756343522959385),(1957,109963377582134),(1958,1121502422705283220),(1959,1080992568865448047),(1961,15704465514),(1968,9298240003516906070080),(1969,9372081028507381448758),(1970,1144046262788341919),(1971,1638552),(1974,864791189650923579),(1975,864790095777169465),(1977,864793395117137981),(1978,96722920871109212194373692),(1979,13577366650333441122352),(1980,15436030054),(1982,1085498367583838409),(1984,8486367065097252626491),(1988,77380661164111953510400169),(1989,111225344855154132972478505),(1991,1058450378587398298),(1992,8486367065098930667583),(1993,9187559539625008996504),(1995,508965585456373801),(2000,1148554810351902895),(2001,69823694150352510267965598),(2002,106115422822521),(2003,9372062987717371166783),(2004,16644636792),(2005,98967321477157),(2007,24361320498),(2008,13135135721761327120452),(2012,70729244807920410675757140),(2014,9372081028507381202968),(2015,131954817794129),(2016,9150449850652828827709),(2017,927846539149631651),(2018,14094393464882962882622),(2020,819754096348790841),(2021,900819993112813625),(2023,572019282264277054),(2025,7600927854263769931926),(2026,1603350194001715241),(2027,229254751510581),(2028,96716463925153882997784605),(2029,869299193969549478),(2036,563006583974764585),(2037,9150512907099087233144),(2038,103366643802266),(2039,4685954936510895005737),(2040,1144052859925217364),(2041,1058448727910678691),(2042,76473229051235223052034201),(2043,16107118704),(2046,11363951000326332964917),(2048,767579046122919354892242370616),(2049,14020606465495427686492),(2052,1080995317913796767),(2054,126455917600820),(2055,100065759371318),(2057,767593555003750291345859493947),(2058,105563317510208),(2059,1715931938080702502),(2062,1612350795918270511),(2064,138554573168797),(2067,13577312605488443564073),(2068,100061799948342),(2071,911181903994965917928767979572),(2075,93698835389612159373131798),(2076,136904768299161),(2077,136904768413877),(2078,10403119253),(2079,3800470667685737717801),(2081,7084369463003761303576),(2082,1657454962584436816),(2083,810716658041102397),(2085,563012080190791721),(2087,72544183153929732525563968),(2093,1715941283123912759),(2097,927847638929727662),(2099,14094370921041806483550),(2100,136902687924377),(2104,869298094726267039),(2105,8633932013241286017178),(2110,1144024262890971208),(2112,810740296265965623),(2113,911196412949475699200350797889),(2115,72544183117894342329352276),(2120,109963377287222),(2121,1117006520397004885),(2122,864791194214498361),(2123,113261980008599),(2125,136905372278937),(2127,140754200101057),(2129,4612100385330925314068),(2132,579425458704555288234306822208),(2134,210563053838389),(2136,13355938164705535516714),(2138,1040445327000658083),(2139,1121523313560445097),(2140,1080992561953103956),(2141,1139547609687924923),(2149,1053939631262097570),(2150,8892375605648972603550),(2154,1121523314298626201),(2155,1148544911861473443),(2156,1058472919582498986),(2162,1148554810352263352),(2164,1135043461243666541),(2169,9445881516151394648251),(2170,206721072414841),(2171,72542928437517668112367700),(2173,1053937981793280162),(2176,1153061708514123951),(2178,1153061707239088311),(2180,231460084039801),(2181,210569363112057),(2182,4685914399167117451317),(2183,25502392380),(2185,563009333358190666),(2186,1058449279075770522),(2187,140754200101033),(2188,129758144356522),(2190,140203773485279),(2191,140754603008190),(2192,140201558532283),(2194,9445872508402115453085),(2197,136904701190297),(2206,38387564223372723652878391),(2208,9445881505703886594222),(2209,140754603065503)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475392 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a94117828f0b19 0x934111825b06d6 0x25bc13f89870326 0x26844d39029135a) (w 0x144c4d182930af6 0xbbc19e89b31046 0x26c401983450686 0xae428289a50046)) (q (w 0x96c1bf838104c2 0x268c0c9824d0446 0x228c4d988230a26 0x9fc19e898705de) (w 0xcc4d6834512de 0x40a41a189a11362 0x88e4d289a70046 0x2c5458c81f70b15))) (q (q (w 0xa640d48deb0f12 0xc9a0d4c5750326 0x111458a823d1d56 0xe043a541f78896) (w 0x3aac18b8edd02ba 0x28c3d387a914be 0x1cc439a84331e2e 0x1e243e781e9006a)) (q (w 0x9fc222844b03ee 0x17fc18041f78326 0xd433c8d610e66 0x141c0f486210152) (w 0x2ae43c788471662 0x16344138829162a 0x26a42ba81a903ee 0x32445184691a46)))) (q (q (q (w 0xd0c4d0827f05de 0x64c11186f52052 0xd144b7833d130e 0x8c4d88033135a) (w 0x1c042e141a9934a 0xd1401981a90d56 0x8c4d882230dea 0x17a45f441a9934a)) (q (w 0x6a44cf836d0482 0xcf44c382ef0326 0x26b41a2896f04fe 0x1bd41a189a10066) (w 0x269401189b10446 0x6a444890908353 0x3b7446941f7934a 0x2440ee84c70872))) (q (q (w 0x148c6b0867f0bfe 0x141c59c8b3f0a4e 0xc745d18e4d0b1a 0x1efc62e872d04fe) (w 0x31d44018c0308b2 0x2204442888912de 0x268c49f90691106 0x15d44d390291046)) (q (w 0x7dc4d48a6f0c56 0x1c0c37a89a11366 0x26c401989ad1146 0x6a435789a50046) (w 0x35c2048c9a5201e 0x845fa4097812e 0xfda0d4c4450b0a 0x4404645888f14da))))) (q (q (q (q (w 0xcdc1b041dd8dee 0xd8419b82ec83ef 0x88e133826b05b2 0x19f204bc09713d5) (w 0x3f4a117c5750f5a 0xf8c2148119027e 0xf74831413f863e 0x90619b8368847b)) (q (w 0x44c09e424d824e 0x85c158812684b7 0x1592093c06f0396 0x3ea0e5c4eb1eca) (w 0x8546454115822a 0x4462130c5671652 0x1ec2133c06f042e 0x31408c428f874a))) (q (q (w 0xc7c7928ac30852 0x1bfc68d826e8233 0x9bc6788c8a84df 0x8ec609426f8dfe) (w 0xa4e37c87c28477 0x71415883e31c51 0x346459691408557 0x6dc18842bd8df2)) (q (w 0xb6668c8c8a836f 0x1bb217fc3e11d9d 0x77e32486f703be 0x124a188c6f7039d) (w 0x1bdc0a7406d80da 0x30c2b08b62829f 0x19218bcf2507ee 0x30546d640658126)))) (q (q (q (w 0xe0415b409385d2 0x12442458690863b 0xcde0468a1e8663 0x445a19fc0a51385) (w 0x1bd41cf4345900e 0x1c0c08843538066 0x3b24834897a8223 0x340198a071c92)) (q (w 0xd7e011851712c2 0x7c4e78993140a 0xdee011800d0066 0x13e21c5c5b30fc1) (w 0x2ca21cbc073157e 0xefe310839f9916 0x21040d28e430b32 0xcbc1f890b713da))) (q (q (w 0xfc485b89ed0aea 0x3fc21ebc00d0046 0x300c1eb870d19ba 0xcbc22786b910ea) (w 0x8c4f885fb033a 0x365c1ef43d7801a 0xcbc0438b6087bf 0x34011819d07ae)) (q (w 0xcbe19783d71d4e 0xf5e37a83e506a5 0xcba1f6c07309f1 0x18147b3432f872e) (w 0x14440e580d0872f 0x3f0c2b382e308be 0x1bc10b8ff3059a 0x346309861d0346)))))) (q (q (q (q (q (w 0x57c11183d70cd5 0x1bc10b8c691f86 0xcbc068803304ce 0xfb41c580730066) (w 0x133421c82c481a3 0x149c2918099167a 0x300c42a87bf0322 0x1b5c44188811006)) (q (w 0x5ac843852f06f6 0xd4c046855500de 0xe2c068801f1912 0xcbc04b83ed08d2) (w 0x34608880730066 0x8c1c5808b1fe1 0x32c775408b801a 0x1f740d28cdf13e2))) (q (q (w 0x272c1958e8f089e 0x34046802313de 0x100c1cb40cb81a2 0x40ec8238c3a8223) (w 0x4441c585b914ae 0x8c4f78cdf13e2 0x8c22787dd011a 0x344065808d001a)) (q (w 0xe2c4f640cb865e 0x317403d8f8b13b6 0x7c2f68cd910ee 0x25dc04b8cd313e2) (w 0xb5c4e589ef065e 0x7d4043407b8046 0x3403d80ca810f 0xfc4043407b81a2)))) (q (q (q (w 0x1af4119898e810f 0x25da065c023171e 0x44601189cb2096 0x263c0c582331ee9) (w 0x32c43d872d0222 0x113c4e5808713e2 0x8c19782d707e2 0x22e2043c0d1001a)) (q (w 0x1814345868718d2 0x1ec452903b1646 0x21c1978f31064a 0x3eac055407b81a2) (w 0x2e3c4378aaf0ef6 0x1f7403d898f060a 0x8c4bb8097089e 0x34043808d065e))) (q (q (w 0x3d9a03dc40301a2 0x1ec4e587410116 0x21c068800d0046 0x340118ff080f7) (w 0x22e7528880810f 0x17947f986130345 0x315c4e840ab842e 0x6041208b488197)) (q (w 0x4467658e1681a3 0x173a0c5c62100e1 0x68e895851108c6 0x19ac0d18b0b1ecd) (w 0x3e3c7808eb704da 0x1efc3ec852b01c6 0x1cc01990671102 0x369c241911918d2))))) (q (q (q (q (w 0x57c36486f5011a 0x2342aa8097042e 0x25c0af86c90dea 0x444099415f842e) (w 0x3e41f290bb0dea 0x1f2c1669115022e 0x1ec10b815f0c3a 0x33418e80f281f3)) (q (w 0x4bc21d844d0ece 0x1efc2938523012a 0x220400081770f4a 0x20c48868c0b1106) (w 0x614a82f116da 0x27c204ac0f900dd 0x33600680231d3e 0x3345818125028d))) (q (q (w 0x2e3c4c786bd06d6 0x1f745b6888115ae 0x272c03d8091011a 0x34011844f012e) (w 0x18c7d540cd812a 0x4a41e08e0e81e7 0x2b43ab80ba81f3 0x40dc34f8065080e)) (q (w 0x1964e5898f05e2 0x2d1c0798efd13d9 0x2e3c1c182f110ea 0x1ec048898f052a) (w 0x8c06689cb089e 0x21d2056c095001a 0x3422786bd1aea 0xcf40b440bb812a)))) (q (q (q (w 0x37347ba8a63007a 0x33466980630cb2 0x1af443d872d015a 0x2540068023089e) (w 0x574221842680c7 0x1cb4707805502b2 0x8202ac6bd10f6 0xb4c2118b3b086a)) (q (w 0xa7c15080550782 0x40744e588b30176 0x39ec63a8e4d0276 0x27c443a8c030bf6) (w 0x1af443b8c5d19a6 0x27b40488097089e 0x8c066807b00c6 0x137202ac095001a))) (q (q (w 0xe644ed8bbf0c42 0x4254160897720d2 0x61402a82ef05f2 0x18c4f685fb0276) (w 0x24435e887718ba 0x272c04b844f00f6 0x8c0668cd313e2 0x1560568095001a)) (q (w 0xb04773833d028d 0x27c404b813b030a 0x3401180cd19a6 0x1541b580ad012a) (w 0x2a1c0a68e9280ab 0x19646de806f18d2 0x334c056805513da 0x2540068023019a))))))) (q (q (q (q (q (q (w 0xd840898e9880ab 0x218c7a68e2106ce 0x8c02a819d071e 0x4362031c095001a) (w 0x2b610a88b50bb6 0x18843238cc300e1 0x33632c8c2e8177 0x31a483385e90115)) (q (w 0x1f7404b80bb00de 0x1544f680cd011a 0x22e04a800d0046 0x23414283870eed) (w 0xbcc14189f118a2 0x15d44c78fab052a 0x6744bb808b00c6 0x3401180550806))) (q (q (w 0x1ec048834d012a 0x18e0ea85e680ab 0x16cc38384190595 0x3174822408b9a46) (w 0x1b5c006888510e2 0x27bc04b87dd1df6 0x2564f88055003e 0x2ee1f086fd223d)) (q (w 0x22c4ed8fbf0129 0x25603d80bb011a 0x27bc64e8577179d 0x263c019800d00aa) (w 0x25404880bb1d06 0x22c4ed819d12ee 0x31d42fc409580f6 0x263a05dce651faa)))) (q (q (q (w 0x27c456b8e83171e 0x1f7460c8cdf1102 0x1ec048808d089e 0x272c02a89ef012e) (w 0x16a2066c6b7012a 0x439434e84e703da 0x3e8487986651d66 0x16b43278a790df6)) (q (w 0x2fac082897681e7 0x2e3443b89db18ba 0x7c4f885ed19b2 0x27bc04b80cd01e6) (w 0x33604a89cb00aa 0x3ce06687010019 0x2343ee85772219 0x34039898f01e6))) (q (q (w 0x27bc04a89cb019a 0x25602a807b0122 0x145c000903912a5 0xd34352852f0aaa) (w 0x1cc03d8091012e 0x254066c023001a 0x41a480a40f38b6a 0xcc00f80f3209e)) (q (w 0x8c0068adb00aa 0x56a079c08d012a 0xf0c29785550002 0x1cc04b834d0d4a) (w 0x1ec048808d00aa 0x8c006803301e6 0x3e5c4b94001812a 0x44c589d113a6))))) (q (q (q (q (w 0x34039803300aa 0x1ec04880950046 0xe54164400181e6 0x15400080f38e06) (w 0x254011800d0066 0x254011800d0e02 0x25606589728003 0x32e66c8c451459)) (q (w 0xf0c0e490ad1f89 0x262a082cc89209e 0x2dc85d8073019a 0x2a8a066c023001a) (w 0x33414a81118aaa 0x404681050b7e 0xcc00f8073012e 0x3405b90bb00aa))) (q (q (w 0x33603d80910046 0x33436986f50689 0x264a066c023001a 0x406689cf06be) (w 0x154019801f00e6 0x8c00680b72176 0x33628987b6816f 0x258c423906917f2)) (q (w 0x283c14a851708ce 0x1cc00f80b7132a 0x244011800d0066 0x402a8c8900f6) (w 0x3efc61f8cda816f 0x154644801f13e2 0x1ec04882950002 0x2343598e3a820b)))) (q (q (q (w 0x2440198cd3001a 0x32092c05500f6 0x4144c78b8d00e6 0x30fc00f809713b6) (w 0xad2082c05513e2 0x11a457b898f052a 0x7c4f88c3f020a 0x25c03d8091024a)) (q (w 0x27b402a89ef1166 0x2dc0ce89cb0002 0xaec141898e816f 0x27c47f889ed12ee) (w 0x2441a6800d0046 0x3cc05b800100f6 0x8c87b40f380aa 0x42a2082cf03089e))) (q (q (w 0x2340178555221a 0x154644807b0122 0x405b807301e6 0x10e4193402f812e) (w 0x3aac15b8bfb174a 0x20ec3d58e450bd6 0x226c4be8a5f14ca 0xa54563876f0d46)) (q (w 0xe74177849b1382 0xb243578d6306d6 0x24401786f50306 0xa4079801f1912) (w 0x1ec000805500e6 0x2dc0398fb9016e 0xa40798055003e 0x27b40658976824b)))))) (q (q (q (q (q (w 0x494006802313de 0x15403d80910052 0x32e04b80b70002 0x25dc4e58c3f1055) (w 0xba092c9f113da 0x1cc1a386af0dea 0x32c0928023001a 0x2dc000807b0122)) (q (w 0xbe0798055003e 0x23452b807113d5 0x1acc011800119a6 0x1540178033001a) (w 0xbe19d82088003 0x3d0a02ac17f21f5 0x323c4c78091185a 0x21d43d28c0710fe))) (q (q (w 0x27b44ed87a315c6 0x405289cb12ee 0xcc0068023007a 0x323c1cb809080e3) (w 0x1e8c5718875180e 0x405289cb12ee 0x9ac77640738046 0xcdc5e0800d0336)) (q (w 0xef41b58373094a 0x1a94682886b076a 0x1ee13f8001014a 0x2fa205bc3251bb1) (w 0x376c5af40cb8002 0x1bd45b540f38aea 0x4a600089c6824b 0x4ce01988a500e1)))) (q (q (q (w 0x51e49b8b2700e1 0x43547c980331541 0x2947b688c2829b 0x56e00680230002) (w 0x2ad45b4815f91e6 0x16d40af4169a076 0x17ec589415f82d2 0x25c299815f0052)) (q (w 0x2a8400680230002 0x3cc40afc1690b6a 0x57c616811f1542 0x5340b485b5007a) (w 0x17543a185d2807b 0x1f4c62e9026823f 0x3e4c7b3414d9a0a 0x30fa0afc03d0066))) (q (q (w 0x14fc2c140cd819a 0x344c0c8853501e2 0x25da0b4c5550a4e 0x5de4e589db10fa) (w 0x25c0bb852f02d1 0x200c3df8c5d061a 0x29044418881110a 0x380437a8091011a)) (q (w 0x57c5b590d52256 0x5a601e8001014a 0xa44b28f9315dd 0x5a601e803302d2) (w 0x1694232859d00dd 0x1884019801f0fc6 0x38845d4835482ef 0x24414e819183fe))))) (q (q (q (q (w 0xeb20d1c001014a 0x68c6d980af815e 0x155457988810f76 0x1bd45cf808d012e) (w 0x57c19e8b6b1c02 0x188400f81770b6a 0x401e803302d2 0x57e42589ec807b)) (q (w 0x148c24181910bc9 0x2bc3e5815f0a5e 0x2bcc44087bb0f7e 0xa414e80970aaa) (w 0x4cc3868091173e 0xcf401e8b6b169a 0x4ce00080a5011a 0x39220afc0011699))) (q (q (w 0x344c0b4cd090aea 0x25c2aa815f0122 0x23401e813320d2 0x1c72099c001014a) (w 0x82c1ac417782ba 0x17c41da879301d6 0x15442ab86f3084e 0x2ef422081770ae6)) (q (w 0x2e245da86210c5a 0x2bc46668c6f0bf6 0x16ec0148fbf1a12 0x1ee440c8b6900e6) (w 0x21bc43c8c7518ba 0xdcc571887510ee 0x27b44e588b313b6 0xf4006844f0046)))) (q (q (q (w 0x49400080a5012e 0x132039c1330b8e 0x17ec09d8b13030a 0x60c006844f0046) (w 0x41a40148b6b0dea 0xf4000807302f2 0x1360998097067a 0x1cec5798add018d)) (q (w 0xa7447980970aaa 0x23400680a50122 0x3dd2039c001173e 0x1cb466a86b10b72) (w 0x272c1b98ae310f6 0x294006844f0046 0x7c445c40c78002 0x335405b8093018a))) (q (q (w 0xf419280c70002 0x4ce0268f67009a 0x340ad80232129 0x56e0268f668277) (w 0x4cc1778cd511e5 0x25ca0c8c15b009a 0x34344a841a39a1a 0x410c07f89508393)) (q (w 0x29428b8af712c2 0x13409980910002 0x3fe0c8803d02b6 0x2bdc4bb8f472001) (w 0x272c4ae89f11eda 0x56c0c880ff13da 0x134099813b0066 0x13601e8001014a)))))))) (q (q (q (q (q (q (q (w 0x3224019801f1819 0x51c571815681ff 0x3fc00680730a66 0x1ebc3d98ad714ca) (w 0xa74026803d14ba 0x23cc00080a50122 0x24dc00f81a281ff 0x13407f83b7173e)) (q (w 0x24400080a5053a 0xcc49b807281ff 0x25fc2f582b480e7 0x226c4be8073003e) (w 0x13423480ff12e6 0x294048829d007a 0x1ea039caf70002 0x17ac5f5807b98ca))) (q (q (w 0x31c019801f13e2 0x27bc4e5895d12ee 0x2bdc192804d007a 0x333c2c4407380e6) (w 0x300472285eb0cee 0xcc00f80392026 0x21544248023001a 0x1a8c3da8bf5103e)) (q (w 0x322400080a5053a 0x1cc0268091007a 0x1ad2063caf7012e 0x148c0778439099a) (w 0x31d43df8b6f0a4e 0x220c44082a5192a 0x9142aa8d810dc2 0x2dc35883fd011a)))) (q (q (q (w 0x305425283b50296 0x2afc04988b902d6 0xcc00f80c7064a 0x1cc011852f001a) (w 0x322400080a5012e 0x420a039c03d009a 0xcc00f8a0700f6 0x25ec0268a05139e)) (q (w 0x24dc503407b807a 0xdcc1a7827f114a 0x25ec03d800d0d66 0x273c0268001014a) (w 0x258457b8325007a 0x281a03dc03d00e6 0x24e502801f029a 0xcc0068a9313f1))) (q (q (w 0xbec57b897b0126 0x258403d80911f02 0x40528073139e 0x1ce7b3804d007a) (w 0x3c0c0118b8d13b5 0x24203dc01f001a 0x2340af907d1a26 0x25c0398001014a)) (q (w 0x49401e804d1912 0x1cc014809700f6 0x4940394093809a 0x2440668c40816f) (w 0x29405b808d02be 0x25c03d801f0002 0xa404984f5009a 0x1554397409380e6))))) (q (q (q (q (w 0x30fc4bb86f5011a 0x405289cb0ade 0x2dac026801f0052 0x25c039809320d2) (w 0x2d340484093807a 0x1bd404685551a26 0x25c0498023001a 0x1346448001014a)) (q (w 0x136039803d16d6 0x1340bc909b00e1 0xf601e8073067a 0x405286ad1ff9) (w 0x1bec019800d0046 0xc1c0078a96809b 0x1bec026813b12ba 0x21d43d28e6b066e))) (q (q (w 0x272c5718297012e 0x294352898f089e 0x34011803d0002 0xf4094400f8066) (w 0x1c63d28a96809b 0x3c00088df0019 0x263c4e58977060a 0x7c7dc4073807a)) (q (w 0x3c4403986f5191a 0x44f889db157e 0x13e2039c00f007a 0x1ce01e807308d2) (w 0x1baa038c0710fa1 0xf427c40939506 0x437a8f0c816f 0x8c006800f007a)))) (q (q (q (w 0x2dc55f80e700e6 0x1ce01e8001014a 0x3a5c31585750dc1 0x155436f88890e5a) (w 0x2345cf8e5f012e 0x401e8a4d00e6 0x397c74d40b7801e 0x39c8348851173e)) (q (w 0x40528091011a 0x41a405b8073007a 0x401e80a501ce 0xadc07c8064816f) (w 0x3db44c789cb05e2 0x21ec3d28c070e5a 0x3dcc2998aad10ea 0x244403800d0046))) (q (q (w 0x1b4c01e80731cbe 0x405280b7012e 0x263c3928976818f 0xf4011853313e2) (w 0x405283b7001e 0x15b2066c0730122 0x21243d7882d1cf6 0x119c5d784450f7a)) (q (w 0x25dc2ba8a611aea 0x3e61b68d211136 0x3e44b6900d1225 0x397c0078acd0306) (w 0x2448408001014a 0x1bd406585e900e6 0x25c066800d007a 0x1bd469186af068e)))))) (q (q (q (q (q (w 0x1cc01e80cd001a 0x3e606380b7012e 0x32c4e785e9147d 0x8c00686f51a46) (w 0x3e44c589cb12e6 0x2dc0398091007a 0x44ac7b340b7818e 0x2022065c0b7018f)) (q (w 0x1c469f40f9816e 0x29407c83b70512 0x472f8091001e 0x32c03988951ede) (w 0x90c03d4071807a 0x2dc007803d0002 0x3344e5407b812e 0x24ec37a800d0046))) (q (q (w 0x134065809700f6 0x3c06580710052 0x2152026c0b71896 0x1554579888302d2) (w 0x2dc01e8e5f011a 0x1342c8809700e6 0x35dc03240718002 0xbc48518c070e5a)) (q (w 0x263c4e5887510f6 0x8c7b9910f1eda 0x24401e800d089e 0xf600080a500e6) (w 0x1c46c680b71ecd 0x1c401e859f007a 0x1342c880b7001e 0xf62bd828a801f)))) (q (q (q (w 0x12442458207013d 0x2a1465c82b90636 0x20a441a87ab14e6 0x28140c98c57103e) (w 0x281c4b0899312f6 0x7c00080a51176 0xe2c7088086809b 0x196007832b1e56)) (q (w 0x21c1c9892f01cd 0x1940458001014a 0x2bfc0734065801e 0x4052806519c2) (w 0x8c46f4065801e 0x13e027800e80e3 0x1c600080710019 0x263c4f887db13dd))) (q (q (w 0x29c0e4407392ee 0xb241b58073037e 0x25c177804d00e2 0x16fc00080a5053a) (w 0x16cc64486fd1636 0x16e400787f9003e 0x1946398065009e 0x1940078dc3001e)) (q (w 0x2445ec800e803f 0x3a00fc065003e 0x13600f8f671b86 0x276c011892f0019) (w 0x39a027c00f003e 0x34026800f15b6 0x7c02789db0046 0x347a032c001014a))))) (q (q (q (q (w 0x1944ef862b0aea 0x23483e804f131a 0xcc4f18097009a 0x7c4ed8023001a) (w 0x427a00fc001014a 0x34007870308d2 0x25da019c01f0046 0x21d46708c751836)) (q (w 0x1acc48186c113e2 0xde400f800f13de 0x405284d3108e 0x1fe427e8ff0809b) (w 0x27b400080a5009a 0x113c0068033131e 0x11a47b38343156e 0xaf2019c00f003e))) (q (q (w 0x31c4007404d85b2 0x1adc082404f8066 0x196027801f08d2 0x3074032804d0019) (w 0x1bf401983e71162 0x1340074065801e 0xbcc03840738066 0x34011898f12ee)) (q (w 0x2fc4032809100e6 0x13e0278033001e 0x8c02780011e21 0x11a401980c7001a) (w 0x2b6c0944065803e 0x3c0328033009e 0x7e280801e8067 0x38045e680bd019d)))) (q (q (q (w 0x46e1808d010e 0x3401185fb001e 0xcc497801f0052 0x3c0198aff001e) (w 0x367b089d88003 0x284407880eb0661 0x3e00088c71386 0x7e1b0811506d1)) (q (w 0x1646dd40239daa 0x328a014d0730436 0x804505403387e2 0x219c56b8a650b32) (w 0x13e64486a710c2 0x284450490170e2d 0x5245948621009e 0x2d2400f836906d6))) (q (q (w 0xcc0e88c890302 0xbbc17681a5012e 0x7e00083f105ce 0x266466c8a331fa9) (w 0x450e8a111302 0x7c0de806e8067 0x7da00fc3f105da 0x1c42014d0730052)) (q (w 0x13e0008f070caa 0x450e8a7d1421 0x5fc062804e80b3 0x2ca40688b7f0046) (w 0x13e1f8850b220a 0x17544be8a911329 0x322435388610e8a 0x19547818edf0066))))))) (q (q (q (q (q (q (w 0xe7c00080970c42 0x16c0898e911e4e 0x5fc0a28dbb1e0e 0xbbc011804f03fe) (w 0x7c01480d11082 0x13c1a5405b87e2 0x210402d83630842 0xfc400f802901a2)) (q (w 0x11fc47d40658002 0x195427484df0b82 0x425c00080391d22 0x194191850b1652) (w 0xa40688841009e 0x162014c3f1003e 0x8c0ff8029077e 0x16c1b1836b003e))) (q (q (w 0x322c882401f87e2 0x844037401f803e 0x7c03c83f1049a 0x8c0e3806e8047) (w 0x1acc410401f803e 0xa663a8c1a8047 0x353c4cc82ef1b35 0x117c67d83f71e4a)) (q (w 0x1bdc6f08981143a 0x192464680c301da 0x13e0008fa90002 0x177a02cc26f1951) (w 0x352c004805b8966 0x182c37b86490d96 0xebc11a8db28013 0x240ef86490246)))) (q (q (q (w 0x2342004c6f7123e 0x247c5ea800900b6 0x2632486f70c16 0x402c826f13a9) (w 0x98430b8c8a80b3 0x1b9c65b405b9652 0x120c2f340659916 0x1c61b380e30a52)) (q (w 0x1774276909313e5 0x194379912100e2 0x26bc14a89991b12 0x39740e7868f00b6) (w 0x33ec3068a450c92 0x17a4410886f0ef6 0x40048a1d012e 0x2b45aa800a80b7))) (q (q (w 0x282453181cf0d16 0x4324805b0aea 0x1924531821280b7 0x338c22f845080e3) (w 0x1a2c347807100e7 0x16e306805b039e 0x43d2038c0011989 0x74c23b407b8806)) (q (w 0x100c03d886115ae 0x117c1fb82ec810f 0x179c10c8ce30117 0x21c0618de11cee) (w 0x16c02789c2810f 0x15d443787090002 0x21c50e8a091042 0x164324809700e2))))) (q (q (q (q (w 0x183c30685e90012 0x2a02027c00100b6 0x1a2c2ed8d550432 0x183c02d804f1276) (w 0x1e346718fa8809f 0x604037405b8002 0x13c32485e100b6 0x1bcc1fd8de080b7)) (q (w 0x30c66240879916 0x1bc63480871bc2 0x192402780590806 0x8c438f40878002) (w 0x136c2e285e30d32 0x100c324845f09c2 0x402d804f00b2 0x2460008150811b))) (q (q (w 0x113c04881631e25 0x23489083f71a52 0x192464586f3010e 0x16c00480590806) (w 0x1d410940878002 0x21e324808700f2 0x236027864903b5 0x1c2404fc0ed1989)) (q (w 0x2b8c4378a090aea 0x287467d80011386 0x16c02c808d0002 0x27a046c009010e) (w 0x14cc3fe409f8002 0x2b8c78940a59416 0x1ec4308ad70a66 0x21c046809f012e)))) (q (q (q (w 0x1844d840a780b2 0x2b5c0528575138a 0x27c04b807b10c2 0x100c02d8087011a) (w 0x76c053800900b2 0x2b22004c649009e 0xdac132404f818a 0x2b5c3df86bd0a4e)) (q (w 0xcdc2aa85411102 0x25c19b85550962 0x44f98009143a 0x270c735809680b3) (w 0x27cc19b854100b2 0x1660008009143a 0x282202dc0010b81 0x44b340618002))) (q (q (w 0x21e000899880f7 0x2792046c00113e5 0x438840a58002 0x2b60008a1c814f) (w 0x26ba05bc001142d 0x450840bd8002 0x32e000870e818f 0x231a066c00113a9)) (q (w 0x44c040cf8002 0x3e6000834881a3 0x89207fc0011709 0x477941058002) (w 0x4560008f1a8227 0x288a092c0011a81 0x47e041298002 0x4ee0008fa68267)))))) (q (q (q (q (q (w 0x43a20a2c0011fd5 0x476f41478002 0x6600080188293 0x39e20a6c0010891) (w 0x41ec41518002 0x56e0008ba082af 0x3520afc0011b09 0x401f40d58002)) (q (w 0x3f600080fc807f 0x13920b1c00106e9 0x438441698002 0x5e6000829082d7) (w 0x28920c1c0010da9 0x417b41918002 0x600085f68347 0x2cd20dfc0c30381))) (q (q (w 0x3b40c841c18b62 0xc544a981c79a06 0x1fc465741c99316 0x5860e28b8302c2) (w 0xc2418781c712b1 0x16dc0b041c78392 0x3c7c19b4161806e 0x72e7e4808c8393)) (q (w 0x11b20e8c6511ef9 0xe9426041d384d6 0x77e37f82ce83b7 0x2b20f6c5b70471) (w 0x5c32141f188ee 0x6862db81a083eb 0x20a0fbc0170885 0x4c1934083a0e2)))) (q (q (q (w 0x84619486828403 0x79a109c3090f05 0x189446641e78b5e 0x86e00b86448433) (w 0xb52111c3d30775 0x440c74225951e 0x116022816c8023 0x5b63118ee3012d)) (q (w 0xf20c7c6f903b5 0x11c022403d81de 0x14341348f24808b 0x25c0048022808f) (w 0x76e2d789b48047 0x28a405e82f901a1 0x8ce24480868463 0x1bc13391210599))) (q (q (w 0x218456b8022846b 0x6c41f540238d4e 0x11743f287e908d6 0xb7c7098b048363) (w 0x322a11cc0b50182 0x2da120c06f21ae 0x27c2121c0c70bda 0x17ac05b424d987e)) (q (w 0xa8c2a54261818e 0x9963df84670a4e 0x1efc13284910a45 0x152c1ab87e484cb) (w 0xce40594267882a 0x2f5406f80d90246 0x30401b814117a6 0x322c0058091111e))))) (q (q (q (q (w 0x9bc0ee86570c9e 0x2ce37b8e73039e 0x1e3434b85bd0121 0x450c645893304be) (w 0x29405986eb0dda 0x77413781cf1ce6 0x1bdc2f480710a26 0x2ce046814704c2)) (q (w 0xd7432980ef084d 0x70406840d986aa 0x48e0438129020a 0x5060ae815909a9) (w 0x22020aec0fd1ccd 0x15546b4852f04ca 0x9da0e0c0cd012e 0x33c0e041cf8186))) (q (q (w 0x37419b80c70aee 0x148a0e0c297010e 0x20341e783d10de2 0x9a629788550dc2) (w 0x292136c51700f5 0x9a404b42778a26 0x17cc13081c10002 0x2cc19b808d0bd2)) (q (w 0x33c06385770bea 0x6cc3a941c1828e 0x6ce2bb8207031a 0x292134cd130179) (w 0xa162898283804a 0x9a619b857704d1 0x1ec144c0ed01a1 0x144c51780a48517)))) (q (q (q (w 0x2340e082690523 0x70606382610166 0xcdc134c555012d 0x1b620e0c0b30382) (w 0x3f62151cbf307aa 0x18f40a082e50246 0x1b6457a82a30c42 0x48e0668087019e)) (q (w 0x1b8404183950275 0x43343f0862103aa 0x9465981d10b4e 0x29403785af08c6) (w 0x15dc04b85550a26 0x31c059833704c2 0x51c0e0833f011a 0xa963828c9083a3))) (q (q (w 0x29dc2ec84391295 0xad621387d70aee 0xad410481731775 0x3341e284270f26) (w 0x215441c8111054a 0x156c2bb8467105a 0x1840008aa30ab2 0x228419b80c7067e)) (q (w 0x15dc2f488551106 0x70406382610bea 0xcdc0e88061028e 0xc8471041738166) (w 0x2bac81e82c3058e 0x29da0e8c39b1bc6 0x1e5c2198209091a 0x182152c3e905ca))))))))) (q (q (q (q (q (q (q (q (w 0x111401a829104ae 0x32420f803f0e62 0x86c28342578326 0xa9415ac5430152) (w 0x220440187a50e8a 0x18ec2ac86d71106 0xbbc0d2819304ae 0x3a246a782ed01a2)) (q (w 0xa6414d85130186 0xf1c1e283b5019e 0x5fc0374257819a 0xe6c1918de30582) (w 0x4ec0388257010e 0xcfc19b80c7076a 0x1d402a808282ff 0x2fcc57a842680eb))) (q (q (w 0xd9c7f680548107 0x1d1c03a80fb00ab 0x37c41cd80b30582 0x70419f81470bd2) (w 0x15546838c1880eb 0x33419b80bd012e 0x1c212bc0e30a5a 0xe6c02a82570646)) (q (w 0x20a12bc33f010e 0x22a2041c6d90c7a 0x5346a380610b5e 0x5364018c030a0e) (w 0x5344418c19012d 0x35c05e80d10fbe 0x37c429683230672 0x1c409e809d0bd2)))) (q (q (q (w 0x21c6f8807504ae 0x704066833f066e 0x51c13080b3011a 0x1f3a03ac5e9018e) (w 0x2a41c080f70ea2 0xb943b284bf0246 0x18431e81410aaa 0x2bd436d82a30106)) (q (w 0x33c45086d917e6 0x342041c2a7019a 0x161c10d80ed020a 0x33428b850700f6) (w 0x2742978096813b 0x2a40fa8774813b 0x27415682af0552 0x20c44188030f4a))) (q (q (w 0xa5414c829b017a 0x17d42f9817f00ea 0x2cc19b8261028e 0x5cc0e0808d018e) (w 0x10ac5a490ca80eb 0xf6c1b08e8f1582 0x20c194826c8107 0xe540438295017a)) (q (w 0x5cc03a87051532 0x98404681c1067e 0x1b5a03ac5e9028e 0x2f2041c5551a0e) (w 0x7c05e409d852a 0x152059c295067e 0x3de16182c1207a 0x381a017c251005d))))) (q (q (q (q (w 0x172436b412383fe 0xe9a0a3caaf17ea 0x148c29a824501de 0x14bc2a88c8b0a4e) (w 0x74c175414d812e 0x1be462a83e70126 0x5ce17a807a8127 0x149c19f80e306cd)) (q (w 0x5fe06787bf04ca 0x7060e6909705cd 0x2f40e9c5150395 0x13ec30a81d68437) (w 0x1e62de828d00f2 0x9ac0eb86510341 0x91602885bd051a 0x72a128c0250305))) (q (q (w 0xea408642578a26 0x318c0128060821b 0x21c04b82950aaa 0x86c0e981c9016e) (w 0x63426742618306 0x2e2c2ea812b16ae 0x19e45f38a410b16 0x211c440881f1076)) (q (w 0x119c5fa876f14c2 0x15d472e4265852a 0x25c299802500c2 0x17a40438295015a) (w 0xa4c0e981830436 0x11aa135c19104c2 0x1f94168804b00a6 0x10540ad8bfb0b16)))) (q (q (q (w 0x207c3b9844b088a 0x1a8c5308e45105a 0x14bc40e8bf50ee2 0x1843118295019e) (w 0x57c026808d016e 0x25c13581a30c32 0x86c0c8846904c2 0x12e0e980870bd2)) (q (w 0x74c029c2570149 0x232025c04b02b7 0x21a12bc0a50a26 0x5ce10d830302e6) (w 0x16f471c823f03f9 0x1c1408641fd806e 0x14a086c28d11c6 0x12c177828d03fa))) (q (q (w 0x14e0c8818302e6 0xbbc14681fd1f95 0x60c0c881730096 0x914040404b80a6) (w 0x68403b807880a7 0x1e6319814280ef 0x43a040c04b0d91 0x155c08f856b06ee)) (q (w 0x80c170800f0402 0x1754067833f040e 0x722087c49100ea 0x2e940878e8d0222) (w 0x21545fa880d1072 0x68c03a86230afa 0x21c14a804b0322 0x25c296849b0436)))))) (q (q (q (q (q (w 0x4460e980610396 0x72408fc55518c5 0x86c04382951d1a 0x74c0c8804b016e) (w 0x7242aa80d48287 0x4440a1829303a6 0x74c0c880b700c2 0x56c0128081012e)) (q (w 0x318c03040818306 0xa5404b855504a2 0x56c05b821b010e 0x20437c81c903a6) (w 0x48467640818322 0x56c177854d02ca 0x644040818302e6 0x12c04088d10da2))) (q (q (w 0x1c03040818322 0x2b404b81cb004a 0x60c05b815b0102 0x20610d81d3019e) (w 0x1440eb81bb00dd 0x5cc03b85bd00a3 0x644040828d0096 0x10b2025c15b0306)) (q (w 0x1de1e98641036a 0x1782040c5391cb9 0x57419f411181fe 0x59c2ea4121817a) (w 0x171c03a80cf0ba6 0x56e2ab84268287 0x3320aec555162d 0x3d2a0b2c2311456)))) (q (q (q (w 0x97c1fe416785fa 0x312417481f30296 0x30c03d414b837a 0x2764189898482e7) (w 0x1b3447180ca8307 0x52e0cc814a8323 0xfe20c8c1911be1 0x3b2c1074199a16a)) (q (w 0xbc54241a181b6 0x5861968160805f 0x68e80e8a670371 0x1db20dcc05b08f1) (w 0x109c0fb83010a62 0x8140a184ad0c4e 0x33c03a80c7001e 0x3ac07880ef0e8a))) (q (q (w 0x4e4017400f867e 0x2f9c47586250992 0x3ae79281d0805f 0x1d1462e8aaf005d) (w 0x219c42f8195031a 0x71c3538bdb10c2 0x4e661f898f0aee 0x1bc11b82171b55)) (q (w 0xe6c09341439b7a 0x6ee17e8c4e824f 0x50c0378217178d 0x2692093c39b024e) (w 0x6f685c8143857e 0xe6c09e8edb0581 0x4e609c89ee8393 0x2a2c3538185144d))))) (q (q (q (q (w 0x42c441c8c75160e 0x378c07581ff1f22 0x4ea0e5c39b076a 0xba075c3b501d6) (w 0x19e404a827d088e 0x1d1458a8625205e 0x15ec10082b8805f 0x64c2c084450d42)) (q (w 0x25f47d882131522 0x2abc01789d1132a 0x217c58a8b1918ba 0x340c09c886110ce) (w 0x864068402f9ab6 0xbe01780cd018e 0x188473440958292 0x3eac6f5414990be))) (q (q (w 0x396401f41d192ee 0x2c642238f170976 0x3420e9c0cf162a 0x112c726416182c2) (w 0x109c20f83010b06 0x4140b0807a83af 0x4a606683070252 0x5862db81c51369)) (q (w 0x7ce2088c110819 0x16aa0fbc19308c1 0x133429141fd88c6 0x111402142018aba) (w 0x15d420f81b10efa 0x50e7a781428087 0x158a0d8c57713dd 0x2abc523855f19d6)))) (q (q (q (w 0x16542c98224840b 0x814445883f05b6 0x642102caaf148e 0xe6c36541918736) (w 0x4e609c89f0841f 0x58c04a802519c5 0xe840c84213869a 0x6462f48c9b0426)) (q (w 0x58c1a685150271 0x6460658191041e 0x38fc109c09f12ed 0x272c0de89b9077a) (w 0x6f628a89ef13e2 0x155408a8e0d0255 0x1f5c3128be718b6 0x4565f98f21084e))) (q (q (w 0x71c18a8f2512ad 0x45462d888b076a 0x4566fd862511d6 0x4ae0c881bd02c5) (w 0x30fc79d81cb0271 0x4ac0b18f4f13de 0x217c5578c5b0a2a 0x58c0958f4f1fee)) (q (w 0x4e408a89be8273 0x4ac7a78c5b1fee 0x2abc430874502c6 0x50a08acca910be) (w 0x58c18985150426 0x4ac08a8ca90d4e 0x4ae09d86d8822b 0x34404a80eb1c7d))))))) (q (q (q (q (q (q (w 0x1d4066834d004a 0x1c640468df9014a 0x45405b8163018e 0x25462d833e812b) (w 0x4540b18719019a 0x2346fc8282812b 0x221462e902701a2 0x1c6405b80cd012a)) (q (w 0x2560b18115018e 0xcfc075809f005d 0x1d47e2812b18b6 0x33404a80b70e32) (w 0x3542017c163022a 0x93c70680a90702 0x1f5c18084bf032e 0x5dc3f2877f0f26))) (q (q (w 0x19e42f7816f0502 0x294c8588ba5204e 0x2a745d6858b1852 0x31d4601874518ba) (w 0x220c4408885110e 0x33c6fc8597005e 0x1d404680b7019a 0x1842be81630e32)) (q (w 0xbe08a80c7012a 0x6944dc812703a1 0x118c0fe8b251726 0x291c671802f02c6) (w 0x3c8c433885f15c2 0x2c0204ac62105fa 0x45667180eb88c6 0x3fdc04a89a50c42)))) (q (q (q (w 0x71c0ae8096812b 0x58c04a8d45024e 0x227a04ac515005e 0x5c00980151bd2) (w 0x25dc0b089a48027 0x1a9c03e8f2305de 0x220c5838ce30a2a 0x73a00acca9012a)) (q (w 0x2ac40ae89a505de 0x14546db89ed12ba 0x58c04b85550a42 0x7f200acca9002a) (w 0x1b6c0b1401783aa 0xef4258833e812b 0x540b180cd012a 0x2560b18269005e))) (q (q (w 0x7f45c980eb00c5 0x148c052848308c6 0x23404b852f0a26 0x1efc017801500c2) (w 0x18ac13480951102 0x5405b81630c42 0x1b74093833e80c7 0xbc04b8555019a)) (q (w 0x88a09cc01502c6 0x4842ff803d02ca 0x1a6c39780bd01fa 0x49c012833f01a2) (w 0x148c28b80a500f6 0x22043df85130a4e 0x25c29685550272 0xbc06581631a96))))) (q (q (q (q (w 0x23405b80cd019e 0x58a01ec063002a 0x69405540cb84d2 0x21fc0f0833f00de) (w 0x94068827f0326 0x148c05284830252 0xbc04b852f0a26 0x21c04680b7019a)) (q (w 0x1e943c58015007a 0x25444087bf1106 0x10e4469403d8196 0x1140ba82010202) (w 0x2cfc28385231ac2 0x11643df8c5d1672 0x26463a88031806 0x220c44088850106))) (q (q (w 0x25c29786d718c6 0xbc2e381630196 0x18c04680b7019e 0x5600a803d00c2) (w 0x1f44ed802512ed 0x2db44418b070a3a 0xc4c10989a4805f 0xf652b8b17057e)) (q (w 0x18844f681151349 0x2abc36b842516da 0x9a47a9851510be 0x27c4d240459952) (w 0x1f401e8977005e 0x32a402282690a2a 0x18f42ea402f86b6 0xd9c23581ff09ee)))) (q (q (q (w 0x148c0718491091e 0x20641cd81710a4e 0x1efc3a2801b03d6 0x2204443833f010e) (w 0x2f436d8d13221a 0x33c00a866d0276 0x14bc19b8555019a 0xa4441403d811a)) (q (w 0x18439386cf010e 0xf407680d1145e 0x29419b8555002a 0x57c04b80710a26) (w 0xbc0468075018e 0x272c60c89a48053 0xf652b815c805f 0x442c017c515005d))) (q (q (w 0x18e1ad8097008b 0xe6c44087bf04e1 0xcfc2aa852f1832 0x33419b808d017a) (w 0x18e04b802900c6 0x148a022c04506b5 0x2563df80ff1b7e 0x15542978881221a)) (q (w 0x23405e80871832 0x11602280cd066e 0xa74791820510bd 0x171c3368d3d1952) (w 0xbf46544099869a 0xd6c04c80ab9a7a 0x2544404099988e 0x15542978bd71a26)))))) (q (q (q (q (q (w 0x33419b808d017a 0x182c02280630132 0x11604b80150052 0x60435381491b55) (w 0x39d46d68d0f03de 0x30c792850d145e 0x1c4671809f0646 0x18e0228029002a)) (q (w 0x18c189809f0e55 0x18e1ad8ca9008a 0x4442f08c031771 0xac36d81811106) (w 0xed449180ed00c2 0x143479280a5034a 0x2342aa80710a26 0xa43058063066e))) (q (q (w 0x18e0228097002a 0x1cd40d280350795 0x27b431f842305da 0x9641da898f12ee) (w 0x1554562851502ba 0x217c5708aaf0abe 0x14840e38d5b10ce 0x338c234809f1952)) (q (w 0xd6c49180710186 0x25c00a802919c6 0x2d2a04ac063008a 0x1cc41768789006a) (w 0xf7c04783b503a6 0x6b42af86db1b2e 0x31d4230408f8326 0x64c04788831102)))) (q (q (q (w 0x1840688105019e 0x30c052892301da 0x155428b807b0a26 0x33419b808d010e) (w 0x25c0228063012a 0x11ea00ac0150052 0x27b42778fbf08c6 0x25dc06b8a2d18fa)) (q (w 0x27bc64d81c90162 0x4f421e8c3f1396 0x16a014c39b0582 0x35c23d848108c6) (w 0x14744ed80b10672 0x37c479c854d0972 0xe6c09e82c10052 0xc4400a4029887a))) (q (q (w 0x3ce408b8054808b 0x180c1cd820f11c6 0x5f412d911480ab 0x18e1cd82b100de) (w 0x2c03187cb0469 0x3b2c5988065163a 0x108a031c39b01b6 0x614014408f8352)) (q (w 0x9344f88bdb153a 0x2c5462e8a65008a 0x15dc03e886110ce 0x32a417e8f5312ee) (w 0x1160a780148053 0x1f2014c5150051 0x944bb857711fe 0x7bc28a807d853a))))) (q (q (q (q (w 0x3d4c67180250052 0x29a413140299952 0x9344f88e4d0492 0x31743a287bf13da) (w 0x2c545ad886714ca 0x145404acf2310c2 0x3d4c0388097008a 0xa467184691952)) (q (w 0x12f410f40999a7a 0xdc42b805f0197 0x25dc30183ab0672 0x27b404a83510dee) (w 0x3d4c0388015012e 0x145467184691952 0x2640f783b7053a 0xa66548d3d0052))) (q (q (w 0x2564f6835112ed 0x6947918a490375 0x196403181fd03de 0xa469e8ca919c6) (w 0x16c0394099802a 0x6842a78e471e32 0x2c88a8a87092e 0x2cc40328b1d00de)) (q (w 0x241cd80db1d96 0x26400a802900e2 0x1bc5cd840c8053 0xce401b80df02a6) (w 0x1cc28a809480e7 0xedc14e8bc5016a 0x291c396802903de 0x264791885f10d2)))) (q (q (q (w 0x34f417e8ce300e2 0xc5c67140299952 0xa600a802900e2 0x4f2039c0f901ed) (w 0x7546d8836706ca 0x14440608e130b56 0x9041cd8463163a 0x541cd802500e6)) (q (w 0x3c6d7407388c6 0x21cc3e782070406 0xcfc1db80c71bca 0x154c0ad400f84fe) (w 0x2668048a62812b 0xa4046807304ed 0x14442a5809a80e7 0x141422281890996))) (q (q (w 0x16242c58bad029a 0x26e04b8b150f7e 0x26c3e7884704e5 0x9fc658837106de) (w 0x33c04b80b7001e 0xedc0af80c700ea 0x1ba007c0d1067e 0x3c3278c6b00ba)) (q (w 0x294231802502ca 0x5403980fd0a26 0xa405e808d019a 0xb047458c82801f) (w 0x20ac06880370672 0x144c05b80a50c46 0xe6c03880450132 0x1d404680cd002a)))))))) (q (q (q (q (q (w 0x1160148061018e 0x2a1433b856905c1 0x18406780b70c46 0x215c065854c80bb) (w 0x14bc02e86f70c06 0x29403880370672 0x2a2442287731076 0x2440b587710ede)) (q (w 0x3c022833f01fa 0x23403a80c702be 0xa405e8015012e 0x11ec06980ae801f) (w 0x754723841d1b66 0x940fe885b1bc2 0x24031865908c6 0x3c28980a500e2))) (q (q (w 0xde014808d002a 0x391c20e8ff50371 0x2a1c22f80fb022e 0x2c74037800b222a) (w 0x36c7658b3100ca 0x29403880090736 0x23400a800f0a26 0x1e02022c0370052)) (q (w 0x364105822102de 0x29842c58e7b0896 0x29945fa8845103e 0x15d442a87bd0ede) (w 0x103c329809480bb 0x19c433781410ae6 0x155c29140638c5a 0x1422d84390086)))) (q (q (q (w 0x18c5fd8b3d04ce 0x407402e85fd0bfe 0x1f343b98a650f7a 0x1dbc42a881f1026) (w 0xedc81f8bf50ee2 0x15d4022833f01fa 0x14bc289803700c2 0x3c2e38009016e)) (q (w 0x33406782a7017a 0xa400a8097011a 0x322c5b180a4800b 0x3c94023851307ee) (w 0x5400280710186 0x2312002c029011a 0x932007c19506fe 0x15dc0f78a910622))) (q (q (w 0x14119807d12ee 0x9400a8f531952 0xa669e851519c6 0x32a40148c891461) (w 0x141198d3d052a 0x118c11c8de08053 0x342c43040378cb2 0xa540388ce3006e)) (q (w 0x217c52381c70466 0x34f428a8ca91e46 0xa600280150052 0x37ac0f781a51901) (w 0x3eac4bb89f1172a 0x219c58c8ae10a2a 0x77406186a710c2 0xa40388ca9013e))))) (q (q (w 0x540028233038e 0x3aac559800e8053 0x1d400e80c6801f 0x2f414a881c803b) (w 0x14141dc403780c2 0x15c15c8f1705ca 0x200458c8581056a 0x31f2021c193162a)) (q (w 0x1cc403a841f09e2 0x6940d58035128e 0x211c0f081e9173a 0x9fc02187890f9e) (w 0x2f406882950326 0x1ba4094802508c6 0x29428b80cd019e 0x1ac0b70a26))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1053968765165699183),(1,7416460412427028340857),(2,16980115637),(3,37783101291038615171162116),(4,17114734827),(5,13825851550),(6,9372081028507381530688),(7,4169428067157797150765),(8,64473561576999749432685049346540142616),(9,1603450804214628357),(10,17047724224),(11,8781690621112802959528),(12,9408974513905484693694),(13,229254751510547),(14,13577857546541316497456),(15,1148556459149582519),(16,1787965339641208836),(17,1148550404520222776),(18,15503794345),(19,8892375605648637223070),(20,16980115577),(21,8486326532155280474265),(22,106115624263849),(23,14094177263506634514523),(25,76170960522688434034057307),(26,77077876478025065564905525),(27,15385620485451673329717),(28,11275534473),(29,13423018121),(30,628944270603494933041106288696),(31,36270652577777240387076114),(32,1139516820879220900),(35,100617462079641),(37,12215287865),(38,140204712976577),(39,1040432681274597535),(40,4888635188178932076872444992102553),(41,633898146602515014587224760473),(42,9445872508951871316149),(44,1135039613020078145),(45,131957033582760),(47,13691617436),(48,15436021862),(51,222656339492894),(52,10920747242002669969446),(53,563009333962121289),(54,222852783929093840212819329028),(55,162),(56,152),(58,15704457325),(59,69825901027375),(60,1765480880501809182),(61,10201530392),(63,1139543212648046712),(64,4612172461069321281586),(65,572017631990341658),(66,129205368488123),(67,12080578612),(68,210015244574799),(69,9408744810530662039702),(70,983124),(71,8376845639691417780627659213225988),(73,77078356133926473303515289),(75,90),(78,100063611625523),(79,1499305),(82,13422755912),(83,141304157569216),(85,105565331071033),(86,16912449656),(88,10470228117),(89,77078319213354046896644147),(91,16107110512),(93,2576175537015817565848619358429188),(94,12214796342),(95,855784546662342809),(99,15704457322),(102,12885884992),(103,983045),(104,11275272232),(106,9371981919625543614558),(110,1139543212715155637),(112,130857387499689),(115,139650057699387),(116,13577312604388663500847),(117,130857387499703),(118,12282306713),(121,4612194981814492160050),(122,92367500042293),(126,102266796179507),(130,105556941905961),(132,53175285961242823747539360430483111965),(134,9335137999112310694041),(135,2525823563514036645104052774012584434903471731319144800309),(137,1144016572014461048),(138,130857387352185),(140,7121298999747462734000),(141,103914654646424),(143,572019281995980850),(144,56221765798946217657122910),(145,869299194237984811),(146,1144052859925217400),(148,72544072477968890566484021),(149,115461787583977723173732462),(150,210015244001311),(152,38388006967741344731799556),(153,864790092891226173),(154,37480500743609352773345321),(155,115463853326510728799469599),(159,62266801000143201792032920),(162,927846539149631608),(163,15237582621967330820146),(165,5152207464524449711865793783029896),(168,13422755909),(171,56221692002962723429613588),(174,572023680512254008),(175,15704457315),(177,2080894),(179,900819989152931897),(180,9445881512852389896312),(182,563012083009773641),(184,12765628835850292469837),(185,100615448363032),(188,9408979020251944943736),(189,128451984121095870547787811),(191,567622228330333073152516207917840583983148),(193,9371810772940340797497),(195,37782326334113491792052244),(197,1076430138319405147),(199,1148557006959288501),(204,8671010159969147633827),(205,1035923583082487973),(206,106115422822484),(207,130303403532450),(209,34155954726157224149139503),(216,15704285268),(217,1072088416587109031195374403619),(219,3501617215090162736899945286100056214966951959),(223,855784546259771545),(224,1040444776372437175),(225,864783497633407033),(227,105565196853305),(230,1040435979876753583),(234,100067035119783),(235,59152937979755309627331732993871151108),(237,8892371085555194585254),(238,140204713058487),(239,140203907358903),(241,2256104348320290904778213977691630479967569563546630242308),(243,8892371085555798565017),(246,1040442027794686121),(247,1523770),(248,2064508),(249,6491123774564741352063424522420256),(250,3136257265096450080786),(251,1032549590962364972152597585924),(252,544964695325745172),(253,1373639670742876164),(254,130857387499686),(262,17780412352524943700879271995273265156),(264,927847638392750233),(270,905329640121639065),(277,8855473075662380572712),(279,69293758047160790948467845551450456068),(281,1474612),(285,421967250374600799583454968155656874508292),(286,113262651236539),(289,1080992561818959981),(293,2974053),(294,131957099700308),(297,1252017190694215701),(298,1720571878760570927),(299,1638520),(306,314470926191660846904869576757),(308,1040479),(310,10201530453),(311,17114734785),(314,7464206541842137946257864849063940),(315,13422755925),(316,945824577541238800366258470942),(320,1468216364308684869),(322,127004935389269),(324,100615582580776),(325,100613367332888),(327,1139543212648046773),(328,1085494516071202901),(329,140204713009345),(341,1058472918978584745),(344,129208120107174),(358,1058450378654703779),(368,856686849419560108615469981700),(383,9408897950512796147899),(384,1769956437951479812),(392,140204713058491),(395,1148528418180472985),(396,4686036005156035461182),(411,17046683768),(415,12483231802),(416,9335110968168697733273),(429,17046683769),(446,1148544911525994665),(456,9298240003517442941000),(464,15906611356),(465,106115020071065),(472,69122147965480291470022703284410793988),(473,1711436583985127484),(484,8523323608043005337753),(497,113262651236535),(500,1823999633479925764),(511,172882053677108573030316338972071471448105),(514,122608164495519),(523,1135035760232996921),(526,1663173),(527,213860246470686),(529,217708537167902),(531,215509513912350),(536,9445602261084432310432),(543,12064548968361020137538),(553,127244054709397895025958953),(558,1468216364308684866),(565,1769950939722170372),(567,208915598319661),(570,127007083389097),(578,1823994135250616324),(590,109964048670784),(595,229256563843149),(598,34155142983842989261160452),(605,216060678782980),(613,2804202359321729925138),(617,229256563482677),(619,68623626614880074489707731788935684100),(635,65139311478968345111514132868965605422),(646,100617462005913),(653,37783101322572608655572996),(666,1558297154224087069),(669,113945944534685603877838852),(670,13909408017268712341533),(671,213861655527428),(674,25502392397),(703,188186231035255650212670308356),(705,1747458785141817348),(741,208915598368813),(744,107598382906339412232339474),(747,382843905034723349),(768,307042983687591149205452980228),(806,1144016572147990591),(814,131407411994782),(830,567654465922341199449848743887566182514692),(845,127005875413145),(857,15704498285),(863,309519165960660268824035516457),(884,17114652855),(908,1080992561953177711),(909,208922913775708),(918,3547457),(928,106115422937241),(930,3416427),(931,1139532214109118621),(932,15532383704339938705427),(934,869297544567750809),(935,130869614444426742494085140),(941,208915598368797),(943,3252503),(946,3219739),(949,126941195970631135958483012),(951,28454961202),(957,3383643),(962,3252519),(965,3449129),(973,15532644931812305838116),(977,1024093),(978,3449141),(982,14094924830806597451855),(989,3416379),(991,3416411),(993,140754603040961),(995,4686036004055584063548),(997,139104127639708),(1005,508965585322131497),(1008,127558852616375),(1025,3449173),(1032,544968543952085028),(1036,3514721),(1037,1071985916615409820),(1040,208915598770267),(1053,3481963),(1062,15237857384426896064603),(1066,28253634610),(1068,1139516821147672730),(1069,9408897950511454011578),(1097,1878102211830980715),(1118,1040437629345521833),(1133,37782916629923850497703956),(1141,1720444884228071486),(1159,1720444882952609847),(1165,11437553315291949621286),(1169,132506923622601),(1220,115463853326546462927396895),(1301,864791195288543289),(1303,132506654941367),(1306,563016481458847800),(1315,3383607),(1317,11437553315291949621270),(1325,15503646887),(1328,59380205125682),(1330,3481959),(1333,544997684500004920),(1337,1630365194897940554),(1346,1630365194897940522),(1352,544994935116832809),(1363,1603343596932210761),(1367,3383679),(1372,3514709),(1378,210015244476478),(1381,1148524020402397338),(1387,3416445),(1391,20737441842),(1392,3481897),(1396,4685981960860928294960),(1397,1139515171880214682),(1400,1603350194404778020),(1404,25569468472),(1418,3416421),(1420,3416373),(1429,130857454854345),(1431,140754603008187),(1432,140754603065531),(1435,869297544769233046),(1436,1612358493171146790),(1438,196819964190790),(1441,1148524020133961878),(1447,572019282264440900),(1449,1148557007965921461),(1450,132506722296015),(1453,23892639749),(1457,122059683864726),(1469,1603407919570575428),(1472,1085495069048692899),(1476,563012082405703748),(1477,195720250826797),(1478,4612194985665668800585),(1479,1711436584052072501),(1484,11806208973589176557600),(1486,11806208971939909074975),(1490,13355951675504417628234),(1496,208915598770261),(1512,210563725279268),(1515,1720444882751332411),(1521,23958667314),(1523,1720444884228071518),(1529,210015244263455),(1530,27716763698),(1537,3449191),(1549,1603340847884443689),(1553,14093884491596361588791),(1560,1148524020133961881),(1561,563016480049299512),(1562,563016481123303480),(1578,1148557008100139191),(1579,1603343596931948585),(1582,3481969),(1583,106115154387097),(1594,3449189),(1596,4612194985665668808784),(1606,140754603040951),(1608,1153060608667033787),(1611,927847638392807577),(1616,13423345728),(1620,12885893184),(1635,1715923141249425434),(1649,1638521),(1651,210015244214303),(1652,210015244181535),(1655,208915598319645),(1658,855787295844081823),(1664,1693453527530406009),(1668,15435849812),(1673,572011035054530615),(1679,4685968444563615342645),(1694,12214804534),(1703,104465954168985),(1705,633901773527511777319536885920),(1710,1603340845535633449),(1715,92367097372725),(1719,14093884491596093153335),(1721,93090424349583742737989661),(1725,231454378844210),(1729,1603340846676647972),(1736,132507124949193),(1742,24092885042),(1776,1148548762635387030),(1789,210015244656719),(1795,869299194237984938),(1796,1139516821349032106),(1797,1148557006153932970),(1804,4612194985665333264454),(1805,1711436585126027349),(1807,195721459228708),(1808,11476992165),(1809,1139543211641413813),(1813,1720444884227645487),(1817,140203907670217),(1818,140754603040975),(1819,1153061708111470767),(1821,4686036004055382761527),(1827,16107839691),(1835,13355929156956256428111),(1838,563009333626634290),(1839,102266796671027),(1842,4686036005155968368732),(1845,4686035995259289739323),(1846,13356212885382383886434),(1850,581901339115189962309044076697),(1853,13578415989046484197455),(1855,1711496514147663997),(1871,208915598811227),(1872,1071985917487956135),(1873,1080961229026295973),(1879,1040435979809628329),(1893,140203773485214),(1895,1148547113099706558),(1896,8707921670213134147747),(1900,13134838447348187299893),(1904,76776087758510867172016166),(1911,1612347497383387183),(1921,138554573144173),(1930,1144016572014461049),(1931,11363577186163292930067),(1938,104465887043737),(1961,15704465514),(1968,9298240003516906070080),(1969,9372081028507381448758),(1971,1638552),(1979,13577366650333441122352),(1980,15436030054),(1988,77380661164111953510400169),(2001,69823694150352510267965598),(2002,106115422822521),(2005,98967321477157),(2007,24361320498),(2014,9372081028507381202968),(2023,572019282264277054),(2027,229254751510581),(2029,869299193969549478),(2036,563006583974764585),(2039,4685954936510895005737),(2040,1144052859925217364),(2043,16107118704),(2049,14020606465495427686492),(2052,1080995317913796767),(2064,138554573168797),(2078,10403119253),(2085,563012080190791721),(2093,1715941283123912759),(2180,231460084039801),(2185,563009333358190666),(2188,129758144356522),(2190,140203773485279),(2192,140201558532283),(2194,9445872508402115453085),(2206,38387564223372723652878391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475392 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8cc2ba8fd70179 0x7dc068404380c2 0x8cc58a804301da 0x23403880cd019e) (w 0x94c11d404380c2 0x1dac28384870146 0x160c3af8ab90896 0x108c4138c750602)) (q (w 0x75c2568427083e 0x1dec29240458a5e 0xec42e88439103e 0x19d409780b9167a) (w 0x2e742b982dd0ce6 0x14bc2ab81590782 0x20b440a87cf0f5e 0x44742884057852a))) (q (q (w 0xb7405a805d9bc2 0x19fc03a840908aa 0x18b473d8573167a 0x15c25680450aa6) (w 0x1ebc04b852f019e 0x68c423882d102a 0x35ca007c00f052a 0x12c14a800f15be)) (q (w 0x1842ba8233017a 0x694045805c801f 0x64c13f81e1003a 0x3b406180d1020a) (w 0x10c3c48847001e 0x8cc05b803500c2 0x29428b8071019a 0x2e62007c08d0a26)))) (q (q (q (w 0xdc10687cf0ad6 0x397c1db836d1c66 0x31c0af80bd067e 0x3c00481dd0622) (w 0x2342978513014a 0x25c01480cf019a 0x1600a80050466 0x3b62007cfaf0ba9)) (q (w 0x564f7898f033a 0x7600283351aa5 0x292c14e83cd036d 0x2a12014cd6f1236) (w 0x23ac31283b50246 0xde297884c806b 0x338a021cfa50009 0x15e02580458006))) (q (q (w 0x1a046ae84710021 0x8a42c1804903d2 0x204408587c1071a 0x26240c981f9083e) (w 0x1420186b7052a 0x2b8462e8861162a 0x2abc7158a4710ce 0x25dc4c786a710be)) (q (w 0x218458c8b150026 0x2abc6fd85150d4e 0xd3406486a710be 0x8f2008c0710086) (w 0x1f2c7108e072232 0x4e00283a30e9a 0x1c400980111a79 0x1c400280570086))))) (q (q (q (q (w 0x2c5428a80148023 0x1140028d0110c2 0x4403880050086 0x145432640119fee) (w 0x4e42f8aaf158a 0x1d943c2802903dd 0x38ac09b84270846 0x291c55787bb1bf6)) (q (w 0x764353886110be 0x12c3538e5f0026 0x39c0f740138022 0x11469e80110026) (w 0x467fb8071000a 0x263a009c4751ecd 0x12014c95d061e 0x4403881ef0e82))) (q (q (w 0x10c07680e68087 0x3822021c0710022 0x1972024c00507b6 0x6640cf404f809e) (w 0x3a8a02bce212232 0x15c1f1813f039a 0xf8c1e4405d863e 0x66c286405780ae)) (q (w 0x9747514047808e 0x143452d804680c7 0x1c40208ce3043a 0x4600280430022) (w 0xd6a021c3e30381 0x15c02e40118022 0x1340024057863e 0x78a032c01100bb)))) (q (q (q (w 0xa4c00240738366 0x2e2c777807280fb 0x26e44f6824d14d6 0x14747a98295002a) (w 0x2d6c03e8d3d0a2a 0x1efc3a28c5d14ca 0x21844338869162a 0x1411980970d4e)) (q (w 0x3fdc032804b0022 0x19637c8c8c802b 0x46c7c44073800a 0x199c0df82870862) (w 0x13ac02e80732012 0x315437c83e70dda 0x19400a405d800a 0x1c2032c0050022))) (q (q (w 0x1400880150126 0xccc3a3401580ca 0x14008801516a6 0x540c78b530a9a) (w 0x1c2032c0050022 0x63c2a6811d003a 0x1400886f916a6 0x232008c01500ca)) (q (w 0x25a00ec011050a 0xcdc0308295023e 0x2f400e8011016e 0x216200ec011010e) (w 0x347c041833f01c6 0x18ac00285550a5e 0x25c2ba8011016e 0x23400282ab00c2)))))) (q (q (q (q (q (w 0x4419b801d010e 0xc43c581e4803b 0x1074291847b101a 0x7542f384831c8e) (w 0xc623181fd034a 0xc432d823d0109 0x1554289852f014a 0x21c0688193012e)) (q (w 0x23400283950096 0x4419b801d0226 0x15d46ce8b388063 0xa540188061035e) (w 0x34419b80b7017a 0xc60088087003a 0x14089874104d9 0x13c07540658022))) (q (q (w 0x194046404f80de 0x7600e80110062 0x1d404382650179 0x7438c80c702be) (w 0x27c00880b7066e 0x2e94705810e8063 0x7fc40688390896 0x3c42a8bf514c2)) (q (w 0xa5403a808d0a5e 0x15f4043805d017a 0x1f0c0638623012e 0xc402680610df2) (w 0x3e00880b7000a 0x1c2018c01104ad 0x140078031043a 0xe5411e842e801f)))) (q (q (q (w 0x9b40464031800a 0x1761378004809b 0x95c029c0ed00a5 0x140078705021a) (w 0x4340298ce300e2 0x14007870500e2 0x141d28178801f 0x33d400540538022)) (q (w 0x141ca8031047a 0x315c1258a848017 0x7fc00e8719018e 0x2dc04381130092) (w 0x4419b800f01a2 0x15c02380708063 0x3c0028041074a 0x18c7ed40498062))) (q (q (w 0x2f4436c83b50232 0x12438c807502be 0xc41d28041030a 0x440078005066e) (w 0x38dc108804c8063 0x1be41f386ed09d6 0x132020c00518aa 0x1401880410126)) (q (w 0x2f8c60d40118022 0x232018c29700c2 0x3c06880310522 0xc6002807f00ea) (w 0xc419f87410099 0x21c0af8011000a 0xc6002801100fe 0x3c52020c57b0b15))))) (q (q (q (q (w 0x440ee8031001e 0xc43a080708063 0x32440024031800a 0x3743a383a08093) (w 0xc418f80051c46 0xf2008c0050022 0x1802018c35b0a2a 0x12a457080690216)) (q (w 0x4d40fc88671022 0x1a9c5488fab035e 0x34244f6829501ce 0x34f4459898f12ee) (w 0x1adc01885c70a2a 0x19b4008804b001e 0x217a018c01500ba 0x1a9c14a8a91028e))) (q (q (w 0x263c4bb89ef0362 0x145469e85551246 0x174018835b19c6 0x54008804b001e) (w 0x1a140054015812e 0x2e042d1804916aa 0x14382806f08c6 0xa543ed80b68017)) (q (w 0x482018c0c701a2 0x2c59582690c42 0xc47f780610b5e 0x4405e80c702be) (w 0x294043800f01a2 0x5419b808d0a26 0x2c03f801c8017 0x31a005c015000a)))) (q (q (q (w 0x1743e180b70fb6 0x344002800b0df2 0x4405e8295001e 0x152005c015010e) (w 0x56002828f0e0a 0x2c00ec04500e1 0x5ea018c0050022 0x3bc01f84cb034e)) (q (w 0x148c293849101e2 0x20340b8853505c2 0x21543b7863d0c76 0x155407e833f0242) (w 0x2c04b80150a5e 0x34400880bd019e 0x56018808d001e 0x112c3a28e6d02fd))) (q (q (w 0x2ba45a7888104f6 0xe94297855517ce 0x3c06880050016 0xc400a80b7011a) (w 0x162c1258034807b 0x4494058403597a2 0xb1c81e8aeb0836 0xd40c2874d0582)) (q (w 0x1b201ac005074a 0x2f446bd801b0312 0x13c427988831102 0xf3489e8c231f9e) (w 0xf401a80fd067e 0xcdc00a80b70e32 0x4405e80cf0016 0x31c03a800f01a2))))))) (q (q (q (q (q (q (w 0x14a00ac03102be 0x56005801500ba 0x1f2c2a68ed100dd 0x5403883410746) (w 0x9d200dc00b000a 0x1e42c1867904f6 0x3c407784bb0a7e 0x1efc62e85350a4e)) (q (w 0x344c4878881110a 0xcfc04b852f0aaa 0x2dc0bc83370036 0x2c1d2801500fe) (w 0x4405e80cf000a 0xc4046800f01a2 0x15240548186800b 0xa5c059400b8712))) (q (q (w 0x1d0405e400f800a 0x4614b8295067e 0x27bc13485330175 0x248c04b89771a7a) (w 0x27d44598025145e 0x1d044e54015800a 0x19f44c48bf3134a 0x11bc67781ef0112)) (q (w 0x134c5328aaf148e 0x2184433885f15ae 0x22cc00a89ed0d4e 0x56002807113ea) (w 0x27d400a802313ed 0x560028515131e 0x359c00dcc5f00e1 0x71c0258515131e)))) (q (q (q (w 0x397200acce3002a 0x1504491807502be 0xcfa018c005015a 0x1c400d874101ea) (w 0x15d47f483fe806b 0x16f41468050807b 0xd405e803d01a2 0x19b419b803100c2)) (q (w 0x1c40088403015a 0x1400a8087011a 0x54046827704de 0xc43f0809c8023) (w 0x23413b808d0b5e 0x4aa018c015010e 0x1840008c1b0512 0x16403a83370062))) (q (q (w 0x1ec4378aaf18ea 0x15045c788750a2e 0x3340568087011a 0x202018c005002a) (w 0x57c0188097001e 0x3e066805900ea 0x2b404680870022 0x21a008c005002a)) (q (w 0xcdc008804b006a 0x4402581df002a 0x2b4043808d001e 0x7c2007c005002a) (w 0x1e8c51a4011800a 0x14544fa800f13e2 0x3b46b34015800a 0x263c00a804b0052))))) (q (q (q (q (w 0x6543cd40158a2a 0x3c5c0fa4029870e 0x342018c1931aba 0x2a42298157117a) (w 0x2b42fd80870712 0x17ec5d84035800a 0x2cda01ec005015a 0x344089830b02e6)) (q (w 0x12602582ef010e 0x5446c182b30a0d 0x14e402481ed014a 0x200c63a80ad0bf6) (w 0x2dc025803d10ea 0x54043808d001e 0xa2a01ec097000a 0x21c0668105060e))) (q (q (w 0xf601e804b002a 0x31d40c980410061 0x11d406840318f4a 0x144c05280350062) (w 0x150435c88750052 0x3c05b85fb011a 0x1400a80ad010e 0x10601280d0806b)) (q (w 0x144c05280290062 0x17ec2a086b910ea 0x2b405e82950016 0x2dc0438035000a) (w 0x2e00a808d001e 0x2c066904b0081 0x23428980a5010e 0x54056800f016e)))) (q (q (q (w 0xa601e800b800a 0x25c1be804f0065 0xbbc02581290052 0x21c28980a50016) (w 0x5400780b7011a 0xf84016400b800a 0x2f414a80808053 0x1d3a018c005015a)) (q (w 0x174401f815501ca 0x3a446d829b1cf6 0xc401480cd0266 0x6342eb80d102ae) (w 0x300c62e8af11836 0x21d443b887b18ea 0x21c5c486b9088a 0x14e403085750bf6))) (q (q (w 0x14056808d012e 0x27c0684029816e 0x1ae443a8c751836 0x25c29c80610bf6) (w 0x12c00280ad011a 0x2dc00581250052 0x140078015010e 0x1aec116858a8017)) (q (w 0x424619400f8c0e 0x8bc03383850f3e 0x562ba87ad04aa 0xf1c29e81fb03e5) (w 0x21a43968015025a 0x15d458a8ad7001e 0x299412a8861094e 0x1a9c42f8aaf10ce)))))) (q (q (q (q (q (w 0x560028982801f 0x29a014c00513e9 0x144eb4031800a 0xd60028f028067) (w 0x3fc201ec0050249 0x147b1403f800a 0x1260028ee08083 0xe4200cc0050031)) (q (w 0x147b0404b800a 0x1460028fbc809b 0x4082029c005082d 0x140064055800a) (w 0x7e002801e801b 0x62002c00500b1 0x38d45989121223a 0x1d6c673822e8033))) (q (q (w 0xf9c016405795ae 0x14e466386b8805b 0x4e076801280b3 0x2a02ec0310031) (w 0x299402b4063854e 0x172c42f8aaf10ce 0x3de4353886115ae 0x1a9c4308b1516b6)) (q (w 0x145401f405783de 0x15e02b835a807f 0x15c014c5150051 0x26fa011c02300af) (w 0xa2032c00b1126 0xc5c00540238046 0x1b6299900280d3 0x338c00580690005)))) (q (q (q (w 0x1a9c4308ad700da 0x440118057012e 0x2be4036402380e2 0x79c0384057812e) (w 0x1b60058023003a 0xd6c6548bd703dd 0x39fc4378aaf012e 0x38cc03680231246)) (q (w 0xc840ed406d8046 0x8a039c00b038a 0x14ec4f84023809e 0x14e403288b313ee) (w 0x25c3538c3510c2 0xc19a80230d66 0x8e038800b00da 0x1c2027c06900e1))) (q (q (w 0x2c011804f0006 0x2a011c06d00ae 0x8c67140578746 0x52c03740238052) (w 0x2c19080ed0076 0xdac02987c68077 0x13ac16085511d42 0x2d8c1ad83b509c6)) (q (w 0x3c940618c97008e 0x338c01182ef0a1a 0x6c03880538016 0x19400e800a80cb) (w 0x39ac65440658022 0x8c0c1853303de 0x1b6032809f012e 0x5601983130029))))) (q (q (q (q (w 0x194011809f00da 0x1b618989768067 0x1be4bd8313139d 0x8a03cc1671941) (w 0x194019807d8156 0x10c32881148067 0x10e019802305de 0x70a032c0730075)) (q (w 0xcc01180650d36 0x74019c00b0086 0xce019807d0016 0x8740b1851d0095) (w 0x142021c00b0066 0x4c02180330a42 0x122009c00b003a 0x13ac75080eb00a6))) (q (q (w 0x6945b1855109c6 0xc28680c3192e 0x1c4671800b0026 0x3417e80408027) (w 0x8c009809f0066 0x27c0128078801b 0x3600680230026 0x5402683130455)) (q (w 0x7603689ca802b 0x70c019869b0029 0x4c0068a2b0306 0x30c4006c00b0046) (w 0x1c400580450016 0x5604f807d0027 0x1a424e831312e9 0x54515801d0a32)))) (q (q (q (w 0x1c4009800d0046 0x343a08002801b 0x27b2001cce30016 0x269417e800f004a) (w 0xc0ec89cb1166 0x27c1ad866d0a2a 0x2fa007c02919c6 0x1ba009c02707de)) (q (w 0x3d4c18c8c350c6a 0x353c73a83b50d66 0x2c1918003001a 0x16bc00940158a66) (w 0x4e005800d002a 0x1a9c42f8aaf005d 0x25c00980031456 0xa4671835b001e))) (q (q (w 0x20848848874801f 0x25c00ac6b30027 0x24001800d003e 0x2a007c029001e) (w 0xb04005401d871e 0x9e18f800a8047 0x2a017cb430015 0x3abc00540338a1a)) (q (w 0x10e031857e8083 0x2a022cacb0015 0xac0054049992e 0x12e703800a8057) (w 0xfa005c0470015 0x7c00a403f801e 0x3404b803f0032 0x56001800f0062)))))))) (q (q (q (q (q (q (w 0xfe00a8a5b0065 0x57431080170bc1 0x58c67180251456 0x342f480350032) (w 0x54001800f0062 0xc0098097007e 0xe0148097007e 0x12a006c00900b9)) (q (w 0x1c2007c3dd042a 0x4e06780038006 0x399200ac00304ad 0x4419b80c70002) (w 0x15c40d40018006 0xac32580230302 0x9c01980490016 0x406a801b00e2))) (q (q (w 0x25c29983370aaa 0x9e2005c0030022 0x2f403b888119d2 0x15cc29387410f7e) (w 0x10c083810300e2 0x2ec42a283b30c0e 0x144c01b886f1026 0x2c1a6801d011a)) (q (w 0x18433685330aaa 0xc04b8403066e 0x2005c0110026 0x25c2998555000a) (w 0xc00580cd066e 0x1613780018022 0x234035804f0149 0x4004807500c2)))) (q (q (q (w 0x1682005c0030022 0x13dc22e8639036a 0x5c4248846b0fca 0x1dec43a8c032226) (w 0x395c43c881910de 0x14cc35c88771076 0x15f404082a1053e 0x2dea00bc0110026)) (q (w 0x155c70f8eef011e 0x21bc066866d002e 0x395c43a8c0318ea 0x14cc35c88771076) (w 0x2340358097018e 0x2403a8061000a 0x4c00580bd0002 0x292000c0030022))) (q (q (w 0x23400085131246 0xcda002c00300ea 0x2947198d910316 0x25c04680010a26) (w 0x600280030022 0x160008003016d 0x2600080030079 0x11f4052400b805a)) (q (w 0x3b2c379850f0a3e 0x30c062807b0072 0x10f4005805b0006 0xbc03085751712) (w 0x2404b853307ce 0x1400080030022 0x25c003808c8017 0x440028003017a))))) (q (q (q (q (w 0xc030800b0026 0x21bc2ab84d68017 0x23429c88210a36 0x90c04b801f067e) (w 0x440028013018e 0x10fa00bc0030002 0x13c42798281086a 0x1c63c8e191712)) (q (w 0x4c00880050a66 0x11a400b80bd000f 0x15f41218009012e 0x18400580c70c46) (w 0x1400080030022 0x245c680a48013 0x31c3118243012e 0xc00080610016))) (q (q (w 0xf2004c011000a 0x2e0008003009e 0xc40b68c8d018d 0x29401e800900c2) (w 0x4400280030016 0x3f4079400b8002 0x240668061067e 0xc00880050016)) (q (w 0x5c004800c802f 0x260018001007a 0x2c05e816d000d 0x188c04b85750bf6) (w 0xc008800500c2 0x1e0018009018e 0x2600285fb0021 0x1c00181450081)))) (q (q (q (w 0xec15580068017 0x3a7a00bc00708ea 0x2f4002801120b6 0xcfc04b8337002e) (w 0xac400540178006 0xda005c007038a 0x2470d886f003a 0x38ec06640198022)) (q (w 0x5c00580bd0032 0xcdc04b8009011a 0x382005c0110006 0x9dc003800b0cb2) (w 0x4c2005c003011a 0x4c008808d0aaa 0xcdc04b8003000a 0x1ba400340178006))) (q (q (w 0x8fc20d80228033 0x154402f881b1d9e 0x17848898055096a 0x7f442d81d50906) (w 0x3340b4865908c6 0x34400c80bd0d7e 0x25c299833f0016 0x1c00180170bf6)) (q (w 0x5400280110002 0x10141668fa2802b 0x7400783e105fe 0x1c00a80170016) (w 0x5c00a8019001a 0x2c00180c68017 0x1c07580fc801b 0x154402c400f8006)))))) (q (q (q (w 0x1141f080e30de6 0x5c04b80090022 0x18840078b2f0062 0x57c0408aa7014a) (w 0x14e438d887518ea 0xc0048005011a 0x2c0008017000e 0x604b8011001a)) (q (w 0x1404b85570a35 0x135c00680110026 0x40af886f067e 0xc04685390e36) (w 0x25c004800d0026 0x1d22003c00b0022 0x121405c80e50142 0x1e54010806707d2))) (q (q (w 0x7c10480bd0f2e 0x1c0b7848f069a 0x2a145398247044e 0x317441d8e1f1eee) (w 0x21dc251844518ea 0x1c6c63c8b8910ea 0x40af808d0a72 0x5c0018013012e)) (w 0x44002800d0016 0x12 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  intro h44 h48 h50 h52 h58 h59 h61 h64 h105 h107 h112 h114 h122 h123 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2475392 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1009,(R Z4138 u109 109),Z1009,Z1009⟩,Z1586,Z2767⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3882,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1184,(R Z1851 u108 108),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3969,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1384,(R Z2061 u112 112),Z3301⟩,⟨⟨(R u65 Z830 65),Z4045,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1493,(R u57 Z2505 57),Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3776,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u6 Z1063 6),Z4167,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1626,Z2806⟩,⟨⟨Z428,Z3908,Z428,Z428⟩,(R u57 Z1232 57),(R u6 Z1915 6),(R u57 Z2927 57)⟩,⟨⟨(R u70 Z677 70),Z3985,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1403,(R u48 (R u44 Z2242 44) 48),Z3327⟩,⟨⟨(R Z896 u114 114),Z4064,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1518,(R Z2620 u59 59),Z3563⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3824,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1103 70),(R u50 Z1696 50),Z2824⟩,⟨⟨(R u107 Z507 107),Z3930,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R Z1317 u89 89) u122 122),(R u70 Z1951 70),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z720 71),Z4007,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1419,(R u48 Z2341 48),Z3380⟩,⟨⟨Z929,Z4086,Z929,Z929⟩,Z1540,(R Z2695 u114 114),Z3598⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3859,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1146 71),Z1778,Z2847⟩,⟨⟨(R Z579 u108 108),Z3947,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1347 u59 59),(R u71 Z1997 71),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z760,Z4026,Z760,Z760⟩,(R (R Z1476 u89 89) u125 125),(R u107 Z2425 107),Z3427⟩,⟨⟨(R Z973 u52 52),Z4108,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1564,(R (R Z2748 u113 113) u125 125),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1025 u5 5),Z4155,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1595,Z2777⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3886,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1198,Z1858,Z2894⟩,⟨⟨(R u6 Z648 6),Z3973,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1388,(R u107 (R u105 Z2207 105) 107),(R Z3311 u112 112)⟩,⟨⟨(R u50 Z849 50),Z4049,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1500,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3509⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3783,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1071 6),Z1634,Z2810⟩,⟨⟨Z440,Z3912,Z440,Z440⟩,Z1272,(R u6 Z1924 6),Z3096⟩,⟨⟨(R u7 Z691 7),Z3989,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1407,(R (R Z2301 u41 41) u61 61),Z3335⟩,⟨⟨Z902,Z4071,Z902,Z902⟩,Z1523,(R Z2645 u123 123),Z3569⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3828,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1116 7),(R u50 Z1707 50),Z2834⟩,⟨⟨Z527,Z3934,Z527,Z527⟩,(R Z1321 u122 122),(R u7 Z1967 7),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4011,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1426,Z2348,Z3386⟩,⟨⟨Z937,Z4090,Z937,Z937⟩,Z1545,Z2701,Z3612⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3864,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1153 71),Z1799,Z2856⟩,⟨⟨Z587,Z3951,Z587,Z587⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2003 71),Z3257⟩,⟨⟨(R Z789 u112 112),Z4030,(R Z789 u112 112),(R Z789 u112 112)⟩,(R (R Z1480 u89 89) u125 125),(R u48 (R u44 Z2440 44) 48),Z3446⟩,⟨⟨(R Z977 u52 52),Z4112,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1569,Z2753,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3756,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1041,Z4159,Z1041,Z1041⟩,(R Z1612 u64 64),Z2787⟩,⟨⟨(R u1 Z373 1),Z3898,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1212,Z1869,Z2900⟩,⟨⟨(R u70 Z661 70),Z3977,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1392,(R (R (R u107 Z2221 107) u108 108) u123 123),(R Z3316 u112 112)⟩,⟨⟨(R u50 Z858 50),(R Z4054 u109 109),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1509,Z2594,Z3517⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,(R u70 Z1086 70),Z1638,Z2814⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3916,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,Z1280,(R u70 Z1938 70),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z700 7),(R Z3993 u106 106),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1411,(R u48 Z2331 48),Z3351⟩,⟨⟨Z911,Z4075,Z911,Z911⟩,Z1531,Z2680,Z3575⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3833,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1124 7),(R (R (R Z1744 u97 97) u106 106) u114 114),Z2838⟩,⟨⟨Z555,Z3938,Z555,Z555⟩,Z1330,(R u7 Z1974 7),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z735,Z4015,Z735,Z735⟩,Z1434,Z2382,Z3405⟩,⟨⟨Z947,Z4097,Z947,Z947⟩,Z1550,Z2716,Z3616⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3874,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1163,Z1812,Z2863⟩,⟨⟨Z599,Z3955,Z599,Z599⟩,Z1376,(R u48 Z2019 48),(R Z3262 u123 123)⟩,⟨⟨(R u1 Z800 1),Z4034,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1484,(R u48 (R u44 Z2453 44) 48),Z3458⟩,⟨⟨Z987,(R Z4119 u106 106),Z987,Z987⟩,Z1573,(R u50 Z2758 50),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3762,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1051 u69 69),Z4163,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1617,(R Z2800 u114 114)⟩,⟨⟨(R u1 Z385 1),Z3904,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1225 57),(R (R (R Z1900 u69 69) u97 97) u109 109),Z2908⟩,⟨⟨(R u70 Z670 70),Z3981,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1398,(R u44 Z2237 44),Z3320⟩,⟨⟨Z873,Z4060,Z873,Z873⟩,Z1513,(R (R Z2616 u52 52) u59 59),Z3545⟩⟩,⟨⟨⟨Z188,Z3805,Z188,Z188⟩,(R u70 Z1095 70),(R u1 Z1653 1),Z2819⟩,⟨⟨Z486,(R Z3922 u109 109),Z486,Z486⟩,(R Z1293 u58 58),(R u70 Z1946 70),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4003,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1415,Z2335,Z3373⟩,⟨⟨Z924,(R Z4079 u106 106),Z924,Z924⟩,Z1536,Z2690,Z3589⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3840,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1130 7),Z1752,Z2843⟩,⟨⟨(R Z575 u108 108),Z3943,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1343,(R u71 Z1988 71),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u48 Z749 48),Z4019,(R u48 Z749 48),(R u48 Z749 48)⟩,(R Z1452 u61 61),(R u48 Z2390 48),Z3415⟩,⟨⟨Z951,Z4101,Z951,Z951⟩,Z1558,(R Z2726 u61 61),Z3632⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3878,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1174,(R Z1846 u108 108),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z609,(R Z3961 u109 109),Z609,Z609⟩,Z1380,Z2038,Z3294⟩,⟨⟨(R u1 Z811 1),(R Z4039 u109 109),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1488,(R u57 (R u50 Z2496 50) 57),Z3483⟩,⟨⟨Z1001,(R Z4134 u109 109),Z1001,Z1001⟩,Z1579,Z2762,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1013,(R Z4139 u109 109),Z1013,Z1013⟩,Z1587,Z2768⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3883,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1186,Z1852,Z2886⟩,⟨⟨(R u6 Z641 6),Z3970,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1385,(R u44 Z2128 44),Z3303⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4046,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1494,(R u57 Z2506 57),Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3778,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1065 6),Z1627,Z2807⟩,⟨⟨Z431,Z3909,Z431,Z431⟩,(R u57 Z1234 57),(R u6 Z1918 6),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z679 70),Z3986,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1404,(R (R Z2297 u41 41) u61 61),Z3328⟩,⟨⟨(R Z897 u114 114),Z4065,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1519,(R (R Z2641 u113 113) u123 123),Z3564⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3825,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1105,(R u50 Z1699 50),Z2829⟩,⟨⟨(R u107 Z510 107),Z3931,(R u107 Z510 107),(R u107 Z510 107)⟩,(R (R Z1318 u89 89) u122 122),Z1958,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z721 71),Z4008,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1420,(R u48 Z2342 48),Z3382⟩,⟨⟨Z931,Z4087,Z931,Z931⟩,Z1541,(R Z2696 u114 114),Z3602⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3860,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1148 71),(R u107 Z1780 107),Z2849⟩,⟨⟨Z580,Z3948,Z580,Z580⟩,Z1365,(R u71 Z1999 71),Z3245⟩,⟨⟨Z771,Z4027,Z771,Z771⟩,(R (R Z1477 u89 89) u125 125),(R u107 Z2427 107),Z3434⟩,⟨⟨(R Z974 u52 52),Z4109,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1565,(R Z2750 u125 125),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1027 u5 5),Z4156,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1609 u64 64),Z2781⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3895,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1200,Z1860,Z2896⟩,⟨⟨(R u6 Z650 6),Z3974,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,(R u107 (R u105 Z2209 105) 107),(R Z3313 u112 112)⟩,⟨⟨(R u50 Z852 50),Z4050,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1502,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3784,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1073 6),Z1635,Z2811⟩,⟨⟨Z442,Z3913,Z442,Z442⟩,Z1274,(R u6 Z1925 6),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z694 7),Z3990,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1408,(R (R Z2302 u41 41) u61 61),Z3337⟩,⟨⟨Z903,Z4072,Z903,Z903⟩,Z1525,(R (R Z2646 u113 113) u123 123),Z3570⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3829,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1118 7),(R u50 Z1710 50),Z2835⟩,⟨⟨(R u44 Z534 44),Z3935,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1322,(R u7 Z1968 7),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4012,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1427,(R (R (R Z2376 u106 106) u109 109) u112 112),Z3388⟩,⟨⟨Z939,(R Z4091 u106 106),Z939,Z939⟩,Z1546,Z2706,Z3613⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3866,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1155 71),Z1800,Z2857⟩,⟨⟨Z590,Z3952,Z590,Z590⟩,(R Z1373 u123 123),(R u71 Z2004 71),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z792,Z4031,Z792,Z792⟩,Z1481,(R u48 (R u44 Z2442 44) 48),Z3451⟩,⟨⟨Z979,(R (R Z4114 u106 106) u109 109),Z979,Z979⟩,Z1570,(R u50 Z2754 50),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3758,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1043,Z4160,Z1043,Z1043⟩,(R Z1613 u64 64),Z2788⟩,⟨⟨(R u1 Z376 1),Z3900,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1213,(R Z1874 u5 5),Z2903⟩,⟨⟨(R u70 Z664 70),Z3978,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1393,(R u48 (R u44 Z2234 44) 48),Z3317⟩,⟨⟨(R u50 Z860 50),Z4057,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1510,Z2607,Z3519⟩⟩,⟨⟨⟨Z161,Z3792,Z161,Z161⟩,(R u70 Z1089 70),Z1639,Z2815⟩,⟨⟨(R (R Z472 u73 73) u106 106),(R Z3917 u106 106),(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,Z1283,(R u70 Z1940 70),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u7 Z701 7),(R Z3994 u106 106),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1412,(R u48 Z2332 48),Z3352⟩,⟨⟨Z913,Z4076,Z913,Z913⟩,Z1533,Z2681,Z3577⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3835,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1126 7),(R (R Z1745 u106 106) u114 114),Z2839⟩,⟨⟨Z561,Z3939,Z561,Z561⟩,Z1333,(R u7 Z1976 7),Z3211⟩,⟨⟨Z739,Z4016,Z739,Z739⟩,Z1440,(R u48 Z2384 48),Z3410⟩,⟨⟨Z948,Z4098,Z948,Z948⟩,Z1552,(R Z2721 u61 61),Z3617⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3875,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1168,Z1828,Z2869⟩,⟨⟨(R Z601 u5 5),Z3956,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1377,(R u48 Z2025 48),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z804 1),Z4035,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,(R (R u48 Z2459 48) u64 64),Z3465⟩,⟨⟨Z998,(R Z4120 u106 106),Z998,Z998⟩,Z1575,(R u50 Z2759 50),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3763,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1053 u69 69),Z4164,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1620,(R Z2801 u114 114)⟩,⟨⟨(R Z391 u41 41),Z3905,(R Z391 u41 41),(R Z391 u41 41)⟩,(R u57 Z1226 57),Z1905,Z2909⟩,⟨⟨(R u70 Z673 70),Z3982,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1399,(R u44 Z2238 44),Z3321⟩,⟨⟨Z876,Z4061,Z876,Z876⟩,Z1514,(R Z2617 u52 52),Z3546⟩⟩,⟨⟨⟨Z189,Z3806,Z189,Z189⟩,(R u70 Z1099 70),(R u1 Z1659 1),Z2820⟩,⟨⟨(R Z496 u43 43),Z3927,(R Z496 u43 43),(R Z496 u43 43)⟩,(R Z1294 u58 58),(R u70 Z1947 70),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z709,Z4004,Z709,Z709⟩,Z1416,Z2337,Z3375⟩,⟨⟨Z925,(R Z4081 u109 109),Z925,Z925⟩,Z1537,Z2691,Z3591⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3841,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1139 71),Z1758,Z2844⟩,⟨⟨(R Z576 u108 108),Z3944,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1344 u59 59),(R u71 Z1991 71),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z751,Z4020,Z751,Z751⟩,(R Z1453 u61 61),(R u48 Z2392 48),Z3422⟩,⟨⟨Z952,(R Z4102 u106 106),Z952,Z952⟩,Z1561,Z2729,Z3633⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3879,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1176,(R Z1847 u108 108),(R Z2882 u52 52)⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R Z3962 u109 109),(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,Z1381,Z2043,Z3295⟩,⟨⟨Z814,Z4042,Z814,Z814⟩,Z1490,(R u57 (R u50 Z2497 50) 57),Z3486⟩,⟨⟨Z1002,(R Z4135 u109 109),Z1002,Z1002⟩,Z1581,(R u50 Z2764 50),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1019,Z4153,Z1019,Z1019⟩,Z1589,(R u50 Z2770 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3884,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1187,Z1854,Z2889⟩,⟨⟨(R u6 Z642 6),Z3971,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1386,(R u44 Z2132 44),Z3305⟩,⟨⟨Z845,Z4047,Z845,Z845⟩,Z1497,(R u50 Z2551 50),Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3780,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1067 6),Z1629,Z2808⟩,⟨⟨Z433,Z3910,Z433,Z433⟩,(R u57 Z1235 57),(R u6 Z1920 6),Z3052⟩,⟨⟨Z686,Z3987,Z686,Z686⟩,Z1405,(R Z2298 u41 41),Z3331⟩,⟨⟨Z898,(R Z4066 u106 106),Z898,Z898⟩,Z1520,(R (R Z2642 u113 113) u123 123),Z3566⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3826,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1110,(R u50 Z1701 50),Z2830⟩,⟨⟨(R u107 Z519 107),Z3932,(R u107 Z519 107),(R u107 Z519 107)⟩,(R (R Z1319 u89 89) u122 122),(R u7 Z1962 7),Z3198⟩,⟨⟨(R u71 Z723 71),Z4009,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1421,(R u48 Z2343 48),Z3384⟩,⟨⟨Z933,Z4088,Z933,Z933⟩,Z1543,(R Z2697 u114 114),Z3603⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3861,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1150 71),(R u107 Z1789 107),Z2850⟩,⟨⟨Z584,Z3949,Z584,Z584⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z2000 71),Z3246⟩,⟨⟨Z777,Z4028,Z777,Z777⟩,(R Z1478 u125 125),(R (R Z2432 u109 109) u112 112),Z3443⟩,⟨⟨(R Z975 u52 52),Z4110,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1566,(R (R Z2751 u113 113) u125 125),Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3737,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z1035,Z4157,Z1035,Z1035⟩,(R Z1610 u64 64),Z2782⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3896,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1207,Z1864,Z2897⟩,⟨⟨(R u6 Z653 6),Z3975,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,(R u107 (R u105 Z2211 105) 107),(R Z3314 u112 112)⟩,⟨⟨(R u50 Z854 50),Z4051,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1505,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3786,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1074 6),Z1636,Z2812⟩,⟨⟨Z443,Z3914,Z443,Z443⟩,Z1275,Z1926,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3991,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1409,Z2329,Z3339⟩,⟨⟨Z905,Z4073,Z905,Z905⟩,Z1526,Z2678,Z3572⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3830,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1120 7),Z1715,Z2836⟩,⟨⟨Z548,Z3936,Z548,Z548⟩,Z1327,(R u7 Z1971 7),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4013,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1428,(R (R (R Z2377 u106 106) u109 109) u112 112),Z3390⟩,⟨⟨Z942,(R Z4093 u109 109),Z942,Z942⟩,Z1547,Z2712,Z3614⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3868,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1156 71),Z1803,Z2859⟩,⟨⟨Z593,Z3953,Z593,Z593⟩,(R (R Z1374 u89 89) u123 123),Z2005,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u1 Z795 1),Z4032,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1482,(R u48 Z2444 48),Z3452⟩,⟨⟨Z982,(R Z4117 u106 106),Z982,Z982⟩,Z1571,Z2755,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3759,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1045,Z4161,Z1045,Z1045⟩,Z1614,Z2793⟩,⟨⟨(R u1 Z379 1),Z3902,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1220 57),(R Z1875 u5 5),Z2906⟩,⟨⟨(R u70 Z667 70),Z3979,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1394,(R u48 (R u44 Z2235 44) 48),Z3318⟩,⟨⟨(R u50 Z863 50),Z4058,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1511,Z2613,Z3521⟩⟩,⟨⟨⟨Z163,Z3801,Z163,Z163⟩,(R u70 Z1091 70),(R u1 Z1644 1),Z2817⟩,⟨⟨Z474,(R Z3918 u106 106),Z474,Z474⟩,(R Z1291 u58 58),(R u70 Z1941 70),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u7 Z703 7),(R Z3997 u109 109),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1413,(R u48 Z2333 48),Z3353⟩,⟨⟨Z916,Z4077,Z916,Z916⟩,Z1534,Z2682,Z3579⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3837,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1127 7),Z1746,Z2840⟩,⟨⟨Z564,Z3940,Z564,Z564⟩,Z1336,(R u7 Z1977 7),Z3231⟩,⟨⟨Z742,Z4017,Z742,Z742⟩,(R Z1450 u61 61),(R u48 Z2385 48),Z3412⟩,⟨⟨Z949,Z4099,Z949,Z949⟩,Z1553,(R Z2722 u61 61),Z3619⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3876,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1170,Z1835,Z2875⟩,⟨⟨(R Z602 u5 5),(R Z3957 u106 106),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1378,(R u48 Z2028 48),Z3291⟩,⟨⟨(R u1 Z806 1),Z4036,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1486,(R u57 (R u50 Z2490 50) 57),Z3470⟩,⟨⟨Z999,(R Z4121 u106 106),Z999,Z999⟩,Z1576,(R u50 Z2760 50),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3764,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1054 u69 69),Z4165,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1622,(R Z2802 u114 114)⟩,⟨⟨Z421,Z3906,Z421,Z421⟩,(R u57 Z1229 57),(R u6 Z1909 6),Z2910⟩,⟨⟨(R u70 Z674 70),Z3983,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1400,(R u48 (R u44 Z2240 44) 48),Z3323⟩,⟨⟨Z882,Z4062,Z882,Z882⟩,Z1516,(R (R Z2618 u52 52) u59 59),Z3547⟩⟩,⟨⟨⟨Z190,Z3817,Z190,Z190⟩,(R u70 Z1100 70),Z1693,Z2821⟩,⟨⟨(R Z498 u43 43),Z3928,(R Z498 u43 43),(R Z498 u43 43)⟩,(R Z1295 u58 58),(R u70 Z1949 70),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4005,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1417,Z2339,Z3376⟩,⟨⟨Z926,Z4084,Z926,Z926⟩,Z1538,Z2692,Z3593⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3854,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1142 71),(R Z1768 u43 43),Z2845⟩,⟨⟨(R Z577 u108 108),Z3945,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1345 u59 59),(R u71 Z1993 71),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u48 Z755 48),(R Z4021 u106 106),(R u48 Z755 48),(R u48 Z755 48)⟩,(R Z1454 u61 61),Z2396,Z3424⟩,⟨⟨Z953,(R Z4104 u109 109),Z953,Z953⟩,Z1562,Z2736,Z3635⟩⟩,⟨⟨⟨Z315,Z3880,Z315,Z315⟩,Z1178,(R Z1849 u108 108),(R Z2883 u64 64)⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),Z3967,(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,Z1382,Z2049,Z3297⟩,⟨⟨(R u65 Z821 65),Z4043,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R u57 Z2499 57),Z3488⟩,⟨⟨Z1003,(R Z4136 u109 109),Z1003,Z1003⟩,Z1584,(R u50 Z2765 50),Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3713,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1022,Z4154,Z1022,Z1022⟩,Z1592,(R u50 Z2771 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3885,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1194,Z1857,Z2890⟩,⟨⟨(R u6 Z647 6),Z3972,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1387,(R (R Z2142 u41 41) u58 58),Z3308⟩,⟨⟨Z847,Z4048,Z847,Z847⟩,Z1499,(R u50 Z2560 50),Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3782,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1069 6),Z1633,Z2809⟩,⟨⟨Z437,Z3911,Z437,Z437⟩,Z1269,(R u6 Z1923 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3988,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1406,(R (R Z2299 u41 41) u61 61),Z3333⟩,⟨⟨Z900,(R Z4068 u109 109),Z900,Z900⟩,Z1522,(R (R Z2644 u113 113) u123 123),Z3568⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3827,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1113 7),(R u50 Z1705 50),Z2833⟩,⟨⟨(R Z521 u73 73),Z3933,(R Z521 u73 73),(R Z521 u73 73)⟩,(R (R Z1320 u89 89) u122 122),(R u7 Z1965 7),Z3204⟩,⟨⟨(R u71 Z726 71),Z4010,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1422,(R u48 Z2345 48),Z3385⟩,⟨⟨Z935,Z4089,Z935,Z935⟩,Z1544,Z2700,Z3610⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3862,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1152 71),(R Z1795 u97 97),Z2855⟩,⟨⟨Z586,Z3950,Z586,Z586⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z2002 71),Z3247⟩,⟨⟨(R Z787 u112 112),Z4029,(R Z787 u112 112),(R Z787 u112 112)⟩,(R (R Z1479 u89 89) u125 125),(R u48 Z2437 48),Z3445⟩,⟨⟨(R Z976 u52 52),Z4111,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1567,(R (R Z2752 u113 113) u125 125),Z3645⟩⟩⟩,⟨⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z1039,Z4158,Z1039,Z1039⟩,(R Z1611 u64 64),Z2783⟩,⟨⟨(R u1 Z370 1),Z3897,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1210,Z1866,Z2899⟩,⟨⟨Z656,Z3976,Z656,Z656⟩,Z1391,(R u107 Z2214 107),(R Z3315 u112 112)⟩,⟨⟨Z856,(R Z4052 u106 106),Z856,Z856⟩,Z1508,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3787,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1077 6),Z1637,Z2813⟩,⟨⟨Z459,Z3915,Z459,Z459⟩,Z1277,(R u70 Z1935 70),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3992,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1410,(R u48 Z2330 48),Z3341⟩,⟨⟨Z907,Z4074,Z907,Z907⟩,Z1528,Z2679,Z3574⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3832,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1122 7),(R (R (R Z1743 u97 97) u106 106) u114 114),Z2837⟩,⟨⟨Z554,Z3937,Z554,Z554⟩,Z1328,(R u7 Z1973 7),(R Z3208 u125 125)⟩,⟨⟨(R u71 Z732 71),Z4014,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1431,(R (R (R Z2378 u106 106) u109 109) u112 112),Z3403⟩,⟨⟨Z945,Z4096,Z945,Z945⟩,Z1549,Z2713,Z3615⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3873,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1158,(R u44 Z1804 44),Z2862⟩,⟨⟨Z596,Z3954,Z596,Z596⟩,Z1375,Z2011,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4033,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1483,(R u48 (R u44 Z2446 44) 48),Z3456⟩,⟨⟨Z985,(R Z4118 u106 106),Z985,Z985⟩,Z1572,Z2757,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3761,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1048,Z4162,Z1048,Z1048⟩,Z1615,Z2794⟩,⟨⟨(R u1 Z382 1),Z3903,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1223 57),Z1881,Z2907⟩,⟨⟨(R u70 Z668 70),Z3980,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R u48 (R u44 Z2236 44) 48),Z3319⟩,⟨⟨Z866,Z4059,Z866,Z866⟩,Z1512,(R (R Z2615 u52 52) u59 59),Z3524⟩⟩,⟨⟨⟨Z187,Z3803,Z187,Z187⟩,(R u70 Z1093 70),(R u1 Z1647 1),Z2818⟩,⟨⟨Z480,(R Z3921 u109 109),Z480,Z480⟩,(R Z1292 u58 58),(R u70 Z1944 70),Z3158⟩,⟨⟨(R u7 Z704 7),(R Z3998 u109 109),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1414,Z2334,Z3372⟩,⟨⟨Z921,Z4078,Z921,Z921⟩,Z1535,Z2683,Z3581⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3839,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1129 7),Z1749,Z2841⟩,⟨⟨Z567,Z3942,Z567,Z567⟩,Z1339,(R u7 Z1978 7),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u48 Z746 48),Z4018,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1451 u61 61),(R u48 Z2386 48),Z3413⟩,⟨⟨Z950,Z4100,Z950,Z950⟩,Z1556,(R Z2725 u61 61),Z3620⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3877,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1172,Z1837,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R Z606 u5 5),(R Z3958 u106 106),(R Z606 u5 5),(R Z606 u5 5)⟩,Z1379,Z2034,Z3292⟩,⟨⟨(R u1 Z808 1),(R Z4037 u106 106),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1487,(R u57 (R u50 Z2493 50) 57),Z3472⟩,⟨⟨Z1000,(R Z4122 u106 106),Z1000,Z1000⟩,Z1578,Z2761,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3775,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u6 Z1060 6),Z4166,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1623,(R Z2805 u114 114)⟩,⟨⟨Z424,Z3907,Z424,Z424⟩,(R u57 Z1231 57),(R u6 Z1912 6),Z2911⟩,⟨⟨(R u70 Z676 70),Z3984,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1402,(R u48 (R u44 Z2241 44) 48),Z3325⟩,⟨⟨(R Z894 u114 114),Z4063,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1517,(R (R Z2619 u52 52) u59 59),Z3550⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3823,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1102 70),Z1694,Z2823⟩,⟨⟨Z506,Z3929,Z506,Z506⟩,Z1312,(R u70 Z1950 70),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4006,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1418,(R u48 Z2340 48),Z3378⟩,⟨⟨Z928,Z4085,Z928,Z928⟩,Z1539,Z2693,Z3596⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3858,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1144 71),(R u107 Z1777 107),Z2846⟩,⟨⟨(R Z578 u108 108),Z3946,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1346 u59 59),(R u71 Z1994 71),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u48 Z758 48),(R Z4023 u109 109),(R u48 Z758 48),(R u48 Z758 48)⟩,Z1456,Z2398,Z3425⟩,⟨⟨Z963,Z4107,Z963,Z963⟩,Z1563,(R (R Z2747 u113 113) u125 125),Z3639⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3881,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1181,(R Z1850 u108 108),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z633,Z3968,Z633,Z633⟩,Z1383,(R Z2059 u112 112),Z3299⟩,⟨⟨(R u65 Z824 65),Z4044,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1492,(R u57 Z2503 57),Z3489⟩,⟨⟨Z1004,(R Z4137 u109 109),Z1004,Z1004⟩,Z1585,(R u50 Z2766 50),Z3696⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
