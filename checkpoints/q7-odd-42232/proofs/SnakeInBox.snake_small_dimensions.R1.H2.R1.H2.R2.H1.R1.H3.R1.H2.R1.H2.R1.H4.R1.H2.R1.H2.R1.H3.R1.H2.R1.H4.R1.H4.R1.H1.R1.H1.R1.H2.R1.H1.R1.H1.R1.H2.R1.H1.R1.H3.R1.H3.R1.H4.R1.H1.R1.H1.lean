import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2472829 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (lf 8486322024707295297670) (lf 8486430125394151096454) (lf 132507192058063)) (node (node (lf 1302663) (lf 10201735192) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 14966972615) (lf 17249050865)) (node (node (lf 7896026202252887867526) (lf 131953610063926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 846777897163456660) (lf 999919527894007962) (lf 3195179)) (node (lf 1318945) (lf 139100906021021) (lf 8781695141208057757862) (lf 3359063))) (node (node (node (lf 172037) (lf 12214255621) (lf 172037) (lf 172037)) (lf 128105521225897) (lf 8560226109437932765320) (lf 141303419363561)) (node (node (lf 1204243) (lf 15436226662) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 14698602707) (lf 3547567)) (node (node (lf 50031738724379) (lf 136352864600136) (lf 50031738724379) (lf 50031738724379)) (lf 101717107974297) (lf 16980353181) (lf 3522869)) (node (lf 15235063971) (lf 21475328032) (lf 1080992019110232232) (lf 3375461))) (node (node (node (lf 40134926082057) (lf 16643981317) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498147) (lf 129207314768067) (lf 1728691)) (node (node (lf 15944596496403) (lf 126454038577176) (lf 15944596496403) (lf 15944596496403)) (lf 3691405331) (lf 188022327394326) (lf 3293455)) (node (node (lf 2214830107) (lf 138553901154406) (lf 2214830107) (lf 2214830107)) (lf 1414163272302936090) (lf 122610245099679) (lf 3473729)) (node (lf 95119098552483) (lf 15235375299) (lf 1062978719843958954) (lf 3309935))) (node (node (node (lf 1679505) (lf 13422878792) (lf 1679505) (lf 1679505)) (lf 11611234469) (lf 15906480325) (lf 208915598639164)) (node (node (lf 30238247673875) (lf 100067638165556) (lf 30238247673875) (lf 30238247673875)) (lf 29140480991253) (lf 1794139) (lf 3244321)) (node (lf 14832345237) (lf 33539064504349) (lf 2916388) (lf 3539273)) (node (lf 88858040197222780681601030) (lf 47833655337027) (lf 7584211051) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (lf 26940786663433) (lf 1646665) (lf 1080995317913600174)) (node (node (lf 1695903) (lf 12080783412) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 1712209) (lf 3187075)) (node (node (lf 18143619751945) (lf 117660227125306) (lf 18143619751945) (lf 18143619751945)) (lf 170427993604118) (lf 6241869853) (lf 3178801)) (node (lf 10805829789) (lf 1135011022429913260) (lf 136905372803303) (lf 3490135))) (node (node (node (lf 1220741) (lf 13422362629) (lf 1220741) (lf 1220741)) (lf 8560118005452542083208) (lf 58829979607107) (lf 132507057856721)) (node (node (lf 1812127763) (lf 16107315312) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 14698569875) (lf 3227913)) (node (node (lf 102815008792731) (lf 128657222615126) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297241) (lf 52232909938719) (lf 3473719)) (node (lf 15235113123) (lf 1597507) (lf 199018987479114) (lf 3506533))) (node (node (node (lf 110512261243017) (lf 1187847) (lf 110512261243017) (lf 110512261243017)) (lf 129205167055019) (lf 1679437) (lf 3080313)) (node (node (lf 3556941843) (lf 138548666662936) (lf 3556941843) (lf 3556941843)) (lf 12282405043) (lf 999917328870719638) (lf 3277079)) (node (node (lf 6241394717) (lf 136355548954736) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 1810641) (lf 3359043)) (node (lf 774711505958748292) (lf 4899512387) (lf 132507057873069) (lf 3441009))) (node (node (node (lf 1679517) (lf 14630838362) (lf 1679517) (lf 1679517)) (lf 12685025453) (lf 6376005711) (lf 140754468831452)) (node (node (lf 47832447000599) (lf 119858847760436) (lf 47832447000599) (lf 47832447000599)) (lf 1387137825643986964) (lf 122610379350171) (lf 3227941)) (node (lf 6375612447) (lf 4094074925) (lf 1892455) (lf 3293515)) (node (lf 100616656707747) (lf 56630687899719) (lf 7584211023) (lf 3506553)))) (node (node (node (node (lf 1335431) (lf 1187845) (lf 1335431) (lf 1335431)) (lf 1333088032240467976) (lf 1477220814650114056) (lf 62129856716849)) (node (node (lf 139273) (lf 12483436602) (lf 139273) (lf 139273)) (lf 12819226791) (lf 14027448525) (lf 3260675)) (node (node (lf 1261025489527685128) (lf 131953878499386) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105015642841239) (lf 8389369885) (lf 3195187)) (node (lf 2617548835) (lf 105015911309487) (lf 136904835915945) (lf 3178845))) (node (node (node (lf 73735) (lf 14630469637) (lf 73735) (lf 73735)) (lf 58827831877675) (lf 120410416455883) (lf 9445818464107210014896)) (node (node (lf 10403094675) (lf 16912621692) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328720) (lf 22817767444) (lf 3244301)) (node (node (lf 120409073885339) (lf 126458467762266) (lf 120409073885339) (lf 120409073885339)) (lf 136901614182553) (lf 6376054815) (lf 3391803)) (node (lf 2751766563) (lf 1450199766641705027) (lf 131407546245323) (lf 3424615))) (node (node (node (lf 368657) (lf 11274616839) (lf 368657) (lf 368657)) (lf 1417261) (lf 6241787981) (lf 3080313)) (node (node (lf 3557007381) (lf 109962437656616) (lf 3557007381) (lf 3557007381)) (lf 12550856883) (lf 16711868617) (lf 3490073)) (node (lf 85837127663781805736280084) (lf 855787295844155546) (lf 1153043565163184288) (lf 3211591)) (node (lf 1368103) (lf 5167980613) (lf 139104396091565) (lf 3359091))) (node (node (node (lf 385041) (lf 15704580202) (lf 385041) (lf 385041)) (lf 15906349229) (lf 6375989319) (lf 139104060407996)) (node (node (lf 100615582834835) (lf 136351522422836) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447573) (lf 122610245066955) (lf 3227943)) (node (lf 12819112095) (lf 8389107741) (lf 1612349146650951718) (lf 3244369)) (node (lf 127005875314855) (lf 98531217785703672605851654) (lf 7449960527) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 11274616837) (lf 1597603) (lf 1597603)) (lf 101716705222823) (lf 15638012103) (lf 202317723467824)) (node (node (lf 1187977) (lf 14362484822) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 132505178579145) (lf 3416479)) (node (node (lf 12416393365) (lf 119860189937736) (lf 12416393365) (lf 12416393365)) (lf 828762948696850582) (lf 14832853149) (lf 3391797)) (node (lf 3422871587) (lf 105015844126878) (lf 132506789159081) (lf 3277151))) (node (node (node (lf 1122439) (lf 15704342533) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 129207314784459) (lf 9445818463007429755056)) (node (node (lf 12013756563) (lf 102264782405656) (lf 12013756563) (lf 12013756563)) (lf 3557187619) (lf 1761367) (lf 3162383)) (node (node (lf 120409073868947) (lf 138553095848026) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 14967070879) (lf 3350935)) (node (lf 3020234789) (lf 13624729795) (lf 129207851638955) (lf 3391851))) (node (node (node (lf 630829) (lf 12214919222) (lf 630829) (lf 630829)) (lf 4094042157) (lf 15906480331) (lf 140754200363192)) (node (node (lf 99516339658901) (lf 128654135607336) (lf 99516339658901) (lf 99516339658901)) (lf 12550824083) (lf 1646745) (lf 3277083)) (node (lf 14832345243) (lf 4094124085) (lf 15772442819) (lf 3408201)) (node (lf 56628003282983) (lf 109964384813188) (lf 1135037413930401964) (lf 3506547))) (node (node (node (lf 9961593105864873607174) (lf 16644104312) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 14027448519) (lf 25636487262)) (node (node (lf 118209782145171) (lf 117659958689846) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163571364) (lf 999920078253867210) (lf 3457321)) (node (lf 12819095703) (lf 103916399665325) (lf 128108608643239) (lf 3424597)) (node (lf 127005875364007) (lf 127007486173379) (lf 110620845065368920025317422) (lf 3473789))))) (node (node (node (node (node (lf 548883) (lf 3408255) (lf 548883) (lf 548883)) (lf 1384489) (lf 8486466154191170060422) (lf 132507192058031)) (node (node (lf 1433735) (lf 11274616849) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 16040714439) (lf 17249018097)) (node (node (lf 1253401) (lf 136351656640566) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 1810525) (lf 3244331)) (node (lf 2214846489) (lf 139100905971885) (lf 1044962122311188646) (lf 3408215))) (node (node (node (lf 303109) (lf 12214902838) (lf 303109) (lf 303109)) (lf 6789194545579406164104) (lf 1663051) (lf 132507192074449)) (node (node (lf 1543675923) (lf 15704342545) (lf 1543675923) (lf 1543675923)) (lf 7583703085) (lf 14430134467) (lf 3383707)) (node (node (lf 50031738707987) (lf 138551887888456) (lf 50031738707987) (lf 50031738707987)) (lf 136901614297269) (lf 1135028616763637916) (lf 3359031)) (node (lf 11476983971) (lf 175925887369248) (lf 1117020816129196200) (lf 3391845))) (node (node (node (lf 79790579942186610048679940) (lf 16644087928) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 129205167038635) (lf 981897982156300482) (lf 15168323762)) (node (node (lf 29138736029715) (lf 128653061865496) (lf 29138736029715) (lf 29138736029715)) (lf 3959840803) (lf 1540282755446259734) (lf 3326223)) (node (node (lf 1946378261) (lf 131957099724906) (lf 1946378261) (lf 1946378261)) (lf 105016045559963) (lf 1004422578034032798) (lf 3506497)) (node (lf 99517145063587) (lf 8338874188302428700867) (lf 1071985919098699946) (lf 3342703))) (node (node (node (lf 1286277) (lf 14362001415) (lf 1286277) (lf 1286277)) (lf 12684992683) (lf 15906611405) (lf 141304224653533)) (node (node (lf 47830433718291) (lf 102266661453876) (lf 47830433718291) (lf 47830433718291)) (lf 33538661720085) (lf 1558297154291458122) (lf 3277089)) (node (lf 14832607389) (lf 68723570860085) (lf 23891312676) (lf 3162443)) (node (lf 88859811084653856798556166) (lf 56629748359235) (lf 62129856929839) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 1105925) (lf 1335429) (lf 1335429)) (lf 26940786647049) (lf 44535120453701) (lf 1080995317645164718)) (node (node (lf 1695919) (lf 12214255633) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 62127843418185) (lf 3195139)) (node (node (lf 10330320810210796666888) (lf 119859250413626) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105015777091751) (lf 68725718605901) (lf 3211569)) (node (lf 10805813401) (lf 1135011022429913244) (lf 132506789404873) (lf 3539287))) (node (node (node (lf 1351813) (lf 13422862408) (lf 1351813) (lf 1351813)) (lf 8560118009301034123400) (lf 12175256455500821782594) (lf 132507057660081)) (node (node (lf 3422740499) (lf 16643981329) (lf 3422740499) (lf 3422740499)) (lf 132503030849705) (lf 981902380672499858) (lf 3293449)) (node (node (lf 120407194837147) (lf 131955757547606) (lf 120407194837147) (lf 120407194837147)) (lf 101716973658265) (lf 6376087631) (lf 3506487)) (node (lf 8338730055520019054755) (lf 4765294659) (lf 199018987479082) (lf 3539301))) (node (node (node (lf 6198790635083801870468) (lf 1105937) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167022243) (lf 5167996997) (lf 3080313)) (node (node (lf 29139004497941) (lf 98967321215016) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 1761481) (lf 3375385)) (node (node (lf 4093878293) (lf 138554572243056) (lf 4093878293) (lf 4093878293)) (lf 102816351084699) (lf 2105565) (lf 3424579)) (node (lf 810740302977712260) (lf 5167947843) (lf 139104127639757) (lf 3457393))) (node (node (node (lf 1679533) (lf 15435874311) (lf 1679533) (lf 1679533)) (lf 15906250925) (lf 7449747535) (lf 140754468831420)) (node (node (lf 47832446984211) (lf 126455917625396) (lf 47832446984211) (lf 47832446984211)) (lf 1387141674136010772) (lf 121510733439179) (lf 3309861)) (node (lf 6375596059) (lf 4094074909) (lf 61029808136231) (lf 3342667)) (node (lf 127004935774371) (lf 56630687883331) (lf 7584210991) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 1089553) (lf 1597575) (lf 1597575)) (lf 1333091880732508168) (lf 1477224663142154248) (lf 202317723713616)) (node (node (lf 270353) (lf 13422362641) (lf 270353) (lf 270353)) (lf 16040452263) (lf 14027448521) (lf 3293443)) (node (node (lf 1261025489527668744) (lf 136351925076026) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105015642742935) (lf 12839492372788972978204) (lf 3277107)) (node (lf 2885984291) (lf 105015911309471) (lf 128108608430249) (lf 3244381))) (node (node (node (lf 188423) (lf 14630821978) (lf 188423) (lf 188423)) (lf 58827831894059) (lf 129206509478091) (lf 8892402629997261095088)) (node (node (lf 14161191059) (lf 92369177608216) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 22817570836) (lf 3260685)) (node (node (lf 102815008776339) (lf 128657491050586) (lf 102815008776339) (lf 102815008776339)) (lf 833265998702641304) (lf 12913148743045081579550) (lf 3440955)) (node (lf 29140078338083) (lf 13356277955) (lf 131407546245291) (lf 3457383))) (node (node (node (lf 630801) (lf 11275395112) (lf 630801) (lf 630801)) (lf 3288703019) (lf 6241755205) (lf 17249018089)) (node (node (lf 83417800140907063963435012) (lf 117659019165736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12282388643) (lf 14430052505) (lf 3522841)) (node (lf 10805813403) (lf 846779546229620890) (lf 15772475619) (lf 3227975)) (node (lf 30239321546787) (lf 598085) (lf 1135039063399416012) (lf 3391859))) (node (node (node (lf 647185) (lf 16107044871) (lf 647185) (lf 647185)) (lf 8707709976289488486564) (lf 7449731143) (lf 25636487262)) (node (node (lf 100615985504407) (lf 138550545711156) (lf 100615985504407) (lf 100615985504407)) (lf 101716973625493) (lf 122610245066907) (lf 3309863)) (node (lf 10671579287) (lf 68723570810925) (lf 196819494158374) (lf 3342673)) (node (lf 100617059360931) (lf 127007083520195) (lf 7449960495) (lf 3391869)))) (node (node (node (node (lf 873787397950718084) (lf 11275378728) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521160359) (lf 128107132035269) (lf 132507192107241)) (node (node (lf 1319057) (lf 14630469649) (lf 1319057) (lf 1319057)) (lf 3288719401) (lf 16174948557) (lf 3449251)) (node (node (lf 6789122479188201341064) (lf 126457259802696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552431766) (lf 139103053766861) (lf 3424565)) (node (lf 3422904355) (lf 105015575691422) (lf 136904835670185) (lf 3318163))) (node (node (node (lf 1237127) (lf 15704563818) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 120410416439491) (lf 3031090)) (node (node (lf 14161240211) (lf 109961363914776) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 52232641372183) (lf 3211535)) (node (node (lf 837756402579759250) (lf 128658296356966) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064487979) (lf 14967038159) (lf 3375425)) (node (lf 3557105701) (lf 14161600707) (lf 1071986469458690250) (lf 3441003))) (node (node (node (lf 9887797121271134814212) (lf 12482723847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094009381) (lf 14027432133) (lf 2072701)) (node (node (lf 702645114753925252) (lf 131952670539816) (lf 702645114753925252) (lf 702645114753925252)) (lf 1482805) (lf 2039961) (lf 3490077)) (node (lf 10805813397) (lf 4094124077) (lf 15772442787) (lf 3424585)) (node (lf 56628540153895) (lf 112163408068740) (lf 1135039063399170220) (lf 3539315))) (node (node (node (lf 1302673) (lf 16912449543) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 16040730831) (lf 25636487262)) (node (node (lf 118209782210711) (lf 119858981978166) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571348) (lf 999920078253867162) (lf 3506473)) (node (lf 14966579351) (lf 103916399665309) (lf 131407277777063) (lf 3473749)) (node (lf 6715398561535624495238) (lf 127008023044291) (lf 132507192090855) (lf 3506557))))) (node (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (lf 26940786663461) (lf 8486466157489772093574) (lf 131407411994831)) (node (node (lf 1695879) (lf 11275477032) (lf 1695879) (lf 1695879)) (lf 11879702695) (lf 16040845519) (lf 141304157634800)) (node (node (lf 18143619768341) (lf 138550679928886) (lf 18143619768341) (lf 18143619768341)) (lf 170427993702438) (lf 6241869901) (lf 3309867)) (node (lf 2214830105) (lf 139100905971869) (lf 1071984270166769830) (lf 3424599))) (node (node (node (lf 565253) (lf 12482723845) (lf 565253) (lf 565253)) (lf 8560118009301034123428) (lf 58829979623499) (lf 132507192074417)) (node (node (lf 1812111379) (lf 15704662122) (lf 1812111379) (lf 1812111379)) (lf 7583703081) (lf 14430134419) (lf 3178761)) (node (node (lf 10404224882845128286226) (lf 119861129461846) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107875993) (lf 1826911) (lf 3408183)) (node (lf 12013854883) (lf 21475229728) (lf 1117024664621220008) (lf 3424613))) (node (node (node (lf 79791760533807327459983364) (lf 16912449541) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102816082649251) (lf 1053955576194228418) (lf 2039929)) (node (node (lf 1677893651) (lf 131951596797976) (lf 1677893651) (lf 1677893651)) (lf 3959840787) (lf 14430134471) (lf 3178773)) (node (node (lf 2214830101) (lf 136355146301546) (lf 2214830101) (lf 2214830101)) (lf 103916399648923) (lf 1827025) (lf 3522881)) (node (lf 99517413499043) (lf 1613893) (lf 139104396091627) (lf 3375473))) (node (node (node (lf 1417349) (lf 14362402902) (lf 1417349) (lf 1417349)) (lf 15906218155) (lf 8707854109071898132676) (lf 141304224653501)) (node (node (lf 30238650343447) (lf 109963242962996) (lf 30238650343447) (lf 30238650343447)) (lf 1387141674136125476) (lf 1558297154291458074) (lf 3178789)) (node (lf 1302559) (lf 68723570860077) (lf 23891312676) (lf 3195211)) (node (lf 88859811120685952352403462) (lf 47834058006599) (lf 7584211047) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 1089543) (lf 1597573) (lf 1597573)) (lf 1333091880732508196) (lf 40136939708425) (lf 1076488969238724782)) (node (node (lf 927837191354318982) (lf 12215001142) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226795) (lf 12396576851988690042896) (lf 3219847)) (node (node (lf 1261025489527685140) (lf 126456320278586) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 105015777091735) (lf 68725718605853) (lf 3309873)) (node (lf 725166411895472272) (lf 1135011022429847708) (lf 132506789404841) (lf 3359067))) (node (node (node (lf 1613957) (lf 14362001413) (lf 1613957) (lf 1613957)) (lf 8560118009301034107016) (lf 12175328513094859710530) (lf 132506789224625)) (node (node (lf 3422773267) (lf 16644186232) (lf 3422773267) (lf 3422773267)) (lf 132503030833321) (lf 6241689621) (lf 3178765)) (node (node (lf 102814874558611) (lf 136353804124246) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280873) (lf 6376087583) (lf 3522871)) (node (lf 1351717) (lf 5033730115) (lf 199018785882154) (lf 3359079))) (node (node (node (lf 7379382255801213173892) (lf 1187975) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 837765199746654370) (lf 6241755211) (lf 3080313)) (node (node (lf 1946361877) (lf 100066832859176) (lf 1946361877) (lf 1946361877)) (lf 12148170915) (lf 2040023) (lf 3408153)) (node (node (lf 6241361941) (lf 138555109113976) (lf 6241361941) (lf 6241361941)) (lf 855787295844221098) (lf 1810593) (lf 3457347)) (node (lf 810742502000967812) (lf 565315) (lf 139104127639725) (lf 3482023))) (node (node (node (lf 918828892453732484) (lf 15436144742) (lf 918828892453732484) (lf 918828892453732484)) (lf 12684992677) (lf 5302214727) (lf 140754468700348)) (node (node (lf 47832447049751) (lf 128654940913716) (lf 47832447049751) (lf 47832447049751)) (lf 101716973740197) (lf 121510733439131) (lf 3162407)) (node (lf 6375596055) (lf 8389107765) (lf 196819964190790) (lf 3178833)) (node (lf 100617059377319) (lf 56630687948871) (lf 7449960551) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 1187973) (lf 1335443) (lf 1335443)) (lf 1333091880732491784) (lf 1477224663142137864) (lf 202317723713584)) (node (node (lf 401425) (lf 13422960712) (lf 401425) (lf 401425)) (lf 16040583343) (lf 16174948559) (lf 3326211)) (node (node (lf 10268893333) (lf 138550948364346) (lf 10268893333) (lf 10268893333)) (lf 855785096552530086) (lf 14832853197) (lf 3309875)) (node (lf 3422855203) (lf 105015844192430) (lf 136905372803273) (lf 3342685))) (node (node (node (lf 319495) (lf 15435874309) (lf 319495) (lf 319495)) (lf 58827831861283) (lf 120410282221763) (lf 9445818464107209818288)) (node (node (lf 10403111059) (lf 98966247473176) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 186923151294484) (lf 3293453)) (node (node (lf 120407194820755) (lf 131956025983066) (lf 120407194820755) (lf 120407194820755)) (lf 1116994424628641944) (lf 14967070935) (lf 3522875)) (node (lf 3557072931) (lf 13624713411) (lf 130307900137643) (lf 3506535))) (node (node (node (lf 237573) (lf 12080021511) (lf 237573) (lf 237573)) (lf 3020251173) (lf 14027432139) (lf 17249018041)) (node (node (lf 99516071190675) (lf 119858042454056) (lf 99516071190675) (lf 99516071190675)) (lf 12282388627) (lf 16711868569) (lf 3162395)) (node (lf 10537361557) (lf 855786745484361882) (lf 15504007363) (lf 3342663)) (node (lf 56627600613411) (lf 630853) (lf 1135039063399415980) (lf 3424627))) (node (node (node (lf 385055) (lf 16107233392) (lf 385055) (lf 385055)) (lf 1433647) (lf 7449862223) (lf 3129454)) (node (node (lf 118209782161559) (lf 102266795671606) (lf 118209782161559) (lf 118209782161559)) (lf 103915996881045) (lf 122610245001371) (lf 3408169)) (node (lf 12819095707) (lf 68723570810909) (lf 1612349146650951718) (lf 3375445)) (node (lf 127005338427555) (lf 127007486189767) (lf 7449927759) (lf 3416479)))) (node (node (node (node (lf 1089541) (lf 12080021509) (lf 1089541) (lf 1089541)) (lf 101716705222821) (lf 15638012101) (lf 141303419363565)) (node (node (lf 1450129) (lf 14630920282) (lf 1450129) (lf 1450129)) (lf 7583703087) (lf 16174948553) (lf 3482023)) (node (node (lf 1269787) (lf 128656283091016) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 139103053766813) (lf 3473717)) (node (lf 11208532131) (lf 175925887369248) (lf 1117024664621465800) (lf 3342687))) (node (node (node (lf 1368199) (lf 16107044869) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 129206509461699) (lf 1859795)) (node (node (lf 7748434236364146507923) (lf 117657945423896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3959873587) (lf 188022797295686) (lf 3244303)) (node (node (lf 981871590655615122) (lf 131956831289446) (lf 981871590655615122) (lf 981871590655615122)) (lf 1414163272303001642) (lf 14967038111) (lf 3408193)) (node (lf 3557138469) (lf 15235342531) (lf 1071986469458690218) (lf 3457387))) (node (node (node (lf 1286289) (lf 12483354682) (lf 1286289) (lf 1286289)) (lf 11068316686594672508964) (lf 15906513101) (lf 25502392412)) (node (node (lf 810733705035423876) (lf 136350717116456) (lf 810733705035423876) (lf 810733705035423876)) (lf 33538661834789) (lf 16711753881) (lf 3178785)) (node (lf 12684894365) (lf 4094124061) (lf 1053968771877191842) (lf 3457353)) (node (lf 56628540137507) (lf 112163609419908) (lf 1957999) (lf 3252619))) (node (node (node (lf 1433745) (lf 16912539772) (lf 1433745) (lf 1433745)) (lf 3154468903) (lf 13893198023) (lf 141304224751857)) (node (node (lf 6715326495144419672198) (lf 126456051843126) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 828761849185206420) (lf 999920078253801626) (lf 3522857)) (node (lf 14966841503) (lf 139100906021045) (lf 1071984270166999238) (lf 3490133)) (node (lf 8486285992611741450374) (lf 127008023109831) (lf 132507192090831) (lf 3539325))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473791) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 8486466157489704943750) (lf 131407411994799)) (node (node (lf 1433759) (lf 12080021521) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 8781650092566125297862) (lf 3162371)) (node (node (lf 18143619768329) (lf 109963645616186) (lf 18143619768329) (lf 18143619768329)) (lf 170427993702422) (lf 8389369947) (lf 3457325)) (node (lf 10625473221738958618640) (lf 851282596235411612) (lf 1071983720075411622) (lf 3473751))) (node (node (node (lf 1122437) (lf 12483338298) (lf 1122437) (lf 1122437)) (lf 8560081976655523119240) (lf 58829979639883) (lf 141303419347177)) (node (node (lf 3422724115) (lf 16107044881) (lf 3422724115) (lf 3422724115)) (lf 91882494582086001678942224) (lf 14698569923) (lf 3211529)) (node (node (lf 10404368998033204142098) (lf 126458199326806) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297257) (lf 6376087639) (lf 3424567)) (node (lf 15235080355) (lf 175925887369248) (lf 1925227) (lf 3457381))) (node (node (node (lf 79791760605864921497911300) (lf 16912523388) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129204361715875) (lf 1053962173398221003) (lf 3080313)) (node (node (lf 1946329107) (lf 136349643374616) (lf 1946329107) (lf 1946329107)) (lf 92484965266054652776169490) (lf 122609976631447) (lf 3277077)) (node (node (lf 4093911069) (lf 138554169589866) (lf 4093911069) (lf 4093911069)) (lf 103916399583387) (lf 2105567) (lf 3547567)) (node (lf 99517413531813) (lf 4899512387) (lf 132507057873101) (lf 3408241))) (node (node (node (lf 1417373) (lf 14630469639) (lf 1417373) (lf 1417373)) (lf 11879686309) (lf 5436465223) (lf 139104127525053)) (node (node (lf 47830836387863) (lf 117659824472116) (lf 47830836387863) (lf 47830836387863)) (lf 1387141674136125460) (lf 1558297154224209946) (lf 3195173)) (node (lf 2214846491) (lf 68723570860061) (lf 23891312676) (lf 3244363)) (node (lf 96218610196643) (lf 56630151028807) (lf 62129856897071) (lf 3473785)))) (node (node (node (node (lf 1204359) (lf 1106053) (lf 1204359) (lf 1204359)) (lf 10920688686960707141640) (lf 1477224663142154308) (lf 1974385)) (node (node (lf 1187857) (lf 12482723857) (lf 1187857) (lf 1187857)) (lf 16040452267) (lf 12396716465226540220432) (lf 3227907)) (node (node (lf 1261021641035644936) (lf 128655343566906) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107859607) (lf 8389369933) (lf 3162419)) (node (lf 1335331) (lf 1135011022027194524) (lf 136904835915977) (lf 3391835))) (node (node (node (lf 1105927) (lf 14362386518) (lf 1105927) (lf 1105927)) (lf 1400875) (lf 12175328519692063703115) (lf 9445818464107210014928)) (node (node (lf 10134659219) (lf 16912449553) (lf 10134659219) (lf 10134659219)) (lf 797232803100295312) (lf 22817767492) (lf 3195149)) (node (node (lf 120407060603027) (lf 138552827412566) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 6376054863) (lf 3359035)) (node (lf 29139809902627) (lf 5033746499) (lf 131407546245347) (lf 3408231))) (node (node (node (lf 237585) (lf 10201653272) (lf 237585) (lf 237585)) (lf 1053937981860438178) (lf 5436448837) (lf 3080313)) (node (node (lf 3556974613) (lf 102265856147496) (lf 3556974613) (lf 3556974613)) (lf 12148170899) (lf 1761433) (lf 3424537)) (node (lf 6241624093) (lf 855787295844221082) (lf 1712289) (lf 3162439)) (node (lf 810742502202318980) (lf 5167980613) (lf 139104396091597) (lf 3506545))) (node (node (node (lf 253969) (lf 15704342535) (lf 253969) (lf 253969)) (lf 15906218149) (lf 6375989323) (lf 1153060608667254972)) (node (node (lf 84022336846697872777953286) (lf 131953475846196) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103916265447589) (lf 121510733373595) (lf 3211559)) (node (lf 10805829787) (lf 8389107757) (lf 196819964190758) (lf 3211601)) (node (lf 127005338443943) (lf 98530627489893313900199942) (lf 61030076833839) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 10201636888) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 114912455614601) (lf 1657386792661942320)) (node (node (lf 663569) (lf 14362001425) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 14027432137) (lf 3350935)) (node (node (lf 10268893321) (lf 117661166649416) (lf 10268893321) (lf 10268893321)) (lf 855785096552530070) (lf 16980353243) (lf 3375413)) (node (lf 2886000675) (lf 105015844192414) (lf 136905372803241) (lf 3162463))) (node (node (node (lf 581639) (lf 15436128358) (lf 581639) (lf 581639)) (lf 10994520702001000833058) (lf 129206375243971) (lf 9445818464106941382832)) (node (node (lf 14161207443) (lf 100065759117336) (lf 14161207443) (lf 14161207443)) (lf 3959857203) (lf 186923151294484) (lf 3326221)) (node (node (lf 120409073901723) (lf 136354072559706) (lf 120409073901723) (lf 120409073901723)) (lf 1116994424494424216) (lf 14967070927) (lf 3277117)) (node (lf 29140078370853) (lf 15235326147) (lf 131407411765419) (lf 3359083))) (node (node (node (lf 630813) (lf 12080701492) (lf 630813) (lf 630813)) (lf 3288703013) (lf 14832738507) (lf 16712016057)) (node (node (lf 99516339626131) (lf 126455112319016) (lf 99516339626131) (lf 99516339626131)) (lf 12550824099) (lf 2040009) (lf 3195163)) (node (lf 12684861595) (lf 1548349) (lf 15504007331) (lf 3375433)) (node (lf 30239724216359) (lf 112713432342723) (lf 1080994218401956012) (lf 3473779))) (node (node (node (lf 647215) (lf 16643981319) (lf 647215) (lf 647215)) (lf 3288719403) (lf 14027448523) (lf 3129438)) (node (node (lf 118208171532435) (lf 109963377180726) (lf 118208171532435) (lf 118208171532435)) (lf 6936804533563976614036) (lf 120410684874907) (lf 3424553)) (node (lf 14966579355) (lf 95509714816837451367415836) (lf 128108608643271) (lf 3391829)) (node (lf 127005875298467) (lf 127008023060679) (lf 7449927727) (lf 3441021)))) (node (node (node (node (lf 73733) (lf 12080685108) (lf 73733) (lf 73733)) (lf 128104984289445) (lf 15638077641) (lf 132507192107217)) (node (node (lf 1712273) (lf 15435874321) (lf 1712273) (lf 1712273)) (lf 3288703017) (lf 8855378520966094717072) (lf 3514795)) (node (node (lf 50029725442067) (lf 131954818023496) (lf 50029725442067) (lf 50029725442067)) (lf 101717107974313) (lf 16980353229) (lf 3506485)) (node (lf 11476967587) (lf 21475328048) (lf 1117024664621465768) (lf 3514795))) (node (node (node (lf 1630343) (lf 16107217008) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 129207314800843) (lf 1859763)) (node (node (lf 1220629) (lf 119856968712216) (lf 1220629) (lf 1220629)) (lf 3691405347) (lf 188022797295638) (lf 3260687)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 1414163272303001626) (lf 122610245099727) (lf 3440961)) (node (lf 88253503491431971867082756) (lf 14161633475) (lf 1071986469458493610) (lf 3285391))) (node (node (node (lf 1417361) (lf 13422362631) (lf 1417361) (lf 1417361)) (lf 11879686315) (lf 14832738501) (lf 25502392380)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 33538661834773) (lf 136353804779672) (lf 3211553)) (node (lf 12684861589) (lf 8389107771) (lf 2916420) (lf 3490121)) (node (lf 56628540203047) (lf 1630279) (lf 62129856929895) (lf 3375481))) (node (node (node (lf 1695889) (lf 10200743953) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 16040714443) (lf 17249050873)) (node (node (lf 7895918115861830975622) (lf 128655075131446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846776247694688404) (lf 990912328639266970) (lf 3162411)) (node (lf 8191210140627843104918) (lf 139100906021037) (lf 1071984270166999206) (lf 3539285)) (node (lf 8486322021408760414342) (lf 7896134315035445444742) (lf 132507192090799) (lf 3359103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f7a4a7c1f10b05 0x18ec32487d11002 0x254e34d87f692a3 0x1aec03c49558cba) (w 0x1a2c3f786ba92af 0x77c4acc00700f2 0x10ec1e1495b83ba 0x257e1b6865e92bb)) (q (w 0x1b24a7c63f129d 0x191a4b0c5cd0b96 0x259635189638fbe 0x200439149678f02) (w 0xc144b5c7df12d3 0x1fb4356496d8c9a 0x1c4b7c05b0d0e 0x17024b9c0d112e3))) (q (q (w 0x1a4bac5590882 0x177c2b749778d0e 0x16c34686ae92f3 0x6aa4bec6bb12f7) (w 0x1164036497f8522 0x26062de85c304e2 0x1b24c1c38112c1 0x6f44b749858a36)) (q (w 0x1a8c3ba496f800e 0x1a643bb84b0930f 0x262e34580069313 0xb9a4c6c5530c85) (w 0x1e024c7c6990e32 0x3a41834991930e 0x265634e87a69327 0x4e427d49978abe)))) (q (q (q (w 0x266e3e687b29333 0x3ac4ad499d8e52 0x1fd43f0499f81da 0xd424d1c7a31343) (w 0xd1427d49a58476 0x116433449a78c82 0x26ae22c84fe9353 0x1b24d6c1d10355)) (q (w 0x2324d7c45904ca 0x20043db49b1852a 0x16a44d9c7f10f6f 0x6b417f49b592be) (w 0x1e8c2598563017e 0x16442c149b78eee 0x92c2e149b983d6 0x26c624189b09377))) (q (q (w 0x26a213bc277046d 0xf4c2b149a988ae 0x26fe40087ac937b 0x270615b836305c9) (w 0x270e16483230631 0x19344d0c9a10e31 0x271e3ff8674938b 0x272e3ef89c98d46)) (q (w 0x1ffc33b49cd8ca2 0x27463ef89cf8d46 0x1f743a949d38ca2 0x27561fb85828ea7) (w 0x1e144ebc7e51009 0x15b24edc67b13b3 0x27761f684bd08ea 0x277e34e87e70ca1))))) (q (q (q (q (w 0x1be23afc69f0ebd 0x8417449df93be 0xacc31d49e18046 0x1cbe351872e93c7) (w 0x1bc24f2c2810ce9 0x1f343f346f18fba 0xf9c2b649e78eba 0x1f8c3f287c893d3)) (q (w 0x268e4d1864c93d7 0x26fc3ef49ed8ac6 0x20043ff49ef8ada 0x27324f9c7df13e3) (w 0x265438e49f58bca 0x27e63fa877693ef 0x1e7c38f49fb8eb2 0x1e9c3e6877a93fb))) (q (q (w 0x1df2500c4b313ff 0x28162598a038d3e 0x281e164831f0631 0x192a504c9f30c95) (w 0x1ddc505c6990fc2 0x1c863508720941b 0x1c8a507c5dd0afd 0x1ddc2594a1192ca)) (q (w 0x28563f08a138d32 0x12ca108c9df0421 0x1fca50bc0250042 0x286e3f08a198fea) (w 0x1f4250ec6510cc2 0x287e31d87171002 0x198237cc69d0df1 0xc8c18b4a2186be)))) (q (q (q (w 0x1fdc32f4a238592 0x1852512c71b0d36 0x289e3ff86a30f8a 0x19ca514c5e90ce5) (w 0x1c5a515c4bd08e6 0x1fbc36b4a2d939e 0x1e409386bb0daf 0x28c6165834e945f)) (q (w 0x28ce33b84750ce9 0x28d634d87e30c91 0x28de3f187e50e7d 0x1f8a36ac7ed0da9) (w 0x200439d4a398d36 0x179433a4a3b8e46 0x28fe4eb8674947b 0x1b2520c79f0da1))) (q (q (w 0x1fd43d14a438ba2 0x291e5048672948b 0x19ca524c7f50e31 0x292439e4a4b88d6) (w 0x293e148808c949b 0x15f2528c1f1140d 0x120c31b4a5387ee 0x295e52286f494ab)) (q (w 0x15ba52cc1f10afd 0x17942b64a5b8bca 0x1de252fc3e914bb 0x173c5214a6192a6) (w 0x9401185629487 0x299650089bc94c7 0x1e82533c2910731 0x1f9437b4a6993e2)))))) (q (q (q (q (q (w 0x29ae2fa86728def 0x15ca37ec6a10df9 0x29b64b186a30f5a 0x16f2537c13906a9) (w 0x1e9c5314a718c7e 0x29ce50b877b0d3a 0x29d63d688010ead 0x1a5e03c86970d85)) (q (w 0x1fb43cb46c38f3a 0x292e2348a4a8f2f 0x197a50aca150c95 0xfa42b64a7786be) (w 0x1246248846494f3 0x1e9c33a869d100d 0x29f64df87a094f7 0x1e0253fc2a50429))) (q (q (w 0x1f943c24a819002 0x2a0e4ec84bc8f0b 0x1592542c2a5073d 0x27c43f84a8794d2) (w 0xc62545c65d1513 0x154c2be4a8d83a2 0x1a743d38562951f 0xcbc32c4a918ef6)) (q (w 0x2a5613d83a49527 0x1d7254bc1d10b0d 0x7a418c475d8f9a 0x2a6e15586369533) (w 0x19ca54ec58d0c71 0xfd42be4a9f8bba 0x261628e89849543 0x18e2551c0410225)))) (q (q (q (w 0x17c030809f0bb2 0x2a9e2668898954b 0x245a554c6030c6d 0x1762555c4d7099a) (w 0x2ab6231806d0a42 0x15fa557c9a90885 0x8aa558c60303ea 0x19c1c44ab383e2)) (q (w 0x1fb43b143898716 0x10a421289708717 0x139427181210246 0x1f0211ac231046a) (w 0x1e42fc86c10f36 0x1f064ff84ae8ec7 0x27fe32e8a0b0fe5 0x157c55ac9550f49))) (q (q (w 0x33c1734ab787a6 0x2aee1b686609573 0x1fec55eca030961 0x2af655e87e8957f) (w 0x25da560c3e90979 0x1fcc4af49778d12 0x2b163f08ac38d32 0x28042af4ac78c9a)) (q (w 0x2b2e13f82369593 0x12c2566c3d30abd 0x25543f14acf819e 0x2b4e32388ac95a3) (w 0x16a56ac5250aa1 0x7c418e4ad78d5a 0xadc1ac82e495b3 0x80400c840695b7))))) (q (q (q (q (w 0x22b419384d115bb 0x1eb435187df0c9a 0x17740e883df0ae2 0x18dc1138421045a) (w 0x1fc03e884d0b32 0x15a404f809d0132 0x384072895a8ae3 0x3864248811011e)) (q (w 0x15c456fc3d31129 0x1eb22b8c1ad078a 0x15c42af496592ca 0x33c25945718f46) (w 0x2b8e2f6856e95c3 0x191c3ef86a30f5a 0x8b40e88653115a 0x2b9604e80990446))) (q (q (w 0x1ffc573c5ed0ce9 0x191c574c7df0d46 0x2b9432a88ad15d7 0x15c60d688a50ae2) (w 0x3b4572c2b5060d 0x1e40f083ef15db 0x23c35d86ef0ea2 0x12c235dc2791092)) (q (w 0xaec06382e7029e 0x1a2c357800700b6 0x102c23386bb0d1a 0x184c30a83ab089e) (w 0x1eb43e4856f0ada 0x1f8c351869b0e46 0x204404786470fbe 0x80c3bb87191092)))) (q (q (q (w 0x10841938adc818f 0x13442cd8227045a 0x26403f807d109a 0x15a456f809f013a) (w 0x31408746af878a 0x1a1c3538007008e 0x2234344868d01c2 0xc7c37286e71102)) (q (w 0x31c44481bf0656 0x102c23382570446 0x18540e881910756 0x1b442b7856d0c26) (w 0x1a6c34f87ad0f92 0x1f7c3f187e90d46 0x157c35788ad0c8e 0x204404e8099011e))) (q (q (w 0x80c3d181ad1092 0x22942b888a90bbe 0x38656585ac818f 0xf7c2b8c0e90981) (w 0x132c21088811132 0x2641e9889509b2 0x2252357c3c5013e 0x1c662c986bb959a)) (q (w 0x1e0445087a30d5e 0x1abe32387df0d46 0xe7a391c3df0981 0x1e256ec25b04ae) (w 0xf344c5497d92fa 0x1fbc345468d8d1a 0x614065810c8d17 0x1304206810e8197))))))) (q (q (q (q (q (q (w 0x7c438c8226881b 0x27404c86af111a 0x31c45087a3035a 0x1abc3d1855e8d5f) (w 0x1c6651f87268d5f 0x134456f498b860a 0x222415a863a95df 0x8b40f8832d111a)) (q (w 0x1abc4568591044e 0x27404c80c71142 0xe62063c7d3035a 0x1abe03e807b06fa) (w 0x2244578c2bd0c75 0x3344b84af386fa 0x2124408808f018a 0x195c391842095eb))) (q (q (w 0x225257bc09f0132 0x2bee1e98af989ae 0x278c25980bf05f9 0x2bfe28184ae95fb) (w 0x2bee3d18afb0abd 0xbe418082cf01b5 0x44a580c05d102a 0x12ca581c3a70416)) (q (w 0xf542af4b0587a6 0xb34167801a960f 0x25ae4b583069613 0x2232585c1db0ae5) (w 0x46419082ff15e6 0x2c361ab865e95e7 0x1c05080db05fe 0x16c35686890d0e)))) (q (q (q (w 0x220457a84b10a22 0x2b341e6889509b2 0x23c02e88150abe 0x2c3e58388491022) (w 0x1ab402d81851605 0x12b400386870d12 0x2124408808f079a 0x19a2581c1b10372)) (q (w 0x2c0c2af4b118d02 0x1b443f1869b0e7e 0x220432687e90d3e 0x18ec162835715e6) (w 0x2c3c458837d1122 0x22b43e989e3160e 0x6c40dd888915f6 0x1fcc06388850372))) (q (q (w 0x2c4e0d687770f46 0x12bc25883cd15e9 0x13fc44e4af5960e 0x1a24356805b0a12) (w 0x2c400384450d0e 0xf3400b80a10166 0x2c4c17f89b701b6 0x2bcc4408af50a06)) (q (w 0x17440a8b0f1162 0x2044047807f00c2 0x2c1c4f181ad1092 0x6c40dd88890f46) (w 0x1fcc06388850372 0x2c0a343c7770fa6 0x1a6c34f873f0da2 0x28432687e30fd2))))) (q (q (q (q (w 0x12c426c888101b6 0xf4c05f8357112a 0x1a1c57e82fd05f2 0x17440a8b0713c6) (w 0x1f4c3d18777035a 0x31c44281bb1112 0x2232063cafb115a 0x1a1e15982c91326)) (q (w 0x1042344c52509f1 0x157a34fc3c907c2 0x282c06343d187a2 0xc8c16482f88d5b) (w 0x1e8e4a987a48da3 0x164445489791141 0x88c11681d10b2e 0x18523f1c09d0132))) (q (q (w 0x261c3e84953840a 0xc124c3c63b0966 0x22340e889b7856a 0x6ec4428327044e) (w 0x195c0d6809d0132 0x2bce26688ac9417 0x1e8c32f4af58d5a 0x22c457ec55f15f7)) (q (w 0x2be2581c35706fa 0x2b7a587c10f0082 0xbfc58183c515ee 0x22640748b0f017e) (w 0x1b340d682cb15ea 0x223419688850f06 0x222419788810646 0x31c34c87251416)))) (q (q (q (w 0x2a9a56fc6ad115a 0x224415e830701d2 0xcbc446888115be 0x1c9450588890646) (w 0x1ab445680c70d32 0x22043438aa69417 0x223418380df0236 0x26417e82b30592)) (q (w 0xc5a56fc1ad0136 0x37c074888d0732 0x1f403d8b0f0d0e 0x2b7c05f84cd1132) (w 0x1abc1c64687910a 0x278c44682f9062e 0x1dd435187d115e2 0x45444a83d30966))) (q (q (w 0x2fc343888109ba 0x17c02e889115be 0x1f8c44281bb1112 0x1a0c31a4115835a) (w 0x19d42ee85e11152 0xb2c17c837d0bb2 0x22140dd8889022a 0x1ab44568a0b0fc6)) (q (w 0x1b3439287af1006 0x17c0d680c70d32 0x229404f809d00c2 0xf4c5008564818f) (w 0x15b208ac4d7112a 0x1abe1f486878bda 0x1a8c3f1c7a10ac1 0x1a843a24a0b8ffe)))))) (q (q (q (q (q (w 0x1d1640483a10d43 0x280208ac0c70229 0x158256fcacd07a6 0x27141754af59346) (w 0x2c0e222850095ef 0x160a587c5170cd9 0x7dc2c34b1383ee 0x162435788a0962b)) (q (w 0x177453c88a08d5f 0x27455286350b12 0x18402f85d9013e 0x2c5e1968658954b) (w 0x31c57a81151159 0x268c4de4b19817e 0x2c7619383189637 0x19ca58fc4a90275))) (q (q (w 0x2a0438b4b218bc2 0x2641938ab29647 0x2a9444a4b25813a 0x140c2a84aa58b2a) (w 0x19cc593c65d0a4a 0x1fdc55288a90bc2 0x1a8c34d87ad0ffe 0x22c42b087a10f4a)) (q (w 0x194c063809f0136 0x140c3344aa5914a 0x1dec35784af0bae 0x1e9c351869d0f5a) (w 0x22541e989bd0f42 0x2294030805f09ae 0x1abe5528653018e 0x22323d6c5dd0c65)))) (q (q (q (w 0x19ea552c0df1446 0x18dc2a885dd0a4a 0x27c04e809b0d06 0xbec58688b09653) (w 0x14942a886550cfe 0x2ca445485e10cf6 0x1dec4f184af0a06 0x1a743e887ff0fee)) (q (w 0x1e943d386a30d36 0xf4c4de88890f42 0x135c4408895019e 0x229404f809b09b6) (w 0x1abc08a8b19018e 0x1a761e984ae822b 0xb9a357c2a50c29 0x259c25f49e39646))) (q (q (w 0x213405b80fe92cf 0x3a425f4b1980f6 0x2ca654087de9647 0x158a595c2a50425) (w 0x6ec53f4b2d8376 0xf6c2104b2f8082 0x21340308815080e 0x2cc604f809900fe)) (q (w 0xf4c25e8991095d 0x1fd43e9499187d2 0x5c2ae4b338f06 0x1f4431d4b35802a) (w 0x1e7c39546a38d46 0xd6419f47d18f12 0x7760ee856e966f 0x193259cc52513a5))))) (q (q (q (q (w 0x27dc4de4abd957a 0x1ec259dc1bb05ca 0x2cfe4028b3d8fca 0x2014393c7e50e4d) (w 0xba25a0c677060a 0x1ddc34e4b43819e 0x201433947778d32 0x158234dc7b10d36)) (q (w 0x2cd43214b458376 0x2d2615a82e4968f 0xb924ddc55b1375 0x273c3f84b4b8376) (w 0xdb45a7c661169b 0x2d4e544867296a3 0x1f125aaca890cc1 0x184c3e2c7ff1002))) (q (q (w 0x1a643f9865c96af 0x26ce4d985aa8d33 0x2c0e00b81391605 0x1ece3e687b30ad9) (w 0xfa45acc4bd0f0e 0x2d76402867696b7 0x1e24f7c9ef0c8d 0x267c18246bd8d7a)) (q (w 0x1ab42b0499f860e 0x191c3bb87e08d5b 0x2d7e29389d28eef 0x25a43ba4b61913a) (w 0x5400c84aa96c7 0x2c8c3e8830696cb 0x2a0c33947d181d2 0x2da62f28b5a96cf)))) (q (q (q (w 0x159c0dd8b011111 0x22140e485bb0cce 0x161c32b859103ee 0x2a7c08a85530afa) (w 0xf7c44684231142 0x12f459184e31322 0x1e343ff87a70a4e 0x1dec40087cd0f02)) (q (w 0x22541e984af0eea 0x136c26b85231102 0x1842818b61115a 0x227402f805d102a) (w 0x199e50684ae8a47 0x1df63be89fd05cd 0x132c45687771129 0x140c2918899154e))) (q (q (w 0x1e063e687ca8a47 0x15fa3c6c5dd0ce9 0x275c3ea47cb83d6 0x17943ffc63b0ce6) (w 0x27f63c0874093af 0x1e1a506c9f30ce5 0x145c2914a9f9336 0x2d861e9840e954f)) (q (w 0x16f225bc3d3096d 0x2e409d4b6b8bba 0x22842a988a496db 0xd52452c5e50bc2) (w 0x1d1c3964b6f8b72 0x25ae15a896a8e5b 0xc225b8c3571439 0x140c4ff4b739422)))))))) (q (q (q (q (q (q (q (w 0x1d6e3f2875a96eb 0x14025bbc2a50749 0x1ecc40345b98b72 0x1b3e3f286ce8f67) (w 0x271a3d2c7e50f49 0x190a4e3c8010bc2 0x25543bc4b7985a2 0x2dee55b88b092ab)) (q (w 0x1de25bec6830c6d 0x140c55b47798fca 0x2be429185171162 0x20544268b088a47) (w 0x1f343d38acc9613 0x2dfe25787a78ef6 0xa9430c4b8187a6 0x2e1606f84c09707))) (q (q (w 0xb925c3ca91095d 0x1efc3644b89856e 0x2e2e03c80ef0d7e 0x22c42918b751159) (w 0x2ccc25e4b8d954e 0x29f42af4b8f8c76 0x1f5a5c9c56d1723 0x1fb435c4b95932e)) (q (w 0x2bc45998b228d73 0x13f41df844495e3 0x5e426443bf89f6 0x2e565ca863a9667) (w 0xad447a4b9787a6 0x128427d4b99856e 0x2e761e98b869737 0x1042527c03d149d)))) (q (q (q (w 0x1f4c31d49fb93f6 0x2e7e2cb8b168fa7 0x243a5d0c2bd0609 0x57c06d4ba386be) (w 0xe1a5d2c2fd05f2 0x12f25d3c06900d6 0x14840364ba988ce 0xe4c4d84bab8a3e)) (q (w 0x1ec651f87b0975b 0x2c4a3d9c7b30ce9 0x2d5c33a4a3f8aae 0x2d5e29886769627) (w 0xe561cb80870729 0x9c40ab89a900d9 0x19c2eb439789f2 0x7dc18e4baf80d2))) (q (q (w 0x2ece15e833e9763 0x1d3a5dac1f10629 0x2ec5a3474f8fda 0x174c03585d48177) (w 0xd340ab89808ba7 0x28643e345d586aa 0x190a4c0c6150cbe 0x92c1a64b478942)) (q (w 0x2ee62f68672976f 0x1fce3fa87f30cbd 0xd325ddca890cbd 0xd325dec1a50346) (w 0x9e41824bbf8492 0x29c6538834c9783 0x18da345c68b000d 0xd3a5e1c63108ba))))) (q (q (q (q (w 0x28d43e44bc58c82 0x2f1e29384bc946b 0x1ad602d879b0d69 0xc125e4c5530b0d) (w 0x9941274bcb8502 0x1ae635c8078979b 0x1b25e7c2430699 0xd3a5e8c5c70b92)) (q (w 0x1fcc3f04bd382ee 0x1ee63fa87b897ab 0x192a38dc7e50e35 0x1f343de4bd797aa) (w 0x18c423d86388f7b 0x2f6e3e2867497b3 0x2ed25eec3fd0b0d 0x6fc2b04bdf85a2))) (q (q (w 0x1c8c2c24be1857e 0x72a391c30903a2 0xac0e441cb8056 0x73601581cc8393) (w 0xf6a1eec02d07b9 0xf40fe43db805a 0x80601e820083fb 0x73a0ffc03d03fd)) (q (w 0x27415841cf8056 0x37601480dc8563 0x4020fdc03d03f5 0xec07f41018076) (w 0x3f601d80fc81ff 0x9da4d8c03f1361 0xe4026425384a6 0x12e01c804a809b)))) (q (q (q (w 0xaba0c6c09b0319 0xa406d4277813a 0xabe04f849e81b7 0x10021ecc02d07b1) (w 0xfc2024401807e 0x100e01f8402880b 0x101a1ffc03f07fd 0x16445924407807e)) (q (w 0x34e01080d2893f 0x123a023c01f008d 0x7c021448f812e 0x11600f80448087) (w 0x12324dcc5571371 0xdc1f8448d812e 0xfbe01b83ee87e3 0x7820f2c03503c9))) (q (q (w 0xd40f141e1806a 0x3be01980ee83c7 0x61a0dfc023037d 0x25415341878126) (w 0x2ac62ab8ab0854f 0x2eb2592c2d31761 0x177c53c4bad807e 0x2c0e2548b0294f3)) (q (w 0x256a05cc0b90175 0x1a3c00340bb806a 0x1a4634880068d1f 0x1a349c693000d) (w 0x1acc02d40078d2a 0x1ac6358805a8d2b 0x1e202dc6b700b5 0x1b0403c46b38d7e)))))) (q (q (q (q (q (w 0x54636d815080f3 0xb1a12ec70704b9 0x1c3c16346b78e2a 0x1b0638882c68d7f) (w 0xec2163c713058d 0x1d2c1d846db8e92 0xec63a683b08e0f 0x18ea387c7d70c75)) (q (w 0x1f6431d47118faa 0x18ee3ed863a8e27 0xec212ec7cd04b9 0x1e7c3c443b18f9a) (w 0x5463cf81508e2b 0x1cd2369c7470da5 0x200436d47358e8e 0x1cc63fa87308db7))) (q (q (w 0x1f4a3a3c7f50f1d 0x1f9438347498fea 0x1c463f287108e0f 0x1bfa376c7ed0dd9) (w 0x1fb435f46ff8fda 0x1b9e3f786e68d7f 0x1d92380c7ef0e01 0x1fbc360474b8fde)) (q (w 0x1aa63ee86a88d83 0x1a3a374c7dd0dd1 0x1efc348468f8fba 0x1a563df86948d23) (w 0x1aaa359c7bf0d65 0x1e6c3b446ab8f36 0x1a4e3cd86928e9b 0x1a03cc79b00f1)))) (q (q (q (w 0x1ce402d40078e72 0xee01d801a80b7 0x6a042c0850035 0xbc00d47399016) (w 0xe601c801a805f 0x6a01ec03d0035 0x20400d403f807e 0x20e041801a8103)) (q (w 0x6a3b2c84b0035 0x21a400d4769909a 0x1e3e42e801a8f13 0x6a3cdc8530035) (w 0x213c00d479f90da 0x1f3642b801a8f7f 0x6a3e9c8610035 0x21e400d47d590e2))) (q (q (w 0x1f6643e801a8faf 0x6a3edc8590035 0x21d400d47dd90ca 0x3e007808c8037) (w 0x232008c0110119 0x203c04640138026 0x11e0188046811b 0x112021c0310085)) (q (w 0x24402340458062 0x10e0488042808f 0x132022c0910089 0x9c025404d804e) (w 0x1ce600e87388097 0xe2017c80d005d 0x204c3b24039804e 0x1da640a87688ecb))))) (q (q (q (q (w 0x1e22046c8150119 0x209c3c747899066 0x1e6e40d879a8f1f 0x1efa3cfc8370f3d) (w 0x207c3e647bf902e 0x1f4e41587d28f9b 0x1f5a3eac83b0fa9 0x211c3ec47d79086)) (q (w 0x1f6e41187da8fb3 0x6a3eec82f0fb9 0xad45f0401b907e 0x1fb60dc85608fcb) (w 0x170a3f7ca3b073d 0xf0a3fac5bb04ca 0xadc5a548018882 0xbec13681c89017))) (q (q (w 0x6ec4e0480f85fa 0x16ec3fa85da902b 0xfc01e85869067 0xd8c51288149077) (w 0x161c20c85a49087 0x97c2de44198afe 0x212e07c8316908f 0x213645f80e911f5)) (q (w 0xbec18082cd0391 0x190c0d082f8909f 0x15542be4853859a 0x21660bd80fe90af) (w 0x21762ad82cd0c85 0x2186015802905f9 0x15f22efc5df0b51 0x2f442dd48658b16)))) (q (q (q (w 0x92c5e885bc90d3 0x21c60fa858690db 0x21d614782930355 0x175243cc0410429) (w 0xd7c1cf487d8496 0x8f611e85be92b7 0x28b42dfc3591015 0x27061ea84ae9017)) (q (w 0x11b41f880070ea9 0x1c842df4007806e 0x200a516c2b70c76 0x200c33b4a3b8e92) (w 0x2ec61e683f09697 0x16fa5f0c2b70e91 0x443c44be38e2e 0x227644e8013001e))) (q (q (w 0x972091c12312e1 0x6e41ad829f0462 0x2f9615e8a3a84bb 0xffa5f3c5890cb1) (w 0x17b43ff4be98906 0x2fb6350880897d7 0x2b8a5f7c38b15ad 0x6440f24bf183b6)) (q (w 0xc5a5f9c2150426 0x2a144a44bf581ea 0x7544ac4bf791ba 0x21ac4be4bf983b2) (w 0x33c4594bfb913e 0x2ffe2f0867497fb 0x2702600c5fb0af9 0x17cc33a4c038a0a))))))) (q (q (q (q (q (q (w 0x301e1e988e4980b 0x13ea604c9610cd5 0xe5e3368669072e 0x2e22517c27f145d) (w 0x10524e2c1bb138a 0x1041094c0b8082 0x4c007803c981b 0x304606882e6981f)) (q (w 0x16f21b0c2b706c2 0x12ca609c55b0482 0xa041064c158192 0x47427d4c1784f6) (w 0x24404a82149833 0x7dc1fe8c0e9837 0x1f8e35187e2983b 0x93260fc77d0961))) (q (q (w 0x114c2594c218346 0x2b5c0c380cf0962 0x50414f86b90dba 0xe7c0b5827f08ea) (w 0xcf433a86770742 0x27c4501873d067e 0x1c5c38f8a490e5e 0x294a36ec359056e)) (q (w 0xf4c2084a538b16 0x309606681129847 0x309e47685e111dd 0x30a647785e511d5) (w 0x30ae2978a8314d5 0x28aa616c4730979 0x266c3874a2b8a5e 0x30c606484b0985f)))) (q (q (q (w 0x12fa619c5ed127d 0x443eb40a38146 0x30de008879a986b 0x1f3261cc6d7024d) (w 0x222400780130022 0x30f61e784149877 0x197a4b6c1db12d9 0xaf4183436586ca)) (q (w 0xf7c2098892987f 0x255c38082389883 0x3240b58a2e9887 0xadc173833f067a) (w 0x31160fc8586945f 0x13fa623c6b30dc5 0x1042084c4982ee 0x139422684e69897))) (q (q (w 0x313e2ad8642989b 0xb543214c5185a6 0x312427c4c538952 0x31561ac8a849893) (w 0x1d5a62bc3630cbd 0x311c0c34c599502 0x316e1f084bc988f 0x15ba62ecc59081d)) (q (w 0x76c5d04c5f83aa 0x9ec140821298c3 0x296c4a9856098c7 0x19241ac8bf692a7) (w 0x1c8452487eb0e7a 0xf545964bf78b7e 0x123402d877298cb 0xdc01984c098cf))))) (q (q (q (q (w 0x31ae0dd8c1a98d3 0x185a636c5eb0ce9 0x1c3a30bc097012a 0x2fc2594c6f932a) (w 0x157c5348b2098e3 0x14f429d8c0e98e7 0x31de3b6848c98eb 0x6d40de816b1885)) (q (w 0x1cc456d833d067e 0xadc32487e11492 0x19d451985e106b2 0x236c504867718da) (w 0x2fdc441885111ba 0xee423e83fe95b7 0x1b0e361853297ef 0x308a621c0cf1609))) (q (q (w 0x9c41c34c798082 0x231436e8ab898f7 0x20f4453835909b6 0x315236ec2b710e6) (w 0x1b742df8a490e7a 0x154423b82ae8dbb 0xe1c0ab815d09fa 0x19a43368ba704e2)) (q (w 0x1b7456d4c558a2e 0x136c55c88b28dbb 0xd6433b88050e36 0x280c3894c7d856e) (w 0x149c62a88d498ff 0x149426684d711a6 0x1b7446f867f18fa 0x1ff236ec33915b6)))) (q (q (q (w 0x14bc49647358e6a 0x25c04a861895b7 0x31f6369878a98ab 0x1fc2640c7850981) (w 0x210c36e4c839392 0x17a41f28b66990b 0x192c4d082e696cf 0x1c443fb49a1819e)) (q (w 0x1b7415b8c57190f 0x3226340866c8dbb 0x224a645c52b0ce5 0x323604b8091082a) (w 0x29aa647c5fb0afd 0x4c01d4c918a56 0xf244b84c938022 0x30c15d82e6992b))) (q (q (w 0x7c419382288187 0x32661f084c0992f 0x326e2aa85570fa9 0x6fa07ec17301f9) (w 0x53c35a86eb12be 0x185c12d819108a6 0x296c4a9865d0cbe 0x1e042b0855f14c6)) (q (w 0x201c3d28b3d1432 0x254e2f288051006 0x19d264ec3230629 0x1d224a9c5e512a6) (w 0xdcc32f4c9f8572 0x30062a98c009943 0x1c424b7c1b512dd 0x1e942b04ca38572)))))) (q (q (q (q (q (w 0xdbc2288c66994b 0x329e32f865d06e2 0x32a61b88185074d 0x32ae3578a450f8d) (w 0x3292656c5e10abe 0xa345e64caf8376 0x8da658ca3106a6 0x184a13ec27d032e)) (q (w 0x98c1aa4a35946a 0x263c3924cb3869e 0x32d63a48724931f 0x1fdc65bc7a50abd) (w 0x33c3be84b29973 0x1dd44b483068efb 0xe0c1c2806c9977 0xfac1f68958997b))) (q (q (w 0x1e2c3968308997f 0x3a41f485711983 0x29d42094cc383b6 0x130454f857294eb) (w 0x1a403385d8998b 0x33260de8560998f 0xf54665c3cd12e1 0x6d4667c0d1199b)) (q (w 0xffa668cc31037a 0x15fc2c38cd38b1e 0x335e293867699ab 0x135c3e94cd993e2) (w 0x337629387d099b7 0x278e06789e31645 0x337e38987150ae1 0xacc26b8b971055)))) (q (q (q (w 0x289651282e699c3 0x604671c6530aa1 0x31f663e810e99cb 0x1e6a673c2a50419) (w 0x2c0048597165a 0xa141584ce9801a 0x9c0158229045a 0x1fcc39e4ceb80ca)) (q (w 0xd7c152895b19db 0x33c6522855e99df 0x33ce0ed8ba10e4a 0x15f42c1860303f5) (w 0x1d0e3af874299eb 0x46a67bc9d30fad 0x6ec57a411b8302 0x33ee3a487e099f3))) (q (q (w 0xfdc41b4cfd8566 0x1f5c67e864899ff 0x34005800919c2 0x33f632387d699c3) (w 0x272a529c5fb14a5 0xacc3a449cb8bba 0x1664566882a9a03 0x341612485bc9a07)) (q (w 0x2d9a683c4cf0fb9 0x2f2c30a4b678a5e 0x52c2584d09853a 0x5142584d0b829e) (w 0x343668583a10292 0x343e2278451095d 0x34463f08a45160d 0x344e1d28147073d))))) (q (q (q (q (w 0x34562f4852f0cf1 0x2f5a68bc5030961 0x11c0874d1986ae 0x34761d6842a9a37) (w 0x2e3a68fc50f0cb9 0x1a5439b4d2187d2 0x192c59484c08e6f 0x348e07283069653)) (q (w 0x19da692c4530cb9 0x34a61838d2782da 0x25ea695c5f10d71 0x7ec2c34d2d836e) (w 0x34c62f085aa9a5f 0x1f64699c67f0cd9 0x2c004835706da 0x29042064d35801a))) (q (q (w 0xb9c38b871f1502 0x345a206c0cf0efa 0x3a415a8d351976 0x133441780cf1046) (w 0x32ec2068cda9977 0x24266882f01d2 0x208c15a800d0016 0x1c6c3fb8aba9977)) (q (w 0x132c3e94d3585ce 0x19dc51986c29a6f 0x34ee15a89509a73 0x2c4118cbb0fae) (w 0x1a3a65dc009001a 0x343c61e4d3d879a 0xf9425e4c3d92f6 0x28dc1d04d3f8a5e)))) (q (q (q (w 0x34b40214d418c96 0x12bc207841108a2 0x204c00e83c707c2 0x6cc0218c3c9a5b) (w 0x74696868b035e 0xb940648813101a 0x1f9c524875d05ce 0x159a0d7c64d0fc2)) (q (w 0x25ec1e784b305c6 0x204c00e81af06d2 0x19343f089f9148a 0x30461b58c10835f) (w 0x1a2c1b481b305c9 0x103c1e783c70d62 0x12f4260846901d6 0x1a9435486b907ca))) (q (q (w 0x204c406801d035e 0x2a043f3875d1056 0x1f845248c110fbe 0x32ec40b84d90c9a) (w 0x3400580090fae 0x2d820d9c823056a 0x255c1f284bd08d2 0x20ac409880d0366)) (q (w 0x1f7c54087e70eba 0x32ec40b84d90c9a 0x3400580090fae 0x1b8435481ae8367) (w 0x2f041d281870dbe 0x1a846088aed0366 0x1f7c3f58a4912d2 0x1364415864d0fc2))))))))) (q (q (q (q (q (q (q (q (w 0x3400580090fae 0x208c65d8817056a 0x6ce1b6839e835f 0x6ba1e3c5271681) (w 0x6be65d881709b6 0xf96283852716a1 0x341a354c2950735 0x24006800b035e)) (q (w 0x15b20d7ccbb102e 0x9241aa46e188e2 0x2d860f7858496a3 0x19825e0c5070961) (w 0x2c1c4bd4c3d8a0e 0x12ba683c9571977 0xd5c17f4d2d879a 0x351607483089a87))) (q (q (w 0xac6a3c37d05fd 0x1c8a6a4cce10052 0x2b52391c7270f0a 0x12fc28184890302) (w 0x1c542578c0b0222 0x1cac4fc875d1482 0x1ca602087250e52 0x20ba56ac4cd0fb9)) (q (w 0x20143c284cd1646 0xbf419787bf0cee 0x207c67080290056 0x34004800b035e) (w 0x316464c4d4b9046 0xb0435e868f0d3e 0xc2418381d303ae 0x20ac02083d30e52)))) (q (q (q (w 0x3a4297853109ae 0x1954409880d003a 0xcbc3df832d0f36 0x3384014802b05fa) (w 0x2400581af103e 0x2b546a58823001a 0x2b5600680090016 0x20aa6a5c1d10611)) (q (w 0x4143ee84cb160a 0x206c19587bf01d2 0xc1c1cf83a1054a 0x1fac4fc89690d42) (w 0xd5c15e87e10fbe 0xbf417f88270ca2 0x3384014802b1a92 0x1f5c41181af103e))) (q (q (w 0x34005800915aa 0xac68c82fe820b 0x6bc40f8ce10052 0x2b543eb81050fb2) (w 0x416006800b0012 0x3384014802b1a85 0x35360d78d19903e 0x2456a87770fad)) (q (w 0x1f626a7c00d0016 0x119c2474d519a92 0x355620a8d538822 0x2e843c78bd71aa1) (w 0x1f7c4b481af103e 0x2456a87d70c96 0x6be411800d0016 0x1c2c15382051379))))) (q (q (q (q (w 0x746a7814912f6 0x1f8452281051026 0xe7c0d782790742 0x192c3f586a11a9a) (w 0x2c0048ad50fae 0x95c2b04823801a 0x1a841cf87e1148a 0x1f5c6a6864b0fd6)) (q (w 0x34005800915aa 0x353c1e888229a9f 0x1f5c32587e1148a 0x34005800915aa) (w 0xac2cc82269047 0x8142b04d4f804e 0x7446a7879b1aa3 0x2914082883f035e))) (q (q (w 0x35341cf82990fc2 0x1f5c32587eb0d42 0x2c41187d315aa 0x1d22082c00d0012) (w 0x132c3ee41af8582 0x1f844fc8d0c9047 0x2b5632587eb0d42 0x1d226a6c279073d)) (q (w 0x286439e4d4f8576 0x3566676839e9aaf 0x356e152836d1301 0xac26aec29103f9) (w 0x5a433b4d5f850e 0x358e17e881e9ac3 0x7c45da8d5f0445 0xc4c08d83a29acb)))) (q (q (q (w 0x46e0828029004e 0xac64bc591192d 0x19a26b3c105004e 0x1a0c32c4d698cfe) (w 0x218667088609ad7 0x35b621f85fd0b75 0x74441783e91989 0xc5c18a80df01ea)) (q (w 0x12fa6b7c10519c2 0x1fdc4af4d718a4e 0x35d625987791ae7 0x136c3df8d77819e) (w 0x3443087cd07a6 0x2466d800b0012 0x1e7a6bcc00d0016 0x2cbc40d8d6714be))) (q (q (w 0x265437c8ce90036 0x12cc3ba877b137e 0x20ac41780cf07a6 0x136c26b84cd0f7e) (w 0x35e43ec867f0cb2 0x2c00488610f9a 0xac6b2482f801a 0x4146708065004e)) (q (w 0x33a60e88a5a965f 0x9c0158d5f0446 0x1e7c3f3899b00ca 0x24005860f165e) (w 0x33a418a4d65801a 0x3384597879f1aca 0x19443f3899b020a 0x2c004882f0fae)))))) (q (q (q (q (q (w 0x1e6a597c60f001a 0x1f845228b2f168a 0x2441787d70ca2 0x2cb2597c00d0016) (w 0x340c40d4ce987a6 0x2914597883f168a 0x20bc3eb86510fc2 0x358c006800b0012)) (q (w 0x20fe67080290056 0x19403182fd071d 0x18e67080290056 0x7443cf83df14d9) (w 0x127411481f10842 0x2b3467c87d31036 0x41401680270056 0x192c3f08a45107e))) (q (q (w 0x35243e6882f0fae 0x1960058009001a 0x8b4597c299073d 0x18e03280629a07) (w 0x130453680df1519 0x1082032c10519c2 0x2a360168027093a 0x7e41fa83930119)) (q (w 0x37c41b83170632 0x2a341ef84c100ca 0x2a0441f810519c2 0x20bc3eb864b0fbe) (w 0x2a36006800b0012 0x7c43cf83e900c9 0x20ac674881b0452 0x1f7c5228a81151a)))) (q (q (q (w 0x414013864b0fc2 0x1f3441f882f0fae 0xac670802905ee 0x18c0058009001a) (w 0x205c08d8d6e80cb 0x26f450980cf05c6 0x7c4116879f0532 0x1a84674881b0452)) (q (w 0x19443f087eb148a 0x414013802b07a6 0x2c004882f0fae 0x23208dc83f001a) (w 0x23608283930722 0x1943ee811b1a6d 0xac03182f70f9a 0xa4006800b0012))) (q (q (w 0x1a84681406399c2 0x192c4e287eb1036 0x20bc3eb80270056 0x21843e68359107e) (w 0x209c0058009001a 0x192031c06300cb 0x37c1fa8317011a 0xf7c52e84c1106e)) (q (w 0x1f7c540810519c2 0x6c32887e71336 0x2441787d700c6 0x1862032c00d0016) (w 0xb401384210912 0x33fc3ee4027854a 0x9c1ef806514ba 0x19443f387811336))))) (q (q (q (q (w 0x18c00d8ceb0f36 0x2441787d7107e 0x358a013c00d0016 0xac013882b0236) (w 0x25da013cce10052 0x203400e82bb0572 0x18e4a9801a805b 0x19da032c52f14d5)) (q (w 0xb456b408d8a5a 0xadc50f411b879a 0x20ae1ac8d1885ef 0x31e2417ca451379) (w 0xf342af483787d2 0x44410483a4907f 0xa7c0dc820c8413 0x39c29484be841b))) (q (q (w 0x21866a087d68a53 0xbaa4e2c5271581 0x346a546c369037a 0x25ec4bb86a701c6) (w 0x204c406801d15ae 0x11c0c2811299d7 0xf3401686a515ae 0x7425983d507a6)) (q (w 0x208a016c0cf1026 0xf4c1e687d319d6 0x30440da8a1307aa 0x27e4524802d05d2) (w 0x33c006800b0012 0x9c1938cfc805b 0x340058009020a 0x1fa4520802c9047)))) (q (q (q (w 0xb640d88230fc2 0x336a08dc3d50235 0x34005800907a6 0xb6c0818203066e) (w 0x33a240dc02d004e 0x12ca500c3d31402 0x158a40dc0cf1036 0xba4175836b0236)) (q (w 0x1dec3bf89950e42 0x7401681bb1036 0x336a016c0cf1026 0x208c3cd83371402) (w 0xb45468a490fc2 0x9c006800b0012 0xb606782db0206 0x154208dc58d14b1))) (q (q (w 0x149c590481b8c3e 0x284e0b980fe9047 0x3524413882b073d 0x1f5c32887eb0d42) (w 0xc7c3cd829f0646 0x414013802d103e 0x336e006800b0012 0x1f64675c36f0cbd)) (q (w 0x19443f08a1919b6 0xb440f83230fae 0x2c0048027020a 0x2f5c3eb4cdb801a) (w 0x414016881f0646 0x2c00487d9004e 0x354c6054cfd801a 0x350c67e4cff8082))))))) (q (q (q (q (q (q (w 0x207c67080290056 0x11ac2464029805a 0x2419188608057 0x209c415800d0016) (w 0xb440f80291a92 0x341a430c027020a 0x28cc33a839f04f6 0x2914409880d003a)) (q (w 0x1a843ef89f10fc2 0xc8c3eb86510fd6 0x336c006800b0012 0xa46a488271056) (w 0x207c43081850306 0x760138105005a 0xa62a986071a09 0x1e6c1948cf90fad))) (q (q (w 0x205c19087cd064a 0x2c0828027003a 0xc5a004c009001a 0x33c500400b81f6) (w 0x6d415c82e8801b 0x9e0d88970803b 0x119c260402d8372 0x1dcc347848d01c6)) (q (w 0xaa082c05b0d62 0x82c34786150ee2 0x524086811301c6 0x38c4b8402b820a) (w 0x82c089810f0292 0x6e40d8802b0c32 0x5a4086402b8ac2 0x9a082c0e7097e)))) (q (q (q (w 0x12fa013c5610fda 0x1082406c4c108e2 0x1602409c49d0b16 0x25ba2c0c5530bf6) (w 0x19e240bc3d5079a 0x2f243cf481f8a62 0x2eac33648278bca 0x1da44b083850cfe)) (q (w 0x722415c0090b9a 0x218617d82ff065a 0x17742f2883b0f3d 0xf401f882692df) (w 0x242e2801b0bba 0x209e41587d7139a 0x28320acc1590279 0x244b7482b8a4e))) (q (q (w 0x28360ab813a92df 0x19ca66dc2690561 0x268c2af4ce18a4e 0x334666884b09347) (w 0x25824c1c0091305 0x2403649618012 0x26be00489ae80db 0x290a4c2c0091309)) (q (w 0x245564a438012 0x2e960048ba4955b 0x17525e8c00917a1 0x245d545d58012) (w 0x20ee004883a9757 0xf201fc009007d 0x24042403d8012 0xee004803a810b))))) (q (q (q (q (w 0x21a2040c0090101 0x2404148698012 0x21f6004887c8107 0x303a436c00910d9) (w 0x2460e4c0f8012 0xe5e0048396983b 0x324a604c0091811 0x2463a4c938012)) (q (w 0x260048cbc98eb 0x2e9265ec2a312f9 0x242267ec2fd0166 0x2302681c92718c2) (w 0xc1418381db01d2 0x5e407f4d039a06 0x341e32083150632 0x44009800f0f7d))) (q (q (w 0x2dc42c47bf9102 0xc142ee8a96816f 0xafc3474a978cea 0x7dc01f4d19835e) (w 0x346e2bf857d07e6 0x28cc6b0827b12ad 0x4c3ed4d378cea 0x35064468011001e)) (q (w 0x16346a1c1ef0afd 0x354e3d285629a93 0x358e4b083850cd9 0x19b433483811485) (w 0x290c1bf866a9acb 0x359e6b285211756 0x35be231816300d9 0x17526bcca810979)))) (q (q (q (w 0x156c2d8826f12fe 0x35ee138806c92ff 0x35f61bc837b00d9 0x35ea6bfc2cb05f2) (w 0x35ee17e82f902be 0x36a6c0c24b0b81 0x357418b4d83802e 0xc9c32c4d5d8632)) (q (w 0x23d26c3c5971b0b 0xb2c1648d8986be 0x363637981e09b17 0x190a6c7c9531151) (w 0x1a441634d918596 0x28a64f88a288d23 0x264a6c9ca3b19ad 0x30ba6cac7490e4a))) (q (q (w 0x4e427f4c2f857a 0xede1db83da9b2f 0x2b821edcd570741 0x36661e987a91406) (w 0x2be46cc84db1101 0x166c5a2888495f3 0x2be42ac86bb1662 0x366e06385609b33)) (q (w 0x154c6cc8aef0abd 0x452577caf91b36 0x2be626688990aa6 0x22542cd832d0455) (w 0x1abc1f481d1110a 0x2cf43c08a5d14b6 0x229433a8805100e 0x2be4450809d0132)))))) (q (q (q (q (q (w 0x2bbc44484cd1132 0x2cc41de8420914b 0x27c04e8b7c95df 0x16bc34186389663) (w 0x133444c81151662 0x2294454809f013a 0x226441b88808b5f 0x1ea43af84cd09b6)) (q (w 0xf4c57c88a10abe 0x22a42d78597110a 0x165457745af914a 0xedc2d7889509a2) (w 0x22a404f809900c2 0x19722d7caf9114a 0x2ce445648a58a0e 0x151c31a4aef8b5e))) (q (q (w 0x22b40638af495f3 0x2f0444e4b318b5e 0x1fc05f80b109f6 0x2bbc31e807d00f6) (w 0x16bc57a88ac96fb 0x366e31e89989b33 0xe346cd8c3d1139 0x36640d682ff06ae)) (q (w 0x1ec02f805d00fe 0x2bbc32d863f00fa 0x1f844fc8b7d1432 0x1da42d788ad0c8e) (w 0x17e59885590ab6 0x12cc288850f1995 0x23c408801d0962 0x205c6cc4aef9092)))) (q (q (q (w 0x2124047881119e2 0x28646508aef01a2 0x191c3f089f91492 0x17c61d85af115a) (w 0x156c2ac87690142 0x1f403d807f1662 0x2bbe09c835280bf 0x16bc4568b7500bd)) (q (w 0x2dd62e28b1080bf 0xd5c0828cbd073d 0x222406a82f91102 0x12c42598453102e) (w 0x21240478811017e 0x4160508d0d0c7e 0x157c40b82fd1111 0x34340508561020a))) (q (q (w 0x1ab42f385590ed2 0x166410b821b1152 0x7440d3856f03fa 0x2124047807d1022) (w 0x27e452285690c7e 0x1a843f48a410fc2 0x1f7c54089dd0fd6 0x22b432387e71336)) (q (w 0x343440b41058b5e 0x2df6424808f1022 0x1ec111831f0735 0x332e04e809900fa) (w 0x36664428d0d0059 0x20445be88891996 0xf341ea8849011e 0x15643b480a1035a))))) (q (q (q (q (w 0xc225bec0c70ab6 0x2c8c07485310176 0x2044111832b1102 0x25a404e8099011e) (w 0x266c3ef8a8113ba 0x22b444c86470fce 0x23c4088d990b5e 0x1a843f089f91092)) (q (w 0x16bc45686470fd6 0x15643b480a1035a 0xb9a04ec0c70ab6 0x205c15a84ad029e) (w 0x223404e8c3b19a2 0x1da40508b7d063a 0xf34063855b0ab2 0x1fc2af856107aa))) (q (q (w 0x23c03e807b1022 0x27e4522863f1092 0x1fac35087e11492 0x4142d788ad0c8e) (w 0xef4203409d9132 0x227405a84fa8143 0x156c6b885590ed2 0x37c25f85250d5a)) (q (w 0x1f403d8421013a 0x2a9c31e809f0132 0x1841db805f1162 0x1f7c54087e1148a) (w 0x16bc45688990c8e 0x1aec03f85690142 0x22b432387e1148a 0x100202fc4cb0b5e)))) (q (q (q (w 0x17c35d4061877a 0x22b432387e1148a 0x2bc5d2405f8b5e 0x154c598409985fa) (w 0x311a02fc05f1142 0x23c2f583a11a1a 0x27629785311092 0xe84686829d188d)) (q (w 0x286424808f073e 0xa8c69b81851975 0x2044440839f0742 0x1f7c4f88849011e) (w 0x1f8452287eb0d42 0x27444c40c78c8e 0xd5c0638103099e 0x1fac35087e113f2))) (q (q (w 0x27655386710c8e 0x161c2be821b0b49 0xdf41cc8a22818f 0x37c44680cf1112) (w 0x280c25f8b230966 0x1ec3d087a91502 0x2c3c1e9855f00fa 0x149403d807f0a86)) (q (w 0x27c04d8aa70aa2 0x136c44084d7112a 0x2b7a082c4cd1132 0x11c08943b7819e) (w 0x6ec34581490d4e 0xbac00e83cd102e 0x38c0678acf0966 0x204444a84d91102)))))))) (q (q (q (q (q (q (q (w 0x29244fc8849011e 0x11e3f48a410fc2 0x2a9c2a88525139d 0x22b44b1809f0136) (w 0xb8c0504105820a 0xb8e22084f88143 0x222417f86411612 0x2fc0d680a1080f)) (q (w 0xf4c58281030ace 0x27e425c889509be 0x291435687eb0d42 0x28645686470fc2) (w 0x101e05f80cf080d 0x264c2898d190f25 0x27e442488111a1a 0xb7402380ca8b5f))) (q (q (w 0x30ec3a482bb102e 0x16bc446831f008f 0xf541e6802b110a 0x6b420384b30962) (w 0x196c424808f1022 0x25a43f3878113f2 0x1fa452087df1502 0x291435687eb0d42)) (q (w 0x220420486470fc2 0x227433280a109b2 0x1ec03e807f0a4e 0x149445485310a5e) (w 0x22b4553868113a6 0x22b457a81050cfe 0x36a015c1050cfe 0xb2417d86430952)))) (q (q (q (w 0x11a065c05f00ba 0x157c2b081ad1602 0x2904424808f1022 0x191c3f08a450fd2) (w 0x28426c88810812 0x1fc293889d0cca 0x14c4297807b00fa 0x1a044e985251152)) (q (w 0x41433f88ad154e 0x27433a402b8056 0x22a432387df13e2 0x22b434089d30056) (w 0x1aea015c1050cfe 0x19343f08a450996 0x22b401580479132 0x184a015c1050cfe))) (q (q (w 0xe7a04ec46908ea 0x36c17f40a186de 0x2b32082c641094a 0x16be3f08407948a) (w 0x11c57946ad8ca2 0x2b4445840479132 0x10453f46bb8056 0x258e0158b7a8f27)) (q (w 0x225432384d71159 0x19d235dc6bb12c6 0x1944ab89638bee 0x2662032c849011e) (w 0x27c451549cf8952 0x11d461649dd9502 0x39c29884be9457 0x29fe06782ea81cf))))) (q (q (q (q (w 0x25ec553c36f17ad 0x143c288808f1022 0x2b4601588b10d76 0xd7c25489991121) (w 0x17742c5839f1a36 0x255c33a88a104f6 0x151c26f8ad100ca 0x2124047868501ce)) (q (w 0x227428184b900be 0x1f403f86bb0a0e 0x2a044f8864500f6 0x192c3f586a10fbe) (w 0x11c01588b11102 0x11c32587df13ba 0xac5eb88b080cb 0x60c10481e29333))) (q (q (w 0x1bcc4bd89570612 0x204418382bf0d6a 0xc22104c08f1092 0x34641f5820913ca) (w 0x26641b786b1060e 0x223407484c1101a 0x2a0452086a100ca 0x1fa43f589f112d2)) (q (w 0x204432587e10fbe 0x11c4408849011e 0x22c435d850f0a22 0xd5c06540658056) (w 0x22b43418d8e8197 0x266601588b100ca 0x227419180cb1ab1 0x1f403f86bb0a0e)))) (q (q (q (w 0xa9401588b100f6 0x2664450849f110a 0x19445686831152 0x257c65787f68197) (w 0x22140658c3b13cb 0x22c44cc88a1093e 0x1ec03e807f0056 0x264a065c065115a)) (q (w 0xdb415a898f931e 0x17941044999819e 0x203433a8d4d0546 0x1e0c4018309073e) (w 0x3a436687250e7a 0x129c32142098fe6 0xbfc0cf876915a3 0xd3c1a6813901b6))) (q (q (w 0xd5c1af88910596 0xe6c4cc88890412 0x1a0c45480cb111a 0x143c44e8065115a) (w 0x1fc35d85110a0e 0x17c03e807b00ba 0x11c440802b1162 0xd544e1839a80cb)) (q (w 0x1f403d819f033a 0x68c1aa40cb8596 0xc8c2c182098736 0xffc06582fd0cae) (w 0x2c6427980db0ed2 0xb2c32184a9094e 0x150c02f807d00ba 0x12fa02ec07f00f6)))))) (q (q (q (q (q (w 0x20143c28b23154a 0x1ec02e83990cee 0x149425c888100fa 0x127c500888480bb) (w 0x30ec0678999111a 0x1fc03d807d00ba 0x22542928b691142 0x148c26b85511102)) (q (w 0x11c032809f0136 0x197202ec02b1162 0x2c9c33b405f8a06 0x1f843ef8a1913e2) (w 0x26c02e88ad0c8e 0xac4588065013e 0x1624600811480bb 0x135c44a8ac11142))) (q (q (w 0x28e425e83df15a6 0x17445488050f0a 0x1945c685510a4a 0x19dc023809f0136) (w 0x26c5c685510a4a 0x32f2023c065013e 0x61c1d2405d853a 0x226203dc6e300cb)) (q (w 0x1f60238531099e 0x274a03fc4db008d 0x1f603f88ad00fa 0x26e28783cf095d) (w 0x23c4088aa715ad 0x1fc456802b1162 0x32e1b78bd4813f 0x19d203fc07f15a5)))) (q (q (q (w 0x1ae43718187152a 0x204404f80cb0d2a 0x1f40818849011e 0x22c43ef89dd13e2) (w 0x11c26788990056 0x1f603f87eb0d42 0xdc4047c5110cc1 0x27e404d807c813f)) (q (w 0x1fc3f08a19013e 0x22c402384d9112a 0x1a643c1402b8056 0x1f60a483a0808f) (w 0x100203fc5c50cd1 0x2f6c35740cb8772 0x15ba0a4c5e1022b 0x148e0ed849f8f62))) (q (q (w 0xbe235dc19d0391 0x197c2b08357035a 0x1da61648c9c8dc7 0x199a12cc259054d) (w 0x2d5433a481187aa 0x220615a89929093 0xc520c8c1910ac1 0x27e4257488583d2)) (q (w 0x223612585bc9113 0xdda448c0bf0601 0xdf433843778e6e 0x22560cf81c88e6f) (w 0x2892100c1a50401 0x744507489986da 0x6960d281fa9143 0x2a12454c32b05f9))))) (q (q (q (q (w 0xd8c51248ad86be 0x26400a8d5c9163 0xc62507c2c9174a 0x2a5616480f50642) (w 0x1dfa552c19d0b05 0x4460746d38da6 0x293e0158a4e95a7 0x3c00980111075)) (q (w 0x2d45094af38056 0x2a865508af29427 0x1e7a580cab711ed 0xac008800f0026) (w 0x2c662a98c9a9613 0x32a07ec0b501f9 0xa2c61040cb88fa 0x2cc62ad8d80964f))) (q (q (w 0x3522438c55710e1 0xebc0034b558c06 0x2dee41a8bfa800f 0x1b725bec03517f1) (w 0xdc65f46dd85b6 0x205e0118816971b 0x1b2016c0230059 0x212a5eac02b02aa)) (q (w 0xad44f1484b85aa 0x2f6e1018c8493c7 0x2b4a54bc2bd152d 0x2fe61498ad38056) (w 0x1f625fdc1791361 0xac0088013001e 0xd540d181fc981f 0x7b418a4c21864e)))) (q (q (q (w 0x32163ad840e985b 0x326e015800f1925 0x23ba64ecacd11c9 0x6ec4674cbb9576) (w 0x32fe22b8444997b 0x332e47182bd11c1 0x33461e983e91725 0x29da68cc5ed0a45)) (q (w 0x17b45c94d1b969a 0x8e60cd82389a93 0x19726a6c4230b51 0xf4c5c94b5396a6) (w 0x36060f582289727 0x29da6c7c779095d 0x27ea6ccc6751512 0x97c13b49fb8082))) (q (q (w 0x254c4774d9b8c62 0x367e5a6865c9b3b 0x2f2346c2c50d19 0x3dc0404da182f2) (w 0x368e2cc863881ef 0x1ae437487e51a11 0xe7a684cad70d62 0x29da6d2c36f0546)) (q (w 0x17b44764da79432 0x36ae09883529b53 0x36b61ff801701fd 0x15fa4eac59313a9) (w 0x4ac27d4daf8b22 0xac21c806d0a32 0x6421e824e9b63 0x29e454f84c29b67))))))) (q (q (q (q (q (q (w 0x358c33444c387d2 0xa3c1264a9f8056 0x209a126c5c10b76 0x358e015800f0026) (w 0x36d62f2869b14b5 0x19e633c8b3f0add 0x270c19180af101d 0x13026dbc2d5002a)) (q (w 0xa4c0fd4c5d98ba 0x1e844b483049b73 0x36ee0ed81bb0ac6 0x15fa5e9c17d17a5) (w 0xac18c858317f6 0xac0098c3697f7 0x187630e881a986f 0x1b44c2843509f1))) (q (q (w 0x16f240dc02b094e 0x1e6a6dec02b12c2 0x29da6dfc5550aae 0x9bc1804d579aae) (w 0xac6be4dc184e2 0xac0098c349afb 0x370e13782fe986b 0x371601580090cd6)) (q (w 0x25426e3c26d0399 0xfc2c24dc9856e 0x2b4c00780130022 0x335c49c4dcb8056) (w 0x18041fa85849b9b 0x5d40ac4dcf8b16 0x260a0acc353069a 0xac4b049838056)))) (q (q (q (w 0x1b6015806c92c3 0x1324d8c02b1361 0xac025404d8056 0x26be01589ae8097) (w 0x290a4c2c02b1309 0xac5564a438056 0x2f460158bd0955b 0x2eaa2eac02b0ba9)) (q (w 0xac5d64bab8056 0x4e0158012975b 0x42007c02b001d 0xac43440118056) (w 0x21f6015887c90d3 0x3072436c02b10d9 0xac1cb4c1d8056 0x30260158c08872f))) (q (q (w 0x31d2649c02b1925 0xac0044c758056 0x35960158d648013 0x35fa6b3c02b1acd) (w 0xac6bd4d7f8056 0x35be0158d6e9af7 0x29ea015c02b12fd 0x74c182497f8bc2)) (q (w 0x28cc3b141d3857e 0x149c5ad47638cea 0x26ce4d9865e9ba3 0x176a6b3c6811acd) (w 0x16f44c1827108b2 0x25f26e9c63d1376 0xdfc0364dd5884a 0xe0c17f4dd78702))))) (q (q (q (q (w 0x426ecc641038a 0xcec2d54247848e 0x201440187b90e22 0x15fc5f485828677) (w 0x19a42e7800897d3 0x70c17c4ddb8cda 0x24ac2f289269bbb 0x17b434d8ae29bbf)) (q (w 0x341c0f4803c8d37 0x2f3e1bf8bce9bc3 0xb961cf8a4d05c9 0x293625384a90f3d) (w 0x18f42e187f5164d 0x4c421c806c9bc7 0xc626f2c4fb09f2 0x17cc6954de783e2))) (q (q (w 0x36c629c8db09a57 0xffa50dca1b1441 0x104108447988f2 0x37a603381c88423) (w 0xea6f5cba501b6 0xac26f6c5570aaa 0xac6115822904ce 0x37be0fc8c1d0991)) (q (w 0x2bcc2bb863d0991 0x443ee45779b96 0xfa6f8c013001e 0x37ce1fd83fd001e) (w 0x2ed26fac2a51301 0x9326fbc2c9063e 0x1ba4358424d8882 0x18bc13582769bf3)))) (q (q (q (w 0x180c64d4dfb8c6e 0x12942644dfd8c02 0x6146124dff81f2 0x2b7414f8214984b) (w 0x380e14386349c03 0x15da702c3fb0b0d 0xff45d683910726 0x381e1b683a0975b)) (q (w 0x253a704c3fb007d 0xcfa4a7c59307e6 0x32ac5a247358e6a 0x48e09081229957) (w 0x3602705c63f05f9 0xb2c6a34d818386 0xe0c2e8866a9a8f 0x7642f7856e9c1b))) (q (q (w 0xb8e25382e28bdf 0x15ba707c2d906a9 0x1d7c389496592ca 0xe6a708c3e9081e) (w 0x35f46d54e138522 0x16f42e38bd11b57 0x10e44344e158596 0x118c2dd486980da)) (q (w 0x2ee05d83049c2f 0x3866098815f06a5 0x17942f08b190f3d 0xe04036496f92de) (w 0x38766eb86709c37 0xbe417f832b01b5 0x388620e83d89c3f 0x23ba711c5570c85)))))) (q (q (q (q (q (w 0x389646d894919f2 0x389e49e83e9123d 0x241447982b51b75 0x35226ddc94111be) (w 0x24f44a1892b1c4e 0x38a619682f89a93 0x25126eec32d1bb9 0x29a42af4c339866)) (q (w 0x251449f8ae714d3 0x23b453c88e49c57 0x4ea716c8eb11ce 0x254c488413b82aa) (w 0x22404583989c5f 0x5f40ba84fc9c63 0x38d65ed88f09c67 0x38de14a828d0b79))) (q (q (w 0x252a71cca690ced 0x9140d54e3b995a 0x38fe639894a9c7b 0x388a261c0e90985) (w 0x1ac1c64e4185ae 0x116c1ee4e4380d2 0x254c4a4441b8836 0x129c254808288b7)) (q (w 0x391e3fc8a769c8b 0x21209dc0b10275 0x6a724c4a70952 0x16446974e4b801e) (w 0x393619582fa9a5f 0x393e4a385ed1281 0x2be205ac0b501fd 0x36a44754af98a8a)))) (q (q (q (w 0x32f665e88e29b53 0x2b9a728c2c905f9 0xadc59b4e539476 0x1d0e3a18410966f) (w 0x2b9c1f48b3f0d0d 0xb2404c83189cab 0x39661f48c4a9caf 0x245446f8bdb11e5)) (q (w 0x244c71a88dc97b7 0x396e3048af29c6b 0x397626484d501f9 0x24ec4948e591185) (w 0x365a72cc91d11b2 0x2cfc5734d978952 0x253422d893e9cbf 0x20425484fa88b7))) (q (q (w 0xd242e04e6182ea 0x398e27c84fd0c7a 0x2532732cd7d05fd 0x265c7234e678cce) (w 0x380e14a8e029c8f 0x5d404082d50179 0x29e44a54e6982f2 0x251c491892f1282)) (q (w 0x38b671688ee94f3 0x39ae48480e91171 0xbfa736c31f1ca1 0x1b2737c16102c6) (w 0x5e464d4e718a32 0x39961658e649ce7 0x9ca73ac2430b81 0x121a73bc28d050e))))) (q (q (q (q (w 0x17b44a14e798a6e 0x178449d4e7b927a 0x27b273dce7b0bca 0x6ec4794e7d8376) (w 0x324c569831c9cff 0x5dc09d4c93801e 0x332e5cc8cca9d03 0x3a0627c8e8109fd)) (q (w 0x16f2741c5231a81 0x2402742c55b048e 0x5bc0c64e8792a6 0x2d2744c6850aa2) (w 0x7b418a831d064a 0x4d40404c939926 0x23cc57088c8826b 0x2c2400880629d17))) (q (q (w 0x1702031c00f181e 0x203a746c5bb051e 0x2bc01d4e8f866a 0x240c57888c69d23) (w 0x3a4e4e98913125a 0x3a5657988711075 0x240a74bc2bd0e91 0x5343334e99857a)) (q (w 0x37e40df4e9b942a 0x3a760678a149bf3 0x21d632088751c89 0x3a7e32081f30639) (w 0x1b24f0c9e11039 0x16dc12084fd0256 0x2b4c74f803c8b6f 0x2db274fc641063a)))) (q (q (q (w 0xc7c17c4ea182ae 0x5bc2a84ea38592 0x188431185509d4b 0x14e475284fc9d4f) (w 0x5ce0b984fc9d4b 0x5ca754c2630355 0x1d7c3e7417382f6 0x244436e88ee82f7)) (q (w 0x3aae2548e9e8f9f 0x302a756c0bf05fd 0x326c18d49e793ce 0x14d427c4eaf95a6) (w 0xdb44714eb18942 0x2aec4714eb386be 0x191a75ac66106be 0x320c5104a1b9436))) (q (q (w 0x3ae65a68a209d6f 0x190427f8c4916d9 0xbe419780da96db 0x130c4874ebb85fe) (w 0x244448488b911ea 0x203a261c907121a 0xc8c72886430342 0x16fc4754ebd8592)) (q (w 0x12a47404ebf91ae 0x3b0e0fc83149d83 0x20c042808100c5 0x5ce0b980fe9d8b) (w 0x2142dd8e8d0c15 0x38f40084ec79662 0x3b262f089009c7b 0x3b2e09b853909f9)))))))))) (q (q (q (q (q (w 0x234c4948d1911f1 0x258c4be4d19924e 0x3b3e0d185869d9b 0x3b4632b84db1749) (w 0x16aa769c24b06a9 0x17844a54ed58f72 0x2140408e5a9daf 0x39fc46f4ed98106)) (q (w 0x1f3473e879a9cff 0x163c1ec4e7d8fae 0x3b7616b8ed89db7 0x4276fc23f0355) (w 0xb5c2ab8e3d03ea 0x120424285869dc3 0x2c842f08a269dc7 0x3b9616c8642944f))) (q (q (w 0x19ca773c13706a9 0xb5c7694ee99cf6 0x2ede16b8bb69da7 0x2dbe31f84f516dd) (w 0x38e629283c51c71 0xd32775c2850b0d 0x38e427c4eed9afa 0xed671083b5094e)) (q (w 0x2364476800d1185 0xa247754e21923a 0x14dc29c80129c73 0x3bbe24286089dd7) (w 0x3a92778c0db101d 0x318447b4ef38d06 0x3bd648388d11236 0xf7277bc45f07b9)))) (q (q (q (w 0x9847764ef98b2a 0x39e277dce650596 0xb2c75d4e79892a 0x13b46594efd9afa) (w 0x19847334eff8c82 0x23e40ed856e9ccf 0x23c2780c8d3124e 0x10741ee4f0386da)) (q (w 0x14021dac3b508be 0x10762538013026e 0x117e49f86871289 0x251a782c26d071d) (w 0x35cc4a04f079ae6 0x19d46d48f0715ce 0x19243ef8a3913e2 0x10ee21d80129e0f))) (q (q (w 0x2efa738c5151ce1 0x17fc6824bbf9c6e 0x3c2632083549a0b 0x1542785c00f1869) (w 0x3c3e7388f0d883e 0x4e44e78cb31ce1 0x4c421a806c9e23 0x3c4e25384fb09f2)) (q (w 0x1f5a545ca8b0ce9 0x5f47854f158952 0xb645774e379c6e 0xe4c1c8801095df) (w 0x3c661e180829e2f 0x19d2744c4d91d11 0x3a2427e4f1b9cf6 0x19042da83529d13))))) (q (q (q (w 0x33da78ecde509fa 0x190425383530496 0xd4c2da8d9709fe 0x3c7e0c2897c99ef) (w 0x1044209844f091d 0x5b40b481109e43 0x19d41178b6a8223 0x2dae3998805067a)) (q (w 0x3c8634b87731e41 0x1a1a791c12f09f5 0x27423887c9167a 0x3c9e078803a9e4b) (w 0xefa6fac35f1be9 0x243a794c0890a72 0x2442795c90d0bda 0x1fca796c94b1b32))) (q (q (w 0x13e219dc8030676 0x286432e85031a9a 0x10ac2d44d4d8f72 0x632360c6c10006) (w 0x5be0b78f2f82a6 0x292475f8d671219 0x3c1c57586490fc2 0x23b467c88d89e0f)) (q (w 0x1d2c3604f079e0e 0x1b8e50c86e28d83 0x19046a64f31948a 0x2fbc68e4f339e62) (w 0x114c12d814f08da 0x15842af865f0b52 0x286440287a516a6 0x2fbe33988030f72))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,30830375736082308503060484),(4,139101912670389),(5,7932955736791659724959),(6,40135731519513),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,169328347734036),(19,7220726005734754831493117935403012),(20,1062978720179380399),(21,4807512969243795248667651682418851),(22,188186834760201105790816354310),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,145138219417609),(34,145140366901257),(35,23019364444),(37,11275534473),(38,13423018121),(45,15089778950057228369924),(46,2292105426830165765949484571869188),(47,25503178877),(48,1035952722691031239),(49,76171182108818195604684958),(50,11807213270257088299032),(54,13691617436),(60,14942214005766452543494),(61,14758836437238692413464),(62,175928102060061),(63,1153060609002922204),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,25636331551),(71,208915598376989),(76,6789217068525211025559),(77,186925365960777),(78,202317723590735),(79,25502392349),(80,175930249445421),(81,1540282755445858323),(90,963857192078999703),(91,1004420378809008279),(92,128658296758419),(93,51509674117993261630986199001693552644),(97,1387141674135920659),(99,614090803816416128958354473145),(101,126457461932231),(105,10182836931263069331474),(109,85772108734610),(110,98966516727957),(112,896358657511835719109953552418),(115,188022327074841),(119,10256632915856673923090),(123,968380583385489559),(126,100065961246871),(127,963857191877664914),(128,963870386017198226),(130,64987548177061670326337688),(136,1261060124546637832),(138,7584202793),(141,8892402627248079167657),(145,15121510078609214046209153087049875460),(154,986394981894971547),(157,102265185853589),(164,7584178217),(168,129660688624812113319378964),(172,66801195160903945496641682),(183,10805797016),(185,66499000716590270525923474),(189,3023177),(195,1297054836638056472),(198,88521290514584),(200,23891075107),(210,819753550150434983),(215,27984846867),(217,175930249486384),(223,10773132750418941878306),(228,94569275629730),(229,98967322140834),(230,98967590576290),(231,98967590600869),(233,170427993628707),(238,1612349146650828835),(240,10846928735012546469922),(241,10847144907794660253730),(242,10847144912193109418018),(253,819750800968704162),(254,1035923583082487970),(255,1035927981128999074),(256,1035927981867253927),(260,463044587385349296835645391002),(262,162730741145638),(264,4464440851153048338457),(282,57491281268285738268900803298793144324),(284,10994736877532027912235),(286,8781713157803979694253),(291,1058459173606678686),(294,584378731273516566066379456674),(297,1342104578082299938),(300,11216124833512066236456),(302,1914088669464338473),(315,97318457409704),(318,1342104577746755623),(339,11216124826914795126824),(343,1080978823360118984),(344,72544109294885952004866184),(355,120894722026998438381764626),(369,1058467972988494019),(370,270245118056202276),(379,20737122357),(413,1724947384142487611),(432,169328750534685),(434,208915598368813),(443,2515206976177037316018260806860804),(452,138551150198964),(453,3187019),(458,12819316918),(459,9445872498505571590354),(472,1914070528260866115),(474,15638159557),(475,4899381273),(479,70730351792736862132076698),(483,409875398537920550),(488,23891386441),(492,13423386818),(493,25568968736),(494,13691846853),(498,68725584355381),(503,12027664488512367419458),(504,12027736546106405347394),(511,963883583378350274),(512,1035941177416278210),(513,1035945575462789314),(514,1035945575865450695),(515,3416137),(518,26296830071498064200409110),(524,74962256325246109491724454),(525,15638077637),(526,67103463590368790980288686),(541,986399931912011934),(557,1135043461647220856),(559,13208985778141923311686),(572,963885232645791938),(582,1513254010252525640),(583,1513271052884099148),(584,8707854108522142318788),(591,7382818854),(603,186923151335444),(609,39881586526911833660153123659926192186),(657,60480052191273),(660,1540281106178498585),(696,1540278906014588953),(699,589329282357246511595123884182),(704,8892389116999288537254),(727,3088457),(731,4848077794194713902457427101769887),(732,71032767724088456044175514),(735,169328750534697),(745,138554573168874),(746,71939757254703061325463722),(751,1630365194696581194),(759,1612347497383321641),(779,202317723713553),(782,8892407134145973289120),(797,3538994),(819,8120926276),(828,60480052510758),(835,196819762864198),(836,990912328639266911),(837,14499438098204019703812),(838,118779507693559906176122884),(839,14647012050793696116740),(840,1338782651207984607975840436764676),(841,14942159955973048942596),(842,14794631044877875544068),(843,15089787958356128956422),(844,27985420380),(845,58830785069094),(846,22817767497),(847,1477228511432826888),(848,3547457),(849,3383346),(852,131404458803358),(853,3318025),(854,991305),(855,202317723713577),(856,14610163604140780027908),(857,14794640053176776130566),(858,14942204997467551956996),(859,122103647846613067556470802),(860,14351918195407746891782),(861,94569275646117),(862,14610172612439680614406),(863,117570176023058208151322642),(864,4382589178657624348929831517186946094330175522),(865,235235811468354868127023104006),(871,3449113),(872,1121499673590669476),(873,2793753),(874,3186971),(875,3219739),(877,1860027332732420163),(878,131952670105653),(880,1612349146651156559),(881,15386187940108327862397),(883,3219749),(884,3252517),(886,3186983),(888,3252519),(891,3449129),(892,3481897),(894,3547433),(895,3186987),(896,3219755),(899,1896056129751384131),(903,3473458),(904,3448882),(905,3506226),(906,3514711),(908,2547822),(909,3449141),(912,3547445),(913,127248224209580919366279190),(915,3449143),(916,770076078898024136238843502614),(918,3547447),(919,3383611),(920,3416379),(922,1715904447336824858),(923,1139540462862295221),(924,106663500726277),(929,1445695617258520584),(930,25703186464),(931,3416411),(932,3416114),(933,3219787),(934,3318091),(935,3187015),(937,3252551),(941,3449161),(942,3481929),(943,3514697),(945,945820043848148875719020249094),(946,106663500726289),(948,1121500773102297254),(955,8120926281),(956,3449173),(958,306277763567206425),(960,3481969),(962,3449175),(964,981891382267494490),(966,3129583),(967,873800593164091450),(969,10920981438528873594905),(971,3187039),(973,873790697559441448),(975,1035934577795940454),(977,3121509),(978,3449189),(979,2793545),(982,8892393620597372223599),(984,2941038),(985,7382818886),(987,3383659),(988,3416427),(990,3481963),(991,927837191354384408),(992,23958618180),(994,3137905),(997,8781695141208057520291),(998,873797294629208116),(999,1080966177231274096),(1000,423386197420032025),(1001,900826588974825544),(1002,1053948976305422442),(1003,1116999371088609400),(1004,1135013769598091388),(1005,873798394140835894),(1006,963876983758012502),(1009,409636),(1010,107605171091967062931996676),(1014,23891124265),(1015,20871348272),(1017,27985420348),(1018,1071985919098699949),(1023,7382745138),(1024,71032730817084561135534275),(1029,51681006362665),(1030,188022327468054),(1031,6789217068525479542932),(1032,8120926285),(1033,8892371085556134215816),(1034,1387177408666705961),(1035,20855925909872747059740678),(1037,9335052420823920246940),(1039,210014103592991),(1041,1720437187243892823),(1043,76473302905768810835624082),(1045,207265324556375),(1047,27984994340),(1049,76171182144862937689981130),(1051,12101528030948740112409),(1053,8781690634857503539346),(1055,2916419),(1057,68723436593193),(1059,8781713157805590323373),(1060,68726859464764),(1061,968378385838825619),(1062,8043600154838470156311),(1063,6936804533563573993620),(1065,945859288190328995),(1067,1071984270166769859),(1068,1004420374849577106),(1070,129206710608035),(1072,75262569062031781549850772),(1074,8892402627248079315142),(1076,72846562340430665466871964),(1078,72846562340430663319314588),(1080,1071983718196175011),(1082,8818561601159636050084),(1084,10920801280799883427865),(1086,71939757254703061325463715),(1088,1396163716932083737),(1090,7010591510958326489251),(1092,27985150020),(1094,8781713157805590405283),(1096,846777897163456533),(1098,94569476980901),(1100,68723033915412),(1102,981897980142665818),(1104,1044962122310475815),(1106,25502392411),(1108,6678523088336269287572),(1110,1441220607819079721),(1112,562982392571510804),(1191,8523301092793580413097),(1192,991282),(1193,8389533799),(1194,22885146716),(1195,14462598659850004201478),(1196,1582191371073917402547305542893572),(1197,175930249535536),(1198,68312389428000567644946627),(1199,25502392373),(1200,139104127639708),(1201,25636429871),(1202,66527836299302),(1203,66526762426390),(1204,3383607),(1205,207261633257494),(1206,544992183452057641),(1207,873787397950546031),(1208,1541626551262151142884897198227460),(1209,12629004730225485405573400152579817476),(1210,1062978719374139562),(1211,14351864145614343290884),(1212,1612350796187099174),(1213,14499483139698522718212),(1214,1582216129875072045039775274549252),(1215,23958790251),(1216,563012083210747952),(1217,1139541013624758459),(1218,139103053766828),(1219,4563812372),(1220,27985149972),(1221,60476830924838),(1222,129208120131762),(1223,26296350433634149615214612),(1224,463922444840394825),(1225,1396163716932059161),(1226,3481957),(1227,3481668),(1228,562997785868541977),(1229,3481959),(1230,2941239),(1231,51509674140279809521432786452130873348),(1232,544968543817842713),(1233,991300),(1234,7010609527555657932954),(1235,8191345281054270775475),(1236,140754468577483),(1237,8744747603266966757530),(1238,8338730055519884828711),(1239,130305752391836),(1240,131404995747998),(1241,563010433741979690),(1242,563010433742094389),(1243,170427993727014),(1244,1121523314097201315),(1245,1071985917487964323),(1246,23891353636),(1247,3383655),(1248,22817767501),(1249,1121496924677259414),(1250,1540287703517159497),(1251,27716886635),(1252,3383406),(1253,3088623),(1254,991342),(1255,999920078253678739),(1256,3088478),(1257,991326),(1258,8523413693780588830886),(1259,62129319952434),(1260,3137879),(1261,23019241566),(1262,27716673615),(1263,2433145),(1264,169336870682629),(1265,3468379732014017191961),(1266,8389042217),(1267,13909205359683929710617),(1268,1612349146651025481),(1269,3088753),(1270,8120729636),(1271,66527836299334),(1272,3383679),(1273,3137913),(1274,8121098343),(1275,2924853),(1276,3416405),(1277,12581008259530182959129),(1278,3023169),(1279,8389599324),(1280,40135731519508),(1281,3514709),(1282,28790259732),(1283,824258248953872534),(1284,3137657),(1285,3137572),(1286,851282594758877330),(1287,69520023853918551547347096),(1288,2547833),(1289,117658147291287),(1290,8120729620),(1291,2785285),(1292,3416445),(1293,68727597662267),(1294,68727597662268),(1295,2531378),(1296,208915598639163),(1297,1121500773102297238),(1298,562982942327324692),(1299,62129588387888),(1300,227056735207503),(1301,188023938146383),(1302,3959857193),(1303,3501636242490319922688932630278711757984890886),(1304,855787295844245658),(1305,3129423),(1306,66528037683280),(1307,3088705),(1308,3449209),(1309,3137586),(1310,25636511847),(1311,1044962120432017571),(1312,3514649),(1313,139104396091548),(1314,3416421),(1315,8121073758),(1316,3416373),(1317,25636249679),(1318,1035948324979753062),(1319,113262516822174),(1320,1040432131384615062),(1321,8892389116449197318345),(1322,77380144830929271837483184),(1323,2924841),(1324,8781695141208057634985),(1325,196820165517350),(1326,196820165517382),(1327,1612350795918532681),(1328,3121493),(1329,2916357),(1330,40136738111508),(1331,105015844069534),(1332,3137604),(1333,210013633888335),(1334,66527366266918),(1335,8080529691030267969683),(1336,71939794188723605458084010),(1337,5),(1338,1616836251590639624),(1339,25502392379),(1340,886441239310459122617369034876),(1341,2924654),(1342,2941285),(1343,1387141674136010777),(1344,3383639),(1345,210562785665094),(1346,175929444237353),(1347,25703252004),(1348,3137917),(1349,8389509212),(1350,169328347815956),(1351,1071985919501590726),(1352,22884679716),(1353,1153058409375244441),(1354,968374537346662553),(1355,115463853794978558131003447),(1356,6789226075724801400982),(1357,77380144857964063808151721),(1358,77380144848956314797605033),(1359,1153060608600146101),(1360,71939646596776409353797790),(1361,10330505466592283009044),(1362,8560329705973257380003),(1363,8389599277),(1364,77380144830941916288123055),(1365,16710811720),(1366,130307833176236),(1367,9445872496305608679618),(1368,1085495069048692899),(1369,70126220762173494508462216),(1370,23958888540),(1371,8389361737),(1372,1387141674136125465),(1373,208915598639157),(1374,8120926228),(1375,25569230868),(1376,1540287703718486089),(1377,27985420341),(1378,25301065781),(1379,8389599285),(1380,557076),(1381,10994759399378321236002),(1382,2916425),(1383,186923151171609),(1384,124259512377522),(1385,113261375971486),(1386,991261),(1387,14315015698961427202052),(1388,8523251546600273944726),(1389,1117010363385897039),(1390,21475205157),(1391,598036),(1392,186921540558873),(1393,196819762864166),(1394,170427993726998),(1395,25636462695),(1396,25300918375),(1397,8121049191),(1398,1396163716932083743),(1399,986391685037899923),(1400,423386197688508441),(1401,8781690634858308944030),(1402,991268),(1403,544968543817728020),(1404,1085498367919513776),(1405,23958888508),(1406,8389165116),(1407,22818824260),(1408,900819989421588534),(1409,70730351788226115544768659),(1410,22817611796),(1411,2916429),(1412,1035941175671111782),(1413,1612345296145539113),(1414,25502916733),(1415,140754468692156),(1416,139104396083420),(1417,7584202832),(1418,8781690634857772146851),(1419,1153058409375244457),(1420,127008827916394),(1421,8120770596),(1422,9187302805307043135638),(1423,8080624266071344644251),(1424,210014305083486),(1425,1540282755446136857),(1426,1040435979809480854),(1427,102266125508775),(1428,66526292525078),(1429,1333127614860410888),(1430,195717633581097),(1431,21476286524),(1432,1062978718233223331),(1433,8191322758108935610527),(1434,128658297348243),(1435,172627285418010),(1436,1826937),(1437,328795761704058921),(1438,3449191),(1439,3137895),(1440,51680737902630),(1441,1387137825643986969),(1442,23891189801),(1443,124259512541362),(1444,1387141674270367780),(1445,3407966),(1446,3121246),(1447,68725785722940),(1448,8670825501388973662362),(1449,68726859481180),(1450,1085494518957334697),(1451,25636298783),(1452,495452590168531014),(1453,495452590168531017),(1454,3440734),(1455,8120918103),(1456,8781695141206178521257),(1457,2793783),(1458,119861130453155),(1459,62128246087753),(1460,508963389050642505),(1461,126945918981209015525531698),(1462,8117553791813754970268),(1463,71032767728592055201939643),(1464,103912238424156),(1465,66524144779286),(1466,139104396075228),(1467,175929444081696),(1468,124258908332215),(1469,569483248557709473859642834972),(1470,2089281327771039405301756061679620),(1471,6174613572),(1472,753737),(1473,202317723467817),(1474,188026622500934),(1475,6174572580),(1476,1387141674538803236),(1477,1582161660512826952449269436645382),(1478,2089303612203088261587729672962052),(1479,51682885550130),(1480,2940996),(1481,60480052338758),(1482,557106),(1483,598066),(1484,102266795630643),(1485,999920078253908122),(1486,6174613540),(1487,1153058409979224233),(1488,170428262178854),(1489,1053944575775555645),(1490,6789217068525211025554),(1491,112712626946228),(1492,1540282755446349903),(1493,16980353196),(1494,571995401465830571959456817302),(1495,131957302050973),(1496,12027736546106405347397),(1497,1414163272303042586),(1498,8523251547150365376681),(1499,1058450378654703779),(1500,210013902397534),(1501,25703718972),(1502,855787295844130979),(1503,71335294344894647226482863),(1504,186925366075412),(1505,9445818464106941358256),(1506,950363987597811866),(1507,188022595969094),(1508,1071985919434211494),(1509,1396176911071592495),(1510,1067481766225600674),(1511,9335110951675620638893),(1512,132507057873052),(1513,1004406083547447455),(1514,112161730027669),(1515,8389599292),(1516,9445818463007429746864),(1517,9298239979326845288572),(1518,8781690634858913194150),(1519,8523251548799699968169),(1520,27984879669),(1521,226503355179049),(1522,25703178295),(1523,1153058409979633848),(1524,70126220951341722899071142),(1525,58830785069106),(1526,3137857),(1527,309518259229411090648690458628),(1528,1612347497383387177),(1529,732949363068065809792615391240),(1530,7932955736791659724953),(1531,117661368910023),(1532,131405465313438),(1533,574474002033287802400930152614),(1534,756688303839051797),(1535,25636511851),(1536,1085496718383702214),(1537,22817759309),(1538,25636462639),(1539,109963242938420),(1540,1153060608599883932),(1541,12101424440460393652249),(1542,10920801280799883444249),(1543,1135020367473262716),(1544,169328347856925),(1545,1071986469458256035),(1546,186921540558867),(1547,1333126515751460900),(1548,999920078253867035),(1549,162730472669201),(1550,69823399079013472785457310),(1551,414364154624098324),(1552,41376886793488085464959554867162308762),(1553,180324806475784),(1554,153933574250504),(1555,1080992565509873716),(1556,1080990366486618164),(1557,56630687948870),(1558,7010591510958326538409),(1559,24092565559),(1560,186923151171603),(1561,1117021365884354671),(1562,9150512897751291936888),(1563,7600842277073078861864),(1564,14499546182396724600850),(1565,927840490963058740),(1566,208915598630972),(1567,170428262178838),(1568,12101964941685715771400),(1569,186921876103193),(1570,8781690634857772146863),(1571,193132549993065123368197554182),(1572,990912328639266975),(1573,12101392913613734617113),(1574,1558297154224234522),(1575,129206710583459),(1576,129206710624419),(1577,124259512279187),(1578,24696987665),(1579,208915598368821),(1580,2810185),(1581,1540282755446284355),(1582,3210093796932524212246),(1583,1612349146650714147),(1584,1396172513293557801),(1585,1333126515751460872),(1586,195718237560873),(1587,200569863221943472370722406404),(1588,22951944199),(1589,162731278016529),(1590,25636511791),(1591,2924594),(1592,22818234436),(1593,62129588387908),(1594,1004420926081917090),(1595,1747441190875791432),(1596,1477220814649892889),(1597,1067457028019355804),(1598,1544748417559986184),(1599,2793522),(1600,231453036691478),(1601,3121262),(1602,1896059428487610436),(1603,3121202),(1604,139104395952316),(1605,210014103625807),(1606,180333329285137),(1607,8892389116999288766630),(1608,210013633863759),(1609,529900603504439915668638515355),(1610,12629146746706792224430061777502388228),(1611,9187518980837935972488),(1612,1540278906216013846),(1613,113261375897751),(1614,195726492991540),(1615,27984830499),(1616,208915598319661),(1617,28253265955),(1618,3448868),(1619,114852564914242654587453444),(1620,1441220603456757785),(1621,62129789378601),(1622,62129588174889),(1623,28253265961),(1624,586854307718535750471763902618),(1625,855786745484386458),(1626,2547762),(1627,3448900),(1628,3121220),(1629,14020606458894264172636),(1630,837768498012176421),(1631,1053963822665654466),(1632,188569935462422),(1633,3800421132487614603289),(1634,463918595072901142),(1635,138554371817629),(1636,23891189805),(1637,102266796671027),(1638,170849024859902946555495235588),(1639,1399617497595567998504921670402052),(1640,60480052453449),(1641,75264229494198190269325506),(1642,616566079173800140566827647142),(1643,25636331607),(1644,27716706391),(1645,131954080358574),(1646,409875398537920537),(1647,391851654179602457),(1648,210014103625815),(1649,9187528009481090367648),(1650,9187528009481090367521),(1651,1333127614860410916),(1652,195717969125417),(1653,25502392365),(1654,21542969404),(1655,68727060521001),(1656,3416132),(1657,463908148974379049),(1658,596757225156504625426975752354),(1659,41210875382306774970636712005455790174),(1660,8120606761),(1661,3088434),(1662,7785354760954615988376),(1663,831994842449396930543895257113),(1664,3416243),(1665,767592345487607828259956736041),(1666,8892393622247847714991),(1667,64685316704144714168991890),(1668,275402814367539343189804922771632165358313991653343236),(1669,22817513501),(1670,22819635229),(1671,22817677389),(1672,3088461),(1673,21475229725),(1674,210014304919631),(1675,22818824212),(1676,8634112172070324731990),(1677,8389378107),(1678,12175256455500821782597),(1679,25502392397),(1680,463922444504735794),(1681,1396146124410314777),(1682,208915598516293),(1683,25635840023),(1684,1720545485649231903),(1685,14352066847730554765318),(1686,22817767491),(1687,5050909321196418182810300444950690),(1688,199019188805674),(1689,139104932823228),(1690,4612100382582012002324),(1691,14463967755786193600518),(1692,115455736574465212638429190),(1693,8120623157),(1694,14647025561592578228228),(1695,188022327468105),(1696,927841590474686518),(1697,8781695141208057569449),(1698,1396163716931960857),(1699,1139513522209980564),(1700,72544183289049822014603332),(1701,170435509936150),(1702,126038708035597594008600683),(1703,27984830483),(1704,195716358414375),(1705,28253388836),(1706,101561870416186148748034056),(1707,21542969403),(1708,8389099568),(1709,563012083210690601),(1710,69520023853916902279889046),(1711,131954214576300),(1712,25635856415),(1713,626469297404112141561766363294),(1714,1153060609002799291),(1715,16980517051),(1716,139104932954332),(1717,136905372795064),(1718,8892393622247847977167),(1719,130306960498860),(1720,188022595969046),(1721,28186746933),(1722,68724040572948),(1723,68724040572953),(1724,227055460081734),(1725,8744675526429528965284),(1726,112162871140533),(1727,918837140670292132),(1728,70126220762172394527023240),(1729,107212853936277),(1730,1153058409375260841),(1731,1153058409979240617),(1732,837769594638147638),(1733,815249947233853494),(1734,14905212431228647825442),(1735,28253585476),(1736,124258908332213),(1737,6107619378),(1738,47832447205401),(1739,990912328102273171),(1740,8389509179),(1741,633898146676459638308960821416),(1742,1080962875004870708),(1743,8389378140),(1744,63475652987732343903125651),(1745,77380144848943669944123561),(1746,175930249977901),(1747,27985420347),(1748,1053968768722395188),(1749,66196215737755668879589533),(1750,64685132308770366667554967),(1751,9187550532427431878822),(1752,8670956118424228823199),(1753,7637866384454172639403),(1754,62129319952422),(1755,9187302806956243468435),(1756,1076460377775333538),(1757,76170812957749643903467588),(1758,9335124487216131555484),(1759,1040456319767822376),(1760,1067454278904684692),(1761,8744603467186022228116),(1762,77380587426671405947003028),(1763,103915929772194),(1764,8120655925),(1765,8781695141206715383966),(1766,1720513610751377495),(1767,1085494517682479270),(1768,495452589967204425),(1769,594283158614169680468738654371),(1770,145655974592827369775372087065332959723524),(1771,139101912670395),(1772,9335002860335821774996),(1773,1153060609002799285),(1774,9187325324955051434147),(1775,1080990368768319574),(1776,529902114809292892893189701778),(1777,8781708641010212880551),(1778,71032583247640519694049452),(1779,8523224525002509721750),(1780,92370051023005),(1781,455616644918155087181675405458),(1782,127008827957394),(1783,571995401465880107155968999574),(1784,963883581633183830),(1785,8523364145386782736542),(1786,563012083210739753),(1787,1040435979809628329),(1788,1541591888941272553707278082113540),(1789,77380144857964063808143528),(1790,1085498917339250839),(1791,999917328065290387),(1792,1441314611499704328),(1793,9445818463005819003055),(1794,8781690634858913095846),(1795,175930249486368),(1796,1040449724778561682),(1797,1022418282630906004),(1798,1153060609002479789),(1799,855786744947359891),(1800,3800421136337113481266),(1801,105015575634078),(1802,596759038692808011505621967018),(1803,8781708649257825312970),(1804,8080516175283046555797),(1805,1139522868595876012),(1806,1139540462862434491),(1807,56826192044975907480502418),(1808,8633977045388866289770),(1809,127007687327907),(1810,1117024661064188016),(1811,8855473093253559672903),(1812,9187325324955051434148),(1813,1117021365884354628),(1814,886437612311621326649788104756),(1815,1080966173539754042),(1816,13893099706),(1817,990912328102305951),(1818,9150666026737168875640),(1819,614089594779893530239920758904),(1820,1040455772025528495),(1821,9298239945237085061161),(1822,559611164336586053228418064542),(1823,9298239945237085274180),(1824,127007687401635),(1825,138552223965370),(1826,120410684645538),(1827,8389165115),(1828,120410684907682),(1829,72543150109230114912059504),(1830,6936791021115222990996),(1831,1135035764393869423),(1832,828762948898160788),(1833,7181492274),(1834,58830785011785),(1835,6789226077373867524248),(1836,6653209775457264192140371097894980),(1837,72544183293560019114901662),(1838,75263823593768775060996251),(1839,24092958823),(1840,67103500542399335240056991),(1841,584378731125947130271543845051),(1842,918837140468826260),(1843,14020660539470973009980),(1844,63475763726756775992746132),(1845,7896044216645155479575),(1846,824258248953856148),(1847,995395035397914781),(1848,14832853164),(1849,113262516879511),(1850,8707921672961711890605),(1851,8707723493685574607012),(1852,8892402620649734488262),(1853,131957100691567),(1854,74960558963547910914064452),(1855,1135006073419169829),(1856,8117553796212875280533),(1857,62266395108709436738035753),(1858,8781713157804248031390),(1859,1080963974516498486),(1860,41875712499084877968260000301289382044),(1861,12544920976194840526916),(1862,1062978719843958959),(1863,614073272288864169763793993876),(1864,106663500767381),(1865,9150548933146991329374),(1866,589329282504779927391449628818),(1867,27984879671),(1868,1116992771199557683),(1869,8120729629),(1870,66525017317401),(1871,522472963416333114554352582802),(1872,851282596168188059),(1873,846777347407683748),(1874,9445723878067795476639),(1875,8892407131946950033568),(1876,68311282479222263150575779),(1877,542281515644913593256714158230),(1878,846776247694688277),(1879,7600914343464887763102),(1880,120960977658058),(1881,102266662002749),(1882,1711470125062791260),(1883,68726859464763),(1884,68725785722939),(1885,75262569062031781012930706),(1886,9187424405246566531220),(1887,11364230276286700634171),(1888,8117553791813754724499),(1889,8523251547150365376687),(1890,9298240003517040574610),(1891,4868362683607822023795042583797906),(1892,1080963973577007158),(1893,990912328102273183),(1894,63472726080060526395751056403349946372),(1895,8781690634857772048547),(1896,9187527986938283065490),(1897,1058450378587398298),(1898,229255557242922),(1899,1135039055815106667),(1900,72544183293560018309496978),(1901,1121524415823651010),(1902,594281949540843669993077235858),(1903,68311208692245968312369315),(1904,8523323606392395554974),(1905,1040455773703495846),(1906,124258908332179),(1907,8080529691030267969695),(1908,1720507014756221022),(1909,122610244935854),(1910,7527127368819182813354),(1911,1080995317913739438),(1912,455616644918155087181943865490),(1913,75264524592566522634387615),(1914,93700237423229859704143944),(1915,14832697541),(1916,1121528814004437189),(1917,7527127368819182772372),(1918,75263159384865386750247058),(1919,8154447284909244899501),(1920,108207347321653604620550230),(1921,1116991672023973949),(1922,1135011022027137180),(1923,8892384612296726741113),(1924,950363987530563738),(1925,1117005968963780728),(1926,9445782426513024032928),(1927,77379849637994143122030752),(1928,8191340761511590510739),(1929,8191345281054673428652),(1930,9150571464889828917368),(1931,927846539149631651),(1932,559612373815898078554839335058),(1933,210022828949734),(1934,4807512974987410561600737579991194),(1935,12961514535936590303655315639092953092),(1936,54500619650197871383622213826284421126),(1937,8191345281055679815827),(1938,508965588677943375),(1939,873798943896707223),(1940,8634067138824306417818),(1941,1053968769125048378),(1942,1135039059975864430),(1943,88521290506392),(1944,1878102211831414909),(1945,1032509096227498427315477397611)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472829,get4 s2472829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8da79ac46f1a39 0x16a42d685f306be 0x16c382876b1e6a 0x6c4229814f0d6a) (w 0x157c32e865f04b6 0x291450c87b90ac2 0x376a79bc835113e 0x250479cc5170d02)) (q (w 0x138432387e11e6e 0x3c1c57588d713a6 0x12ec0b686c29e6f 0x3cee0ed85730612) (w 0xb1c46180a70219 0x1d241d0835f099e 0x25ec4ab8d6102da 0x20e443788a30d2a))) (q (q (w 0xb1e5198a19013e 0x140ea83ef0ae5 0x14c449482c71e7b 0x28cc3aa89571e76) (w 0x138404f805b12f6 0x286441c886f1146 0x29043ef89690fda 0x258c3f586a10fd2)) (q (w 0x291458387e71336 0x14446858660858f 0x14c44ab897b1e7f 0xb6c20482c69e83) (w 0x1f7c4f8894711b2 0x168c79c86470fc2 0xb1e79b893b1e0e 0x274a44ac2611129)))) (q (q (q (w 0xdd404742c7858e 0x28614f80a0811f 0x2dd214fc43908c9 0x26146f24b758a2e) (w 0x3cde7a086c29e0f 0x1a3a7a1cc6b110d 0xf343a88f3d1a9e 0x23c2b1897b0d62)) (q (w 0x1f9c4cd8a190376 0x291458387ed14c6 0x132c4734f458fc2 0x27e42048f411e8a) (w 0x2c1c4b18a631432 0x1f8452287ed1466 0x15ca7a2c7df13e2 0x3d1401ac037006a))) (q (q (w 0x23ca7a2c7e71336 0x1be47a18f4519f2 0x34942af4f438fce 0x1982692ca19148a) (w 0x1f8450c837100fa 0x11927a2c7eb0d42 0x3d1e2e384390a2a 0xc1f78d510ae5)) (q (w 0x1d4479e87490d7e 0xe844bd8ad706be 0x2864204809f074a 0xe52287ed14c6) (w 0xa6a8c24300d9 0x1f7c4b484e11e76 0x266c01a87eb0d42 0x3cdc6b087e10fce))))) (q (q (q (q (w 0x27e42708a331e82 0x1fb401a8a631432 0x1f9c4cd8963148a 0x1f8469287df13e2) (w 0x25404983a48007 0x1f8452287ec9e6f 0x14c4686897c9e77 0x24bc297892f160e)) (q (w 0x1a844fc8f3b0996 0x1f845228a630fd6 0x3cee3f3899b006a 0x76479ec5f70add) (w 0x3cdc0018f3b03b3 0x266c3508f4305b6 0x191c2d187e70fd6 0x20062ac88008007))) (q (q (w 0x255c15381690749 0x1ad44bd8a330e1a 0x349450c809f19d6 0x258c3f586a10fc2) (w 0x3cee32487df13e2 0x220c42888190c1e 0x199a001c00311be 0x2ca240cc3d50a1e)) (q (w 0x4240838a151762 0x61c1408213020f 0x1d4414d83a50cea 0x20644bd8f410dbe) (w 0x227c493852f0a62 0x1be44fc883510d6 0x1a843ef89f10fce 0x2864675809f0fd6)))) (q (q (q (w 0x42620484cb0fc2 0x19d20c3c3b51e8d 0x4243234851982e 0x168c00188d71282) (w 0x3542001c2c716ea 0x4261a7834d0262 0x274a163cd7d0596 0x2433840038006)) (q (w 0x4245e78e1a9763 0x2f3e0078c368213 0x2cc224cc499030d 0x2bbc1a987d709de) (w 0x305e738824312ea 0x34141a981371869 0x1f5c21f855b0496 0x305c4e782e31cc6))) (q (q (w 0x305e6be82c70596 0x1a2c5c683cd0e0d 0x1d2c16282c3085e 0x24b429889570d46) (w 0x17dc3d28b070996 0x3adc3fb87f108ea 0x21dc42084e10cc2 0x244c1af85a71156)) (q (w 0xd0411c833e8e0f 0x25ec382895702d6 0x291439887ed0d6a 0x1fb43d18cea986b) (w 0x386e265892c986f 0x19d42fb89570a62 0x398e45588771466 0x76461a84cb15b5)))))) (q (q (q (q (q (w 0x398c4028803167a 0x1c1c288850f12f6 0x210460b891306be 0x30dc2d388ab10ee) (w 0x126624c894d0a4a 0x156c2ac8aef0fad 0x14dc7858e370492 0x35f41638c170a72)) (q (w 0x3c2a0c3c49d030e 0x244a56dc3930722 0x237424c81871a36 0xc49f85a3129a) (w 0x17d41f6856c830f 0x305e38d8d728933 0x143c58387a31ccd 0xb6478847a387aa))) (q (q (w 0xf3415d89729c6f 0x354c651871105d6 0x21043d18d730e36 0x30dc4a688ab10ee) (w 0x23c40dd894d1e06 0x25ce00188dd0f47 0x21f62ad82d710f9 0x255a0c3c18712e5)) (q (w 0x1ee42f78c5f0d82 0x20144018b3d0e22 0x21dc7158ae707aa 0x24fc4a285ed1156) (w 0x17b4291852f0a62 0x4322f7c93f128a 0x17bc70d46c1819a 0x244c4f284e10672)))) (q (q (q (w 0x251449f85ed1b32 0x17be46e85a3129a 0x2fbc3398b3f08bd 0x25142f688ab1082) (w 0x61c2f7c5ef127e 0x61e00184e1129a 0x3ce4478497396ea 0x2fbe6b38186967f)) (q (w 0x201438d85bf167d 0x24fc4a285ed0cea 0x2fbc59fc91311ba 0x61e001818712e6) (w 0x39c4787815d1e39 0x33da4b9c5250262 0x39c43d182cb1afa 0x168c46e89730262))) (q (q (w 0x189c2e48bd10b8e 0x13842f78003030e 0x398a3d1c003129a 0x1fc428789f112f6) (w 0x210461b8a770e0e 0x23744a689131156 0x168c5e88d1b027e 0x244c4a68187127e)) (q (w 0x25342f780030f46 0x2cfa2d1c00309c2 0x171431380031aca 0x168c0c385d1130a) (w 0x90c0e382728007 0xf4503839a830f 0x92c1468e610076 0x4c417189cf06a6))))) (q (q (q (q (w 0x35f40c3806d1ce2 0x1f622d1c2cb058e 0xbc39c87651e76 0xde415681868bdf) (w 0x87c1108d7e830f 0x126c7a3421f8b46 0x87e1da821f0443 0x6b40e08b1b0fa5)) (q (w 0x168e5b8827315de 0x39d2383c7771245 0x1c1a3d1c63d09d6 0x90c4ba85030b46) (w 0x17740e889648b47 0x70416b8c130356 0x168c4e785ef0ab6 0x183c12182ad12ea))) (q (q (w 0x16f22d1c5250406 0x3d022f7c24b1396 0x3284692896313ba 0x1f343b287d90fba) (w 0x27c453180350bde 0x29144fc8a191336 0x191c3f087e70fbe 0x273c6f2863d0942)) (q (w 0x87c2d18e7105c6 0x168e29280030b32 0x191c3f089f915fd 0x1e7c3c68c128e0f) (w 0x90c4ba8707139e 0x191c3ef89f107a6 0x18f42f747079236 0xb8c4e78de50f3e)))) (q (q (q (w 0x168c32387071ce2 0x168e29280030b32 0x17be1658dab00d9 0x11046b68d050839) (w 0x10e42e047078ab2 0x368400749658bde 0x2cc24b9c2d91e22 0x5742a849758872)) (q (w 0x4c47388f1d15ff 0x2cfe56689229663 0x197c28183571e39 0x291450c8b3f0cba) (w 0x2f4409886470fc2 0xc2cc85a30b92 0x10c20a45a38a4a 0x70412082728087))) (q (q (w 0x90615b86a28383 0x291420acacd120d 0x17fc7424b718fc2 0x33de6d387e097df) (w 0x22a626f80d91151 0x2dc2682c4a91e45 0x33de2cc8b7199ee 0x93600c85590499)) (q (w 0x42448c1ad1121 0x156c6b68bef97de 0x168c67b80029adb 0x291459f45a38c8e) (w 0x16642d186470fc2 0x128445445a38006 0xb346b6812b09f6 0x137a454c5990386))))))) (q (q (q (q (q (q (w 0x15440c581531736 0x2b9c47641539ce2 0x2ba448e418b91d6 0x1f845228acd1236) (w 0x2e6e566891c95d3 0xc2cc8ae90c8d 0x11bc21745a38b46 0xaec4bb83e30db6)) (q (w 0x6d456b838b0d46 0x1f5a574c3d3011e 0x88403688a91a0a 0x2bbc0e087d69153) (w 0x17240c341c18486 0xc292821e830f 0x18a45988bd0843f 0x14940c3821f0c4e))) (q (q (w 0x5c4659421f8006 0x188431181370aa2 0x269c3eb8c131ada 0x18863838503139e) (w 0x188455d8d8f0fed 0x24841e982ad0382 0x1c1c47880030b32 0x5c475385bc8383)) (q (w 0x1f5c769824b1ada 0x37944e781310c7a 0xed41108e7100da 0x2f420e0c1c10e0e) (w 0x189c31485c902a6 0x149410f81c102a7 0x168c4a680030b32 0x87e53b89128383)))) (q (q (q (w 0x1c4428882c31bf1 0x1de41e889bd095e 0x80c10f87f70f4a 0x24841e988ab1082) (w 0xb6c48980030b32 0x168c0e0894d04a2 0xed473888a8843f 0x704292821f049a)) (q (w 0x14940a985a30006 0x49a0a9c0030b32 0x1ccc19f816b182a 0x138457487750e22) (w 0xd8c1e985a710ee 0x210456b86d5056e 0x158a10fc8ab011e 0x1984287821f18de))) (q (q (w 0x244c15b836307a6 0x87e48982b7190e 0x23c410f8cb91941 0x24841e981c102a6) (w 0x253449f80030b32 0xf4c71541538b46 0x87e40186748383 0x168c49081530381)) (q (w 0x8820a9c0030b32 0x54c4e941c1876a 0x168e17084b2849b 0x2d2c2cc84071241) (w 0x54e0a98003049a 0x24444b83e90825 0xb4c442424d812e 0x188612d865e880f))))) (q (q (q (q (w 0x189e48482b711cd 0x54a36ac359073d 0x1a9c02147d796ea 0x1a9e6b381528087) (w 0x16643eb8aeb1239 0xe9a442c6ad0006 0x246a454c093012a 0xc2cc88850d5a)) (q (w 0x23c415b8e528007 0x244c4a2893f1e72 0x54c3eb80030d4e 0x54e59a8ee48007) (w 0x13f2353c01501b5 0xd3a3ebc4f9163e 0x2bfc5214885851a 0x145c6b24ae98c52))) (q (q (w 0x2c7e16b835295ff 0x25925a5c2d71dbd 0x25960e481a1033e 0x24ba5bac5c712e9) (w 0x3ab2609c92b12a6 0x39c42588d7d038e 0x305616585030a2a 0x92c70f8e1905fd)) (q (w 0xb2c1718ec50386 0x1f7c4f88f1b139e 0x16a44a34c6f8c8e 0x108c21c8e7b0cbe) (w 0x35f41bd84971d12 0x27e460a8c6f06ae 0x191c3f087b91432 0xc22d859f0b3a)))) (q (q (q (w 0x31be51e894a982b 0x17d47a084cb1825 0x244433b83650cea 0x254c6928963114e) (w 0x27c4531803518de 0x29144fc8a191336 0x191c3f087e70fbe 0x3054001845b0b3a)) (q (w 0x17ac7a08676982b 0x27746758ca70c26 0x27e450c878113e2 0x249c3f087e70fbe) (w 0x20d4435889f0c8e 0x25044ff850f0996 0x16742048c15127a 0x32ea60ac00308b6))) (q (q (w 0x28644f88c6f12a6 0x116c32387e10fbe 0x381c4774cb98a06 0x1f7c4f88c6f12a6) (w 0x60432387eb0d42 0x116c2ce8cb91e1a 0x60660a80030d0a 0x6044a08ac711d5)) (q (w 0x2ce4001845b182a 0x6aa0c0c00308b6 0x92c0d54c158ab6 0x129c2548de09973) (w 0x1e563ca85129977 0x2bac4a14cf780b6 0x282478d4d05927a 0x1ef440386749adb)))))) (q (q (q (q (q (w 0x132c2ce4d7f8b52 0x3644b04d8f8006 0xa7a6d0c6711c9a 0x24332829f892e) (w 0xed43388517153e 0x358a6d5c51712c2 0xa3412585370a72 0x4c408485ef1e3a)) (q (w 0x2ec41c280670596 0x6aa084c51700d2 0x209c27e855b0b6a 0xbfc10d80d702aa) (w 0x1a45d8838505f2 0xb3441340d785c6 0x149417180d7059e 0x2ec41c28ea31d26))) (q (q (w 0x6b42b040d780d2 0x36ac08480d70437 0x191c3f08a450a2e 0x167c2ce818109b2) (w 0xc6b68d8f0006 0x358e28b81808b6b 0x363e00184d90b39 0x158426581ad01ad)) (q (w 0x42433a88050f4a 0x16742cf85171b56 0xc4a485e50302 0x35e2da8d8f127e) (w 0x184c23387671a39 0x7742d483ab0d1e 0x6bc3c08b0708be 0x1e9459e87b91112)))) (q (q (q (w 0x2b9c4028803100e 0x240e38ea31206 0x1384281851b130a 0x24fc2f288771082) (w 0x206c78a4109928a 0x1b42a3845909f2 0x19b42cf81c70386 0xc0c08671175e)) (q (w 0x34743a686ea9037 0x113c56e8467037e 0x117c0ee85a90c26 0x1e04350855f0ac2) (w 0x20243d28b3d0f72 0x2b9c4028803100e 0x251449f85e51206 0x167c40d8ea283bb))) (q (q (w 0x3b045d2445f8006 0x16a40d684231ca2 0x200c3d287b90ac2 0x117c1be8675100a) (w 0x4244a2893f0bca 0x77418f82c90302 0x16d44a48d8f01ae 0x167c270820305b6)) (q (w 0xadc5b540d78006 0x2584338410986b2 0x18f42928c1883bb 0x42415b8677067e) (w 0xd5c14f8dd71222 0x9b413482228213 0x16d651d867488bf 0x23c4489881b856e))))) (q (q (q (q (w 0x108c3444b6b8bca 0x1ee44f885a91642 0x19aa344c7e10fbe 0x2bba28dc51b1bae) (w 0x4244774c198486 0x1cc44f88671147a 0x191c3f087df1472 0x60406b83b51ac6)) (q (w 0x2432084c0030b3a 0x145c14f8e1d17c2 0x42447586490fc2 0x35c0c080030b3a) (w 0x8bc4d64109876a 0x12a42d58a5b0f9a 0x266c31e8641094e 0x1f843f386890f72))) (q (q (w 0x23b457a8647035a 0x27c478d468991de 0xc0848d6c8f9b 0x26b62338c668213) (w 0x184c52e83d504ae 0x1e044cd855f0c2a 0x2bd43f087e7148a 0x207444384090c8e)) (q (w 0x30c212bc8ef1852 0xf5440b805b0f2a 0x27e42b0855f037a 0x1e5632487e1148a) (w 0x1384453883d10e6 0x113c4d64c678cb6 0x185c3098a5d037a 0x266c53185610abe)))) (q (q (q (w 0x1f843f38a450f02 0x319c32389ad8bca 0x258409f82570812 0x16740c080d70212) (w 0xaec4cf42578006 0x1d3c4bb81e107de 0x12341d5876d0dda 0x296c0da827908ce)) (q (w 0x1854309803514ba 0x15402b85610abe 0x1e044cd8969009e 0x1f9c3ef89ad148a) (w 0x80c68286470fc2 0x145c12b8e7b0d12 0x60406b859f0812 0x1e5202ac0030b3a))) (q (q (w 0x21ac44f865b09c2 0x258409f88eb106a 0x60402a810901ae 0x19243ef89f11e36) (w 0x375c5b540558006 0x16741da829f0ce2 0x24fc001894901ae 0x15e0c0851700aa)) (q (w 0x128429a8f0716d5 0x2b3c5468cf68213 0x95e06789f91492 0xa8c56b84990d71) (w 0x39c52d861504f2 0x95c3c187af0f8e 0x33c56483d50bca 0x210432d84e104af)))))))) (q (q (q (q (q (q (q (w 0x4fc46388ab10ee 0x1734084892d12c2 0x23c46c7818100ae 0x24fc001894901ae) (w 0x260c336405780aa 0x35fa084c9610a3a 0x2b9a14fceb10846 0x95c1b581850e8a)) (q (w 0x196c270829f125a 0x179445588771082 0x15c4a48945127e 0x23c40c085170006) (w 0x363c02a88c701ae 0x15bc13c86148007 0x1564cd87810bce 0xd5202bc4a71001))) (q (q (w 0x2bba06bc5bd0c7e 0x60631e81390b72 0x239212bc51700fd 0x16fc46c42798482) (w 0x119e0768b8c853f 0x227c126c24d1125 0x115e22b85008a3b 0x2c2a2cec1570719)) (q (w 0xfa42cfcc61133a 0x179e56788f28b73 0x1a2603484630fad 0x24023a2c4391c2d) (w 0x10fc41947959d2e 0x21ae21f87f49003 0x227e7388db109f1 0x2124cece7109f5)))) (q (q (q (w 0x267e241847f0786 0x15a4d6c4530abd 0x55c0364b6b87be 0x230a6b1c26d18cf) (w 0x11126c7c9291326 0x1cd453b4dab88fe 0x20ca39ac2bd06be 0x13ae31e84eb0e8a)) (q (w 0x248c46f85b91209 0x17b448e45b9922a 0x37862f689289b63 0xfa446c859f11fd) (w 0x381e6d88f2b0bda 0x241c47b8c2f17e1 0x381c66888d1123a 0x1e0c680831497e3))) (q (q (w 0x30be66284c103a2 0x37841e98b911e01 0x36625c8cbf1122e 0x2e425f8c9071b62) (w 0xc2cb8595099a 0x24246f08d989723 0x35cc6d44cc59caa 0x20bc3ac4d01996e)) (q (w 0x136c5078e59035a 0x24a46688d010646 0x2fc65f883d3198a 0x248c1f48e4f1725) (w 0x2cea5f8cbf1125e 0x13345f84cc586b2 0xc2cb85951722 0x25041e98e469723))))) (q (q (q (q (w 0x16545c8890d1236 0x200c5734b918006 0x37862f68f331a03 0x190c6ae85591d21) (w 0x381e42e82c91d7a 0x15b444585f512f9 0x381a70bc0351616 0x225c4be4e078646)) (q (w 0x76470b83e907ce 0x17dc61a4e17806a 0xf4404f87b31582 0x1ed45228a190e2a) (w 0xfa4615835f0f5e 0x38660ce803c8f67 0x6b45324e1b9a0e 0xf4c17d82f9017e))) (q (q (w 0x26f444884b294cb 0xacc35187a10eea 0x33ca448c3d314ca 0x1e844de4e1f87a6) (w 0xadc0dd8e2b8d46 0x1d62729c8b51166 0x33c61e9883719e2 0x12a42538e1b141d)) (q (w 0x386e1918e0709b6 0x385a2cfc59f116d 0x30dc1e88d0d16ae 0x27e44f889bf0d42) (w 0x1d5c3b08821148a 0x167c41b8cf30eb2 0x337a2cfc3d307d2 0x167c46688b3057a)))) (q (q (q (w 0x2e523b0c3e909b6 0x33ce1e98cdf857a 0x1c923b0c76111f2 0x1d8477a88f71d2e) (w 0x2e442ca84cd1c36 0x31c23b0c0030b2e 0x136c45c4c7193f2 0x242446789071986)) (q (w 0x165c70d876111ea 0x2e440018595099a 0x232c15b877c8ec3 0x165c26d8e5319e2) (w 0x2cea678c3d306be 0x2cee46988e7056e 0x33c62cb835f19e2 0x234413c8be311c9))) (q (q (w 0x9e62cb859519e2 0x32f41e98d531ae5 0x1d8413c890711c6 0xc2ca84cd0b2e) (w 0x15c40748cc084f3 0x39fc15b8e2a8ec3 0x386c2dc4be391e6 0x165c266892f17c6)) (q (w 0x165449189151722 0x340a13cc2790006 0x249c46080e90e52 0x23f426d890d057a) (w 0x235c34184cd1c36 0x246c1e98b910b2e 0x16e600182790b2a 0x23ac4868c171d7d)))))) (q (q (q (q (q (w 0x16e400185971723 0x250a13cc2791282 0x16e619189531bc2 0x6b45f1c0bf1ca1) (w 0x1e543928c60982f 0x157a660c8db1202 0x255c3d287110d1a 0x17dc2fa85310fee)) (q (w 0x229c7968d1b14ee 0x254c495883d10e6 0x12a42538ec5031e 0x254c660418f9c0e) (w 0x9e4717818f0d1b 0x227c3eb418f8006 0x1a403584390a2a 0x288c06f8c2e9983))) (q (q (w 0x117c05a899c985f 0x32ec1cc81ed1386 0x255425840b5865a 0x39a473080bf0a06) (w 0x21743218559016a 0xb24196804d1976 0x389c4488c2f09b6 0xcb42cd892b123e)) (q (w 0x2d613c8003031e 0x2d41e98cdf1201 0x9e47178953123e 0x2d6001818f0b36) (w 0x24042b887950f05 0x24444958e27118a 0xc13c85b8831f 0x9e471780b50d1a)))) (q (q (q (w 0x247c1e98d4888bf 0x117c2cd85b992a6 0x2d605a82790006 0x31bc40387810d5d) (w 0x9e44a585e511be 0x1a360a4894688bf 0x3344491859b08bd 0x9e44a580030bca)) (q (w 0xbfa05ac0b5125e 0xa22fc26704d2 0x39b23cac5a109a2 0x140404482170276) (w 0x3e406584011386 0x190c2ac8ec51bfe 0x21742cd82790592 0x2d209dc0030942))) (q (q (w 0x203a05ac003099a 0xec4e144019d22 0x74472f8978933b 0x11541574c2f9386) (w 0x29d42b64c6f88ee 0x32ee0088e4a94eb 0x9e42d084d70005 0x337e23185da8b43)) (q (w 0x3b122f3c5e71191 0x1c42678c2d305aa 0x1fdc3d28c9d056e 0x3342681ce2f1d6a) (w 0x248c4978d498bca 0x33444974de19296 0x320c75a4e179246 0x254c0c74e179c2e))))) (q (q (q (q (w 0x38ae2f2894a831f 0x166c2668e171a06 0x2d413c80030b42 0x254c5ed45a18a06) (w 0x2e0448f4d038f9e 0x13246ff803a9c2f 0x13e432180cb0ab6 0x2e526ffc2e30942)) (q (w 0x23bc1e98e4b856e 0x394e4a98e2f123e 0x33c46ff8e599bc2 0xc2cd80b504f2) (w 0x32c72e4cf185c6 0x396425084fb09f2 0x37fe05a82790006 0x2d605a82791a05))) (q (q (w 0x33c605a85a119e1 0x254c48f8e271725 0x16e46f04b939826 0x157c1e9891e8b73) (w 0x33c426685b89c4f 0xc05a859b04f2 0x166c2d08dfe8b73 0x2d62dc8003016a)) (q (w 0x1e522d0c7ef136d 0x339209dc2790276 0x1a845c183a30912 0x1fe43fe84eb0f02) (w 0x36641528a770bba 0x243446b8e0706be 0x250413c893d0006 0x1a846d243a3816a)))) (q (q (q (w 0x17ac29887fd16f6 0x29dc288850f16ce 0x246c55b8d991a36 0x249c1d1859b0b73) (w 0x243449e80030276 0x4ee13c80b51282 0x250449e8cef11ad 0x166c679891a8747)) (q (w 0x243409d88fd0746 0x4ee05a800304f2 0x4ec73d8df511ad 0x243413c893d1282) (w 0x3ccc10f43a3816a 0x24ec73d83a3065a 0x2d413c89410276 0x2b3448d413b8006))) (q (q (w 0x1e9436e859b0747 0x9e40018c570fee 0x23ac05a8941121a 0xb9205ac0b50276) (w 0x26146ed413b854a 0x289a13cc67d1c1a 0x3a9434442e5854a 0x19a4004845908ba)) (q (w 0x1a2633f8517161e 0x12ba3cac0b50006 0x3c3415747ef98fe 0x57427e8551087e) (w 0x2e9c1c385d702ae 0x2c3c3348ae904e2 0x2d43ca867f0a2e 0x11dc2a840b58006))))))) (q (q (q (q (q (q (w 0x55c0ae83bf09fa 0x12a46d585008f2b 0x23924c2c0b9002e 0xf4c3f74ae99702) (w 0x2c40aa80da98af 0x341c70c8ba498ff 0x2e9616484a9094e 0xbec75e81c70b39)) (q (w 0x13ec3218c7f1c16 0x358a2cecba50592 0x31fc17d82fd1c86 0x19dc5f0880299cb) (w 0xb0c1628d3c99e3 0x1de438886bd095e 0x1fdc2fa85f70a62 0x341e5108eb71d72))) (q (q (w 0x28926b1c2bd1b29 0x1c446b94dff819e 0xaf465a8c609c0f 0x382e5cb88ba98c3) (w 0x35aa70cc35f1bfe 0xadc70c4e59816a 0x22dc15e8e0a9c33 0x23e470f88d29cbb)) (q (w 0x2e5c47b4e639556 0x1d2439289931ccf 0x23dc2cf88cc9cd3 0x39a466582bd065a) (w 0x167e26b84db1cba 0x398c6ff832d11cd 0x167c47c835f057a 0x396426b84db1cba)))) (q (q (q (w 0xd7c3f987248b3f 0xcbc1988b908fe7 0xaf43f989931182 0x39642cf88fd124e) (w 0x27e457088e28b3f 0x15c44678783065a 0x2e461e983e91986 0x2e4472ec4d7120d)) (q (w 0x136c484890d1172 0x167e72c859f11ea 0x14442878c351af1 0x341c3ac875703b2) (w 0xfa461588370f66 0x22d447288cb0b4e 0x2fc440e8855110e 0xc8c1af83291c32))) (q (q (w 0x39642cf832709ae 0x1ecc59d8aaa8f67 0x167c191835f064e 0x135c48d47b39cb2) (w 0x23ac46b88c1001a 0xca419383230f66 0x39723d9ce590b3e 0x238c46788b9001a)) (q (w 0xc8c19383290f66 0x167e2668e590b3e 0x235c460800d1235 0x3448347b391d6) (w 0x2cee46788b9106f 0x2e4619383231a05 0x37fa5f8c2bd1325 0x63a61ac35f056e))))) (q (q (q (q (w 0x63e26b859f09b6 0x394c681c3230cb1 0x1672683c59f016a 0x2e44729854b09b6) (w 0x135c2cf818f1a0e 0x24f42dc8926831f 0x63e2cf84d7031e 0x167c0c78e2f1219)) (q (w 0x340c479418f899a 0x2e5c15e82b7120a 0x167634184d71246 0x2d42ce84d71bc1) (w 0x13340c78941122a 0x63e1988658816b 0x16762a88f2f09f9 0x33da2cfc0cf131d))) (q (q (w 0x12541df45b988a6 0x290c0ae81570aa2 0x145c5878669174e 0x95c05a82790cfa) (w 0xe1a12bc0b50cfa 0x19a41388ba70f2a 0xefe28b8689161e 0x11642eb4795816a)) (q (w 0x2e461e0855c931f 0x1e5605a867f0f29 0x135c157c43f055d 0x55c0ae84fd0aa2) (w 0x2c3c3348ba712c2 0x1e5433f85170d12 0x35ba05ac0b504ae 0x131c05b425784e2)))) (q (q (q (w 0xd161a28ea0816f 0x36ca263c44b1a39 0x18f443a47958116 0x112e2258f3490eb) (w 0x3072436c55b10d9 0x155c58a4c1d83f2 0x341e1668ddc962b 0x22c268ec5691cf5)) (q (w 0xb5c71e48b1856e 0x35e62538eaa9adf 0x3bea6d9c17d1cc1 0xb2c6584ddd80d6) (w 0xae125802a9963 0x374a6e2c06b1b89 0x326c2bb4dd38496 0x18e00980628aef))) (q (q (w 0x1f9270cc63f1db9 0xfb461547e594c6 0x28a62978a2887db 0x34da598c0671661) (w 0x4e44b94c2b812a 0x329e04b8ca692e7 0x28ba013ca63004d 0x298c6844a2f88ea)) (q (w 0x3b407580ba9a13 0x2eac6ed40bb860e 0x3472075c6811c1a 0xb5c0154d1d8c1e) (w 0x34de16c8e188057 0x167a5d2c4a11749 0xdb46ff459f856a 0x2ae426c88c69bff)))))) (q (q (q (q (q (w 0x2e5c35189210e2e 0x2d44898359056e 0x38662cb86309c1b 0x19f471ec597031d) (w 0x2ae42df88b29ca7 0x361272cc359056e 0xbdc72c4d858b36 0x4c00887d285ef)) (q (w 0x2e45064e59801e 0x38bc48a40b989fe 0x38661558e18941b 0x38be706852519e1) (w 0x245472ecb4d12bd 0x2b043c28b5c9cc3 0x3342731c90716bb 0x244273ac5c51e56))) (q (q (w 0x1e1c4cd8e7514be 0x19a426b89071582 0x242473085170cfe 0x297e70685251c5e) (w 0x149452f8cf11219 0x27645604a5f9c1a 0xcb42cd865899e3 0x2f965f286768b37)) (q (w 0x36a66d4807f1851 0x36a466884d711c9 0x346c47985170cfe 0x239c05a88eb0a4a) (w 0x346c26b89229b53 0x19dc40287851582 0x24ba706c0b50a4a 0x2d42928e0d1a36)))) (q (q (q (w 0xaf426b88f69c1b 0x2b0433d88050e22 0x38be33d88050f0a 0xc8c26d8ba50171) (w 0x26a454f80b50a72 0x19fc28b866d0012 0x23e415e8bea8173 0x39ec05c8e2f1252)) (q (w 0x9e428b867f153e 0x36a405a85251c1a 0x2d42928d1a84f3 0x2e45f288fc97d7) (w 0x149413c8beb1282 0x398a05ccda9016a 0x1494486890909ae 0x241205ac0b9016a))) (q (q (w 0x92c04040b99d0e 0x156456842798882 0x2f9615a8e0695a3 0xb4418b8c210639) (w 0x2bfe33e8afe97d7 0x1072610c80d07e1 0x146c3344da98882 0x2ee15a80ba8a37)) (q (w 0x85258ec2d11639 0x1a9456b8045036e 0x1a961f5856c836f 0x93a703c2d10629) (w 0xf44ce4e0d9966 0x26aa4cecc5315a2 0x35f24d5c5db19be 0x92470a4cdf8872))))) (q (q (q (q (w 0x337c2804e2f8bfe 0x337e09c863d0302 0x4dc1a98b751af9 0x38bc70a85fd0022) (w 0x2dd6165855b0496 0x34f270ac2c10d1d 0x1c4425782c1057e 0x1de45674d3d8ef2)) (q (w 0x398e44a834c9cc3 0x39d601d803d0631 0x2a62084c1090a35 0x9c44d54a9981ea) (w 0x3a1e138838e9357 0x18a744c26d039d 0x2332749c3910726 0x3a8647f890105ca))) (q (q (w 0x23844808cab1199 0x32ae72f8686919b 0x30b616883911859 0x32fe2808cbf09f5) (w 0x37fa72fcad30561 0x33c0894ea7856a 0x26f453e8ae29d57 0x313a571c923128e)) (q (w 0x3ec64d4c4f85ae 0x248c1e98dba9d63 0x234429188f69b77 0x9da75ac91b1b62) (w 0x3afe31c862f0512 0x8aa442c88506a5 0x3aba760c2ab03da 0xec2644eaf8732)))) (q (q (q (w 0x228c4be4edd807e 0x23ca76fc83910de 0x37aa6cec8eb1b3a 0x2cd64078643166a) (w 0x154476584db0319 0xe046eb845d1352 0x19fc28b8b0f0a36 0x1da4034838e8a37)) (q (w 0x20413c81a31e52 0x3cc7388f1302e6 0xd546598e37069e 0x21c168839317d6) (w 0x2246d440f3826e 0x3b4c0404173810e 0xe3e0b981371c6e 0x34d25f5cde11281))) (q (q (w 0x2e447e4d35856a 0x1e9469a8c9c8173 0xd4a69ac6610fee 0x9e43208da99ba6) (w 0x273c71984fb1b66 0x3726f0c173026e 0x3b1457789731afa 0x14647388c4f0486)) (q (w 0x136c6f084eb0a2a 0x182c28d8173071e 0x1fc2275c089010e 0xad464e460b8f9a) (w 0x19d440287a50e22 0xd4c0cf8ebb0f9b 0x10d432080690102 0x273c76584fb1e52))))))))) (q (q (q (q (q (q (q (q (w 0x197c32e83570a06 0x2fac2758e7b0c16 0x146c07981370172 0x3b4c01d8e9e89d7) (w 0x1f744b78cd08077 0x3c5c3e9801b0f3e 0x35841d0403b8076 0x1e7c72a87dc9bc3)) (q (w 0x284a3cfc7d50fa6 0x34746684e338652 0x29343e9801b0fba 0x257c71647d3894e) (w 0x2cf450c8a790fbb 0x39ec33a88051006 0x140421f8e92949b 0x313c76281391c6e))) (q (q (w 0x2e9253cc2d115a2 0x3a1c68ec32309b6 0x2edc09884f71d8e 0x12a4762863d1da6) (w 0x28644af8c9c9d3f 0x3b1e40288030f4a 0x170c2ee8d1d0cea 0x92c74f8e93087e)) (q (w 0x29e431e84a91d8a 0xb4428d8beb15a2 0xc5c26d8a1294f3 0x2e4c46b4e9f864e) (w 0x1fe43c08e9f0d5e 0x13e42818e170cba 0x2e4e73d83c10a02 0xd5418e8e331c0d)))) (q (q (q (w 0x3b140d481a71c2f 0x146c1688beb1726 0x6a65bc8a7902a6 0x214c27c843b0ab9) (w 0x197c32e83570a06 0x19d419188031432 0x2de40d48391149a 0x146c73d8beb09d6)) (q (w 0x347452641a994f2 0x6a628d8a790352 0x20cc02b899f0809 0x1104171851507ba) (w 0x327221dcec50ab2 0x1fdc3d2872715ca 0x2fc05e80df0cc2 0x60466f83571a6a))) (q (q (w 0x4e44e786430a06 0x2fac627843b05b2 0x10ee641865e8303 0x21f45db85dd06ae) (w 0x374c27b888490a7 0x214c354839b0b86 0x129c2548ec50496 0x2fac0c0863d0c82)) (q (w 0x6845c841818172 0x13e40988ebb0c86 0x214e16589cf09f6 0x3ad44cfc3d3196d) (w 0x201442987d31a0e 0x140c4e78a4d1e36 0x182c32f865d06ae 0x146c5f581a90302))))) (q (q (q (q (w 0x39c46f2418189d6 0x248c72a89468353 0x2312275c92f1282 0x2ae2305c8c112a6) (w 0x304c49347d3856a 0x2b44279803a90a7 0x14dc1688b7918a6 0x1e7a01dc1810a72)) (q (w 0x12a405b8d791e2e 0x28643ee479f894e 0x3ba44028803167a 0x293638b8b488fbb) (w 0x3b12084c67f0211 0xec5b7855b1b2e 0x14dc56881091d26 0x1eca01dc2d10302))) (q (q (w 0x324c0e88e210d36 0x1e7c27f8343063a 0x149416885390a6e 0x1e7e6cb885906fa) (w 0xc9c58e8a4f062d 0x11643cf47b385a2 0x19b433484db1bae 0x1e7e01d81810cfe)) (q (w 0x200c19187a50dc5 0x2fac77487dd100a 0x1494168803b0f3e 0x3b1c33b403b8302) (w 0x2c8c26d860a8dc7 0x2e433b88050f0a 0xec0848beb10a6 0x22ea3cfc1810a4a)))) (q (q (q (w 0x2b3448b88f713c6 0x278e3d28b3d1c5a 0x136c4f188051dd1 0x19fc336835706fa) (w 0x604292879f0076 0x182c1978f3093c7 0x200c16587851646 0x214c77487dd100a)) (q (w 0x1e7c4f180b909d6 0xee0c085250076 0x1b8c1ab82cb1109 0x145c0318beb169e) (w 0x149401d850309d2 0xee0c085390a6e 0x2d2031ca0d1219 0x191401d80b594be))) (q (q (w 0x14c43af8f208077 0x29d45ac87b508d2 0xfa413a80410d0e 0x393c60788df1192) (w 0x22bc43d8923128e 0x35e205cc92f1282 0x266461d40b7816e 0x303c6f88d410f7e)) (q (w 0x1efc6618bce8303 0x37c472c8b091a82 0x8ec789808289d3 0x2f12275c9cf048a) (w 0x5bc0c684fb02ba 0xa1c31b46e38aa2 0x3ca422c862e8f3f 0x5fc2a6854f1de6)))))) (q (q (q (q (q (w 0x38dc1c781010c1a 0x1a0c2cb818f1b0e 0x23da3eec1370112 0x21ee47c88fd19a2) (w 0x24bc479859f1191 0x28367348e0a93c7 0x3a41f483d318b9 0xad445a88e511d6)) (q (w 0x3a9c45e4a5f941a 0x297e4f18a5f11ce 0x19041a9835710f6 0x152427d8db30b6e) (w 0x18c431c85dd0912 0xf6411081370d06 0x9e40d545b782e6 0x3b2c6d9863d0c82))) (q (q (w 0x864738889f139e 0x19642db82ad043a 0x165c0c78d871ace 0x1f740b9803b0d06) (w 0xf4c642421d8076 0x23dc4708d7307d2 0x297c47c890511fa 0x3c7424485b786ae)) (q (w 0x17245e88e711662 0x63c6c38d67043a 0xec09b86830b2e 0x126c2a48f28843b) (w 0x18dc1358e7090f7 0x183443d85510c5e 0x4dc3ee8171043a 0xec2cb86830112)))) (q (q (q (w 0x89c100834c843b 0x2f64132826f1d0e 0x1b8c28c8e71055a 0x8741cd8181092a) (w 0x63c0268d871ace 0x2e7c01d86830b2e 0x3c12100c03b0d06 0xd541a682270262)) (q (w 0x21c045828f17f2 0x15244d38350843b 0x386431c828f043a 0x1f7615585970d06) (w 0x227e2758f0909f5 0x227c73882571349 0x26d449747dd8fba 0x108c506892911ce))) (q (q (w 0x152432082b309f2 0x18e42ee85ff043a 0x165c0c7804d1c32 0xc124d2c2ab0d06) (w 0x74473387490e4a 0x13ac1a682970566 0x39c24dac6370a92 0x2fe430e822704de)) (q (w 0x5bc4d28e87136a 0x361c6b387dd0262 0x1a0c2cb818f009a 0x80415580870116) (w 0x16dc78e47dd8076 0x39c403685d90262 0x2f0c113848904de 0x1aa47098e190c6e))))) (q (q (q (q (w 0x1346c38d670fba 0x21c3418597031e 0x16de01d82010556 0x20c3eece711e25) (w 0x384c0f381c71c6e 0x16dc196822b045a 0x361c10080870556 0x1a0c2cb818f009a)) (q (w 0x2d7458441e78076 0x732100cdf11cb2 0x89c16b85b784de 0x18dc31c8bf9043a) (w 0x165c6b386830a8a 0x87615585390a6e 0x1aa44d2c5450c6d 0x804155804d043a))) (q (q (w 0x79c29285370a72 0x1a0c6c38597031e 0xa4c31b421d8076 0x874196822b0a8a) (w 0x14dc29c82010556 0x63c02681e70a4a 0x79e01d86830b2e 0x876044838f0c19)) (q (w 0x26d65e78e831611 0x9dc12f82690699 0x39640068c3a941b 0x232252fc7bf179e) (w 0x248c47988df001a 0x29e61b68ae894eb 0x11fc2ce85031092 0x297c24a8dfb0bba)))) (q (q (q (w 0x136c53a868301e6 0x2b4601d8d6703ce 0x136c56883330cb1 0x2b460f3803b0d06) (w 0x1764663826f1d75 0x2f0c3188d7d058e 0x36c6ee4ae98596 0x17f43718cc71ce2)) (q (w 0x874274849517b2 0x359c71b8a0d15d2 0x2a4c68182cb03ce 0x13a601d868315a2) (w 0x9947388f1d0bb1 0x126c6be83531b36 0x3062574c2cb1bf6 0x2041108e711afa))) (q (q (w 0x5cc5ba83d91b66 0x22409b8ae90c1a 0x2b4468184e90736 0x79c01d8d670d06) (w 0x14dc29c82008443 0x95c5de42018a4a 0xc74371863503fa 0x283452f80ff092a)) (q (w 0x1a0c16884db01e6 0x3ca2274cd671c6e 0x1534779863508b2 0x136c080817f0a9e) (w 0x38dc3418137071e 0x79c01d820109d2 0x2b465988bd08a9f 0x6400884031cf1))))))) (q (q (q (q (q (q (w 0x2122574cbcd135e 0x136c3714b3186da 0xd341598b968dc7 0x3ad46638e8715d2) (w 0x804341863515a2 0xf4c15a8e109693 0x39645848d411876 0x2d2424484951be2)) (q (w 0x9a412f83509693 0x79c09b854f04ee 0x29c45cb8eb48a9f 0x9a4506825f0566) (w 0x153c5a4827704d6 0x359c0f3820109d2 0x69c0fe44e98076 0x136c5bc80ff063a))) (q (q (w 0x2e0475a41a785a2 0x3bfc0d389b50bfa 0x87437185031ce2 0x38dc27485dd0c46) (w 0x79c10082210d06 0xef420141a78076 0x13bc2768e7916f2 0x6360c6835319c6)) (q (w 0x2b446638ae91d0e 0x3cc34184db05a2 0x6320fec4951ace 0x9dc134806704be) (w 0x297c24a81fd0c6a 0x1a0c16884db01e6 0x2adc75a418d9ace 0x18d42818ad103fb)))) (q (q (q (w 0x16f2201c68319c6 0x3ca427d82790c7a 0x9e609b89cf1d96 0xe6c24d86290a92) (w 0x804110818d034e 0x7f2274c1e70076 0x97c1a9863f0b7a 0x140c738826b04d2)) (q (w 0x5c42748ce30806 0x6346dd839b026e 0x359c0f382010442 0x21220c6c1a70076) (w 0x6740d1827306ae 0x3fc32b83191aba 0x140c28a8e71130a 0x297c23f85fd0b3a))) (q (q (w 0xb4426d80f314ea 0x189431185dd0d06 0x804110818d0c36 0x3ce01d8d6703ce) (w 0x1e8c62789730101 0x146473884db01ba 0x5c43068ce302e6 0x186c079839b0112)) (q (w 0x8840d3818d0c46 0x2cd2079c03b0402 0x2e945078b790342 0xb2c26d8e1b0646) (w 0x9dc60c8080831b 0xb1c31a87070736 0x2dd40e08ad11afa 0x39c44d78eca8343))))) (q (q (q (q (w 0x32cc1aa863506f6 0x4dc1658a0d1462 0x3bf40e28ef0834f 0x39c426d86571606) (w 0x5c467185150a32 0xb2c3418089034e 0x7f61378efc834f 0x18d428a85191ce2)) (q (w 0xe6c71b8a0d0dc6 0xb2c34181a1034e 0x90c5818eba8343 0xd4c28c8e71112a) (w 0x35f4165813704f2 0xb1c72a87d4834f 0x446f88e591612 0x69c1cd800f0026))) (q (q (w 0x68424d84950c52 0x3cc0c682010442 0x39c20d0c03b03ce 0x338c6be80811832) (w 0x5c45ba81c100ae 0x22410e84050c1a 0x3bf20d3c3b50c46 0x145428c8d7d1cc6)) (q (w 0x69c1cd8e370dc6 0xb2c0c681a10c46 0x1a0c100822101e6 0x3a1a079c1e70076) (w 0xd5431881a18262 0xc741458285069a 0x136c1c88e3701fe 0x21c6b3868305a2)))) (q (q (q (w 0xaa473886e2834f 0x21c3418637050e 0x21f402b80828403 0x3a1c5de81fe843b) (w 0x1b41548631052e 0x1524275889f0262 0x126c0d38d670d06 0x156c6b742218402)) (q (w 0x15c2e48083039e 0x62a0e7c0870116 0x32dc40287f712be 0x12a46f2418b87a6) (w 0x2f442e481cf0a32 0x62e0c58eb484bf 0xa1c148863104be 0x80424d83dd0442))) (q (q (w 0x359c34181a71b76 0x22c20281e70076 0xb440ff41a781e6 0xa5c12b8bbd069a) (w 0x39c411d82a90c6a 0x80604386830dc6 0x24742b78d4d0f5d 0x1fda110c91b1b62)) (q (w 0x884330825f933e 0xd3427c83570a06 0xa2c0f9855d0782 0x35e418e8b7903a2) (w 0xb4426d8a7501fe 0x3cc043808b03ce 0x7ce01d8d671c6e 0xa5c0ff8b0d1779)))))) (q (q (q (q (q (w 0x267c3fb805f09d6 0x8740f98dbb1d6a 0x38dc100862d0836 0x10140f3803b1ace) (w 0x17e0d380f30116 0xe447018ad10315 0x20c2a489ce83e7 0x10140438e8500ae)) (q (w 0x106c314818b0116 0x17c1c88dbb03e6 0xec6b38683034e 0x385a02bc0f303ce) (w 0x383c10e405f85a2 0x171c5e883dd0262 0x190416b8f188317 0x11841a68aef0c7e))) (q (q (w 0x331c2ec8e8708b2 0x18bc14182a90316 0x4e410e41a78c6e 0x7040c58ef901ae) (w 0x68431a40d78492 0xa2c142834d06aa 0x2dc0a98859063a 0x359c34182d109b6)) (q (w 0x201205bc0870116 0x54e75a8677133e 0x1a0c0d380d7016e 0x10140f3803b1ace) (w 0x15c29280f30116 0x19da05bc0570a8a 0x1a0c4d241a19776 0x7041ee81ce834f)))) (q (q (q (w 0x73c5668eb4839f 0x101432f835715de 0x1e9450c8af90116 0x69c33b88051006) (w 0xa1c148828d1b76 0x15c29280b70722 0x3cc0f3803b1ace 0x267c402867480af)) (q (w 0xa4c02f8eb5016f 0x17742ff828f052a 0x3cc0f3803b00ae 0x17e1e98afc80af) (w 0xd5c05c81cf9d6a 0x18bc141818b069a 0x21c341860f0c6e 0x3aea05cc08b080a))) (q (q (w 0xd340988139112a 0x2e20c5c2cb1462 0x126c16586831526 0x2d6a05cc18b1afa) (w 0x250449181f39c9e 0x35c0e7c1cf125e 0x126c10085250172 0x10140c583571afa)) (q (w 0x19c0fe40b98116 0x18c46be85ef15de 0x2bbc04140d79786 0x2dd40e085591afa) (w 0x116427e41c19c5e 0x7f66be834304ae 0x15440ffc4db02dd 0x221475d826f1ce2))))) (q (q (q (q (w 0xa3416581fd15de 0x80429281528403 0x35c0e08e03198e 0x63405c828d050e) (w 0x3cc02b81e70d06 0x2b8a0a9c03b1ace 0x250448288df03b6 0x147404d897c8403)) (q (w 0x14c404f8c69142e 0x1fe433b8d191466 0x27c45408a030ebe 0x26f43d087a9132a) (w 0x39dc0d682011d6a 0x18a46be85ef04a2 0x35c0e081530936 0x359c05c8287051a))) (q (q (w 0x15c0c680f304ea 0x2e601d868303ce 0x14543718525039d 0xd341ab8d7d0936) (w 0x2e42ff828f052a 0x21c02b82cb031a 0x359c34181e701e6 0x14e452f403b8076)) (q (w 0xec05a40578a6e 0xb64537403b8c8a 0x239c59188b4816b 0x264a05cc95f11c2) (w 0xad451d40d796c6 0x179c2dc8e8a81e7 0xdac1b4872513f2 0x23cc46489e31102)))) (q (q (q (w 0x24bc42288af120a 0x2bbc16b808282a7 0x1a3446f418d910a 0x1e7c1cd41c19296) (w 0x135c01d41cf8d52 0x79e30588c88077 0x379201dc4cd0075 0x30b2100c06b0a2a)) (q (w 0x1a0c71e421d864e 0x9de64d87b28443 0x9da13ccdb11235 0xf42c14277843a) (w 0x120c2c1429787fe 0x11f42be43438afe 0x26e414b436988fe 0x15f214bc59107fe))) (q (q (w 0x3b9a1e0c58317f2 0x100e2c38e950346 0x7d40d18ee71b95 0x182469741f58afe) (w 0x21f43038010880b 0x15f414986088837 0xa942d042938b06 0x120e476894311b2)) (q (w 0x13a600980111db9 0xfa275c3f912b9 0x13ec09b83c10772 0xfc2c1451d89f2) (w 0x12a4772454f807a 0x16762f08d7e8abb 0x2332241c48311fd 0xa5430445a19d92)))))))) (q (q (q (q (q (q (w 0x293c4d8857e8b73 0x12a42a745e78782 0x12a476c45ef894e 0x115c581460d894e) (w 0x186e11f835288af 0x188e23f847d1629 0x189621f86051375 0x115e09c8457139d)) (q (w 0x5ce0b98ee50101 0x20ca314c03b0bde 0x153c22080130c0e 0x80431485e71c6e) (w 0x18a628d803b0bde 0x18b641d84411065 0x4c5e78d5b0035 0x17743038c3b181e))) (q (q (w 0x95c014462d8c5a 0x18b44e78c19001e 0x8040d48d9102e6 0xec31485910a36) (w 0x8061ab818a82e7 0x356c1528c3b1302 0x12a4040879b1c8a 0x177408a462d894e)) (q (w 0x12a441d801b0f36 0x18a42c88173094e 0x388c01d41738076 0x1a360b9862985ae) (w 0x36a21c7c38f0835 0xb5c1c785e7026e 0x10ec53a441b8496 0x1b8e01d829709b6)))) (q (q (q (w 0x1c1e26e843b02a5 0x23cc73f82b50275 0x4ee4a5890511be 0x5427087070dc5) (w 0x25d46be47078032 0x106c2ee870703fa 0xe4c09b835306ae 0xb5c34684a10bce)) (q (w 0x146c0b9838f0496 0xde44b2441b8076 0x15ec37181ab03fa 0xd4c1ab8dd30bba) (w 0xb5c00c8015026e 0x164428d838f0496 0x106c72084a10b1e 0x3a520fec03b02e6))) (q (q (w 0xffc0fe80110c0e 0x106c2c78e410942 0xec0b980150032 0x7f62f0891c82e7) (w 0x157c1e9838f923e 0x15ee1a286428837 0x7bc2e981cb04e6 0x8ec0438d91050a)) (q (w 0x15ee043857a83df 0x1a3642489e31209 0x136c3468a7902a5 0x13842bd834d05a2) (w 0x8ec28185ef1b22 0xec2bf85dd1ce2 0x21c2f381ef0a36 0xfcc738841d0a02))))) (q (q (q (q (w 0x382401f851d0772 0xec2f7829308ae 0x10ea0f7c1730a36 0x19843fb87a50836) (w 0x190c4d385030382 0x5cc2c7859106ae 0xd4220dc51b0076 0x39c4202823b1cee)) (q (w 0x174c28084fb0772 0x16446c881cb0a36 0x38e211dc4571db2 0x3c4c27c82730772) (w 0x157c1e981fc86a3 0x1e043fb87a50c2a 0x23ba0fec65d0ff2 0xa6435081fd0366))) (q (q (w 0x39c432e82730ffa 0xd2c72d83510a06 0xb440e0823b026e 0x174c2c7841b0c86) (w 0x7bc2c88d910396 0xec0b984571db2 0x5cc01d860d0a36 0x7f665287f683df)) (q (w 0x168211dc62903dd 0x1c9c1a5c483136e 0x10ec32f8c270fee 0x135c1ff413b8276) (w 0x640b9829306a3 0x8ec01d84a103de 0x10162dc834c8527 0x70420dc1fd0cbd)))) (q (q (q (w 0x146c0b98591035a 0x120e1ab803b0526 0x3b4421d834b184d 0x70432f87f70e4e) (w 0x18242c38b1503a2 0xd5c2418ee1010e 0x146c2c882d7002a 0xa4c2c783ff02e6)) (q (w 0x12840f780190076 0x10142c3434b8476 0x67616b819d033e 0x4dc3048ecf06a5) (w 0xd2c0ce8ee1010e 0xec149858f07fe 0x7bc16b801902e6 0x16f20b9c23b0942))) (q (q (w 0xd420cec2430b92 0x6740d487dd0942 0x6762c485fb1802 0x54c598898b11c1) (w 0xacc16881a50442 0x177430181d10c86 0x3644270857d0b06 0x147428184cd0a36)) (q (w 0x16242f7819d08ae 0x2aa20f7c03b02e6 0x1a0c2c482a90a92 0x10741dc81ee8477) (w 0x153c3ee851d0476 0x16240ce85ef08ae 0x35f20f7c03b02e6 0x5c419985510a2a)))))) (q (q (q (q (w 0x28fc0d1835306aa 0x21ec14b83ff0b06 0x128432c84d709b6 0x2ac40088137197e) (w 0x7bc00a801905ae 0x5cc2c48683033a 0x39c427c41718076 0x10fc302886b1c92)) (q (w 0xb8438841738c4a 0xf720cec7a50aca 0x2141fc83c309ae 0x13e428085150272) (w 0xec0b88e4906d2 0xf4c0dd88d083df 0x1fdc3d2855f0ac2 0x190a11dc1c10cba))) (q (q (w 0x7bc1da84eb1a6e 0xec0b88e4902e6 0x247a149c62903df 0xa5e46288db001a) (w 0x35f209dc3570275 0x135c1ec813b0922 0xd545de84ed0ba6 0x7ac0fb81a30736)) (q (w 0x146c1a1836903a2 0x5c40b9808b0112 0x7bc16b80190076 0x7dc5a543438526) (w 0x3bfc1a9839b04da 0xb5c73884ed047e 0x74409d8bbc8697 0x13dc248806c8277)))) (w 0xd341a7823f0262 0x35185ae 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136355080093915),(3,30830375736082308503060484),(4,139101912670389),(5,7932955736791659724959),(6,40135731519513),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,169328347734036),(19,881436279996918314391249747974),(20,1062978720179380399),(21,71637525696214962529476771),(22,188186834760201105790816354310),(23,106663500726279),(26,24025817095),(28,106663500726409),(29,16711991515),(30,106663836401810),(31,109414427410578),(33,118486831746674119514849304),(34,145140366901257),(35,23019364444),(37,11275534473),(38,13423018121),(42,233653805047855),(43,67405695018238754472394904),(45,15089778950057228369924),(46,2292105426830165765949484571869188),(47,8389206076),(48,1035952722691031239),(49,1135039062929260602),(50,11807213270257088299032),(54,13691617436),(60,14942214005766452543494),(61,14758836437238692413464),(62,175928102060061),(63,1153060609002922204),(64,106663500832914),(65,106664373272722),(66,113812473921682),(70,25636331551),(71,208915598319645),(76,6789217068525211025559),(77,186925365960777),(78,202317723590735),(79,25502392349),(80,175930249420841),(81,1540282755445858323),(90,986392784549527699),(91,901193),(92,940937800910492277363889381470),(93,6287802019077125185721775891283972),(97,1387141674135920659),(99,614090803816416128958354473145),(101,126457461932231),(105,10182836931263069331474),(107,1535775305380544537),(109,85772108734610),(110,98966516727957),(112,896358657511835719109953552418),(115,188022327074841),(117,16980517045),(119,10256632915856673923090),(121,25703145525),(123,968380583385489559),(126,100065961246871),(127,963857191877664914),(128,963870386017198226),(130,64987548177061670326337688),(131,6612365143110770105195554492588041),(132,1139547610694770875),(136,1261060124546637832),(138,7584202793),(141,8892402627248079167657),(145,15121510078609214046209153087049875460),(154,986394981894971547),(157,41875550224943095659263370944604070051),(164,7584178217),(168,129660688624812113319378964),(169,76170222661939284124074074),(172,66801195160903945496641682),(183,10805797016),(184,9187496484283631648955),(185,71032915316057094101786811),(189,3023177),(192,623986464932059353678246822040),(195,8892389092256921264297),(197,75263712800702246753312936),(198,66195846807381092649484442),(199,1153058409375146137),(200,23891075107),(206,231451761483797),(208,8389378108),(210,819753550150434983),(211,9187564047075007783088),(212,8670969634171383144620),(215,27984846867),(217,175930249486384),(219,528167416438781946445677060562803386089476),(223,10773132750418941878306),(224,1135039063197548668),(228,94569275629730),(229,98967322140834),(230,98967590576290),(231,77380144830929270763602078),(233,170427993628707),(236,196819493969961),(238,1139539913106489500),(240,10846928735012546469922),(241,10847144907794660253730),(242,10847144912193109418018),(243,1135039062928982040),(247,75264487726101622985023650),(249,623992510446339891247224381513),(250,39549238965625904945682279631582281891),(253,819750800968704162),(254,3121188),(255,16711426203),(256,75263712800701696594739261),(260,463044587385349296835645391002),(262,162730741145638),(264,4464440851153048338457),(269,2916517),(270,1121499123834806441),(271,3407982),(272,136905372278937),(282,57491281268285738268900803298793144324),(284,10994736877532027912235),(285,76171182126829293833781301),(286,8781713157803979694253),(288,27716444213),(291,1058459173606678686),(294,1477298338944311313),(297,1342104578082299938),(299,15906611389),(300,11216124833512066236456),(302,1914088669464338473),(303,3121225),(315,9187406393047214530718),(316,1053968770064572488),(318,1342104577746755623),(329,75264487726101622985212091),(331,8855337967675237072949),(335,11364248284083979247669),(339,11216124826914795126824),(343,72544220132995625022742728),(344,72544109294885952004866184),(355,8670956115124821647541),(369,1058467972988494019),(370,62129588387881),(379,92369177763893),(413,1724947384142487611),(417,75264487753125419974090939),(418,103915862605979),(421,4685796234142525017790953527992478),(424,39216688548049337299971665277276872867),(432,169328750534685),(434,208915598368813),(436,1044962122311262411),(443,2515206976177037316018260806860804),(452,138551150198964),(453,3187019),(455,1080992566852051016),(458,12819316918),(459,9445872498505571590354),(465,195728506421350),(472,1914070528260866115),(474,15638159557),(475,4899381273),(479,77380587629362529189978298),(480,8560329705973794521246),(483,409875398537920550),(488,23891386441),(493,25568968736),(494,13691846853),(498,68725584355381),(502,6912925775),(503,12027664488512367419458),(504,12027736546106405347394),(511,963883583378350274),(512,58639691468378040452792471),(513,2654103137087312339701208929777900621367894162),(515,855785096552456355),(518,26296830071498064200409110),(522,195726493040698),(524,74962256325246109491724454),(525,8389099556),(549,1486240109874995269),(555,70730351788228314702241939),(557,1135043461647220856),(559,815249400968618132),(563,17115575191170419564760689313000325124),(572,963885232645791938),(582,1513254010252525640),(583,1513271052884099148),(584,8707854108522142318788),(588,196819494297679),(591,7382818854),(603,186923151335444),(609,39881586526911833660153123659926192186),(611,1486237360290619461),(628,67103316034432797427089554),(653,1139547609822355643),(657,60480052191273),(660,1540281106178498585),(679,8560329705972988919954),(686,124259512311955),(696,1540278906014588953),(699,71939609662749818309951646),(704,8892389116999288537254),(717,1153058407294869673),(718,7584178250),(719,391846156621488153),(721,1531261260258500645),(727,3088457),(730,901170),(731,130304208838818),(732,1080995317913600191),(735,169328750534697),(745,138554573168874),(746,71939757254703061325463722),(751,1630365194696581194),(755,8560329705973794463902),(759,8560329705974667042978),(773,1080990364607684632),(779,202317723713553),(781,6936818042713255731354),(782,8892407134145973289120),(784,208915598254117),(785,1040445327000658083),(787,963872586918969395),(790,338957629349737836779106157518704174047342),(797,3538994),(819,8120926276),(828,60480052510758),(835,196819762864198),(836,9335174019664737419445),(837,14499438098204019703812),(839,14647012050793696116740),(840,1338782651207984607975840436764676),(841,14942159955973048942596),(842,14794631044877875544068),(843,15089787958356128956422),(844,27985420380),(845,58830785069094),(846,22817767497),(847,1477228511432826888),(848,3547457),(849,3383346),(850,1612349146651091011),(851,89620667891861),(852,131404458803358),(853,3318025),(854,991305),(855,202317723713577),(856,14610163604140780027908),(857,14794640053176776130566),(858,14942204997467551956996),(859,122103647846613067556470802),(860,14351918195407746891782),(861,94569275646117),(862,14610172612439680614406),(863,117570176023058208151322642),(864,1261025489796145174),(865,235235811468354868127023104006),(871,3449113),(872,1121499673590669476),(873,2793753),(874,175925820301360),(875,3219739),(877,1860027332732420163),(878,131952670105653),(880,1612349146651156559),(883,3219749),(884,3252517),(886,3186983),(888,3252519),(891,3449129),(892,3481897),(894,3547433),(895,3186987),(896,3219755),(903,3473458),(904,3448882),(905,3506226),(906,3514711),(908,2547822),(909,3449141),(912,3547445),(913,127248224209580919366279190),(915,3449143),(916,770076078898024136238843502614),(918,3547447),(919,3383611),(920,3416379),(922,68723436609562),(923,1139540462862295221),(924,106663500726277),(929,1445695617258520584),(930,8781708649257825427661),(931,3416411),(932,3416114),(933,3219787),(934,3318091),(935,3187015),(937,3252551),(941,3449161),(942,3481929),(943,3514697),(944,391851654179504153),(945,945820043848148875719020249094),(946,106663500726289),(948,1121500773102297254),(955,8120926281),(956,3449173),(958,306277763567206425),(960,3481969),(962,3449175),(964,981891382267494490),(966,3129583),(967,873800593164091450),(969,10920981438528873594905),(970,932356736383549611),(971,3187039),(978,3449189),(979,2793545),(982,8892393620597372223599),(984,2941038),(987,3383659),(988,3416427),(990,3481963),(991,927837191354384408),(992,23958618180),(994,3137905),(997,8781695141208057520291),(998,109963243274295),(999,1080966177231274096),(1000,423386197420032025),(1001,1387141674270367769),(1002,1053948976305422442),(1003,67103500542403732950991004),(1004,1135013769598091388),(1005,873798394140835894),(1009,409636),(1010,13135396861812385611816),(1014,23891124265),(1015,6174572594),(1017,20871880763),(1018,1071985919098699949),(1023,7382745138),(1024,623994324130717185557332091084),(1029,51681006362665),(1030,188022327468054),(1031,6789217068525479542932),(1032,8120926285),(1033,8892371085556134215816),(1034,1387177408666705961),(1035,20855925909872747059740678),(1036,8389599309),(1037,7382458421),(1039,210014103592991),(1041,1720437187243892823),(1043,76473302905768810835624082),(1045,207265324556375),(1047,27984994340),(1049,76171182144862937689981130),(1051,7379535330903905869849),(1053,8781690634857503539346),(1055,2916419),(1057,68723436593193),(1059,8781713157805590323373),(1061,968378385838825619),(1062,8043600154838470156311),(1063,6936804533563573993620),(1064,1720537788530892836),(1065,1135039062929490006),(1067,1071984270166769859),(1070,129206710608035),(1072,75262569062031781549850772),(1074,8892402627248079315142),(1076,72846562340430665466871964),(1078,8892402629444485013660),(1080,1071983718196175011),(1082,1076480721626194084),(1084,10920801280799883427865),(1086,1071985916682657955),(1088,1396163716932083737),(1090,846779546229661850),(1092,27985150020),(1094,8781713157805590405283),(1096,103366442524745),(1098,11476992165),(1100,68723033915412),(1102,981897980142665818),(1104,1044962122310475815),(1106,25502392411),(1108,21475328017),(1110,1441220607819079721),(1112,68723436593172),(1191,8523301092793580413097),(1192,991282),(1193,8389533799),(1194,22885146716),(1195,14462598659850004201478),(1196,1582191371073917402547305542893572),(1197,175930249535536),(1199,25502392373),(1200,139104127639708),(1201,25636429871),(1203,66526762426390),(1204,3383607),(1205,207261633257494),(1206,544992183452057641),(1207,873787397950546031),(1208,1541626551262151142884897198227460),(1211,14351864145614343290884),(1212,1612350796187099174),(1213,14499483139698522718212),(1214,1582216129875072045039775274549252),(1215,23958790251),(1216,563012083210747952),(1217,1139541013624758459),(1219,4563812372),(1220,27985149972),(1222,129208120131762),(1223,1080994218401947820),(1224,463922444840394825),(1225,1396163716932059161),(1226,3481957),(1227,3481668),(1228,562997785868541977),(1229,3481959),(1230,616565172294936446616351424674),(1231,3448905),(1232,544968543817842713),(1233,991300),(1236,140754468577483),(1237,76171182140350540895723674),(1238,23891517517),(1241,563010433741979690),(1243,170427993727014),(1245,1071985917487964323),(1246,23891353636),(1247,3383655),(1248,22817767501),(1249,1121496924677259414),(1250,1540287703517159497),(1251,27716886635),(1252,3383406),(1253,3088623),(1254,991342),(1255,999920078253678739),(1256,3088478),(1257,991326),(1258,8523413693780588830886),(1259,62129319952434),(1260,3137879),(1261,23019241566),(1262,27716673615),(1263,2433145),(1264,169336870682629),(1266,8389042217),(1267,13909205359683929710617),(1268,1612349146651025481),(1269,3088753),(1270,8120729636),(1271,66527836299334),(1272,3383679),(1273,3137913),(1274,8121098343),(1275,2924853),(1276,3416405),(1277,12581008259530182959129),(1278,3023169),(1279,8389599324),(1280,40135731519508),(1281,3514709),(1282,28790259732),(1283,824258248953872534),(1284,3137657),(1285,3137572),(1287,69520023853918551547347096),(1288,2547833),(1289,117658147291287),(1290,8120729620),(1291,2785285),(1292,3416445),(1293,68727597662267),(1294,68727597662268),(1295,2531378),(1296,208915598639163),(1297,1121500773102297238),(1298,562982942327324692),(1299,62129588387888),(1300,227056735150159),(1301,188023938146383),(1302,3959857193),(1303,427445830382119131186949759176015922462726),(1304,855787295844245658),(1305,3129423),(1306,66528037683280),(1307,3088705),(1308,3449209),(1310,25636511847),(1311,1044962120432017571),(1312,3514649),(1313,139104396091548),(1314,3416421),(1315,8121073758),(1316,3416373),(1317,25636249679),(1318,1855516035516899364),(1319,113262516822174),(1320,1040432131384615062),(1321,8892389116449197318345),(1322,77380144830929271837483184),(1323,2924841),(1324,8781695141208057634985),(1325,196820165517350),(1326,196820165517382),(1327,62267059218526488031903896),(1328,3121493),(1329,2916357),(1330,846777897163571273),(1331,105015844069534),(1332,3137604),(1333,210013633888335),(1334,66527366266918),(1337,5),(1338,9298059832042410147964),(1339,25502392379),(1341,2924654),(1342,2941285),(1343,1387141674136010777),(1344,3383639),(1345,210562785665094),(1346,175929444237353),(1347,25703252004),(1348,3137917),(1349,8389509212),(1350,169328347815956),(1351,1071985919501590726),(1352,22884679716),(1353,1153058409375244441),(1354,968374537346662553),(1355,115463853794978558131003447),(1356,64986552030362042941857945),(1357,77380144857964063808151721),(1358,77380144848956314797605033),(1359,1153060608600146101),(1360,71939646596776409353797790),(1361,10330505466592283009044),(1362,8560329705973257380003),(1363,8389599277),(1364,77380144830941916288123055),(1365,16710811720),(1366,130307833176236),(1367,9445872496305608679618),(1368,1085495069048692899),(1369,70126220762173494508462216),(1370,23958888540),(1371,8389361737),(1372,1387141674136125465),(1373,208915598639157),(1374,8120926228),(1375,25569230868),(1376,1540287703718486089),(1377,27985420341),(1378,25301065781),(1379,8389599285),(1380,557076),(1381,10994759399378321236002),(1382,2916425),(1383,186923151171609),(1385,113261375971486),(1386,991261),(1387,14315015698961427202052),(1388,8523251546600273944726),(1389,9150512907099087233144),(1390,21475205157),(1391,598036),(1392,186921540558873),(1394,170427993726998),(1395,25636462695),(1397,8121049191),(1398,1396163716932083743),(1400,423386197688508441),(1401,8781690634858308944030),(1402,991268),(1403,544968543817728020),(1405,23958888508),(1407,1139547611097424059),(1408,900819989421588534),(1410,22817611796),(1411,2916429),(1412,1035941175671111782),(1413,1612345296145539113),(1415,140754468692156),(1416,139104396083420),(1417,7584202832),(1418,1071983718196240547),(1419,1153058409375244457),(1420,127008827916394),(1421,8120770596),(1422,9187320822454331687062),(1423,846779545692692634),(1424,210014305083486),(1425,1540282755446136857),(1426,1040435979809480854),(1427,102266125508775),(1428,66526292525078),(1429,1333127614860410888),(1430,195717633581097),(1431,21476286524),(1433,8191322758108935610527),(1435,172627285418010),(1436,1826937),(1437,7379535391383689314357),(1438,3449191),(1439,195729982816380),(1440,51680737902630),(1441,1387137825643986969),(1442,23891189801),(1443,124259512541362),(1446,3121246),(1448,8670825501388973662362),(1449,68726859481180),(1450,1085494518957334697),(1451,25636298783),(1453,495452590168531017),(1454,56631157776457),(1455,8120918103),(1456,8781695141206178521257),(1458,119861130453155),(1459,62128246087753),(1460,508963389050642505),(1461,1058466322110242887),(1462,8117553791813754970268),(1464,207271365132413),(1465,66524144779286),(1467,175929444081696),(1468,124258908332215),(1469,569483248557709473859642834972),(1470,2089281327771039405301756061679620),(1471,6174613572),(1472,753737),(1473,202317723467817),(1474,188026622500934),(1475,6174572580),(1476,1387141674538803236),(1477,1582161660512826952449269436645382),(1478,2089303612203088261587729672962052),(1479,51682885550130),(1482,557106),(1483,598066),(1484,102266795630643),(1485,195728774856810),(1486,6174613540),(1487,1153058409979224233),(1488,170428262178854),(1489,1053944575775555645),(1491,112712626946228),(1492,1540282755446349903),(1493,16980353196),(1494,571995401465830571959456817302),(1495,131957302050973),(1496,1139540462862434485),(1497,1414163272303042586),(1498,8523251547150365376681),(1499,1058450378654703779),(1500,210013902397534),(1503,71335294344894647226482863),(1504,186925366075412),(1505,9445818464106941358256),(1507,188022595969094),(1508,1071985919434211494),(1509,1396176911071592495),(1510,1067481766225600674),(1511,927837192025522216),(1512,132507057873052),(1513,1004406083547447455),(1514,112161730027669),(1515,8389599292),(1517,9298239979326845288572),(1518,8781690634858913194150),(1519,8523251548799699968169),(1520,27984879669),(1521,828762948898160661),(1522,8389058613),(1523,1153058409979633848),(1524,70126220951341722899071142),(1526,3137857),(1527,8892393622246505341086),(1528,1396163717200535577),(1529,732949363068065809792615391240),(1530,7932955736791659724953),(1531,117661368910023),(1532,131405465313438),(1533,574474002033287802400930152614),(1534,756688303839051797),(1535,25636511851),(1536,1085496718383702214),(1537,22817759309),(1538,25636462639),(1539,109963242938420),(1540,1153060608599883932),(1541,12101424440460393652249),(1542,10920801280799883444249),(1543,1135020367473262716),(1544,169328347856925),(1546,8670771448846790983843),(1547,828762948897120277),(1549,162730472669201),(1550,8523364145387386757278),(1551,414364154624098324),(1552,846849518089026344100253155350),(1553,180324806475784),(1554,153933574250504),(1555,1080992565509873716),(1556,1080990366486618164),(1557,1765621063938744326),(1558,842274297670394025),(1559,75262384594575647331672167),(1560,186923151171603),(1561,1117021365884354671),(1562,68723436593177),(1563,8388976681),(1564,14499546182396724600850),(1565,927840490963058740),(1566,208915598630972),(1567,170428262178838),(1568,12101964941685715771400),(1569,186921876103193),(1570,8781690634857772146863),(1571,193132549993065123368197554182),(1572,990912328639266975),(1573,12101392913613734617113),(1574,1558297154224234522),(1575,129206710657187),(1576,129206710624419),(1577,124259512279187),(1578,24696987665),(1579,6174613554),(1580,2810185),(1581,1540282755446284355),(1583,1612349146650714147),(1584,56628808704041),(1585,1333126515751460872),(1586,195718237560873),(1587,112162871017627),(1588,22951944199),(1589,162731278016529),(1590,25636511791),(1591,131955422748872),(1592,27985616964),(1593,62129588387908),(1594,1004420926081917090),(1595,1747441190875791432),(1596,1477220814649892889),(1597,1067457028019355804),(1598,1544748417559986184),(1599,10403119253),(1600,231453036691478),(1601,3121262),(1603,3121202),(1604,139104395952316),(1605,210014103625807),(1606,180333329285137),(1607,8892389116999288766630),(1608,210013633863759),(1610,12629146746706792224430061777502388228),(1611,9187518980837935972488),(1612,1540278906216013846),(1613,113261375897751),(1614,195726492991540),(1615,27984830499),(1616,208915598319661),(1617,28253265955),(1619,14020088490508136546308),(1620,1441220603456757785),(1621,7181492294),(1622,62129588174889),(1623,28253265961),(1624,71637488735172821102379162),(1626,2547762),(1628,71032730672951778725888163),(1629,8855365003568129228912),(1630,837768498012176421),(1632,8670969634171383292090),(1633,3800421132487614603289),(1634,328795211948245033),(1635,138554371817629),(1636,23891189805),(1637,102266796671027),(1638,170849024859902946555495235588),(1639,1399617497595567998504921670402052),(1640,60480052453449),(1641,75264229494198190269325506),(1642,616566079173800140566827647142),(1643,25636331607),(1644,27716706391),(1645,131954080358574),(1646,409875398537920537),(1648,210014103625815),(1650,76169189653278907144822936),(1651,1333127614860410916),(1652,195717969125417),(1653,25502392365),(1654,21542969404),(1655,68727060521001),(1656,1724935288440676425),(1657,4899430455),(1658,596757225156504625426975752354),(1659,307037240588836579333829165060),(1660,8120606761),(1661,3088434),(1662,7785354760954615988376),(1663,831994842449396930543895257113),(1664,27918164071),(1665,1153058409375260853),(1666,1080992568865398896),(1668,33618507613225017479224233736771504560341063434246),(1669,22817513501),(1670,22819635229),(1671,22817677389),(1672,3088461),(1673,21475229725),(1674,210014304919631),(1675,22818824212),(1677,8389378107),(1679,25502392397),(1680,463922444504735794),(1681,1396146124410314777),(1682,27985420365),(1683,25635840023),(1684,1720545485649231903),(1685,14352066847730554765318),(1686,22817767491),(1688,199019188805674),(1689,139104932823228),(1692,115455736574465212638429190),(1693,8120623157),(1694,15533946489696734461956),(1695,188022327468105),(1696,927841590474686518),(1697,8781695141208057569449),(1698,1396163716931960857),(1699,1139513522209980564),(1700,62129319895113),(1701,170435509936150),(1702,126038708035597594008600683),(1703,27984830483),(1704,1058458075168858268),(1705,28253388836),(1706,101561870416186148748034056),(1707,21542969403),(1708,8389099568),(1709,563012083210690601),(1711,131954214576300),(1712,25635856415),(1713,47832715681817),(1714,1153060609002799291),(1715,16980517051),(1716,139104932954332),(1717,136905372795064),(1718,131957100691577),(1720,188022595969046),(1721,28186746933),(1722,68724040572948),(1723,68724040572953),(1725,8744675526429528965284),(1726,112162871140533),(1727,7382851658),(1728,70126220762172394527023240),(1729,107212853936277),(1730,1153058407294886057),(1731,1153058409979240617),(1732,837769594638147638),(1733,815249947233853494),(1734,14905212431228647825442),(1735,93700385060214147364872242),(1736,124258908332213),(1737,6107619378),(1738,47832447205401),(1739,990912328102273171),(1740,8389509179),(1742,1135039062929211444),(1743,8389378140),(1744,626468692387718947242868285593),(1745,77380144848943669944123561),(1746,175930249977901),(1747,27985420347),(1749,1076488967493869762),(1750,64685132308770366667554967),(1751,9187550532427431878822),(1753,8117553787416043864223),(1754,62129319952422),(1755,9187302806956243468435),(1756,1076460377775333538),(1758,9335124487216131555484),(1759,1040456319767822376),(1760,1067454278904684692),(1761,8744603467186022228116),(1762,9445872475962764271764),(1763,103915929772194),(1764,8120655925),(1765,8781695141206715383966),(1766,1720513610751377495),(1767,1085494517682479270),(1768,495452589967204425),(1770,145655974592827369775372087065332959723524),(1771,139101912670395),(1772,9335002860335821774996),(1773,1153060609002799285),(1775,1080990368768319574),(1776,210028196233247),(1777,8781708641010212880551),(1779,8523224525002509721750),(1780,92370051023005),(1781,455616644918155087181675405458),(1782,127008827957394),(1783,571995401465880107155968999574),(1784,963883581633183830),(1785,8523364145386782736542),(1786,563012083210739753),(1787,1040435979809628329),(1788,1541591888941272553707278082113540),(1789,77380144857964063808143528),(1790,1085498917339250839),(1791,68723033915417),(1792,1441314611499704328),(1794,8781690634858913095846),(1795,855786745887121574),(1796,1040449724778561682),(1798,579413369261873683508621492378),(1802,119988322814695694584037380),(1806,1139540462862434491),(1807,463910897753448489),(1808,8633977045388866289770),(1809,127007687327907),(1810,1117024661064188016),(1811,195729177510000),(1812,9187325324955051434148),(1813,1135039055815106663),(1814,886437612311621326649788104756),(1816,13893099706),(1818,9150666026737168875640),(1819,999919526551707795),(1821,9298239945237085061161),(1823,9298239945237085274180),(1824,127007687401635),(1825,138552223965370),(1826,120410684645538),(1827,8389165115),(1828,120410684907682),(1829,4563886133),(1830,6936791021115222990996),(1831,1135035764393869423),(1832,828762948898160788),(1833,1139547611097014425),(1835,6789226077373867524248),(1836,927851486079336520),(1837,72544183293560019114901662),(1838,8389378101),(1839,594281344155407496812338331784),(1840,231453372096537),(1842,918837140468826260),(1845,7896044216645155479575),(1846,824258248953856148),(1847,995395035397914781),(1848,14832853164),(1849,113262516879511),(1850,7158165463548002844818),(1853,131957100691567),(1854,74960558963547910914064452),(1855,1135006073419169829),(1856,8117553796212875280533),(1860,103915929796773),(1861,12544920976194840526916),(1862,1062978719843958959),(1863,614073272288864169763793993876),(1864,106663500767381),(1866,589329282504779927391449628818),(1867,27984879671),(1868,1116992771199557683),(1869,8120729629),(1870,66525017317401),(1872,8855491097760222658614),(1873,846777347407683748),(1874,9445723878067795476639),(1875,68723168157721),(1876,68311282479222263150575779),(1877,1261037034869563400),(1878,846776247694688277),(1879,7600896329066378281118),(1880,968387181864665239),(1881,102266662002749),(1883,68726859464763),(1884,68725785722939),(1885,75262569062031781012930706),(1886,9187424405246566531220),(1887,77380144848956864553386152),(1888,72846340749794557503545480),(1889,8523251547150365376687),(1890,9298240003517040574610),(1894,63472726080060526395751056403349946372),(1897,1058450378587398298),(1898,229255557242922),(1899,1135039055815106667),(1900,72544183293560018309496978),(1901,1121524415823651010),(1902,8191322758108666937490),(1903,579387977797812130688010534940),(1905,1040455773703495846),(1908,1720507014756221022),(1909,122610244935854),(1910,7527127368819182813354),(1911,1080995317913739438),(1915,14832697541),(1918,75263159384865386750247058),(1921,1116991672023973949),(1925,1117005968963780728),(1931,927846539149631651),(1935,12961514535936590303655315639092953092),(1936,54500619650197871383622213826284421126),(1938,508965588677943375),(1939,873798943896707223),(1944,1878102211831414909),(1947,2621457),(1948,139104395944117),(1950,196819493969958),(1951,208930027315229),(1954,25301065757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472829 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13f423e847f0b0d 0xd4474481ab068e 0x164416b839b0276 0xd0c2e980191db6) (w 0xa4c1a5851b02e6 0x5c4044808b03de 0x195c703413b8076 0x282c33a434783ee)) (q (w 0x309c0fe895e86a3 0x6b40fec1c106a2 0x13f41a383490356 0x146c09d81f70c46) (w 0xd0c2c882d702e6 0x22c0f782930696 0x4ee01d81710112 0x2f521a3c4310921))) (q (q (w 0x13f417c82fb038a 0x62c1cd86230646 0xd2c09d83471afa 0xd0c2c88edb0ba6) (w 0x5cc04580890a36 0xb5c00c803b02e2 0x23ba09dc29303de 0x7fc27e4173852e)) (q (w 0x18bc1358e710aa2 0x180424a83690c6e 0x5c409d85890d06 0x152c32c413b8076) (w 0x309a0b8c5850616 0x197473f418b8476 0x36dc0fe818b1906 0x5c42c8858f0af2)))) (q (q (q (w 0xe6c281847f08fa 0x4e471b89cf0a02 0x18f4044808b010a 0x4ec2a985570aaa) (w 0x2f3a0b8c51b0076 0x35342c887c70d5e 0x1f64304896f1b96 0x2c6404180810036)) (q (w 0x155431e817108ae 0x4ec2a9851b0aae 0xc3458e41718076 0x38dc6fd839b0616) (w 0x22c0428601092a 0x62e34185890112 0x16142ee8d4d043d 0xffc58c803d0fb2))) (q (q (w 0x155431e818b08ae 0x196428d85530aae 0x1a0c2c484d7099a 0xf601d813b02e2) (w 0x392427981f70411 0x4ee04580890c82 0x4ec3218b790349 0x1204242857d0b22)) (q (w 0xf401d808b1dc6 0x1e1450c80b88277 0x54c33b88051006 0x14942708547031e) (w 0x2e601e85351b22 0x54e145828f0afd 0x5c614482850afd 0x4ec72d821d0171))))) (q (q (q (q (w 0x2e601d803d0a72 0x4c4036854508c9 0x140c1ab84ff04e6 0x2d340e0865d0cbe) (w 0x72c2e9803d0a4a 0xecc1dc81710172 0x396c0a980b5007e 0x14e42f383c11b22)) (q (w 0x2e601d813b007a 0x14e4775800f0a9d 0x2d4220803e8317 0x2e430382490b86) (w 0x14e41e085e70316 0x2e601d813b007a 0x7020c5ce0d06a9 0x39740e041a58342))) (q (q (w 0x23b40a488ca8397 0x364429281cb11de 0xf401d80b90b22 0x6c2ee8d5a8397) (w 0x30ec5798c0f179e 0x7be29c8eeb001e 0x13d422089ab0319 0xa430382490b86)) (q (w 0x4ec01e81cb03de 0xec05c85911b22 0xe6a05cc03b1c82 0x17740f7862d133a) (w 0x1f64040801b0b22 0x39142f78ed91076 0x190409d803d0076 0x63605c84a9094e)))) (q (q (q (w 0xa542c783ff10e1 0x4412283550bce 0x68c3048cd48397 0x21c0be83551da6) (w 0x1284279818d0396 0xec05c8641094e 0x13fa05cc13b007a 0x2c3c6eb8345086a)) (q (w 0x190c76c867f0a2e 0x14e4084803b0aba 0x3b620c6c0b9007a 0x15740c684a70212) (w 0x100a05cc03b0172 0x3b4c30481f519a6 0x13cc0e5808702fa 0x6416b8e23168e))) (q (q (w 0xec09d855d0172 0x12142be40b9807a 0x5c40d341098902 0x162408480130c06) (w 0x3c0a980b48277 0x4242f3813b0a9e 0x2e401e85390b12 0x14e4008413b8076)) (q (w 0x1624084813b1562 0x2e601e803b0172 0x62a09dcab10021 0x636043808105b2) (w 0x3bbc14780b50105 0x20c14580b48347 0x68e0d18dcb0b0a 0x68c52785b90b09)))))) (q (q (q (q (q (w 0x14d429b84d707fe 0x154c2ab8555007a 0x6a0d1c03b0172 0x155458c8dbf05ca) (w 0x26a46cb41a78aae 0x69433f85171bae 0x2e42a9852506ae 0x3c442803d0076)) (q (w 0x18fc29281a70272 0xec0d185910172 0x62a0d1c03d0a6e 0x1c9c57241a58736) (w 0x6841968200834f 0x149404187d90302 0x14dc57f85570aaa 0x73c26d86590a6a))) (q (q (w 0x162405c85450d06 0x6060d1803b007a 0x3c05a82831551 0x1a0c29b81cf0302) (w 0xf40d185890a8a 0x7e42c240b58076 0x135c02b83ff0c06 0x1a0c26d82771a06)) (q (w 0x155401e85350a6e 0xec0d185890172 0x5f40c64057816a 0x155c2a98057026e) (w 0xec01e80b90aaa 0x2d630385c280af 0xf020c0cdeb101d 0xefa0d0c3690772)))) (q (q (q (w 0x2adc48e41a38cfe 0x266445c41cb8bc2 0x2ed20e7c8e311ea 0x7be0f8832717f6) (w 0x350a0fac3ff0781 0x7c415841fd8c0e 0x8061698e2283ff 0x215a104c5550c85)) (q (w 0x155c040423b8772 0x3f426442458aaa 0x9ce5d78c7a84d7 0xab4116826f0c65) (w 0x9de0268226845b 0x20a112c5930449 0x1082141c5550aae 0xfcc1e142898096))) (q (q (w 0x2ec40048dc2851f 0xb9612b8dc28527 0xc2e4438c6b1105 0x9ce33682730cd1) (w 0x2c6a1a1c59316c1 0x7f21a2c907197a 0x2e2a1a3c5530b22 0x281c5e743498066)) (q (w 0xd6c4bd434b9876 0x25ec1ad839e86a3 0x24821aacf3700ba 0xf4c50a435b87a6) (w 0x6b405f8d468767 0xcc5948862877f 0x130443143d9806e 0x172019c0370066))))) (q (q (q (q (w 0x285c30a86131a1e 0xa8c30a44038c2e 0x93e130824e8547 0x13a2130c557101d) (w 0x1c542604405801e 0x10c61dc83fe883b 0x2c5a21dce6f1d75 0x329c5c144578b22)) (q (w 0x11f6246861288cb 0x4c00780110fa9 0x22e43e988e28903 0x59c0a08c468907) (w 0x59e287897a8283 0xd2e64d8ad30695 0x18c2248c0131975 0x2342274c5c9108e))) (q (q (w 0x29dc6fa87f7133e 0x13b60e8858489d7 0x23c227bc5e10b51 0x35ca28dc9131162) (w 0x12ca28ec9930e4e 0x147c004455d902e 0x19fc33586690af3 0x29c0a589708af7)) (q (w 0x24fc4bc89448b43 0x19041e145b99292 0xa6c78f45d38c7e 0x11122f3c39f0742) (w 0x305c259436986d2 0x29144fc89bd0bdf 0x16440f7460d87a6 0x1962314c5530c4b)))) (q (q (q (w 0xdfc5d5462d8b22 0x25621bfc66b0cd2 0x2eaa1f3c3e307ce 0x186a32bc66d0b9a) (w 0x2b94480461b85ae 0x69c402468d91de 0x15c448441a78cee 0x1c9c3c28ba11172)) (q (w 0x22e43b089088dc7 0x1d863008dfa8e0f 0x2e4255c4ab1c45 0x331c75d8271071a) (w 0x2e62ab82cd002a 0x23da1c6cadf120d 0x20143938ba115be 0x2fc292838d0cf6))) (q (q (w 0x14840c482ff0aa2 0x359c52185cf0012 0x340c266861f0172 0xb342c4868309ae) (w 0x58433740b98bba 0x3afa0c4c2f101b6 0xe0c00482f18936 0xbc20c4c18905fe)) (q (w 0xbc617f8e6506f2 0x248a24dcadf1231 0x2f04259879b87a6 0x1e8e42689248f3f) (w 0x5416684cd0955 0x36c0ad817e8957 0x39ac184415b98fe 0x15340bf47b39742))))))) (q (q (q (q (q (q (w 0x24523e9c53909fa 0x1cc45d987d58cbe 0x1ecc39287dd9432 0x24146cc88f49077) (w 0xda43e9811d1076 0x56c17f83571c86 0x12ac29c803d072a 0x2fe40e880b90312)) (q (w 0x15f42c185dd0c02 0x5416685570202 0x2c5c68184cd1526 0x162460086830cb2) (w 0x23dc02f8904807b 0x2e63ee821e80bf 0x7440adc78d0b09 0x1c4439688050f66))) (q (q (w 0x2a4c0c4c2bd0c76 0x1a0c26b8d0300be 0x1f52255c589099a 0x135c255890704be) (w 0xd7c0c4890484bf 0xbfc05f838d0313 0x1334549825f06ae 0xf467a863f09ae)) (q (w 0x16243418d03162e 0x2f0c776438d81d6 0x7ec14282910516 0x5dc2a1428b8b0a) (w 0xbfc17882570c3a 0x19d20bbcc7f02de 0x1dd2178cd7113b2 0x2fc24d879f1392)))) (q (q (q (w 0x6940bc8081017a 0x180430181770316 0xe3402b828b0bba 0x33d431e863f01d6) (w 0x13345498c01007a 0x1a0c26b8b171a06 0x22c3b0403d8b12 0x18c20bbc3ff08f2)) (q (w 0x7ec35d828504de 0x62e2be85850aae 0xd4c1a681750d51 0x2e1c283890a834b) (w 0x624483891507a6 0x152427c81a504be 0x36ac31c80eb0a8a 0x1ac22f826f0c7a))) (q (q (w 0x300454981c919ea 0xbb41778895035a 0xf40c5865905e6 0x2c5c26684d702ee) (w 0x6262c486831a06 0xf40c485571549 0x135c58b84cd02ee 0x241201ec5890d06)) (q (w 0xbb432141779b12 0x155467a83bb0cb2 0x1a0c6818b170032 0x10420c4c03d0b12) (w 0x1e6c020857118b2 0x232446f8905125e 0xb42b2418b9246 0x141c433889b11aa))))) (q (q (q (q (w 0x6bc04d84af0a22 0x87c1e98a4513f2 0x24642838a8a84bf 0x3ab212fc18b04be) (w 0xf4c56483571b16 0x1eca142c8f700be 0x3bf475d82b3196a 0x18c42ec8cc704e2)) (q (w 0x7440fd81711786 0xa1412f85dd0afe 0x62c0c483a9002e 0x642aa8cf507be) (w 0x340c58b84d7007a 0x1a0c2c48a93099a 0x97e3fb8a7682e3 0x15fc0e886e30e0e))) (q (q (w 0x1ca2142ccf507be 0x233c159899307a6 0x22e448389091cd6 0x2e41ab835f1d76) (w 0x4c3e9811d0256 0x40414285dd0c06 0x6241fc83b9002e 0x133426b818b072a)) (q (w 0xf7c0b880571526 0xf400c855519ea 0x16243418d03162e 0x2e40bb805e8173) (w 0x135c681817100ae 0x170a02fc5890d06 0x17ec2bf81fb02a6 0x155467a83b900be)))) (q (q (q (w 0x340c58b803d0032 0xf607585890d06 0x12a42a781eb17d1 0x60202fc63d094e) (w 0x372a057c80f015e 0x155c1228283010a 0x4061ae83508173 0xafc18481d71bf1)) (q (w 0x160a095c307056a 0x355c4ad41539b72 0x606079867682e3 0x1e3a0c4ca611575) (w 0x90c6de41d79ace 0x2abc2dd41fb80ce 0x39d41688eae848b 0xa160098011001e))) (q (q (w 0x135c72c428b8652 0x270c26b8a5e85db 0xc9c1458c9b15a6 0x12246fd428b850a) (w 0x76c2b78c0b0bba 0xf45498b090f7e 0x2f3c1e9828b1a82 0x1dec3ae8775137e)) (q (w 0xbbc5968c3a85df 0x141c257877b132a 0x1efa177cbcf07a6 0xd4600682f389b6) (w 0x1f641a880eb1875 0x4c0078bcf05de 0x332c66242ef8022 0x15c01e878f1876)))))) (q (q (q (q (q (w 0x2f3c17787890076 0x4c008800f0516 0x350415a8b9685df 0x2e7c61d43518516) (w 0xbbe34182ef06a2 0x75a1a8c5071701 0x440078c57057a 0x31843c741d78026)) (q (w 0x19f40eb85031aca 0x165c5e783510fb2 0x2274584828b1a82 0x3c17785890076) (w 0x75e17680110026 0x2274145c52716d1 0x75c00d8b090076 0x4c00784d71cb2))) (q (q (w 0xbb62668df10022 0x2202177c3270509 0xbcc2668df10e32 0x4c0eb801b12de) (w 0x35041aec011001e 0x140c567438d85de 0xe7c3ec83570cda 0x20243bc86a10366)) (q (w 0x19d400d82a5100a 0xa144b783290f7e 0xe345e7835d0fb6 0x3c00981d70036) (w 0x2fb40d942858022 0x2f3c152896f0cea 0x3c00981d70036 0xa1433f8c0f0022)))) (q (q (q (w 0xad428e82f28367 0x303c0d982ef1a82 0x13346f882850cfe 0x397c2c88ec48367) (w 0x440078039065a 0x6cc61d81d70026 0x6c4b78114850b 0x44007801303ae)) (q (w 0x45632d8285179e 0x52424088270af5 0x19fc1768457179e 0x6cc61d81150fb2) (w 0x3c00981d70036 0x260c32b41158022 0x4543238f0a8367 0xa1658c8e9483af))) (q (q (w 0x6a176c58d0b01 0x273478542ef92de 0x16340ad42f3822a 0x4c007803f15a6) (w 0x75c3ef89f10022 0xfc2a98e9482b7 0xca60098011001e 0x19bc3188357165d)) (q (w 0xd7634085170006 0x1494202863d0489 0x227466b86771be2 0x2b9c24085c506ba) (w 0x27c408a815b1612 0x75c3f586a10fbe 0x27c43c686810026 0x75a122c1d70fbe))))) (q (q (q (q (w 0x28f4584435d9396 0xd745ff84811792 0x1f7c4f8803f15a6 0x4c122801b03ae) (w 0xe8200dc011001e 0x56c5844245830a 0x27c45ff8ae70922 0x22720adc1d70fbe)) (q (w 0x37c476e84a1114a 0x28640088013001e 0x27c433b85250fc2 0x6c60781d70fbe) (w 0x18f4034886886bb 0x335c3c481a9058e 0x56c240818706ba 0x27c433b85250bba))) (q (q (w 0x35cc61d82f30fbe 0x44007801b181e 0x56e0eb8a390026 0x3c0ad8a770f1d) (w 0x1f8450c80130022 0x56e00d8c0f03ae 0x80c0ad834b0735 0x28e400d8c0f1ae6)) (q (w 0x3c17982ef03ae 0xdfa00dc0110026 0x3cf435e415b8366 0xae415d868f16fa) (w 0x17d42388574830f 0x39418441a994d6 0xf8c2658e588367 0x17dc6f889570d16)))) (q (q (q (w 0x19d42b984bb02da 0xc1416086770352 0xbc0ed81d30612 0x4c00787650e72) (w 0x27c43f3899b0022 0x2f3c32887df12d2 0xb1e08a8f0b0036 0x38040ca809b0b41)) (q (w 0x8446078bc1187a 0x359c44e83e30082 0x12841cc8e590f7e 0x101418e84cb099e) (w 0x1ce40178c9b15a6 0x1f8450c89f90eca 0x12443f586a10df2 0x27c433b852513ea))) (q (q (w 0x4416387db0fbe 0x15cc1598013001e 0x2f3c32887e71336 0xbbe08a8f0b0036) (w 0x303c33380a102cd 0x30ec21080eb078a 0x61c4ab8003093a 0xfac29887891cb2)) (q (w 0x37c46868cd707d2 0xe439c802f05de 0x27e42b4803f0eca 0x19dc3f586a10fc2) (w 0x17dc4fa84911466 0x443ef89f10cea 0x266c2b98013001e 0x6c5e786510fce)))))))) (q (q (q (q (q (q (q (w 0x3c820b3c1151e16 0x143c21741878082 0x1a0433386db181e 0x12742108dfb078a) (w 0x2df407781871cb2 0x2ac001874b0d92 0x2ca43c489570d66 0x1ce40178cd70a62)) (q (w 0x15a401f87650072 0x19dc57387e70eba 0x17744fa84911466 0x59c2b582c70bee) (w 0x19443ef89f10cea 0x454785801b179e 0xe0088013001e 0x1efc44e852d030d))) (q (q (w 0x132c26784a11cb2 0x15ac0018df1080a 0x1d743b2802f02ce 0x149451989f50fce) (w 0x27c433a85f70cee 0x6c5e786510fbe 0x3c2c009800f0022 0x25447854003822a)) (q (w 0x39f2001c003022a 0x335c3c48f3907a6 0x19dc29285771be2 0x1614248858b1cb2) (w 0x120433a85dd0bc2 0x75c3ef89f1007e 0xc58481150036 0x3c56980110026)))) (q (q (q (w 0xc1948b088073 0x1f7c4f8878d0072 0x347c4bd403983ae 0x162c1e88e5882cf) (w 0x2ffc695849115ae 0x29143b28739005e 0x1fac35080a10fc2 0x161400d8bcf1e8a)) (q (w 0x15dc6f88531007e 0x19dc29286750bba 0x4400980031612 0x1f7c4f8800f15a6) (w 0x3c2c01c8c0f0c8e 0x19d42ee8285022a 0xfc32387df13e2 0x3c2c0088013001e))) (q (q (w 0xe0018b09022a 0x160a007c3830cd5 0x2182009cbe90776 0x1b421d8161033e) (w 0x118c165815904ca 0x6e1be866b0cda 0xbe033816110c1 0x1b465880b11b89)) (q (w 0xb2c00a802f1812 0xdf4335866d08c6 0xbc02b801a805f 0x524469401b8cfe) (w 0xf4c45d402f9252 0xfe26880608073 0x3022030c08b0735 0x2aaa08ac66d0a42))))) (q (q (q (q (w 0x2c1448388f717e2 0x280c38b8969019e 0x56c5cc8ab90e3e 0x135c33f811506ae) (w 0x22ac26e889282b3 0xc9c47f416190fe 0x164436e418791b2 0x2a0c66b41d78b12)) (q (w 0x27646b842658a4e 0xaf447c428599ae 0x45c02642c79212 0xbbe2a98c8e822f) (w 0xbce4ab8d2512f5 0x1322194c5271271 0x1804001434b98ea 0x27dc674435d8c06))) (q (q (w 0xe360dd82b51686 0xea60f8858d05dd 0xa1dccdcd125d 0x20604080850106) (w 0x2cca041c5e11291 0x129c040408582fa 0x181c00143bb8952 0x190467e43eb8c0a)) (q (w 0x42608483c0880b 0x230a1e0c26f0391 0x3adc489443b8bc2 0x92c58f445f929a) (w 0x3340628c9488c7 0x11c65e084af0136 0x12064528a611781 0x3382248cc7d097d)))) (q (q (q (w 0x5d41cd449b8bca 0x246a255c353069a 0x12ee48f892312a6 0x22ec00d8d63120d) (w 0x74406f89c28a3b 0x149c2f28db505e2 0x247c48d891911ee 0x276a2a1c5910b2e)) (q (w 0x24c22a7c4bf1cf6 0x15d673d856b99a2 0x2eac54f854f0a4e 0x395c4e181c701be) (w 0x164401d8597065a 0x39ec2b589188a9f 0x2c142a1456b8a4e 0x15ac33d88050ef2))) (q (q (w 0x2fc28f8a9f1cf6 0x85c71482fd0012 0xec2cb832d0632 0x164432982c90606) (w 0x85c2a785428aef 0xc0c16485770132 0xec26d8653065a 0x147447b42178b22)) (q (w 0x130c6b188c08a3b 0x12e473d856b1ba2 0x39ec6e844c38aea 0x147426188fb11fa) (w 0x130e01d84db0036 0x147654f85790229 0x165c32982170986 0x8d412942178b22)))))) (q (q (q (q (q (w 0x1d9c2168a270b56 0x2b4236868f0e06 0x1e0427284e30c2e 0x200c40387470f72) (w 0x1c4401a86730332 0x2cf452d85e514ba 0xd61e683d5004a 0x29fa11ac39116a1)) (q (w 0x128c04044c386da 0x2241cd44a5894a 0xc01f80848737 0x204058834f0736) (w 0xbfc25286430ab2 0xc8c25588950496 0x31fc1a9403f8596 0xfc17c82fb112a))) (q (q (w 0x31fc442403f8596 0x116422140858596 0x128c25085bd0b86 0x15c22140b18c7a) (w 0xf042ac806b047a 0x2c462786430392 0xd3414a808505fe 0x216165808b0492)) (q (w 0x31fc17d83230955 0x190c25284630496 0xb2c042803f0aa6 0x2163028bdc807f) (w 0x72615e8cb51741 0x25ea11ec2cb06a5 0x367a1cdc68b0796 0x1821e0c5270a0e)))) (q (q (q (w 0x3a414240618112 0x2314480892b0797 0x255c09585648887 0xafc160897b199a) (w 0x39c04f8d1f19d6 0x1e1450c8993101a 0x201440187a50e4e 0x369404f81668257)) (q (w 0x33320b3c73f0fee 0x7417582bb06d6 0xa00eca8d05d2 0x2fa2175c5fd0bfe) (w 0x18ca1b5c0190aae 0x3b0411284170b6e 0x16146e780030556 0x8a2112c1f10b1a))) (q (q (w 0x11e4026822d039a 0x161407c80f1044a 0x2fec6fe8ded0aae 0x16345da8de702f2) (w 0x107438940f183e2 0xffc23c8a54844b 0xaae16c8080845b 0xb6616682cf0101)) (q (w 0x23a20c7c67f031d 0x68e29285270346 0x2a7c08a82570af5 0x107606f8c2e84af) (w 0x24aa0a9c1530af9 0x14b422544a399ae 0x8dc382874d00f2 0x149c578446f88de))))) (q (q (q (q (w 0x23a447188e711c2 0x152431c4543916a 0x58c28f806d04d2 0x58e33e86690cd6) (w 0x22e2134c22104ed 0x13b213bc2b7001a 0x171455644ed87be 0x23d22a7c1630ba2)) (q (w 0x2e2460344838906 0x33345ca456b8aca 0x9a414c839d0126 0x72418381d10152) (w 0xcfc31d872d0e7e 0x22da054c7110e66 0x95405488e11572 0xcc2b581ad0326))) (q (q (w 0x1ccc38a8995067a 0x120c38887130e1e 0x135c50f8ccb13c2 0x332c1ab813f099a) (w 0x35946c38e531bb6 0x290c33e854f0cda 0x2a6c001403382c6 0x2f404040a986ba)) (q (w 0x7262aa81a0817b 0x9a646782b71195 0x34fc62d85f312b1 0x27c4540867b01ce) (w 0xb0c162855f0f42 0x238c45a81a307a6 0x9dc4438855103a 0x68e5cb862704d2)))) (q (q (q (w 0x68c47282f7120d 0x58c2e28d651c42 0x19f42a78ddb0066 0xce26b84cd09b6) (w 0x23fc4878af11185 0x238c41b88ce82c7 0x23ec70f89308347 0x9de48c88d51216)) (q (w 0xa6601985890075 0x23944838a2d11a1 0x239c51688d285ef 0x202c486433f9212) (w 0x26f410382688907 0xf4c69085730822 0x1d743c18a4507d2 0x81e56087871336))) (q (q (w 0x81c475848311ad 0x16242cb833f0a4e 0x22fa103cd670066 0x23a4006833f89b6) (w 0xcc2cb820711aa 0x81e07584cd0532 0x165c6b380eb05ed 0xce0198595040e)) (q (w 0x1c4a103cc431165 0x10c405a4299856e 0xa362a9828d188a 0x54a17bc4271ba9) (w 0x54e16482cf1c12 0x1b32213c1eb13a9 0x120e61285091312 0x153e320863d0c49))))))) (q (q (q (q (q (q (w 0x2c22b5c14911dd 0x1334492406180c2 0x69e07481a68163 0x57c13682f5070d) (w 0x21c14181a0870f 0x68623f86091b56 0xda2141c3fb10ad 0x2e60d0823b0172)) (q (w 0x11642eb82711a65 0x7d20d0cd690066 0x135c3448ea50a6e 0x646b4845d0cca) (w 0x15c5b68557168e 0x282c33d41f58076 0x3a5443a85dd035a 0x14dc29c83ff0006))) (q (q (w 0x7d42c786890a4a 0x1b42ab8b470032 0x15c5b68e231bb2 0x7d606d803b0342) (w 0x7d4336865505f5 0x68402b8b6d01b6 0x204253820881b7 0xec02b8b6d01b6)) (q (w 0x2ebc5d840db8342 0x36e01980db00d2 0x15c06d867f04e5 0x358c48040db8066) (w 0x686488892b118a 0x1e943988bb30829 0x19dc75088051006 0x3af41cb852506ae)))) (q (q (q (w 0x263c74084ff023a 0x12a4334866d04e2 0x36c02b827308ae 0x36e26b80330076) (w 0x288c4e18db314cd 0x8260a488d083eb 0x145c26d867f01b5 0x54e166815281b7)) (q (w 0x151c2a58ce509f5 0x15c06d84a9059e 0xcb401d8591162e 0x13e421a80b88477) (w 0x13402f8d810102 0x151c26b854b099a 0xec2c88b17007a 0x241205cc23b065a))) (q (q (w 0x8ee48a892f1ac6 0x8662bf82190c6d 0x67211dc23b1191 0x22ec6b9889907a6) (w 0x67611d8ccb1bfe 0x22d44738d6311c1 0x7320cec19d11c6 0x2acc1b5823b84ce)) (q (w 0x67419381f1192e 0x15c06d84d7009a 0x2e605c803b0b22 0x67664b823b1565) (w 0x2e626d84cd0171 0x8a41b582ad0399 0xc9c0ce41cd8456 0xd742c2419d8b22))))) (q (q (q (q (w 0x9ce57d85668477 0x1f8a166c1ad192d 0x2932167c2b50376 0xda615a81bb0d46) (w 0x15ca21ac385109d 0x1c9c59e830908ce 0x364c40282bf0582 0x33c466b445999ae)) (q (w 0x3134216445d8a4e 0x1814550442d89ce 0xb5c15544678006 0x4412380b48557) (w 0x4be09780808023 0x91e42584070101 0x2020fec1fd08cd 0x2732253cc5318a2))) (q (q (w 0x110c49a44a99c56 0x139e26d88c48887 0xf3e28283cf0ccd 0x252c46f87931245) (w 0x3fe00a80fe8aeb 0x4f200ac0150279 0xb540404017802e 0x2ce0598080827b)) (q (w 0x20209cc1390101 0x3e404040d581aa 0x4ce099808081f3 0x4f2040c12d0101) (w 0x4f64a7812d85a6 0x63211ac2d10469 0xb4c54c418d8266 0x17e250805e85ab)))) (q (q (q (w 0xd2a200c2d90801 0x842d0434b894a 0x120e06684828aef 0x3a422bcc361145d) (w 0xe6a2bdc5550aae 0xe6e2b0855f036a 0x24422c0c6f303c5 0x32417445958066)) (q (w 0x2d5c4be42e98576 0x349476645a198da 0x2b5c69586748b6f 0x2af22ebc09f1a3e) (w 0x17fe28885fd819a 0x180e23a827b0d71 0x1f02304c9ad1021 0x1056483841507a6))) (q (q (w 0x141c2f285951229 0x1656293899116b6 0x165430ec4cd1211 0x243448584d7120e) (w 0x32f426145958076 0x130a312c8e30e36 0x165438d8625059a 0x1340e78d7311c6)) (q (w 0x242a0e7c8b911c6 0x10341ab8b0f19ba 0xc9c47a8ccb01d2 0x245433f86590346) (w 0x135c48388e3039e 0x68e30e84db1172 0x16442c784db1675 0x68e2ca88e30346)))))) (q (q (q (q (q (w 0x43e25986d3021d 0xb20e7c0e3018a 0x1e4c34f8c0b0916 0xb3602086f90eba) (w 0x24544858a9f01b5 0x1036281850f0a0a 0x223c42d8c990059 0x29142b1461d9212)) (q (w 0x1e1c30e87930dea 0x216c087814d059a 0x73c01e8911111e 0x165426d88b90082) (w 0x68c206890907a6 0x203c63886f4859b 0x270c0e881f70426 0x3a447a83230592))) (q (q (w 0x22e402082cd01be 0x233c152890909b6 0x16540d1803d1222 0x33ac2d042cd87a6) (w 0x265c206c7f9100e 0x2454288850f16ce 0x216c1e982cd0cfe 0xf44888825111e)) (q (w 0xb3648485950346 0x241a2d0c16712ad 0xb6432142cd859a 0x2e41dd855305c6) (w 0x24546c085071216 0x136c2a3867f009a 0xb34196859108ae 0x13342ca81a30a06)))) (q (q (q (w 0x4f431441a389ae 0x3fe0bc80fe859b 0xb240fb83151386 0x60c1d245478646) (w 0x129e2a984a68b2b 0xb4c164804d0339 0x16440f782cd09b6 0xb3633f851c83df)) (q (w 0x68e26b81a30829 0x12c42578c31199d 0x14761b68c3c882b 0x10a30ec5f513d1) (w 0x164228839b165a 0x18965fd83148087 0x18de53585f50dc1 0x194e56b81bd0acd))) (q (q (w 0x24ca32ac2ad1b45 0x141c34c4657914a 0xd0c20b86328cfb 0xc1ae82871d82) (w 0x162c5da8de702f2 0xd0e0f88dcf027a 0x105e1ae8a4f0b09 0x1612319c82b0ca1)) (q (w 0xa344c58d03e2 0x161a29dc53b0a7a 0x2c5407c83130aaa 0x1a6615383a48a7b) (w 0x2a8a1edc3db0cc1 0x15b20a6c185029a 0x1a62354c5730502 0x143450e46999ac2))))) (q (q (q (q (w 0xb247988d008d9b 0xc9c0f881cc8da7 0x1f1467041cd807a 0x164452c46db8d5e) (w 0x1a847598a848dc3 0x1f3c36e88cb0ffa 0x68c5ed8a770346 0x11c628384708dc7)) (q (w 0x23da023c507008d 0x281414c47079d2e 0x360a14cc0cf07a6 0x203c20280b31bd2) (w 0x13ac48f40b38c86 0x1c4e14a8e7289d7 0x1294125806110f9 0x34c44a340619b22))) (q (q (w 0x133447347199296 0x15c6b181a28e3f 0x2384074828511d2 0x68a38fc71f116a) (w 0x444361472980ae 0x1fa44f88a410cee 0x239402086510fbe 0x23b42f985f10996)) (q (w 0x23c4465888710aa 0x4042f3473991ce 0x11ac22788e312ae 0xfec20984110556) (w 0x38040e8858707be 0x1a841828bcb1a46 0x1fac37c875d12d2 0x10432887e70fbe)))) (q (q (q (w 0x1774443881d10aa 0x132c47242b38566 0x154c5a382b30e9b 0x23a44e688b50e72) (w 0x1c7c47888cb11c2 0xeac2af42b391ce 0x2d5c26089570d16 0x29144f88a8113ba)) (q (w 0xa0432487e10fbe 0x264c0e983090582 0x2734443881d10aa 0x238445a80e911e2) (w 0x23c446582b31422 0x284447842b38e3e 0x359c66543ab8e3e 0x1c7c47889510e73))) (q (q (w 0x7442d2857e8ec3 0x132c47280411656 0x154c32487e70df2 0x22d44e685dd184e) (w 0x23c43b088ef1196 0xf2c47347618e3e 0xacc45a88e10ec2 0x2a040748d708ec3)) (q (w 0x11c447247658fbe 0x221c40e88550996 0x1d9447381d30142 0x1f843f589f90d42) (w 0xeac3b088f30c92 0x22d447088cb0566 0xbca159c71f11e2 0x3d14050830901ca))))))))) (q (q (q (q (q (q (q (q (w 0x25a435081a912c6 0x1f7c3f5899b13e2 0x215432487e10fce 0x76c45a8887103a) (w 0x23c415988eb11c2 0x25b20d4c8cb0e3e 0x23cc4e68c290e72 0x23c415988eb0352)) (q (w 0x6a647088cb0e3e 0xace2f4852b148d 0x322a179c59314b1 0xeae04686b91a56) (w 0x158a295c5931565 0xed42e94739879a 0xb640a9844107f6 0x56a0a9c553168e))) (q (q (w 0xc8c36943b58cfe 0x1b4e2c78e7a8ba7 0x102c5e384cd1251 0x1e045c1855f123a) (w 0x1fdc3fc87a50f0a 0x236449986571286 0x16442f0840b928e 0x54232bce7b0da6)) (q (w 0x14340c2811f0182 0x1af456b868f06e2 0xeac0d881b90792 0x15842af83d1011a) (w 0x1fc43fd87a513e2 0x17cc2f888a50fee 0x139c48f88db126a 0x195c439883d114e)))) (q (q (q (w 0x39ec36985910816 0x1644369840b1dae 0x6e476f40c19cf6 0x2e8c68d82730a62) (w 0x24a40e5850f0a22 0x15c1e981a3099a 0x247446c85eb0bd2 0x1b4c2c88943128e)) (q (w 0x15da08fce7b0182 0x26c34f865f06ca 0xb0c501875f0ff2 0x157c5ca87a9132a) (w 0x229c43983d31592 0x236c0208ed70bc2 0x1b4c48f8e7b0b22 0x54608f85e109ce))) (q (q (w 0x3040a880571221 0x24aa060c11f0bc2 0x47c2f080c1099a 0x178426d8e208183) (w 0xb6c73d858f0b22 0x47c26d8172823f 0xb6c73d858f0b22 0x17845cb891e823f)) (q (w 0x24720a8ce7b0b1e 0x54473d858f172e 0xe7c306873c82a3 0xc8c4488357054a) (w 0x6c0d182bd11fe 0x250c060800d184e 0x163c48e859111b2 0x17bc2b141739cf6))))) (q (q (q (q (w 0x8321e8ca4513f2 0x1dcc02d86ed03ca 0x1bd43ac8d550eda 0x24224848307a2) (w 0x240402083231122 0x229c273893511b6 0x36c2f085f3107a 0xe3c1e985910ad2)) (q (w 0xb0c15e8e7b0b1e 0x47c613801b0346 0x230a060c1510182 0x54426d80c102e6) (w 0x24d42f089328183 0x6c1918162823f 0x309a0a8c9291c42 0x80c22b8187034e))) (q (q (w 0x24a429384d702a2 0x39ec0608659099a 0x10ec06d811f0bc2 0xf7c5e341518cfe) (w 0x54626d815082c7 0x5ce0678abf1575 0x1cfc0b3859512ad 0x13444944187854a)) (q (w 0x367c2388527123a 0x3b7c02b850f023e 0x22b46548da50346 0x74c3bc82a50b2a) (w 0x251c21d81870e4e 0x21bc41c88a302a2 0x178447f85eb0bd2 0x24cc61f8728834f)))) (q (q (q (w 0x3b7a072c52d01ca 0x347c33b80e519d6 0x1cec50c89f1013e 0x61c39381a70e7a) (w 0x21bc2f485eb11fe 0x5444a388a31072 0x2fca072c5e10876 0x255c37981670dee)) (q (w 0x39a0c3c2a500f2 0x61c0d3cb5713b2 0x13341c789290082 0x15a4072830309ae) (w 0x20e443785e90bd6 0x10ec0a889471146 0x47a072ce7b0bc2 0x135c05c81cb0a0e))) (q (q (w 0x5444a380e511b2 0x2b7a072c4db0bc2 0x1b841c7880f017e 0x642aa885707e6) (w 0xc8c1648e7b0bba 0x2fc56441518182 0xf4c04581ff101e 0x135c1c7804d07fe)) (q (w 0x54406083230592 0x22e26d8e7b0a8e 0x24d402b854b03e9 0x3af405780bf0902) (w 0x15f42c2863d03e2 0x39ec2ee85470116 0xc8c16480e509b6 0x13340a880c11a06)))))) (q (q (q (q (q (w 0x2be26d81a08117 0x15c08f80471ae1 0x133449580e9015e 0x394273808b1202) (w 0x141c55f8c3c808f 0xdb44888057023e 0x11c61380cf186a 0xa5a023c0e509ce)) (q (w 0x135c33f8659064e 0x11c4a580c109b6 0x340a045cc2701ca 0x11c4a5808b0cfe) (w 0x1a32045c0c101ca 0x33c61340af962e 0x10448884910036 0xe3c05788db187e))) (q (q (w 0x1cb406084d70cfe 0x240407484bf0f16 0x47c29384e70116 0x24ac023894b01b6) (w 0x24ba045c0e5099a 0xa057c917156e 0xe4400140c1910a 0x15fa072c34d0726)) (q (w 0xd340d284ab0522 0x5463b9848c823f 0xc8c16485470165 0x61e15586428167) (w 0x3ae20d0cb7711a5 0x22920e5c5070a4e 0xd440241d39512 0x2ad4583403598e6)))) (q (q (q (w 0x7642fb87b083eb 0x20c444d85a083ff 0x219c47d87a30e46 0x51c0a58112841b) (w 0x16b42f18236828f 0x1c1434783ad0b52 0x1a8a0a5c6b50d62 0x27ac30c42918586)) (q (w 0x308459442978c8e 0x2b5c016874f01c6 0x159a1c7c25b1bf2 0x154c0f743ad895a) (w 0xb9c40a8bfc83df 0x25621b1c363056e 0x2f21ffc8771082 0x279c328440b81f2))) (q (q (w 0x112633f86588877 0xfba238c55314a5 0x317c0ea857308e6 0x162c5c188a683ab) (w 0x27e43c08b051126 0x25c32687e10fce 0xa5c45343ef817e 0x25c58288930b16)) (q (w 0x19343f089f9012a 0x28dc4544297817e 0x31042c344738c92 0x24404b85fb0b16) (w 0xfcc54b44838aa6 0x154c16582d9111e 0x12b61ab84728923 0x120c2d2849105fe))))) (q (q (q (q (w 0x1f7c3ae89f112d2 0x6b414b864d0fce 0xc2c1098c1b03a2 0x191410180950122) (w 0x12b41f782fe852f 0xa5c0d6888b0592 0x1f9c37c830b1836 0x323214bc2030c92)) (q (w 0x177458943ef87a6 0x25c20983df0b0e 0x104e44985530122 0x3152241c67f0229) (w 0x229c209875b0f92 0xa5c455858f0b12 0x1bec3af83ee8827 0x24420981d10426))) (q (q (w 0x22ac2c78893012a 0x98c5d54297852e 0xfbe1f7889284c7 0x1be410981d105dd) (w 0x244209c6490fce 0xcc4558297012a 0x185c45082128923 0x1f9c3c086f9095b)) (q (w 0x154c04a80910c92 0x12fe24888a7052e 0xc2c37b87c90c31 0x229c1018095012e) (w 0x1e0425644918922 0x24439f87410dee 0x12b614b8553012a 0x12fc45582cd0921)))) (q (q (q (w 0x254048820e859b 0x1d04454420f8376 0x744107836d0df2 0xb34457829705de) (w 0x32bc3e4420f910e 0x83c4538619110e 0x3cda107c095012e 0x83c01e88a7095a)) (q (w 0x24414b8412841f 0xa5e04a820f1156 0x1e0414b8619114d 0x25404b86490fce) (w 0x21fa107c20f1156 0x1a8479b42978226 0x22a2166c6470fd6 0x2d12209c36d19da))) (q (q (w 0x22ba248cc6b14ae 0x27f41d244138826 0x12b604a80930c2e 0x22ac01e88a70116) (w 0x221a107c20f059a 0xc2a107c20f0922 0xdb4454873f0dee 0x932185c20305b6)) (q (w 0x42c43f84dd152a 0x270c17e80df017e 0x76c44582c90646 0x306c10981ad03a2) (w 0x2dec04a80910126 0x1cc0278053041e 0x221c037807100a2 0x1cfc3ad86f70d9e))))))) (q (q (q (q (q (q (w 0x222a085cf370616 0x1794256424d83b6 0x42c4578033114e 0x13c029820f16f6) (w 0x1bc038805100e6 0x2fc19082968217 0xd5c52082ff05f2 0x24c32484730fd2)) (q (w 0xb2408588ab0122 0xa5e4438c1b035a 0x42e08589df1155 0x42c10982970499) (w 0x2dec04a80910922 0x1cc0278053041e 0x42e037807100a2 0x1b2107c9f10935))) (q (q (w 0x18f400942138102 0x1cfc3678eaa8027 0xcc4443887f074a 0x2540488093065a) (w 0x42c44182cd1156 0xb3445585910892 0x22aa126c10b1106 0x104a14bc2cd099a)) (q (w 0x5ec30c424d849a 0x25404b84d707de 0x934443803d114e 0x1b2a04ac2cd1156) (w 0x2440498113041e 0x1cc027805316f6 0x225c037807100a2 0x25401d889b052e)))) (q (q (q (w 0x582048c2cd1156 0x13c0298b7b08ba 0x1bc038805100e6 0xec44d8297112e) (w 0x24e16688ab012a 0x22ac01988a70122 0x33c0494091859a 0x361444540918122)) (q (w 0xa2c293889315e2 0x6c44780930cfe 0x42c4418091110e 0x1cc027805316f6) (w 0x225c037807100a2 0x226c14b8033114e 0xb3445580950076 0x224c28389908123))) (q (q (w 0xb34455852709ae 0x2545bd8297112e 0x144039804f00a6 0x244457806f00e2) (w 0x13c01d889a809f 0x13e16688ab012a 0x2412028c50f1381 0x10c441940539602)) (q (w 0x1be2a9857d1002 0x832038c329125d 0x141c49288bf034e 0x24d4019893680e7) (w 0x22407284aa8123 0x10dc0364089810e 0x92c12181330252 0x32ac1d78d7e8127))))) (q (q (q (q (w 0x15ec17d40958bda 0x37dc18f8a5117f6 0xa3204bc2c903e2 0x42e7188399052a) (w 0xb52089c2bf1c29 0x2a046344161864a 0xdc1e984110eae 0x5ee26688630062)) (q (w 0x5ee0bd84d710bd 0xdc2658c2310bd 0x192401887e70eba 0x21dc1ec817b10ee) (w 0xb1c694403182f6 0x164c2a981fc806f 0x7f674c891282f7 0x270c3b484db01fd))) (q (q (w 0x83626c828881ff 0x2b5a107c0310d21 0x13c4bd424d809e 0xa2e02786b08513) (w 0x1ad202dc04f00b5 0x13c34a428d809e 0xc40278078852f 0xc402786b280f3)) (q (w 0xc40278696858f 0x13c01886b8859b 0xc402786bc85ab 0xc4027895685fb) (w 0xca601889768617 0x1a2a198c0310d1d 0xc434943d98062 0x13c018857887df)))) (q (q (q (w 0x104e0278b8c8823 0x9e0278031004d 0x10c6018804f102d 0xb6018804f0059) (w 0xdda239c0311855 0xc46844377809e 0x13c6954491809e 0x13c091449b8062)) (q (w 0xc43b141238062 0xc436144ad809e 0x13c67b44bf809e 0xc4027805c89a3) (w 0x13760188d3c80bb 0x6da05dc04f0175 0x13c1a441b7809e 0x100e01884028693))) (q (q (w 0x37e21aac03106a9 0x13c0a0454b809e 0x13c2f341418062 0xc42ae45678062) (w 0x13c666455d809e 0xc400e45778062 0x13c1f3401d809e 0x13c0b343e78062)) (q (w 0x406027810082cf 0x4ae02780310255 0x11be018804f08dd 0x15e6018804f0bad) (w 0x16da22cc04f08b1 0x180a2bfc04f0062 0xe6a2c7c04f0062 0xbda1cdc04f0062)))))) (q (q (q (q (q (w 0x103217bc04f0062 0x1052206c031009e 0xeaa20ac04f0062 0x34e21d5c031009e) (w 0x194a2cac031009e 0x13c02145a1809e 0xc40a540438062 0x13c1c7414b809e)) (q (w 0x13c1ff438f8062 0xc60188112809f 0x15c445f81ff08b1 0x1ed4522871514c6) (w 0x76c1f48b0b0f5e 0xffe16a824c8227 0x117445d44598a1e 0x11762a1859f117e))) (q (q (w 0x3a44cc828511d1 0x167e194824c8a87 0x9322dbc33105f9 0x1a8a2ebcceb013e) (w 0x92c60a45e383fa 0xc640e886788bcf 0x20e04189448bdf 0x20a301cd7d1109)) (q (w 0x11b42ef40838116 0x200c59e87b90ada 0x17947928673100a 0x177e16a8c7688db) (w 0x2f6096830f0179 0x4a187c1eb06d5 0x1554147461783ee 0x154c30285c2851f)))) (q (q (q (w 0x195e0e18e6c8ca7 0xbda2bac5751191 0x19ba119c2330462 0x163c12642f78b9e) (w 0xbf437881e08cb3 0x23ec33f8d848cdf 0x25a426689251102 0x5cc49c8acf0eea)) (q (w 0x24643d384b682e7 0x24620b9c0cf02e6 0x19e655b84b789ae 0x11242cd82170161) (w 0xcb433c89390cfe 0x2c619f817311d2 0x2c5c47483d31aed 0x88445f86830b2e))) (q (q (w 0x12dc49c8953126a 0x7344cc88fa82e7 0x133426b8925009a 0xf411088e9117e) (w 0x5cc49885911272 0x17ac64b8072839b 0x26f430a81ad0bba 0x17420689950f02)) (q (w 0x246402681a716ce 0x22fc26684d7124a 0x1444287883109b6 0x2c40b989310b22) (w 0x1ce49c81cd126a 0x133448c8d491249 0x1cc048893109ae 0xad406b40b18c8a))))) (q (q (q (q (w 0x23a447d83d315c2 0xc9c45f8919124a 0x63c26b84cd162e 0x1644039867f0892) (w 0x8040ce40738162 0x52449940b18a9e 0xc2a06bc07311aa 0x148c47d41738bd2)) (q (w 0x1cc46a85ed0ba6 0x2441da80d6831f 0x279446a40d78c8a 0x73606b893900e6) (w 0x26b447d81af0295 0x158432e83230362 0x1e9450c87b91e62 0x1f243e3836f06e2))) (q (q (w 0xa9465686af1302 0x24c401e89350116 0x1cc46a8831031e 0x24cc06b89390672) (w 0x52e0e688e90596 0x55400a801701a9 0x225411e808918fe 0x55616582fb05f2)) (q (w 0x24642668cc31249 0x24c450788fb09ae 0x360c20281870aa6 0x235417a84db117e) (w 0x1cc0a5815506f6 0x21742668b64830f 0x52c1658187101e 0x44c48c418780e6)))) (q (q (q (w 0x235401e84d71262 0x44e49288fb00e6 0x44a0c7c2a51ab1 0x63c49a81cd899a) (w 0x35c49c88d506ae 0x61c1918073065e 0x31b422c8ab68403 0x24641b783711466)) (q (w 0x135c0d3818f0256 0x24943d18113126a 0x22fc47d8201007e 0x20c40c3832f0646) (w 0x35c49c807311aa 0x279449c403f8296 0x235401f88e901ae 0x136c507403f80e6))) (q (q (w 0x24d206bc323007a 0x1cc46a80d7031e 0x133407f40d79272 0xe1c136880f0d76) (w 0xe24164832301ae 0x35e01f835700e6 0x23a412b808b0d5d 0x1d0438d87810b7e)) (q (w 0x19fc152839f0e7e 0x191407fc0910066 0xfc0d1807311aa 0x73206bc35701ae) (w 0xe240c7893509b6 0x35c01f83571272 0x191407f807311aa 0xfc0d1807311aa)))))))) (q (q (q (q (q (q (w 0x33bc49c40d786ae 0x23540a489330906 0x35c01f81a300e6 0xb241918a6481ff) (w 0x246406b803f04ee 0x24d401e807309ae 0x210c47440d781fe 0x3fc048893901ae)) (q (w 0x68c03988d50c8a 0x191c49b403f807e 0x274c49b4091807e 0x347c02d40d7807e) (w 0x35c299879d0142 0x27c3f586a11062 0x24dc32587e11432 0x206449b40d7807e))) (q (q (w 0x27fc49b40ff807e 0xc840aa4113807e 0x43410583ac8257 0x23ec09588bf0222) (w 0x1fa45208a450406 0x5b451c8d7311d2 0x242c1ab83a50cee 0x44c6b083a106be)) (q (w 0x1a843f087df13e2 0xfc49b864b0fd6 0xc241028af48227 0x19dc1d2816d0226) (w 0x1f7c4b489f11ac2 0x24dc32587eb0d42 0x35e06b8113807e 0x4ae11482670455)))) (q (q (q (w 0x31220a5c28d0e19 0x1d1421c87d71bc6 0x3442cf406980d2 0x27ec25941558192) (w 0x73602d8772830f 0x126c1264201891a 0x68c6b1892e840b 0xf40e0805702a6)) (q (w 0x24ba0e0c8c9120a 0xf2c464420b8796 0xec266892f007e 0x241210bc4db120a) (w 0xb62105c8c90416 0x3a2c2b883dd16d6 0x14944fc87151982 0x30fc3e887250e56))) (q (q (w 0x232449780e90f36 0x154c0d18643057a 0x24e405c805700be 0x136c48284cd0416) (w 0x23ca105c2170b22 0x330c4a0838d0382 0x237c2668923125e 0x70646489050416)) (q (w 0x12bc282802d0ae9 0x1e0c3c389f90df2 0xf40e0803f1ae2 0xf840878941019a) (w 0x62c0748cc3039e 0xe3447984cd125e 0x24143cd88c90082 0x136c491820b11be))))) (q (q (q (q (w 0x2fc3d384b2821f 0x248c26d8547101e 0x43c19182c90f36 0x32b44a3418b8076) (w 0x1e6c46f818b02a6 0x54e01d803d1296 0x54c0c5c1ef0171 0xea0a9c03b021e)) (q (w 0x2654596418b8316 0x23cc3cd85bf0e3a 0x237c0a980570346 0x24ba0a9c10f0316) (w 0x136c74541c1899a 0x1e6c47982410eea 0x7ce0f989408417 0x82c0f9803d1c7d))) (q (q (w 0x248c266892f00e2 0x1c64a381530f36 0x164426d804d0561 0x43c193803d03e2) (w 0x82e1e88d0083e7 0x251c3cd81f31282 0x1c448a821d064e 0xedc46441f3821e)) (q (w 0x135449181f311e6 0x25047278dd1125e 0x85e0a9803f1246 0x379c71181170339) (w 0xc9c0f982170a9e 0x43c038891505a2 0x1e6c01e8e3a80e3 0x45e03888df128e)))) (q (q (q (w 0x29d20f9c4d5125d 0x45e038811709b6 0x25047278dd103e5 0x54c01f8923022e) (w 0x29d4191820a83e7 0x1c408b894103e6 0x1c6087879b128e 0xf443c189c50381)) (q (w 0x250408783230f36 0x45e0a9803f1246 0xf7c4f8834b0771 0x7e425981870eea) (w 0x26405f815f0d4e 0x1e6c3688e511cae 0x248c0a983231192 0x1c408b862911be))) (q (q (w 0x1bd204cc10f0592 0x2640d68575105e 0xb2408b803d0c52 0x2664918071021e) (w 0x45e31482d30339 0x88a0a9c1e90bcd 0xe720afc327165e 0xf9c3858183054e)) (q (w 0x15bc1f185f707b2 0x57c0e88a5b0ae6 0xaec0d681bd05ba 0x25044c389bd0572) (w 0x26fc4ca86a1022e 0x12cc3ba877b0efe 0x23cc53a800d019e 0x2114464804d0132)))))) (q (q (q (q (w 0x1c4087879b1246 0x50c272400d89b6 0x20143bc85090962 0xd3a038c8030e8e) (w 0x135c00640998266 0x43e1988702801b 0x10a421282310b3d 0x16a42d582c3022f)) (q (w 0x23da0afc7b70d46 0x61e47088b7076e 0x27c441184cd1179 0x230c462855f0f42) (w 0xed401983d3076e 0x3426d8057007e 0xbc406f85ee833b 0x18b448d8aab0a4e))) (q (q (w 0x24740a488d1064e 0x37e019808b123e 0xc9c31684cd1c59 0x15ac3d088cb137e) (w 0x37c0ce88ed193a 0x6c26b803305a2 0x19fc02b803f076a 0x3cc33a40df801a)) (q (w 0x37c3e6818681e7 0xcc00d83b50116 0x6e00684d709b6 0xe5a06fc20711a1) (w 0x1494039851700be 0x89c0e88b41078e 0xd1c1878cdb1b8e 0xb6c26d804d03ae)))) (q (q (q (w 0x1b7433f8115056e 0x1174460405f8066 0x22dc45e805f0076 0xd6416d84db02b2) (w 0xa6445e405f8346 0xec01f8d93122e 0x1b72039c2b709b6 0x133402f807303de)) (q (w 0x206a02fc1a30066 0x68c019805f0116 0x17e00d800d09ae 0x240440183230c19) (w 0x24ac2938af10cf6 0x139c06d803f0116 0x247c12b84cd0066 0x3433f803311de))) (q (w 0x17c00d81a309ae 0xcc04580b680e7 0x2382045c67f04ae 0x14942208af1094e) (w 0x4205bc39709fe 0x154c29b853909e2 0x118776 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,13825851550),(3,30830375736082308503060484),(4,139101912670389),(5,7932955736791659724959),(6,16913473660),(7,1153060608666935469),(8,1058472920992145619),(9,8560329699377060315302),(10,981874339568910491),(11,981891931754954907),(13,16711639164),(14,11363505126918846578692),(19,13134424090339516317714),(20,1062978720179380399),(21,71637525696214962529476771),(22,2804202359321729925138),(23,1053959971824083030),(24,1787965339641208836),(25,16980582641),(26,115758816674203193123242075),(27,945879889661094896923679580191),(28,109961363890200),(29,16711991515),(30,136905372786869),(31,16711893082),(33,484616590729698311493694998928920223563780),(34,145140366901257),(35,1121528264315084911),(37,11275534473),(38,13423018121),(39,614054530138126393590352691218),(40,22818037837),(41,1135017069474709558),(42,233653805047855),(43,16711901371),(45,1842014031989407748),(46,34155032438489284604035076),(47,16711122997),(48,71939757254716805220843701),(49,1135039062929260602),(50,11807213270257088299032),(52,589330491430671611160272781479),(54,13691617436),(55,41875550234860218049444742181177360584),(56,210562785697821),(57,16711123056),(60,222656339492894),(61,14758836437238692413464),(62,175928102060061),(63,1153060609002922204),(64,873801142919995547),(65,131957099790447),(66,8671010170416655884454),(68,846779546229620895),(69,139104932503625),(70,25636331551),(71,208915598319645),(72,25234718810),(73,8670884048183659585691),(74,7181492291),(75,8560329685081529950377),(76,58639912860837070832418975),(77,186925365960777),(78,202317723590735),(79,25502392349),(80,175930249420841),(81,1540282755445858323),(84,633898146455076178234317283486),(87,1135024767264063574),(88,9187518980838674210952),(89,616563963369094313989039784088),(90,8671010170415783207082),(91,23386847561465871641819200709045787812496681631769),(92,136904902926505),(93,767553957406875633022677721092),(94,519993456228230582797042139284),(96,7600905337914564788378),(97,1387141674135920659),(99,614090803816416128958354473145),(101,126457461932231),(105,10182836931263069331474),(106,873797844385079445),(107,8043343415574581067817),(109,139104932937947),(110,98966516727957),(111,12544686782417146912808),(112,896358657511835719109953552418),(114,7600905337914900496554),(115,188022327074841),(117,16980517045),(119,10256632915856673923090),(120,596756921559801500884354351273),(121,7382425653),(123,968380583385489559),(124,968380584794800279),(126,100065961246871),(127,119855156772941),(128,1769956439092584452),(130,64987548177061670326337688),(131,6612365143110770105195554492588041),(132,8560329705974935371934),(133,581901641826318762526434058398),(135,1346612574749343748),(136,1261060124546637832),(137,981853444283637791),(138,140754468823228),(139,2170443155347414701820859834843140),(141,8892402627248079167657),(143,574474002033274293251248373930),(145,225328059175747842285173432324),(149,8560118007651766681736),(150,13020618931),(151,986394981894955163),(153,873801142920011931),(154,986394981894971547),(156,986394983572717723),(157,8892375605648972603550),(158,1040442027123564713),(160,351306061917151256),(163,1261041432714747912),(164,7584178217),(165,1373639670742876164),(166,10330595556177620475929),(168,1837513183423201352),(169,71031291808899631072706723),(170,22972025781610655768551428),(173,140754468823227),(175,1022571721857776601146388004868),(176,968374536541331609),(177,188029843759191),(179,1891727905920000004),(183,10805797016),(184,8389091376),(185,1765473183785664542),(187,1135009372893061174),(189,1058472919515340958),(192,6308683829),(196,187475121897525),(197,136903895998633),(198,8633950029289935356063),(199,68727060529193),(200,23891075107),(208,11806880069860931059744),(209,16711630906),(210,8818390446779663794346),(211,5838725145),(212,819754099503464500),(215,27984846867),(217,1396146123605008409),(219,64473561576999749321982063056982835204),(223,10773132750418941878306),(228,1044962120767660190),(229,68725584355387),(230,1517754858818732036),(231,391850552654454792),(233,25703719003),(234,886463599383047497444481114147),(235,1121524415822520373),(236,196819493969961),(238,1139539913106489500),(240,10846928735012546469922),(241,10847144907794660253730),(242,10847144912193109418018),(243,1135039062928982040),(250,8389361741),(253,9335124487216131694765),(254,1116994974384062515),(255,6912598057),(256,24483625881584896529629188),(258,33551639439835496391606276),(260,900812292035010632),(262,8560226109437932765352),(263,163425616602537183590800834564),(264,4464440851153048338457),(265,7527145383217088184475),(268,5192893617573409778599407530746025),(269,2916517),(271,3407982),(274,47833453838358),(278,633898146454999612642135916720),(281,264946674236744958718098243588),(282,1058448729051619482),(284,10994736877532027912235),(285,8892375605648435757214),(286,846779546430947482),(288,27716444213),(290,175925887213593),(291,7932973754488771240105),(294,1747438439814627332),(295,1053937981793280162),(297,1342104578082299938),(299,1153060609539793077),(300,11216124833512066236456),(302,1914088669464338473),(303,28186746939),(304,69823841733316148160954516),(305,139103053521067),(306,6107619398),(308,837768498012119080),(309,67103316034428399917424792),(313,68724040630308),(316,1053968770064572488),(318,1342104577746755623),(321,1071984270166909123),(322,6107619350),(324,1769956437951479812),(325,1783467236833591300),(326,1823999633479925764),(327,8523341629039725543619),(328,27716444195),(329,76472675576851569235566740),(331,1805985234970443780),(335,11364248284083979247669),(337,202317723713581),(341,13020651699),(343,72544220132995625022742728),(345,66528037527631),(355,220457316237342),(358,224855362748446),(359,3691421737),(362,213860246470686),(369,1058467972988494019),(370,8744752085973725454484),(372,169328347742227),(373,132507192090782),(374,8892389116447317893286),(375,1085496718383702182),(377,8781690634857973473449),(379,9445872508950931939516),(382,217708537167902),(389,215509513912350),(404,1751936541212688388),(408,1787965338231652356),(413,1724947384142487611),(417,72846488535426225875116201),(418,7379535397981833338938),(420,23576045938027306682605586),(421,7932991760090046677142),(424,8389353545),(426,7971779290015281558481987357081604),(429,136352864600133),(430,132507192058014),(432,169328750534685),(433,11363951037713754841141),(434,208915598368813),(436,32989040255017),(437,8560329699376321839267),(443,307032101584111000490510352388),(447,140754468831419),(453,3187019),(455,255925836446779175560333667992793260936667454075248644),(458,12819316918),(461,118790096097632769001275396),(465,195728506421350),(468,1085496718316200105),(469,1752110268949422126),(472,1914070528260866115),(473,8120770580),(477,14698569890),(479,1139513522208940053),(480,8389353559),(487,66526561017929),(492,1769950939722170372),(493,68725651243040),(498,68725584355381),(501,131407411994782),(502,6912925775),(503,1823994135250616324),(504,12027736546106405347394),(511,23576857594774246886965252),(512,7158165462447820128407),(513,111233719699483242835197980),(514,950360688592978072),(515,855785096552456355),(517,532377692656404243436818088084),(520,777519436054934214893273309237),(521,255041944849009797557095907332),(522,12544200330428224389124),(523,72846340961476385917362334),(524,74962256325246109491724454),(525,8389099556),(526,75262384594555305963872279),(531,8523413693780588830883),(534,856754247476734489161519087642),(536,310777513829957650),(538,76471347307690522244784276),(541,4464472393944639283225),(545,8855419057759310774384),(549,1486240109874995269),(555,1153058409308135593),(557,1135043461647220856),(559,9298276008119837245532),(561,1058449279075770522),(562,940945655644488522878473805828),(563,71032952232065437472768158),(566,62129588461647),(567,235231277369251942769885536290),(568,1085496718316462281),(569,215529915031585),(572,963885232645791938),(574,111233572125530653159161928),(576,8389353492),(582,1513254010252525640),(583,1513271052884099148),(584,500954801041260622132185604226164587741212),(588,196819494297679),(589,213862461562910),(591,7382818854),(593,1720507013413077083),(594,14430134434),(596,1135039055815188583),(597,6936818044912614621354),(598,14093816933753324683294),(605,1135039062929375304),(607,3505286745255513014302),(609,1387177408263913497),(611,1486237360290619461),(616,37480131907816965250711556),(622,1896233702355558404),(628,77380144857965714686623917),(629,72542928631180698560561211),(630,1071984270165729319),(635,199019188805706),(653,9150422829055064604692),(654,208915598630965),(660,1540281106178498585),(661,69822882502625414641688712),(669,14967038126),(670,71939609631215274062962839),(673,8043591132795606851609),(677,188182603630526434778720468996),(686,12544024681245590061074),(691,6490564214786467435133729746657284),(699,2545848859249099292676),(700,115466435861701885690101764),(701,127008827957397),(703,8458710628695492840857334798581764),(704,14905428604010761609250),(711,1751961284318208030),(714,1720424541450518558),(718,7584178250),(720,117278938926710469779750916),(721,1531261260258500645),(727,3088457),(730,901170),(731,23576488659887275137712132),(732,108208011521562439939194918),(746,71939757254703061325463722),(747,1747605571018260484),(751,2988723862498156331038),(753,1860122998029598840),(766,66526627733529),(767,68727597146137),(769,7527113854721564467354),(772,23891746893),(773,1080990364607684632),(779,70126220897296878103093411),(781,846779545894019226),(782,196819494232137),(784,208915598254117),(785,1040445327000658083),(786,70126220951325229083672742),(787,963872586918969395),(793,66527836201047),(795,210030746722383),(797,3538994),(809,1058472919918264490),(810,77380144848943669944098985),(811,824258248953847956),(812,274851403513696068247367155716),(819,8120926276),(823,23576045938032805247467550),(830,27985420379),(835,196819762864198),(836,8892402627246200119465),(844,945882915295724525622300835871),(845,58830785069094),(846,22817767497),(848,3547457),(849,3383346),(850,1612349146651091011),(851,89620667891861),(852,196819494158383),(853,3318025),(854,991305),(855,202317723713577),(859,122103647846613067556470802),(863,117570176023058208151322642),(864,1261025489796145174),(870,563016479982190621),(874,175925820301360),(875,3219739),(877,508967237140013097),(878,131952670105653),(881,9298280541410708324520),(883,3219749),(884,3252517),(886,3186983),(891,3449129),(892,3481897),(894,3547433),(895,3186987),(896,3219755),(899,1878111007990677563),(903,3473458),(904,3448882),(905,131405465510039),(908,13356577748428912558122),(909,3449141),(911,1121496374854221876),(912,3547445),(915,3449143),(919,3383611),(920,3416379),(922,68723436609562),(923,1139540462862295221),(924,23891304484),(929,1445695617258520584),(931,3416411),(932,3416114),(933,3219787),(934,118209580171316),(937,3252551),(941,3449161),(942,3481929),(943,3514697),(955,8120926281),(956,3449173),(958,306277763567206425),(960,3481969),(962,3449175),(966,3129583),(970,932356736383549611),(971,3187039),(973,138551887888453),(975,1531362425193586708),(978,3449189),(982,8892393620597372223599),(985,11437945198284961669158),(987,3383659),(988,3416427),(990,3481963),(997,8781695141208057520291),(1010,13135396861812385611816),(1014,23891124265),(1015,6174572594),(1017,20871880763),(1018,1071985919098699949),(1023,7382745138),(1033,8892371085556134215816),(1036,8389599309),(1037,7382458421),(1039,210014103592991),(1041,1720437187243892823),(1055,2916419),(1064,1720537788530892836),(1065,1135039062929490006),(1074,8892402627248079315142),(1078,8892402629444485013660),(1084,10920801280799883427865),(1086,1071985916682657955),(1090,846779546229661850),(1092,27985150020),(1094,8781713157805590405283),(1098,11476992165),(1106,25502392411),(1110,1441220607819079721),(1192,991282),(1194,22885146716),(1199,25502392373),(1200,139104127639708),(1201,25636429871),(1203,66526762426390),(1204,3383607),(1205,207261633257494),(1215,23958790251),(1216,563012083210747952),(1217,1139541013624758459),(1222,129208120131762),(1223,1080994218401947820),(1224,463922444840394825),(1225,1396163716932059161),(1226,3481957),(1228,562997785868541977),(1229,3481959),(1232,544968543817842713),(1233,991300),(1236,140754468577483),(1238,23891517517),(1241,563010433741979690),(1243,170427993727014),(1245,1071985917487964323),(1246,23891353636),(1247,3383655),(1250,1540287703517159497),(1251,27716886635),(1254,991342),(1256,3088478),(1257,991326),(1259,62129319952434),(1262,27716673615),(1270,8120729636),(1271,66527836299334),(1272,3383679),(1273,3137913),(1276,3416405),(1279,8389599324),(1280,40135731519508),(1284,3137657),(1285,3137572),(1289,117658147291287),(1290,8120729620),(1291,2785285),(1292,3416445),(1293,68727597662267),(1294,68727597662268),(1296,208915598639163),(1298,562982942327324692),(1300,227056735150159),(1301,188023938146383),(1302,3959857193),(1304,855787295844245658),(1305,3129423),(1306,66528037683280),(1308,3449209),(1311,1044962120432017571),(1312,3514649),(1313,139104396091548),(1314,3416421),(1315,8121073758),(1316,3416373),(1317,25636249679),(1320,1040432131384615062),(1324,8781695141208057634985),(1325,196820165517350),(1329,2916357),(1332,3137604),(1334,66527366266918),(1337,5),(1338,9298059832042410147964),(1339,25502392379),(1341,2924654),(1342,2941285),(1344,3383639),(1346,175929444237353),(1347,25703252004),(1349,8389509212),(1350,169328347815956),(1351,1071985919501590726),(1352,22884679716),(1354,968374537346662553),(1358,77380144848956314797605033),(1359,1153060608600146101),(1363,8389599277),(1365,16710811720),(1371,8389361737),(1372,1387141674136125465),(1374,8120926228),(1377,27985420341),(1378,25301065781),(1379,8389599285),(1380,557076),(1381,10994759399378321236002),(1382,2916425),(1383,186923151171609),(1386,991261),(1388,8523251546600273944726),(1389,9150512907099087233144),(1390,21475205157),(1391,598036),(1392,186921540558873),(1395,25636462695),(1397,8121049191),(1398,1396163716932083743),(1402,991268),(1403,544968543817728020),(1410,22817611796),(1411,2916429),(1415,140754468692156),(1416,139104396083420),(1418,1071983718196240547),(1421,8120770596),(1424,210014305083486),(1425,1540282755446136857),(1426,1040435979809480854),(1427,102266125508775),(1428,66526292525078),(1435,172627285418010),(1436,1826937),(1438,3449191),(1439,195729982816380),(1442,23891189801),(1449,68726859481180),(1450,1085494518957334697),(1451,25636298783),(1454,56631157776457),(1455,8120918103),(1459,62128246087753),(1464,207271365132413),(1465,66524144779286),(1468,124258908332215),(1471,6174613572),(1472,753737),(1473,202317723467817),(1474,188026622500934),(1479,51682885550130),(1482,557106),(1483,598066),(1485,195728774856810),(1486,6174613540),(1487,1153058409979224233),(1488,170428262178854),(1489,1053944575775555645),(1491,112712626946228),(1492,1540282755446349903),(1493,16980353196),(1494,571995401465830571959456817302),(1495,131957302050973),(1497,1414163272303042586),(1498,8523251547150365376681),(1499,1058450378654703779),(1500,210013902397534),(1503,71335294344894647226482863),(1507,188022595969094),(1508,1071985919434211494),(1509,1396176911071592495),(1510,1067481766225600674),(1512,132507057873052),(1513,1004406083547447455),(1514,112161730027669),(1515,8389599292),(1519,8523251548799699968169),(1520,27984879669),(1521,828762948898160661),(1522,8389058613),(1523,1153058409979633848),(1527,8892393622246505341086),(1530,7932955736791659724953),(1531,117661368910023),(1533,574474002033287802400930152614),(1535,25636511851),(1536,1085496718383702214),(1537,22817759309),(1538,25636462639),(1541,12101424440460393652249),(1542,10920801280799883444249),(1544,169328347856925),(1547,828762948897120277),(1550,8523364145387386757278),(1551,414364154624098324),(1554,153933574250504),(1555,1080992565509873716),(1556,1080990366486618164),(1558,842274297670394025),(1561,1117021365884354671),(1563,8388976681),(1564,14499546182396724600850),(1566,208915598630972),(1567,170428262178838),(1573,12101392913613734617113),(1574,1558297154224234522),(1585,1333126515751460872),(1586,195718237560873),(1587,112162871017627),(1590,25636511791),(1591,131955422748872),(1593,62129588387908),(1596,1477220814649892889),(1599,10403119253),(1600,231453036691478),(1603,3121202),(1604,139104395952316),(1608,210013633863759),(1614,195726492991540),(1615,27984830499),(1616,208915598319661),(1617,28253265955),(1622,62129588174889),(1624,71637488735172821102379162),(1628,71032730672951778725888163),(1636,23891189805),(1637,102266796671027),(1640,60480052453449),(1643,25636331607),(1644,27716706391),(1648,210014103625815),(1651,1333127614860410916),(1653,25502392365),(1655,68727060521001),(1657,4899430455),(1660,8120606761),(1661,3088434),(1663,831994842449396930543895257113),(1666,1080992568865398896),(1669,22817513501),(1670,22819635229),(1671,22817677389),(1672,3088461),(1673,21475229725),(1674,210014304919631),(1675,22818824212),(1677,8389378107),(1679,25502392397),(1682,27985420365),(1683,25635840023),(1686,22817767491),(1693,8120623157),(1698,1396163716931960857),(1699,1139513522209980564),(1700,62129319895113),(1701,170435509936150),(1703,27984830483),(1704,1058458075168858268),(1705,28253388836),(1706,101561870416186148748034056),(1711,131954214576300),(1712,25635856415),(1713,47832715681817),(1715,16980517051),(1716,139104932954332),(1717,136905372795064),(1718,131957100691577),(1720,188022595969046),(1722,68724040572948),(1725,8744675526429528965284),(1726,112162871140533),(1727,7382851658),(1728,70126220762172394527023240),(1731,1153058409979240617),(1734,14905212431228647825442),(1735,93700385060214147364872242),(1736,124258908332213),(1738,47832447205401),(1740,8389509179),(1742,1135039062929211444),(1743,8389378140),(1744,626468692387718947242868285593),(1747,27985420347),(1750,64685132308770366667554967),(1751,9187550532427431878822),(1758,9335124487216131555484),(1760,1067454278904684692),(1764,8120655925),(1767,1085494517682479270),(1771,139101912670395),(1775,1080990368768319574),(1776,210028196233247),(1779,8523224525002509721750),(1783,571995401465880107155968999574),(1785,8523364145386782736542),(1787,1040435979809628329),(1791,68723033915417),(1794,8781690634858913095846),(1806,1139540462862434491),(1810,1117024661064188016),(1811,195729177510000),(1816,13893099706),(1818,9150666026737168875640),(1825,138552223965370),(1827,8389165115),(1829,4563886133),(1830,6936791021115222990996),(1840,231453372096537),(1848,14832853164),(1853,131957100691567),(1855,1135006073419169829),(1861,12544920976194840526916),(1862,1062978719843958959),(1863,614073272288864169763793993876),(1869,8120729629),(1870,66525017317401),(1873,846777347407683748),(1875,68723168157721),(1876,68311282479222263150575779),(1880,968387181864665239),(1881,102266662002749),(1884,68725785722939),(1889,8523251547150365376687),(1898,229255557242922),(1899,1135039055815106667),(1908,1720507014756221022),(1915,14832697541),(1921,1116991672023973949),(1931,927846539149631651),(1939,873798943896707223),(1951,208930027315229),(1954,25301065757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472829 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x442a882af09f9 0x25840ab815d016e 0x36c5878d69174e 0x19fc01985170076) (w 0x4626d88b50346 0xd5c019c05d073d 0x1de435081151806 0x31cc402880911da)) (q (w 0xfc2938cd700e2 0x239c0d38b670022 0x207445a83d3099a 0x4626d867f0116) (w 0x95c48e84570411 0x1074142408b8cfe 0x2b9c40187071556 0x247401f808b1236))) (q (q (w 0x44472825701b6 0x17c03981a30cfe 0x3600684d70036 0xc2a008c4dd05f9) (w 0x49200dc1270dae 0x22ea02fc0a50286 0x118a039c8e5019e 0x39843fb408b98fe)) (q (w 0x22f205bc5070a3a 0x238205bc0b707ca 0x2dc47388b50a86 0x75c6b540b789c2) (w 0x68c0d483330dba 0xfc01d80570172 0x36e26d84cd016e 0x36ba092c4db0e3d)))) (q (q (q (w 0xfa093c5dd03a2 0x133405b415986a2 0x37fc45b4187807e 0x19d409386dc833b) (w 0x1c94401819d060a 0x154c0d18ccb1586 0x136c0c3803b00ae 0x11e2092c12501b6)) (q (w 0x864738854505c6 0x17ec600833309d2 0xec2a9858917ce 0x136c26680b7007e) (w 0x135c06d81250d06 0x33c0c4879e816f 0xfc3058d9d0a0e 0x2dc32d818b0162))) (q (q (w 0x2c626b84db009a 0xfc0ac80730901 0x1b8a039c4d709b6 0x196c058807300ae) (w 0x1c6c1b18c9c80e7 0x68c53b87f70f4a 0x361c26d84d700ae 0x2c603980b70d06)) (q (w 0x12bc3bc87f71149 0x141c26b88e507a6 0xfa06dc0b1007e 0x130c45d41258a3a) (w 0x1c6c06f81bb0d3a 0x135c09287f70ef2 0x2dc3418d8709b6 0x2c401f850700e6))))) (q (q (q (q (w 0x9c468407381b6 0xf541e980c5019a 0x1de42578039079a 0x229424087f70f4a) (w 0x136c5cf84d70a0e 0xf401d803f0d06 0x1fcc61f402780e6 0x24ac02b80e90346)) (q (w 0x136c46289010886 0x1a4037403d804e 0x234a034c5911b5e 0x149403488b31326) (w 0x1cf440188ad0cee 0x36642ee8da70e4a 0xf401384d70cb6 0x15c0d182bd0076))) (q (q (w 0x143c350803280d3 0x2d9c0d387fd0a22 0x23e40bb8a77156e 0x1a441088f7116e) (w 0x68c26b803d0cb6 0x11c6cc403380ae 0x9c02b81a30066 0x1de401c84ae8067)) (q (w 0x19dc142880501d2 0x141c05780530a4e 0x135c32d8033007e 0xe64018cd68067) (w 0x2ca019c4db0065 0xec019807309b6 0xf0401f803d8316 0xf401940538066)))) (q (q (q (w 0x26f460b84b4807b 0x141c3fb87a50ef2 0xf41e9803f114a 0xcc1918053122e) (w 0x12ea019c07309ae 0xca01ec65b0d3a 0x1de401e4033899a 0xfc28384d70fee)) (q (w 0x141c32e80270076 0x2aaa01dc03b007e 0x1fc44f88ce107a6 0x1de42578027008e) (w 0xec2a988a50fee 0x13aa01ec5070066 0x97c3d2855f07a6 0x154c05c8027008e))) (q (q (w 0xf401f80570346 0x9e26b80330076 0x155c2aa80d504c1 0x23464882d48067) (w 0xf656e8af48077 0x11e212850509c5 0x197c16a836f0499 0x8c10a405388d6)) (q (w 0x76c5b9401f803e 0x163c36f806480af 0x27c412682890cea 0x1963f586a10fbe) (w 0x3642034c50f0511 0xb244c6406f8aa6 0x2be0e8821080e7 0x2c62b986a90cdd)))))) (q (q (q (q (q (w 0x1322059c31317f5 0x2de21383f7094a 0x1f7c4ee881907fd 0x3b418340b98c96) (w 0x2745d48a34818b 0x2a043f387811456 0x1f94062409d8fbe 0x33614684910dd6)) (q (w 0x36e01f8aa7126d 0x31b45ab89dd05a9 0x24dc32387df13e2 0x20c406d824d007e) (w 0x28644fc8f3f00a2 0x24dc49286470fc2 0xc435140db807e 0x2f5c49b40df879a))) (q (q (w 0x29461c4125807e 0xe8459b814508e6 0x27c43988531073e 0xb9c3f586a10fbe) (w 0xadc1ac87e11492 0x6a093c9d11216 0x9fc0b580a50286 0x1cc4173833d166e)) (q (w 0xadc39f873d0e36 0x49c299401b86b2 0x9ec16387990122 0x6c1d0839f1ac2) (w 0x282433a86771466 0xd6419c803f126e 0x2460c881e28037 0x2960c882bf0609)))) (q (q (q (w 0xd2a093c6370afd 0xe3a0a1cb150a7a 0x20c409281b1107e 0x24da092c03f126e) (w 0x84a0acc03f0d5a 0x24c00184330f2a 0xa049c2490486 0x5f614a817d090a)) (q (w 0x61e00d8d671215 0x2de20c4c0eb11d1 0x2b1c49b418b8aa6 0x27c05c4191807e) (w 0xfc49b89251062 0x7061be8096833b 0x359c485801b0311 0x6440c389388037))) (q (q (w 0x1d434c4187926a 0xa243cb870b0a66 0x20c406b80ff049a 0x197c1b78a330cee) (w 0x27c43f586a1013e 0x192c3f08a190fbe 0x351203ac03f126e 0x20640ce80650502)) (q (w 0xdbc03a84b916ae 0x27c33a86770cbe 0x27c43f08a191062 0x24dc32587df12d2) (w 0x3ac49c4075807e 0x24d40c388e900ea 0x6e00d893480eb 0x93419882bb1821))))) (q (q (q (q (w 0x2a342598453079a 0x6c49c40d78962 0x3fe0ac89188037 0x249426586ad1231) (w 0x1920acc03f126e 0x67433b8851024a 0x20c42b4811319d6 0x1f9c37c8a45030e)) (q (w 0x27c3ef8a8113e2 0x56402884b91432 0x6c32587e113f2 0x44e01f893711aa) (w 0x44a092cb570afd 0x1941d488d5181a 0x24c414089330b1e 0x6742bc86770cea))) (q (q (w 0x175c4ee8b57024a 0x56425c805119d6 0x286437c89f1013e 0x1f843f387df13f2) (w 0x23ec49b88310c96 0x24d400d803f00ea 0x192a032c0db0037 0x1d601f89371a22)) (q (w 0x33242688c9f0829 0x343452280651062 0x1f844fc87eb0d42 0x1d401f89370c96) (w 0x44e56e856081b7 0x80c18f88fb019a 0x291406d88e91062 0x1f7c4b487e70f02)))) (q (q (q (w 0x1a843f089f91a1a 0x6c323809d0fd6 0x49601f8937124a 0x15845668add0401) (w 0x29144188b8302b3 0x27e468687e70f02 0x2743f586a10fc2 0x24dc492801b0c8e)) (q (w 0x2f8c47d4187807e 0x2b7426880cd0962 0x23540928561035a 0x20c4686809d030e) (w 0x291403280db11d2 0x1f9c3c087e113f2 0x1fac35087df12d2 0x24dc492801b0c8e))) (q (q (w 0x3fa00dc075007e 0x2eaa00dc01b0996 0x35841d2403f8486 0x92c04280e480cb) (w 0x154c03784a503ee 0x10c26840758592 0x3a7450a86670192 0x1f845228cc907a6)) (q (w 0x10e32487e70eba 0xcc204ec3fd0475 0x4cc60e40cd8576 0xc745928119017a) (w 0x13241fd8bad17ea 0x2c5205ec0f505a2 0x2f42528b25175a 0x37bc18e40bd81ea))))))) (q (q (q (q (q (q (w 0x155c2aa818d01f2 0x36e1688b79131a 0x16aa077c0cf01dd 0x104a07fc1e1032e) (w 0x156c44641199a9e 0x12ac23f80e4824b 0x4ce5df85c10b7a 0xa2a0c3c1a31225)) (q (w 0x67c12741898062 0x36013800c831b 0x16a2013c63f0065 0x10d2019c5ab0466) (w 0x23b2033c06701b2 0xb343e14191853e 0x16f404985ba832f 0x26615580988127))) (q (q (w 0x25120cec4970841 0x67e006894d1366 0x24fa0d1c00d0b49 0x3446341d7801a) (w 0x7be00688f083b7 0x24b20f9c00d09bd 0x344904201801a 0x826006894c840f)) (q (w 0x240a105c00d1291 0x344a24211801a 0x85e00688408427 0x1a1210cc00d11b9) (w 0x3419b421d801a 0x8a600683348443 0x31a115c00d0831 0x3471a40c7801a)))) (q (q (q (w 0x8ee006845a8467 0x2b6a127c00d1e05 0x347124257801a 0x986006835a84bf) (w 0x16e2133c00d0a35 0x3422f4277801a 0x13e006804e850b 0x3a3a0fec00d03f9)) (q (w 0x342f14295801a 0x360068c328533 0x29641de863f01e1 0x2ed2078c58d0d12) (w 0x4f4295812b1abe 0x7a418d429f83e2 0xabe280801a854f 0xfec702817d0991))) (q (q (w 0x379c18d863f025a 0x13f400d417d83e2 0xb4e27c801a8563 0xa7e0248593053d) (w 0x3d40b084a502f9 0x5861f78d8c81eb 0x3d20bec557084d 0x154c05a40f5864a)) (q (w 0x2162a98084816b 0x3812072c2d101c9 0xb5c0a942d98aaa 0xb5e324820082a7) (w 0x15da171c0230a95 0x154c23342e7804a 0x86010815485e3 0x822059c3110165))))) (q (q (q (q (w 0x9400e415595ea 0x96531839a803b 0x75217ac4a90411 0x7c0db4005800a) (w 0x6de250801a803f 0x6a0eac3bb0035 0x110400d43078872 0xc4629f801a861f)) (q (w 0x6a189c43f0035 0x145c00d431b8a2a 0xc9e28c801a8647 0x6a196c5350035) (w 0x14e400d432f8a6e 0xcd62a0801a8667 0x6a09bc1370035 0x13cc00d41318262))) (q (q (w 0xcfe27a801a866f 0x6a1a3c4ef0035 0x4e400d412f825e 0x4d609a801a8273) (w 0x6a1a5c4fb0035 0x1384223401b89fe 0x5e270801686b7 0x2ca00ac4e10029)) (q (w 0x49404940b3861a 0x1ae03582928127 0x1aa433780010691 0x7c404e40018ae6) (w 0xe1404b409d8b1a 0xd0c6e0806d0bb2 0x343a149c31f0752 0xc3632387e113f2)))) (q (q (q (w 0xd8e2ab81f70c49 0xd0c14985cf1c85 0xc20082fb0722 0x2cc0bc85550af6) (w 0xd8c18c83151b9e 0x30f2059c58b0592 0x379c0134293990e 0x155416483211e4e)) (q (w 0xb0c09140278aae 0x48e3a3874909ca 0x1d1c091842909c5 0xcd418880028247) (w 0x4ec16c80f8862b 0x7c471880fb0e26 0xd0e6fb8a510b1a 0x6321b1c49b0ce9))) (q (q (w 0xb4a0c6c23d110a 0x31fc0c6437b8846 0x6a1c3c2fb05f2 0x75416943898272) (w 0xe3e08e834a871b 0x61c1ac83690421 0xc8c39b43698432 0xd3c320834a872f)) (q (w 0x15421cdc1370666 0x1b21cec495065e 0x7ba193c31b064e 0x12941e143ad81d6) (w 0xed600c855507f6 0x312c10c82ad1539 0xf7c257877b0eba 0x133c26481db0a92)))))) (q (q (q (q (q (w 0x3ec26582070a06 0x7dc1368ea8876f 0x9b631e84a50cd6 0x12242c68c0b0431) (w 0x1dec31a86310eba 0xc1ae84af0552 0x9b426783b703b6 0x98477b83b5025a)) (q (w 0x1a0428184cb040e 0x2014573426d9756 0x61c08e8352876b 0x85c3a3812309ca) (w 0x1d1c0238122876f 0xd2a091c67b1006 0x3ac418b43b98272 0xc8c1c643179d86))) (q (q (w 0xeee2938122871b 0xb4a1dec30705a5 0x7541e1c313065e 0x4c41a543c7864e) (w 0xc4c2dd43cb80da 0xe3e1c78bb287a3 0x27c44ee8b570615 0x16ec183806c87bb)) (q (w 0x154c30283d087cb 0x5ce2f5817287a3 0x18fc2ac813906a5 0xf9e2ab87ca86a7) (w 0x77e2fb81df093d 0xfbe18785590b75 0x4c41f7886d0271 0xffe18385c087f7)))) (q (q (q (w 0x16b42d585f10855 0x141c4aa879e8803 0x81c1308b7e881b 0x106618982d2882b) (w 0xb4c1a589a918cd 0x9c6334866d04e2 0x2e0220ec2611729 0x7ba210c2070a06)) (q (w 0x1a8c3d080eb168a 0x1a0424e86550432 0x10962108bab0ba2 0x16ac11b83af021d) (w 0x1edc0ec86870b52 0xaec5a287a1137e 0xce407581ef0572 0x7ba087c5ed042e))) (q (q (w 0x61c15b800f801e 0x195410c8425021e 0x9443408421093a 0x862087cbab0ba2) (w 0xdfa0ecc58d059e 0xb3e5d585d10d02 0x1a0431882ad06d1 0x59401943698ba2)) (q (w 0xd841b485dd06ba 0x8440c3821703b2 0x1a8c38b87110f76 0x1744340800f03fa) (w 0x43c0eb83231756 0x127420a400f859e 0xeec10040338a06 0x14ec13641d9842e))))) (q (q (q (q (w 0x18041ad81d90552 0x1a0431c862f0bba 0x94428f83230a06 0x43c0eb8bab0ba2) (w 0x169c00782cf030e 0x162c20a400f8066 0x140c08781d7001e 0x200c1188ed4801f)) (q (w 0x1072019c67b0246 0x45c2d5410f8996 0x17208bc2170b52 0xa1c1cc4123830a) (w 0x101c18c822302f2 0x76616481c303d2 0x24aa0f4c1490431 0x335c118c92917fe))) (q (q (w 0x21c5e6808884db 0x5e00c8cb1002e 0x71417f81c70529 0x22400a408785fe) (w 0x194a00ac23f0c36 0x60c09140898c46 0x12fa091c39f0742 0xc9414f423f84f6)) (q (w 0xfec09b82ea850f 0x156421b85ba852b 0x3e46f984c8853f 0x36c2aa83910726) (w 0x36e5bc855716f2 0x332154cc9f0231 0xf7c34440cd8572 0x7541dc42cf8bba)))) (q (q (q (w 0x1a9c63f8cb086b7 0x389c5ff8b9a86c3 0x27c43f08a4506d3 0x76a1bfc6470fbe) (w 0x188c15843b981ce 0xeee1a78f17065e 0xfee32489c70fbd 0x157a203c1ad1379)) (q (w 0x84c105826112fe 0x6dc169437f86fe 0x109619683230843 0x191c3f08a451c4d) (w 0x10a6292838c884f 0x17e2215c5090bf9 0x3145e58197832e 0x4c46eb81dc818b))) (q (q (w 0x6dc212834b060e 0x10ce046832d0646 0x118a1c6c9bb0719 0x375c036835b0262) (w 0xc8c1c68307061e 0x9241c885d4871b 0xe34199832f0006 0xf9221ac1fb05a2)) (q (w 0x2ce41c643e592c2 0x246c66b855303f6 0x17942ee8acd122e 0x1f7c4f887e1148a) (w 0x3b44b344378c8e 0x8f447340ed8a62 0x4c400180430492 0xf94197813f0702)))))))) (q (q (q (q (q (q (q (w 0x249c2a981fb071a 0x5945ab865b105a 0xaf44a84043811a 0x2b3448388f70873) (w 0x10fe32387e1148a 0x23e201bc0ed006d 0x10fa220c03716ae 0x154c1d14437886e)) (q (w 0x245a1d1ccd7086a 0x1f8452283a3159a 0xe8e32387df13e2 0xd5221fcb83037d) (w 0x16bc4838443960e 0x27e45228a731a1a 0x191c3f586a10fc2 0x29440bc810a888f))) (q (q (w 0xe8c22344499bee 0x17a42f285dd02e6 0x154c48d43a3886e 0x27c40468043086a) (w 0xdaa021c6470fbe 0x37dc0ea81a303ee 0x5ac59b88e700e6 0x242449386770216)) (q (w 0x594046804316ae 0x1cc42f285dd0746 0x191c3ef89f10fc2 0x10e1bf8427086e) (w 0x3a6c1448add1379 0xf4c2ca8a17079e 0x1a843f089f9148a 0xc2085c6490fd6)))) (q (q (q (w 0x20a447b8749107e 0x19243f08a450216 0x17ac17e81730972 0x17430c436b8bd2) (w 0x53c2fe405d891a 0x22ec601812300ba 0x10d433b8525017a 0x27e43c086a10aa6)) (q (w 0x1f9c3f588291236 0x12e4324810b0fc2 0x2af2091c2cd0ee6 0xd541d08509028a) (w 0x1f844fc8c030202 0x165432487eb0d42 0x42c4148907028b 0x17741b581230972))) (q (q (w 0x17ac2f481730bca 0x241c61f88f68217 0x25a433b816d0b5e 0x48e3ef89f10866) (w 0x4b42d7898d1235 0x6dc212830f0246 0x1f7c4f8810b011a 0x262085c5e50c8e)) (q (w 0x42c02140998726 0x3872021c42706fe 0x4dc15883070b62 0x42e30386050006) (w 0x154c08581fb0719 0x10c4e641238646 0xdae19980028087 0xe8e5148e9b0805))))) (q (q (q (q (w 0xe8a11ac2350005 0xdac08543a387a6 0x2b62085c6070c0a 0xc267822101f6) (w 0x8863038605062e 0x30203ac37d00e9 0x774199832f0262 0xdf416583230246)) (q (w 0x2fc20382fe8183 0x20143d287790966 0xb2c1be80c119ae 0x170c18782aa8183) (w 0xe040988249110a 0xcbc0fd83e50006 0xc8c091810b0666 0xca42d0410b8aa6))) (q (q (w 0x328c2598c030146 0xf843d287790f0a 0x149c132880500e2 0x3040f7810b19ae) (w 0x7f45ca40a3842e 0x1cc0e181d48183 0x752091c0c11d46 0x68c06080730c2e)) (q (w 0x98410080a30246 0x4741a040c1840e 0xccc40182b10e62 0x8bc2ee80030cea) (w 0xc1c1ff83e51d1a 0x241c2838307a2 0x2a7c06083570cca 0x80405181870aa6)))) (q (q (q (w 0x26191820704c2 0x28c0c38e4b03dd 0x98400482070402 0x335a004c04306fe) (w 0x984004820114d2 0x35240eb40098086 0x81c100820b0012 0x2f7c0d140098086)) (q (w 0xc1fc857d018e 0x4a404085b30492 0x260c5db834f069a 0x2062a982d112c2) (w 0x27e43a485a31379 0x92c0d240a3948a 0x1d46c88061094a 0x1862a982cb06fa))) (q (q (w 0x7bc10882b51729 0xff40a1808480eb 0x2161c882570c0a 0xe0406e829f0815) (w 0x12941a780bd1bae 0xa409280930a76 0xb4404280810442 0x98403080750aa6)) (q (w 0x1861bf80090086 0x35ec2d984c5018d 0x12940f581c30356 0x84203ac5530c86) (w 0x2060c3820719e6 0x7dc0d184c50b05 0x1cc16484a500ea 0x154c02185cb0102)))))) (q (q (q (q (q (w 0x1d61bf800900c2 0x19d2042c5030fdd 0x200c207839f0c22 0x1cc41ef875b0e7a) (w 0x2c9c19e85870e66 0x24e2a985bd045e 0xe0c04985dd0b69 0x7f4042867106ae)) (q (w 0x7140824085830e 0x12943388bab0a42 0xf7c3a1839e8127 0x86451f82a50082) (w 0xe1435386570346 0x2a540ed809306ae 0x21403984a503ee 0x82c103837f00ea))) (q (q (w 0x184004804304c2 0x2163be81da80eb 0x76a049c1ef099e 0x24a05ecab9099e) (w 0x1d40f782b706b2 0x10c1308061030e 0x29ec2af40098012 0x75c10585e504c2)) (q (w 0x4ca004c0430012 0xb2c1be8737007e 0x159456e81be807f 0xc2c37283d9079a) (w 0x1a8433a85f30936 0x1fac52289f113ba 0xafc16087e10fbe 0x2404325895101da)))) (q (q (q (w 0xb6c10185930382 0x34341024043907a 0x27c43508b070cea 0x14c40dc8a4513f2) (w 0x2bd43f087df0fd6 0x10c46d864713a6 0x10e41e89431256 0x2f541f983d70339)) (q (w 0x36040c6826f01aa 0xcac726804905f2 0xa3a024c5930596 0x335c09c846103aa) (w 0x70c036898f0462 0x351c04389f1031a 0x12432483610fbe 0xdf416585930382))) (q (q (w 0x1db402e4061975e 0x7540fb822a80db 0x3434687815880eb 0x2ffc68a88d91706) (w 0x27e43c089f10d42 0x1f9c3ef87eb148a 0xbc53986470fc2 0x10e004804300c2)) (q (w 0x5400b80d506c1 0xb2c5d5832305ca 0x1c260401586fa 0x66c10880e9035e) (w 0x1242d581c103b6 0x1e1438887b90b26 0x167440288030432 0xdf42048bff0292))))) (q (q (q (q (w 0x80410982170ad2 0x24021820b0106 0x10e5af892a802f 0x71c6a380bf1579) (w 0x10c5af802e8093 0x8bc1db402f8092 0x1d1c3dc80470b56 0x80441185271006)) (q (w 0xbc109820b0106 0xe5c2818bab04a2 0xdf416580170e6e 0x343c14e85de802f) (w 0x184c30a881f1a2a 0x1f7c4fc878113e2 0xbe32387e10fce 0xd82021c0171ad9))) (q (q (w 0x351c023c2f90656 0x186319892a8093 0xb2c137804700d5 0xb2c024404786fa) (w 0x3384214404986fa 0x15843d089f11dd2 0x263c02481ad0386 0x2ebc00a8baf008e)) (q (w 0x149c01a8ce0802b 0x5439b83970a06 0x8040eb81490432 0x10c109820b0106) (w 0x9142184015802e 0x2b84067801d05ba 0x27e452486a1118a 0x1f843f582bb050e)))) (q (q (q (w 0x34ec32589511202 0x9200bc25f11de 0xb5406b80d10192 0x327c5ab817305fa) (w 0x27c44fc85eb0bd2 0x29145248cc90fbe 0x309c01ac6470fc2 0x1024017c02f14e6)) (q (w 0xfec4954017802e 0x5e00b80439252 0x11e15d8d0d05cd 0x16ac30a870304a5) (w 0x328c3dc8781019a 0x201440188070e22 0x33c56483cd17fe 0x3cc108828703b6))) (q (q (w 0x52410c820b042e 0x84c105808303de 0x341200bc339002e 0x332017c043005e) (w 0x29143a4855f079a 0x3fc65187ba8087 0x10c3d782770cde 0x31b403c82fd0de6)) (q (w 0x75c2368217103e 0x84c105808301e6 0x2c1c3b8847c8093 0x201c3d280430f02) (w 0x11b402488051006 0x8040eb81ef0292 0x85c109820b0106 0x5e2048017005e))))))) (q (q (q (q (q (q (w 0x5a017ccd709a1 0x2200ac009002a 0x16da00ac0150996 0x157c33a83cd0be6) (w 0xb0c1628a4513e2 0x1f843ef85310a5e 0x5e32389d312a2 0x20f44a1892b1222)) (q (w 0xe2c2254049802a 0x27c43b684f704da 0x11a4227848d0f72 0x268c51a87e10fbe) (w 0x10242f08649148e 0x343c21f89ec80d7 0x34341aa805907aa 0x14c4636830b0dce))) (q (q (w 0x27c44ee82910d42 0x1fac4e989f90f02 0x191c3f087e70fbe 0x1ac41c8929121e) (w 0x54004804905b6 0x1661e685b68093 0xb1452880071709 0x1e1438881fd0586)) (q (w 0x16740a488050432 0x20c10081870cea 0x12410b82130416 0x5400484090ad2) (w 0xb0c1628160800f 0x15413b82bd0093 0x20144038b3d0e22 0x61c33a8149012a)))) (q (q (q (w 0x85c109820b03ae 0x540038e7b1ada 0x23bc6e48910800f 0x104433a405580d6) (w 0x149c524873113e2 0xd644e987e10fbe 0x24a4476890f0c8e 0x206c0c3405580aa)) (q (w 0x1c02a808303de 0x2426580150012 0x56251810a800f 0x6b406f8ea31201) (w 0x15641e8af50abe 0xa22035c4a3072d 0x4fc1ea88db0fda 0x1ac4b0855f00aa))) (q (q (w 0x24f42fb830b05fa 0xdf441e8b57002a 0x28ac4f887e1148a 0x24ac32387df1502) (w 0x2f4c197800280ab 0x1734098838d110a 0xb2c191839703ba 0x154003406b86fa)) (q (w 0x16cc098823c80ab 0xc8c1cb806b03ba 0x154030806b86fa 0xaec0774055800e) (w 0x1d2459486c901ae 0xb5416382fd1a76 0x5449e85f70232 0x27e441e8c9f16ae))))) (q (q (q (q (w 0x28ac4f887e11492 0x24ac32587df1502 0x27bc4b182a8802b 0x338440f810b127a) (w 0x1f843ef89f1002a 0x24ac02a88ef0c96 0x12d200ac007107a 0xf5428289ed077e)) (q (w 0x27e43c08a6300da 0x19243f087e7148a 0x17ac2f4808d05aa 0x1564b08a09027e) (w 0xfc2a98b5f124d 0x1ac004840900aa 0x15600a85e5000e 0xbcc0f189b711f1))) (q (q (w 0x1ce41ec40618406 0x18446981bb05d2 0x29145248c9f12d2 0x239c32487e10fbe) (w 0x1e43798cd7105a 0x154c085808d02e6 0x17ac2f485e50bba 0x20d401a8c2880c3)) (q (w 0x27c42f28061124e 0x2402a86470fbe 0x564e68015000e 0x12d202ac19903c1) (w 0xf542828c4d00be 0x5cc16a86d700da 0x351a030c5eb0bd2 0x14a40ed80d90436)))) (q (q (q (w 0x149c10b833900c2 0x2c8c1084087827e 0x21c0ee409383b6 0x1de43d2840906fa) (w 0x200c3a388050f0a 0x2eac66b88070f02 0x75c085855303f6 0x8042ee820b0bca)) (q (w 0x21e0048007002a 0x85c204807100c1 0x1de410085270416 0x1e044018747100a) (w 0x1bb40f24061900e 0x31946898ce7003e 0xbcc10c82a50376 0x18457685290422))) (q (q (w 0x75c2f585dd0812 0x1bdc3d2820b0bca 0x202435087850e4e 0x80440281ef1946) (w 0x154c0858cd7010e 0x1c00485e503ae 0x54100820b0672 0x164c04b8092803f)) (q (w 0x198c35782191b42 0x82c0048553007e 0x149c0ad837d0596 0x10b201fc20100d6) (w 0x104c18580ad0e96 0x21e14e861480c3 0x14a4049c4d903b5 0x85c2d3808700c2)))))) (q (q (q (q (q (w 0x66424c86a50ada 0x296c100852713ae 0x1d1c3c0803f03ae 0x200c4038785167a) (w 0x240358675100a 0x7c00a820b000e 0x10e02182fc807f 0x1dd438b8c110805)) (q (w 0x1f1c35280cd0d46 0x345417e80430f5e 0x75c10b881f18da 0x82c0038ce10216) (w 0x1c4201404383de 0x201c3c088050ef2 0x18610582010a4e 0x76c14386db0431))) (q (q (w 0x18457685290422 0x1e1439382010416 0x6041084061900a 0x38c54682e680d7) (w 0x35c403880cf15c2 0x1e1438d877903b6 0x1c61008527100a 0x79402286ab0de5)) (q (w 0xa940dd8ce7042a 0x1ac18182870432 0x82c204806100ee 0x149c2b488050dee) (w 0x200c64f80710206 0x1c004810b0402 0x7c01f804303de 0x782022c0150402)))) (q (q (q (w 0xaec1ec86ef0d5e 0x2ec52d8c9f0e22 0x126404386a50e4e 0x85c59e820103ae) (w 0x1ae1dc820080c3 0x1140f780610415 0x201440188070f02 0x80400f803f0086)) (q (w 0x1d44c64015802a 0x240447782c905e6 0x25a43508ba10daa 0x1f7c3f5827b0502) (w 0x169c4888647095a 0x2d5c2a985690bba 0xfe03a8072803f 0x3434021cb0700b9))) (q (q (w 0x17a416a876d14e6 0x1f844fc8a450bd6 0x1fac35087e70f02 0x2d5c00484090c8e) (w 0x7e0048007003e 0x10e16a876d0085 0x7e5048cd7003d 0x11046b082f30341)) (q (w 0x1140a28172808b 0x1f7c3f589690d42 0x17a441685dd0c92 0x19244f989090bd6) (w 0x242a9801f1256 0x268a00fc015000e 0x1d2416283d9079a 0x24f414885f70616))))) (q (q (q (q (w 0x343402140459222 0x1e043f089f9148a 0x191c3f586a10fce 0x14bc022852f0bd6) (w 0x29cc2048b570cee 0x27c432387e10fbe 0x7c6ef86470fbe 0x7e4e680150012)) (q (w 0x1cec021cd0d0885 0x85c14c87a10eea 0x17a45ab8173030e 0xfc11940458416) (w 0x75c2a9800905e6 0x17942ee8045000e 0x1c4201fc20b19ae 0x343c30c404583fa))) (q (q (w 0x36f202ec2d500da 0xc8403382f9112a 0x344c1ab805d00d6 0x86416482a5073e) (w 0x102402282f30466 0x1de42a9820b042e 0x20243c086a10f0a 0x75c01f8805100e)) (q (w 0x17742f285e90bd6 0x82c00a80070012 0x201201fc01f0402 0xc2a022c675008a) (w 0xf7c25e852f0086 0x7c4143858300d6 0x82c10b85530b26 0x1e143bc87a50402)))) (q (q (q (w 0x1a9402487488087 0x80c02181d714b6 0x2cf44018201042e 0x19d440486a1100a) (w 0x862021c3030416 0x19d440387810d5e 0x21c02140498416 0x1c00480450092)) (q (w 0xfc33a88070f02 0x7c1058015030e 0x7c409e8624800f 0xe8200ac5530b26) (w 0x1a00fc3a504b2 0x3ac003c0090996 0xfe6b380068013 0x192c01f8ccb19f5))) (q (q (w 0xccc1a540438012 0xccc0544045826e 0x290c0ae839d0aa2 0x1a04191866d0cd2) (w 0x1a04191807e8093 0x1865d382f680bb 0x1a0403f82630229 0x17142fd85530b7a)) (q (w 0x358c049841c80cf 0x1c60fe81870422 0x7f4038810f0401 0x18ba021c043007e) (w 0x81c2ee849d0b32 0x1c629389c50cf6 0x3a6c0538cff01a5 0xf4c1d986c50eda))))))))) (q (q (q (q (q (q (q (q (w 0x239458383ab0e92 0x1ce52288ed1196 0x46c2c285550459 0x12424e861f0c56) (w 0x163419186810cd2 0x5c471404983e2 0x5e47688e7103a 0x5c67c826912a1)) (q (w 0x5e6b3804901d6 0x1d60db832d04e1 0x5e3408323002e 0x50203bc3d319fd) (w 0x19d45198b3704f6 0x200c39986d50742 0x2f844d087110e7a 0x239c313890906b2))) (q (q (w 0x2400b8d6716be 0xcc2043c0070086 0xbf41628095907e 0x1f8452285f312a2) (w 0xa444f88a330cea 0x23404bc64d0fbe 0x2a632687df13e2 0x241c45c80cf0765)) (q (w 0x25c47640ad91c6 0x2b432587e117c2 0x2343f089f9142e 0x3d432587df13e2) (w 0x17cc1208072815b 0x29241a286750322 0x1f9c3ef875d13e2 0x183c05686490fc2)))) (q (q (q (w 0x5c04380090996 0x5e02180071ace 0x574158839d0889 0x322400c8a4302ae) (w 0x149413881d51622 0x1843ef89f10cee 0x1c340832301d6 0x8200cc03f0c8e)) (q (w 0x345c2578251079a 0x2432010c5031756 0x1f845228a630152 0x243a030c93b0c8e) (w 0x18457588ed056e 0x6400b800912a2 0x168c2b14009807e 0x1c0338008802f))) (q (q (w 0x30c2ae8af68033 0x9ec36a4061819e 0x243447584ad0cea 0x327c601802080e7) (w 0x3ac34088e300fe 0x4841a0402193f2 0x25440808239049a 0x1c0450b8c03007a)) (q (w 0x324401d830b0042 0x174046807312c6 0x27e439889f10d42 0x191c3f087df0fd6) (w 0x359c07585a70c1e 0x2600380090032 0x29144fc80170e91 0x1245168218802f))))) (q (q (q (q (w 0x1c07581ef0086 0x3c34080750012 0x240c380070426 0x241d680068033) (w 0x1ffc16782188043 0x149c15b8a2d171e 0x2400380430402 0x86407a80848093)) (q (w 0xd6415b8a2d07a6 0x8402484cb040e 0xfc0c380430032 0x108c15840198012) (w 0x2cdc2d48525023a 0x1c4439987bb0ffe 0x3c07581ef056e 0x45a007c213001a))) (q (q (w 0xb0c16288030f72 0xcc3ff867b0a12 0x1e82010c213042e 0x157c162850902be) (w 0x81c5cb83d31702 0x8429382010996 0x61c00c800d001e 0x84c0038217007e)) (q (w 0x1c402e400f8012 0x2f8451687830432 0x1a041008711100a 0x61c15b81d70b8a) (w 0x2f200cc0eb03de 0xd6400c863b0e42 0x19c01f8187056e 0x2400780eb03de)))) (q (q (q (w 0x17c2724007800e 0xe82004c7470962 0x27e4004400f86ee 0x6669680308013) (w 0x1600281b11635 0xe1a010c2e315e9 0x1f82019c2cb0452 0x31e4472403f8146)) (q (w 0xa021c8b51196 0x12620c834b026e 0x3f407b830f055d 0x5f42a980b702f6) (w 0xc54024405d836e 0xcd4084405f836e 0x154c02e859307ee 0x19e2f88a4680bb))) (q (q (w 0x17fc15c82bb05cd 0xb4057407192a2 0xf7c1f081cf1792 0x26c0208f3f07a6) (w 0x239c47288cb0086 0x28644fc8a75116a 0x191c3f3875d0fc2 0x69c2bc402d800e)) (q (w 0x23b445a88e719d6 0x27c43f08a1911e6 0x1c3258a730fbe 0x3a2c067801c8087) (w 0x7600388c91cfe 0x33c64f8a8d008d 0x27e44648e8b0e92 0x1f843f586a11492)))))) (q (q (q (q (q (w 0x28644af80070c96 0x11e021864b0fc2 0x7dc1ab80991d65 0xbbc1f9856705e2) (w 0x2e42c5886504ea 0x27c0d389dd1032 0x239c465802d19d6 0x28643ef88f3116a)) (q (w 0x29cc3f586a10fc2 0x17ec2a983a90c96 0x2b1400e402d800e 0x1f844fc8a490752) (w 0xdb4030401d8c96 0x11c00e802c80c3 0x2a3428882e6803b 0x1de438d8acf15c2))) (q (q (w 0x28943fb82b90576 0x76c067836d12be 0x1c00e820903de 0xb669d8904803b) (w 0x1c42594047800e 0x192c3f089f9019e 0x1c469d88b680e3 0x11c038cbd706e6)) (q (w 0x352c17640438086 0xf7c3ef89690352 0x23840748b290c96 0x7402188b511ce) (w 0x3a44b586488087 0x1c49789051192 0x29244fc8060808f 0x192c3f08a19011e)))) (q (q (q (w 0x74038804680c3 0x266410840438086 0x8240f781db0402 0x76003801d0086) (w 0x132c021c6ad11c9 0x1e6c74e4047803a 0x22ea038c0071192 0x132c03880610d5a)) (q (w 0x1d32023c01d008e 0x1c65228061959a 0x1ce169830f06b5 0x99c19681b701b5) (w 0x33c0038209081a 0x76c00e84cb03de 0x4ec09c401d808e 0x7bc753820880eb))) (q (q (w 0x11c0ed801d0422 0x33ac2bc401d800e 0x28644f8804796ae 0x23b440e87e10fbe) (w 0x184473800711e6 0x18632387e1148a 0x1e6c491803f0c95 0x7400384d9007f)) (q (w 0x2b1c030407f80c2 0x19f43f0406180fe 0x4b40ea898c80ff 0x219417783f303ee) (w 0x2162fd85530b16 0x1f8452284d91939 0x2192043c01d0c8e 0x17ec2a9808502c6))))) (q (q (q (q (w 0x2644de89228133 0x1f843ef8a451502 0x1c1d48e7f0c9a 0x21c030892f005a) (w 0x2b1c043402d800e 0x2d5c05c402d805a 0x192c3ef89f100c3 0x74267802c810f)) (q (w 0x2665f28210805b 0x280420e82df0835 0x1c10382090376 0xc943c680f08137) (w 0x200c04d82190132 0x7426c8261002e 0x1c01681ef0412 0x15fc3108af4802f))) (q (q (w 0x28644f88f3f16ae 0xfb43f087df13f2 0x2074473801d8c8e 0x191a016c00711e6) (w 0x132c016407f80fe 0xb6021801711d6 0xf34066896305f9 0x2a04745849901ce)) (q (w 0x1f7c4fc899b13e2 0x19444a887e10fce 0x21144648941125e 0x5c2658ac7000e) (w 0xfa021c4d9005a 0xb40218ac7000e 0x4c45e88294805b 0x10e29889d2807f)))) (q (q (q (w 0x123c1e483e3081d 0x16c12687730652 0x6ec5488ae08133 0x130405883cd0692) (w 0xae415d8413009e 0x93204dc217056a 0x1e84650808f160e 0x26c38886a30fee)) (q (w 0x200c5ab896305aa 0xfb456187830f5e 0x8040eb8209042e 0x34460f408f800e) (w 0x23a04dc3750a22 0x7d2047c1ef0996 0x5c04740a98a1e 0x328404c408f805a))) (q (q (w 0x2e746a9850f0fee 0x82410b80d105c2 0x35d400382bb0572 0x18743ac82090c1e) (w 0x2e5400380a30f5e 0x7bc047820704c2 0x5e016801703ae 0xb600382730411)) (q (w 0x2edc12580891e2d 0x239a044c18b03aa 0x31b414483dd00e2 0x1f7c50c89f119d6) (w 0x192428785110fc2 0x5c477881d13fe 0x542038c00711e6 0xe8c51a82cd061a))))))) (q (q (q (q (q (q (w 0x24bc01a89dd16ae 0x1e043f089f9108a 0x1f7c4f88c6d0fce 0x2cfa01ac0070c92) (w 0x1f8452280350996 0x1c00b894b0c92 0xd60388ac700e2 0xd41048ac303dd)) (q (w 0x292c3094071800e 0x12d2047c30b02e6 0xa2401283d50192 0xf341ec402580d2) (w 0x34404d84b50576 0x23a012c0250a22 0x1de40128c6d1bc2 0x1fdc0da81bd0f4a))) (q (q (w 0x200c127895f0836 0x85c038873d0f8e 0x82400b820b03de 0x39200bc007006a) (w 0xd8c1264025845e 0x1a60468362806b 0xe22038c30f0b85 0x1a241f3855517ee)) (q (w 0x251a047c58d0236 0xec204cc00717fe 0x2f1c3b583d9085e 0x2d5c20982cd0616) (w 0xdc4366409b858a 0x1f7c4f8803b049a 0x2342bf403b8c92 0x28641b280a38c6e)))) (q (q (q (w 0x2b41b386cc815b 0x27c43f3899b0fc2 0x1582056c6490fbe 0x2872057c65f04b6) (w 0x1f6093837100fa 0x35847a2814b003d 0x2bc3f586a100fa 0x1f846928a451432)) (q (w 0x27c43f3899b12c6 0x3b5205bc6490fbe 0x2ee434d880304fa 0x2f600389148177) (w 0x176a060c00711bd 0x1c49740c3800e 0x3260038922818f 0x252a066c0071281))) (q (q (w 0x1c46440cf800e 0x356003820881a3 0x251a06bc0071209 0x1c10e40d9800e) (w 0x376003884481b7 0x552071c0070475 0x1c42940e7800e 0x3be003817681d7)) (q (w 0x1e7a078c0070f35 0x1c14240f3800e 0x3fe00382f481fb 0x3b5a082c00703cd) (w 0x1c38c4109800e 0x43e003819e8217 0xc12003c00700c5 0x8d2031c5eb0122))))) (q (q (q (q (w 0x246022803f0786 0x132407d8bef01f1 0xf0c16980cb061e 0x12fa08ac1b7065a) (w 0x140c1bd41179bc2 0x28643dc865d0b52 0x46e0e986728233 0xef2005c3930015)) (q (w 0xf0c001411d836e 0x114c21d4121808a 0x21e2091c48b13fe 0x496150865f04b6) (w 0x19d2094c28902e5 0xa243ef89f102e6 0x1982021c1230086 0x1040218147029a))) (q (q (w 0x1be43f08a19024a 0x19443f48a410fce 0xc9c08e83ca8087 0x21a08ec1b7065a) (w 0x754090412398da 0x4b616d8016824b 0x2434412860f016d 0x11d411f4007800e)) (q (w 0x4de1898486816f 0x43400280a70d6d 0x60c0b687530e92 0x1654145828d1172) (w 0xec04f84cf0cee 0x349418184b9000e 0x2bc53187e91482 0x258c3f08a451432)))) (q (q (q (w 0x1f9c4cd87df13e2 0x45a01dc12d0c92 0xec056867706be 0x1a8453189630c6e) (w 0x1fac522899b13e2 0x19243f087e70fbe 0x19641cf403b8972 0xd9433b86751bc2)) (q (w 0x143c50c89f10d42 0x1f843ef87eb1e8a 0x4361af86491436 0xec08bc835121a) (w 0x157c26580f08077 0xec32487e1148a 0x4ee21c80d68077 0x49a09ec03b017a))) (q (q (w 0x3d144cd89f11a4e 0x15c3f087e70fbe 0x23d40038649186e 0x432003c90d104a) (w 0x19243f08a4514c6 0x1e01d813d000e 0x258c57380590135 0x12641628b570c12)) (q (w 0x165201dc2911336 0x49a02bc35f1bc2 0x2b402b8b571e8a 0x242404f806080af) (w 0x298c057896300ae 0x28644cd89f10d42 0x1f9c3ef87eb148a 0x45c00386490fc2)))))) (q (q (q (q (q (w 0x2a0401d895080af 0x1f9c3ef8a4513e2 0x2f406386490fc2 0x1c02b80dd019a) (w 0xee0b78550800f 0x5c0f8831f0165 0x166452808480af 0x29dc4f880471211)) (q (w 0x27e450b87df1432 0x2e8c023c64b0fc2 0x2864265805917ae 0x166003864b0fc2) (w 0x2f5c5d184cb008d 0xa0401b84ac808f 0x1f7c07789690f66 0x28243258bd70cea))) (q (q (w 0x15a42d3847109b2 0x11c02c860f000e 0x7540e18404806f 0xc7c00a4047802e) (w 0x4344884015802e 0x2a9c0914037806e 0x1f7c4f88a771212 0x28644ff865f029e)) (q (w 0x298c01b86490fc2 0x132c32487e1148a 0x166269805c806f 0x4d40bf854d0695) (w 0xf9c6f9831501ee 0x6dc547828316aa 0x1762c685fb0aa6 0xde01b8b710c91)))) (q (q (q (w 0x362030c449002d 0x2d5c06e8085012e 0x31c32587df13e2 0xaf435140978996) (w 0x192c3ef809701ae 0x25e01b80bd000e 0x25c5af84cb018d 0x318c2ca4097806e)) (q (w 0x32204dc0410222 0xdc04b80ad8d5a 0x2e0c2288888812f 0x5a4185810107aa) (w 0xa945428a33074a 0x1c00a80c10cee 0x1a843f3878101ba 0x26405e8c6d0fd6))) (q (q (w 0x19243f087df13e2 0x4ec01b8097019e 0x3e2003c037017a 0x3d416c804d03b2) (w 0x5c18f81f114a2 0xdc00380ac812f 0xde197836a800f 0x5a000c99b0001)) (q (w 0x9c6d640998686 0x38c45fd8179082e 0x15c0f88df714a2 0x9e00b82c90b1a) (w 0x2ce30283130fe9 0xffa05ec0370695 0x118c2ad8d7d0b8e 0x70c0a940ef8496))))) (q (q (q (q (w 0xfc07740f5802e 0x6543a440ef802e 0x2a457a80af05c6 0x286432e814f148a) (w 0x4b45eb86470fc2 0x1141ae808e81ef 0x3de10180f6811f 0x180a080c32d0841)) (q (w 0x75400d8121060e 0x23dc0c489508037 0x15841e983cd04b6 0x143c5eb814f0abe) (w 0x2864531865d021b 0x44632387e1148a 0x3dc08bc4d90159 0x1f6675807c8247))) (q (q (w 0x273422580a501c1 0xa343b587050cee 0x157c4d680af00b6 0x53c003833914c6) (w 0x754048405b8cba 0x3bc00d409181de 0xed4493401b807e 0x49c1f840a59252)) (q (w 0x2944ee8b571652 0x6543a9820f0156 0x2bc4a883cd0516 0x1c19c8af50abe) (w 0x1f9c4cd8a191472 0x291453187df13e2 0x143c09686470fc2 0x140c0488bd7029e)))) (q (q (q (w 0x286432e8303000e 0x6a052c6470fc2 0x23fa00dc0170596 0xa2c06f88fd076a) (w 0x26b42af80af0a22 0x28e400385030036 0x291453187df1432 0x286432e864b0fc2)) (q (w 0x15e2055c64b0fc2 0x23fc47c80af96ae 0x1ab405240df93e2 0x245c057891c814b) (w 0x96c18080bf160a 0xd5c4f88561035a 0x140c048865f002e 0x2864522800713fe))) (q (q (w 0x1f844fc8a170fbe 0x136426780918c8e 0x44403f80170642 0x1fb401740af89b2) (w 0x1ddc74d80dd160e 0x3c44f884cf018e 0x1f7c52284d90192 0x2bc06086490fc2)) (q (w 0xc7c00b402f8246 0x2fe0e18016815f 0x5a070c1c7002d 0x4b406940ef86f2) (w 0x446165801681a7 0x5a091c2fb002d 0xb2400b412785fe 0x4f651880168277)))))))) (q (q (q (q (q (q (w 0x5a09fc12d0d7d 0x370400b41419afa 0x5166fb80168287 0xb8a0a3ca51002d) (w 0x8f400b4149825a 0x53620280168297 0x5a037c06f002d 0xcc00b415183b2)) (q (w 0x860968020802f 0xd4a007c12d001d 0x7449540338ab6 0x133c017883d127a) (w 0x31b41b780b8803b 0x342c3ef89f116ae 0x2f5c32387e113f2 0xbc26780eb0173))) (q (q (w 0x49200ec01d14e6 0x1974281836901ea 0x1f7c5228a1913e2 0x5141c886470fc2) (w 0x74003802f09b2 0xc61e68030825b 0x157c2bc8675018a 0x28644f889690516)) (q (w 0x1f7c297836f148a 0x3d1440c8bd70fc2 0x24ac32380ed13a6 0x133c017883d1202) (w 0x316096801d0ad2 0x157c145803100c5 0x59c67586750dde 0x291450c89f112d2)))) (q (q (q (w 0x1f843ef8a390a1e 0x23e432789ff1e8a 0x742b484cf105a 0xc653980b8803b) (w 0x4b410180c5003a 0x2d5c14d807a803b 0x27c43508087052e 0x1f7c3f5851106de)) (q (w 0x191c4ff881917ae 0x40c46d883d1256 0xbe00e84cf005e 0x2e0c636806500a5) (w 0x1e044f886a10d5e 0x1fac28785111432 0xa943f087e70fbe 0x20b416b88d313fe))) (q (q (w 0xbc00e8031099e 0x3fc066401d80fe 0x7600e8116805f 0xc9c07782430295) (w 0x1c00dc03f0036 0xac039403180fe 0x140c099805f0202 0x3bc12189ff0066)) (q (w 0x4440db811d065a 0x286403e4033800e 0x27c43f3899b0fc2 0x298c3f586a10fbe) (w 0x27c45ab87e1148a 0xcc07586470fbe 0x10c232403f8062 0xfc49e88d71a2a))))) (q (q (q (q (w 0x1f7c4f887e70f02 0x1f845228a631432 0x7408280eb0c8e 0x1fc01880f70066) (w 0x247413c81188067 0x291419684cb159a 0xcc32687e1036e 0xfc05280aa807f)) (q (w 0x28c034893a807f 0x8c4cd89f1049a 0x1f7c285850d06de 0x2f5c57a87e10fce) (w 0xfc019864d13fe 0x363a011c0331ada 0x37c00e805b0fca 0x1f7c4b489f10f72))) (q (q (w 0x143c1b7828b0dd2 0x19740a78a4514c6 0x2f5c32387e11432 0x8c10184cb00ae) (w 0xf9c1ad40338062 0x40402281c906ba 0xfe2c681b7065a 0xfc08680af0121)) (q (w 0x291453180070066 0x1f8450c865d0a06 0x16a2019c0230c8e 0x1dc48e4043898e) (w 0x2b2a029c8c311b2 0x14c2d685a90326 0x7400383390ac2 0x132c080842300bf)))) (q (q (q (w 0x1f9c3ae87b90c1e 0x1bfc144876f0a06 0x53c019836f049a 0x286432e8bd70a1e) (w 0x191c3f08a4514c6 0x41c63140638062 0x277414d8675074a 0x230c46c8929010e)) (q (w 0x92032c9f1003a 0x37c409840107ea 0x157c02d83c5079a 0x27c41ab856900ca) (w 0x74025800712d2 0x9341c582890ea2 0x8c2048bd706de 0x1f7c3f386f90f72))) (q (q (w 0x291453187eb0d42 0x286432e850f029e 0xcc5eb86470fc2 0x19a012c0630062) (w 0x17c2af84c70896 0xe2c012801d00a6 0xa24126876f0dfe 0x183c019850f06de)) (q (w 0x298c3f3875d0f72 0x286432e814f148a 0xc45eb86470fc2 0x1f8450c865d0a0e) (w 0x7ac65c40258c8e 0xc62a98111017e 0x222019c32700e5 0x1c0118bd706ae)))))) (q (q (q (w 0xc1c0a180c28097 0x1241698c7f0052 0x14e003801d0696 0x924442833f0169) (w 0x1c08880530242 0x22c09140538a06 0x19741ab805303aa 0x444025822917ae)) (q (w 0x1f8450c8025000e 0x3dc00e80230c8e 0x36c01d404b80fe 0x404637834b0077) (w 0x740db84cb065a 0x221405e40538a06 0x724222405b8222 0x31bc22a8477083e))) (q (q (w 0xc7202fc2d30076 0x17c01b81f90722 0x444022805b1426 0x1160038503003a) (w 0x8aa02dc1110775 0x2c9401d8f1708f6 0x7dc02d8a13066e 0x74022863d03aa)) (q (w 0x5c02980070a06 0x197c1ab80f7000e 0x2864025865d004a 0x7401186470fc2) (w 0x1f8450c865d0a0e 0x178c8e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8620279120776688988386171384168471),(1,13825851550),(2,108210888677637555296215075),(3,1523833),(4,126040921081871612265316382),(5,7932942225992777613471),(6,128658296471663),(7,792319104647217761613498253316),(8,127242837066660293787238404),(9,8560329699377060315302),(10,1058472919515455657),(11,1024121),(12,14648246068979916234756),(13,132506923262042),(14,1253497),(15,11807285363036572155936),(16,4464454363601332092956),(19,72846303991416048777093289),(20,1062978720179380399),(21,71637525696214962529476771),(22,65975261560868),(23,16108011644),(24,1058472918575816867),(25,71032583202586928683958362),(26,115456363718726622977949700),(27,14966702170),(28,27918032983),(30,21475827757),(31,72846304018453589661130842),(33,109419962021667377538252869),(35,950360687787573338),(36,71032583247635570348114010),(38,13423018121),(39,36270652577777240387076114),(40,22818037837),(42,10846928737761728200743),(43,1085494517279678633),(44,71032915266505950845280346),(46,72846451641945775439945818),(48,71032915262001801730646185),(53,1540348730506412063),(54,7870486084240794602875788242157572),(55,129208120131771),(56,8781708649256080195674),(57,71032583247635570348015706),(58,4888635188481348003723186579660890),(60,222656339492894),(64,109963646517368),(65,131957099790447),(66,8892389116447519334490),(70,25636331551),(71,40047679154397336772545156822559170650),(73,13489864728),(74,1788124767417679876),(75,71939609631216373239046313),(76,8892371093251910197417),(77,63476641085252387022196280673052205081),(78,72846303995931193209331870),(79,25502392349),(80,175930249420841),(84,1024077),(86,13422788729),(87,12416639145),(88,886396200846194710691126198302),(89,8671010170416118734938),(91,4095605075811915669534),(93,90069032326927880903147564),(95,11342749859),(96,11275305000),(97,131957301805228),(99,14362312790),(100,13422788680),(101,126457461932231),(102,15436054630),(103,16107143280),(104,10201563160),(105,1243008891927830546),(106,1015928),(107,12214829110),(108,15704490090),(110,1015813),(112,11611218085),(113,16108011640),(114,927844889882189994),(115,1015844),(119,12685107373),(120,13422788677),(121,186930399240212),(122,1058448729051570339),(124,968380584794800279),(126,102262635348060),(128,120960709115994),(132,131949717741675),(133,1630435022207942698),(135,1053908290884829226),(136,1532083),(137,23893377069),(138,4888645093211473667204539299061850),(140,126038707995018467111428186),(141,68726859481179),(142,1058464122482819162),(143,574474002033274293251248373930),(146,8670960609377526235226),(147,103366039732372),(148,34156249923595400655372292),(149,8560118007651766681736),(151,873787398689087578),(152,102814874558554),(154,873787398823305306),(155,71939757236698559762972762),(156,873801142919979098),(157,1499315),(158,104466222637210),(159,14351828127814655426578),(160,13691756731),(162,127006345191593),(163,127005875314838),(164,2804103279580172009500),(165,103366643761306),(166,116010826104984),(168,6863017558368046047368),(184,8389091376),(195,12483231802),(199,68727060529193),(203,33854018603831621241389086),(209,131957033337000),(211,5838725145),(217,1396146123605008409),(219,14430134362),(229,68725584355387),(230,1517754858818732036),(234,14161297498),(235,15436021862),(237,10201530392),(239,6912663599),(244,92367030722667),(249,14362935448),(254,102266796179507),(255,6912598057),(256,14362280022),(258,33551639439835496391606276),(259,13422755912),(261,16107110512),(262,8560226109437932765352),(264,12214796342),(265,15704457322),(268,11275272232),(271,3407982),(274,47833453838358),(276,101717040758936),(291,7932973754488771240105),(294,1747438439814627332),(299,927846539149631608),(302,1914088669464338473),(304,13422755909),(309,67103316034428399917424792),(323,8855477597407708258457),(324,1769956437951479812),(326,1823999633479925764),(328,27716444195),(329,68725584134194),(331,1805985234970443780),(332,227061634875512),(337,202317723713581),(339,7010591510957722460310),(344,999920077112557658),(345,66528037527631),(355,220457316237342),(358,224855362748446),(361,999920077649821786),(362,213860246470686),(371,310772565826306066),(373,132507192090782),(382,217708537167902),(387,129206375243866),(389,215509513912350),(391,129206240960602),(392,122609976598618),(393,129206509461594),(397,14832738394),(403,14832468058),(404,1751936541212688388),(406,14967038042),(407,14966972506),(413,1724947384142487611),(419,121509659238490),(421,999920077649428570),(424,8389353545),(433,213880648065054),(455,777493448171720622391846985783),(458,12819316918),(461,8117423179728046776410),(472,1914070528260866115),(480,8389353559),(481,1058466872805679194),(483,1058459723429593178),(493,68725651243040),(501,131407411994782),(502,6912925775),(503,1071986469458436186),(521,255041944849009797557095907332),(522,13422755932),(533,66526560624665),(549,1486240109874995269),(567,235231277369251942769885536290),(568,1085496718316462281),(589,213862461562910),(594,14430134434),(597,6936818044912614621354),(607,3505286745255513014302),(630,1071984270165729319),(635,199019188805706),(669,14967038126),(704,14905428604010761609250),(714,1720424541450518558),(718,7584178250),(746,71939757254703061325463722),(795,210030746722383),(848,3547457),(864,1261025489796145174),(892,3481897),(894,3547433),(903,3473458),(904,3448882),(915,3449143),(919,3383611),(920,3416379),(922,68723436609562),(933,3219787),(943,3514697),(955,8120926281),(956,3449173),(960,3481969),(962,3449175),(978,3449189),(982,8892393620597372223599),(988,3416427),(990,3481963),(1014,23891124265),(1018,1071985919098699949),(1086,1071985916682657955),(1090,846779546229661850),(1098,11476992165),(1106,25502392411),(1192,991282),(1201,25636429871),(1216,563012083210747952),(1224,463922444840394825),(1225,1396163716932059161),(1226,3481957),(1229,3481959),(1245,1071985917487964323),(1262,27716673615),(1272,3383679),(1276,3416405),(1285,3137572),(1289,117658147291287),(1292,3416445),(1296,208915598639163),(1305,3129423),(1312,3514649),(1314,3416421),(1334,66527366266918),(1337,5),(1339,25502392379),(1342,2941285),(1347,25703252004),(1349,8389509212),(1371,8389361737),(1382,2916425),(1386,991261),(1391,598036),(1395,25636462695),(1411,2916429),(1424,210014305083486),(1425,1540282755446136857),(1449,68726859481180),(1451,25636298783),(1454,56631157776457),(1455,8120918103),(1473,202317723467817),(1482,557106),(1500,210013902397534),(1512,132507057873052),(1535,25636511851),(1537,22817759309),(1538,25636462639),(1554,153933574250504),(1558,842274297670394025),(1563,8388976681),(1566,208915598630972),(1590,25636511791),(1599,10403119253),(1600,231453036691478),(1622,62129588174889),(1640,60480052453449),(1643,25636331607),(1644,27716706391),(1653,25502392365),(1655,68727060521001),(1663,831994842449396930543895257113),(1669,22817513501),(1670,22819635229),(1671,22817677389),(1677,8389378107),(1679,25502392397),(1686,22817767491),(1704,1058458075168858268),(1706,101561870416186148748034056),(1713,47832715681817),(1727,7382851658),(1738,47832447205401),(1740,8389509179),(1743,8389378140),(1827,8389165115),(1884,68725785722939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2472829 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1f8452280f10abd 0x9600b80ac8047 0x3e201dc19308dd 0x12542648487087a) (w 0x29b4175800307be 0x154005853b094a 0xc0c0578c2d01ea 0x2e10180070222)) (q (w 0x6401e85090041 0x1a8406e80d7057e 0x1f844fc8c030fd6 0x6c101800b0c9a) (w 0x132c079400b800e 0x3040028095014e 0x1d545af80c70016 0xb3417e89510de6))) (q (q (w 0x3744b1863700f2 0x2343f3899b148a 0x1c00d87df13e2 0x5c32687e113f2) (w 0x31c2388022800b 0x33432687df19b2 0x5c003801b000a 0x1fd41a3814a800b)) (q (w 0x1cc19380ef0486 0x19dc0ea85dd0a4a 0x154c00380310cea 0x2cc072811e8017) (w 0x4740d180ef0486 0x662a981110996 0x860c28d0b074d 0x343c289877700d9)))) (q (q (q (w 0xb543c880211706 0x6406389dd16ae 0x37400580c1054a 0x31b43f586a113f2) (w 0x27c4002802f019e 0x1f843f387810fbe 0x5c00e80d10c9a 0x10ac036400b800e)) (q (w 0x300c16a80250812 0x31b4005808d0566 0x27e406e8005019e 0x27c43f387810fc2) (w 0x74068864d0fbe 0x1b040074005802e 0x2e06e818302da 0x1c241268185003d))) (q (q (w 0x19dc089800b05aa 0x1c19c82031466 0x1a843f48a4101ba 0x1f845228b070fd6) (w 0x27c400280d9180a 0x74068864d0fbe 0x132c064400b802e 0x19d433b80c70136)) (q (w 0x1f9c37c808d16ae 0x1fa452087df13e2 0x30400e80d10c9a 0x362007c0170016) (w 0x1f7c4f8800506c6 0x183c00780170c9a 0x3c56a824c801f 0x183c00580c10fda))))) (q (q (q (q (w 0x1f845228b0701ba 0xea005c0170c9a 0x42c27b8b210546 0x33c07381090abe) (w 0x1406c8c050016 0x29143dc878113e2 0x19343f087e70fbe 0x1600b80070672)) (q (w 0x4f41a681311aa1 0x1602003c1410222 0x2d5c24d400b857e 0x5e2ee84ec801f) (w 0x2d4a00cc00501a9 0x760028019001a 0x366200fc0050829 0x860028019001a))) (q (q (w 0x200c2818731071d 0x61c1af86771d72 0x8e00280190422 0x965668a7d0161) (w 0x638780010449 0x14c400082c30049 0x81c1f483ed16ba 0x40c101830309b2)) (q (w 0x1fc453b4001800a 0x133c10080010532 0x1400c818703ae 0x1de4696804e8003) (w 0x1fdc2fa85f70a5a 0xb1416180fd1d72 0xd7c1498507187a 0x9600c8005030e)))) (q (q (q (w 0x1400c8d1b030d 0xc3c0978bd0805f 0xcb408081150696 0x5941cc403b8996) (w 0xfbc25f81ed048e 0x17742fa85f70446 0x3f42e480e1055a 0xbc01d8503064e)) (q (w 0x12e4265804d02a2 0x9402381870042 0x14057800103ae 0xee68d8018805f) (w 0x2bc0ba82a70269 0xc0f68318807b 0xd2c1878a13007a 0x11c09d83c305a6))) (q (q (w 0xab43d64003815e 0x140c19380fd0b92 0x1424e85990006 0xbc01d852503e6) (w 0x401281870042 0x9aa001c00503ae 0xcb4080834b0196 0x60c25f402f836e)) (q (w 0x140c07e83db0bea 0x8c26581df005e 0xd7c25c832d036e 0x61c0eb81db004a) (w 0x6400080030422 0x358c1004023800a 0x76c00182110046 0x600281870002)))))) (q (q (q (q (q (w 0xe298852f0615 0x30dc28882890076 0x75c054820103fe 0x8e002801914e6) (w 0x13c21783cd0761 0xa443b582c50826 0x1fe43f882cd0e22 0x28842fa85310fee)) (q (w 0x169c01180fd1d72 0x2a40ff81870042 0x29cc002820103ae 0x391c00c40218032) (w 0x61c265802384c2 0x8410c4025800a 0x72c00280250002 0x640c380250402))) (q (q (w 0x4644014001800a 0x84c006802195ce 0x75c19681b70036 0x9600080050032) (w 0x7e00c8507003d 0x81a012c0250996 0x34668802f89b2 0x400d80250402)) (q (w 0x8201dc00503ae 0x8600c8275006e 0x16a45dc844b0059 0x43c3de89f104aa) (w 0x33ac1b787f90fe2 0xb600c80050426 0x29cc28785110511 0x10c257403d8032)))) (q (q (q (w 0x1fdc3fc87790f7a 0x1d2c016803d0cba 0x1400c83ed0426 0x31fc1ab8126805b) (w 0x2fc50c82b10cbe 0x75440185030846 0xdc5738a8b1afe 0xb418582750042)) (q (w 0xec0ed81a707da 0x84c00682010222 0x75c01280010036 0x2ea010c0050032) (w 0xf414687050006 0xe00c8a730a22 0x14c4297802d0615 0x7fc0548003003a))) (q (q (w 0x340108219186e 0xce40eb801b0426 0x6401282010002 0x26440174003800a) (w 0xc29381d70a0e 0x6400280250402 0x1b640048038801b 0x340ed81a7058e)) (q (w 0xce40eb85f50bee 0xc29385070002 0x1400c80250402 0x80400185270236) (w 0x600c8005004a 0x40578099004d 0x17cc01e830a8007 0x19d45198b570142))))) (q (q (q (q (w 0x1e843d589f10d42 0x2600280190402 0x42006c00f0ce9 0x1fdc2f985f10a62) (w 0x84c32e8a8b1b3e 0x3e002801914e6 0x1fe43638ceb052d 0x14444ca80a701a6)) (q (w 0x2b345ca80a915be 0x81c1308103082a 0x1400c8a7309b2 0x1cbc13f833c8023) (w 0x5ac3f8852f032e 0x1cd453b8d1b1b32 0x6c0c381fd06be 0x42b4860f0b4e))) (q (q (w 0x1400c82110402 0x3ec04e8256803b 0x40a381450132 0x33ac0e64021800a) (w 0x1d7c3fc8c2519fe 0x2a43d489951482 0x8410c8041159a 0x81c00881db0c1e)) (q (w 0x6453984cb04c2 0xe5402e4021800a 0x2da012c0010036 0x5c468d8d9902d6) (w 0x6ca013c0190e6a 0x1c9c4f8859503a2 0x1fdc3f885f3044e 0x197454580e1055a)))) (q (q (q (w 0x61c01f8503064e 0x16340128213004e 0x132c02684b903b6 0x4401082110002) (w 0x19da010c0050032 0x290437e86750136 0x1e843d487ab13e2 0x81c0108219159a)) (q (w 0x440ed84b90996 0xc9c0474021800a 0x2bc009804d0256 0x163402b81f10006) (w 0x8c0c340038002 0x14000801b010a 0x343402880348027 0x1de412e89f10d42))) (q (q (w 0x1fdc3fc87f10ffa 0x64539821314ee 0x6c409f4023800a 0x1c442b284b3014e) (w 0x19d440287a50ef2 0x347c12640258936 0x645398ceb013e 0x144050824c804f)) (q (w 0x1ff43bc86a11a1a 0xc0c01280270fee 0x86400980230426 0x8040ed81a70006) (w 0x6453980110042 0xe6c03a4025800a 0x19741ab8503027a 0xfd412b83f30cbe))))))) (q (q (q (q (q (q (w 0x162c01283c5041a 0x4c0118187093a 0x76c0d380030432 0x400880210402) (w 0x812011c0050032 0x1a8468686750142 0x1fc43fe877913e2 0x941ea80230fee)) (q (w 0xc10c8201034e 0x84c00881db0042 0x1400c8a730026 0x33ac01e876e8027) (w 0x26543af87f91aaa 0x104566850f0f52 0x4c1038261082a 0x76c30780030432))) (q (q (w 0x1400c80210022 0xb9c543800c8007 0x6467580270292 0x130400b86748027) (w 0x1c9c3c289f10612 0x1410887f70fe2 0x35fc1d78c80802f 0x3424d8329100a)) (q (w 0xb0415f8017004e 0x61c00d82131b2a 0x40d3858b1ac6 0x76c001821101d2) (w 0x29cc01082010022 0x5c009400d800a 0x600082030b1a 0x410c80091599)))) (q (q (q (w 0x143c28882c1057e 0x74109800f1b2a 0x844074800d040e 0x76c01082010006) (w 0x600c80050022 0x132c3bc8261095d 0x4283865d0fee 0x802001c019000a)) (q (w 0x400180098782 0x82a000c0050032 0x38a001c001000a 0x15a4006c001000a) (w 0x1c9c4c98092801f 0x61c0fe8a770fee 0x5402c82010422 0x4600c8005001a))) (q (q (w 0x33ac68f8b570251 0xc3fb8805013e 0xc22009c01914e6 0x1e407489930016) (w 0x1e1426c806b03b6 0x17ac2f480130e4e 0x16410082110406 0xc002800f002a)) (q (w 0x2c8c049400b801a 0x201403987850a4a 0x2c54586750a06 0x804008803103aa) (w 0x1400a821100b2 0x182005c019001a 0x5140bc83eb012e 0x204006800b028e))))) (q (q (q (q (w 0x1ba005c0050016 0x34005803103aa 0x154c05983c68017 0x95c0a2400f801a) (w 0x802008c00d000a 0x1fc44f88cd70996 0x64002800b114a 0x862005c00b003e)) (q (w 0x140c3800b19de 0x492009c0030032 0x154c2ea887d0492 0x34003831b0222) (w 0x26041ab839a802b 0xc6c00a85dd07d6 0x2c10c82a5000e 0x1400680030032))) (q (q (w 0x18142498136800f 0xe4412b803707ea 0x30a00ac005001a 0x170c09c83070056) (w 0xa4124888500e2 0x3400081110aa6 0xca00bc00d0c0e 0x90c1258229029a)) (q (w 0xdc25584d9112a 0x540c78357002e 0x4440058219000e 0x1400180190026) (w 0x132c00280190012 0xc4c4dd800e8013 0x752007c00d0c0a 0x12ac01b80490496)))) (q (q (q (w 0x95c0c78357002e 0x1c55b8503001e 0x4c088800b0432 0xc00c8009040e) (w 0x241038351000a 0x84a003c0050032 0x3662004c007000a 0x1400381870106)) (q (w 0x982005c0190002 0x240028cad0996 0x46410f400f8006 0x3c10c80110622) (w 0x640058083036e 0x40038009000a 0x2b341438206801f 0x108c15887a51426))) (q (q (w 0x2ffc2ce8503100a 0x51c008832f1516 0x14005800f0106 0xc0048001001a) (w 0xc0f480070032 0x81a005c0050012 0x8043d28acd0996 0x2c45283c10fee)) (q (w 0x2ffa005c019000a 0x2400080830676 0x1c00c8003000a 0x8dc0c98a0a801b) (w 0xa34255870504ea 0x16ac1ab8371045e 0x28643dc8ceb0cbe 0x2a2c2ce8803089a)))))) (q (w 0x340c381110cea 0x24001800b0106 0x1c000801914e6 0xa) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h41 h42 h44 h48 h49 h50 h52 h54 h58 h59 h61 h63 h64 h108 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u96 := (R u32 Z1587 32)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472829 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,Z950,Z1795,Z2838⟩,⟨⟨(R u71 Z308 71),Z3980,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1129 7),(R u71 Z2002 71),(R u112 Z3304 112)⟩,⟨⟨Z524,Z4073,Z524,Z524⟩,(R Z1321 u122 122),(R Z2328 u125 125),Z3519⟩,⟨Z739,Z1517,Z2643,Z3716⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3909,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z995,Z1848,Z2890⟩,⟨⟨Z368,Z4004,Z368,Z368⟩,Z1176,(R u121 Z2102 121),Z3339⟩,⟨⟨Z590,Z4110,Z590,Z590⟩,Z1404,(R u112 Z2371 112),Z3570⟩,⟨(R u65 Z828 65),(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),(R Z2696 u114 114),Z3775⟩⟩,⟨⟨⟨Z161,Z3933,Z161,Z161⟩,Z1037,Z1895,(R u121 Z2944 121)⟩,⟨⟨Z422,Z4026,Z422,Z422⟩,(R u57 Z1232 57),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3388⟩,⟨⟨(R u6 Z635 6),Z4156,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1452 u31 31) u61 61),Z2421,Z3617⟩,⟨Z872,(R u65 Z1685 65),(R Z2751 u125 125),Z3824⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3956,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1089 70),(R u70 Z1950 70),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z477,Z4048,Z477,Z477⟩,Z1277,Z2276,Z3471⟩,⟨(R u70 Z677 70),Z1487,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u54 54) u58 58),Z3660⟩,⟨Z919,Z1748,(R u63 Z2808 63),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,Z957,Z1799,(R Z2856 u127 127)⟩,⟨⟨(R u71 Z312 71),Z3984,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),Z2011,Z3318⟩,⟨⟨Z538,Z4080,Z538,Z538⟩,(R (R (R Z1347 u28 28) u31 31) u59 59),(R u42 Z2336 42),Z3545⟩,⟨(R u112 Z769 112),(R Z1529 u96 96),Z2678,Z3722⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3915,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1001,Z1869,Z2897⟩,⟨⟨(R u1 Z379 1),Z4008,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1193,(R u121 Z2109 121),Z3353⟩,⟨⟨Z609,Z4127,Z609,Z609⟩,Z1411,Z2395,Z3577⟩,⟨(R u65 Z837 65),Z1640,(R (R (R Z2721 u49 49) u54 54) u61 61),Z3782⟩⟩,⟨⟨⟨Z187,Z3940,Z187,Z187⟩,Z1045,Z1905,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u42 Z431 42),Z4030,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u121 Z1246 121),(R Z2222 u123 123),Z3427⟩,⟨⟨(R u6 Z648 6),Z4162,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1468,(R u112 (R u108 Z2472 108) 112),Z3621⟩,⟨(R Z894 u114 114),(R u50 Z1696 50),Z2783,Z3828⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3962,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1097 70),(R u7 Z1967 7),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z484,Z4054,Z484,Z484⟩,(R (R Z1293 u28 28) u58 58),Z2306,Z3491⟩,⟨(R u7 Z695 7),(R u32 Z1492 32),Z2594,Z3668⟩,⟨Z926,Z1754,(R u63 Z2814 63),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3900,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z975 u28 28) u52 52),(R (R Z1823 u44 44) u52 52),Z2869⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3988,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u112 Z2039 112),Z3323⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4086,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1360,(R u42 Z2348 42),Z3555⟩,⟨(R u1 Z795 1),Z1571,Z2682,Z3742⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3921,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1013,Z1880,Z2907⟩,⟨⟨(R u65 Z399 65),Z4012,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1213 u96 96),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),Z3375⟩,⟨⟨Z616,Z4134,Z616,Z616⟩,Z1421,(R u63 Z2401 63),Z3591⟩,⟨(R u50 Z849 50),(R (R Z1661 u41 41) u49 49),Z2729,Z3787⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3945,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1057,(R u6 Z1920 6),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u42 Z440 42),Z4036,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u121 Z1255 121),(R u108 Z2257 108),Z3437⟩,⟨Z656,(R Z1478 u125 125),(R u112 Z2485 112),Z3644⟩,⟨Z898,(R u50 Z1705 50),Z2794,Z3833⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3970,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1103 70),(R u7 Z1976 7),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z503,Z4060,Z503,Z503⟩,Z1307,Z2313,Z3501⟩,⟨(R u71 Z720 71),(R u32 Z1497 32),(R (R Z2617 u49 49) u52 52),Z3691⟩,⟨Z933,Z1769,(R u63 Z2820 63),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3905,(R u65 Z33 65),(R u65 Z33 65)⟩,Z982,(R u108 Z1833 108),(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3996,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,Z2049,Z3331⟩,⟨⟨(R u108 Z569 108),Z4104,(R u108 Z569 108),(R u108 Z569 108)⟩,(R Z1372 u123 123),(R u112 Z2359 112),Z3564⟩,⟨(R u1 Z806 1),(R (R Z1584 u96 96) u127 127),Z2692,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3929,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1027 u5 5),Z1886,Z2911⟩,⟨⟨(R u65 Z411 65),Z4018,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1225 57),Z2170,Z3382⟩,⟨⟨Z625,Z4138,Z625,Z625⟩,Z1428,(R u112 Z2412 112),Z3613⟩,⟨(R u50 Z858 50),(R u65 Z1679 65),Z2745,Z3803⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3950,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1071 6),(R u70 Z1941 70),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,(R u121 Z1261 121),(R u112 (R u108 Z2267 108) 112),Z3446⟩,⟨(R u70 Z668 70),(R u32 Z1482 32),(R u121 Z2531 121),Z3653⟩,⟨Z905,(R (R Z1743 u106 106) u114 114),(R Z2804 u114 114),Z3840⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3974,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1116 7),(R u71 Z1991 71),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z516,Z4067,Z516,Z516⟩,(R Z1317 u122 122),(R Z2323 u125 125),Z3512⟩,⟨(R u71 Z729 71),Z1512,Z2624,Z3710⟩,⟨Z942,Z1784,Z2829,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R u1 Z16 1),(R u1 Z16 1)⟩,Z951,Z1796,Z2839⟩,⟨⟨(R u71 Z309 71),Z3981,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1139 71),(R u71 Z2003 71),(R u112 Z3307 112)⟩,⟨⟨Z527,Z4074,Z527,Z527⟩,Z1322,Z2329,Z3521⟩,⟨(R u32 Z745 32),Z1525,(R Z2644 u123 123),Z3718⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3910,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z998,Z1852,Z2891⟩,⟨⟨(R u1 Z370 1),Z4005,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1178 32),(R u121 Z2104 121),Z3341⟩,⟨⟨Z599,Z4111,Z599,Z599⟩,Z1405,(R Z2380 u106 106),Z3572⟩,⟨(R u65 Z830 65),(R (R u32 (R Z1611 u31 31) 32) u64 64),(R Z2697 u114 114),Z3776⟩⟩,⟨⟨⟨Z162,Z3934,Z162,Z162⟩,Z1039,(R Z1900 u69 69),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z424,Z4027,Z424,Z424⟩,(R u57 Z1234 57),(R (R Z2195 u44 44) u59 59),Z3390⟩,⟨⟨(R u6 Z638 6),Z4158,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1457,(R Z2434 u127 127),Z3618⟩,⟨Z873,Z1687,(R Z2752 u125 125),Z3825⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3959,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1091 70),(R u70 Z1951 70),Z3198⟩,⟨⟨Z478,Z4049,Z478,Z478⟩,Z1286,(R (R Z2297 u41 41) u61 61),Z3472⟩,⟨(R u70 Z679 70),Z1488,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3661⟩,⟨Z921,Z1749,Z2810,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3896,(R u65 Z22 65),(R u65 Z22 65)⟩,Z963,Z1800,(R Z2857 u127 127)⟩,⟨⟨(R u71 Z313 71),Z3985,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),Z2023,Z3319⟩,⟨⟨(R Z548 u28 28),Z4081,(R Z548 u28 28),(R Z548 u28 28)⟩,Z1353,Z2337,Z3546⟩,⟨(R u112 Z778 112),(R Z1530 u96 96),Z2679,Z3724⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3916,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1002,(R Z1874 u5 5),Z2901⟩,⟨⟨(R u1 Z382 1),Z4009,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1196,(R Z2112 u106 106),Z3357⟩,⟨⟨Z610,Z4128,Z610,Z610⟩,Z1415,(R u63 Z2396 63),Z3578⟩,⟨Z840,(R u1 Z1644 1),(R (R (R Z2722 u49 49) u54 54) u61 61),Z3783⟩⟩,⟨⟨⟨Z188,Z3941,Z188,Z188⟩,Z1048,(R u6 Z1912 6),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z433,Z4032,Z433,Z433⟩,(R u121 Z1249 121),(R u112 (R u108 Z2254 108) 112),Z3432⟩,⟨⟨(R u6 Z650 6),Z4163,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1471,(R u112 (R u108 Z2473 108) 112),Z3625⟩,⟨(R Z895 u114 114),(R u50 Z1699 50),Z2787,Z3829⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3967,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1099 70),(R u7 Z1968 7),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z490,Z4057,Z490,Z490⟩,(R (R Z1295 u28 28) u58 58),Z2307,Z3495⟩,⟨(R u7 Z701 7),(R u32 Z1493 32),Z2613,Z3670⟩,⟨Z928,Z1760,(R u63 Z2815 63),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3901,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z976 u28 28) u52 52),(R (R Z1824 u44 44) u52 52),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3991,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R u112 Z2042 112),Z3325⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4087,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1365,(R Z2353 u48 48),Z3559⟩,⟨(R u1 Z798 1),Z1572,Z2683,Z3745⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3922,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,Z1881,Z2908⟩,⟨⟨(R u65 Z403 65),Z4015,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1216,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3376⟩,⟨⟨Z618,Z4135,Z618,Z618⟩,(R Z1422 u96 96),(R Z2404 u48 48),Z3593⟩,⟨Z850,(R u65 Z1670 65),Z2730,Z3789⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3946,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1060 6),(R u6 Z1923 6),(R u108 Z3095 108)⟩,⟨⟨Z442,Z4038,Z442,Z442⟩,(R u121 Z1257 121),(R u108 Z2258 108),Z3439⟩,⟨(R u70 Z661 70),(R Z1479 u125 125),(R u121 Z2525 121),Z3645⟩,⟨Z900,(R u50 (R u42 Z1707 42) 50),(R Z2800 u114 114),Z3835⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3971,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1105,(R u7 Z1977 7),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z506,Z4061,Z506,Z506⟩,Z1309,Z2315,Z3505⟩,⟨(R u71 Z723 71),Z1499,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3696⟩,⟨Z935,Z1775,(R u63 Z2821 63),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3906,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z986,Z1837,Z2886⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3997,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1168 32),(R u112 Z2051 112),Z3333⟩,⟨⟨Z574,Z4107,Z574,Z574⟩,(R Z1373 u123 123),Z2363,Z3566⟩,⟨(R u1 Z809 1),(R (R Z1585 u96 96) u127 127),Z2693,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3930,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,Z1889,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z412 65),Z4020,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1226 57),Z2188,Z3384⟩,⟨⟨(R Z627 u69 69),Z4153,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1433,(R u112 Z2413 112),Z3614⟩,⟨(R u50 Z860 50),(R u65 Z1681 65),(R Z2747 u125 125),Z3805⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3951,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1074 6),(R u70 Z1944 70),Z3158⟩,⟨⟨(R Z469 u106 106),Z4044,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1269,(R u112 (R u108 Z2268 108) 112),Z3456⟩,⟨(R u70 Z670 70),(R u32 Z1483 32),(R u121 Z2532 121),Z3654⟩,⟨Z907,(R (R Z1744 u106 106) u114 114),(R Z2805 u114 114),Z3841⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3975,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1120 7),(R u71 Z1994 71),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩,⟨⟨Z519,Z4068,Z519,Z519⟩,(R Z1318 u122 122),(R Z2325 u125 125),Z3514⟩,⟨(R u71 Z730 71),Z1513,Z2627,Z3712⟩,⟨Z945,Z1786,Z2833,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,Z952,Z1797,Z2844⟩,⟨⟨(R u71 Z310 71),Z3982,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1142 71),(R u71 Z2004 71),(R (R Z3312 u96 96) u127 127)⟩,⟨⟨Z528,Z4075,Z528,Z528⟩,(R (R (R Z1344 u28 28) u31 31) u59 59),(R u42 Z2334 42),Z3524⟩,⟨(R u32 Z751 32),Z1526,(R Z2645 u123 123),Z3719⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3911,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z999,Z1860,Z2892⟩,⟨⟨(R u1 Z373 1),Z4006,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1181 32),(R u121 Z2106 121),Z3351⟩,⟨⟨(R Z601 u5 5),Z4123,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1409,Z2382,Z3574⟩,⟨(R u65 Z832 65),(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),(R Z2699 u114 114),Z3778⟩⟩,⟨⟨⟨Z163,Z3935,Z163,Z163⟩,Z1041,(R Z1901 u69 69),Z3052⟩,⟨⟨(R u42 Z425 42),Z4028,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u57 Z1235 57),(R u108 Z2198 108),Z3412⟩,⟨⟨(R u6 Z644 6),Z4159,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1460,(R u112 (R u108 Z2466 108) 112),Z3619⟩,⟨Z876,Z1693,Z2781,Z3826⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3960,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1093 70),Z1952,Z3199⟩,⟨⟨Z480,Z4051,Z480,Z480⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2299 u41 41) u61 61),Z3488⟩,⟨Z686,Z1490,(R (R (R u50 (R Z2566 u49 49) 50) u54 54) u58 58),Z3663⟩,⟨Z924,Z1751,(R u63 Z2811 63),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3897,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z973 u28 28) u52 52),Z1803,(R Z2858 u127 127)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3986,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1150 71),(R Z2033 u48 48),Z3320⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4084,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1354,Z2339,Z3550⟩,⟨(R Z786 u96 96),(R Z1531 u96 96),Z2680,Z3733⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3919,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1003,(R Z1875 u5 5),Z2904⟩,⟨⟨(R u1 Z385 1),Z4010,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1202,(R u42 Z2135 42),Z3372⟩,⟨⟨Z612,Z4129,Z612,Z612⟩,Z1416,(R u63 Z2398 63),Z3579⟩,⟨Z845,(R u1 Z1647 1),(R (R (R Z2725 u49 49) u54 54) u61 61),Z3784⟩⟩,⟨⟨⟨Z189,Z3942,Z189,Z189⟩,(R Z1051 u69 69),(R u6 Z1914 6),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u42 Z434 42),Z4033,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u121 Z1251 121),(R u112 (R u108 Z2255 108) 112),Z3433⟩,⟨⟨(R u6 Z651 6),Z4165,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1476 u125 125),(R u112 (R u108 Z2474 108) 112),Z3627⟩,⟨(R Z896 u114 114),(R u50 (R u42 Z1701 42) 50),Z2788,Z3830⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3968,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1100 70),(R u7 Z1971 7),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z493,Z4058,Z493,Z493⟩,Z1297,Z2309,Z3498⟩,⟨(R u7 Z704 7),(R u32 Z1494 32),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3689⟩,⟨Z929,Z1763,(R u63 Z2817 63),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z977 u28 28) u52 52),(R (R Z1825 u44 44) u52 52),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3992,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R u112 Z2045 112),Z3327⟩,⟨⟨(R u108 Z557 108),Z4088,(R u108 Z557 108),(R u108 Z557 108)⟩,(R Z1370 u123 123),(R u112 Z2357 112),Z3560⟩,⟨(R u1 Z800 1),(R (R Z1582 u96 96) u127 127),Z2690,Z3749⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1022,Z1883,Z2909⟩,⟨⟨(R u65 Z405 65),Z4016,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1220 57),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3378⟩,⟨⟨Z619,Z4136,Z619,Z619⟩,(R Z1426 u96 96),(R u112 Z2409 112),Z3596⟩,⟨(R u50 Z854 50),(R u65 Z1673 65),Z2736,Z3791⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3947,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u6 Z1063 6),(R u70 Z1935 70),(R u108 Z3097 108)⟩,⟨⟨Z450,Z4039,Z450,Z450⟩,(R u121 Z1258 121),(R u108 Z2259 108),Z3441⟩,⟨(R u70 Z664 70),(R Z1480 u125 125),(R u121 Z2528 121),Z3651⟩,⟨Z902,(R u50 (R u42 Z1710 42) 50),(R Z2801 u114 114),Z3837⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3972,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1110,(R u7 Z1978 7),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z510,Z4063,Z510,Z510⟩,Z1312,Z2317,Z3509⟩,⟨(R u71 Z726 71),Z1500,(R (R Z2619 u52 52) u59 59),Z3707⟩,⟨Z937,Z1778,(R u63 Z2823 63),Z3875⟩⟩⟩,⟨⟨⟨⟨Z35,Z3907,Z35,Z35⟩,Z988,(R u108 Z1839 108),Z2887⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3998,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1172 32),(R u112 Z2054 112),Z3335⟩,⟨⟨Z580,Z4108,Z580,Z580⟩,(R Z1374 u123 123),Z2365,Z3568⟩,⟨(R u65 Z821 65),(R u32 (R (R Z1608 u28 28) u31 31) 32),(R Z2694 u114 114),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3931,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1034,Z1890,(R u121 Z2942 121)⟩,⟨⟨Z417,Z4022,Z417,Z417⟩,(R u57 Z1229 57),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3385⟩,⟨⟨(R Z628 u69 69),Z4154,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1450 u31 31) u61 61),(R u112 Z2415 112),Z3615⟩,⟨(R u50 Z863 50),(R u65 Z1682 65),(R Z2748 u125 125),Z3806⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3952,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1079 u54 54),(R u70 Z1947 70),(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z473 u106 106),Z4045,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1274,(R u108 Z2269 108),Z3469⟩,⟨(R u70 Z673 70),(R u32 Z1484 32),(R Z2537 u114 114),Z3656⟩,⟨Z913,(R (R Z1745 u106 106) u114 114),Z2806,Z3854⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3976,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1122 7),(R u71 Z1997 71),Z3301⟩,⟨⟨Z521,Z4071,Z521,Z521⟩,(R Z1319 u122 122),(R Z2326 u125 125),Z3515⟩,⟨(R u71 Z732 71),Z1514,(R Z2641 u123 123),Z3713⟩,⟨Z947,Z1789,Z2835,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3884,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,Z1798,Z2845⟩,⟨⟨(R u71 Z311 71),Z3983,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),Z2005,Z3317⟩,⟨⟨Z532,Z4078,Z532,Z532⟩,(R (R (R Z1345 u28 28) u31 31) u59 59),(R u42 Z2335 42),Z3531⟩,⟨(R Z761 u48 48),(R Z1528 u96 96),(R Z2646 u123 123),Z3721⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3912,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1000,Z1866,Z2896⟩,⟨⟨(R u1 Z376 1),Z4007,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1186,(R u121 Z2107 121),Z3352⟩,⟨⟨(R Z602 u5 5),Z4126,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1410,(R u63 Z2394 63),Z3575⟩,⟨(R u65 Z834 65),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2700,Z3780⟩⟩,⟨⟨⟨Z164,Z3936,Z164,Z164⟩,Z1043,(R Z1902 u69 69),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u42 Z428 42),Z4029,(R u42 Z428 42),(R u42 Z428 42)⟩,Z1237,Z2209,Z3417⟩,⟨⟨(R u6 Z647 6),Z4160,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1462,(R u112 (R u108 Z2467 108) 112),Z3620⟩,⟨Z882,(R u42 Z1695 42),Z2782,Z3827⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3961,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1095 70),(R u7 Z1965 7),Z3204⟩,⟨⟨Z481,Z4053,Z481,Z481⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2302 u41 41) u61 61),Z3489⟩,⟨(R u7 Z688 7),Z1491,(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3665⟩,⟨Z925,Z1752,Z2813,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z974 u52 52),(R (R Z1820 u44 44) u52 52),Z2859⟩,⟨⟨Z315,Z3987,Z315,Z315⟩,(R u71 Z1152 71),(R Z2035 u48 48),Z3321⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4085,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1356,(R u42 Z2346 42),Z3553⟩,⟨Z792,(R Z1533 u96 96),Z2681,Z3735⟩⟩,⟨⟨⟨Z88,Z3920,Z88,Z88⟩,Z1004,(R Z1876 u5 5),Z2906⟩,⟨⟨(R u65 Z396 65),Z4011,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1210 u96 96),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3373⟩,⟨⟨Z613,Z4130,Z613,Z613⟩,Z1417,(R u63 Z2399 63),Z3589⟩,⟨Z847,(R u1 Z1653 1),Z2727,Z3786⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3944,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1053 u69 69),(R u6 Z1918 6),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u42 Z437 42),Z4034,(R u42 Z437 42),(R u42 Z437 42)⟩,(R u121 Z1252 121),(R u112 (R u108 Z2256 108) 112),Z3434⟩,⟨(R u6 Z653 6),(R Z1477 u125 125),(R u112 (R u108 Z2479 108) 112),Z3642⟩,⟨(R Z897 u114 114),(R u42 Z1704 42),Z2793,Z3831⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3969,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1102 70),(R u7 Z1973 7),(R Z3208 u125 125)⟩,⟨⟨Z495,Z4059,Z495,Z495⟩,Z1306,Z2311,Z3500⟩,⟨(R u71 Z714 71),(R u32 Z1496 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3690⟩,⟨Z931,Z1768,Z2819,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,Z981,Z1832,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3995,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R u112 Z2048 112),Z3328⟩,⟨⟨(R u108 Z562 108),Z4103,(R u108 Z562 108),(R u108 Z562 108)⟩,(R Z1371 u123 123),(R u112 Z2358 112),Z3563⟩,⟨(R u1 Z804 1),(R (R Z1583 u96 96) u127 127),Z2691,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3928,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1025 u5 5),Z1884,Z2910⟩,⟨⟨(R u65 Z409 65),Z4017,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1223 57),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3380⟩,⟨⟨Z622,Z4137,Z622,Z622⟩,(R Z1427 u96 96),(R u112 Z2410 112),Z3602⟩,⟨Z856,(R u65 Z1676 65),Z2742,Z3801⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3948,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1069 6),(R u70 Z1940 70),(R u108 Z3098 108)⟩,⟨⟨Z453,Z4042,Z453,Z453⟩,(R u121 Z1260 121),(R u112 (R u108 Z2266 108) 112),Z3443⟩,⟨(R u70 Z667 70),Z1481,(R u121 Z2529 121),Z3652⟩,⟨Z903,Z1720,(R Z2802 u114 114),Z3839⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3973,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1113 7),(R u71 Z1988 71),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z513,Z4065,Z513,Z513⟩,Z1316,Z2320,Z3510⟩,⟨(R u71 Z727 71),Z1506,Z2623,Z3708⟩,⟨Z939,Z1780,(R u63 Z2824 63),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3908,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z990,(R u108 Z1842 108),Z2888⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4003,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1174 32),Z2060,Z3337⟩,⟨⟨Z587,Z4109,Z587,Z587⟩,Z1403,(R u112 Z2369 112),Z3569⟩,⟨(R u65 Z824 65),(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R Z2695 u114 114),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3932,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1035,Z1892,(R u121 Z2943 121)⟩,⟨⟨Z421,Z4023,Z421,Z421⟩,(R u57 Z1231 57),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3386⟩,⟨⟨Z633,Z4155,Z633,Z633⟩,(R (R Z1451 u31 31) u61 61),Z2419,Z3616⟩,⟨Z866,(R u65 Z1684 65),(R Z2750 u125 125),Z3823⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3955,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1086 70),(R u70 Z1949 70),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64)⟩,⟨⟨Z474,Z4046,Z474,Z474⟩,Z1275,(R u108 (R Z2273 u106 106) 108),Z3470⟩,⟨(R u70 Z676 70),(R u32 Z1485 32),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u54 54) u58 58),Z3658⟩,⟨Z916,Z1746,Z2807,Z3858⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3979,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1126 7),(R u71 Z2000 71),(R u112 Z3302 112)⟩,⟨⟨Z522,Z4072,Z522,Z522⟩,(R Z1320 u122 122),(R Z2327 u125 125),Z3517⟩,⟨Z735,Z1516,(R Z2642 u123 123),Z3715⟩,⟨Z948,Z1794,Z2836,Z3880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
