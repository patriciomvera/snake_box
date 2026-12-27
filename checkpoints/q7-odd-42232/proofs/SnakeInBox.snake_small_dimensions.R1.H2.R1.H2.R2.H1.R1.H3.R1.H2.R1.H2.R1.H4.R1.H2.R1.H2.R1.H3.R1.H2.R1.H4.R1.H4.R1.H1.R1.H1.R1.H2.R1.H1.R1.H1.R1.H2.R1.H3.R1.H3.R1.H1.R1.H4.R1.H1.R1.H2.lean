import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2102529 : Store4 := (node (node (node (node (node (lf 286739) (lf 3691405347) (lf 1925227) (lf 14228185172)) (node (lf 1450129) (lf 1548445) (lf 17248919773) (lf 136353669906516)) (node (lf 120409073885339) (lf 12175256455500821782594) (lf 3277083) (lf 120409073885339)) (node (lf 100616656707747) (lf 136903762043093) (lf 3391851) (lf 100616656707747))) (node (node (lf 565253) (lf 105015777091735) (lf 15906726061) (lf 12215001142)) (node (lf 10182728842672787832836) (lf 140200551866543) (lf 140203706269886) (lf 10182728842672787832836)) (node (lf 14832607389) (lf 15906611405) (lf 3178809) (lf 14832607389)) (node (lf 8560081976655523119240) (lf 122060556427466) (lf 3408249) (lf 8560081976655523119240))) (node (node (lf 756683911430455428) (lf 66524279021593) (lf 17114718415) (lf 100065759117336)) (node (lf 84023517546408279781031942) (lf 5033746499) (lf 3514795) (lf 84023517546408279781031942)) (node (lf 2214846493) (lf 114912791199888) (lf 3342667) (lf 2214846493)) (node (lf 3288703013) (lf 1144036915530023070) (lf 1106053) (lf 3288703013))) (node (node (lf 1433745) (lf 11584834534455804051482) (lf 679987) (lf 119858981978166)) (node (lf 10330428900450345582600) (lf 5839118407) (lf 3178773) (lf 10330428900450345582600)) (node (lf 1400995) (lf 119311307415701) (lf 3375457) (lf 1400995)) (node (lf 3154468903) (lf 23891312676) (lf 15435874309) (lf 3154468903)))) (node (node (node (lf 1597573) (lf 12684927125) (lf 1630363545496281162) (lf 14630838362)) (node (lf 1812111379) (lf 4228341791) (lf 17181802684) (lf 128657222615126)) (node (lf 981886983952629915) (lf 129207314800843) (lf 3408169) (lf 981886983952629915)) (node (lf 127005875364007) (lf 119311374647448) (lf 3285391) (lf 127005875364007))) (node (node (lf 1613957) (lf 101167352037526) (lf 69826438324327) (lf 14362001425)) (node (lf 10537345173) (lf 860289795624386718) (lf 2105593) (lf 10537345173)) (node (lf 2080595991) (lf 7449747535) (lf 3350935) (lf 2080595991)) (node (lf 58827831894059) (lf 14832853205) (lf 3506553) (lf 58827831894059))) (node (node (lf 1286289) (lf 16711622839) (lf 16040960233) (lf 126454038577176)) (node (lf 118209782161559) (lf 1630403) (lf 3178765) (lf 118209782161559)) (node (lf 270361) (lf 5704933395) (lf 3473749) (lf 270361)) (node (lf 7315234853) (lf 23622975520) (lf 10200743941) (lf 7315234853))) (node (node (lf 1695879) (lf 104466222637226) (lf 25233924152) (lf 139650191573046)) (node (lf 6789122479188201341064) (lf 56630687948871) (lf 3162391) (lf 6789122479188201341064)) (node (lf 10773096719422698307588) (lf 120960574849172) (lf 3514795) (lf 10773096719422698307588)) (node (lf 16040468655) (lf 196819964190790) (lf 17046683653) (lf 16040468655)))) (node (node (node (lf 1335443) (lf 12617810068) (lf 16040943787) (lf 16644104312)) (node (lf 3422740499) (lf 8523341871) (lf 25636626542) (lf 136354072559706)) (node (lf 10537361557) (lf 7315497035) (lf 3260715) (lf 10537361557)) (node (lf 22542605918217) (lf 1794139) (lf 3359091) (lf 22542605918217))) (node (node (lf 581639) (lf 3825655849) (lf 69826438291535) (lf 15435874321)) (node (lf 1237015) (lf 4228259873) (lf 3219847) (lf 1237015)) (node (lf 10805829783) (lf 14966989007) (lf 3522881) (lf 10805829783)) (node (lf 102816082665643) (lf 14832803997) (lf 3416479) (lf 102816082665643))) (node (node (lf 1417349) (lf 16711622825) (lf 17248886993) (lf 102265856147496)) (node (lf 7895918115861830975622) (lf 630853) (lf 3293453) (lf 7895918115861830975622)) (node (lf 2886000675) (lf 6107586579) (lf 3473751) (lf 2886000675)) (node (lf 15906250925) (lf 1892547) (lf 12214902838) (lf 15906250925))) (node (node (lf 927837191354318982) (lf 1548349) (lf 25233924152) (lf 126456320278586)) (node (lf 7969822190145161560200) (lf 5436399625) (lf 3375385) (lf 7969822190145161560200)) (node (lf 774711505958748292) (lf 1540278906820018198) (lf 3457381) (lf 774711505958748292)) (node (lf 16040452263) (lf 15638257863) (lf 10200743943) (lf 16040452263)))) (node (node (node (lf 1089541) (lf 11437260579666835947558) (lf 7315742765) (lf 10201735192)) (node (lf 84672462880915) (lf 69823216672799) (lf 210015244632126) (lf 139653412798566)) (node (lf 12684894365) (lf 14832738507) (lf 3408183) (lf 12684894365)) (node (lf 10920724719606218145800) (lf 190221619118106) (lf 3506547) (lf 10920724719606218145800))) (node (node (lf 1630343) (lf 66524279136297) (lf 17114718443) (lf 16644186232)) (node (lf 47832447000599) (lf 1441185969645944864) (lf 3350935) (lf 47832447000599)) (node (lf 14966579355) (lf 1712209) (lf 3457353) (lf 14966579355)) (node (lf 837765199746654370) (lf 122610245099679) (lf 3441023) (lf 837765199746654370))) (node (node (lf 918828892453732484) (lf 1531963) (lf 1071986469257216176) (lf 139649252048936)) (node (lf 18143619768329) (lf 112163408068740) (lf 3244303) (lf 18143619768329)) (node (lf 11476967587) (lf 186922681647124) (lf 3391835) (lf 11476967587)) (node (lf 1433647) (lf 128658297077922) (lf 14362001413) (lf 1433647))) (node (node (lf 401425) (lf 12685107357) (lf 140754200363224) (lf 117661971955796)) (node (lf 50031738740763) (lf 1663051) (lf 3522841) (lf 50031738740763)) (node (lf 30239724216359) (lf 122060287959238) (lf 3424615) (lf 30239724216359)) (node (lf 3288703017) (lf 16712016103) (lf 12214255623) (lf 3288703017))))) (node (node (node (node (lf 9518817198302440767492) (lf 3959840803) (lf 61030211084363) (lf 14362001415)) (node (lf 1712273) (lf 1564735) (lf 17248788669) (lf 139652204838996)) (node (lf 120409073868947) (lf 12175328513094859710530) (lf 3522851) (lf 120409073868947)) (node (lf 100617059377319) (lf 119311441764505) (lf 3178861) (lf 100617059377319))) (node (node (lf 1122437) (lf 105015642742935) (lf 1941709) (lf 12483436602)) (node (lf 10182981046450943836164) (lf 140200551866527) (lf 17249067257) (lf 10182981046450943836164)) (node (lf 1302559) (lf 8707854109071898132676) (lf 3391803) (lf 1302559)) (node (lf 8560118009301034107016) (lf 122060556427418) (lf 3424633) (lf 8560118009301034107016))) (node (node (lf 368657) (lf 11511308765289750265880) (lf 17114718383) (lf 102264782405656)) (node (lf 100615582834835) (lf 13624713411) (lf 3547567) (lf 100615582834835)) (node (lf 270367) (lf 5839167571) (lf 3375445) (lf 270367)) (node (lf 4094042157) (lf 1144036915261587614) (lf 1187845) (lf 4094042157))) (node (node (lf 1695889) (lf 11584834534455803985946) (lf 24830951474) (lf 126456051843126)) (node (lf 119307280507029) (lf 6912860231) (lf 3227925) (lf 119307280507029)) (node (lf 1351717) (lf 120960776315076) (lf 3408225) (lf 1351717)) (node (lf 7449468967) (lf 195720318058532) (lf 15436128358) (lf 7449468967)))) (node (node (node (lf 1204359) (lf 12617973924) (lf 1630363545496281130) (lf 15435874311)) (node (lf 3422724115) (lf 8523341883) (lf 17181671612) (lf 136353804124246)) (node (lf 1946378261) (lf 981897982156300482) (lf 3424553) (lf 1946378261)) (node (lf 8486285992611741450374) (lf 1117012018962530456) (lf 3309935) (lf 8486285992611741450374))) (node (node (lf 73735) (lf 855785096552431766) (lf 61030076833871) (lf 14362484822)) (node (lf 14295441557) (lf 1144019321196232862) (lf 3162371) (lf 14295441557)) (node (lf 4228112411) (lf 5302214727) (lf 3375425) (lf 4228112411)) (node (lf 58827831861283) (lf 14832853197) (lf 3539321) (lf 58827831861283))) (node (node (lf 1417361) (lf 101717107875993) (lf 16040960209) (lf 136349643374616)) (node (lf 118209782145171) (lf 1663171) (lf 3195149) (lf 118209782145171)) (node (lf 88521290514576) (lf 6107619411) (lf 3490133) (lf 88521290514576)) (node (lf 7315365933) (lf 23622975520) (lf 10201636888) (lf 7315365933))) (node (node (lf 1433759) (lf 104466222637210) (lf 25233924152) (lf 116560715481146)) (node (lf 7969714099905612644488) (lf 127008023044291) (lf 3211543) (lf 7969714099905612644488)) (node (lf 11342749859) (lf 1761367) (lf 3375461) (lf 11342749859)) (node (lf 11745452199) (lf 196819964190758) (lf 17046741118) (lf 11745452199)))) (node (node (node (lf 1597587) (lf 103366442385556) (lf 1071986469458493610) (lf 17046683655)) (node (lf 10134659219) (lf 8523341855) (lf 210015244632126) (lf 139652607492186)) (node (lf 12684861595) (lf 5436448837) (lf 3309867) (lf 12684861595)) (node (lf 26940786663433) (lf 50033349713947) (lf 3391859) (lf 26940786663433))) (node (node (lf 1122439) (lf 3825655833) (lf 13503516619794991923246) (lf 15436226662)) (node (lf 47830433718291) (lf 11806195463340117327904) (lf 3227907) (lf 47830433718291)) (node (lf 14966595743) (lf 14966972619) (lf 3547567) (lf 14966595743)) (node (lf 129204361732267) (lf 995415378645057692) (lf 3359103) (lf 129204361732267))) (node (node (lf 1417373) (lf 16711622809) (lf 17248690353) (lf 116559507521576)) (node (lf 7896026205551489900678) (lf 696389) (lf 3326221) (lf 7896026205551489900678)) (node (lf 3422904355) (lf 1744981) (lf 3490135) (lf 3422904355)) (node (lf 12684992677) (lf 1892515) (lf 12483338298) (lf 12684992677))) (node (node (lf 1187857) (lf 4094124077) (lf 141303956185305) (lf 128655343566906)) (node (lf 1269787) (lf 180324605132808) (lf 3408153) (lf 1269787)) (node (lf 1368103) (lf 188022327394326) (lf 3539301) (lf 1368103)) (node (lf 16040583343) (lf 131407277777063) (lf 10201653272) (lf 16040583343)))) (node (node (node (lf 73733) (lf 11437260579666835947542) (lf 1639370194860736556) (lf 11274616849)) (node (lf 1220629) (lf 105015911309487) (lf 140754603065566) (lf 136355146301546)) (node (lf 14832378013) (lf 14832771277) (lf 3424567) (lf 14832378013)) (node (lf 10920724719606218129416) (lf 1558295504352788506) (lf 3539315) (lf 10920724719606218129416))) (node (node (lf 2751668233) (lf 3825541145) (lf 16040943823) (lf 17046683665)) (node (lf 47832446984211) (lf 1441185969377509408) (lf 3416479) (lf 47832446984211)) (node (lf 12819095703) (lf 5436465229) (lf 3195211) (lf 12819095703)) (node (lf 1053937981860438178) (lf 140202699579599) (lf 3506559) (lf 1053937981860438178))) (node (node (lf 647199) (lf 34638576115739) (lf 1153052362329948336) (lf 102266795671606)) (node (lf 31338296188951) (lf 1630279) (lf 3260687) (lf 31338296188951)) (node (lf 1351843) (lf 1531270608053633044) (lf 3440987) (lf 1351843)) (node (lf 3288719403) (lf 7315431461) (lf 14362386518) (lf 3288719403))) (node (node (lf 663569) (lf 1548475) (lf 140754200363192) (lf 119860995244116)) (node (lf 50031738707987) (lf 58829979623499) (lf 3162395) (lf 50031738707987)) (node (lf 56628540153895) (lf 122060287959190) (lf 3457383) (lf 56628540153895)) (node (lf 11215841098488869093392) (lf 15638257833) (lf 12214919222) (lf 11215841098488869093392))))) (node (node (node (node (lf 1204357) (lf 3959840787) (lf 61030211084331) (lf 14362402902)) (node (lf 1204243) (lf 4228341815) (lf 15906611389) (lf 119861129461846)) (node (lf 837756402579759250) (lf 120410282221763) (lf 3178789) (lf 837756402579759250)) (node (lf 127005875314855) (lf 136903762043033) (lf 3342701) (lf 127005875314855))) (node (node (lf 1220741) (lf 104465954168998) (lf 1941677) (lf 14227767313)) (node (lf 10268876947) (lf 140200551833775) (lf 2105599) (lf 10268876947)) (node (lf 2214846491) (lf 5436465227) (lf 3440955) (lf 2214846491)) (node (lf 1400875) (lf 120960977551514) (lf 3449251) (lf 1400875))) (node (node (lf 630801) (lf 12416639145) (lf 140203773485287) (lf 116558433779736)) (node (lf 118207768879251) (lf 1614019) (lf 3383707) (lf 118207768879251)) (node (lf 2214830105) (lf 6107603027) (lf 3391829) (lf 2214830105)) (node (lf 7315267629) (lf 2883664) (lf 1089553) (lf 7315267629))) (node (node (lf 1302663) (lf 11584834533905444192282) (lf 2039929) (lf 128655075131446)) (node (lf 119309428007063) (lf 6912925767) (lf 3277077) (lf 119309428007063)) (node (lf 2751766563) (lf 120960776315028) (lf 3440993) (lf 2751766563)) (node (lf 7449600047) (lf 195720318058532) (lf 16643981317) (lf 7449600047)))) (node (node (node (lf 1335431) (lf 12617973908) (lf 1630363545428901930) (lf 15436144742)) (node (lf 5570207763) (lf 4228309039) (lf 15839494332) (lf 139652339056726)) (node (lf 4093878299) (lf 1053955576194228418) (lf 3457321) (lf 4093878299)) (node (lf 1384489) (lf 136354006220952) (lf 3342703) (lf 1384489))) (node (node (lf 188423) (lf 104465886920854) (lf 69826438324303) (lf 14630469649)) (node (lf 14295474325) (lf 1144019320927797406) (lf 3187075) (lf 14295474325)) (node (lf 4228112407) (lf 7449731147) (lf 3408193) (lf 4228112407)) (node (lf 10994520702001000833058) (lf 14832853149) (lf 3187075) (lf 10994520702001000833058))) (node (node (lf 1679505) (lf 136901614297241) (lf 17248936169) (lf 139648178307096)) (node (lf 118209782210711) (lf 1613893) (lf 3244301) (lf 118209782210711)) (node (lf 1335331) (lf 5839151171) (lf 3359063) (lf 1335331)) (node (lf 11611234469) (lf 23622975520) (lf 11274616837) (lf 11611234469))) (node (node (lf 1695903) (lf 103366643761306) (lf 25233924152) (lf 117660227125306)) (node (lf 7969822186296669536392) (lf 1035941177349128326) (lf 3227927) (lf 7969822186296669536392)) (node (lf 11611185315) (lf 188022327492678) (lf 3391845) (lf 11611185315)) (node (lf 12819226795) (lf 196819494158374) (lf 1187847) (lf 12819226795)))) (node (node (node (lf 1597603) (lf 1499191) (lf 1941613) (lf 17046757502)) (node (lf 10403094675) (lf 69823216705591) (lf 25636626494) (lf 128658296356966)) (node (lf 14832345243) (lf 7315529805) (lf 3211569) (lf 14832345243)) (node (lf 26940786647049) (lf 190221619183690) (lf 3424627) (lf 26940786647049))) (node (node (lf 1237127) (lf 8120639543) (lf 13503584176538181550126) (lf 15704662122)) (node (lf 30238650343447) (lf 1441185969646010416) (lf 3252619) (lf 30238650343447)) (node (lf 10671579287) (lf 14966972615) (lf 3408201) (lf 10671579287)) (node (lf 129205167038635) (lf 122610245099727) (lf 3383707) (lf 129205167038635))) (node (node (lf 1679517) (lf 136901614182553) (lf 1153052362330144976) (lf 119858042454056)) (node (lf 7896026205551422750854) (lf 5704884293) (lf 3162383) (lf 7896026205551422750854)) (node (lf 10699336765825203077155) (lf 46734814781461) (lf 3539287) (lf 10699336765825203077155)) (node (lf 15906218149) (lf 1925315) (lf 14227767301) (lf 15906218149))) (node (node (lf 139273) (lf 4094124061) (lf 141303956054201) (lf 136351925076026)) (node (lf 32437673631771) (lf 180325276237832) (lf 3424537) (lf 32437673631771)) (node (lf 30239321546787) (lf 122610110881991) (lf 3359079) (lf 30239321546787)) (node (lf 1450033) (lf 16040911047) (lf 11274616839) (lf 1450033)))) (node (node (node (lf 172037) (lf 11437233557518980268054) (lf 1941739) (lf 11275477032)) (node (lf 46730922074131) (lf 105015911309471) (lf 140754603065534) (lf 139653681234026)) (node (lf 12684861589) (lf 14832738501) (lf 3473719) (lf 12684861589)) (node (lf 92919941079177) (lf 122610379350219) (lf 3252619) (lf 92919941079177))) (node (node (lf 79790579942186610048679940) (lf 8120639529) (lf 16040943791) (lf 17046839422)) (node (lf 84022336846697872777953286) (lf 1441184869865881632) (lf 3449251) (lf 84022336846697872777953286)) (node (lf 14966841503) (lf 663631) (lf 3244363) (lf 14966841503)) (node (lf 1417261) (lf 140202699579551) (lf 3539327) (lf 1417261))) (node (node (lf 9961593105864873607174) (lf 94902964506261946789871642) (lf 1153052362061512880) (lf 116560447045686)) (node (lf 10330428900450345598996) (lf 5839052867) (lf 3293455) (lf 10330428900450345598996)) (node (lf 11476983971) (lf 186922681532436) (lf 3490139) (lf 11476983971)) (node (lf 3288719399) (lf 23891640388) (lf 14630469637) (lf 3288719399))) (node (node (lf 1187977) (lf 12685107373) (lf 140754200232120) (lf 126458065109076)) (node (lf 10404224882845128286226) (lf 58829979639883) (lf 3195163) (lf 10404224882845128286226)) (node (lf 56628540137507) (lf 118761685827734) (lf 3506535) (lf 56628540137507)) (node (lf 797232803100295312) (lf 136904835915945) (lf 12483354682) (lf 797232803100295312))))) (node (node (node (node (lf 1335429) (lf 12685090965) (lf 59930564976683) (lf 14630469639)) (node (lf 1543675923) (lf 4228341807) (lf 17181802716) (lf 126458199326806)) (node (lf 981871590655615122) (lf 129207314784459) (lf 3309861) (lf 981871590655615122)) (node (lf 127005875298467) (lf 136903762026649) (lf 3244399) (lf 127005875298467))) (node (node (lf 1351813) (lf 104465954168982) (lf 1957999) (lf 14228267092)) (node (lf 14295408787) (lf 140200551833759) (lf 17249067257) (lf 14295408787)) (node (lf 4228128799) (lf 5436465223) (lf 3522875) (lf 4228128799)) (node (lf 58827831877675) (lf 122060489179290) (lf 3473785) (lf 58827831877675))) (node (node (lf 9887797121271134814212) (lf 12416639129) (lf 9372022478413690945710) (lf 119856968712216)) (node (lf 100615985504407) (lf 13624729795) (lf 3227913) (lf 100615985504407)) (node (lf 270365) (lf 5704933443) (lf 3424597) (lf 270365)) (node (lf 4094009381) (lf 2883616) (lf 1187973) (lf 4094009381))) (node (node (lf 1433735) (lf 105016045559979) (lf 3080313) (lf 136351656640566)) (node (lf 119309428007061) (lf 56630687883331) (lf 3326229) (lf 119309428007061)) (node (lf 3020234789) (lf 118761551593620) (lf 3490145) (lf 3020234789)) (node (lf 12819243183) (lf 1892455) (lf 16644087928) (lf 12819243183)))) (node (node (node (lf 1597575) (lf 12349374612) (lf 15906726059) (lf 16643981319)) (node (lf 1812127763) (lf 8523341879) (lf 2089087) (lf 126458467762266)) (node (lf 2214830101) (lf 1679437) (lf 3244331) (lf 2214830101)) (node (lf 26940786663461) (lf 136354006204568) (lf 3482023) (lf 26940786663461))) (node (node (lf 319495) (lf 1515577) (lf 69826438324271) (lf 14630920282)) (node (lf 7822122132367603810436) (lf 4228325409) (lf 3195139) (lf 7822122132367603810436)) (node (lf 10805829787) (lf 7449731143) (lf 3440961) (lf 10805829787)) (node (lf 10994736874783114616866) (lf 14832804045) (lf 3219847) (lf 10994736874783114616866))) (node (node (lf 1286277) (lf 12416524441) (lf 15906709713) (lf 100066832859176)) (node (lf 6715326495144419672198) (lf 5704818755) (lf 3260685) (lf 6715326495144419672198)) (node (lf 2617548835) (lf 6107586627) (lf 3424599) (lf 2617548835)) (node (lf 15906218155) (lf 1925351) (lf 11275378728) (lf 15906218155))) (node (node (lf 1695919) (lf 104466155389082) (lf 25233924152) (lf 119859250413626)) (node (lf 7969822190145161576584) (lf 5436399685) (lf 3277079) (lf 7969822190145161576584)) (node (lf 11611218085) (lf 188022327492630) (lf 3424613) (lf 11611218085)) (node (lf 12819226791) (lf 16040927463) (lf 1187975) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 34638307680295) (lf 7315742797) (lf 10200743953)) (node (lf 10403111059) (lf 69823216705567) (lf 210015244632126) (lf 136354877866086)) (node (lf 10805813397) (lf 13758980293) (lf 3359031) (lf 10805813397)) (node (lf 10920724715757726105608) (lf 190221619183642) (lf 3473779) (lf 10920724715757726105608))) (node (node (lf 1368199) (lf 31339772715033) (lf 16040943847) (lf 16643981329)) (node (lf 47830836387863) (lf 1441185969646010400) (lf 3260675) (lf 47830836387863)) (node (lf 12819095707) (lf 16040845519) (lf 3424585) (lf 12819095707)) (node (lf 129205167055019) (lf 140202699612375) (lf 3408255) (lf 129205167055019))) (node (node (lf 1679533) (lf 1116994424628641944) (lf 1153052362330144944) (lf 136350717116456)) (node (lf 1253401) (lf 117111747289283) (lf 3211535) (lf 1253401)) (node (lf 11208532131) (lf 186922681647172) (lf 3359067) (lf 11208532131)) (node (lf 15906349229) (lf 1925283) (lf 14228168788) (lf 15906349229))) (node (node (lf 270353) (lf 12685107373) (lf 136904835801273) (lf 139650460008506)) (node (lf 50031738724379) (lf 180325276221448) (lf 3490073) (lf 50031738724379)) (node (lf 56627600613411) (lf 122610110881943) (lf 3408231) (lf 56627600613411)) (node (lf 3288719401) (lf 1071984270166769830) (lf 11275395112) (lf 3288719401)))) (node (node (node (lf 303109) (lf 11437260579666835849238) (lf 15906726093) (lf 12214255633)) (node (lf 46731190542357) (lf 140200551866551) (lf 140754602934462) (lf 139654620758136)) (node (lf 14832345237) (lf 15906480325) (lf 3522871) (lf 14832345237)) (node (lf 6789194545579406164104) (lf 122610379350171) (lf 3375481) (lf 6789194545579406164104))) (node (node (lf 684626317392527492) (lf 8120639513) (lf 17114718439) (lf 92369177608216)) (node (lf 84023517438318590189256710) (lf 5033730115) (lf 3482023) (lf 84023517438318590189256710)) (node (lf 1318945) (lf 663629) (lf 3260747) (lf 1318945)) (node (lf 3288703019) (lf 1004422578034032798) (lf 1089543) (lf 3288703019))) (node (node (lf 1302673) (lf 11584834534455804051498) (lf 1153051262549885104) (lf 117659958689846)) (node (lf 10330428900450345598984) (lf 6912794691) (lf 3326223) (lf 10330428900450345598984)) (node (lf 1368227) (lf 121510599237781) (lf 3318163) (lf 1368227)) (node (lf 7449485359) (lf 23891640356) (lf 14630821978) (lf 7449485359))) (node (node (lf 1319057) (lf 1548461) (lf 136904768684216) (lf 128657088397396)) (node (lf 10404368998033204142098) (lf 58829979607107) (lf 3244315) (lf 10404368998033204142098)) (node (lf 56628540203047) (lf 122060220711062) (lf 3539303) (lf 56628540203047)) (node (lf 3959873587) (lf 16712016041) (lf 14227767303) (lf 3959873587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83a350c23d0c9d 0x8d423746a38156 0x1a9e16d83ec8d4b 0x11a42c885b50b3d) (w 0x135c02e46a988c6 0x12bc2d784d68d57 0x124a356c00300ba 0x107c02c46af852a)) (q (w 0x167c23344218842 0x58c1ef46b1898a 0x1ad62da85168d67 0x11c25585ad0991) (w 0xf5c00b46b78006 0x12ac00146b987aa 0x11c25884ca8d77 0x162265c4d70963))) (q (q (w 0x13142a144d78756 0x86235fc54d0d7b 0x2e410d46c182f6 0xf7425f85708d87) (w 0x1b1e04d83588d8b 0x1474364c58f0af5 0x15b42d885a08d97 0x1104252849a8d9b)) (q (w 0xa8c15080708d9f 0x1b4e1e980168da3 0x6b236ac4a70935 0xd1423146d783b6) (w 0x1b6e16983e08db3 0x144236ec5b50ae9 0xbda288c5010b12 0x8a236fc2f3064e)))) (q (q (q (w 0xd142ea46e18492 0x1b9621f845c8dc7 0x153c373c5a50b71 0x1bae2b683e08dd3) (w 0x1bb6262859f08e1 0x1baa377c58f0b4d 0x11b4375c5a10976 0xfa2378c021003e)) (q (w 0xedc1bf42e385c6 0x1bd636e859e8de7 0x16d42d946f787d2 0x151237dc59f0df3) (w 0x163c2a446fd8b62 0x1c061ad86ff8ae2 0x8a22a5c4c10a95 0x1bec2354703848a))) (q (q (w 0xef422180708e0b 0x12ec2d0846a8e0f 0x1bbc28647098a8a 0x1c2e1c0847e8ddf) (w 0x1272386c2eb06fd 0xb5c1b1470f887e 0x143625f850c8e23 0x8400e834306b5)) (q (w 0x1c5613d826a8e27 0x131438bc5b30929 0xdb419784908e33 0x11ac37d84948e37) (w 0x13f62d784fc8e3b 0x1c7e2d185a50a5d 0x168a27dc5ad09f5 0x16d42954721897a))))) (q (q (q (q (w 0x1b9c24947238a2e 0x1c9e2b484f68e4b 0x1ca623580e10b52 0x15b2395c42500b1) (w 0x1c14248472d8b62 0x13042d4846a8e5f 0xca4248473189ee 0x11f239ac3cb0e67)) (q (w 0xfe423c47378492 0x1af635e85b28e73 0x1c239dc4bd0ac9 0x1c1c24f473d83de) (w 0x1be42b04707893a 0xf1c3a0c4910e7f 0x1d160c287028e87 0x1ca600e801b0e51))) (q (q (w 0x1ca23a3c6b10b65 0x9aa394c149047e 0x108c3954749853e 0x1c0638086da8e57) (w 0x1d2e09e81ef0555 0x1242285c5a50a15 0x52407044318862 0x12f42b283c68e9b)) (q (w 0x52407084f50e9f 0x11ea3a8c01d0036 0x8bc11d85cd07fe 0xe5a2e6c7510952) (w 0x12e426f47518696 0x108c02c44b980ba 0x173439485e489bf 0x1ca617283e88b9b)))) (q (q (q (w 0x137e140827f09bd 0x12523a9c6dd0ad5 0x16d42a646bd8d7a 0x153e2d2854e8eab) (w 0x12543abc6e906d9 0x12523adc2e50eb3 0x16d42b5475d851e 0x1d8621c86d48ebf)) (q (w 0x8a23b1c38508fd 0x1c4c2ec476582e6 0x12fc2b883e08bb3 0x94c23d47138a92) (w 0x1da6129847c8ecf 0x16823b5c28f0925 0xa5424a476d8dfa 0x14e62c785388edf))) (q (q (w 0x119a3b8c7470929 0x8a23b9c4bb0b42 0x1b3423347758302 0x1dde21384908d9b) (w 0x41226bc3ad09ad 0xe841bf8097075a 0xe043414779874e 0xdfc302477b8d1a)) (q (w 0x1caa3bec0350072 0x1dfe24584890762 0x3ec17f82fb0d6d 0x6ac1cb839501ee) (w 0x157c2c54781834e 0x162e02e843309ba 0x1bfe1ee86ff06ad 0x152c1ac478385a6)))))) (q (q (q (q (q (w 0xb941b647858b52 0x1aee25686ba8f0f 0x18e23c4c2d307b9 0xfa4319478b88ce) (w 0x1324023478d887e 0x18bc1a283568f1f 0xb4c172862b076e 0x20425286e48f23)) (q (w 0x52406e46e58106 0x109c252849c81bb 0x1e5612881a28f27 0x1e5e040807d07fe) (w 0xe0c30c81490795 0x1e6617282ef0c56 0xd7c108479b87d2 0x17c154827b0916))) (q (q (w 0x1e4c31e479d80c2 0x58c122879d0852 0x167c26285750f36 0x11b42d184bd0aca) (w 0xb4c31387970c72 0xfb23c9c63502c6 0x1e4c0cf81730f32 0x131425e85750aca)) (q (w 0x1f4236859f0b46 0x189c3cb86390102 0x18623c9c16305a6 0x1e66117823f0d46) (w 0x1ac61f586b10ae9 0x1e5c31c87990f25 0x58c1ee82d30c4e 0x3941c747938ada)))) (q (q (q (w 0xb6c313879106fe 0x5a23c8c2e50c56 0xc25584ad0a0a 0x1e5e2f685c306a2) (w 0x9ec31081ff0c45 0x18bc3cb8463048a 0x53c16f87910752 0x13142ba83eb07d2)) (q (w 0x164c117846d0b3e 0xb7e31c8545031a 0xb7c0cf81730d61 0xffc31c8489090e) (w 0x116c22f8427088e 0x1843c984150832 0x20c040807d00c6 0xb7e1f381630c6a))) (q (q (w 0x10a4358c4a50c79 0x167c262857507d6 0x5cc239863908ce 0x20403e819f0346) (w 0x1ac4214876a8f23 0x13142d982450c42 0x11d431c84670b3e 0xc02358c6350f22)) (q (w 0xc46206840b0622 0xb7e0b186b105bd 0x18f2358c3a9077d 0xdc23b5c6e50eba) (w 0x16cc3b547918172 0x1884238859f098a 0x6840d18185045e 0x18cc040807d07f6))))) (q (q (q (q (w 0xdc20d0c16305be 0x70415a476b85b6 0x132c02e41c7838e 0xaf23c9c1470997) (w 0x16bc25747978292 0x1e66141822c895f 0x1e6e10c87250a35 0x1e761c082d30c4d)) (q (w 0x68431c83fd0f29 0x20403e82df0c66 0x128c24341a182c6 0x18402f827b0556) (w 0xff60ff846285bf 0x121a3cac27b0c46 0x83c1af879f8952 0x1e8e1fc86e48f43))) (q (q (w 0xfe43d2c15f0315 0x7fc310822908f6 0x9ec068862308c6 0x83c10584a9014e) (w 0xe1c030805f0bde 0x1ea6165830c8f4f 0x9ec0538105074a 0xea4254848b06d2)) (q (w 0x1243d3834b0c5e 0x18ac031805f009a 0x18cc372863c8f4f 0x87410d817b051e) (w 0x1eac230836e8f57 0x13c426285170a9a 0x188405c814901be 0x1e9c11784770492)))) (q (q (q (w 0x189c1c386190076 0x18742c9816305a6 0x1e7431582cd0342 0x27404f86b689e3) (w 0x1e9e2f685c300e6 0x20c040841508bd 0x11d423b83dd0f57 0x1ebe04d820e8f5b)) (q (w 0x1e823d8c34306b6 0x11ea3d0c3dd082a 0x189a3d9c3f90952 0x1e9a3d0c7b10f42) (w 0x105c1ae8357068e 0xe0430c862707ba 0x1eb43d0862b070a 0x15140b1863509e2))) (q (q (w 0x18740b281670ada 0x65407044f18342 0x130429784f7057a 0x11c42d185a9097a) (w 0xf72120c2410292 0x9023d0c41705aa 0x82c120c2710f5e 0x1874278863902c6)) (q (w 0x26c1ae47a78342 0xe0c31382d3041e 0x15140b187a70c32 0xe0c3c486268f4f) (w 0x1ec60bd83ec8f5b 0xf323dac22f08e1 0x12d426c805d067a 0x4b40fb80c109da))))))) (q (q (q (q (q (q (w 0x84413882b7057a 0x38406f809b010e 0x17b403982150292 0x13dc12b803b045e) (w 0x12f4260852f0aca 0x18e43da85a30b52 0x18ac3d386190c3a 0x12d627881a102c6)) (q (w 0x11c3dbc147078d 0xc25584ad0992 0xd741ab808d068e 0x15942f685c300e6) (w 0xf6c3da85a3097a 0xe0c3d68627082e 0x18d431587a7096a 0x5940b3856d0a8a))) (q (q (w 0x68430e84f10c72 0x8443ca8620811b 0x83c073c0e7048e 0x58c1c583590136) (w 0x1514313834306d6 0x596278808d0b26 0x186427882410c71 0x68430e81650d46)) (q (w 0xa1410d424182c6 0x904105438b8172 0x8bc06e424182c6 0x12ae252849e87b7) (w 0x12f42b280d9078d 0x13dc04d83db0b46 0x8bc23685a90982 0xf6e12084f10c72)))) (q (q (q (w 0x1d3225ac2d107b9 0x130427b809b07b6 0x904117846d0b52 0x58c10884f10c72) (w 0x1306055821087b7 0x5940b183db0c32 0x8640c782b482cb 0x9ec2308623050a)) (q (w 0x9c4117816301ce 0x131428b82470c42 0x168c25e852f0b3e 0x18ca073c22f08da) (w 0x109c21f83db87d6 0x63c31e84a5093a 0xadc15e82830516 0x15d413d86230292))) (q (q (w 0x12f4297859f098a 0x9c4117846d0b46 0x9040b280e70c32 0x68430e84f10c72) (w 0x10a41f540e78b26 0x6863b980e682cb 0x20403e83ff0345 0x13c60ff821a8483)) (q (w 0x26c351c27b0421 0x58c0a4803b01c2 0x94430e822f09e6 0x68431c82530c32) (w 0x8423a6c0e70976 0xacc07082710136 0x8640c781910292 0x1d34311828503fe))))) (q (q (q (q (w 0x94c30e86210c32 0x58c11782510492 0x12ec296851909e6 0x63e0d0863901ce) (w 0x3820c8c163041d 0x18640a4803b0476 0x654159474d870a 0xa0c0a4823b01c2)) (q (w 0x82c3108271044e 0x8ec06e80b10172 0x26c3a6862b02c6 0xf6a06ec61d0322) (w 0x116c23d842707e6 0x89c16f81730906 0x188410584150dc2 0x16442b883fd07ba))) (q (q (w 0x150c2a484c5097e 0x189c1a182d306b6 0x37430c838701c6 0x64404d874d0c56) (w 0x187404180810c46 0x82a06ec1630482 0x18e40c780dd04f6 0x13cc29685770342)) (q (w 0x3760b180e70976 0x38e25e856f07bd 0xb94073c42907d1 0x646103847a831f) (w 0x5ec05886e10c41 0x5cc1ff861d06e6 0x18ca0cac2e507da 0x15342ba819507f2)))) (q (q (q (w 0x6441ef856b098a 0x111c22e419181ba 0x6462548190832b 0xf62120c4c30a61) (w 0x2bc159c0110026 0x117c3cf83f906be 0x171c0c884150952 0x35c04180810092)) (q (w 0x117c1fc83d88323 0x20c04084150952 0x12fc2a4835c85bf 0xb7c1edc3e30ae2) (w 0x189c05780110026 0x64431583810f3a 0x26c06e80490b8e 0x8fc236419181ae))) (q (q (w 0x15b425d85a105bf 0x18e406e83f387be 0x129424343fd8322 0x13ce0a482b68987) (w 0x14c611f852d8516 0xb6c31586f30c5d 0x24c1f48343068a 0x189c057863306b2)) (q (w 0x116c1af8427087e 0x14c431e84a50986 0x12f42ba85450a5e 0x16842d184c50976) (w 0x9ec31182df0b3e 0x64431c83fd082a 0x20402485c704e2 0x64606b809b0106)))))) (q (q (q (q (q (w 0x12221fec4a50911 0x1252298c191082a 0xc341d346f38516 0x11ac3a785a28e9b) (w 0x1dce11f81490e9f 0x14c425487958c72 0x14c406e83de8a63 0x12a431c479f8d9a)) (q (w 0xfcc31c47a78f3e 0x1eb61af83b287e7 0x1e7c31c879d07b5 0x25418683a70786) (w 0xd7c31380af0026 0x13402485c70916 0x1e9c04d806300be 0x37406b81910a62))) (q (q (w 0x13402487ac87b7 0x6441ed848b0f3f 0x63c31943db8f4e 0x1e8c1ec418f87f2) (w 0xd7c05780110026 0x1242e384a30916 0x35c06e83db07e6 0xf7a0c8c5310322)) (q (w 0x1ca4319435f8d9a 0xd621f9c42707b7 0x94423d45318686 0x1e9e36686da8f47) (w 0x64430c80ab0c4e 0x1c023d6c63901ba 0xe14315834305a6 0x186405586270f5a)))) (q (q (q (w 0x64606e809b0322 0xf6a3d6c4a90f55 0x16cc248863d0dca 0x109c2b584c50aea) (w 0x11dc3d5845d07be 0x374041808108ea 0xb942a6836c87b7 0x12fc2a8836c8f6b)) (q (w 0x116c213878d0af6 0x13142b583df082a 0xfe431982e50f6a 0x20c04084a708f6) (w 0x116a25fc3db01ba 0x1eb423983f9088e 0x2040318061082a 0xa0c24a478d8106))) (q (q (w 0x2c405c8621044e 0x13142a685b306de 0x18f43c683df0ad6 0x186406e83db097e) (w 0xb1416c44bf870e 0x171c1d483690f1b 0xd5a3dcc191009a 0x1ee431747bb85a6)) (q (w 0x1ed41a1834b0c4e 0x15ac26283f90c66 0x1ee41a5862e8f6b 0x1ed436d8627097e) (w 0x1ddc22e44bf81ba 0x15ac26285b30952 0x20c04087ad07be 0x1ed631e84bf01ba))))) (q (q (q (q (w 0x129c37283f308b9 0x15d43da80830102 0x1eb41ef856b098a 0x116a1f9c0dd097e) (w 0x20421c87b9883a 0x1cdc15447bd8106 0x1efe030805f04f6 0x18823e0c0b906dd)) (q (w 0x1c2429847c38492 0x1f1e3aa859e8f8b 0x153426285430f75 0x2c4315834306de) (w 0x9bc22281ba8f93 0x18cc31e8623093a 0x5ec141828f050a 0x184025821d0436))) (q (q (w 0x1f263e486268f97 0xf1a3e6c149078d 0xdbc2a684c50ac2 0x186405c87cf8292) (w 0x1cdc12986210fa3 0x18c02f83c30946 0x11f4313862b0686 0x1f4c25183c28fa7)) (q (w 0x168a3e9c06300be 0x26c3e2473b8e76 0x186407780eb045e 0x1f2403f807d0ee6) (w 0x189c31587d30c72 0x8fc07786188f8b 0x1f2603f807d045e 0x17bc2e383d10da5)))) (q (q (q (w 0x1f4e20c80468da7 0x26435c81a10db5 0xdbc29880b10136 0x12ec2a685450ada) (w 0x171c2cf85a1098a 0x18ac23383430bde 0x1afc1ab47d58c4e 0x1afe17282d306da)) (q (w 0x189c31587d78686 0x5ec30e47d98c66 0x39412480d28fb7 0x64404c84bf08f6) (w 0x128c3ec83cf0da6 0x17c2f787d50c72 0x164423147d58c56 0x1f123ecc4c50b23))) (q (q (w 0x18c1df839f0faa 0x5f41f547c580be 0x17c3e283c28fab 0x103c0dd47c580c6) (w 0x103e030804b02b2 0x171c06480cb015d 0x16cc3ae47dd8092 0x1e1423647df898a)) (q (w 0x1f8620e84468f0b 0x1f8e2dd854b06ad 0x146a3f2c5a50af1 0x1f9e2dc851b8b4a) (w 0x18623f4c17b07d5 0x1cec23347eb8f9a 0x119c3ef859e8e77 0x1fb620a83dc8fbf)))))))) (q (q (q (q (q (q (q (w 0x1fbe25d85450f75 0x15e425e85b90921 0x1fce13586228fe3 0x11e4046879d07c5) (w 0x236200836b0f5a 0x111c16987ed08b5 0x18c030808d07f2 0x12a420080830102)) (q (w 0x15ac2cf84670c72 0x16cc2db84c50976 0x12a41fc845c811b 0x1162223c0830102) (w 0x20c040845d0902 0x72408780468903 0xb4c36d878906ba 0x135425684c90f42))) (q (q (w 0x15941e3812700ba 0x12ec25e85450ada 0x18e423385a10b46 0x10b42148633088e) (w 0x124424a842703ca 0x17b42e18073011a 0x1242046c6350c7a 0x12a431c81278e8e)) (q (w 0x204240842708be 0x1c5a2a2c41d0106 0x167c13584c50506 0x18e40b084670372) (w 0x120c22684a90826 0x151420e80610096 0x15161c28768889b 0x18e41e381490c32)))) (q (q (q (w 0x1c5e2b0859f08ce 0xa2c311841104dd 0x13142d984970506 0x107422d84270e2e) (w 0x23422680810106 0x18f41d9839d073e 0x1f14313804d0092 0x2341db83b2811b)) (q (w 0x23602680490f8a 0xbb21cec75f0a2d 0x8841be839f8592 0xe7a208c0630bde) (w 0x33a226c0630bde 0x11341be87690566 0x17c2f7849d0822 0x104623c83f908fa))) (q (q (w 0x171c103878d06cd 0x11242084717809a 0x1ef4046838108f2 0x2ac30c4411894a) (w 0xb343afc3670ee6 0x168425d856d07ba 0x8bc31c841508d2 0xd7a3b4c411011a)) (q (w 0x2ac078478d81ba 0x1f43b487730c32 0x104431c878d00fe 0x23425287bd082a) (w 0x13243e983dc8823 0x135425682ef067e 0x324310817f00ba 0xc9c0a3814306fa))))) (q (q (q (q (w 0xfa41e283c705b6 0x15d42b6856507d6 0x168c26284bb097a 0x1cc233859f0b42) (w 0x1dcc30c85ed0b86 0x12b63b986190706 0x18e41c0871708f9 0x10fc3198635095a)) (q (w 0x10441fe845b084e 0x20c04084a50f7a 0xe0c0774411811a 0x8fc31086190192) (w 0x1fc03e822f046a 0xa0c213849c81df 0x145c2ba821907d6 0x12ee05580ea895b))) (q (q (w 0x186225ec2850c45 0xea41e044c58ee6 0x1044046806300be 0x18c02f86b08783) (w 0x1f42046c3c1011a 0x1acc10843c1870e 0x12c0b081ba8823 0x1282264c26900c2)) (q (w 0x120c04684c90872 0x13262b485668943 0x844136840f07f9 0xe0c067809704f6) (w 0x103e14f805f0bde 0x18e42a682350dd9 0x34c1a5838706de 0xa7c310840f0c56)))) (q (q (q (w 0x34e058805f0bde 0x34c207c4a1093d 0x8d410d40d3811a 0xe1c3c544a1850a) (w 0x16d42b087eb0b3e 0x18ac058836f0a9a 0x37a2b3c62b0696 0x13dc1f483cd05e2)) (q (w 0x16942b4857b0aca 0x169c2d185a90b1e 0x126c213814908e2 0x86a178c6190162) (w 0x18841ef81ff073a 0x1b4c06587ab0342 0xbc431983ef088a 0x129424f849b0506))) (q (q (w 0xe0c1c0863901de 0x23406986230ace 0x10a409340d38162 0xbc639f83c68343) (w 0xe761c084c50c71 0x1f3a1f7c42708b5 0x18641ce862b0696 0xabc238439d8162)) (q (w 0x16ec1e3849509ef 0x16d42b485610b3e 0xd2c1b7854d0aa6 0xe0c1c3862b0c72) (w 0x34c31e839d0acf 0x15943e640d38162 0x15d62d185a5073b 0x15442c7857b07d1)))))) (q (q (q (q (q (w 0x1ace17286b186da 0x109c21f86ed8c66 0x18ac1e087c28e2f 0x111425f43c18702) (w 0xf0437684a308f6 0x18ac251849b084e 0xf6c23d43c18702 0x12a422383f9086e)) (q (w 0x10de3bb863c87b7 0x116c20e818f0c69 0x15ec2dd84370902 0x15442a9858f0ad2) (w 0x20431982e506da 0xf6c254863d0106 0xe04315834b0782 0x63e04684c50c72))) (q (q (w 0x1624277875d0179 0xcac047805d09b6 0x15341ca839706da 0x167c2d885b50ab2) (w 0x17b4039846f0b42 0x1254096849103ca 0x35c2b3834b0e0a 0xe1c31c83830c56)) (q (w 0x129438b849a825b 0x18ac1a5812d0c7a 0x63c0748383045e 0x1341d9879f01a6) (w 0x23403f807d0092 0x136402e40d38c5e 0x119c3f785a0825b 0xb4c3848356831f)))) (q (q (q (w 0xf6e14584928783 0x10de233876d06ad 0x1fca222c7db07d5 0x1254079828304b6) (w 0xdea12dc591072e 0x188c1358107012e 0xa0c02f80490516 0x15642dc825a88df)) (q (w 0x167c2d885a50b6a 0x119c1a585a10b46 0x5ec01d819684b7 0x124437385948947) (w 0x10a431a44c588c6 0x116c223841d0c66 0x13660418081084e 0x111226dc24d0fd5))) (q (q (w 0x1f8422f444587fe 0x20403080630902 0x136c23e45678106 0x15842b384450c42) (w 0x16cc2d285b50af2 0x1ce431984910b72 0x123c25480d309b2 0x11243df8488888b)) (q (w 0x18f424f84790936 0x34c04684a9088a 0x136e13d82a8888b 0x10a422d841d0c69) (w 0x159e0418081084e 0xb943154127824e 0x15ec1f482db06f2 0x23423385a70b1e))))) (q (q (q (q (w 0x109c222863901a6 0x234093863d0936 0x49e22286390c66 0x3be23780ef0e39) (w 0x18f4077825b0c55 0x18bc0468483094a 0x49c222863901a6 0x129421f849a81df)) (q (w 0xdbc05884ba824f 0x16d41ce854d0c32 0x119c2d1859f0b4a 0x34c03f807d0696) (w 0x96e22286390c5e 0xde417582d90ebd 0x134077825b0c56 0x18e4069808d0b8e))) (q (q (w 0x12402683b3088a 0xb240ad801681a7 0xb4c1ae40ef8422 0xe76046840e84b7) (w 0x1882207c28f0c79 0xe7425e4445851e 0x1ae40dd439d8506 0xe74207446f82c2)) (q (w 0x4c04b874c873b 0x86c23083c0881f 0x12ee0588621046a 0x12ec14f87a90ef1) (w 0x145c1f482db06fe 0x167c2c785b50af6 0xa0c21384670b4e 0x189c24f849b0c66)))) (q (q (q (w 0xea425287bd024e 0x23402f8063009a 0xe3c1bc44bb81a6 0x34c1d48465011a) (w 0x11b2232c62b0192 0x18f42b3823f0dee 0x120c07744bd8c66 0x119416d86d3097a)) (q (w 0x32c3ee80c90c32 0x18ac25d85c70bde 0x1202077c0d30752 0x11341f8c3f107ea) (w 0x234077837f07eb 0x14cc28f40ef8c56 0x119611a871c889b 0x18f40778621088a))) (q (q (w 0x11ba077c62b0976 0x18402585c70bde 0x11162d285368097 0x11be35c82c90e99) (w 0x17bc031801305d9 0x120412980ce8903 0x11f41f8805f0bde 0x3bc31c837b06f2)) (q (w 0x18e4254808d0c56 0x9a408243f181de 0x18c026804b08de 0x17c02485c70bde) (w 0x11be2d284f48097 0x120c02582210419 0x32c1bc83a90fba 0x234069837b07e2))))))) (q (q (q (q (q (q (w 0x18e41f887370c56 0x9ec106404b81de 0x2bc110c7790492 0x134207830d019e) (w 0x1242e385ef00c6 0xde61bf838500be 0xd5c23082330435 0x16d42c785170a92)) (q (w 0x1f2a1f8c56b0ae2 0x52415b81ff0e46 0x8bc12886230c3a 0x83c138848304f6) (w 0x12c1c286190422 0x18e41fa837f0162 0x58c315808d01de 0x1e741ce83f10db6))) (q (q (w 0x32c04b80930c42 0x171c2f786b907ae 0xe1430c83a90c4e 0xfd41bf80b10096) (w 0x34c31580ef0c72 0xb2c110439d811a 0x103c1bc80cf015e 0x17bc031804d073a)) (q (w 0xea402f80490b8e 0xfd41bf804b070a 0x234077863901a6 0x16ec24840498c56) (w 0x1ed2025c5530ad2 0x23602484bf0dca 0x11e2067c5a50add 0x2361fc808d0952)))) (q (q (q (w 0x232077c5a50a8d 0x1afc319408d879e 0x189c0248343011a 0x63a046c0d30752) (w 0xde631382218686 0x18e21cec71306ad 0x34c1d4808d06f2 0x175c26f40d38092)) (q (w 0x94014836886f3 0x122c1bc82810e56 0x47439543798986 0x1d4c1ee43f1804a) (w 0xb0c18643f587d2 0x12063628596881f 0x122a25dc5ad09a9 0xdac02484bd84f6))) (q (q (w 0x128c31044bf894e 0x142412882490c3a 0x18641f1856d0b62 0x8bc1c2879d01ba) (w 0x1124319847b08f2 0xf8e20a84a7087e 0x11dc1bb87a50451 0x17c2f787bf0552)) (q (w 0xdac024848b00c2 0x1274223845d07fe 0x130c25f83e30936 0x20404180490f7a) (w 0x121a024c4a706d6 0x113c02fc3410636 0xb4c24086d887c7 0xd02227c6550ca6))))) (q (q (q (q (w 0x115c22e84818846 0x17e225805e8947 0xc321cec2d30739 0xd143dd42c7858e) (w 0x940148366861b 0xeec367444b8efe 0x110c150849c897f 0xfdc01b873c89ab)) (q (w 0xfe424e83bd06ea 0x129c21f81270e72 0xb1a1bac4bf0092 0xe8c1d3837f0756) (w 0x110c03881370276 0x127c24d87610efa 0x124253836b076e 0xe7c1bf42c7897e))) (q (q (w 0xef409d84bf06ea 0x8440b1839c873f 0x121421183b3023e 0x117c13f81fc874f) (w 0xe7c03843b787fa 0x1e8a1cfc4bf0092 0xbbc1e244df87fe 0xf940b1821085df)) (q (w 0x484245811f05de 0x112a177c4150e56 0x175c17743e58702 0x1e241bc848507ca) (w 0x15ac2b0857b07da 0x12b428e85b50b1e 0x116c20a82830432 0x12425f84a307c6)))) (q (q (q (w 0xe7c0f38443094e 0x1dfa177c23102f6 0x173c227872b0502 0x164c2314379882a) (w 0x7fc177837887cb 0x79c25183e308b6 0x12fc163839f0886 0x19aa1bcc4a70092)) (q (w 0x1184245877f074e 0x194439582ef0502 0xf8c22d83790ba6 0xe7c22181e70946) (w 0x12425f82c70da2 0xd141d342ef894e 0xa04245877f0cba 0xbbc2e886610e56))) (q (q (w 0xa9425183e308b6 0xb1c1cf844303ce 0xbbe2538049097e 0xde616983450dfd) (w 0x1cac140877f0cfa 0xdd417785e30d1e 0xf8c22d8415058e 0x129c02484bf0946)) (q (w 0xffc1cf81e70886 0xe7c22181e70946 0x1c1c25f84a70092 0xb1e25f8049094e) (w 0xedc30084150f11 0x17c03384790702 0x16c42b68049097e 0x17dc0bd83eb0aee)))))) (q (q (q (q (q (w 0xdc37085fb09be 0xdd4163860d006a 0x17e253849d084e 0xbbe0ff82850431) (w 0x9ec2fe839f8462 0x147402f844907fa 0x109c1f5857b0b1e 0x137c2fb817b093a)) (q (w 0xdc37085fb094e 0xdd4163860d006a 0x340b8821080bf 0x1094395811f0b82) (w 0x17c26d848b07fa 0x19c2e086e109be 0xb1c01a803700ca 0x2ba024c4a70092))) (q (q (w 0x17e107820b023a 0x162163c13d0555 0x15e21bac3b1075e 0x61c11643a78e4a) (w 0x7fc14a8260876f 0x112e0c2822487c7 0x1242227c34b0cf5 0x73413444a38852)) (q (w 0x12fe23087c0895b 0xdb2257c4af0005 0x157c26844db8696 0x73c0dd44d1808e) (w 0x12ee25d805c89eb 0x1602284c1b504d1 0x5bc0dd45178b62 0x1dac1fb451f82d6)))) (q (q (q (w 0x87c10d817308c2 0x103e18b840e8a6f 0xb620b8c02702e1 0xdc0c540298052) (w 0x52e03f814a8317 0x34206ac03501a9 0x6fc36b40d1806a 0xfe019803e85b3)) (q (w 0x2ba0fec08103f9 0x20c1a040af804a 0x10601980408683 0x1202176c03905d9) (w 0x7405044818106 0xf600d803c8143 0x30205ec02d0179 0x7c0b440c1805a))) (q (q (w 0x7600e80a282d3 0x2fa051c07903f5 0x12cc00140bf805a 0xe25b800283f7) (w 0x11a259c4cf008d 0x134c02344b7899a 0x17626e805c808f 0x118a0aac50302a9)) (q (w 0x166423144cd8b2a 0x118e2cd8462899f 0x1572269c5690aa5 0x14cc27c44dd8ad2) (w 0x140e299852689f3 0x155a0aac53302a9 0x16c429145278b6a 0x14ce2d885588a47))))) (q (q (q (q (w 0x13321f2c5b107c9 0x16b427444cd8b4a 0x14ee2d7853a89d3 0x138a263c59d098d) (w 0x167427644e38b3a 0x7ee2ce81fa89db 0xa29fc5890a7d 0x162425940038b12)) (q (w 0x1762af805c8967 0x11a273c52909cd 0xd400b40478a52 0x1a60348016806b) (w 0x5a019c033002d 0xe400b4037806e 0x19603280168073 0x5a033c067002d))) (q (q (w 0x182400b45298bde 0x15362fe80168a8f 0x5a2a9c5f7002d 0x17cc00b45578c1a) (w 0x157630a80168ab3 0x5a2afc611002d 0x180400b45678bf6 0x5e30280168ad3)) (q (w 0x1c2005c00b00e1 0x3c038400d801a 0x1c62e08070801f 0xf603a802b0079) (w 0x10201fc023007d 0x8c01940418046 0x14a62e385288067 0x151a038c5c700e1)))) (q (q (q (w 0x174c2a645478bbe 0x154e2e785528a9b 0x15622abc5e30aad 0x17ac2ae45598b96) (w 0x157e2f3855e8abb 0x15a22b3c5d10acd 0x176c00b45698bae 0x59e0b383de802f)) (q (w 0x83c10681d302e1 0x15be00880a70adb 0x19022b8c0cb044d 0x18fa2bbc23b0462) (w 0x15de2bb864f0466 0x82a020c07d0081 0x94107457982b6 0x1d7432d457b804e))) (q (q (w 0xd41be45818de6 0xef400745898072 0x6cc209458f8776 0x16460ff82188367) (w 0x16822c9c34b06dd 0xb541ab459587ca 0x16661f285b68b2f 0x16dc379459b8ede)) (q (w 0x2c00685468b3b 0xf2a2d1c62f001e 0x19a22d2c07b00ee 0xf942ce45ad850a) (w 0x16c607d86b68b5f 0x11f22d9c0b1044d 0x10a4262447d849a 0x16d614a821a898b))))))))) (q (q (q (q (q (q (q (q (w 0x16f2271c4e309fd 0x4841d945c18482 0x156c3c0825e8b8f 0x13241e245258a4a) (w 0x175e06482268b97 0x1e3c2efc33f0789 0x17ce1a783e48bdf 0x1dba2fbc0c906f5)) (q (w 0x16122fdc4690df6 0x7ea023c41b008e 0xd2435d458586a2 0x3bc1ab45fd868e) (w 0xd541f0460185a6 0x140e28185bc86ab 0x1222302c333081d 0xec17b46098842))) (q (q (w 0x3c00580368c1b 0x18461a184cc806f 0x6ba30ac34306dd 0xf12288c0ff0a22) (w 0xb541ae461d8e66 0x66a317c4bb0f1e 0x11f20cdc07500f2 0xd0c346447d870a)) (q (w 0x5760ae81b88c9f 0x1ae61a38349095d 0x10c2179c2d305e5 0xe142fb46bf8eae) (w 0x1b1619e86aa8bef 0x157a368c4290d2d 0x342a946d7801a 0xcf417082f48db3)))) (q (q (q (w 0x4a404780fe8dcf 0x16d60ff85b48253 0x1582376c0f7072d 0xd0c1b646f78a4e) (w 0xd361a6836c8dff 0xd32382c38306c9 0x131c25b42dd85ba 0xb0c18b8028869b)) (q (w 0x5de0bb83ea8587 0x131e11d81490575 0xdc6018802d06e1 0x133a383c03b05e5) (w 0xd141cb454b8a96 0x3400780348e13 0x134428381688e27 0x9b40f684f489a3))) (q (q (w 0x5440d644f584d6 0x45413641ad83c2 0x141e1f2851883c3 0x1c5e13f828100b1) (w 0x66406f82b1043d 0x155428684f9089a 0xb9401d87910aa2 0x842158c17b0172)) (q (w 0x2ac10644f984e2 0x4ce099814a8aa3 0x155616a82cf0d6d 0xfba038c44100e1) (w 0xfac20a81f50672 0x1b241ee819905ee 0x1474396850d0a72 0x7d60bd85910a32))))) (q (q (q (q (w 0x17f40b4c50502d1 0x1c6221807087df 0xadc297872105bd 0x11ac2af42df8292) (w 0x14661a586a88a0b 0x156228ec28f0431 0x50c1e346b78292 0xa5e14b84948e3b)) (q (w 0x9aa10ec44d0439 0x12541cb828301e6 0xa6405a821a8e47 0xa6621684ba816b) (w 0xab2098c13101a9 0xd3401e472583e6 0x6de0db826e807b 0xe0c075813306f5))) (q (q (w 0x13e02780250046 0xadc09f80eb0d6d 0x14013821104e2 0x940118009000e) (w 0x8e2e8821b0162 0x94c13884f30ab1 0x4ce2f3820f0422 0x178c09fc4a90e71)) (q (w 0x83c128855302f6 0x240038005004e 0x14142e88219004a 0x14011852f0e42) (w 0x4ca011c009000e 0x113429785ab08d2 0x1401380230a36 0x8e0128009000e)))) (q (q (q (w 0x8c099c22f0af5 0xa14351854c8047 0x1c00280270046 0x8e2e880250012) (w 0xd3601280270d45 0x8c0ff85058a9a 0x1400380090ba2 0x178e141870e8047)) (q (w 0x14de28d854f0a6d 0x14bc108827109e5 0x11d42f185370bcf 0x1c12985590172) (w 0x1242ed8009000a 0x9c1078477087e 0x17440998023004a 0x87c28d85e688ef))) (q (q (w 0x4cc12985590172 0x83c128855302f6 0x155c2e88025004e 0x24002800708ee) (w 0x11dc024801688ef 0x11de0048005000e 0x10e40dd813904dd 0x127426a849f00e2)) (q (w 0x11dc14182850a9a 0x1440048007000a 0x9c10784750ba2 0x14aa028c023004a) (w 0x9c4099852d0e32 0xa3c10782530ab2 0x2413d85d30ba2 0x9c1088005000e)))))) (q (q (q (q (q (w 0x14602885eb004a 0x1c2e882850a09 0x13e2038c0050012 0x7ea0ddc025004e) (w 0xd5425b8219029e 0x43c2308349068e 0x64169835d06ae 0x1bf439685c50b7e)) (q (w 0xadc2cf86b50b42 0x11ac2d582410376 0x157c09980710ba2 0x24003800500a2) (w 0x13c37385da821f 0x28c0c6819304ae 0x1e3c25884bb0a2a 0x1442e285bf0032))) (q (q (w 0x50c0128027041e 0x28c0c6825701ca 0x83c028802303ba 0x12c428a8025004e) (w 0x662e28019028e 0x1ad403885910a09 0x157c099846b0b3e 0x24003800500a2)) (q (w 0x642b440238ba2 0xad42d38539021e 0x11ac2d58241056e 0x6ec011813300e2) (w 0x1c00280510abe 0x36410d40198012 0x174c12781ff0ab2 0x64c1a685cf041e)))) (q (q (q (w 0x64168831505ee 0x14e401280270046 0xadc2cf86b50b4e 0x9040dd82b5038a) (w 0x1442af846b0b56 0x17440048007000a 0xf7a011c13300e2 0xad42d0872d0382)) (q (w 0x1c423585ab0482 0x157c0dd80230266 0x24003800500a2 0x9425a8018804b) (w 0x11ac2d0872d0046 0x1c00280510abe 0x62a00cc1330012 0x2c43b2402383de))) (q (q (w 0x9e2148492804b 0x157c12387730ab1 0x142bd80190492 0x1242002c009000e) (w 0xb9438340078df2 0x661a587868013 0x5c2027c13501a1 0x9440b84051848a)) (q (w 0x41a038c20d0422 0x44c08240d9822a 0x43e11f82de81cb 0x4ce00283810b11) (w 0xa20c5c59508cd 0x142104193863e 0x16600280588377 0x1caa0e0c00509ad))))) (q (q (q (q (w 0x143bf41dd800a 0x17e002805e84df 0xe2168c00506e9 0x142c44039800a) (w 0x1a6002806885bf 0x19201ac0050069 0x140334065800a 0xde002803680cf)) (q (w 0x1c4a1a6c0050c11 0x1438b4355800a 0x3c0058558800b 0x14021bac619001a) (w 0x159a210c3030a7e 0x1884006800b001e 0x11de1a7858488eb 0x12c6190812100b1))) (q (q (w 0x9e613b827900b1 0x89a25ac013015d 0x9a2011c2290046 0x2ac1b244d784f6) (w 0x14161a1878689f3 0x14ae1a585990929 0x1e1a162c2c50051 0xf741a1856b0eaa)) (q (w 0x121c02484150c56 0xb141b1862705a6 0x23402687390c66 0x1e003856a8a6f) (w 0x121c26c841507ba 0xb4c29b863d011a 0x13416283630c4e 0x52417844d9811a)))) (q (q (q (w 0x136625484d88a6f 0x14a229fc2c506d1 0x64405383d707aa 0xf7a2acc3690a53) (w 0x1eb431e8427000e 0xfe406e86e5088e 0x652003c4d9079e 0x18403184a90092)) (q (w 0x18600380830102 0x10e431e81490e85 0x107422c4195884e 0xe1430c8061032a) (w 0x18626c80830102 0x20422c84150f05 0x109c35841958106 0x18ac1a182e5032a))) (q (q (w 0x186003863300c2 0x121a0cac3430d65 0x1364239808d0892 0x20c04087b900c2) (w 0x18603084d908e6 0x18cc02484a30c79 0x15ac37c8635000e 0x3741f986db0c56)) (q (w 0x1e31384d900c2 0x13400385290a7d 0xd8a003c4d9011a 0x2ac1c640618ab2) (w 0x168439686da8103 0xb1406980608107 0x1bac233404d809a 0x23604d853080c3))))))) (q (q (q (q (q (q (w 0x18aa0e2c1c50569 0x18e402686270442 0xb2417642c5800e 0x1864003879485db) (w 0x83c049805e870b 0x188c0ff84a087e7 0x1884003863904f6 0x2c424683850192)) (q (w 0xbb43c4837d082a 0x16842cf872d0d6a 0x189c069806308ce 0x1c31c83e7009a) (w 0x10040234063858a 0x1e242ef80dd0392 0x1cb403985c30db6 0x119c2d484c90b42))) (q (q (w 0x18e4026862700c6 0x16a426487b7000e 0x18e003863908ce 0x13400380d7071d) (w 0x3a406186208393 0x1fc03e822f046a 0x18cc36980070c72 0x20c235407d80c6)) (q (w 0x13431380070c72 0xf3c0c8807d01ba 0x72430c80630c66 0x8fc061861880fb) (w 0x18e411a86210f92 0x18c31986d3000e 0xa4c14c407d80fa 0x1254248878f0522)))) (q (q (q (w 0x1064261863d0f6e 0x13243d083dd082a 0x167c2d4872d0df2 0x170c03e84710b42) (w 0x18d406985ed00e6 0x18e40318633079e 0x13431382d3000e 0x13614786c2800f)) (q (w 0x18e3aa86f90e35 0x121a039c235043d 0x153c30a407d883a 0xe9c1f5407f8b72) (w 0x34e147817b0107 0x125206ec15702e1 0x91c11341578526 0x70e0e180a28323))) (q (q (w 0x10da0e4c3150799 0x53c1ef421f85aa 0xe1614284f0858b 0x12321d3c1810449) (w 0x5640b8444784f6 0x87610e857e8893 0x17c1f980110045 0x324123822887e7)) (q (w 0x11ce0a1879288b3 0x142c06f8025032d 0x3401b402588de 0x195c0c28696806f) (w 0x13e04b804e8943 0x34005800f0aad 0x7ac0ae44d9800e 0xac611882b082bb))))) (q (q (q (q (w 0x13c6003811100b1 0xda026c2330099 0x7c60f88037800e 0xd56003800b06a9) (w 0x162a285c0970209 0x12441ca81e5065a 0x14a637c8527092a 0x1262298c42901a5)) (q (w 0xfd229fc3e50b6e 0x110424d43f585a6 0x142e09a850a8aaf 0x8b22acc345031d) (w 0x7b40dc455f8196 0x1b622b5c41307ae 0x9e22bdc007001e 0xc841b44279800e))) (q (q (w 0x3c36b457f863e 0x7541084585800e 0x1c002848903ab 0x12dc07a812c8b13) (w 0x46e08d836481eb 0x104a1b3c38306cd 0xe41fb458b883a 0xdc005800f001a)) (q (w 0x4dc06c4039800e 0x6ea06cc26d04d2 0x1c02c41bb800e 0xfe003803e80b3) (w 0x7720e0c0070381 0x1c13741dd800e 0xfc600383f084df 0x163a168c00705a1)))) (q (q (q (w 0x1c007458f800e 0x2e003800a801f 0xd32006c0070019 0x1c002434d800e) (w 0x1e00384b0800b 0x12c62db852307c5 0x8c410081750a39 0x7160e581c482eb)) (q (w 0x41a0e5c2fb0995 0x122cac26d026e 0x122c24385998846 0x170e0b5820a8b7f) (w 0x171621487f102c9 0x122424383af0009 0x9be13785990b9f 0x174611f82350c81))) (q (q (w 0x8a213ec27d0a11 0x2a40ee4509830a 0x9ec22385d3841a 0x121624285d28bb7) (w 0x6e214cc42f0531 0xf220b0c41302c2 0x163c1bf41b98e82 0x2bc02981708793)) (q (w 0xf4c1e8803482e3 0x30604380c08b1f 0x3c005800d002d 0x112e122844a802f) (w 0x117422a81d103f9 0x2c007855c83a3 0x174e3b9864c8abb 0x163a2f1c0cb0b1d)))))) (q (q (q (q (q (w 0x6260c4822d0abe 0x16c22afc4a504dd 0x2ac1b345b181ee 0x51c0a4803c86cf) (w 0x84e0b78212807b 0xd9418e82d1000a 0x179e1c183670156 0x122227cc38309f1)) (q (w 0x15722f5c27f084a 0x25c06a455d801a 0x9042b940d5826a 0x17b623386968ae7) (w 0x19aa304c6d10d35 0x41230cc66d0686 0x942dc41058222 0x41604a8104804b))) (q (q (w 0xaa2310c24f0419 0x17342e442a980de 0x7cc0d9856a8b93 0x188e13c82108367) (w 0xf7218ec31d0051 0x26403246278d9a 0x83a315c13b026e 0x9141074633848e)) (q (w 0x47c09082108c6b 0x18e60f3819e8243 0x1aba31ec28b0ce5 0x4c407646738852) (w 0x412076c0f10ade 0xa5432e40f18272 0x5760ae822c8263 0x98a2b7c28f0cb5)))) (q (q (q (w 0x140e14586f30a06 0x15b2357c16f0415 0x24c01a425784ae 0x1ace002848c8d63) (w 0x197235bc1ff0ccd 0x91410546c3850a 0x193e32786828d9b 0x19da368c28b0ce1)) (q (w 0x25c01a45ad8b5a 0x18f421486d0812f 0xe7a36bc4950da7 0x94c057439f82f6) (w 0x15b236cc2110416 0x92410786e582b6 0x1bae03681048dcf 0x199a383c3d30ad9))) (q (q (w 0x14c432e4713851e 0x14c633e86530cfe 0x12b613c84ad0c45 0x193238bc28f0cc5) (w 0x196434686690562 0xa3c33247198d32 0x1cae1a184c48e37 0x116a332c75d0cc9)) (q (w 0x1a82198c331066e 0x141434446a1846a 0x1b5e36b84908a0b 0x10a624884290cc9) (w 0x1972399c03b03e9 0x1c6239cc65302f6 0xa2c2d647198c9e 0xd8c04083688e7b))))) (q (q (q (q (w 0x161600585848103 0xd2389c7130d3d 0x8fc31f40358186 0x734224463f847a) (w 0x1d0e0da80588893 0x7241e6831307b9 0x13242d0872d0292 0x7141ef41c98b52)) (q (w 0xc9e19383c48e9b 0xaea2bdc00b0af5 0x192a3a9c07700f2 0x170437947578f9a) (w 0x1d7e13b86ae8b83 0xbd23b0c7470de5 0x1ec03a862905ca 0x18a6379866c85eb))) (q (q (w 0x111a3b2c1ad0621 0xd0c32e476983ba 0x7b60f6826a8ed7 0x1623b6c3490141) (w 0xa9424e477782de 0x18643c347798886 0x18c23bec6710cda 0xe7c33342f585ea)) (q (w 0xe7c36587b08c63 0x18c631886968d97 0x14423bfc16f0d99 0xad415b81db024a) (w 0x76e03682a8824b 0x1a2a154c27f0efd 0x1f9439445118c22 0x4c6098866a8c23)))) (q (q (q (w 0xec14a823703e9 0x26c0b1870083eb 0x1c06169820d0416 0x3b20fac2d303e9) (w 0x3b60558253070e 0x1b823c0c1630f5d 0x7c615381f106aa 0x122a3c1c2d30d05)) (q (w 0x7042df45998b32 0x16e23c3c4a90bd6 0x152c1ab40e381c6 0x1e3606580228f17) (w 0x8323c8c2d30f15 0x132a363c4610d8e 0x9cc13a81df067e 0x18741e6829707b6))) (q (q (w 0x15942dc852d0576 0x77e0a4828b0a5e 0x2ba12ac25508fd 0x1b6a057c0950222) (w 0x8cc1c5429782c6 0x13ec07f433f83fe 0xe2e145875a81ff 0xaf223fc2530ec5)) (q (w 0x1a15ec07700f2 0x96439e400783ae 0x132e12c858083af 0x7c2256c0570959) (w 0x15c2c441f183e6 0x6e00d803c83e7 0x1afa01ec01f07dd 0x93c2f342e985d2)))))))) (q (q (q (q (q (q (q (w 0x6e03b801a87df 0x392297c0110f19 0x120422b40e58566 0xdc37042b388ba) (w 0xd0c3ad445786aa 0x7042cc84c288bb 0x166a240c4a50bd6 0x8c428e44c383fe)) (q (w 0x5160a283c68b13 0x137a2ccc1490c99 0x1fc25144a7894e 0x166e141808280ff) (w 0x128a28fc51f0891 0x5c21e5c3cb0e7e 0xfcc29786e702b6 0x1c5c24a415b8492))) (q (q (w 0x12520b8c6f90852 0x7a40fe44298a6e 0x9b20f4c45f08aa 0x1dac32f41ed83da) (w 0x117e3ae865c88ab 0xe229bc44904d9 0x1ec201cc3f9087e 0x5ec11b80b9043a)) (q (w 0x118415840b985ca 0x87607683750172 0x45e0a581170235 0x188c13b81cd04d9) (w 0xac618983c48237 0x756359800503a9 0x15ea189c7970c85 0x6fc12e45e78e06)))) (q (q (q (w 0x64212ec273056a 0x9c408740c7818e 0x9ce27180a08323 0x1b62271c11f00e1) (w 0x6ac12f46bf8242 0x143c29e87648db3 0xd5401b85e68dc3 0x8ce119864a8bcf)) (q (w 0x163a373c34b0f81 0x6c1e640c5818a 0x1bf429c856305ee 0xd14349401b8a92) (w 0xf360b183e085ef 0x7de0fb8287098d 0x131e1a283430d09 0xf0a2a4c3210765))) (q (q (w 0xfb21dfc3bf0902 0xd6a1e1c4670dea 0x1c2e7435b8f02 0xfb63578058800f) (w 0x46608c812f0295 0x1642097c3610c55 0x131c227414b83ae 0x173e1478660889f)) (q (w 0x75e2d681d70add 0x113e22784c70cf1 0x9b413481370e49 0x193c240844e898f) (w 0x125437486fe8adf 0x4fe1c4813e8b5b 0x4fe09f82530f65 0x77409081150a6d))))) (q (q (q (q (w 0x12a425e827b0912 0x14de3ae865e897b 0x1d72327c6010b71 0x18042b242f185e2) (w 0x18061a28149078e 0x183435c81790d89 0xd5c2c88175016a 0xb4c077851b088a)) (q (w 0x19bc32a81ff03be 0x181c2ee86610c5a 0x2d60eb86010d26 0x2d432e82f10d05) (w 0xd1432741758292 0x191432381798eba 0x11fc0ba86410c9a 0x8bc25e878707f2))) (q (q (w 0x13209fc13f0f66 0x16e428d854f097e 0x15c0fe404d8eba 0x172c2dd41758682) (w 0x18b4240863a83bf 0xd062f1874485e3 0x4fe3d98249027d 0x74204fc09f06b1)) (q (w 0x1eca0bac2b302ea 0x1fa426c41d184a2 0x1b743ae855d0072 0x109c1ab85430df2) (w 0x115c23a834502ea 0x2c2bd856905a6 0x151a0bac00f001a 0x3400581750f0e)))) (q (q (q (w 0x1d720bac4df001e 0x5d2159c3450fc6 0x5e42ae41758952 0x1e1c2d1845708ea) (w 0x34007800b0ad2 0x1b2c25e854c82f3 0x11d4024801705ca 0x13641ff857b08ae)) (q (w 0x34005817507f2 0x8720bac179001e 0x115c23a8033031a 0x3c0ba8133002e) (w 0xe426c800b001a 0xe425385528073 0xe6005800d001e 0xb7c22b803301d9))) (q (q (w 0x340078175070e 0xffc12a40338016 0xce0ba83870066 0x157422b804d08e9) (w 0x16e43ae40398072 0xcc01c837482f3 0x3c0ba8133002e 0x164a00bc00b001a)) (q (w 0x119c2c240338096 0x179c2b34039802e 0x4ce0dd848c8097 0x1d7424a87990acd) (w 0x340058355006e 0xe42cf86f9001e 0xdb41608302806f 0xf0201cc34b072a)))))) (q (q (q (q (q (w 0x157424085a3068a 0x5c2c28235006e 0x3c006800b0096 0x157c2ae404b831a) (w 0x2c0258569006e 0x1612025c00d001e 0x12c2bd8017047a 0x5d615883568097)) (q (w 0x1294137830d0ad1 0x161423685a10dfa 0x3c005804b002e 0x157424085a3001a) (w 0x9fc244400b806e 0x1be42938722801b 0x9ec2ca84d6801f 0x47c0ac8070802f))) (q (q (w 0x73c16880590d7e 0x1224245832101b2 0x14c271403784f6 0x13d404a81f28097) (w 0x44025834d00b2 0x9ec244848b0642 0x12c3c380368097 0xd9418f84f0806f)) (q (w 0x12a401b404b86c6 0x14e03782ac806f 0x76c24e8337093d 0x366153800a80e3) (w 0x6ee24881e50929 0x9143af82d1088d 0x12543748592839f 0x7961a2818a83b7)))) (q (q (q (w 0x175a0f9c2ff0729 0x7fc32f421d848e 0xcfc32442558cda 0x2a153c6710cc6) (w 0x196032806900ce 0xdea033c34b0eb1 0xe7c33b4069871e 0x160434c86690cb2)) (q (w 0xb7e1de800a8563 0xab219fc3250841 0xd561368269026e 0x16420dbc29b036d) (w 0x14a1b6c1ff0a0e 0x1d2c2fb405380da 0x93612685d708b2 0x9341bac7d70d19))) (q (q (w 0x1a62126c6830d32 0x10f4005437586ea 0x21c00e437b8876 0x83200ec0df01c2) (w 0x30c049864d0322 0x1ecc141869f0b1e 0x24e12287450896 0x194c32e87390b11)) (q (w 0x64619b83be8187 0x2a419bc2470419 0x5e628d8178870f 0xe3e24385c70911) (w 0x12220efc1df0de5 0x164a1dec48b0a92 0x137c0f443c18b66 0x1425480570636))))) (q (q (q (q (w 0x7a625484870912 0x118c2dc844d0561 0xbdc34142b1899a 0xd1405a864685ef) (w 0x14c2210c2f70a62 0x7fc334439d873a 0x4840b1839d0cee 0x4fe09f84210562)) (q (w 0x1d9c09f80490711 0x774124803709be 0x109416881c1083a 0x11e423d822f03d2) (w 0x110c36a413f8952 0x126a0e0c00b077e 0x19209ec49d027a 0xa2c33740998132))) (q (q (w 0x12a409f85be83d3 0x19840fa868e827f 0x1954323866f0cf6 0x2d432041f58d26) (w 0x4c60988682816b 0xac6346834b0d25 0x15121cec4a904dd 0xd1433e44218952)) (q (w 0x11f40ad443b8d1e 0xe741ff844f0952 0x10f609f83f90f0e 0x118432e81790185) (w 0x113c02483ff05ee 0xfe43c3839d0876 0x7d2061c43d027e 0xfe41ff84a9006e)))) (q (q (q (w 0x1e1c1ce844f0092 0x30c1a2843d027e 0x12a41ce844f0a8a 0x1bcc3be40c38f0e) (w 0xc342a186f90eaa 0xdc1ba817986a6 0x4fc1fc84a90a8a 0xfcc396829686eb)) (q (w 0x1c6400482490a6a 0x1a3432c86990c9a 0xfe41ff817906a6 0x261ba8037027e) (w 0xffc2bb82b30169 0x1e1c1ba813f05a6 0x15dc39940b5806e 0x1a6433b864d0cd2))) (q (q (w 0xffc25480b50cb2 0xdd4169813f07f2 0x240ad803703ae 0x4fc1fc83ff06ea) (w 0x15cc296400986a6 0x1c040b1827107c2 0x8ec0fa824907e6 0xd4c06184a90c8e)) (q (w 0xfe41ff865505a6 0xdc3378693027e 0x1d6c34240b58f0e 0x1a4c0f480b50a8a) (w 0x12a401b80090d1e 0x30c3c3813f07f2 0x7040f880c68013 0xe3c18d845b0882))))))) (q (q (q (q (q (q (w 0xffc3bc848503fa 0x94c0248787027e 0x2d625485eb0b7e 0x65433181ff0ce1) (w 0x1e2c12a82d30f16 0x70409e842705a6 0xfe425480b500e2 0x1241a980c3027e)) (q (w 0x4fc1ff84bd0012 0xd4c1c48736818f 0x2425480c70092 0x95439482a682b7) (w 0x150c3c586dd0d6a 0x4f4169842706ae 0xdc0ad80710382 0x12a40048049018e))) (q (q (w 0x26061813f07f2 0xdb433c80490261 0x1ce411b81ff0172 0x194c32e86450cd6) (w 0x24061813f07fe 0x1c6254826f006e 0x12a4038826f0cf9 0x1c6004813f07f2)) (q (w 0x10405cc0ed0842 0xfe433e807107fe 0x62063c009027e 0xb943d8857d09a6) (w 0x3b42a2867881db 0x12a433d86530cba 0x243c3813f07fe 0x1c405c80c700e2)))) (q (q (q (w 0x1c609f83ff0082 0xe2405a838b0499 0xe7433e86790e6e 0x30c09f83f90952) (w 0x19aa05ac0710012 0x2d4254800904de 0x2d609f83ff097a 0x8ec0a480250929)) (q (w 0x19140b1828b0076 0x1dec02f86530cd6 0x92439b852f0702 0xdac024847d006e) (w 0xfe41ff84a9016a 0x260388009027e 0x155a012c2fd0395 0xa8c00540378776))) (q (q (w 0x122c1d8834c8093 0x1c6055863280bf 0x8e114815f0045 0xea405381cd002d) (w 0x18a00bc11f05a2 0xe9c03240b58686 0x4406840b98ae2 0x4600881068187)) (q (w 0x192009c013020d 0x2540324085810a 0x31e0818064812b 0x192052c0a500c9) (w 0x29c03240cb8196 0x29e10a814a80cb 0x3461e883d30d61 0x1e02f800700f9))))) (q (q (q (q (w 0x30a02fc3d700c9 0xf4403240c38276 0xbac18e40ed87a6 0xf1c18a84728207) (w 0x4d40094107878a 0x4d40084097812e 0x8e43544011812e 0x3141be409783fe)) (q (w 0x4c63f3876e818b 0x4d61fd818507ed 0x154209ec3bb05bd 0x12424f413f848e) (w 0x52e19d83c48093 0x56e0ab82990921 0x57e1b4857f0051 0x1cb437e835b07c1))) (q (q (w 0x56c0a285ee82f3 0x5162b285b903f2 0xf4c1e880650e0d 0x2dc05986ac82b7) (w 0xa7414d800a8167 0x8ec06f40b784d2 0xf5401441858292 0x70610187d8832b)) (q (w 0x9c4234871f0579 0x1bbc0cd41cb8422 0x8f40e5419b88d2 0x7a613882bc8397) (w 0x85c14781e505e1 0x82c123861f0ea6 0x185c055862503d2 0x1c9c120819901c2)))) (q (q (q (w 0x169c2d485ab0a1a 0x1e403a807708ce 0x1d611e81cb0136 0x1d603a80090c6d) (w 0x1d40b1823d0335 0x169203ac0090c6e 0x1cc406f40778e76 0x1dc0e8863680f3)) (q (w 0xc3206fc0750c36 0x11403a807b0036 0x1e1c31682d30086 0x6e03b86370c4a) (w 0x186c00d83ff0e15 0x94403b863700ea 0x1dc31b80750c36 0x159422282f48037))) (q (q (w 0x6e06f801b0b4a 0x1ac03680b706a9 0x11b43e383708087 0xbc01883c2808b) (w 0x119c30740758c1e 0xb40a4807880ef 0x1de409e40798056 0x1d6004807480f7)) (q (w 0x37e016803106e5 0xc6015803105e5 0xc203bc00900ed 0x1dc2ff85a70a72) (w 0x17c411f80788063 0x1e603c85f080ef 0x119c2cf875501bd 0x2430780c90c06)))))) (q (q (q (q (w 0x1d14004860f00ee 0x1c203bc0750c16 0x169c286819702c6 0x183c017802b08d2) (w 0x17d411e80310012 0x1e4004860f00ee 0x183c03b85f5047a 0x114307402b8012)) (q (w 0x1a92022c34b0012 0xa3c039844d0b56 0xac2fc802f005a 0x13e2016c0090c1e) (w 0xe0c06283670206 0x1d430580450c06 0x184c24086070062 0xac2fc8235005a))) (q (q (w 0x8d403c80090c1e 0x24307802b0bf2 0x99408681288057 0x1adc33a402d84be) (w 0x9ec0f083bc805f 0x8a406182248063 0x1ce30885b8808b 0x12da03ac01b0f1d)) (q (w 0x6c25940778036 0xac00d805c80f3 0xac00d84b880bb 0x6c01584ba8187) (w 0xac00d812c818b 0xac00d86aa81bf 0x43601586ba8207 0x1492096c02b03f5)))) (q (q (w 0x12ba0cbc01b0056 0xac00141998056 0x6c015862e8007 0x72e01585fc8337) (w 0x11da0e8c02b0d71 0x6c29441e18056 0xac07a41e58056 0x6c14c40f58036)) (q (w 0x6c2d841e98056 0xac01e41f18056 0x11e00d8046807b 0x15520fac01b09a1) (w 0x920fcc02b0036 0x512012c01b0056 0xa2c01b0056 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134340),(2,1671357),(3,17181794517),(4,249),(5,13825851550),(6,17181802669),(7,15237857384426896056402),(8,119857237680279),(9,981891931754954907),(11,995412628187947157),(12,188023401308247),(13,17),(14,693329840980671586912967008264),(17,1035929081647267990),(18,264946674236686412472698241028),(19,1720444883825385534),(20,13691822274),(21,7),(22,777511577262194832877031866391),(23,1116994974384062515),(24,9445728381117935345834),(25,572017631923200022),(26,873798943896707223),(27,140754602877135),(28,856757882518388721267054854220),(30,3136320315491635994658),(31,1245321),(32,1376393),(33,1144017671995867295),(34,7896035226495579611288),(35,4021867631413578399748),(36,9445881505703886545070),(37,8744747601617900372123),(38,69824827285529),(39,117658147291287),(40,833266547921559714),(41,139651869827254),(44,13691617436),(46,222656339492894),(47,129206912041109),(48,8120729636),(49,1860056470931521615),(50,117111008805013),(51,572007186294161470),(52,9150584977888942162070),(56,117110270623897),(57,210563859538007),(58,1747438439814627332),(59,1783467236833591300),(60,1805985234970443780),(61,1153061707306426551),(62,17181794524),(63,4685954936513042751510),(64,1117013668229980356),(65,572017632728301606),(66,13020446739),(70,186926976655445),(73,1144041311227420798),(74,106663500800149),(75,544980638848442409),(76,873787398487720084),(79,1531270608053313561),(80,1243008891927830546),(81,1369121227842879528),(82,106663500783765),(83,11438125272444625674278),(87,116558635663509),(89,14456936645532034035208933836733857796),(90,1860056470931546191),(91,927844889882189994),(92,7932973754488771240105),(94,10256632915856673923090),(95,10256777031044749778962),(96,10256777044239291965461),(97,224855362748446),(98,213860246470686),(99,986394983572717723),(101,968380584794800279),(103,3449189),(104,15503384725),(105,572017632728244265),(106,117659959255191),(108,1148531167496429742),(110,94569275646117),(111,217708537167902),(113,25703579684),(114,8634112158326697738395),(115,1612358492768493638),(118,15503892629),(119,3449173),(120,122608030015637),(122,980472087971674499862600310788),(127,14351972229807048187922),(129,215509513912350),(130,102265185853589),(131,871542733763391477445872893956),(134,1751936541212688388),(135,66524614721561),(139,118761551306910),(140,12684894363),(141,918837139931873428),(144,14832402589),(146,3568263526443546791099684667418792828747341842),(147,17114652894),(148,1270064574820999191),(150,1787965338231652356),(151,65592084914384825035800735),(152,170982581428279),(153,129207381754012),(154,1071983718196240553),(158,140202699579566),(159,117110606323865),(162,126941897014442886485450756),(165,23622967373),(170,15975105570906134839331),(171,25636626463),(173,127007888703656),(174,7010600518157178593430),(175,1067474072261640340),(176,71939794188730202393526444),(178,1612358492768493606),(179,195720317870121),(180,1747420847360221218),(184,1860115304400994431),(186,1585453991516061773),(187,1612349146650714147),(188,1878102205388177476),(194,1261030437330010120),(196,1040449724174753967),(197,8120844338),(199,8120868946),(200,131406606549150),(201,15906414786),(202,15772254405),(203,8518876980208196590953742249377796),(204,1769950939722170372),(205,6896229738623997239903726631813124),(208,69827109412967),(214,1342104577746755623),(217,8707921659766834151599),(219,1058448729051619482),(220,69826370994208),(221,25636626479),(224,227054654545955),(225,1369127825113989160),(226,1441211808303480877),(227,1441185969377484837),(228,25300672537),(229,1751946989861617668),(231,1062966622598652073),(232,1769961388371099652),(234,120959970680980),(235,139650460467263),(237,572007186294095894),(238,1941660),(239,8523481147),(240,1787979085415464964),(242,124826276825642826216390686),(244,1751970081485447198),(246,103366643802266),(248,225328059175747842285173432324),(249,1558304301049856067),(250,22971214066320769101824004),(251,1441184319506030617),(252,25692219515670119061798916),(254,97318457409704),(265,846777896626626708),(270,118210252169369),(271,66526158405709),(272,8120885333),(281,1116976278525124663),(288,3547457),(299,9150404808061968646292),(301,22817710100),(302,792376528107145132633334587418),(311,2097365),(313,1274534089319424018),(316,13691756731),(318,129205368479917),(340,12282339497),(344,1144034166481862739),(353,1663173),(354,195720317820963),(355,1144036913717919918),(360,14832804012),(364,1342104578082299938),(366,22951944259),(369,196819964190799),(372,572013783364026447),(374,15436726471),(375,1396148323836420134),(379,1144034166347645011),(390,22817759317),(392,896368328881499156793367478314),(393,96720928442545886531616816),(403,23622967367),(408,1153051261945897136),(411,103366375186580),(415,10441334571815429300290),(416,127008022913193),(422,140753260478620),(431,8121057316),(435,118211795779737),(444,7248502869),(445,16040943774),(450,1396148323836420118),(451,103366375219353),(463,1396172513293557801),(467,855785096552456355),(475,1040435979809480854),(478,1153041365602893980),(479,122609909481630),(480,12618428731513885122647),(484,9408807860376494784662),(485,572015983461007392),(486,23892107332),(493,210015244632123),(497,11585127268431583174682),(498,27985068082),(502,918837690426007708),(503,118211795558553),(504,15906349205),(505,69521056876091378421235864),(506,495455339551563846),(510,17114693820),(519,128656686538949),(520,195725687423084),(532,8523333657),(536,210015244574799),(539,66526158405700),(547,15839494331),(548,11476992165),(549,127006345191593),(551,119861130461267),(554,963886880704323638),(556,118209782268057),(558,572013783364051006),(559,1720491618102927444),(562,69827109044279),(567,3449113),(576,2089179),(578,130306960457881),(592,9150409311109021220904),(593,210015244607591),(597,17114579134),(598,104466155413652),(600,14130777950603501297690),(602,954870333856481429),(608,117110606168217),(609,69824491774007),(610,572015983461023794),(611,9372022453122037629098),(612,3514721),(613,210018935758907),(614,28253503538),(615,28723265586),(618,140754602647727),(619,12752216234),(621,188022595969094),(622,3514715),(627,3350805),(628,3186967),(630,3252503),(633,1441185969646010393),(634,8744810636617775857818),(635,206716306710561),(636,120960709206169),(637,3186971),(638,3219739),(641,571990141984653338),(642,12618626906384996556885),(644,1040432681274646678),(645,102265051635863),(648,15533275520426828275762),(651,3416427),(652,544985588529823794),(653,3449143),(654,11437553313642615029798),(655,128654538793125),(657,3416379),(661,572007186294095922),(662,11806488197316097802265),(665,3416411),(667,1720492717614555222),(668,3481929),(669,3219787),(671,572017631319015474),(677,22884794418),(679,3449175),(680,117110606332057),(684,8120918101),(687,2089173),(693,71939794188730202729169068),(694,101166345371796),(695,117661972283475),(698,3088409),(700,12617973923),(704,210019204644991),(709,130857655943338),(713,188022595969046),(715,186922681647181),(716,139648178307105),(717,860257355198947366),(718,27918327867),(726,572004987136688190),(727,69824491774002),(730,11437553315291949621270),(735,2097372),(736,21542985787),(737,103366442426531),(738,69826169856038),(740,1245189),(742,204805),(743,981884782848458815),(744,100065759666233),(745,139648178307193),(748,186931338715141),(749,120958829920409),(751,2883661),(757,2097325),(758,206724830904422),(761,229254281846834),(765,572023677089415223),(770,128657827389637),(772,9150639029325103300719),(778,188022327517206),(780,963886880972759098),(782,210030344265807),(784,103365435662484),(785,112162736734356),(787,8121057348),(788,1720492717882990678),(789,873803341943267476),(792,93700901641122298884218921),(794,100616656683156),(796,57732997076640522871013512),(798,1053944575909773375),(799,92369178271801),(818,1720503712730833002),(825,14093884488297558270007),(848,100066833408057),(849,12550701204),(850,25233924151),(851,196825936879654),(857,15839494348),(858,3383607),(862,22885163070),(864,93695551328666912121307177),(865,954863182198333499),(867,1531327239747706931),(868,3481959),(870,103366375317668),(871,17114579151),(872,1035930177400258623),(873,8634112156673470488639),(875,1720503715952541823),(876,94904624722236330264117283),(877,23891451940),(879,180325209112584),(880,65804128296009008342655520523503894567),(881,116554340130821),(882,101166345396372),(883,1540281106178695193),(885,113811936993429),(886,1558295504352665629),(888,8120631301),(889,25636626491),(891,2892123),(892,3383679),(893,3137913),(894,3416405),(895,188022327517254),(898,990910129816936596),(899,127005942415508),(900,190221619208218),(902,1040453574143271062),(903,140754603008190),(904,990910679573176515),(905,1144050657008746559),(906,12752216218),(909,1053942376886517823),(910,2883615),(912,3449209),(915,3514649),(916,196819964190807),(917,4685954936513042751538),(918,3416421),(919,69827109437496),(922,1720568580225490976),(928,23690469486),(929,1058458075168858268),(930,127005875314838),(931,3137657),(932,1148521271623344282),(934,13135522966450578235428),(935,8120631328),(936,190221619224602),(938,3383639),(939,193530690732152),(942,25636626487),(943,102816686645417),(944,8523817019),(948,14765482140),(950,10182985580287610781717),(951,210015244214327),(952,8523817022),(953,991257),(954,828762948092846230),(955,112161528783004),(956,140754602614959),(958,12618608891993601294394),(959,103366375350441),(961,139652204838981),(962,544982289659396116),(964,23891640405),(968,5704925234),(973,38387453335714659312222246),(976,195720251088973),(979,8120868900),(987,2883613),(998,2883609),(1002,1612349146650828835),(1003,6912925781),(1007,8523817015),(1010,3449191)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2102529,get4 s2102529 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2102529 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41e015801b020d 0x6e015801b0165 0x1d2015c0c500e9 0x81c0d140b3821a) (w 0x3fc03a41a38412 0x166a07fc1470286 0x7ee114822702e6 0x85e32c86f30ca1)) (q (w 0xd9206cc2a501b1 0x93c109423780ca 0x8e60b586348427 0x2ac16884830425) (w 0x9614380248493 0x8ec0c280c101c1 0xa0410640c18292 0x1ac1df411f823e))) (q (q (w 0x119c348406f80de 0x13b406f41858012 0x92c01a822881bf 0x9460e682d0849b) (w 0xec0fb80df0181 0x37e09885b48183 0xf62098c1e900e9 0x6ec08141f7896a)) (q (w 0x42c1cb425382ae 0x14cc2dc80ef06b2 0x42c07e42558b6e 0x4f402442698112) (w 0x86a01bc4d5006e 0x2943834049810e 0x14f2043c3d307a2 0x71c1af4297825a)))) (q (q (q (w 0x87433c4299838a 0x5fc14682188537 0xa3637181e082ff 0xc4090824f0891) (w 0x9ec1fe83bd090a 0x362018c5bf0902 0x10fc3878135066a 0x99c2444121824e)) (q (w 0x107436783330826 0xa8c150800b0882 0x4d619886ce824f 0x65c37680250729) (w 0x9626784cd09ba 0x65e25586cf01b1 0x1a142af82210cf5 0x12943bc8197027a))) (q (q (w 0x86209ec0090d22 0x8da100c2c50402 0x2bc35142218e22 0x1c3a11bc2470e2a) (w 0x49c24e4267894a 0xc02093c439094a 0x157c3494297852e 0xa8e3b986468543)) (q (w 0xff2153c76d06b9 0x9c43498789082a 0x1a4423585a10e5a 0xace150867b0012) (w 0x195436681630f4d 0xacc11a823d0cc2 0x1a44150867b04e2 0x1a9c1bf42b38012))))) (q (q (q (q (w 0x8d409e8660857b 0xb1600486910d26 0x19bc20a827b07f9 0x4f433081ff05a7) (w 0x119c2d0869307ca 0xb4a09ec0090d22 0xa0c10e8661050a 0x198414f821c85a7)) (q (w 0x13b433780bf0436 0x50c07f807704c2 0x177416982b7038a 0x167c35a852301ae) (w 0x1edc1a1834908c2 0x904162813d089e 0x16842d484c90b56 0xacc004869108ce))) (q (q (w 0x4f634982a10cf6 0x1054187800507f9 0x1e2209ec693027a 0x4f423385a10e5a) (w 0xa8433d80090d22 0x1d240088226827b 0x46123829f070e 0x24348813d0545)) (q (w 0x6fc04780fe827b 0x97c13082b7056a 0x148c35a8241070a 0xa142d0859f0b56) (w 0x1be4379408f83fe 0x1c3405241c58b3e 0xfb20c3c1870ada 0x61210dc005070e)))) (q (q (q (w 0x96a0e2c13d038a 0x19ec0c285a10dfa 0x9ec106813f0136 0x61612381c50cde) (w 0x4f2024c08b0091 0x173c004869108ca 0x22e09e81850cc2 0x24348823f0e9d)) (q (w 0x22e04586470292 0xe0c0758123022d 0x2c432680bf0156 0x43c13a801c817f) (w 0x10405f803b0292 0x66400184eb09ca 0xd2c1a882b105ee 0xe142f983e5068a))) (q (q (w 0x168432c839103fe 0x16a4393859f0d6a 0xbec21a8408803b 0x161c03b814b082e) (w 0x16a426485a10a2e 0xbfc17d80b2817f 0x3ae004869e8167 0xada08bc0090ce9)) (q (w 0x94a09ec1430526 0x13ec03a414b8862 0xc8418c8412830b 0x19e17280668333) (w 0xe620e2c4810115 0x6c4136425383e2 0x3dc05941b184ee 0x179433a869b01f6)))))) (q (q (q (q (q (w 0x30c2c640fb8012 0x174411986668187 0xbe41cc42338012 0x127418c856a84b7) (w 0x17ac244807d000a 0x107425281270872 0xd440868168824f 0x4361f285f30d82)) (q (w 0x13ba0b4c0090ead 0x2f417380038006 0x6160c280fc84ef 0x312150c3cf05d9) (w 0x17ea151c1570376 0x2434b42b1846a 0xb16004864a8567 0x1a2a169c0090d01))) (q (q (w 0x241c642df8012 0xbae004866685cb 0x1792176c0090d35 0x2432b42f18012) (w 0xbd600484a085e7 0x20217bc0090bd9 0x2438940818012 0xc06004851085f7)) (q (w 0x1a218ac0090c61 0x2401740698012 0x95e0048256805f 0x57a004c0090c11) (w 0x32c116415f815a 0x3241258228845b 0xc661d0808a8497 0xbc218dc0b10b25)))) (q (q (q (w 0x91c10d431d8de2 0x46e02b811a8437 0x7e200fc01f03e9 0x173400d40218042) (w 0x4624080108037 0x95209ac4a50269 0xc1c04541f5868a 0x9561da808a83f3)) (q (w 0x22a183c3090115 0xeac04543098772 0xc16182808a8643 0x22a198c3a90115) (w 0xeb404541018202 0x31e063808a8667 0x22a19ac3a30115 0xe44084408b874a))) (q (q (w 0xc2e1c8830a8213 0xeca009c3910025 0x1294090433b8722 0x75602b81d48243) (w 0x7be22c81ef0439 0x1a84175823105e5 0xb8e21582e28463 0x8140a080b30735)) (q (w 0xadc0df81ab08c2 0x3e41318261056a 0x1ec0cb41418512 0x71c086407b894a) (w 0x21a086c21902fa 0xf4412380350a12 0x340fe408787a6 0x3609084a5026a))))) (q (q (q (q (w 0x1bb416e80b304a5 0x14cc3aa81c1040a 0x119c2d0859f0316 0xa9400641218696) (w 0x3620a826701b2 0x7da06cc4830d8d 0x47c0b5816f05a2 0x91424686cd041a)) (q (w 0x8604e8020823f 0xf94384820303e1 0x27629981f30a66 0xbdc012800d005d) (w 0x158c2d0871d0fae 0x9c413d8117013a 0x10542af848905a6 0x129420c841705e2))) (q (q (w 0x3ea006c1c50696 0xbb2012c1170406 0xbc3c8400d801a 0x3416f807b006e) (w 0x360e28345094a 0x1294006826f05a5 0xae40d480a2801b 0x3e407b802a813b)) (q (w 0x10b421784030732 0x6ac1a782528147 0x99207bc40d072a 0x14fa07cc4610726) (w 0x28a012c397004a 0x14cc07b40a38a66 0x105c20c80a30a2e 0x3407582f105da)))) (q (q (q (w 0x101c07c802481ef 0x148c29980a301ee 0xbb420c841705e2 0x34075828b04b2) (w 0x9600680eb0b3a 0x12542dd84c9020d 0x1c52051c0eb05e2 0x106407980a30506)) (q (w 0x10bc2168025022e 0x28e176800d01d6 0xe642998563020d 0x3ac217842d05e2) (w 0xbb420c80a30806 0x1d0408340a3801a 0x3ac176841905e2 0x50c01540f7801a))) (q (q (w 0x28c07b402b828e 0x3e619e81b881ef 0x3e41a881470309 0x16c17883950732) (w 0x12442db853305fa 0x106420b80f705da 0x9400680eb05da 0x94426b405b8146)) (q (w 0x14c223827b0982 0x4fa07bc2c505a6 0x5cc12540f984f6 0x3ee39482df07d6) (w 0x1f3416280f901ed 0x16ec264811705a6 0x3de0758291092e 0x130416881cd0085))))))) (q (q (q (q (q (q (w 0x45c162844704f6 0x1f340ec800b05a6 0x125c2dd84c901ee 0x94051805b0522) (w 0x9600680eb082a 0xacc00480730945 0xcc4223405b85da 0x3cc258849480e7)) (q (w 0x3de19880a38116 0x14b2083c3170d65 0x21c0ad82c5045e 0xbac2de82410e8a) (w 0x45c14580f7092a 0x41c04581130a16 0xcc4246827106d2 0x1bac19a40f781d6))) (q (q (w 0x22a089c605081e 0x3da078c31901e2 0x81c113413581da 0x142c1f1813705d6) (w 0x45c13880f3020a 0x16c16f4105823a 0x7ec119411d81d6 0xddc162852d045e)) (q (w 0x41419a811d0706 0x9c4078811306c6 0x9042db85230012 0xbb415980270b7a) (w 0x41607581170516 0xc64045813901c9 0x4d40828369020e 0x94198848d00e6)))) (q (q (q (w 0x96169800d082a 0xb7a039c1390211 0x32c03440e58c2a 0x4161e983d1010e) (w 0x16ec264808702d1 0x96401780eb0de6 0x2c406480e4823b 0x3ac12381fb01cb)) (q (w 0x24159813782d2 0x16ec2a784c901d6 0x96401783db0b72 0x4740a1c0eb0012) (w 0x153c2648136823b 0x3ac25185b90b76 0x3ac01280090566 0x55209bc2ed001a))) (q (q (w 0x1f5401e415582fa 0x5560d58154830b 0x9d40a3809d04bd 0x7440e5851500ea) (w 0x904069818502aa 0x16f429f87e50a46 0x19cc14a85b90b6e 0xacc004813705d6)) (q (w 0x9408e80eb05e2 0xbb420b8419001a 0x1d426487b6813b 0x14fc24c81cb0b76) (w 0x9d4281413785e2 0x72c096807501ea 0x130c1788349068e 0x4dc216842f080a))))) (q (q (q (q (w 0xf1a07ac2eb052a 0x148c264826501fe 0xd143b785b70b76 0x130c000829505e2) (w 0x106420b80f50356 0x16ba000c0eb05d6 0x3d607582df0686 0x116406482c7030d)) (q (w 0x3fe123821d03de 0x4de18482550015 0x96407f84290589 0x3d41a080eb0516) (w 0x9408e809d0002 0x1a2000c2ed001a 0x6c405280d1026e 0xf4402c80c70236))) (q (q (w 0x111c1e983330642 0x941a9841500d3 0x124204ec001022e 0x16e40ab87b70262) (w 0xb7c1a184cd0aca 0x106420b82f1013a 0x94176800d01d6 0x3f40958498813b)) (q (w 0xe5438484030112 0xd14266855b0b72 0x1c2408580790a02 0xbc41ac84cd0ab6) (w 0xd140758419082e 0x3404e83450a96 0x276000802505da 0x39a052c3450989)))) (q (q (q (w 0x14ec20683110582 0x131415940d18206 0x3404e80eb05da 0x5f409686e081eb) (w 0x12642db85170106 0xd24052841905e2 0xcac07340fd868e 0x4b428781ad081a)) (q (w 0xacc17682f102fa 0x3ac1a383490012 0x16dc3f285170106 0x106407e84990b72) (w 0x24159800105da 0x3d400680eb013a 0x9ec08f4083804a 0x2740008117082a))) (q (q (w 0x27400482b301f6 0xc42073c00d01d6 0x14f40d6840d0656 0xfac1f4812d0a1e) (w 0x145c07382f302ee 0x9c2dc85b70fca 0x24052841905e2 0x3ac000809d0566)) (q (w 0xd1c1a482ed001a 0x20c175802501ea 0x112411b83f2804f 0x87413d84d7023e) (w 0xb7c013828305f6 0x105404e80f50686 0x45c0128353001a 0x91422440278002)))))) (q (q (q (q (q (w 0x1c54057820d0422 0x45c041c27b09ae 0xc8204ec28306a6 0x86c03580950026) (w 0x834224851f02b2 0x135c38a81150416 0x274223827b048e 0x25608b828305f6)) (q (w 0x1ae035851f0085 0x12542dc80cf0db5 0xc8402c409d82c6 0x27604e80ea814b) (w 0x1a8c04d86bd06b1 0x118408b80eb013a 0x940008027012a 0xa8a000c415001a))) (q (q (w 0x292006c6f900c6 0x177c0f840258666 0x9e17882df05ba 0x18e17582310f35) (w 0x18a04ac72b05bd 0x123c17582fb02f6 0x1bdc1e3406385e6 0x404045409d872a)) (q (w 0x3d609b831881cf 0x31a07dc1f90631 0x192063c3d507ae 0x9ec2a840fd8b86) (w 0x83c0b5809881ff 0xebc079836905ae 0x1544138800507c6 0x1d742db8523022e)))) (q (q (q (w 0x8c4055846705d6 0x42e117823301fe 0x47624781d70ee1 0x45c26586fb0215) (w 0x474117823301fe 0x42e119822f01fe 0x47e11a855f0cd1 0x84a095c0b10216)) (q (w 0x157c075413184fe 0x2c4085812b02ab 0x3fc08e811e8257 0x22a08fc233045e) (w 0x3ac08581db01aa 0x45c09582850abe 0xb0c08f82eb05be 0x3fc09882d106d2))) (q (q (w 0x8cc055823107de 0x3dc02d40d5845e 0x4e40c8806f02c2 0xb0c18f808b0632) (w 0x7541b4827b000a 0xdac075822f041a 0x12c22340ff8662 0xb0c078808b0ebe)) (q (w 0x2ac19882e50102 0x2ac162823b05e6 0x12e1b5822f01fe 0x5c3a281330011) (w 0x82c02781110892 0x3e413584d7041a 0xa0c145811704f6 0x12c1b5803303b6))))) (q (q (q (q (w 0x5e07580d5045e 0x32c09781090131 0x8ec17982390172 0xd941b482c505ae) (w 0x1414082d10e0a 0x83c10681d304f6 0x79c1554033845e 0x13e114819f0276)) (q (w 0xb5c11080b90302 0x13c1d340ff86c2 0x18e4155404f8302 0xf54176410b8446) (w 0x5cc17a81118b8a 0x3ac066810b044a 0x5cc08840cd85e6 0x3343a282290566))) (q (q (w 0x8bc104804f00ca 0xb1411d82f301d6 0x33606a80330156 0x41e880e30dad) (w 0x82c09980fd02c6 0xbcc056822f019a 0xcc05582c50476 0x4a066c0eb01aa)) (q (w 0x3f427a806b80d6 0x73c2bc820b0266 0xaa416880cd04f6 0xb1401f823b05e6) (w 0x8bc01980ad0156 0x2b40ee40cd81aa 0x8bc106848d01c7 0x13c182806481fb)))) (q (q (q (w 0x4da085c20901e2 0x32c18c82290306 0xda411c82c305ae 0x3f413d80050216) (w 0x35411783ef007e 0x324162410b8662 0xbcc0ad80230476 0x5c16f80cd0216)) (q (w 0x11200bc0d5045e 0x157c00b40458302 0xacc033804a802f 0x2c411d82f30e8a) (w 0x19e07580d5002e 0x19c16f80cd0215 0x8ec17980eb0516 0x3ac1e4808080cf))) (q (q (w 0xbb419183390796 0x1941ea82c90596 0x36c11481830302 0x5c05887450566) (w 0xbcc15482d1045e 0x20606a82c50476 0x2041b087750441 0x5c058822f07e2)) (q (w 0x8ec17982a905a2 0x772040c0d5058a 0xb44040848d00aa 0xb1411d82f30552) (w 0xcc172408181aa 0x9ec08b8067038a 0xb44040820d06ca 0xb1411d82f30552)))))))) (q (q (q (q (q (q (q (w 0x832019c22f01aa 0xcc0028059015a 0xb1411d82f30552 0x12a019c0d5045e) (w 0x2f40918109038a 0xb5c27480850132 0x5ac12183690a42 0x5c0588215031a)) (q (w 0xa0400280f901ae 0x74c168870505be 0x2ac06a813f00e2 0x374114404b8066) (w 0x4fc0e9804b00cf 0x5c058803300e2 0x18fa00bc0d5045e 0x82c056805902de))) (q (q (w 0x8bc002813f041a 0x1b92019c01701aa 0x35403880ab045e 0x20611e86588097) (w 0x464074819d0499 0xda416b80350132 0x2ac09f804b02d6 0xebc06a822f00e2)) (q (w 0x11411040358066 0x76a022c3af05ca 0x114019404b8516 0x35400b80350c7e) (w 0x7740e74045845e 0x18fc019805501aa 0x68a042c017006a 0xb2c191845108a6)))) (q (q (q (w 0x82402780ff00ca 0x1961bd858a809f 0x2e404c862b0211 0x8e41b482d70196) (w 0x108c2df804f0173 0xebc02a80fd0216 0x35411780170c7e 0xcc0428045007e)) (q (w 0x15405c4017806a 0xd63b8864c8067 0xf7200bc55f002d 0x2b41b48045859a) (w 0xadc138848d03ba 0x427c82c50292 0x16f412085b9019e 0x5c175828f092a))) (q (q (w 0x69c0f88134810b 0x97c02d82dd02a2 0xc3c138851d07c6 0x1acc246802f022e) (w 0x123c1788017088e 0x16e42a7851b051e 0xb7c3ae85b70a46 0x2e617682eb010a)) (q (w 0x2ac1b483d10325 0xb1405c82df00b6 0xbac04282df009a 0x16ec2648168810b) (w 0x336175875d0173 0x4066804506cd 0xbac3ae85b9019e 0x2ac079811a808b))))) (q (q (q (q (w 0x14ac1628397005e 0x11416f804d0696 0xb443ae85b70a66 0xbac14780850662) (w 0x334075404582aa 0x9c092404d8abe 0xad40a88147037e 0x8641f1825f056e)) (q (w 0x153c29184c90482 0x16ec2de80bb0a36 0x132c06f85b90b6e 0xbc08b827105be) (w 0xbac223848d0e0a 0x96c2c540278156 0x6d408d84c701e6 0x45c1e78314810b))) (q (q (w 0x16dc28d8533010a 0x9243ae82f30b72 0x9c19882d10906 0x3ac17d804d0156) (w 0xbac00b855f083a 0x9e02280070802 0x142022c1f901e1 0x57c108820d002a)) (q (w 0x123421281dd015a 0x17042964015804e 0x54138827b022e 0x157c07582c5002e) (w 0x2c43a28066802b 0x3ac02d80f70096 0x45c013855f0846 0x1c140e9800505be)))) (q (q (q (w 0x2ac07c8247027e 0x56013801500e2 0x11bc070809b0821 0xec1e38565019e) (w 0xbcc0008017058a 0x4fc16281490efe 0x5401382d104fe 0x45c14184ac802b)) (q (w 0x38437984950136 0x158401d846f0df2 0x1dfc1e382f30aca 0x3ac246814905a2) (w 0x4fc162855f083a 0x12e0138015002e 0x33c1b482cd0799 0x1c405584950b72))) (q (q (w 0x16f4120852d058a 0x45c075828b092a 0x9c413d84830abe 0x9c00a80070096) (w 0x38c1b44007802e 0x541668626802b 0x56003848d082a 0x5b4108816f04ad)) (q (w 0xac1e340278422 0x1be430e81bb0bbe 0x174c2d484c90b3e 0xb4423885c9037a) (w 0xae00b8015000e 0xa0c24a87510d19 0x12e08d84ad01e6 0x19dc32c834b012d)))))) (q (q (q (q (q (w 0x75c24a86690d1a 0x167c29986f90096 0x46a025c4710b42 0x182026c62300d6) (w 0x19dc053801d029e 0x1ad424a85e90cd2 0x11a40eb859f0df2 0xd9c1668029009a)) (q (w 0x2ac09f81310096 0xcc400380170056 0x541d783b105a2 0x1b4150401d8abe) (w 0xa6039810906fe 0x14c009830b00c9 0x9f40da811b0086 0x19dc0ff85188027))) (q (q (w 0x1be424a868d0cd2 0x75c021c4710b3e 0x12c0ca83668097 0xac055813f0026) (w 0xec41988007002e 0x54168801d075e 0x44c1b140138abe 0x181419a401581e2)) (q (w 0x541b2401d8116 0x1c0878034802b 0x4c13d81d704e2 0x14ec01c402b8abe) (w 0xa4414581030cda 0x1bcc32640358526 0x1141b240398c86 0xe200ac3af002a)))) (q (q (q (w 0x16ac37c824109e6 0xc6c33640458b3e 0xa0c36b828b076e 0xb74170801a8097) (w 0x1a3414384db0b26 0xe4025801b8cee 0x1d5437c814d008a 0x136c336404b8b3e)) (q (w 0x12441458035065e 0x14cc02280390036 0x167c3aa86f90b42 0x54235804b0802) (w 0x5c1728221029a 0xc3c13d8271000e 0xac0098005075e 0x1940d9815c802b))) (q (q (w 0xc640658309026e 0xebc0fc83d707aa 0x41c18c401b8846 0x3b40c48369026e) (w 0xd60028423075e 0x594068815105b1 0x17428986d30da2 0x190c18981490e6a)) (q (w 0xa4c148828b0c7a 0x11414180350ba6 0x1b242d0851704e2 0x13242cf86f90b4e) (w 0x11ac2d582410b52 0x5400d8017000e 0x9ec002827f0056 0x12542cc401b8026))))) (q (q (q (q (w 0x16ac37c8241056e 0xa404c40358b3e 0xf5c1ea805f0196 0x85a014c28104f6) (w 0x112c3218313028a 0xa0c36b863d0516 0x30416686de8073 0x3b410b83690076)) (q (w 0xca01dc2150896 0x30410b8245009e 0x9bc01d869905c6 0x19dc1b58423042a) (w 0x4c00283af04f6 0x193433b869d0282 0x9c401a82830072 0x148c390803f04f6))) (q (q (w 0x1b2429c85a10a66 0x9042cf86f90b4e 0x16a439385c90b56 0xa400b800708d6) (w 0x4c01580150036 0x23c33b40158abe 0x1be42c085e90cd2 0x9c400b846b0b3e)) (q (w 0x14003830f04f6 0x13e400b80430026 0x141d78015000e 0x6e009827b03ae) (w 0x1bc09c837b02c1 0xebc0fc83190116 0x6740204029883e 0x1bc16380e90456)))) (q (q (q (w 0x7418c81190a16 0x9ec1b48423020e 0xebc27c80ab0502 0x91c0388013000a) (w 0x48200ec0150036 0x19dc346869d0e9a 0x1be412084950bd2 0x16842cf85ab0e5a)) (q (w 0xf04314868c8057 0x7401580338506 0x58c123830f04f6 0x167c3aa86f900e2) (w 0x5427c801b08d6 0x1c0098005075e 0xf3c34c401d802e 0xcc24a868d0032))) (q (q (w 0x1be43aa801d0052 0x6c123846b0b3e 0x13e413f827b002e 0x141d78007002a) (w 0x22a003c55f0026 0x20a009c1f9018e 0x30c2194015843a 0x6611a82ee802f)) (q (w 0x1c14180150e35 0xa0c00a82fa8037 0x70c15b401d800e 0x3403a40298576) (w 0xbec249400d8832 0x7600e81168057 0xccc19080050699 0xc8407d403380fa))))))) (q (q (q (q (q (q (w 0x16fc2f58024806b 0x77408084f4804b 0xe61e9806904f6 0xee20c81c707bd) (w 0xaf201fc0870105 0x10622c80c902e6 0x19ac021c283007d 0x167c37c86f3092a)) (q (w 0x119c00387df0cba 0x165c0068788808b 0x1d7429b84550097 0x17642cf86f90e5a) (w 0x13243db85a10dfa 0x167c37c86650b52 0x1602026c00708ce 0x1be402680070072))) (q (q (w 0x1d201cc4670b3e 0x18642cb800d02ce 0x112c01f86510cda 0x55c14181e90bb2) (w 0x1cb400384950922 0x1edc2cf86f90de6 0x168437e85a90992 0x55c05a8016801b)) (q (w 0x1a2437c84910376 0x362cf83e7001a 0xa0c0828189026d 0x1be40068007092a) (w 0x119c02280390b3e 0x19fc0d0867c801b 0x119c0b8859e8073 0x1a1c1a1804a808b)))) (q (q (q (w 0x17843db86fd0e5a 0xa0c00a86f90946 0x167c37c85a1092a 0x141200ac5a90992) (w 0x1b5c00a86950eaa 0x340038039008a 0x1252025c59f0df2 0x11436b80150036)) (q (w 0x1be400680070072 0x36233804b0b3e 0x19f4335803f0cb9 0x1bcc24a8283000e) (w 0x167c37c84a30eba 0x168437e830c802b 0x156433f4015802a 0x3400380150037))) (q (q (w 0x9a4384400d88ce 0x1dda00ac53306b2 0x176c10580a90642 0xe613d824f0c42) (w 0x1e427282a7086d 0x15d43c187890832 0x1cb434e85e90f42 0x13243db85a10dfa)) (q (w 0x1c00686830b52 0xfe0f78136801b 0x1e0c0bc40418082 0x24c34c80410ade) (w 0x8fc11a864d0cd2 0x1c341822f0102 0x1162d386c90b42 0x45a006c00d08cd))))) (q (q (q (q (w 0xbac37984950086 0x1e2416940438eba 0x10c2dc80cf000e 0x3400080eb000e) (w 0xb9c0a982968087 0x165c37f840b0812 0x16dc077854f0a2e 0x128c17480910b72)) (q (w 0xbc416f809500fe 0x1da401380a48097 0x6941368101015e 0xbc205827b0072) (w 0x16dc17984cd0a2e 0xbac01580d30b72 0x124a013c0eb000e 0x7607583db003a))) (q (q (w 0xd6402c81bd0041 0x86199832106ae 0x45a026c27b016d 0xc6412a804d0286) (w 0x3bc013809f0042 0x13342058153034a 0x145c20482f90b72 0xacc025801d0b6e)) (q (w 0x4021800905a6 0x3407582ed000e 0x7bc06c80f48043 0xbe401082c5048e) (w 0x3bc26685170812 0x9c00e85b90b6e 0xacc004804b004a 0xb4c00082ed0086)))) (q (q (q (w 0x86003800d01d6 0x3241bf82db07e9 0x5f40e88514804b 0x5243cd817f0052) (w 0x118417882c50466 0xf41ef402785d6 0xe408b81a70356 0x145c120840b004e)) (q (w 0x16dc2de80cf0a36 0xac03180d30b72 0x118407582fb05d6 0x72013c00705a6) (w 0x8423080950172 0x10c00482b305a6 0x3407582ed000e 0x7bc09b8024803b))) (q (q (w 0xb4c2308095003a 0x3ac0048021004e 0x417680430566 0xde2004c00d000e) (w 0xb4c00480018002 0x19aa004c00d000e 0x52006c65d0562 0xf1a00ac3450dfa)) (q (w 0x542b185a109ee 0x12540a5815709fa 0x861e78008803b 0x9b419983210e85) (w 0x1074063827b088e 0x9e004811d004b 0xd7c03082d50835 0xa60e5803d0b06)))))) (q (q (q (q (q (w 0x7e00f804706bd 0xae0a38275056d 0xac0148597003d 0xa64053839f02fa) (w 0x1a6401281d70cee 0x1bf435a82410042 0x1a942d0859f0b56 0x17a43418669046a)) (q (w 0x242008007004e 0xc1c19980e6803f 0xa740da800b00b2 0x6dc13c826b04da) (w 0x2c19080128017 0xd4359400b818e 0x1db2013c41d0027 0x66c03a821f0392))) (q (q (w 0x11ac2d086fd063a 0x1640de80c509c2 0x8b2014c3330642 0x162c1eb806f03d6) (w 0x4c02b81f902c2 0x109c1ea80290d66 0x2c20e84310e5e 0x1edc19380288027)) (q (w 0xe623385a90992 0x5841eb822d00dd 0x1acc0fc805707aa 0xa0c3db8012807b) (w 0x167c37c82930522 0x19c423385a90992 0x4e145800b079e 0x8fc32180410ef9)))) (q (q (q (w 0x167c36487550026 0xf3c33884670b4e 0x1dc4005828b0cd6 0x4e004801f000e) (w 0xc3c023878307b9 0x17a420e84010d66 0x834046868c8087 0x1f3432682470082)) (q (w 0xac14c80430906 0x1cb434c800b0cee 0x169c36485a10dfa 0x16ac12085a90992) (w 0xce019868308ce 0x106009804508cd 0xf40b081eb0b15 0x1acc0fc80570016))) (q (q (w 0x4e4045403d883a 0x9c0fc803d06f6 0xfa2013c41d0d66 0xe401483c50652) (w 0xa2414387b7004e 0x1a6402080330506 0x7c0058677079e 0x16a426485a70d92)) (q (w 0x1c341800908ce 0x9740d740138026 0x13fc287802d0252 0x5fc3db817d025a) (w 0x132412080a70b6a 0xd1c1a4851b0a46 0x16e42db85bb0b7a 0xbc420084950986))))) (q (q (q (q (w 0xbac17d800705a6 0x45c01082b3005e 0x4c0758009004a 0x1acc19983ec803f) (w 0x28a010c41d000a 0xc840fc848d04e2 0x7c11782310042 0x2420e8025022e)) (q (w 0x4c17582fb01d6 0x3941238022803f 0x1f3402c82c50efe 0x107400286b30666) (w 0x16e42a7800705a6 0xa2c24a85bb0992 0x7c1e7800b022e 0x1600980eb0012))) (q (q (w 0x9da001c0030179 0x16b41b782050406 0xbc416f83010686 0x16e42a782b305a6) (w 0xb1401a803f092a 0x1234138852d027a 0x16f412080050642 0x85420e8007092a)) (q (w 0x3ac00581170516 0x4c004801f079e 0xb4c22e82de8043 0x89a011c28b0566) (w 0x22c09b850b0366 0xc840fc8023006a 0x84117800500aa 0x3ac20e8007079e)))) (q (q (q (w 0x2400f800b022e 0x156434140058026 0x1d1c2ac845e8017 0xcea009c005000e) (w 0x9b426381150332 0x26c35186210892 0x1dcc11a87850c9a 0x4c3418669068a)) (q (w 0x1074003827b088e 0x196a009c0050012 0x4c0eb867708ca 0x5402482728027) (w 0x16dc1a281f506b2 0x562dc851b01de 0x5404d822f0419 0x7b4156812306b2))) (q (q (w 0xe5c3e680f30e2a 0x16ec07785330992 0x1d7413d85b90b6e 0xbec1758117068a) (w 0x1c00980eb05a6 0x15640064013800a 0x130a006c00b04b2 0x3ac16982eb068a)) (q (w 0x140038013001a 0x794379801c801b 0x1d4414d86448027 0x19ac38a80f30ee6) (w 0x14cc24a86f30506 0x562cf86f90b42 0x55c00a83450025 0x1c235859f0df2))))))))) (q (q (q (q (w 0x3400280090802 0x5600a84668027 0xabc00b832d0139 0x12540dd8491003a) (w 0x9a200bc34502ae 0x1c741e282bf067e 0xd641ab83950e12 0x3bc29984c902ea)) (q (w 0x5c2dc85b70b76 0x1c00a8761068a 0x3400280090802 0x14003800b0026) (w 0x26c19b82c48017 0x150c2b083590f9a 0x3ac006827b001e 0x1c00582d3068a))) (q (q (w 0x139c2a0400d800a 0x22419283030142 0x1c241ca87cd059e 0x13241ac83570b2e) (w 0x16ec0fa80ef0a66 0x1bcc0ef85b90b6e 0x24200800d022e 0x2c169834501d6)) (q (w 0x19e2002c005000e 0xc401b86450dce 0x1c00284a5038a 0x10240f180be8013) (w 0x804059810d051a 0x145c396803b06be 0x16ac120859f0d6a 0x11ac2d083e506a2)))) (q (q (q (w 0x1b640f0400b846a 0x105c244807704e2 0xf9401d800b082a 0x1b0c00c81ff0056) (w 0x1d5412080090cd6 0x16ac39685230d6a 0x8d423585a10b3e 0x123c00385d50cba)) (q (w 0x2600281c5094a 0x2400285590389 0x140e280070036 0xa7c00880828013) (w 0x2e002800704f6 0x164c38e82ff0005 0x7042648395040a 0x16a429983e50eaa))) (q (q (w 0x119c3b985a10b3e 0x175433f866b0cf2 0x1ec2b78215038a 0xe0038005091e) (w 0x123c03d856f031d 0x2c0018007000a 0xe00281270012 0xb4c00280010389)) (w 0x140938003000e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h36 h44 h46 h47 h48 h50 h52 h58 h59 h61 h64 h89 h90 h100 h105 h114 h120 h122 h123 h125 h126
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2102529 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z1231 57),Z2700,Z3958⟩,⟨(R u71 (R u70 Z344 70) 71),(R u126 (R u90 Z1526 90) 126),(R u126 Z3198 126),Z4120⟩,⟨Z616,(R Z1874 u5 5),Z3446,Z616⟩,⟨Z926,Z2252,Z3803,Z926⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1354,(R u126 Z2788 126),Z3986⟩,⟨(R Z442 u26 26),Z1575,(R (R Z3263 u123 123) u125 125),(R Z442 u26 26)⟩,⟨(R u70 Z679 70),(R u70 Z1951 70),Z3581,(R u70 Z679 70)⟩,⟨Z1000,(R (R Z2323 u105 105) u125 125),Z3859,Z1000⟩⟩,⟨⟨(R Z190 u100 100),Z1395,(R u120 Z2840 120),Z4017⟩,⟨Z500,(R u1 Z1653 1),Z3337,Z500⟩,⟨(R u32 Z742 32),(R (R Z2059 u100 100) u112 112),Z3670,(R u32 Z742 32)⟩,⟨(R u6 Z1069 6),(R Z2432 u112 112),Z3898,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 Z302 71),(R Z1451 u61 61),(R u57 Z2928 57),Z4068⟩,⟨(R Z553 u44 44),(R u36 Z1751 36),Z3412,(R Z553 u44 44)⟩,⟨(R u113 (R u65 Z837 65) 113),Z2158,Z3758,(R u113 (R u65 Z837 65) 113)⟩,⟨(R u7 Z1122 7),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3927,(R u7 Z1122 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u90 Z1312 90),(R (R Z2721 u49 49) u61 61),Z3962⟩,⟨(R u1 Z373 1),(R u32 Z1537 32),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4127⟩,⟨(R Z630 u69 69),Z1892,Z3509,(R Z630 u69 69)⟩,⟨Z942,(R (R Z2271 u100 100) u112 112),Z3823,Z942⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1372 u89 89) u123 123),Z2817,Z3995⟩,⟨(R u90 Z459 90),(R Z1581 u96 96),(R u126 (R u120 Z3301 120) 126),(R u90 Z459 90)⟩,⟨(R u7 Z697 7),(R u7 Z1968 7),Z3613,(R u7 Z697 7)⟩,⟨Z1019,(R u126 Z2361 126),Z3863,Z1019⟩⟩,⟨⟨(R u70 Z271 70),(R u90 Z1405 90),(R u120 Z2886 120),Z4026⟩,⟨Z510,(R u113 (R u65 Z1682 65) 113),Z3372,Z510⟩,⟨(R u48 (R u32 Z758 32) 48),(R u57 Z2074 57),Z3712,(R u48 (R u32 Z758 32) 48)⟩,⟨(R u6 Z1076 6),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3903,(R u6 Z1076 6)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1476 u89 89) u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4076⟩,⟨Z574,Z1763,Z3422,Z574⟩,⟨(R Z866 u26 26),(R (R Z2168 u105 105) u122 122),Z3763,(R Z866 u26 26)⟩,⟨(R u71 Z1146 71),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3937,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u113 Z2739 113),Z3974⟩,⟨(R u1 Z382 1),(R u32 Z1543 32),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4137⟩,⟨(R u70 Z664 70),(R u6 Z1915 6),Z3522,(R u70 Z664 70)⟩,⟨Z954,Z2276,Z3833,Z954⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1380 32),Z2823,Z4003⟩,⟨Z474,(R u32 Z1595 32),Z3320,Z474⟩,⟨(R u71 Z717 71),(R u71 Z1993 71),Z3619,(R u71 Z717 71)⟩,⟨Z1032,(R u126 Z2374 126),Z3875,Z1032⟩⟩,⟨⟨(R u70 Z275 70),(R u90 Z1416 90),(R u120 Z2902 120),Z4034⟩,⟨Z522,(R u50 (R u36 Z1705 36) 50),Z3378,Z522⟩,⟨(R u1 Z804 1),(R u57 Z2083 57),Z3721,(R u1 Z804 1)⟩,⟨(R u70 Z1099 70),(R u121 (R u113 Z2528 113) 121),Z3910,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1481,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4084⟩,⟨Z579,(R u36 Z1806 36),Z3432,Z579⟩,⟨(R Z894 u114 114),(R (R Z2194 u44 44) u59 59),Z3780,(R Z894 u114 114)⟩,⟨(R u71 Z1155 71),(R u113 Z2623 113),Z3943,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨Z35,(R Z1344 u59 59),(R u50 Z2760 50),Z3980⟩,⟨(R (R Z417 u89 89) u105 105),Z1553,(R (R (R Z3237 u47 47) u59 59) u61 61),Z4157⟩,⟨(R u70 Z673 70),(R u70 Z1940 70),Z3574,(R u70 Z673 70)⟩,⟨(R Z976 u52 52),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3840,(R Z976 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1384,(R u120 Z2834 120),Z4010⟩,⟨Z484,(R (R u32 Z1611 32) u64 64),Z3328,Z484⟩,⟨(R u71 Z727 71),Z2011,Z3656,(R u71 Z727 71)⟩,⟨(R Z1051 u69 69),Z2421,Z3883,(R Z1051 u69 69)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1428,(R u120 Z2908 120),Z4047⟩,⟨Z532,(R (R Z1742 u100 100) u114 114),Z3385,Z532⟩,⟨(R u65 Z824 65),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3735,(R u65 Z824 65)⟩,⟨Z1110,(R (R u113 Z2537 113) u114 114),Z3919,Z1110⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u90 Z1513 90),(R (R Z3099 u122 122) u123 123),Z4113⟩,⟨Z596,Z1852,Z3439,Z596⟩,⟨Z903,(R (R Z2217 u105 105) u123 123),Z3787,Z903⟩,⟨(R u32 Z1174 32),(R u120 Z2678 120),Z3949,(R u32 Z1174 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1234 57),Z2703,Z3959⟩,⟨(R u71 (R u70 Z345 70) 71),Z1534,(R u126 Z3200 126),Z4122⟩,⟨Z625,(R Z1875 u5 5),Z3486,Z625⟩,⟨Z929,Z2253,Z3810,Z929⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1365,(R u126 (R u120 Z2793 120) 126),Z3988⟩,⟨(R Z446 u26 26),Z1576,(R u126 Z3291 126),(R Z446 u26 26)⟩,⟨Z686,Z1952,Z3591,Z686⟩,⟨Z1003,(R (R Z2325 u105 105) u125 125),Z3860,Z1003⟩⟩,⟨⟨(R u6 Z256 6),(R Z1399 u26 26),(R u120 Z2841 120),Z4018⟩,⟨Z503,(R u65 Z1673 65),Z3339,Z503⟩,⟨(R u48 (R u32 Z749 32) 48),(R u57 Z2067 57),Z3707,(R u48 (R u32 Z749 32) 48)⟩,⟨(R u6 Z1071 6),(R Z2433 u112 112),Z3900,(R u6 Z1071 6)⟩⟩,⟨⟨(R u71 Z303 71),(R Z1452 u61 61),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4071⟩,⟨Z557,(R u36 Z1752 36),Z3415,Z557⟩,⟨Z845,(R (R Z2164 u105 105) u122 122),Z3759,Z845⟩,⟨(R u7 Z1129 7),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3928,(R u7 Z1129 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u90 (R Z1317 u89 89) 90) u122 122),(R (R Z2722 u49 49) u61 61),Z3967⟩,⟨(R u1 Z376 1),(R u32 Z1538 32),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4129⟩,⟨(R u6 Z638 6),(R Z1900 u69 69),Z3510,(R u6 Z638 6)⟩,⟨Z947,(R Z2272 u112 112),Z3824,Z947⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1373 u123 123),Z2818,Z3996⟩,⟨(R u90 Z463 90),(R Z1584 u96 96),Z3317,(R u90 Z463 90)⟩,⟨(R u7 Z700 7),(R u7 Z1971 7),Z3614,(R u7 Z700 7)⟩,⟨Z1022,(R u126 Z2363 126),Z3864,Z1022⟩⟩,⟨⟨(R u70 Z272 70),Z1409,(R u120 Z2888 120),Z4029⟩,⟨Z516,(R u113 (R u65 Z1685 65) 113),Z3373,Z516⟩,⟨(R (R Z789 u96 96) u112 112),(R u57 Z2076 57),Z3713,(R (R Z789 u96 96) u112 112)⟩,⟨(R u6 Z1077 6),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3904,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 Z311 71),(R (R Z1477 u89 89) u125 125),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4079⟩,⟨Z575,Z1786,Z3424,Z575⟩,⟨(R u90 Z873 90),Z2170,Z3775,(R u90 Z873 90)⟩,⟨(R u71 Z1148 71),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3938,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u90 Z1321 90) u122 122),(R Z2750 u125 125),Z3977⟩,⟨(R u65 Z396 65),(R u32 Z1544 32),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4139⟩,⟨(R u70 Z667 70),(R u6 Z1918 6),Z3524,(R u70 Z667 70)⟩,⟨Z957,Z2294,Z3835,Z957⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1381 32),(R Z2829 u56 56),Z4004⟩,⟨Z478,(R u32 Z1608 32),Z3321,Z478⟩,⟨(R u71 Z721 71),(R u71 Z1999 71),Z3620,(R u71 Z721 71)⟩,⟨Z1034,(R Z2377 u112 112),Z3880,Z1034⟩⟩,⟨⟨(R u70 Z277 70),(R u90 Z1417 90),(R u120 Z2905 120),Z4037⟩,⟨Z525,(R u50 (R u36 Z1707 36) 50),Z3380,Z525⟩,⟨(R u1 Z809 1),Z2117,Z3722,(R u1 Z809 1)⟩,⟨(R u70 Z1100 70),(R u121 (R u113 Z2529 113) 121),Z3912,(R u70 Z1100 70)⟩⟩,⟨⟨Z315,(R u32 Z1483 32),Z3095,Z4085⟩,⟨Z580,(R (R (R u36 Z1823 36) u44 44) u52 52),Z3433,Z580⟩,⟨Z898,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3783,Z898⟩,⟨(R u71 Z1156 71),Z2627,Z3944,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1345 u59 59),(R (R Z2777 u56 56) u62 62),Z3981⟩,⟨Z421,Z1571,(R (R Z3258 u123 123) u125 125),Z4159⟩,⟨(R u70 Z674 70),(R u70 Z1946 70),Z3575,(R u70 Z674 70)⟩,⟨(R Z977 u52 52),(R (R Z2302 u47 47) u61 61),Z3841,(R Z977 u52 52)⟩⟩,⟨⟨(R u36 Z161 36),(R u32 Z1392 32),(R u120 Z2835 120),Z4013⟩,⟨Z490,(R (R u32 Z1612 32) u64 64),Z3331,Z490⟩,⟨(R u71 Z729 71),(R u48 Z2013 48),Z3663,(R u71 Z729 71)⟩,⟨(R Z1053 u69 69),Z2425,Z3885,(R Z1053 u69 69)⟩⟩,⟨⟨(R u7 Z296 7),Z1440,(R u120 Z2909 120),Z4063⟩,⟨Z533,Z1746,Z3386,Z533⟩,⟨(R u113 (R u65 Z828 65) 113),(R (R Z2141 u44 44) u58 58),Z3737,(R u113 (R u65 Z828 65) 113)⟩,⟨(R u7 Z1113 7),(R u50 Z2560 50),Z3920,(R u7 Z1113 7)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u126 (R u90 Z1514 90) 126),(R (R Z3100 u122 122) u123 123),Z4114⟩,⟨Z599,Z1860,Z3441,Z599⟩,⟨Z907,(R (R Z2219 u105 105) u123 123),Z3789,Z907⟩,⟨(R Z1186 u56 56),(R u120 Z2680 120),Z3950,(R Z1186 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1235 57),Z2704,Z3960⟩,⟨Z368,(R u32 Z1535 32),(R u126 Z3204 126),Z4123⟩,⟨(R Z627 u69 69),Z1883,Z3488,(R Z627 u69 69)⟩,⟨Z933,Z2259,Z3817,Z933⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1370 u89 89) u123 123),(R u126 (R u120 Z2794 120) 126),Z3993⟩,⟨(R u90 Z450 90),Z1578,(R u126 (R u120 Z3292 120) 126),(R u90 Z450 90)⟩,⟨(R u7 Z688 7),(R u7 Z1962 7),Z3593,(R u7 Z688 7)⟩,⟨Z1004,(R (R Z2327 u105 105) u125 125),Z3861,Z1004⟩⟩,⟨⟨(R u6 Z257 6),(R u90 Z1403 90),Z2843,Z4021⟩,⟨Z504,(R u113 (R u65 Z1676 65) 113),Z3341,Z504⟩,⟨(R u48 Z752 48),(R u57 Z2070 57),Z3708,(R u48 Z752 48)⟩,⟨(R u6 Z1073 6),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3901,(R u6 Z1073 6)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1454 u61 61),Z3052,Z4072⟩,⟨Z563,(R u36 Z1754 36),Z3417,Z563⟩,⟨(R u50 Z849 50),(R (R Z2166 u105 105) u122 122),Z3760,(R u50 Z849 50)⟩,⟨(R u7 Z1130 7),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3933,(R u7 Z1130 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R (R Z2726 u49 49) u61 61),Z3968⟩,⟨(R u1 Z377 1),(R u32 Z1539 32),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4131⟩,⟨(R u6 Z641 6),(R Z1901 u69 69),Z3512,(R u6 Z641 6)⟩,⟨Z951,(R (R Z2274 u100 100) u112 112),Z3825,Z951⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1374 u89 89) u123 123),Z2820,Z3997⟩,⟨(R u90 Z466 90),(R Z1585 u96 96),Z3318,(R u90 Z466 90)⟩,⟨(R u7 Z703 7),(R u7 Z1974 7),Z3615,(R u7 Z703 7)⟩,⟨(R Z1025 u5 5),(R u126 Z2365 126),Z3866,(R Z1025 u5 5)⟩⟩,⟨⟨(R u70 Z273 70),Z1411,(R u120 Z2890 120),Z4031⟩,⟨Z519,Z1693,Z3375,Z519⟩,⟨Z792,(R u57 Z2078 57),Z3716,Z792⟩,⟨(R u70 Z1089 70),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3905,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1479 u89 89) u125 125),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4080⟩,⟨Z577,(R Z1795 u100 100),Z3425,Z577⟩,⟨(R u90 Z876 90),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3776,(R u90 Z876 90)⟩,⟨(R u71 Z1150 71),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3940,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1322,Z2753,Z3978⟩,⟨(R u65 Z399 65),Z1547,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4153⟩,⟨(R u70 Z668 70),(R u6 Z1921 6),Z3546,(R u70 Z668 70)⟩,⟨Z963,(R (R (R Z2297 u46 46) u47 47) u61 61),Z3837,Z963⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 Z1382 32),(R Z2831 u56 56),Z4006⟩,⟨Z480,(R (R u32 Z1609 32) u64 64),Z3322,Z480⟩,⟨(R u71 Z723 71),(R u71 Z2002 71),Z3653,(R u71 Z723 71)⟩,⟨Z1039,Z2419,Z3881,Z1039⟩⟩,⟨⟨(R u70 Z278 70),Z1421,(R u120 Z2906 120),Z4039⟩,⟨Z526,(R u50 Z1710 50),Z3382,Z526⟩,⟨(R Z814 u49 49),Z2126,Z3724,(R Z814 u49 49)⟩,⟨(R u70 Z1102 70),(R u121 (R u113 Z2531 113) 121),Z3917,(R u70 Z1102 70)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1484 32),Z3097,Z4087⟩,⟨Z583,(R (R (R u36 Z1824 36) u44 44) u52 52),Z3434,Z583⟩,⟨Z900,Z2201,Z3784,Z900⟩,⟨Z1163,(R u113 Z2632 113),Z3945,Z1163⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1346 u59 59),(R u126 (R u120 Z2781 120) 126),Z3982⟩,⟨Z425,Z1572,(R (R Z3259 u123 123) u125 125),Z4161⟩,⟨(R u70 Z676 70),(R u70 Z1949 70),Z3577,(R u70 Z676 70)⟩,⟨Z980,Z2304,Z3854,Z980⟩⟩,⟨⟨Z162,(R u32 Z1393 32),(R u120 Z2836 120),Z4014⟩,⟨Z495,(R (R u32 Z1613 32) u64 64),Z3333,Z495⟩,⟨(R u71 Z732 71),(R u48 (R u36 Z2016 36) 48),Z3665,(R u71 Z732 71)⟩,⟨Z1057,Z2427,Z3886,Z1057⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1449,(R u120 Z2910 120),Z4066⟩,⟨(R Z550 u44 44),(R u36 Z1748 36),Z3388,(R Z550 u44 44)⟩,⟨(R u65 Z830 65),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3739,(R u65 Z830 65)⟩,⟨(R u7 Z1116 7),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3921,(R u7 Z1116 7)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u126 Z1516 126),(R (R Z3101 u122 122) u123 123),Z4117⟩,⟨(R Z601 u5 5),Z1866,Z3443,(R Z601 u5 5)⟩,⟨Z913,(R (R Z2220 u105 105) u123 123),Z3791,Z913⟩,⟨(R Z1210 u96 96),Z2682,Z3952,(R Z1210 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u90 Z1307 90),Z2710,Z3961⟩,⟨(R u1 Z370 1),(R u32 Z1536 32),(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4126⟩,⟨(R Z628 u69 69),Z1886,Z3495,(R Z628 u69 69)⟩,⟨Z939,Z2265,Z3821,Z939⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1371 u89 89) u123 123),Z2806,Z3994⟩,⟨(R u90 Z457 90),Z1579,(R u120 Z3295 120),(R u90 Z457 90)⟩,⟨(R u7 Z694 7),(R u7 Z1965 7),Z3596,(R u7 Z694 7)⟩,⟨Z1013,(R (R Z2328 u105 105) u125 125),Z3862,Z1013⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u90 Z1404 90),Z2858,Z4023⟩,⟨Z506,(R u65 Z1679 65),Z3353,Z506⟩,⟨(R u48 (R u32 Z755 32) 48),(R u57 Z2072 57),Z3710,(R u48 (R u32 Z755 32) 48)⟩,⟨(R u6 Z1074 6),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3902,(R u6 Z1074 6)⟩⟩,⟨⟨(R u71 Z309 71),Z1456,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4074⟩,⟨Z569,Z1760,Z3420,Z569⟩,⟨(R u50 Z858 50),(R (R Z2167 u105 105) u122 122),Z3762,(R u50 Z858 50)⟩,⟨(R u71 Z1144 71),Z2594,Z3934,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u113 Z2733 113),Z3973⟩,⟨(R u1 Z379 1),(R u32 Z1541 32),Z3211,Z4134⟩,⟨(R u6 Z644 6),Z1905,Z3521,(R u6 Z644 6)⟩,⟨Z952,(R (R Z2275 u100 100) u112 112),Z3830,Z952⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1375,Z2821,Z3998⟩,⟨Z469,(R u32 Z1593 32),Z3319,Z469⟩,⟨(R u71 Z714 71),(R u7 Z1977 7),Z3616,(R u71 Z714 71)⟩,⟨(R Z1027 u5 5),(R u126 Z2372 126),Z3868,(R Z1027 u5 5)⟩⟩,⟨⟨(R u70 Z274 70),(R u90 Z1415 90),(R u120 Z2897 120),Z4033⟩,⟨Z521,(R u50 Z1701 50),Z3376,Z521⟩,⟨(R u1 Z795 1),(R u57 Z2081 57),Z3719,(R u1 Z795 1)⟩,⟨(R u70 Z1093 70),(R u121 (R u113 Z2525 113) 121),Z3906,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1480 u89 89) u125 125),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4081⟩,⟨Z578,(R u36 Z1800 36),Z3427,Z578⟩,⟨(R u90 Z882 90),(R (R (R Z2193 u44 44) u47 47) u59 59),Z3778,(R u90 Z882 90)⟩,⟨(R u71 Z1153 71),(R u113 Z2621 113),Z3942,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1333,(R u50 Z2759 50),Z3979⟩,⟨(R u65 Z405 65),Z1550,(R (R (R Z3236 u47 47) u59 59) u64 64),Z4155⟩,⟨(R u70 Z670 70),(R u70 Z1938 70),Z3572,(R u70 Z670 70)⟩,⟨(R Z975 u52 52),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3839,(R Z975 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1383,(R u120 Z2833 120),Z4009⟩,⟨Z481,(R (R u32 Z1610 32) u64 64),Z3323,Z481⟩,⟨(R u71 Z726 71),(R u71 Z2004 71),Z3654,(R u71 Z726 71)⟩,⟨Z1045,Z2420,Z3882,Z1045⟩⟩,⟨⟨(R u70 Z279 70),(R Z1426 u96 96),(R u120 Z2907 120),Z4045⟩,⟨Z527,Z1724,Z3384,Z527⟩,⟨(R u65 Z821 65),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3733,(R u65 Z821 65)⟩,⟨(R u70 Z1103 70),(R u121 (R u113 Z2532 113) 121),Z3918,(R u70 Z1103 70)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u90 Z1512 90),Z3098,Z4089⟩,⟨Z590,(R (R (R u36 Z1825 36) u44 44) u52 52),Z3437,Z590⟩,⟨Z902,Z2203,Z3786,Z902⟩,⟨(R u32 Z1168 32),(R Z2645 u123 123),Z3946,(R u32 Z1168 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1347 u59 59),(R u126 Z2787 126),Z3985⟩,⟨Z434,Z1573,(R (R Z3260 u123 123) u125 125),Z4166⟩,⟨(R u70 Z677 70),(R u70 Z1950 70),Z3579,(R u70 Z677 70)⟩,⟨Z998,Z2306,Z3858,Z998⟩⟩,⟨⟨(R Z189 u100 100),(R u32 Z1394 32),(R u120 Z2837 120),Z4015⟩,⟨Z496,(R u1 Z1647 1),Z3335,Z496⟩,⟨Z739,(R u48 (R u36 Z2022 36) 48),Z3666,Z739⟩,⟨(R u6 Z1060 6),(R Z2430 u112 112),Z3897,(R u6 Z1060 6)⟩⟩,⟨⟨(R u71 Z301 71),(R Z1450 u61 61),(R u120 Z2911 120),Z4067⟩,⟨(R Z552 u44 44),(R u36 Z1749 36),Z3390,(R Z552 u44 44)⟩,⟨(R u113 (R u65 Z834 65) 113),Z2156,Z3756,(R u113 (R u65 Z834 65) 113)⟩,⟨(R u7 Z1120 7),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3922,(R u7 Z1120 7)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u126 (R u90 Z1525 90) 126),(R (R Z3102 u122 122) u123 123),Z4118⟩,⟨(R Z602 u5 5),Z1869,Z3445,(R Z602 u5 5)⟩,⟨Z916,(R (R Z2222 u105 105) u123 123),Z3792,Z916⟩,⟨(R u57 Z1229 57),(R u120 Z2691 120),Z3957,(R u57 Z1229 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
