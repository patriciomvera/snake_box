import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2474132 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (lf 10920688686960707141640) (lf 44535120453701) (lf 925805)) (node (node (lf 647215) (lf 13422362631) (lf 647215) (lf 647215)) (lf 12819226795) (lf 7449731147) (lf 1859795)) (node (node (lf 711652314142883974) (lf 128654940913716) (lf 711652314142883974) (lf 711652314142883974)) (lf 12282405017) (lf 12765570287955625001034) (lf 3244303)) (node (lf 14966595743) (lf 11732412989545260630046) (lf 7181459523) (lf 3178821))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (lf 129204361732267) (lf 8560226109437932765320) (lf 69826572574799)) (node (node (lf 663569) (lf 11274616849) (lf 663569) (lf 663569)) (lf 11879686313) (lf 5436465225) (lf 25502253148)) (node (node (lf 1269787) (lf 131953878499386) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 990912328639266970) (lf 3195163)) (node (lf 2617548835) (lf 140200551833775) (lf 16040878247) (lf 3342673))) (node (node (node (lf 1368199) (lf 12214255621) (lf 1368199) (lf 1368199)) (lf 3288703013) (lf 129206509461699) (lf 17114718443)) (node (node (lf 10403094675) (lf 16107044881) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 679955) (lf 140754602934462)) (node (node (lf 981871590655615122) (lf 136354072559706) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 6376087631) (lf 3522857)) (node (lf 3557072931) (lf 6644342851) (lf 136904835670185) (lf 3490145))) (node (node (node (lf 1679505) (lf 17046683653) (lf 1679505) (lf 1679505)) (lf 1433647) (lf 13758980293) (lf 1657386792527724592)) (node (node (lf 117110136283283) (lf 139648178307096) (lf 117110136283283) (lf 117110136283283)) (lf 99517816152213) (lf 990910679573102740) (lf 3416479)) (node (lf 12684861589) (lf 12685107381) (lf 122610177917086) (lf 3424567)) (node (lf 30239724199971) (lf 117111478853827) (lf 131407411962027) (lf 3342703)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (lf 92919941079177) (lf 12101424440460528091144) (lf 893005)) (node (node (lf 1695889) (lf 14630469639) (lf 1695889) (lf 1695889)) (lf 16040583343) (lf 14027448523) (lf 2039929)) (node (node (lf 18143619768341) (lf 102266795671606) (lf 18143619768341) (lf 18143619768341)) (lf 2039991) (lf 12765570287405265141786) (lf 3522835)) (node (lf 12819095703) (lf 12819325087) (lf 15772442819) (lf 3162439))) (node (node (node (lf 565253) (lf 1105925) (lf 565253) (lf 565253)) (lf 102816082649251) (lf 1663051) (lf 13503521126143666798638)) (node (node (lf 1712273) (lf 12214255633) (lf 1712273) (lf 1712273)) (lf 1466419) (lf 7583965261) (lf 208914457788476)) (node (node (lf 10404224882845128286226) (lf 119860189937736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33539064422427) (lf 761947) (lf 3277089)) (node (lf 87650737709102135901454371) (lf 2105535) (lf 1071984269831225510) (lf 3473751))) (node (node (node (lf 79791760605864921497911300) (lf 13422362629) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315234853) (lf 1053955576194228418) (lf 140203773485231)) (node (node (lf 14161207443) (lf 17046683665) (lf 14161207443) (lf 14161207443)) (lf 12550824083) (lf 14295916739) (lf 141304358969585)) (node (node (lf 2214830101) (lf 139653681234026) (lf 2214830101) (lf 2214830101)) (lf 855787295844155546) (lf 1040479) (lf 3178801)) (node (lf 3557138469) (lf 13356277955) (lf 61030211084363) (lf 3424613))) (node (node (node (lf 1417373) (lf 1105937) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 14832771277) (lf 141303419314385)) (node (node (lf 6641530511650192507012) (lf 109962437656616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1499191) (lf 188022797254726) (lf 3547567)) (node (lf 1302559) (lf 103916399665309) (lf 6376103969) (lf 3359035)) (node (lf 11745435815) (lf 954873085387358340) (lf 1071986469458690218) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 119310502125765) (lf 131957302051020)) (node (node (lf 1433759) (lf 16107044871) (lf 1433759) (lf 1433759)) (lf 62125695672361) (lf 13893198023) (lf 3080313)) (node (node (lf 1261025489527685140) (lf 128655075131446) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 2039989) (lf 121510733439131) (lf 3227927)) (node (lf 1318945) (lf 17114325175) (lf 195720318304292) (lf 3408201))) (node (node (node (lf 1613957) (lf 1089553) (lf 1613957) (lf 1613957)) (lf 837765199746654370) (lf 12175256455500821782594) (lf 140203907735787)) (node (node (lf 5570207763) (lf 13422362641) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 132505178579145) (lf 210015244632126)) (node (node (lf 120407194837147) (lf 139651399532616) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455804051482) (lf 761933) (lf 3211559)) (node (lf 11476983971) (lf 2105533) (lf 16712081641) (lf 3391835))) (node (node (node (lf 237585) (lf 14630469637) (lf 237585) (lf 237585)) (lf 12684992683) (lf 6241755211) (lf 1974385)) (node (node (lf 29138736029715) (lf 100065759117336) (lf 29138736029715) (lf 29138736029715)) (lf 33538661720085) (lf 121510599237829) (lf 141304291852528)) (node (lf 6241361941) (lf 33539064504365) (lf 8523604059) (lf 3375413)) (node (lf 99517413531813) (lf 13624729795) (lf 61030076801099) (lf 3359083))) (node (node (node (lf 253969) (lf 11274616839) (lf 253969) (lf 253969)) (lf 4228243495) (lf 15906611405) (lf 8892402629997261095088)) (node (node (lf 1677910035) (lf 131952670539816) (lf 1677910035) (lf 1677910035)) (lf 1396146124410372118) (lf 188022797156374) (lf 3178765)) (node (lf 6375612447) (lf 1564735) (lf 193520355475488) (lf 3178813)) (node (lf 12282355879) (lf 4899528771) (lf 1941613) (lf 3391859)))) (node (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (lf 58827831861283) (lf 128107132035269) (lf 1957999)) (node (node (lf 1187857) (lf 17046683655) (lf 1187857) (lf 1187857)) (lf 11879702701) (lf 16040714439) (lf 17249018073)) (node (node (lf 10268893333) (lf 109963645616186) (lf 10268893333) (lf 10268893333)) (lf 1384601) (lf 120410684874907) (lf 3473689)) (node (lf 10805829785) (lf 105015911309471) (lf 15638225063) (lf 3162443))) (node (node (node (lf 319495) (lf 11274616837) (lf 319495) (lf 319495)) (lf 1417261) (lf 120410282221763) (lf 16175194319)) (node (node (lf 3422773267) (lf 14630469649) (lf 3422773267) (lf 3422773267)) (lf 12282405043) (lf 1080978823225868432) (lf 141304358756543)) (node (node (lf 120407194820755) (lf 16644735096) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648939) (lf 121510666272924) (lf 3408169)) (node (lf 8338730055520019054755) (lf 1597507) (lf 16712016041) (lf 3375457))) (node (node (node (lf 630813) (lf 16107044869) (lf 630813) (lf 630813)) (lf 12684992677) (lf 6241755205) (lf 1657386792662171728)) (node (node (lf 86321931657363) (lf 119856968712216) (lf 86321931657363) (lf 86321931657363)) (lf 11363464594523139899412) (lf 8117540287063797563540) (lf 3219847)) (node (lf 12684861595) (lf 4094124061) (lf 8523603999) (lf 3506485)) (node (lf 810742502202318980) (lf 4899512387) (lf 13355929156955920744490) (lf 3162479))) (node (node (node (lf 385031) (lf 12214255623) (lf 385031) (lf 385031)) (lf 11879702695) (lf 6376005711) (lf 811091)) (node (node (lf 30238650327059) (lf 102266661453876) (lf 30238650327059) (lf 30238650327059)) (lf 105015642841255) (lf 119311240331416) (lf 3293453)) (node (lf 4228112407) (lf 69823216705583) (lf 1859683) (lf 3309887)) (node (lf 22542605918217) (lf 13893181639) (lf 893035) (lf 3252619))))) (node (node (node (node (node (lf 155655) (lf 3473785) (lf 155655) (lf 155655)) (lf 1333088032240467976) (lf 40136939708425) (lf 7584194637)) (node (node (lf 9961593105864873607174) (lf 13422878792) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452267) (lf 6375989319) (lf 1859763)) (node (node (lf 819738705199775878) (lf 131953475846196) (lf 819738705199775878) (lf 819738705199775878)) (lf 16711606453) (lf 12765570287955625000986) (lf 3260687)) (node (lf 10671579287) (lf 11732696719070832476190) (lf 1925347) (lf 3195205))) (node (node (node (lf 73733) (lf 3473791) (lf 73733) (lf 73733)) (lf 102815948431523) (lf 8560262138234951729288) (lf 69826572574767)) (node (node (lf 1187977) (lf 11275477032) (lf 1187977) (lf 1187977)) (lf 16174686381) (lf 62127843434569) (lf 25502253116)) (node (node (lf 50031738724379) (lf 136351925076026) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399019) (lf 999919527894007962) (lf 3277083)) (node (lf 2885984291) (lf 9371806279240076607646) (lf 15235342503) (lf 3359063))) (node (node (node (lf 1630343) (lf 12214902838) (lf 1630343) (lf 1630343)) (lf 4094042157) (lf 129207314800843) (lf 16040943823)) (node (node (lf 12013707411) (lf 16107315312) (lf 12013707411) (lf 12013707411)) (lf 12282388643) (lf 6107586627) (lf 1153061708313116862)) (node (node (lf 2214830107) (lf 139652607492186) (lf 2214830107) (lf 2214830107)) (lf 102816351084699) (lf 8523604059) (lf 3162411)) (node (lf 29140078370853) (lf 5033746499) (lf 1117024664621220008) (lf 3514795))) (node (node (node (lf 1286277) (lf 17046741118) (lf 1286277) (lf 1286277)) (lf 3288719403) (lf 14832738507) (lf 141303419363561)) (node (node (lf 117108525703317) (lf 98967321215016) (lf 117108525703317) (lf 117108525703317)) (lf 12685058213) (lf 6376022039) (lf 3449251)) (node (lf 14832345237) (lf 12685107373) (lf 139652943790238) (lf 3473719)) (node (lf 10846892702916925472774) (lf 117111747289283) (lf 131407411765419) (lf 3375473)))) (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402149) (lf 1477220814650114056) (lf 892973)) (node (node (lf 1302663) (lf 14630838362) (lf 1302663) (lf 1302663)) (lf 8781505959783715651750) (lf 14027448519) (lf 3080313)) (node (node (lf 13745439023113) (lf 109963377180726) (lf 13745439023113) (lf 13745439023113)) (lf 16711606425) (lf 122610379350227) (lf 3178773)) (node (lf 14966579351) (lf 17114325179) (lf 15772442787) (lf 3211591))) (node (node (node (lf 1122437) (lf 1089543) (lf 1122437) (lf 1122437)) (lf 129204361715875) (lf 58829979623499) (lf 13503584177088541343790)) (node (node (lf 1204243) (lf 12215001142) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 7583965257) (lf 2089087)) (node (node (lf 10404368998033204142098) (lf 128656283091016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638576115739) (lf 6241869853) (lf 3457315)) (node (lf 11208532131) (lf 17248542897) (lf 127558517047462) (lf 3490135))) (node (node (node (lf 6198790635083801870468) (lf 13422862408) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315365933) (lf 1679437) (lf 17114718415)) (node (node (lf 12013756563) (lf 17046839422) (lf 12013756563) (lf 12013756563)) (lf 6863008549520194945170) (lf 14295916691) (lf 17249067257)) (node (node (lf 4093911069) (lf 136355548954736) (lf 4093911069) (lf 4093911069)) (lf 846779546229620890) (lf 778271) (lf 3211569)) (node (lf 88253503491431971867082756) (lf 13624713411) (lf 61030211084331) (lf 3457381))) (node (node (node (lf 1679517) (lf 1187975) (lf 1679517) (lf 1679517)) (lf 3154468903) (lf 15906513101) (lf 141303419314353)) (node (node (lf 7822122132367603810436) (lf 14228455464) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 34638307680279) (lf 1540282755110715414) (lf 3383707)) (node (lf 2214846491) (lf 12685058221) (lf 6376005665) (lf 3391803)) (node (lf 12282306727) (lf 954875284410613892) (lf 1071986469458493610) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 128106595147973) (lf 131957302050988)) (node (node (lf 1695903) (lf 16107233392) (lf 1695903) (lf 1695903)) (lf 11215841098488869093392) (lf 14966972619) (lf 3080313)) (node (node (lf 1261021641035644936) (lf 131953610063926) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12148088985) (lf 121510733373595) (lf 3375385)) (node (lf 2214846489) (lf 17114325167) (lf 195719646969892) (lf 3424585))) (node (node (node (lf 1105927) (lf 1187973) (lf 1105927) (lf 1105927)) (lf 1053937981860438178) (lf 12175328513094859710530) (lf 132507192090831)) (node (node (lf 1812127763) (lf 13422960712) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 941365585509941392) (lf 210015244501054)) (node (node (lf 102814874558611) (lf 14631469146) (lf 102814874558611) (lf 102814874558611)) (lf 11584825526706189451290) (lf 761885) (lf 3227943)) (node (lf 12013854883) (lf 17248526513) (lf 16175145161) (lf 3440987))) (node (node (node (lf 368657) (lf 14630821978) (lf 368657) (lf 368657)) (lf 15906218155) (lf 5436448837) (lf 62129856946257)) (node (node (lf 29139004497941) (lf 102264782405656) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136125476) (lf 119311307415701) (lf 3162371)) (node (lf 6241624093) (lf 33539064504349) (lf 69825364451407) (lf 3391797)) (node (lf 774711505958748292) (lf 15235375299) (lf 13355938164705535475786) (lf 3391851))) (node (node (node (lf 385041) (lf 11275395112) (lf 385041) (lf 385041)) (lf 7449468967) (lf 8707854109071898132676) (lf 9445818464107209818288)) (node (node (lf 30238650343447) (lf 136350717116456) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973036613654) (lf 136903762026697) (lf 3195149)) (node (lf 2080595991) (lf 34638576148527) (lf 1585318752055590944) (lf 3277117)) (node (lf 6715398561535624495238) (lf 5302198343) (lf 7584194667) (lf 3424627)))) (node (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (lf 10994520702001000833058) (lf 128107668906181) (lf 69826572574827)) (node (node (lf 139273) (lf 17046757502) (lf 139273) (lf 139273)) (lf 132503030849709) (lf 16040845519) (lf 16712016089)) (node (node (lf 14563877015) (lf 14228602938) (lf 14563877015) (lf 14563877015)) (lf 2039977) (lf 999920078253867210) (lf 3490073)) (node (lf 10805813401) (lf 140200551866551) (lf 16040927431) (lf 3195211))) (node (node (node (lf 581639) (lf 11275378728) (lf 581639) (lf 581639)) (lf 3288703019) (lf 129206375243971) (lf 16175194287)) (node (node (lf 5570256915) (lf 14630920282) (lf 5570256915) (lf 5570256915)) (lf 12550840499) (lf 1728595) (lf 140203773386943)) (node (node (lf 120409073901723) (lf 17047388286) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648923) (lf 121510263619740) (lf 3424553)) (node (lf 1351717) (lf 4765294659) (lf 15638012073) (lf 3408225))) (node (node (node (lf 9887797121271134814212) (lf 16107217008) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218149) (lf 7315497029) (lf 1657386792662171696)) (node (node (lf 99516071190675) (lf 128653061865496) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136010772) (lf 990910679573217428) (lf 3227907)) (node (lf 14832345243) (lf 4094074925) (lf 140202699612367) (lf 3522869)) (node (lf 1368103) (lf 5167947843) (lf 131407546245323) (lf 3211631))) (node (node (node (lf 647175) (lf 12214919222) (lf 647175) (lf 647175)) (lf 12819243183) (lf 7449747535) (lf 811059)) (node (node (lf 3691175955) (lf 109963242962996) (lf 3691175955) (lf 3691175955)) (lf 855784546461073558) (lf 136354006106264) (lf 3326221)) (node (lf 6375596055) (lf 69823216705567) (lf 876643) (lf 3350935)) (node (lf 26940786647049) (lf 13893165251) (lf 7315742765) (lf 3375481))))) (node (node (node (node (node (lf 286727) (lf 3506553) (lf 286727) (lf 286727)) (lf 1333091880732508168) (lf 44535120453641) (lf 7584194637)) (node (node (lf 1302673) (lf 1736711) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 7449731143) (lf 1728691)) (node (node (lf 819742003734659206) (lf 136351522422836) (lf 819742003734659206) (lf 819742003734659206)) (lf 1499305) (lf 12765570287955624935450) (lf 3293455)) (node (lf 12819095707) (lf 12819325111) (lf 1859779) (lf 3227973))) (node (node (node (lf 172037) (lf 3506559) (lf 172037) (lf 172037)) (lf 129204227498147) (lf 8560262142083443769480) (lf 69826438324303)) (node (node (lf 1319057) (lf 12080021521) (lf 1319057) (lf 1319057)) (lf 16174686377) (lf 7583965263) (lf 25502122044)) (node (node (lf 50031738740763) (lf 139650460008506) (lf 50031738740763) (lf 50031738740763)) (lf 33539064487979) (lf 1810525) (lf 3178785)) (node (lf 6644080675) (lf 1564861) (lf 130857454813382) (lf 3408215))) (node (node (node (lf 40134926082057) (lf 12482723845) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 129207314768067) (lf 16040943791)) (node (node (lf 10403111059) (lf 16643981329) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 6107586579) (lf 1153061708313116862)) (node (node (lf 1946378261) (lf 131957099724906) (lf 1946378261) (lf 1946378261)) (lf 855787295844221098) (lf 6376087583) (lf 3195179)) (node (lf 3020234789) (lf 5570650179) (lf 1925227) (lf 3375461))) (node (node (node (lf 1417349) (lf 139271) (lf 1417349) (lf 1417349)) (lf 3288719399) (lf 15906480331) (lf 141303419347177)) (node (node (lf 117110136316053) (lf 100066832859176) (lf 117110136316053) (lf 117110136316053)) (lf 12685058197) (lf 5570617367) (lf 3482023)) (node (lf 14832607389) (lf 12685107357) (lf 139652943691934) (lf 3506487)) (node (lf 10846928735012479320070) (lf 117111747322053) (lf 129207851638955) (lf 3408241)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (lf 15637749927) (lf 1477224663142154248) (lf 132507057873101)) (node (node (lf 1433735) (lf 15704342535) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 14966989007) (lf 3080313)) (node (node (lf 18143619768329) (lf 14228570166) (lf 18143619768329) (lf 18143619768329)) (lf 1482921) (lf 122610379350219) (lf 3195157)) (node (lf 14966841503) (lf 12819292335) (lf 7315677221) (lf 3342663))) (node (node (node (lf 1220741) (lf 1106053) (lf 1220741) (lf 1220741)) (lf 129205167055019) (lf 58829979639883) (lf 13503584176538449985582)) (node (node (lf 1543675923) (lf 12482723857) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 101553901283135817486237712) (lf 69826438225983)) (node (node (lf 10404369013426501156891) (lf 131954818023496) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638576050203) (lf 6241869901) (lf 3227941)) (node (lf 11476967587) (lf 1548465) (lf 130857454583974) (lf 3539287))) (node (node (node (lf 7379382255801213173892) (lf 1736709) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686315) (lf 5436448843) (lf 17114718383)) (node (node (lf 7748434236364146507923) (lf 92369177608216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 14698569923) (lf 17249067249)) (node (node (lf 6241394717) (lf 139654083887216) (lf 6241394717) (lf 6241394717)) (lf 855786745484361882) (lf 8523604047) (lf 3244337)) (node (lf 95119098552483) (lf 14161584323) (lf 59930565173291) (lf 3506533))) (node (node (node (lf 1679533) (lf 10200743943) (lf 1679533) (lf 1679533)) (lf 4228243499) (lf 14832738501) (lf 9445818464107210014928)) (node (node (lf 1237015) (lf 119858042454056) (lf 1237015) (lf 1237015)) (lf 1396149973036711974) (lf 188022797254678) (lf 3211529)) (node (lf 2214846487) (lf 12685058205) (lf 6241787937) (lf 3440955)) (node (lf 11745419427) (lf 954875284611965060) (lf 1062978719843958954) (lf 3506545)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 128107668906183) (lf 130307833036972)) (node (node (lf 1695919) (lf 16643981319) (lf 1695919) (lf 1695919)) (lf 11216124826914795126800) (lf 16040714443) (lf 141303956185305)) (node (node (lf 1261025489527685128) (lf 136351656640566) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711590057) (lf 122610245066907) (lf 3408153)) (node (lf 2214830105) (lf 17114325151) (lf 195720318058532) (lf 3457353))) (node (node (node (lf 73735) (lf 10200743941) (lf 73735) (lf 73735)) (lf 1053944578930204834) (lf 120410416455883) (lf 132507192090799)) (node (node (lf 3422740499) (lf 1736721) (lf 3422740499) (lf 3422740499)) (lf 3691405347) (lf 1080978823360118928) (lf 1720444884026638398)) (node (node (lf 120409073885339) (lf 15705210986) (lf 120409073885339) (lf 120409073885339)) (lf 11584834533905444192282) (lf 121510733455565) (lf 3309863)) (node (lf 12013887651) (lf 2105521) (lf 16175145129) (lf 3490139))) (node (node (node (lf 630801) (lf 15704342533) (lf 630801) (lf 630801)) (lf 12685025453) (lf 6241787981) (lf 62129856716849)) (node (node (lf 10182728842672787832836) (lf 109961363914776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1387141674136125460) (lf 121510330671253) (lf 3187075)) (node (lf 10805813403) (lf 4094124085) (lf 69825364451359) (lf 3424565)) (node (lf 810740302977712260) (lf 8338874188302428700867) (lf 13355938164705535475754) (lf 3441003))) (node (node (node (lf 647185) (lf 12080021511) (lf 647185) (lf 647185)) (lf 7449600047) (lf 1695823) (lf 9445818464106941382832)) (node (node (lf 2080579607) (lf 139649252048936) (lf 2080579607) (lf 2080579607)) (lf 11437260579116744491030) (lf 119311307448473) (lf 3244301)) (node (lf 4228112411) (lf 34638576148511) (lf 193520355377184) (lf 3162431)) (node (lf 1384489) (lf 12027628456416746422278) (lf 7584194667) (lf 3473779)))) (node (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 8560262142083443769540) (lf 62129856929871)) (node (node (lf 270353) (lf 10200743953) (lf 270353) (lf 270353)) (lf 11879702697) (lf 8781650092566125297862) (lf 140754200363224)) (node (node (lf 14563877013) (lf 119859250413626) (lf 14563877013) (lf 14563877013)) (lf 2039961) (lf 999920078253867162) (lf 3522841)) (node (lf 725166411895472272) (lf 140200551866543) (lf 16040927399) (lf 3342667))) (node (node (node (lf 1122439) (lf 12080021509) (lf 1122439) (lf 1122439)) (lf 3020251173) (lf 129207314784459) (lf 140203907735759)) (node (node (lf 82814444134824463330082835) (lf 15704342545) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12148170915) (lf 745555) (lf 140754603065566)) (node (node (lf 120409073868947) (lf 128657491050586) (lf 120409073868947) (lf 120409073868947)) (lf 105015911276715) (lf 1826911) (lf 3457321)) (node (lf 29139809902627) (lf 5033730115) (lf 136905372803273) (lf 3440993))) (node (node (node (lf 1286289) (lf 16643981317) (lf 1286289) (lf 1286289)) (lf 15906349229) (lf 7315628109) (lf 13577312605488510795824)) (node (node (lf 117108257235091) (lf 131951596797976) (lf 117108257235091) (lf 117108257235091)) (lf 12148170901) (lf 972894631594852500) (lf 3326211)) (node (lf 10805813397) (lf 4094074909) (lf 140202699612319) (lf 3359031)) (node (lf 30239321546787) (lf 5167980613) (lf 131407546245291) (lf 3285391))) (node (node (node (lf 385055) (lf 12482723847) (lf 385055) (lf 385055)) (lf 16040468655) (lf 5302214727) (lf 679987)) (node (node (lf 3691241495) (lf 14228553780) (lf 3691241495) (lf 3691241495)) (lf 1499317) (lf 1794139) (lf 3162383)) (node (lf 6375858207) (lf 69823216672815) (lf 811075) (lf 3547567)) (node (lf 10920688686960707141640) (lf 927851487757353094) (lf 7315742797) (lf 3408249))))) (node (node (node (node (node (lf 286739) (lf 3539321) (lf 286739) (lf 286739)) (lf 1333091880732491784) (lf 1477224663142154308) (lf 7584194605)) (node (node (lf 1433745) (lf 1736839) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 7449862223) (lf 15168323762)) (node (node (lf 1253401) (lf 139650057355316) (lf 1253401) (lf 1253401)) (lf 1499289) (lf 12765561280206010400794) (lf 3326223)) (node (lf 14966579355) (lf 12819325103) (lf 1859747) (lf 3342661))) (node (node (node (lf 303109) (lf 57349) (lf 303109) (lf 303109)) (lf 129205167038635) (lf 8560262142083443753096) (lf 69826438324271)) (node (node (lf 1450129) (lf 12080783412) (lf 1450129) (lf 1450129)) (lf 8855234388183685070992) (lf 5436448841) (lf 208914457788476)) (node (node (lf 50031738707987) (lf 14228717640) (lf 50031738707987) (lf 50031738707987)) (lf 33539064487963) (lf 6241869901) (lf 3211553)) (node (lf 2886000675) (lf 1564849) (lf 130857454813350) (lf 3424599))) (node (node (node (lf 79791760533807327459983364) (lf 12483338298) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094009381) (lf 981897982156300482) (lf 140203773485263)) (node (node (lf 12013723795) (lf 16644186232) (lf 12013723795) (lf 12013723795)) (lf 12550824099) (lf 14698586323) (lf 140203706269886)) (node (node (lf 4093878299) (lf 136355146301546) (lf 4093878299) (lf 4093878299)) (lf 855787295844221082) (lf 778319) (lf 3309867)) (node (lf 3557105701) (lf 97322144410151951708749891) (lf 61030211084387) (lf 3391845))) (node (node (node (lf 1679493) (lf 1187847) (lf 1679493) (lf 1679493)) (lf 4228259887) (lf 14027432133) (lf 132507057856689)) (node (node (lf 117110136348821) (lf 102265856147496) (lf 117110136348821) (lf 117110136348821)) (lf 846776247694688404) (lf 6375923735) (lf 3514795)) (node (lf 8117414157133615939732) (lf 103916399665325) (lf 6376104017) (lf 3522871)) (node (lf 11342766243) (lf 918844288368394372) (lf 1071986469458690250) (lf 3441009)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 15637815465) (lf 1477224663142137864) (lf 132507057873069)) (node (node (lf 1695879) (lf 15704580202) (lf 1695879) (lf 1695879)) (lf 62125695688745) (lf 16040730831) (lf 3080313)) (node (node (lf 18143619751945) (lf 119858981978166) (lf 18143619751945) (lf 18143619751945)) (lf 1482905) (lf 122610379350171) (lf 3227925)) (node (lf 8191210140627843104918) (lf 12819292319) (lf 195720318304324) (lf 3375433))) (node (node (node (lf 1351813) (lf 1187845) (lf 1351813) (lf 1351813)) (lf 129205167022243) (lf 58829979607107) (lf 16175194347)) (node (node (lf 1812111379) (lf 12483436602) (lf 1812111379) (lf 1812111379)) (lf 3557187619) (lf 132505178595529) (lf 210015244632158)) (node (node (lf 102815008792731) (lf 136352864600136) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455804051498) (lf 6241869853) (lf 3162407)) (node (lf 15235063971) (lf 1548449) (lf 130857051930790) (lf 3359067))) (node (node (node (lf 7379454313395251101828) (lf 1736837) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611234469) (lf 5167996997) (lf 9372026984762365821102)) (node (node (lf 1220629) (lf 98966247473176) (lf 1220629) (lf 1220629)) (lf 33538661834789) (lf 14698569875) (lf 17249018097)) (node (node (lf 4093878293) (lf 139654620758136) (lf 4093878293) (lf 4093878293)) (lf 1548349) (lf 8523603999) (lf 3309873)) (node (lf 99517413499043) (lf 15235326147) (lf 59930564976683) (lf 3539301))) (node (node (node (lf 918828892453732484) (lf 10201653272) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449468971) (lf 15906480325) (lf 9445818464107210014896)) (node (node (lf 30238247673875) (lf 128654135607336) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973036711958) (lf 188021991850006) (lf 3227913)) (node (lf 4228128799) (lf 851282596235411612) (lf 193520355475536) (lf 3522875)) (node (lf 12282290339) (lf 1630279) (lf 1071985919098699946) (lf 3359091)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (lf 58827831894059) (lf 119311039013061) (lf 131957301805228)) (node (node (lf 927837191354318982) (lf 16644104312) (lf 927837191354318982) (lf 927837191354318982)) (lf 11216124826914660876304) (lf 14966972615) (lf 17249018089)) (node (node (lf 1261025489527668744) (lf 139650191573046) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16711590041) (lf 122610245001371) (lf 3424537)) (node (lf 10625473221738958618640) (lf 105015911309487) (lf 16040927459) (lf 3490121))) (node (node (node (lf 188423) (lf 10201636888) (lf 188423) (lf 188423)) (lf 1053944579064422562) (lf 129206509478091) (lf 17114734831)) (node (node (lf 5570224147) (lf 1736849) (lf 5570224147) (lf 5570224147)) (lf 3691405331) (lf 1080978823360086160) (lf 141304358887647)) (node (node (lf 102815008776339) (lf 16107864176) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 121510733455517) (lf 3375401)) (node (lf 15235113123) (lf 1153025970829394080) (lf 16712016073) (lf 3318163))) (node (node (node (lf 368669) (lf 15704563818) (lf 368669) (lf 368669)) (lf 15906250925) (lf 7315529805) (lf 62129722499121)) (node (node (lf 10182836931262867980292) (lf 14228324376) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1387137825643986964) (lf 990910679573217476) (lf 3195139)) (node (lf 10537361557) (lf 4094124077) (lf 8523604047) (lf 3473717)) (node (lf 810742502000967812) (lf 1613893) (lf 13355938164705535279146) (lf 3457387))) (node (node (node (lf 253959) (lf 12080701492) (lf 253959) (lf 253959)) (lf 11879702699) (lf 5436465227) (lf 9445818463007429755056)) (node (node (lf 3691192343) (lf 100067638165556) (lf 3691192343) (lf 3691192343)) (lf 12819292339) (lf 136903762026649) (lf 3260685)) (node (lf 6375596059) (lf 69823216705591) (lf 193520221159456) (lf 3277119)) (node (lf 26940786663461) (lf 13490512067) (lf 62129722712109) (lf 3506547)))) (node (node (node (node (lf 873787397950718084) (lf 3408255) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 7969930299079227113608) (lf 62129856929839)) (node (node (lf 401425) (lf 10201735192) (lf 401425) (lf 401425)) (lf 16174686383) (lf 1712209) (lf 7315628093)) (node (node (lf 7969714099905612644488) (lf 128655343566906) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116992775226982552) (lf 999920078253801626) (lf 3162395)) (node (lf 1335331) (lf 140200551866527) (lf 15637995687) (lf 3211601))) (node (node (node (lf 1237127) (lf 12080685108) (lf 1237127) (lf 1237127)) (lf 7315234859) (lf 120410416439491) (lf 140203907735727)) (node (node (lf 10134659219) (lf 15704662122) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 680003) (lf 140754603065534)) (node (node (lf 837756402579759250) (lf 131956025983066) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276699) (lf 778331) (lf 3506473)) (node (lf 2751766563) (lf 5570601027) (lf 132506789159081) (lf 3473761))) (node (node (node (lf 1417361) (lf 16644087928) (lf 1417361) (lf 1417361)) (lf 8707709976289488486564) (lf 14027432139) (lf 1657386792661942320)) (node (node (lf 117108525670547) (lf 136349643374616) (lf 117108525670547) (lf 117108525670547)) (lf 103915996995733) (lf 990909030104334484) (lf 3350935)) (node (lf 14832378013) (lf 11658617006051033448476) (lf 139652943790286) (lf 3408183)) (node (lf 30239724216359) (lf 11953832472922519257092) (lf 130307900137643) (lf 3309935))) (node (node (node (lf 647199) (lf 12483354682) (lf 647199) (lf 647199)) (lf 11745452199) (lf 6375989323) (lf 203416228479026)) (node (node (lf 84022336846697872777953286) (lf 119858847760436) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12282405033) (lf 51133398278171) (lf 3211535)) (node (lf 10805829787) (lf 69823216672799) (lf 811043) (lf 3490115)) (node (lf 1333091880732508196) (lf 1646665) (lf 7315742765) (lf 3424633))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x254609f800d00dd 0x179a4a9c0e509b9 0x1fea4aac3cf0796 0x19fc34687ef103a) (w 0x2566371881292af 0x1bfc041495b8d42 0x1b5c40586fe92bb 0xf524afc00b0106)) (q (w 0xddc3584961887e 0xaec1b0834692c7 0x110c2ad851a92cb 0x1bac3fd868a92cf) (w 0x20743ae49698f46 0x1bc24b6c7fb12d7 0x2c02d86d31012 0x162422285ec92df))) (q (q (w 0x25ce369800a92e3 0x16c4bac6d90de5 0x1ba4bcc6ff12ef 0x17a42f7825d08ca) (w 0xb1c164801e92f7 0x25fe2c1868692fb 0x26062ae855b012d 0x1f2a4c1c0f705dd)) (q (w 0x4f428e47cb8dca 0x261e40887fc930b 0xcec28e49898f8e 0x1194290498b8d0a) (w 0x263e2c3801e931b 0x25a4c8c6c90d79 0x20743e849938512 0x174a4cac80d0fa3)))) (q (q (q (w 0x17ba4cbc57b0bf2 0x16e42d549998c5e 0x17cc2ea499b83ce 0x8bc2f7499d8af6) (w 0x193424c8096933f 0x264e24c89929343 0x268e3cc88090f01 0x2a10dc2630435)) (q (w 0x98e36c86d70afa 0x1b66302860700b5 0x2696156835505a5 0x261e34889870ea5) (w 0x1e9c4d3c8011041 0x1b9440186929353 0x1e5e37387969357 0xb5a4d5c9ab0e79))) (q (q (w 0xab44d6c027004a 0x16cc31b85ac935f 0x26ce154867e9363 0xcbc3b4c6eb0ed1) (w 0x26de1848840936b 0x7a399c7f90e65 0x1a924dcc2c50586 0x20043f349bb8a52)) (q (w 0x262434849bd8ffe 0x206a4e0c593137f 0x27163fd89c3903a 0xb5a4e3c7cb0ead) (w 0x1a443fe88110ea6 0x272e01380251393 0x1a3a4e6c9c50d1d 0x1ba43ad49cf8ffa))))) (q (q (q (q (w 0x274622285228eb7 0x80a4e9c98705a5 0x275601380231356 0x25924ebc5430d65) (w 0x1cdc10149d98716 0x203a4edc75d0dd6 0x1a943fe89dd9022 0x18dc35f49df8d26)) (q (w 0x1b96372873c93c3 0x206c37587e30cb5 0x278e31086ae8e7b 0x279634789c50d65) (w 0xe024f3c3b1068d 0x27924f4c6af04ea 0x202c39049eb8a92 0x27b615d83468e43))) (q (q (w 0x27be35984870d61 0x27c637187ff0d19 0x1ffa38fc8090e3d 0x16f434e49f38dc6) (w 0x269e4d386b093eb 0x20144fbc7c30e35 0x27ee40887c693f3 0x273435749fd8f22)) (q (w 0x2806408875293ff 0x15d4501c47b0d5d 0x16c434e4a058a9a 0x282637187bc940f) (w 0x1ac2505c285012d 0x192c35e4a0d939a 0x28464fd8738941f 0xd1a509c5490d65)))) (q (q (q (w 0x26da50ac2c10736 0x25643aa49b781ee 0x1f1250cc6a5142f 0x200439d4a1b9386) (w 0x1ba637487408e77 0xb5a3a0c13d0699 0x18043504a1d8556 0x28862b6840e943f)) (q (w 0xcc24fec9fd081d 0x12ac2ba4a2386aa 0x289e1b88a12944b 0x1b7e04186df0e0d) (w 0x2722383c4791405 0x272601380250556 0xbec41c81db13a9 0x21141548385060a))) (q (q (w 0x1a8a4eac9af05ae 0x275441e4a038c02 0x1ff4370875305fa 0x3b401380250d1e) (w 0x3dc42089b710ba 0x1c0c3ee8776936f 0x275640e87a28eef 0x13a23d3c8010f4d)) (q (w 0xc7441a4a299352 0x28b64e382da9457 0x28be375881b1425 0x2032518c6311321) (w 0x28d63508a339386 0x284a51bc5f910a9 0x76c2d74a3986ee 0x28f630c89fe9477)))))) (q (q (q (q (q (w 0x273a51fc7eb0f29 0x16cc2d34a418dc2 0x29161fc85a49487 0x19d2523c3910d81) (w 0x1b12524c63d095e 0x45a362c3930c7e 0x185433b4a4b808a 0x293602f80610152)) (q (w 0x169a527c46d07d5 0x294e31d8a5183da 0xfaa52ac4c70a39 0x1e6252bc3cb08c2) (w 0x10ac4b747999012 0x14040918127085e 0x85610a82190a06 0x18a438287b70fbd))) (q (q (w 0x2904407442f8106 0x17d452dc6a114b3 0x297e4ad87c894bb 0x17e43504a618b1e) (w 0x1ff4370880f14c7 0x1b544b94a658d16 0x299e1c583b692e7 0x230a4adc95b0ffd)) (q (w 0x2941db86cd14ba 0x1a2c4634a69814e 0x29b618c88a294d7 0x1692537c6f100b5) (w 0xe4435f4a718b76 0x29d606982d494e7 0x35a53bc0f705e1 0x185433840d78e16)))) (q (q (q (w 0x29ee1f784ee94f3 0xbc42dd84210cfa 0x2a4051810709f6 0xaac4534a7d8d12) (w 0x29f444f831305e2 0x25e64bc80828627 0xc4c07b8319113d 0x1fec375875d0f46)) (q (w 0x13ea189c3d70d16 0x76c10885bb0632 0x6ec05380a30626 0x18744bc43138d12) (w 0x1b5e40586d694fb 0xc4c53fc3051155 0x15ec2f9858e8627 0x15ec2fc858e9503))) (q (q (w 0xc4c45f87c71507 0xbb44d387608627 0xc4c18d88c6934f 0x2a16159867e8627) (w 0x71c543c311114d 0x2a2e1898a899146 0x1c4a546c5f90d45 0x7a547c75d103a)) (q (w 0xbba548c2bd057e 0x22aa549c69112da 0xf5c26f4a9585fa 0x29a44654a978a4a) (w 0xdc427685490ad2 0x22ac17882f30cfa 0x44c08881f905fa 0x2a6629e851a94d3))))) (q (q (q (q (w 0x163a54dc4bf12e5 0x3dc54a4a9d87ba 0x229c45f80cf14d2 0x1bac3d1875d038e) (w 0x2014373871b0ff6 0x231c18988a30d22 0x52406b4a959516 0x7e436981150daa)) (q (w 0x3dc178800b14d2 0x26cc45584bf0982 0x2a5417382a90572 0x22fc2bd8867105e) (w 0x229c0df87f10376 0x1bac3d1875d038e 0x2014373871b0ff6 0x231c18988a30d22))) (q (q (w 0xc3c44f40d79516 0x71c45380d70da7 0x2a5a06bc3131146 0x2a142c786a70976) (w 0xd8445588af0bf2 0x35c1a782e505fa 0x228c0e388a7116e 0x1f1c3f8880f0626)) (q (w 0x35e52088bf0af6 0x1962189c4ab0cc1 0x25643e446e78956 0x26ce15982ee92b3) (w 0x1aba520c0f7113d 0x2a2e30d8a698a92 0x35c463831b1511 0x186453488ca9513)))) (q (q (q (w 0x1b8c3e48590952b 0x1f142c84a979026 0x2a8640d86eb153f 0x22fa551c4490a45) (w 0x15ec2c84aa58bf2 0x1b843e38590954f 0x1aba554c68f0ffa 0x16aa555c61b1542)) (q (w 0x7bc2d74aad83de 0x2ac62bd8aa8955f 0x16c45264ab3917e 0x64c2ba4a4d814e) (w 0x1bf429e8083156b 0x232c37886d50d7a 0x186430e861b00b6 0xc4c32c82690486))) (q (q (w 0x26452688c30956 0x1b5645f8867105e 0x196430d86cb1195 0x1b2454a4a4d8956) (w 0x1a5452688c30ce2 0x22dc27988b30daa 0x2a3435081530a62 0x206c3dd87e51026)) (q (w 0x1f2437586e10dc6 0x29c2c887c50f8e 0x18402f86150152 0x1b5645f857b1512) (w 0x2a245528ab3118e 0x13dc55488c68dc7 0x227c2bd85f9116e 0x1b8e54488bf0dc6))))))) (q (q (q (q (q (q (w 0x227a526c3710d65 0x22fc2f984f70daa 0x17e42c846d5916e 0x29c2d88676952b) (w 0x17c36486150152 0x1b544614ab380c2 0x17cc55546d59566 0x186453c4aab8af6)) (q (w 0x1bac40d85b10d5e 0x230c55285910f8a 0x1b5446585491556 0x2a4053806100be) (w 0x1b5645f8a890af6 0x1aba53cc4cf027d 0x6bc3434aa58c36 0x12ac29f856e835f))) (q (q (w 0x2ace30c86709557 0x1fea55bc0f709d9 0x71c16b4ab993aa 0x2af61a786a49577) (w 0x263a504ca090ffd 0x263e43588330b0a 0x2afe3d288110fe1 0x1fbe37587ef0cfd)) (q (w 0x2b063d587c30ec9 0x1d82561c5830bcd 0x2b1e4108ac59002 0x1a2a564c4ab0add) (w 0x2b365648acb9412 0x19d2567c5f10b1d 0x17841a64ad18b62 0x2b561eb841e95a7)))) (q (q (q (w 0x267a56bc6190d7d 0x16e4451499f8b16 0x2b6e4ee87ba95b3 0x277a56ec6e9040d) (w 0x28cc3574adf86aa 0x1a92571c6a115c3 0x18044614ae59466 0x206c40e87e295cf)) (q (w 0x1d6c16947e38cb2 0x1a9440dc1c71032 0x1a34300895a95d3 0x1592576c8c315d7) (w 0x1a82577c089010a 0x231a370c6e1101e 0xedc184834f13be 0x2bc605380a50722))) (q (q (w 0x2bce45f86310ce5 0x2964463869b140d 0x22bc2f883550d4e 0x1aec1c586750ce6) (w 0x2a405388a713c2 0x1d744d988ae95eb 0xedc37583710716 0x1a94347834f0ff6)) (q (w 0x231c44f8a5901ee 0x29c0528311061e 0x149457888ab15ea 0x26ce57786cd15de) (w 0x2bb2578c3550d49 0x2baa576c5251366 0x18043544af58a4a 0xd3c4d988c30a4a))))) (q (q (q (q (w 0x229c45182ab1036 0xedc188831b069e 0x22ac36580a7014a 0x2bbc57688c70612) (w 0xc7452082ee9037 0x2034375875d1367 0x1bac5788a868dd7 0xdc41c588af0566)) (q (w 0xc2445585251036 0x1bae5778aed118e 0x2ada40dca1905a5 0x71c4514a19897a) (w 0x25c41a185229483 0x1752576c685088a 0x17cc2c84aef932a 0x6c09e8aa295ef))) (q (q (w 0x2bee2fa86a095f3 0x15dc3e0c7c30f81 0xae43434afd900a 0x1f74394819695ff) (w 0x14e2580c0830e06 0x20a581c05d00c2 0x35c55347018e02 0xbba06bc8bf0be6)) (q (w 0x28a43574b059582 0x2c1e2f98aa69453 0x190446188bf1512 0x1fac3f44b098c6e) (w 0x2c360f385a69617 0x17e4338862f117d 0x2c3e05480a70be2 0x208440087611365)))) (q (q (q (w 0x26ce16586868ec3 0xb5a588c9c50d5d 0x3141a34a419482 0x2c5632086bc9627) (w 0x26e6419886b1371 0x17458bc0cb027d 0xdc41db4b19810a 0x17962f2834c9637)) (q (w 0x1af258ec6010cb1 0x1df43b34b1f8d9a 0x2c861a789de8ecf 0x1ac2591c14b0ae1) (w 0xd3c33986191636 0x208435086a50be2 0x1ffc4088801101e 0x2a405380a50ffa))) (q (q (w 0x2c9e4008792964b 0x281a594c6cb0d79 0x1b2c3604b2b8d9e 0x2cbe4008716965b) (w 0x1eac3e188250d5d 0x2cce40087c89663 0x2a9254bca970d41 0x17d44658549146a)) (q (w 0x22fc29286cb1186 0x2cde1608686966b 0x1b5434e86cf1669 0x44c273840c966b) (w 0x12ac56480cf008a 0x131c18b84dd113e 0xf5c0e388b7114e 0x1e4c3dd858f0b22)))))) (q (q (q (q (q (w 0x200440887c90e2e 0x14943508813101e 0x22cc2f9857b1606 0x16c42db88a31186) (w 0x22fc36a8b350b72 0x196437087e48e2f 0x1f263208b288f27 0x185a59ac7170dd6)) (q (w 0x2c641a18aed1332 0x17c03084450a46 0xddc3b04aed8b06 0x22ac59a88cb1472) (w 0x2bb44be89b9115e 0x14ec26386870552 0x174419886b00c2 0x1c5c2c18b030dd6))) (q (q (w 0x20cc4358a908e2f 0x25f640986a68ec3 0xbea548c33f027d 0xab41694aed8736) (w 0x1f6640487d89607 0x9d402d86290de2 0x18042fc86090e0e 0x29a4509814b0496)) (q (w 0x1a94350856f0ae2 0x200440787bd1042 0x1a2c3fe87ff1022 0x26441785250a92) (w 0x2c3a59ac717118e 0x18dc58f4b398b66 0x2cd446586eb1677 0x2cf61c586c6966b)))) (q (q (q (w 0x230c3008a5b118d 0x2cd638b8525166a 0x2cfe016803109bd 0x1bf25a0c3cb0891) (w 0x28441014b439012 0x2a1455f8ab69423 0x2afe44b8096950b 0x2d1615682ab1211)) (q (w 0x2d1e016803109b9 0x18fc5a4c3930d7d 0x18fc1ce86be9697 0x282e0208a0a969b) (w 0x19fa200c4010add 0x11ac25947f18fe2 0x2ab62c38aac88d7 0x1aca5a7c7e312c5))) (q (q (w 0x2d4e1bf8b518ab2 0x1ef42998b230d49 0x2ae42784b239026 0x7bc17d4b558d1e) (w 0xacc1bb833096af 0x16542be83de96b3 0x7dc2c84b5b8b22 0x1e26404878896bb)) (q (w 0x1846308806d0c25 0xd341a2815912f5 0x1a8c4ee87e48c27 0x2d8625e893296bf) (w 0x1a8c5b1c601126d 0x2d9e2928afa96cb 0x2da60bf81550339 0xd12589c2c91625))))) (q (q (q (q (w 0x2da41a34b6b845e 0x1a8c2f8867696db 0xd941b1806f0962 0x1ddc1c144b1869e) (w 0x76c17846778106 0x2dbe2a489fe8eef 0x19043634b719272 0x2dd6127834496e7)) (q (w 0x2dde408880f0d45 0x1a825bcca330d45 0x2df64998b7b8a52 0xd125bfc73d14d1) (w 0x6c41a24b818466 0x6b40eb4b838366 0x13c41f785a8970b 0x2dc42a48619170f))) (q (q (w 0x1a2c3fd881d0f46 0x1ab45c34b899272 0x202c3c14b878c32 0x99c13282ec8f07) (w 0x202c3a582931717 0x1e125c6c05b0de6 0xf7c37a87858ff2 0x14c41df8b8f80b6)) (q (w 0x163c1ae835b1723 0x2adc33c86a30d42 0x1b1c49b853d0c02 0x2e4e45a884d0d9a) (w 0x1ab427883ef0b59 0x3dc30c8b931276 0x25d43a54b9383b6 0x2e56149897580b6)))) (q (q (q (w 0x1a8c254835d06b6 0x24dc300865b0cb2 0x2e5e45a884d0d9a 0x2e4c5cb8b711275) (w 0x3dc17882ef04e2 0x235c1ff81f50b76 0x203c3e382ab0632 0x1fac3f487fd1022)) (q (w 0x20743d1875d1006 0xc3447e868d0ff6 0xc6c49c8305121a 0x2e4e2948afa8f8f) (w 0x12f4499864d1301 0x1afc360853d156e 0xeda4c0c887116e 0x1b5c0054b6d96da))) (q (q (w 0x20743d189808daf 0x12c24c0c6910ff6 0x2e1a258c8b7109e 0x186c49a85bb0b06) (w 0x1a0c5b64b9793fe 0x203c45b84b11712 0x16fc15287fd1022 0x76c2a48b97126e)) (q (w 0x1e8c3ae82ef05e2 0x3dc34887fb103a 0xaac3e389811276 0xc3447e8305121a) (w 0xc6c49c831911ae 0x1f1e5af86588963 0x3dc1788ac109e1 0x1f8c53449818556)))))))) (q (q (q (q (q (q (q (w 0x14a44994ac18956 0x2db62fa86a296bf 0x280a5c4c6411269 0x13a25cbc811101e) (w 0x1be25ccc551097a 0x19da37cc05b0f6e 0x15d4278819307e6 0x152c2a386769737)) (q (w 0xbc413886779736 0x221425580f705de 0x1ef41558321116a 0x1e8c3ae87ff1002) (w 0x23f434787fb103a 0x235c182890d061a 0x24e425889270632 0xd7416a4b9b8636))) (q (q (w 0x160c2d74b9d81a6 0x13c449a83ef173f 0x2dc42a486190c36 0x3dc17881db01ee) (w 0x20743ae87a31736 0x23f4155868f0ff6 0x24e418c830d11ae 0x2dc6182890d0636)) (q (w 0x2e6e13a827305d9 0xd741ad853100b5 0x1a925d0c6a30d42 0x2e962998ba386ba) (w 0x2e9e304860b00b5 0x1bfc40586f31742 0x21344428a050106 0x20845a987bd116a)))) (q (q (q (w 0xaac5cd87ff1002 0x2e943fd881d0eba 0x1a2c3fe8811101e 0x4343bb85a69753) (w 0x103449a85b50b06 0x15b404184850c4a 0x221430c8ba91736 0x1d7440187eb0f2a)) (q (w 0x20845a987fb103a 0x1a8415587ff1002 0x2e8437888090dfa 0x1a2c3fe8811101e) (w 0x20a2b6c84d116a 0x1ac4357837d0a9a 0x1bc440486fd0ada 0x22d442688851742))) (q (q (w 0x2d4c3fe8811101e 0x1a2c3ff88011042 0x202c3798ba68adb 0x2214378c0830dfe) (w 0x2e6c5d288b5109a 0x43c16a46fd8556 0x12142b7840d0d3e 0x2ea437e854d08f6)) (q (w 0x1ff44088753101e 0x1ef440187eb0f2a 0x2d4c3fd881d0eba 0x1a2c3ff88011042) (w 0x153437846fd8556 0x1bf435886af06fa 0x2d4c45a884d110a 0x2e943ff88011042))))) (q (q (q (q (w 0x1a2c3fe8811101e 0x235c47e856d8ada 0x1b3449d8319061a 0x12c44938b71126e) (w 0xc14486831b1272 0x1bcc5ce86d88de3 0x2e2c149874b1016 0x12ac32c865f048a)) (q (w 0xaac46b88b5109a 0x14f420284f08db3 0xedc0c886c1022a 0x6ec2da8210880b) (w 0x19dc202834f05a6 0xbbc178827103b6 0x1b6449b82a501ee 0xc840fa88b5110a))) (q (q (w 0x221c45b884f009a 0x1d4c37882ab15ae 0x1fac3f487fd1022 0x1ffc40087bd1006) (w 0x1fec40e87a30eba 0x1a3c40287c30e36 0xc3447e8305121a 0x249c49d831911ae)) (q (w 0x101618d89390962 0x20a33bc4370bcd 0x183c03746d99686 0x15b449b46f18c1a) (w 0x23f4182890d080a 0x249c18c88d7061a 0x2dc418d89390962 0x12c60c38346880b)))) (q (q (q (w 0x16a2b6cb770ff9 0x1bcc5d085ff0bfa 0x189404186ff1016 0x15244c046f3974a) (w 0x1bfe40887d28dfb 0x1d5238dc5511265 0x1e6421847539002 0x1fec4e18aa48eab)) (q (w 0x15b62b6868e8ebb 0x12723cac7eb0fad 0x289c49d47a38886 0x179a202c4050716) (w 0x1f4e22185830c86 0x1ffc40088210809 0x101618d89390d16 0x295a3ebc4430bd9))) (q (q (w 0x11845a047e98062 0x203e0528b688fff 0x74a0eac02f03a9 0xbc0eb41d3805e) (w 0xfb601883ec83af 0xfaa1f3c03107cd 0xbc0ec43eb8062 0x41601f810483b3)) (q (w 0x40a0f9c04103e5 0xfc0804103807e 0x264e02189928203 0x86a0cec0a50339) (w 0xf4026421b8476 0x12e01e804a809b 0x3aa153c0a7054d 0xb407440eb805a)))))) (q (q (q (q (q (w 0x12d605484b481d3 0x12e2259c0a90965 0xf402744b98152 0xfa601883e8809f) (w 0x12da1fec04307f9 0xc452744b78152 0x11ae054846a944f 0x122527c24f1709)) (q (w 0x28425640498046 0x11e0118046895b 0xf7a4cdc5871335 0xec1fa43df8052) (w 0x79601c81e487eb 0x3fa0f1c03903c5 0x9c0e540ff806e 0xa4e04f82928397))) (q (q (w 0x65a06ac02501a9 0x27c14b4197813a 0x26662c18998852f 0x268214ac09f0529) (w 0x161c52949a18086 0x1b1636686c494a7 0x2be252bc2c316ad 0x180454b4ad7899e)) (q (w 0x1b6e36d800a952f 0x16a005c6dd0015 0x1bd402d46dd8dee 0x16e37d805a8deb) (w 0x20a37bc7030105 0x1c2405e40838e0a 0x6a639581a8817b 0x19fa1e3c77f078d)))) (q (q (q (w 0x1fcc33f46fb8fea 0x19fe3fb867e8e07 0x1eaa0d4c7eb0351 0x1f0c3da47058f86) (w 0xf1e3e183c68e13 0x1dba38ec77d0e39 0x1df405e472b8efa 0x1dbe40e87ae817b)) (q (w 0x1ec23b5c8110ed5 0x20443f8477d9022 0x1c0e40087028eff 0x1d0a397c8090e5d) (w 0x20243ba47439012 0x1c36405870c8eeb 0x1e6a3a2c80b0e89 0x1fe4377479b9016))) (q (q (w 0x1c3e3fc870e8ddf 0x1cb2388c7f90e21 0x1fe436d472d8ff2 0x1b763ee86dc8db7) (w 0x20a37bc7dd0ded 0x1dec00540838f6e 0x16e3bd805a8017 0x7a01fc03f003d)) (q (w 0x20a400f408f811e 0xce019801e8ef7 0x7a01ec03d003d 0x10c00f40418082) (w 0x22e045801e8087 0x7a046c08d003d 0x21ac00f47ab90d2 0x1ec6445801e8f5f))))) (q (q (q (q (w 0x7a3dac87f003d 0x21bc00f47b790e6 0x1f7643b801e8f87 0x7a3f5c883003d) (w 0x226c00f47f1911e 0x1fd644b801e8fe7 0x7a3fbc87b003d 0x224c00f47f9910e)) (q (w 0x4e0098096803f 0x25a00ac015012d 0x20b404b4017802e 0x12601a8048812f) (w 0x122023c035008d 0x26c02340498136 0x136015804c808f 0x13a025c02b0095))) (q (q (w 0xbc527404f8056 0x1dee010877a9003 0xf2019c82b0065 0x20c43d5402b8056) (w 0x1eae41987ae807b 0x1ec204bc833012d 0x211c3da47af90a6 0x1ed641d87b68f63)) (q (w 0x1f723dbc8370f85 0x212c3f547c3907e 0x1fae42b87f08fbb 0x1fd23f8c8630fe5) (w 0x210c3fb47f390be 0x1fde42787f88feb 0x247200fc85b003d 0x94c2f747f98a52)))) (q (q (q (w 0x11141ea48098bce 0x20463fc86a09017 0x1ba40ec3e709ad 0x20a628685371012) (w 0x185a416c1c71349 0xbc2429c5e71012 0x1042d7486989ca 0x1ac09f486b8086)) (q (w 0x21ce50b86a290df 0x21de1aa8601105a 0x169c2d784150b85 0xf2c1f1885290f7) (w 0x220e29487ae90ff 0x95c443c24d0bd1 0x14a447f488b854e 0x20a2447c6a306aa))) (q (q (w 0x1a1a414c6eb0a6a 0x135a449c2bf0996 0x135a44bc4dd02c6 0x1a8244dc8970a72) (w 0x243a408c811111e 0xb2a447c8d901ee 0x1d8a527c00d001e 0x6fc10c82f10352)) (q (w 0x6a6159857b03ba 0x1692027c0a3009d 0x62c08247638b0a 0x2be60c58100820b) (w 0x2d0626485890d0d 0x2d0e33186650bcd 0x2d5e047808b0ac9 0x157e2b180930abd))))))) (q (q (q (q (q (q (w 0x162c2b1c2bd0d0d 0x2dc61bb86b296d3 0x2dde30085f91289 0x1fac5c2c57b0b1d) (w 0x2e9e5c289489743 0x24425d4c187027d 0x2eae5b88913154a 0x2e9c5d6c5f91291)) (q (w 0x2ebe294893c974f 0x15825d8c48d096d 0xf525d9c08b011e 0x16925dac4970926) (w 0x20241184bb78b66 0x2542498bb98bde 0x2ef637885e69777 0x2efe11786f10bd1))) (q (q (w 0x6e25e0c1ed0b5d 0x6725e1c283050e 0x14a44a14bc58302 0x2f260228206978f) (w 0x24425e5c1870281 0x3dc2784bcd8bf2 0x12a42528978979f 0x2f4e117861297a3)) (q (w 0x17aa5eac5291281 0xacc17642218442 0x152429f894297af 0x2f6e25e84ec97b3) (w 0x1e325eec53f11fd 0x11f45efc3f50016 0x1b74394447d8076 0x207a5f1c19717c3)))) (q (q (q (w 0x2f9e5b88be58efe 0x5b405981430251 0x2e262bd8b8897d3 0x5c00980150f5d) (w 0x2742ba48bb9176 0x16dc34e4beb8142 0x10325f7c4f317db 0x1c3c37a4bf18956)) (q (w 0x25d64ba829497e7 0x2fd61bd837912f1 0xff25fbc28f0cbd 0xddc1774bf98932) (w 0x2ff618488f697f7 0x8541974bff96e2 0x15ba10ac76d0f66 0x24aa600c8050f82))) (q (q (w 0x792601c9450956 0x301610382050342 0x301e1a881c305a5 0x15ba604c191076d) (w 0x149e2938c0b894e 0x1962606c2a30ce5 0x2dc2607c4ab0c36 0x14124e2c68d138a)) (q (w 0x1b6a194c5d90652 0x271c16b44c5898a 0x301e1568c069823 0x1692609c61b12c5) (w 0x124c3ff4c158c5e 0x30660e38594982f 0x2c0a60dc7fd13f6 0x15ca4c3c1c7130e))))) (q (q (q (q (w 0x12a432c4c1d832e 0x11420746038c06 0x3086057812a983f 0x51616a81450661) (w 0x308e00b80130081 0x30962c582250bd1 0x196c32c828f17a1 0x2fac5f18570984f)) (q (w 0xc7418488d09853 0x30b6383856e9857 0x25e21e0c3c10efd 0x9cc0ff4c2f84de) (w 0x7940ff4c3184d2 0x30d62bd89469867 0x30de04d809f040d 0x8c254fc7ef153d))) (q (q (w 0x28845254c398362 0x98e2bf82629443 0x2572525c48509d1 0x186c481479b8f36) (w 0x15ec4804c3b9202 0x30b62a68c2c987b 0x204c61fc7531059 0x2032621caf11883)) (q (w 0x31165788a2f945e 0x301c11f89b50ea1 0xcbc61f876c936b 0x9be156835504de) (w 0x15c2623cc3f1041 0x15d2624c17d02de 0x1534625c707032e 0x1c8c38f86f70e4a)))) (q (q (q (w 0x2572392c8210f7a 0x20843de87271896 0x313630589769897 0x1b7405787230255) (w 0x313e1568c0705aa 0xa5400381c71865 0x257439186210256 0x25dc36e87310e96)) (q (w 0x130405984ec9867 0xccc4ea812b18a3 0x25dc603823f0ea2 0xdec15687251896) (w 0x1c962a4876d06f2 0x2c0c60381bd12dd 0x2e9427e872498a7 0x2bc429883550d46))) (q (q (w 0xdc5aa88948e4b 0x272c42e4b558076 0xab42a48b550e4a 0x87437986ae8e4b) (w 0xccc4ae87470a9a 0x313c0de89770df2 0xab41aa8b03180e 0x14c45d2837906f6)) (q (w 0x272e410876d15e2 0x8fc199812114a9 0x14f42a6895d12ee 0xde41bd82ad06aa) (w 0x84c619833296ab 0x13f415685830bd2 0x17c41bc837706f6 0x208435786190eda)))))) (q (q (q (q (q (w 0x1abc37989470c16 0xdec347893916aa 0x14c42928ba506f2 0x1db41aa86a315e2) (w 0x201c3ab86e51042 0x272e27e89cb0eb6 0x1d1c35785cb0439 0x45437c83330ad2)) (q (w 0x28044fb8c07189e 0x225434787fd100a 0x272c01b8005006a 0xde41bd84fd055a) (w 0x14c41aa86a3174a 0x1c94410876d15e2 0x1d644fb81129397 0x9401189b7135a))) (q (q (w 0x1c9615687251396 0x272e1aa89871189 0x2d5605880ad09d9 0x30fc3924c3381aa) (w 0x29a2392cc411396 0xccc3a1821d0b96 0x301c62781bd14de 0xdec15689ad1606)) (q (w 0x2e94410876d06f2 0x2bc429883550d46 0x2e9462649cb9026 0x2bc429883550d46) (w 0x15246258a2b189b 0x204c5d2837906f6 0x28ac18e886c9457 0xdec626895c9457)))) (q (q (q (w 0x69c1994c4b86f2 0x12fc09581fd0db6 0x13c427480f1021a 0x1c7c3a78295038e) (w 0xab453786f90dea 0xde41bd83550c16 0x1c1c24286210aea 0x14c45d284fd1896)) (q (w 0x27541aa86a315e2 0x26dc08941fd8d5e 0x7f24dbc0250046 0x13c20fec9b70a92) (w 0xdc01a81150ad2 0x27dc51581fd0076 0x1d443ac86e513aa 0x208457889cb0eae))) (q (q (w 0x13f43b687bd1026 0x17362e6821c83fb 0x272e2988be30ae9 0x28ae2a68c2d0e0e) (w 0x22a20fecc3f03f9 0x1c941bb81fd0612 0x65c250857483fb 0xb6261fc72712ba)) (q (w 0x33c26d41c38386 0x2572625c1c705b2 0x924515c9771456 0x2e943518b030a62) (w 0x28044e187c115e2 0x1ff43fd880513ba 0x20e445083550d1e 0x70410e4c4d90e2))))) (q (q (q (q (w 0x1d0c379812b0666 0x1b7453786af0e46 0x14c412480d10a92 0x2e943518b0305aa) (w 0x28043b589c315e2 0x1a3c3fe87fb13ba 0xdec1568355189a 0x21c441c88a106f2)) (q (w 0x13a405b80fe989b 0x13f462640ff89e2 0x302e2988c0a98ab 0x239462a830911e5) (w 0x3520fec37703fa 0xab44da4bf397e6 0x1dac6278330936b 0x1ac4410881f0ea6))) (q (q (w 0x26d44bb895d04de 0xd5457886a30a62 0x9be2a6854f055a 0x2e765d28a171739) (w 0x512623cc471425 0x204c40687530ed2 0x1142564145974a 0x210262ac575022a)) (q (w 0x17d462a4c579392 0x5cc0b580d5043a 0x1c3c3a3807d00fe 0x5120b5cc4f0f3e) (w 0x5aa0a2c2ad06aa 0x2fac4bb86f50df2 0xcc419781bd015e 0x1f044d68b0305aa)))) (q (q (q (w 0x209459787530ed6 0x15243598821103e 0x2bc43518531136a 0x5ae0a282ad06aa) (w 0x30ba3cfc0150fe5 0x2c0c19786b10492 0x1fec500876b1386 0x8724dac2ad0ffa)) (q (w 0x1c8c0958a8d00fa 0x14c437c86dd0e8e 0xcbc11e81a3015e 0x2c0c16a8af10662) (w 0x207c3a989dd0ed6 0x5142a486b31042 0x20e445082ad06aa 0x315600a87b4985f))) (q (q (w 0x13f40fe8c47185d 0x261e1aa898683fb 0x17342e783c70cfd 0x313a1e3c26d043a) (w 0x159c27445cf82ea 0x1db459387a70812 0xfc41e385cf0666 0x3440228c53097e)) (q (w 0x13cc1eb88e11262 0x1d1c26d84df09ee 0xb540de86f9019e 0x21841568b03180e) (w 0xf1e29288c91132 0x25741f984a1080d 0xc2c48b837506e6 0x135c1eb8bed1262))))))))) (q (q (q (q (q (q (q (q (w 0x1026464889909ee 0xf5c49880451441 0x136c26b8bed019e 0x5bc08a467f8a4a) (w 0xfcc2064a2182f2 0x30be4ae8b038942 0x30bc13882670409 0x13cc49880451442)) (q (w 0x25dc20488e10cfe 0x24ec464889910c2 0x28fc4fb860b0a4a 0xf1c3ab87590dca) (w 0x2bc45d286a30a62 0x261c4a784fd06aa 0x310449d88f5098e 0x4aa1e3c1fd11ea))) (q (q (w 0x3082059c1730166 0x11408a81130326 0x238433f84f31262 0x2cc17789170616) (w 0x8fc29886dd0e46 0xcc41978af10d46 0x25ac3b489f71032 0x1d443ac875b147e)) (q (w 0x261c4a7882d0eae 0xab41aa83c7028a 0x23d4464886109fa 0x5ce0fe893b098e) (w 0x1e7402d88650015 0x14a4621400b8866 0x2bc451986b283fb 0x25021e3c5290a86)))) (q (q (q (w 0x130c2804409930e 0x25744bb86d7089a 0x19fe2a18c2d0ade 0x243a0fec1fd0811) (w 0x206457885290612 0xddc0fe882d0eb6 0x206413786b283fb 0x20b43a8875b1386)) (q (w 0xf1c42888891172 0x7f60b981fd028a 0x23342b8810917b5 0xb5434788f30616) (w 0x1d4c3d389f30f82 0xddc409881711ca 0x14a42a183c715e2 0xab41aa81fd11da))) (q (q (w 0x2f1c621410982e6 0x4260b9810911ea 0x4c00b80150f85 0x182c3514173914e) (w 0x25dc137c35703fb 0x20f41bc830b92ba 0x25e2204c8a510ea 0x15bc616835708ae)) (q (w 0xde41bd86a50d42 0x37c0b348658d66 0x1bc422281310116 0x295c11885e91332) (w 0xa8c0b984f101da 0x229c41f83b7053e 0x295c11840df8b06 0x29542b280910316))))) (q (q (q (q (w 0x17a4128836f02b2 0x37c1a786a30be2 0x64448089030b06 0x281424286250c42) (w 0x1864359837108ea 0x14c418589070d5e 0xdec1bc88650a4a 0x2dc43598b2311ee)) (q (w 0x27744ea87c10a92 0x1ff43fd880513e6 0x229443a883d0d1e 0x2414190890711fa) (w 0x1a2c48240df8212 0xdbe41089f30617 0x2ffa06fc10901be 0xacc5fd4bdb8a92))) (q (q (w 0x1c1c242840c97f7 0x241c5ed80de9843 0x115c5f04bdb8212 0x30be2b8856f032e) (w 0x2ff262cc31d119d 0xacc4c14bfd86ee 0x31645fe830911ee 0xdec1bc895c98b3)) (q (w 0x1a8c11f832e98b7 0x2b1462c423f86ae 0x37c5ed8c599042 0x219206fc109120e) (w 0x1a941ac868d1412 0x14a44528875107a 0x296447f8543120a 0x2f6e48289cd120a)))) (q (q (q (w 0x316447f854317fd 0x42448380df17b6 0x1ff45008aba81bf 0xab41a98a748213) (w 0xfbc20688b086a7 0x426084868c94eb 0xec01a8bf11101 0x2f6e0ab84de806b)) (q (w 0x2fc60ab80c101d1 0x30825ffc1f10b5d 0x11542b84c21808a 0x31760cb8c598aea) (w 0x148260ecbd11839 0x48c2814c5f830e 0x318e2c5868698c3 0xddc4c14c658586))) (q (q (w 0x2b240a6857498cf 0x12a45f0414d8956 0x15c42b7816d032e 0x31862958c6097c3) (w 0x31a626782c50d0d 0x311a635c9cd1271 0x14c44da47258e4a 0x1ff44ee8af10d46)) (q (w 0x153c346814506aa 0x13f462686b313de 0x51643888391142 0x514476852915bd) (w 0x316a0a2c9cd130e 0x2f5462148718dae 0x5160a288f30e4a 0xf9a392cc5f0a35)))))) (q (q (q (q (q (w 0x70a4dac3c90826 0x14820e1c2ad06a2 0x122c25a43519752 0x311e0c9897895bf) (w 0xd2626c4bd0efd 0x13c401ac7a9147e 0x2dc418489128f53 0x51406f86cf10ee)) (q (w 0x224425f8c5298bf 0x173410e877f0bea 0x313c53783330e86 0x14c41bd837917d6) (w 0x5ac35181bd01a2 0x26b416a8c0715e2 0x27743b587c1134a 0x208440f88250ea6))) (q (q (w 0xd541568b9d18be 0x13f40a280df0d9e 0x3fe1f780fe82d7 0x8722e6c3551405) (w 0xb643a1c333037a 0x15c15681490286 0x26b64ea878e8293 0x312a501cb711855)) (q (w 0x312e15688dd09ee 0x312a5e8c0a117a1 0x2bc435185250c02 0x208440f875313ba) (w 0xd54263816b1406 0x5ae0a280df0d9e 0x301c06881bd0cfd 0x270c3e082d5134a)))) (q (q (q (w 0x203440b87530ede 0x2bc41bd83791026 0x230449f8529078e 0x2e741aa889110b2) (w 0x14a4578467f855a 0x301e56d856e9407 0x19fe36788770cfd 0xc741bb83c711b1)) (q (w 0x5ac06f867f1856 0x9c16c416b828a 0x181c32d467f804a 0x15240b54c2b8522) (w 0x312e25f84e882d7 0x1d0a627c4c717b1 0x1d4c3b589a50b9e 0x1d1c3578821103e))) (q (q (w 0x181c5fa86f90c42 0x22d444289370bea 0x1a8c2988529109a 0x2e741bc835515e2) (w 0x2d922e7cc41055a 0x188449b474386aa 0x2e76299853117ea 0x15cc32981c716b5)) (q (w 0x307456480590292 0x1bdc3a287830e52 0x24dc552862118b6 0xab433f837906f6) (w 0x1da45998b9d0d5e 0xd5440987530cfe 0x20344e186af055a 0x1d0c40b87c1116a))))) (q (q (q (q (w 0x316c3868c3280b3 0x15c0e189370c42 0x204c3d3875300b2 0x22d440689c30d5e) (w 0x15e2e788850e86 0x15a02cca1705a9 0x2d9202bc6cf0a92 0xd54359881f13ba)) (q (w 0x5ac02b86cf0a92 0x207a02bc14501be 0xc244724149972e 0x5ae02b814506ee) (w 0x52650983550291 0x5ac0a486cf11e1 0x15e02b814501be 0x1bd20a2c3f11895))) (q (q (w 0x1b3c4a641498dde 0x23d44c3894f10ee 0x137a0b5c0df00ae 0x173e28e81c397e2) (w 0xf2c329c46107cd 0x81237bc4d70cff 0x169c0ed84f1021a 0x189424289010b06)) (q (w 0x1a8a3a1c619140a 0x1f841ab86290bfe 0xde41bd86df17ea 0x80c12089748e8b) (w 0x169c0ed84f1021a 0x12143a189010b06 0x16cc3a28a050c4a 0x1b9430c83790ca2)))) (q (q (q (w 0x14c43fd89d51006 0x2c8c3fe89dd10ca 0x20143e0887513e6 0x1d0e41e88a50d1a) (w 0x233c1bb830711ed 0x1d0e47d89050e86 0x1aba3a2c26f1455 0xc2c3fd89c30e86)) (q (w 0x3084204430b91c6 0x1abc4018a3f06f6 0x270c3fe89dd1816 0x1f044f98b230ff6) (w 0x302c3a2868b100a 0x27744e187c11646 0x1ff43fd880513e6 0x20f4471830b0d16))) (q (q (w 0xdec48288a510ea 0xd5c351430b86f2 0x1d0e12486a28813 0x1aca185c5490615) (w 0x1b442a4830b06de 0x37e0b5890701be 0x15bc185cadb0d41 0xbbc07b88ce86df)) (q (w 0xc2447b82b3063a 0x2ff43598821158a 0x25d630386a28e8b 0x302c5374a1786ae) (w 0x19825b2c7bd1646 0x1d1406f4b978522 0x311a06fc16b120e 0x2b2460585750a66))))))) (q (q (q (q (q (q (w 0xd6435247458956 0x18143504b9d8a66 0x2e745378bfd8a62 0x152406f4c1d942e) (w 0x13a206fc16b120e 0x99414a416b8cf2 0x31061038c338406 0x1962629c61b0d61)) (q (w 0x1c4407f4c5f8fca 0x1c460e38c3681ff 0xde4636c6230d61 0x1bee3e586fa86f3) (w 0x2a04637ca1b1549 0x2c1e0e38b0698e3 0x2c1a639c2630fdd 0x1cac40c4c759666))) (q (q (w 0x20343b785008e57 0xcbc2e586b09033 0x27c30086608b97 0x20842e54c778142) (w 0xfcc51445cb8eda 0x8f410e476d8c42 0x103c458423d8346 0x135a458c0a10136)) (q (w 0xc42704a2987ae 0x12fc36b4c79805a 0x31f631785a698f7 0x21c61f883f310e1) (w 0x31fe00a8017007d 0xb525dcc6831771 0x13ba640c0d10562 0xbc2641c4bf07e2)))) (q (q (q (w 0x2572642c2ef04e2 0x1faa0bec48302fa 0x5f2643c5850b0e 0x19620bec03b12ee) (w 0xabc3bf4c898ace 0xd6c0fe4c8b8afe 0x30562c18c1483fb 0xf7a646c6fb0b1d)) (q (w 0x19ec1694c8f889e 0x2ccc3a985911923 0x15ec37d8b069927 0x32564fd87e48df7) (w 0x1a1c06182c70085 0x19644de868c992f 0xd1c128834c9933 0x327607b88e09937))) (q (q (w 0x163a64fc547179d 0x1852650c8131666 0x2f7a651c06b00d2 0xac415783bb0906) (w 0x27543f784ef09da 0x2a9e0e48aa697bf 0x2032652c4930a41 0x180400f4ca78fde)) (q (w 0x32ae59f884e9953 0x6142914cad8d0a 0x18f4657c449012e 0x264451886c10c7e) (w 0x2646342801100ce 0x32ba185c30b1591 0x1b04320864b0c9a 0x14f42a488630d7a))))) (q (q (q (q (w 0xc2c342801100ce 0x1a542d8801f0c02 0x212c008800f001a 0x2ddc185801e995f) (w 0x3c00686410c6e 0x2a442914cb18022 0x24c2ad84910d8e 0x3465885a507fa)) (q (w 0x1a1434180630022 0x26044214a919096 0x4fc15d82c10f86 0x24c24b84910a46) (w 0x16940ed83ef07fa 0x44007800d0b4e 0x32c6342868300c6 0x17e442d862f0fd5))) (q (q (w 0x27743e086a11592 0x1864534881f104a 0x3454888631962 0x32bc4258011001e) (w 0x3400784f70f6e 0x14ec5a384f30022 0x18c03385390d0a 0x2cb2548ccad0a4a)) (q (w 0x1b244c84caf8716 0x196430c8b289323 0x12ac35088151616 0x218c4c8801f0c02) (w 0x212c548853d0a92 0x14e429d8b4709e6 0x440078067001a 0x32b4292868500c6)))) (q (q (q (w 0x2a462db83fc9323 0x109a594c6410d7d 0x1a8a211c42315be 0x21cc16a4adf9026) (w 0x15f42bf896e85ab 0x15f42bf897290e7 0x16ac31d81f2968f 0x3dc5494cad8b4a)) (q (w 0x344c887f30552 0x32aa549c011001e 0x61c1a44cb18a4a 0x71c5544cb3831a) (w 0x2ac60e38ab0996b 0x293e1c58391149d 0x2c8c65bc16f12f1 0x1ab413a8571185a))) (q (q (w 0x1494418882b0042 0x18245098a691386 0x1f0435086a50496 0x1ff440289f313ba) (w 0x344c887f30d1e 0x270c2928011001e 0x32ee34787f29973 0x44007800d1322)) (q (w 0x32fe0ca8576997b 0x32ac65e8cb90ff5 0x2a4c3db4cab8d0a 0xbdc5278843061e) (w 0x3c00686bf06e2 0x32ac43186370022 0x1a1465842f78d9a 0x2a4e11685e8949f)))))) (q (q (q (q (q (w 0x15c2655c443012d 0x1ab413a8b23196e 0x32de418882b0042 0x32e661686af0d66) (w 0x32f61be8b9b0d61 0x330e4bb8cc192ba 0xb043e18843174a 0x20c441580210576)) (q (w 0x44007800d0552 0x32e42a78c2d12d6 0x1a84352824b0c12 0x20143e087fd13ba) (w 0x293c4f987fb1386 0x210a662c2f710c6 0x257415c86b11736 0x2e7441f897717ea))) (q (q (w 0x153c662884706aa 0x92c3048c2d1972 0x25ac3e086a50d42 0x20144f989dd1386) (w 0x20ac01087fd0ff6 0xbdc43182a91062 0x26443f9868b149e 0xbde008800f001a)) (q (w 0x32a265cc5df0691 0x44007800d05ee 0x33161aa856c85ef 0x26443f98a4f14b5) (w 0xbdc008800f001a 0x264614e828a85ef 0x3dc0884a4f83d2 0x1db62ab876c998f)))) (q (q (q (w 0x3326310854d0d5d 0xa9a5a8c37b16a1 0x12f43d7427d84fa 0x149428d88829997) (w 0x3336008800f001a 0x25a667c3610689 0x12ec3434cd18c96 0x33463268cd099a7)) (q (w 0x3c006855d1995 0x333452d4ccb8022 0x190442b84490bea 0x1fcc00f801100ce) (w 0x3436086cb0d9a 0xe540498011001e 0x332e6688ccb0976 0x190400f86fb10ad))) (q (q (w 0xc443e182ab0c6e 0x215e007800d0022 0x20ee42b831b1075 0x1a94350824b185d) (w 0x27cc4ee87c11646 0x220c34787fd100a 0x4400788310042 0x15e43bf4857801a)) (q (w 0x1ff415582f70d0e 0x3c00687f30d22 0x2adc42b4c2f8022 0x30bc26387af0a7e) (w 0x1a443fd89d502d2 0x3c006883b0fe6 0x15e434348578022 0x332c42b884e985f))))) (q (q (q (q (w 0xb9a427c84319a2 0xbdc016802f0762 0x1b743b9835e90af 0x333642b883e8ee7) (w 0x2ada66ac96b05e1 0xc3c3db868f1572 0x14f4008800f001a 0x1fcc1ca8ccd0d82)) (q (w 0x44007800d1076 0x3344665884f107e 0xea435e483b9086 0x220a665c6c7109f) (w 0x1fdc575852514aa 0x1b344a887f3003e 0x1af41c583950d96 0x19403180670d8e))) (q (q (w 0x3c00680111066 0x220c2638b3e9067 0x2bc44a8c7f70a4a 0x3336008800f001a) (w 0x20ca668c0fd09d9 0x15ec4ab48339076 0x336636586be99af 0x2baa66dc83b0d7d)) (q (w 0x14544f34cdd9962 0x33343d88cdd05ee 0x1f0c34687fd13ba 0x336c366801f10ae) (w 0x4441d8cd90fe6 0x279e419800d001e 0x2f2c4418abd068d 0x277466687b113ce)))) (q (q (q (w 0x215c3e1868d0ffa 0x18c66c87f319b6 0x44419883b05ee 0x10c242bc00d001e) (w 0x15e451d49e7877a 0x854562870305da 0xacc418882b0042 0x17c4381897c842b)) (q (w 0x1fac5dd85eb0af2 0xacc29e8355042a 0x220c2498497108e 0x3c2ad87af097a) (w 0xb9a10ac00d0022 0x85441f83a5874a 0xe4c1ca8231012e 0x20cc42b83710716))) (q (q (w 0xb4007802f1076 0x19642182f700ca 0x14c4537826b0db1 0xcbc5a989ef05da) (w 0x25ac3528b9d047e 0x1fec4ee876b1386 0x1fcc1a7868f0ffa 0x34017831105ce)) (q (w 0xb4008800f0042 0xacc17b88311056 0x218c423884306ee 0x131c3fb421580ca) (w 0x44007800d1962 0x1f0c1e387af188a 0x44007800d042a 0x218c423884306ee)))))))) (q (q (q (q (q (q (q (w 0x4841a3421580ca 0x150c359850306e2 0xf1e26384de84d7 0x30b41ad86091985) (w 0x1a943508ba516a6 0x27744e1896b0f82 0x1a3c3fe87fb100a 0xaac418882b0042)) (q (w 0x20ce03288631086 0x1a3c3fd896b14ed 0xbc40ed8b869077 0x3c0068950908f) (w 0x2ae427748578022 0x3cc17749518d1e 0xd6c4ba497d86fe 0x20ce42b883292eb))) (q (q (w 0x1a8242bc0af0251 0x28ee3048c1908b2 0xdfc177817b0d65 0x2af631286d89573) (w 0x169a5c3c1f30b5d 0x186c4ce4bcb83e6 0x20fc1b082e6988b 0xbdc016802f1066)) (q (w 0x2a3c178402f842a 0x131c29c48338226 0xb403384dd18f2 0x257a016c0630062) (w 0x13b464180b103ba 0x25f41788c851606 0x2b1459387a70226 0x20c44158021165e)))) (q (q (q (w 0xc6022854901ee 0x284c534835b196d 0x20846058c2d0d4a 0x1ed401887bd1026) (w 0x212c15585250636 0x13dc3db854909e6 0x4418887c3005a 0x9aa018c00f001a)) (q (w 0x1df441086a5069e 0x220c3d287a713ba 0x12ec26384ed0f5e 0x3dc2a48031167e) (w 0x1fdc01684f70f6e 0x210c032886305ee 0x4410a802f10be 0x2ada016c00f001a))) (q (q (w 0x15f436d402f8a7e 0x155c1f984e88063 0x8b41ce834c80c7 0x19e116834c80cb) (w 0x16b2058c5b50b4d 0x9ae1f782158c32 0x1b1a421c6cd14e5 0x198c360484b8736)) (q (w 0x5c4359485f8d8e 0x156c363486382de 0x126c2f348838c8e 0x13b2547c51b14e7) (w 0x13b259fc4bd0a7e 0xabc4b94c798aa2 0x320e41580210562 0x32c61ec857d0b25))))) (q (q (q (q (w 0xf7a63cc4bd18f1 0x1aac06f4cb78f0e 0x15562aa86b29987 0x333625e853f09d1) (w 0x1ebc1fc813b012d 0xef43ee8507176e 0x4841168c831962 0xd14537862f0b06)) (q (w 0xd7442d87eb068e 0xe1434f86010bf2 0x16442c987b108b6 0x8433d867d055a) (w 0x27ec0e382f71062 0x1ed434987fd0efa 0xb418487f3060a 0xd3c008800f001a))) (q (q (w 0x1ebc09d8caa812f 0x8b42f384290a0e 0xd1431785830242 0x17e442d87eb068e) (w 0xbdc2f8869f0c02 0x3c41687b1069e 0x25ba5dbc00d0022 0x16442bf857d1476)) (q (w 0x20b43d88385176e 0x71c418882b0042 0x1df450089dd13f6 0xc143da86930ffa) (w 0x3401683090fe6 0x1faa5dbc011001e 0x99414a8b0712fe 0xf7c0228bc90406)))) (q (q (q (w 0x25dc37a874b0f0a 0x16442c9845b077e 0x3445db84bb0cf2 0x8404b82d701a6) (w 0x27ec0e382f71062 0x200c37287fd1402 0x1fcc18287b50d26 0x3c006802d0612)) (q (w 0x42c10140978022 0x16cc2d381db17be 0x1fac42d85830c5e 0x32c43ee8a8d0c02) (w 0x164c22d8a6f1906 0x34c33d867d0b22 0x1b9404b82db05a6 0x1fec4fd89dd1402))) (q (q (w 0x71c34987fd1006 0xc2418287f30f6a 0xb4418882b0042 0x860068011001e) (w 0x344f983091975 0x360168011001e 0x84006881303f9 0x3417e883e801b)) (q (w 0x1914549400d805a 0xc1c41b400f8b06 0xb5a006c02d001a 0x1ec2008c1c1055e) (w 0xaac15687f515da 0x34020803f0552 0x7140df896e8043 0x13b40b88110805b)))))) (q (q (q (q (q (w 0x120c276403f81ea 0x18bc2d4409789de 0x15242b741718b06 0xcd40d381e285b7) (w 0x120e30c886a85ef 0x16a62c186410b5d 0xeda415c2ab13a5 0x270c51c483182ba)) (q (w 0x120a41bc68b0ff6 0x56409f4483801a 0x216e2308446907f 0x1aba4b7c4f501d1) (w 0x11bc1f349d38aa2 0x1a845d28b909527 0xd225c8c9dd0efe 0x27825dbc16502b6))) (q (q (w 0x4740744bdf8d9a 0x1a1445b84df09ae 0x148458c82bb00ba 0x21404486850ac2) (w 0xf441e4801b0dd6 0x25ee006897a8dd7 0x1bc2037c00d00dd 0x3430946f1801a)) (q (w 0x21ae006886a8c27 0x102021c00d0085 0x340474041801a 0x22e006808a811f) (w 0x2ef2414c00d1051 0x345ab4bbd801a 0x2ece0068bb296af 0x2f4a046c00d0119)))) (q (q (q (w 0x345df4bd3801a 0x308e0068c22977f 0x31fa641c00d192d 0x14fc45d400d801a) (w 0x22425d84c709d2 0x312a63fc087010a 0x5840744c4b8776 0x5c00987b6992f)) (q (w 0x2be2655c89f002a 0x329452a4af98192 0x26245404ca5898e 0x9c2ca4cbb8d1a) (w 0x5c3fa4cdb8052 0x337645580150026 0x1b0266fc64d1691 0x52c4bc4ce1872a))) (q (q (w 0x302c2b785710942 0xe043ba8a6e99c7 0x2a723bac35506b6 0x7a42d34a9d8c12) (w 0x130e26184c499cb 0x1316238816500dd 0x1dfa673c7091049 0x99c6364ce98b1a)) (q (w 0xb1c16487f498db 0x14a42a1850499d7 0x13a424283f499db 0x1f82677c5490d5e) (w 0xda40374cf18dbe 0x8bc2f6436786ce 0x194e4aa865299e7 0x1b7c0df826703fd))))) (q (q (q (q (w 0xfd43c5878d0dae 0x21a633e88688f1b 0xb5a67ac5f30ba5 0x136a67bc5930cf6) (w 0x71c5364cf981ca 0x33c072817305ae 0x21c0428089023e 0x2572536c0a50146)) (q (w 0x19c436b88c30c42 0x163c2c985f1037e 0x26e417d81eb1146 0x29b444f8bcf1156) (w 0x18641b8827502f2 0x12fc07686af0d66 0x13c433c867d0982 0x28044e189d509d2))) (q (q (w 0x1a3c3fe87fb13f6 0xfbc1e483d707d6 0x20bc0308425084e 0x2a405380a30132) (w 0x257a536c54910ce 0x164c3118621037e 0x20bc33c84bf0d5e 0x229a67dc8670132)) (q (w 0x1eac2c981c71126 0x16bc4ae81ef04c6 0x20bc30c86230c42 0x1abc2c188670132) (w 0x228c1eb83e10826 0x230c55288bf0b76 0x293417d4cfd8b66 0x29362cf83f71372)))) (q (q (q (w 0x18842d781db0f19 0x20bc35786b30c32 0x22fc2c188670132 0xfac27483b9154a) (w 0x107c1eb8cfd19f6 0x3d407888ab149a 0x2a4051806101ee 0x16ec451854907fe)) (q (w 0x3d607685b31186 0xf5c3c6c1c719ed 0x2934180841f02e6 0x2a404380850112) (w 0x47c06785bb1146 0x5ca526c0a3014a 0x22445b80e50f1a 0x1e360678087010a))) (q (q (w 0x25740b980110dad 0x22dc311862101ca 0x3ec3c68c4b0d5e 0x33c52688ab01fa) (w 0x22407a889f023e 0x2640438085105e 0x152443380a50146 0x16cc46185bb1146)) (q (w 0x1ff450089fb01da 0x27544e188030dca 0x3d6536868b0ff6 0x1e2c2c981bf0dad) (w 0x188420f83f507ae 0xfbc33c84c1097e 0x3d427884ed1622 0x1ff43fd89fb13aa))))))) (q (q (q (q (q (q (w 0x16cc34588a31186 0xffc2a48a6d0b76 0x219c05480a3105e 0x1e3615d868681eb) (w 0x6fc4538871115e 0xf9c2c983cf038e 0x264417806107ae 0x27ec26b88b310ce)) (q (w 0x2cd42a486b30ffa 0x21c634587fb1386 0xf5c1f38acf12a9 0x230c30d88bf09ae) (w 0x22dc43888a30b6a 0x13b425d86790982 0x18644fd89d509e2 0x1a2c58887fd0ff6))) (q (q (w 0x3d40308b350a92 0x7ac43888a2949b 0x8540ed88691156 0x1a2c3fd8b1112d6) (w 0x12ec33c84c107de 0x15244b484ed09e2 0x85645b8a4d01ea 0xff426483c909ad)) (q (w 0x22dc35786190b4a 0x270c0448b350a92 0x21c607a868f0ff6 0x29361f384d7116d) (w 0x29b63408585166a 0x21c607a806110e2 0x29b607a806114d9 0x20bc07d82eb18e5)))) (q (q (q (w 0xac416b42eb90ce 0x228c36d81c7015a 0x16bc0b981eb1916 0xfc417588ab05fa) (w 0x13a44ae870107de 0x214417808900c6 0x28044338099010e 0x1abc13a861902f2)) (q (w 0x22cc10a89d50d66 0x152407a87fd14da 0x2b634587fb1386 0xf5c00880cf09b1) (w 0x257436b81c10b26 0xbae4338099105e 0x136445180cf1575 0x101c46183d70b6a))) (q (q (w 0x5cc175847b0c42 0x21404488ab05fa 0x9d40bc8a01010e 0x28fc45b86b30d5e) (w 0x1ff44fd88b31006 0x270c59a854901ea 0x12ec438868b0ff6 0x12fc260867d0cf2)) (q (w 0x3d610a80ad09ca 0xc640678a4102e5 0x3dc44f811f061e 0x2804056867d01ea) (w 0x214044868b0ffa 0x3b405280a3010e 0x270c4f140ad842a 0x324063868681eb))))) (q (q (q (q (w 0x3265c181f2818f 0x85625e8be513ad 0x22ec46588ab0556 0x4f41b8838b070a) (w 0xd5445783450696 0xd3c04380850112 0x8cc4c786830af2 0x17c2c38583010e)) (q (w 0xfc61e78a9285d7 0x299a23dc9fb0f49 0xf9a052c0a7014a 0x17e457944e5879e) (w 0x21c605480a70be2 0x1842c28bed1499 0x14824f1c7170d02 0xf3c1f54a41827a))) (q (q (w 0x278e36789e2949b 0x228c58381c71459 0x75c2d182eb0422 0x22fc070842502e6) (w 0x160c2c3898f0b6e 0x33c4f188c307ce 0x22dc26b84db079e 0x21402f808900c2)) (q (w 0x2a405380a3010e 0x1b8a175c7170d02 0xbae17585a38b06 0x263e45f8a8915ed) (w 0x13ea4f1c60114c1 0x2b44634a2d81ba 0x298630486a0815b 0x163c2fc8583117d)))) (q (q (q (w 0x22dc26b83d70af2 0x231c4df86810b46 0x4f41a542eb85d6 0xbae59a82ea8b47) (w 0x452536c1930ae1 0x2aa255dc0f30326 0x111428d4acf8be6 0x1d863b0868695e7)) (q (w 0x11e623c84870cb1 0x32c58c82c70f55 0x2616267898495ef 0x196a525c4871495) (w 0x2c4630386a30486 0x2c66311837d0d61 0x2b42639c4cd0d0d 0x2b4605480a70c6e))) (q (q (w 0x33ee359817909d9 0x1eaa67ec019027d 0x132c2648447133e 0x33fe0448061098e) (w 0x17c3d5813d0461 0x8bc09f4d01810e 0x21402e8d010032 0x84418a81d69a03)) (q (w 0xc5605380a300be 0x2ea4681c3430d0d 0x111428d85ef0a42 0x1c5c175805d0036) (w 0x341e2948a629a0b 0x180446185b1161d 0x342626388ba961f 0x3402685c1d90371)))))) (q (w 0x11ec60c4d0d888a 0xf5c1f78b0f179e 0x5cc45588a3113e 0xc7421384250a92) (w 0x16dc18883090636 0x28c04380850112 0x11ee45b84f30152 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,17613853160288775911932482322849480708),(6,7600842271575050961040),(7,129758144192687),(8,169328347734036),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,1080970574069645424),(16,9408713264989821378611),(21,106663500726409),(22,1541626550355567458638367574507524),(23,1540281105843150873),(24,14647160669581399343108),(25,106663500726279),(26,188579666862087),(30,106663500726289),(31,12618833999395054362644),(32,106663836401810),(33,109414427410578),(35,145140366901257),(36,145140367032329),(37,92369178460297),(38,109961364504713),(39,13423149193),(43,9371756729744878952501),(44,1715904446934171668),(45,15089778950057228369924),(49,1540300897052647497),(50,9408897926320587399322),(51,8670825501388973662362),(55,112161730035856),(65,14942214005766452543494),(69,106663500832914),(70,106664373272722),(71,113812473921682),(75,188021991923734),(82,1153061704957386897),(86,136353938546815),(88,1085498367247982758),(89,1270064574820999191),(94,130869245464505973024653331),(99,15167840403),(100,57430913249739798144680103),(106,1243008891927830546),(107,13135135742100748836977),(111,139650057699387),(116,810733705035423890),(117,954848893111279762),(122,1860056472676450383),(127,119998506065966369440251928),(128,86871620378770),(129,100065759912082),(130,122607761547410),(132,544964695325745172),(162,188022797180995),(164,9777116656828877504516),(166,1585329197550215197),(181,188023132897350),(184,1085496718383431846),(185,927840490963058740),(190,1927017100693637863179502787624964),(203,1297054836638056472),(206,88521290514584),(212,3947868974391180419094),(215,115460667646115),(225,66498779337643690846019736),(229,10773132750418941878306),(233,94569275629730),(234,98967322140834),(235,98967590576290),(236,98967590600869),(241,1324083581899038754),(242,1324087980348203042),(249,819750800968704162),(254,25501802541),(266,572011034853228594),(269,1342104578082299938),(272,8781713157803979694253),(286,1342130966160039973),(287,14020939660391073857581),(305,1769969080590188548),(309,127554489802823),(311,25501851693),(318,1080995314088116392),(329,1369121227842879528),(330,1369155862660497452),(331,1369155862660481064),(339,1080961229026328744),(362,486421748662026260),(365,193522570068048),(373,1859729),(379,6369404543030251461753800344526874),(389,508966137829752905),(393,1657386792527667248),(394,9187523476740780605585),(404,492786358603101778691407981207159686275131),(424,552187756521978178479307587730),(425,1387141124380139545),(435,918838240383246480),(439,59379936886864),(444,1720444884227678255),(466,860287046576799892),(480,1878046129221296178),(483,990912328840544404),(495,1459208065542299714),(499,112163609419970),(500,116561655931074),(501,116561924366530),(502,116561924391109),(504,130307363242181),(506,1468216364308684866),(510,113263121064130),(512,12986931216838931570757),(514,14228611241),(516,208914457518125),(529,72544109439017634902868104),(535,277332120402480537225142599686),(565,130306155331784),(572,1657386792527847503),(573,136902687727743),(574,22670015768712770910044164),(577,1017920179286458479),(598,12396716465226540220488),(600,8228103644170304241823),(601,114912791199944),(602,131955422773452),(603,131955422773448),(604,131955422757064),(609,14647124667723489001476),(610,1067474620406661264),(626,124808261599429),(659,1585318751988457545),(682,1720444882751307807),(687,17047478490),(689,124258908283043),(694,8121057340),(721,8080520683831013228691),(724,140203504746662),(741,1039908020416364322709259640882),(742,208914793062453),(743,549711876443420933127109247128),(754,71032767638504118662086810),(769,202317723713613),(776,16108069098),(777,589330491430527478378198810768),(809,8781713157804047007941),(827,8781713157805590569165),(831,13624737989),(866,140203907596463),(873,12147892248),(874,136904902910097),(875,14499438098204019703812),(876,14351918195407746891782),(877,14647012050793696116740),(878,14794631044877875544068),(879,15089787958356128956422),(880,27985281116),(881,15705251985),(882,3481897),(883,1657386792662171721),(884,3547433),(885,1004412131398279313),(887,3252489),(888,1085497818096042128),(889,63140905940658197167665842912078381060),(890,14610163604140780027908),(891,8117540287063797620936),(892,14942204997467551956996),(893,4169446090902021226537),(894,4685788276936268890137),(895,3416427),(896,14610172612439680614406),(897,231453774987314),(898,3514711),(899,210015244394575),(900,3514715),(902,3219733),(903,3252501),(904,162731278016529),(907,16711917713),(909,119860995547231),(910,3547417),(911,3186971),(912,3219739),(914,990912328639266975),(917,3121467),(918,3252517),(919,3186983),(921,3252519),(925,3449129),(926,1724940787072729136),(928,8080529691030267969683),(929,208911236177957),(930,479136349876861461947115259306474276438020),(937,3449141),(938,14351972256198548873282),(941,3547445),(942,1697926886091219038),(944,1017928977527251089),(945,130857454584003),(947,3547447),(948,3383611),(949,3416379),(950,572019280586596425),(951,3383643),(953,188185324230183448801647394820),(954,12628943902806738094766120671671091204),(955,1396207697397170198),(957,106663500726277),(958,3416411),(959,229254751731762),(961,3219781),(962,3252549),(964,3187015),(966,124258908332213),(969,508967238280904784),(970,3481963),(971,3514697),(972,3187019),(973,12212095882857438904326),(975,614080526323379183558149144696),(977,71939757236704607144108230),(979,3449175),(980,7379206587923457818631),(981,106663500726417),(983,981891382267494490),(984,873800593164091450),(986,873790697559441448),(987,873787398353469464),(992,3514721),(993,873797294629208116),(995,508967238280806460),(996,140204444573918),(997,3481957),(1000,3383659),(1001,129758144454863),(1003,8707921672962852905130),(1004,3187055),(1006,900826588974825544),(1009,1724940787072729168),(1012,14228742341),(1013,1053948976305422442),(1015,227055728476210),(1016,1144020968852832382),(1017,1116999371088609400),(1018,873798394140835894),(1019,116561252991122),(1020,119859250438202),(1023,128656686538949),(1024,12080996517),(1028,1071985919098699949),(1029,71032730817084561135534275),(1031,10805797016),(1032,1711487717651939436),(1036,14056842373115293614154),(1037,414364154624098340),(1038,66498890031626630177816770),(1044,71939757254721205549359317),(1045,544968543952085028),(1046,169328750534697),(1048,9445588753034396278933),(1049,16624574865259053319356424),(1051,69827109019703),(1053,544965794837348377),(1055,851282594758877330),(1057,140203907727543),(1059,56830784941254772807666778495619842070),(1061,1148548761762881719),(1063,140203706269887),(1065,8855509141299683492042),(1067,10404224882845128286229),(1069,981897982089142466),(1071,1148550411768807614),(1073,210015244001311),(1074,520014602124716401344517034391482388234244),(1076,1396161518982586406),(1077,1071980969148563602),(1079,923340188796805266),(1080,1153061708513812589),(1081,245135098992517561557031370756),(1083,62126366826537),(1085,74962256325243360108675238),(1087,72544330885527007770747075),(1089,1148547112294277310),(1091,8781713157805590323373),(1093,72544330885527005354639528),(1095,981884784526180375),(1097,124259109609619),(1099,972894631594852509),(1101,8043753310768959422660),(1112,180333329285137),(1117,981897980142665818),(1192,66525956980758),(1193,7969952822025031950489),(1194,1071986469458452675),(1195,66527030820914),(1196,3121509),(1197,25300926556),(1198,14462598659850004201478),(1199,1582191371073917402547305542893572),(1200,68312389428000567644946627),(1201,1720444884026351671),(1202,104466155479194),(1203,9408897944465281007823),(1204,2809977),(1205,3383607),(1206,3088695),(1207,65592084932391524614971538),(1208,1062978719374139562),(1209,14351864145614343290884),(1210,208914793013293),(1211,14499483139698522718212),(1212,1582216129875072045039775274549252),(1213,71939757254702510428618896),(1214,11437553313092523515929),(1215,15772303538),(1216,3468303168071438483481),(1217,1396149973036711961),(1218,999920078253678739),(1219,66524413337641),(1220,3088741),(1221,8191345281054270775475),(1222,8744747603266966757530),(1223,13135135742100748771426),(1224,8781505959233624285350),(1225,1076469725167599760),(1226,3121515),(1227,199018987479114),(1228,132506923385002),(1229,136902486597795),(1230,1630365194897940522),(1231,1071985917487964323),(1232,1148549309974954128),(1233,2711877),(1234,169328750534692),(1235,4685968424769788723238),(1236,3137879),(1237,2433145),(1238,2810185),(1239,169328750534661),(1240,1148550409621127334),(1241,68312057278507104712540306),(1242,128106796474565),(1243,18790686725),(1244,106664910282897),(1245,25502113852),(1246,3088753),(1247,2924665),(1248,66527030706212),(1249,3383679),(1250,572023679438250039),(1251,2924853),(1252,66524144902149),(1253,58487938591320069111708987278722465796),(1254,3137657),(1255,3407993),(1256,8670969634171383210138),(1257,210015244632155),(1258,3383639),(1259,210015244476478),(1260,140200283381914),(1261,1400642026651025416),(1262,3416445),(1263,8120926268),(1264,140754603090110),(1265,62128984391748),(1266,69827109306430),(1267,12175256455500821782597),(1268,945882304302586260768028016670),(1269,8523817022),(1270,855787295844245658),(1271,210015244378174),(1272,3448953),(1273,3449209),(1274,1153058409979510985),(1275,3514649),(1276,3088665),(1277,3416421),(1278,1607829052335882248),(1279,69827109437534),(1280,3416373),(1281,208913316667445),(1282,1720568580225490976),(1283,140754200436952),(1284,3088737),(1285,927846537807249552),(1286,69827109437502),(1287,140754602934479),(1288,1607807609510068232),(1289,25636626494),(1290,1148521271623344282),(1291,208914793062445),(1292,1540282755714572313),(1293,3137893),(1294,1387138925356941332),(1295,25502294108),(1296,1261042532360593416),(1297,11584834533905645584410),(1298,1585329197550215200),(1299,121510263562434),(1300,990910679573217349),(1301,4259921471595009711509078536024762669326188548),(1302,9150562458790488350867),(1303,25569517630),(1304,1148554810352296158),(1305,3137917),(1306,25703579740),(1307,15704367109),(1308,210015244214327),(1309,1711563576638349353),(1310,131400163336286),(1311,3481929),(1312,8117553796212875288723),(1313,1085498367248244902),(1314,1071984269831299273),(1315,140754602934455),(1316,77380661380308926490812592),(1317,188023938105423),(1318,124808798503109),(1319,1071961176664260777),(1320,1071984269831037091),(1321,132506721837219),(1322,999920078253891738),(1323,104465886896278),(1324,3121273),(1325,8121057372),(1326,66528037658716),(1327,23958749276),(1328,25502122061),(1329,25502244956),(1330,8121049180),(1331,9445881487010913714336),(1332,25636626542),(1333,25234964625),(1334,1585318752055189529),(1335,14315015698961427202052),(1336,1071980969618620585),(1337,8707921672963121340618),(1338,12101964941685715771400),(1339,1396146124410372121),(1340,8080624266071344644251),(1341,188029843685398),(1342,153826075057111709574152350216366183202820),(1343,11342585910),(1344,195720653922372),(1345,23891632196),(1346,3615985221895981555737),(1347,16711295028),(1348,128657424261157),(1349,210015244656747),(1350,25502244924),(1351,584378731273521082861757259978),(1352,1121524414145945794),(1353,130305551278274),(1354,195720251195428),(1355,62128984391716),(1356,990912328639266911),(1357,14351940706808008589316),(1358,195719647043657),(1359,486442641329111076),(1360,210563725279268),(1361,579423041849166354041907200154),(1362,1720444884228071518),(1363,1603340848152879149),(1364,66527702040612),(1365,1585329197416144969),(1366,127556637876387),(1367,1071980969417171107),(1368,544994935720812585),(1369,8892393620597372223599),(1370,1585318751249883161),(1371,1540282755110592537),(1372,14094708658021262049311),(1373,1261038134314082312),(1374,963155738054457713162245505030),(1375,9150512897751291920504),(1376,572019282465882185),(1377,130857723322570),(1378,3449143),(1379,3137847),(1380,1585329197550370889),(1381,2891897),(1382,544997683627786313),(1383,544997684500250660),(1384,1153061709051469969),(1385,72241988714110318246510746),(1386,7969930299079226622021),(1387,70730351788226115544768659),(1388,136904835211304),(1389,3121505),(1390,1950085029682249736),(1391,28186607676),(1392,209465488818270),(1393,572017633064108124),(1394,25703448636),(1395,16107315309),(1396,414364154624098345),(1397,8121098332),(1398,9408681751339450286230),(1399,14056914439506498437162),(1400,208913383776309),(1401,8670969634721743126723),(1402,14832050289),(1403,106664641650833),(1404,122609707712663),(1405,208914793455708),(1406,207264116506656),(1407,124258908299445),(1408,193132549993065123368197554182),(1409,180325209153544),(1410,1544768760739938326),(1411,1603343596931948585),(1412,1603421671117234321),(1413,3481969),(1414,1071984269830987939),(1415,16711295085),(1416,1711570176124502061),(1417,855787295843999891),(1418,140754603040990),(1419,837767947586076827),(1420,1720444884227645487),(1421,1153024870512328767),(1422,202317723713616),(1423,140203907727582),(1424,12684566620),(1425,28186492957),(1426,13909998085582491738204),(1427,3449161),(1428,140754603040958),(1429,16712081624),(1430,140204444467390),(1431,3449113),(1432,188574767890526),(1433,3449189),(1434,1810577),(1435,124258908332215),(1436,132504641216621),(1437,17114734814),(1438,140203706269883),(1439,22951976982),(1440,129206912049330),(1441,9482711950605160300746),(1442,102266795630643),(1443,1751954682080706564),(1444,140754603065519),(1445,140754603090095),(1446,1153061708514156719),(1447,38387564232380472663433271),(1448,210015244214303),(1449,210015244181535),(1450,188022796754963),(1451,1144036913919049874),(1452,11585127268431583174682),(1453,107606351922292306368299012),(1454,13134568223120315195431),(1455,14631469149),(1456,14631469139),(1457,16107864173),(1458,126951526156315762056364036),(1459,208922041262187),(1460,129206710608035),(1461,8670825501939333480611),(1462,208914793455676),(1463,8523817070),(1464,1720444882952609847),(1465,140203504943294),(1466,7010609527555859259557),(1467,16108044397),(1468,25703579708),(1469,25502253147),(1470,208921840746604),(1471,572019282465882160),(1472,579413369298807706251911594146),(1473,855787295844130979),(1474,195720318378052),(1475,71939425087204546068152482),(1476,140203773296739),(1477,1396146124410462255),(1478,51509126435983885304090856279800676356),(1479,188188649182078809048271159300),(1480,69288200023183945166093726968537284612),(1481,208914793455707),(1482,188181697009966716149051817988),(1483,13577312604387119833129),(1484,188025011920966),(1485,1396176911071592495),(1486,25501851677),(1487,130857655910566),(1488,107603031895715890569510980),(1489,208913383727133),(1490,25501802525),(1491,1603421121025130564),(1492,1004404981955256466),(1493,115461271264294843655635003),(1494,139653681234029),(1495,128657491050589),(1496,131956362322120),(1497,1004422576691495058),(1498,8338932739496235008195),(1499,995399983804268701),(1500,71939757146614470708412578),(1501,71939757254721204609564834),(1502,72846562340430664325890192),(1503,596759038692807993911825105040),(1504,1071980969417105571),(1505,8818561578617231671459),(1506,122606352302232),(1507,139652607492189),(1508,10920801280799883427865),(1509,71939646574234220149145762),(1510,128655075156022),(1511,1540282754305286169),(1512,279798931323641768027426439172),(1513,589330491430527478378198753424),(1514,136354072559709),(1515,1396149973305188390),(1516,17047437407),(1517,8117526774614708166811),(1518,119858847801396),(1519,17114734782),(1520,58488323959582045349467637315474161668),(1521,188180185373013794954013704196),(1522,210563054059570),(1523,38387010757986372278476850),(1524,1270046982970499095),(1525,23623090193),(1526,140754200232137),(1527,140754200207561),(1528,98966449619093),(1529,188180185188519328770460614660),(1530,21103076649220553042591711637287256068),(1531,13577312605486631477289),(1532,131405062922434),(1533,1396185707433091094),(1534,25502294093),(1535,1071980969417171119),(1536,207264250822736),(1537,1080992566852010065),(1538,89471357580218671389024264),(1539,209463274078288),(1540,1153025970829393953),(1541,193520355352649),(1542,9445818464107209818285),(1543,13577375657532561645641),(1544,1607814207385141268),(1545,14093884491596361588791),(1546,132506923630790),(1547,128657827389637),(1548,1603340845535633449),(1549,1697916437710413865),(1550,14316384831183379365892),(1551,12101424440460393652249),(1552,945885326617211867331729629209),(1553,7600842276523591581840),(1554,1071986469458256035),(1555,500914421684394344904658361086213282119684),(1556,7139640941020871595131666516082692),(1557,1657386792661655593),(1558,1720568580225597519),(1559,14094319715),(1560,1333126515751460900),(1561,752757008528454062782284070920),(1562,136355146301539),(1563,162730472669201),(1564,837765199746654375),(1565,8855491096657959706676),(1566,128654940856372),(1567,65139311434396155139370812214536699910),(1568,91889283267630803605291016),(1569,50581494734889),(1570,1630372891680661546),(1571,12961514535936590303646308439838212100),(1572,193520221020191),(1573,188022797148227),(1574,229254751805490),(1575,139652272644191),(1576,188022796804115),(1577,1720444884228071486),(1578,510089935508051612032952303656),(1579,100063678734341),(1580,193520355352608),(1581,118479416146543790858043398),(1582,106396097874054522259865624),(1583,1873559574775955536),(1584,12765570287405265018909),(1585,129206710583459),(1586,129206710624419),(1587,11437553315291882471449),(1588,124259512279187),(1589,25704726740),(1590,1720444884227596335),(1591,1607854893543809118),(1592,572019282264440900),(1593,124259512377522),(1594,1896077572711030825),(1595,24696987665),(1596,188025011920918),(1597,14499514659397685002244),(1598,1085496718383661222),(1599,1540348184710225990),(1600,1387141674135920659),(1601,8338874186652892749973),(1602,1396146124410445846),(1603,128658095358058),(1604,13577312605488510918749),(1605,229253677752355),(1606,486442641329258546),(1607,1459207515786485826),(1608,1387163115082653732),(1609,1896074820777844772),(1610,3023205),(1611,851279295821291666),(1612,544997684701659216),(1613,855786745484386458),(1614,1143997876691984407),(1615,1540274507968077849),(1616,209464213651524),(1617,15906717853),(1618,990912328840634522),(1619,209463542431794),(1620,1080970574069645421),(1621,927837191354384408),(1622,72846340938953988660068514),(1623,140204444467387),(1624,195717969240100),(1625,1004406083547381919),(1626,544994935116832809),(1627,1837510434241421378),(1628,71637525696216612669448346),(1629,66528037658692),(1630,14094708658021262049327),(1631,1585317651738239001),(1632,65139920441490683340036829685481603078),(1633,98967321829435),(1634,66527701721141),(1635,1261038134381191188),(1636,210015244656719),(1637,17114710238),(1638,22951977030),(1639,855786745685754026),(1640,1540282755110592543),(1641,15168061523),(1642,1860016886029533206),(1643,66527634800690),(1644,140204444598462),(1645,23891640325),(1646,927841590474686518),(1647,17181958319),(1648,140754602934431),(1649,479133192919794270537443459272923871756292),(1650,1071984269831037097),(1651,3137883),(1652,1878060973500547109),(1653,873801144262352950),(1654,1558315296166068250),(1655,115465034814386806532407362),(1656,13540261456164526620678),(1657,8707921672961711890595),(1658,13355951676603929215050),(1659,13135468926553383272468),(1660,8117540287063797440665),(1661,14094852773211955413023),(1662,837759151493054619),(1663,8781708642110328496273),(1664,8670956109625988178065),(1665,1017928977057407131),(1666,75264413979656074921795729),(1667,25502244955),(1668,7859263348183020060762),(1669,559603305986690145413538037923),(1670,8670956114573790503057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474132,get4 s2474132 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474132 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2072687c01b01d1 0x3a240ec01b0996 0x260a688c31d0622 0x18bc33a4d138556) (w 0x345605480a70b62 0x22ac20689ad179d 0x345446183090956 0xc6c45180450daa)) (q (w 0x13dc44f847b1166 0xff24d6c8b70a92 0x22ec2d284c71a0a 0x2b0429486d50c32) (w 0x1a544618b0f0616 0x21404489ad0d9e 0x11ec45982eb010e 0xbc234ac8b70a92))) (q (q (w 0x1a6c2d546d593b6 0x3dc15586d503b6 0x71c02283091156 0x1a541f7831b1146) (w 0x21c042808902e6 0x227c23d88b305d6 0x1a5618888b709ee 0x138426d84c907cd)) (q (w 0x18434a881d1a22 0x11ec45b871700ba 0x2aa2056c0ad08f7 0x11ec53546958376) (w 0x33b468688ba8e2f 0x21c04280890852 0x2e6c36c481d8242 0x2e744b182b314de)))) (q (q (q (w 0x2d4c4338099105e 0xd1440e85e6935b 0x22bc4b2862f0576 0xea417e88ab135a) (w 0x270c4b587c1185a 0x1c5c3fd8805164a 0x182c1a788bf1186 0x298c2f886010c12)) (q (w 0x277417586a10d4a 0x11143b0481d8efa 0x14a445d84c705d6 0x2140438089103a) (w 0x1e3409f4761916e 0x17bc2908d010036 0x1494175805d0ec2 0x207429488bb098e))) (q (q (w 0x22dc04280870112 0x1aba4d6c62f0ec3 0x18644e18c990ace 0x180434587610ff6) (w 0x11ec46389ad1186 0x2a245144761903a 0x11ec4638aa90b1e 0x22ec263852513f6)) (q (w 0x21c044881d0a52 0x17e42bd88b7010a 0x231c4e78761117e 0xdfc61f476188f6) (w 0x25cc0ee82ed06fa 0x2d5406a870b0e1a 0xaac41582d7029e 0xc1c45188ab038e))))) (q (q (q (q (w 0x219c04c882f0632 0x21c042876102e6 0x25ac3fe8a010112 0x51408388050f82) (w 0x1fec4ea84f51166 0x152423d88c70e2e 0x3302056c8b7015a 0x22ac385c2ab12fa)) (q (w 0x1a84298830512ee 0x2e944338099105e 0x219c04c870a8e1b 0x1c34304897714fe) (w 0x25ac4e18099105e 0x27740fe8ba50ff6 0x2b444f87170ffa 0x21c042876102e6))) (q (q (w 0x2f3c1c0470b8112 0x14c424286f90ef2 0x15344f78c2d0d5e 0x7f4385807f0102) (w 0x277404c882f174a 0x1fec4ea89c30ffa 0x227c38b88050f82 0x2143b08173015a)) (q (w 0x29fa040c089010e 0xbda385c54d16e2 0x1c0439087330166 0x2f5c2a18b9b12ba) (w 0xddc5b8896305de 0x219c04c83051156 0xab40fa896b0ed6 0x1d840b9835316a2)))) (q (q (q (w 0x28040448087010a 0x1c2c056889f0ffa 0x1c5c3fd89c30102 0x1dfc06880308103) (w 0x71c500886705ae 0x228c51d86f51916 0x7f45d289fb0102 0x227c38b87fd13ba)) (q (w 0x2143b08173015a 0x20bc04c8089010e 0x230c59c88b28063 0x32d436d86011962) (w 0x1bd4018867b0562 0x2e940fe8a3b1916 0x27ec4338099105e 0x231c38b87fd13ba))) (q (q (w 0x20445181c708f6 0x21c042876102e6 0x30cc5e440318112 0x1d3c1ef8601008a) (w 0x34c02d86f90f0e 0xb5c125845b077e 0x19f465a89c105a6 0x228c0e380310cf2)) (q (w 0x20bc056889f0102 0x5cc23d88c70132 0x22404380850ec2 0x200c37287fd1402) (w 0x18dc52140318e2e 0x2b62bd8ace8103 0x16bc29e83ef179d 0x1a72059c6410d8e)))))) (q (q (q (q (q (w 0x232c27985b70d96 0x31fc26b42f78062 0x32ec1eb841f07de 0x2a405188bf01ae) (w 0x27543fe89fb166a 0x275405986930ff6 0xbdc46386930ff6 0x20446182ef06e2)) (q (w 0x2ce17580311196 0x22da17bc77f0f49 0x109a059c1db0166 0x27ec4c7858f07ae) (w 0x22fc27785f30f4a 0x169c2d5864107de 0x230c05480a30b6e 0xbac01888cb0102))) (q (q (w 0x35c56a8cba86a7 0x35e2d78641117e 0x1fec4fd89d514f6 0xd4c46386930ffa) (w 0x28c059867b0cfa 0x76c04088c30152 0x2ce01888cb05d6 0x2f3c22484bb1531)) (q (w 0xfbc1fb8a7b1176 0x169c2d58b3f0c82 0x201c34788c70b6e 0x2cc3b287670e0a) (w 0x214044806101ee 0x232c0ed8b35010e 0x29ea059c2eb0062 0xbac1fb89b919a6)))) (q (q (q (w 0x2a405180d686a7 0xc446580811186 0xe4417d40d785d6 0xfdc1a989b901da) (w 0x1fec4fd89d501ae 0xc24463868f0ffa 0x22ac06bc0311196 0x228a059c1db0166)) (q (w 0x2c4c0804353860a 0x232c1c882fb010a 0x2b9c2c8441f8062 0xd3c1d88c9113c2) (w 0x280441688af083e 0x5cc0e3810713f6 0xc4465839105fa 0x224043808503b6))) (q (q (w 0x16ba20fc9cf06a6 0x137c3e58b090792 0x20b445b875709b6 0xb140b988af01d2) (w 0x1a1415c89b90582 0x1740448353083e 0x41c1758087010a 0x76c59a80311196)) (q (w 0xd4c18488c686a7 0x22ec06783c686a7 0xf5c07b8b3f0226 0x2c9c3d38c1f116e) (w 0x21c0428089165e 0xff220fc0450956 0x16e42d58315003a 0x107c34788a3118e))))) (q (q (q (q (w 0x17cc32c87e713e6 0x190446188bf0956 0xbac04486190c6e 0x2cc45981db166a) (w 0xc446583531156 0x11456c88c6862b 0x2c9c4f9840d0d1e 0xc542d783ef0b4e)) (q (w 0x22cc25581db05d6 0x2d74330441f8166 0x27ec45f857b0be6 0x12ac022840d0f22) (w 0x1bac5a0445b9186 0x1b2c45b86bd07fa 0x76c17585af0112 0x228c22d80311196))) (q (q (w 0x16bc1f785a70b72 0x22cc0ed82eb062a 0x230c20f87e70166 0x11ee678862c88b7) (w 0x3cc086857508f2 0x25da277c8670132 0xe2c3ed88af0812 0x11e40a886c70c5a)) (q (w 0x15d42bb81110a7a 0x27dc4098099105e 0x13bc20383dd100a 0x10342e28c9904e6) (w 0xfbc3478803147e 0xbac46583150b5e 0x1f9c22d88c703b6 0x230c255841f0f7a)))) (q (q (q (w 0x2cc45983531156 0x26423d41118062 0x6842c8440990ce 0x327c204447b8afe) (w 0x326413981110326 0x231c34787fb13aa 0xfbc1a988ab08b6 0x76c17583150b5e)) (q (w 0x2cc45988c30956 0xff2088c0310b8a 0x1c2e2f386eb87a2 0x16bc04481110be2) (w 0x2cc0ed82eb062a 0x1c363a482928223 0x90413981e30e5e 0x2b464c866108f6))) (q (q (w 0x27ec08888bf0be6 0x170c34781f50ffa 0x107c3f3845b118e 0x2cc45988c30956) (w 0x76c17583150b4e 0x2f3c2b581148223 0xccc1c1427381ee 0xbbc121823b015e)) (q (w 0x3bc15b8bc90226 0x25dc36b8779038a 0x64c0ca895d0106 0xc44338099105e) (w 0x1b943fe876b008a 0x27dc3fd896b1006 0x257a057c691100a 0x26441780f301de))))))) (q (q (q (q (q (q (w 0x2bc08a40ef90ce 0x128425383d901de 0x28fc4fb840d0816 0x1143488803100a) (w 0x228c46381dd03be 0xfbc08885b50b62 0xbac18a85af0b4e 0x22ac05988b303b6)) (q (w 0x1b2456840af86a6 0x3be4bf8a888167 0x27544fb82730819 0x200c3fd8805147e) (w 0x3ce1f780450d22 0x31fc0e38aff114d 0x1fec37289d50406 0x44617586911006))) (q (q (w 0x3be59a80ef09ad 0x22ac1f78111116d 0x3ce02280af01e6 0x22fc088c3911651) (w 0x8ee01888cb0af6 0x132c2648bb30d79 0x229c15c80ef098e 0x163c0e383d7116e)) (q (w 0x17c40f7823b0b22 0x19d42da88a30ce6 0x2a401888cb0c6e 0x158435e423b814e) (w 0x21404480ef098e 0x80c45b80311196 0x1a441f388030dca 0x8ec0f9801d0366)))) (q (q (q (w 0x11407985af137e 0x18433a85b51146 0xbac05480a7010e 0x231c31b83ff015e) (w 0x3be01888cb0166 0x3ba079cc7f12fd 0x3be01888cb0d9a 0x298c12085331729)) (q (w 0x26604c882f015a 0xf7404c870b117d 0xfbc2068407008a 0x198430c82690b4a) (w 0x27745858a3f0cb2 0x22434987fd1006 0x185c25583ff05d6 0x230c300805f00c2))) (q (q (w 0xaa4079423b81de 0x12ac277840305e2 0x2aec20440f38b8a 0x22da139c40d090a) (w 0xbc433d858f01e6 0x27dc3e0827309de 0x27ec51f896b13aa 0x1ff440187fb100a)) (q (w 0x12ac05780310d1e 0x171407788c30c02 0x2c2c64c866104d2 0xc14455868f1006) (w 0x170c46186010956 0x1a241ff80ef0476 0x2c2c04c866081e7 0x200c1ee861f13ba))))) (q (q (q (q (w 0x1a3c65d8c990ffa 0x7d446186010956 0xffc077823b0b86 0x26607988bf0d12) (w 0x3ce3a8896b17ad 0x22bc079882d150d 0x22ac05783710716 0x228c01888cb0612)) (q (w 0x3ce04c88c70636 0x5cc0e38a11160d 0x22459488bf0622 0x232c3658087010a) (w 0x3cc18d88a30062 0x2bc18d88a3008a 0x26446380ef1186 0x3be37184d68133))) (q (q (w 0x131c2908af70d0d 0x15ec4f185291176 0x21404488bf0ffe 0x230c59a82eb010e) (w 0x109c1f083d70166 0x16dc27980a90146 0xc446580991166 0x33fc64184da81e7)) (q (w 0x19042f485a71872 0x10941f0861701e6 0x16dc05984f3084e 0x28c043805f00c2) (w 0xc446582eb0152 0x17e04c88b3166a 0xaa44dc883b1155 0x6c404088528147)))) (q (q (q (w 0x132c22387ab0bde 0x184051897f098e 0x22cc05782eb0112 0x190402f88c70132) (w 0x7ca030c0311196 0x2e7c07485bb0572 0xfdc5a084df0b4a 0x6c00e84c907c2)) (q (w 0xbac043805d00c2 0x2644598b35020e 0x17601888cb0c82 0x22ea030c2ab05e1) (w 0xaa434384c7167e 0x1fec4b589d505e2 0x22445580f70d1e 0x2bc1758087010a))) (q (q (w 0x3ba040c05f118e 0x1eaa051c4c907c2 0x28e17580a31126 0x17c431b85b30ce1) (w 0x29c58385911186 0x15ec01888cb0152 0x28c0b989bf038e 0x35c0f781eb1146)) (q (w 0x231c02e88bf0102 0x21c042808900be 0x22dc04c88b3166a 0x22bc1a780a480bb) (w 0x2061c586be80bf 0x22da04cc6310d9a 0x21404485291a12 0x21c446140a3810e)))))) (q (q (q (q (q (w 0x29601888cb0c02 0x232c416805f0d45 0x28044ee80a50062 0x227c18c88a3139e) (w 0x21c042817300ba 0x17444f830f0112 0x8bc2f4405f918e 0x232c36688c2814b)) (q (w 0x1b4a053c05f0062 0x136445b40a980ba 0x28c43d83d7019e 0x22fc3208c1905ae) (w 0x2cd44fd8a0115d6 0x32d406487fd0af6 0x21dc15588af14d6 0xec445188ab038e))) (q (q (w 0x5cc1d48319060e 0x29c32886010152 0xbac04380850112 0x17444f80311196) (w 0x74a018c05f118e 0xc7444f405f835a 0x2ada018c03100ba 0x6cc0f9405d90d2)) (q (w 0x21e1aa86a2810b 0x284a044c35505a9 0x15ba051c4f11352 0x2f5a053c5430a52) (w 0xacc17840a986ee 0x2ce00a8c22815f 0x21aa06bc0311415 0xc40098017002a)))) (q (q (q (w 0x321a079ca4501df 0x9fc61c423b8b06 0xb561de8c8e84e7 0x2f02175c58b19e5) (w 0x126c5dd43158b0e 0xe0e1e1847c86a7 0x21fa1dec57b19e9 0x2745804403879e)) (q (w 0x15e3558056880f 0xb2204c2cd01bd 0xd743ba402d804e 0x107e5f58be08817) (w 0x109e018815700dd 0x15a22dc5fb154d 0x7d46614057859a 0x2ce01880b288fb))) (q (q (w 0x179c5bb44a7850e 0x19245a444ef8be2 0x56c236853a8da7 0x1b8e3f485230a36) (w 0x1226244845f0969 0x146c0ad84690a75 0xd1225ac4890a46 0x4c006470b8452)) (q (w 0x31409f400d8062 0x1c5e3008920818b 0x4fa390c0690a75 0x1d46291851b02b6) (w 0x1a823abc1c711cd 0x118c2244761994e 0x23e415988f68ecb 0x1eae22283fc8eeb))))) (q (q (q (q (w 0x140413a8481085d 0x270c3b786b30d5e 0x20be121865c903b 0x20ee0d5899103b1) (w 0x4a2433c429132d 0x37c47c40b98172 0xddc1598b0490e3 0x227e0c480cc90ff)) (q (w 0x215a451c63d0d79 0x215e283850102ee 0x1b1a062c1830189 0xb1c3e148a78c9a) (w 0x110411948ab8592 0xf4422348af803a 0xa0411848b38922 0x179c2f5858b116f))) (q (q (w 0x4c00b87b0917f 0x63a461c031002a 0xa0c11848c78206 0x1482465c5ed0bce) (w 0x2754677497d8a6a 0x15f43fd878b1386 0x2704345867904c6 0xa1e14381f28f17)) (q (w 0x263e34185ab0ec6 0x312258c18d0961 0x5c62a49ad82b6 0xc41b349b98062) (w 0x156c2ae8abe86cf 0x5c3cf49db8062 0x16143f9479f8062 0x15ec54a4a0b8b0e)))) (q (q (q (w 0x14dc29a806e9423 0x10c2d64a298062 0x2cc0098017002a 0xfe42d64a438062) (w 0x29ae2d98639148b 0x25ea53dc24b0ee5 0xc4037497b8062 0x264e018899280df)) (q (w 0x12a026c0310099 0xc44d0404b8062 0x1bc601886f09343 0x5a309c0310c25) (w 0xc400940178062 0x5601880148027 0x2f4a53fc0311779 0xc45df4a878062))) (q (q (w 0xc601884c49513 0x131631986350025 0x10ba54ac2230689 0x2bba217c6b113de) (w 0x2a662bd8a8d0bf2 0x1ba215c42b12f1 0x1afa553c36506c6 0xe4c00a4abb8c9a)) (q (w 0x8ae1158014957f 0x1bfc38183250ba9 0x16aa192c821103e 0x20b2567c5a717f2) (w 0x2b4658389c7938e 0x1ba56ac80904e5 0x2b6628d8135087a 0x1472573c4c714aa)))))))) (q (q (q (q (q (q (q (w 0xdac0374ad995b2 0xe5435f436d86da 0x2af63138abc95df 0x44a57bc48b07f9) (w 0x27e6022869313f2 0x1b0a580c9dd16f5 0x1bd2582c6370d9a 0x190c006472d8e5a)) (q (w 0x5c3f84b098c8a 0xe141a34b0f8026 0x2c9625385aa9627 0x2912058c6370161) (w 0x225c0744a458c96 0xd545b6489789ba 0x2ce638f8128966b 0xd54043872b0661))) (q (q (w 0x12c412882328e57 0x2d260c382c1069a 0x2c2c5d28975184d 0x2d763fe880313ba) (w 0x14825d9c6cd0d7d 0x2eee2638ca50ffe 0x1763d2875f00b9 0x2ef61db83070339)) (q (w 0x2c3a5dfc6011551 0x13345794b0f802a 0x6240c1834c95e7 0x120c30d823a9783) (w 0x119c209849c8907 0x146c26383eb07d2 0x2f8668988de97a7 0x2e9a5fccb0711d5)))) (q (q (q (w 0x31c449b4c238d66 0x2702613c93b126a 0x14f46134c338af6 0x30e6175851b184f) (w 0x24ea61fcb770b29 0x30fc3e289c314d2 0x18642ce81b90376 0xb1c28f8bd30682)) (q (w 0x7461c868105d6 0x309c1eb838b0fd2 0xe2c1eb87e905d6 0x251c629894e97a7) (w 0x1f2c4e188030d16 0x186c5604c398f8a 0x31562c38686987f 0x23c44a58ab11205))) (q (q (w 0xb1c62a4c7f928a 0x2f4e5e984c71907 0x1fec4e18a131275 0x2a2a643c9390d16) (w 0x15244a64c8b9436 0x329e2d983e8991f 0x24e2660cbd3003a 0x31ac3594cd38d16)) (q (w 0x1a2c4c48ba699db 0x6bc12f4989929e 0x10d403782c70546 0x4d41a084c70a36) (w 0x2f4c6608ca5066e 0xcde5418946835f 0xf5c1758cc18d16 0x1acc4108b3313e6))))) (q (q (q (q (w 0xe2c4c4853d06e2 0x6bc24982eb07ae 0x147a0d7cbd30b62 0xdc46434bd38ab6) (w 0xfac035813f17a6 0x24c3f48019003a 0x741f485b7035e 0x16bc0d98686990f)) (q (w 0x288e1568a2299df 0x33c64fd8b770b1d 0x3292679c41b09b5 0x641f3806b027e) (w 0x24c0d78c87003a 0x33fe0ab813e99eb 0x131c00c8ca509b6 0x321c67a841b0126))) (q (q (w 0x61428f41af835e 0x1a344a74c87831a 0x270c40186b319eb 0x1592680c7c50f96) (w 0x6409f851f157e 0xfac3f48c8700d6 0x17a255fc1af003a 0x248a682c2890502)) (q (w 0x52684c0df0d1a 0x147c09d8d0d870e 0x34440c68d0c9a23 0x2afe55f81af0fd2) (w 0x34461ce839f0029 0xf9a68ac2290371 0x34660358d1799e6 0x645dd813f19fe)))) (q (q (q (w 0x24455f84c7003a 0x346c2c58d049a37 0x27f602289fc9a37 0x34760c6818514a9) (w 0x2afc68e8d1b0029 0x286c5084d1b835e 0x2afc68e8d0c9a3f 0xfa20d7cd1b035e)) (q (w 0x19ca55fc4130792 0x119c1f64d1b88ce 0x6c4374d218832 0x1a8a691c3e907da) (w 0x133c0464d2596ee 0x33c43fe4d27899a 0x30467f4cf18d16 0x34a604a856499ff))) (q (q (w 0x146c1c98d2b8122 0x34b63f481af1a4e 0x26fc4a48a811299 0xe4c2b24d2f929e) (w 0x14f467689889a63 0x4c43783ea9a67 0x4c3fb486f802e 0x23a5e9cbd3002e)) (q (w 0x146c69ac4cd099e 0x21bc5e94d378ab6 0x2d5a5e9c7e91a6e 0x148428f84cd099e) (w 0x16dc6994d398fd2 0x21bc69a851b1a77 0xf5c5e98d391a46 0x34b43f48c8706e2)))))) (q (q (q (q (q (w 0x27cc6604bd3835e 0x34045d386b31042 0x34061c38bd29983 0x200c34585b70f3d) (w 0x1fac2fc8ba10f96 0x34dc00b801307d2 0x348e3f48c8707ae 0x1fa428d84cd194d)) (q (w 0x2a02696c3d71a66 0x13343f5801f1872 0x34b469989850a36 0x348c3f4837107ae) (w 0x348e19f86869873 0x1334696c5b707d1 0x7a69bc7e90a36 0x16e45c34d398026))) (q (q (w 0x5c1e7849b1a7b 0x30e469b83851a5a 0x1fa46438abf035e 0x345a55fcd0117a6) (w 0x131c28d84610796 0x2f4e5dd818519fe 0x119c2594c39957e 0x32ec4904d018832)) (q (w 0x4fa68bc91f1246 0xe4c00b80131a32 0x61467f8c390ab6 0x30e655f84c71776) (w 0x23e4558c5f91561 0x37c48f892311ce 0x34de1e483fc9a33 0x33144818cbb1201)))) (q (q (q (w 0x1ffc28d4d3f96ee 0x350655f84c7012a 0x146a6a1c4131a6d 0x16c46604d458cfe) (w 0xdc41eb8bd30a7a 0x24125e9cc39157e 0x248c4a3894b166a 0xbf406f8d169a8f)) (q (w 0xf5c33f85bb1a93 0x35126a5c4c70a36 0x35162638d4b0b6e 0x33026a5c75711f1) (w 0x14f41b883d70612 0x34a41d14d459a8a 0xe8c6a08d1d1a8a 0x347461c8bd31a8a))) (q (q (w 0xf2c0474bd3957e 0xf5c6604c398ffe 0x35026a2c3711a83 0xf3c3434d418a7a) (w 0x146c1c58b571a9b 0x2eec09e833f1872 0x6bc55f84c717a6 0x26be4d78844957f)) (q (w 0x2f4e48f85f51241 0xb9a6a7c9b71069 0x2cd44834d5186da 0x1caa59ac949129a) (w 0x252c48282ad0bea 0x241a395c923128e 0x11f44794c3b9876 0x3ba6a9c923129e))))) (q (q (q (q (w 0x2cd44924d558c9e 0x1fec4ee89c30d66 0x133c5204b358ffa 0x355e00984931483) (w 0x35664c28c390a35 0x356e3f989e50fe1 0x8861448221117d 0xfac340806d1195)) (q (w 0x1fa443780170a42 0x22fe03688be90df 0x146c1a9849b149a 0x321c110886f1a6a) (w 0x34c452a4d5d8fd2 0x194c20d84db19fe 0x131c04a82890442 0x6bc55f8d5d1a3a))) (q (q (w 0x19fc67f8cf29a63 0x357e263851b0a3a 0x194e32988bf07cd 0x35c45fc0430b51) (w 0x131c4b380170026 0x2afc6ae8d1d1a62 0x13944654d61835e 0x148409f806b00d2)) (q (w 0x27943cf4d638cfe 0x358c1f08b569acb 0x357468e8d61098e 0x194a6b0c1af157e) (w 0x329424d8cff19e6 0x357c6b0801b0026 0x2afc6ae8d1d098e 0x1472329cd31035e)))) (q (q (q (w 0x34c60c2808b099e 0x147c34083410bd9 0x25540464d5d8a36 0xd042904d618512) (w 0x358e2f385eb0d02 0x14f41f485b71ab5 0x358c35d849b002e 0x321c5208d5d1ac2)) (q (w 0x2afc0d783710fd2 0xe2c3294c878ca6 0x16dc506879e9ab7 0x23404783710c32) (w 0x160c2f44a0d8fe2 0x89c33f8d5b141a 0x2bcc4c28ae70a36 0x131c3298abf035e))) (q (q (w 0x194a506cc871a3a 0x160c2f64d5d870e 0x131c33f85210682 0x23c29e8d649ac3) (w 0x35841f085b70fe2 0x355c55f81af06e2 0x34743298a0d1aba 0xb9a0d7cd5b190e)) (q (w 0x61409f465386ce 0xe4c00b4a0d82b6 0x1334291818d0ab6 0x148a55fc01b141a) (w 0x289c00d8a0d099a 0x34ec0d78c878fd2 0x1fa41b883d7157e 0x6bc23683ed144e))))))) (q (q (q (q (q (q (w 0x1f2c4018cd2957f 0x252a69dc59319a7 0x1ffc2914d5b93c6 0x148a6aec093030a) (w 0x1ffc0098a0d941a 0x18f46064d619aba 0x33bc5c34d638d9a 0x273c5bb86e09acb)) (q (w 0x16ec6b24d679ab6 0x358c6b385790c96 0x35842db85250722 0xf9c20984190726) (w 0x6bc514846d07ae 0x28326b0cabf098e 0x6bc6b0801b0796 0x16ba6b0cabf098e))) (q (q (w 0x19cc6b34d638af2 0x26fc5c2427b84f6 0x4c3f58d658bf2 0x276c6b4c017002a) (w 0x1ae40c6827b1ad7 0x7a13dc55b0d76 0xf9c2de8d6d93c6 0xe4c00b8013002a)) (q (w 0x35c6808d6304f6 0x63435d855b1a86 0x11b429283d71ac2 0x16cc6b3427b835e) (w 0x16dc14282891ac6 0x26d429283d707ce 0x28326b0c1af08da 0x1ffc6b08a0d8036)))) (q (q (q (w 0x6bc55f84c7012a 0x19fc50683e69ac3 0x11b455f8a0d898e 0x35741d14d6f835e) (w 0x16fc68c82fd1ae3 0x35bc13d84c71ac2 0x35246b84d73957e 0xf5c6b78d730b76)) (q (w 0x358455f84c704f6 0x35242db8d6e9a93 0x2ccc4e18c229a93 0x2ddc3508813101a) (w 0x14f413d8d449ac3 0xbe42d74d459a92 0xe8c2db84e50d0e 0x35142b280950936))) (q (q (w 0x131c13d8d49031a 0x6bc23689b5157e 0x11b450683ec84f7 0x28a43668c0c85f3) (w 0x11b4318895507d6 0x6bc13d82f90832 0x2afe5b4808a941b 0x35163f98aeb003d)) (q (w 0x1e8c6128d498026 0x191c00a8d489adf 0xe541c985b71ade 0x11b44da8525141a) (w 0x321c1f08a290832 0x28360d7827b05f2 0x61404582c50199 0x2e7a162cc650312))))) (q (q (q (q (w 0x1f5a3d1c7a301ae 0x1f5e11280150b16 0x1f5c6a287d30025 0x14943d182891a93) (w 0x3412162c2c50b6e 0x2b8a3d1c3a30b06 0x37c49287170a92 0x309430c85bb16d2)) (q (w 0x352c3c589249adf 0x354c06f884510fa 0x2ac06682bf0b76 0x6240c28d6f0116) (w 0x131c1ff85250f46 0x16cc16285b71452 0x135451483e1141a 0xbe420c8c87098e))) (q (q (w 0x6bc23689b507ae 0xd4c00b418984f6 0x11b45138a4d003a 0x1ae435d8c0c858b) (w 0x248c6a589c085f3 0xd4c2bc82fd01be 0x16fc17c85650746 0xbe60c687d70b7a)) (q (w 0x20a400985791ad9 0x63429286bb0ab6 0x16f43e985648b7b 0xf5c1f3841905f2) (w 0xb1451487d708da 0x6242868221031a 0x5a162c27b035e 0xb144aa82f98936)))) (q (q (q (w 0x6240c6850d0442 0xe920c4c1af04f6 0x3dc4694221857e 0xb9c18080ea84f7) (w 0x240c57d8900858b 0x2f4c35043a595e2 0x37c4924419874a 0x2da415f808a8b7b)) (q (w 0x289c0d746bb8d0e 0x194e15d86528f17 0x7523d1c38b0311 0x16cc1f347d7858e) (w 0x29360d78a0d88da 0x26225e9c18d1ab9 0x3524606cd610a92 0x2934292837107ae))) (q (q (w 0x1e2c5148389070e 0x1e2e3d18189035e 0x12723d1c5bb07cd 0xe7c00b855b0c7a) (w 0xdc46994a4d873a 0x25543198016990f 0xf5c0c68c871a0a 0xf246908a4d079e)) (q (w 0x1b8c0c4878b0796 0x17b2526c78b099a 0x348c2914c87844e 0x6241b8838b1a82) (w 0x1e2c1e783cb099a 0x6bc5268a29190e 0x1e2c1e783cb0312 0xe742ad8016949b)))))) (q (q (q (q (q (w 0x251c2bd8d5a9a43 0x156c325849c9a47 0x24d2699c39d002e 0x334e66989371502) (w 0x356e5268d4987ae 0xd04291818d05f1 0x13342f68d0512aa 0x303217cc3cf0796)) (q (w 0x356c1f084b91a66 0x14941b883d7149a 0xf241e581af08da 0x1e2c26682f917a6) (w 0xaec3eb44b98312 0x12e42db83e68f17 0x148a0d7c1af08da 0x16dc1f647d7867e))) (q (q (w 0x1a1c24d87d6949b 0xe1c00b8b371a7a 0xf241e5801d0972 0xbe42668bd3079e) (w 0x30ca0c4c189035e 0x24c3ff41af838e 0x4fa17cc51b1abe 0x15746b544b98026)) (q (w 0xa7c33947d78ab6 0x1f5c31f8bb2981b 0x30ce0c483d710be 0x19fc1f3846d0a35) (w 0x24445e68b849a67 0x3576541891e9ab7 0xd645cd803712f1 0x2fec55c823f13de)))) (q (q (q (w 0xacc1bb8b5912c6 0x353c6ad8d5d047f 0x270c4b589f71162 0x20144ee876b147e) (w 0x1a2c3fe88030ff6 0x8fc48a4337866e 0x22c4345885d1246 0x1da43cb8803102a)) (q (w 0x1f343e589c312d6 0x8fe4c483370f8a 0x357219bc5b31a65 0x2e6e4fd8d5b06ee) (w 0x357634587fd1982 0x248c48a83771981 0x34626b0c9891aba 0x358417d85991126))) (q (q (w 0x2ea406280cb0b6a 0xf9c1f4806b12fa 0x35b629e83d70cfe 0x35b26b7c2fd1a31) (w 0xcdc61981890b66 0x30ce0f882fa866f 0x17e45b88a1b1709 0x286e4918947122a)) (q (w 0x35b6343859905f5 0x2be26b8c18719fd 0xc0634282fb0602 0xcdc57cc4c7194d) (w 0x1dd65a28774866f 0x3045a2cc250115 0x309628e8d5f084e 0xcdc31881891765))))) (q (q (q (q (w 0x19fc3178ac29767 0x146c6b88520994f 0xbec0d8808a9ae7 0x1ba0c1c1830272) (w 0x2d160988139168a 0x8c26bac2bf0199 0x179c2f5858b1a52 0xfac3f4806d0a36)) (q (w 0x35cc22185649aef 0x2ecc6bb8d5f09b6 0x35de19b8ca70836 0x21bc6af853d13fd) (w 0x18cc00a8b0f0fe6 0x35dc30c8635098a 0xcca19bcbb3066e 0x16cc33f44c586aa))) (q (q (w 0x2be450683370e4a 0xecc1738d3e866f 0x74c2cc828b1a2e 0xc5434386bf046a) (w 0x1f5c58b89390c9a 0x146c2908d730e4a 0xfac3f4806b00da 0x170c20983d7144e)) (q (w 0x136c2ae8cfe8767 0xe922ccc2f91776 0x1a3468b87fd13ba 0x1a1c677886b057e) (w 0xe966918d670af2 0x22c15e8d3f1a2d 0x1ffc2918b170196 0xe94326864b0fae)))) (q (q (q (w 0x348c6b385790d0e 0xecc2cc85250a6e 0x104c20d818907ae 0x35821d2c3370b86) (w 0x14f40628b171ada 0x1ac28d85210e4a 0xf5c51383eb0fd2 0x21be24a87fe8767)) (q (w 0xbe45dd8d7109b5 0x2be615e8c54941b 0x359c6a285791125 0x15ec4f14bb395f2) (w 0x2ecc06f891f1242 0xe941d98a0d0a4a 0x6241eb85c30836 0x16ec1f443a5866e))) (q (q (w 0xc5411a89908767 0xf9c32681e900da 0x156c20d83fd0fae 0xecc1eb82f90b32) (w 0x1e8e23687a29323 0x2e6c59a49919322 0x286c186868b0ffa 0x31458b8d6d1312)) (q (w 0x61c20d83e700d6 0xbe45dd8a0d0a7a 0x1e8c4c883d70766 0xbe619b8189074a) (w 0x146a1d2cb851269 0x16ba1d9c6c710de 0x334a3d1c64d03d2 0xf5c17c8991898e))))))))) (q (q (q (q (q (q (q (q (w 0x8ac46542f9866e 0x1fa403685ed0e4a 0x160c3e98a2707d6 0x352c4fd8594962f) (w 0x342406f87fd0e2e 0x22c3208b69166b 0x136c6af8c250182 0x106c58b83e507ae)) (q (w 0xbe428e83370b86 0x26fe4df859496d3 0x16a42f4827f01dd 0x1f4c594855d0d6e) (w 0x160c35d4b9b8b06 0x2e6c59a87d30aca 0x104c0c483d716d2 0x1aee17c83370b86))) (q (q (w 0x2cd457c88931a89 0x2e6c5b94b698b06 0x1aec2928b691737 0xf5c2e18413162e) (w 0x1aee17c83370312 0x1ac32281870971 0xf9c69985e712fa 0x1f4c2c18b170cfe)) (q (w 0xec412f4b178b76 0x6d615081b5039a 0x7364908af11205 0x1aee17c8b170d75) (w 0x17b2578c27f0b5d 0x147a58bc5e70506 0x2da609f822b0936 0x323c3008c8915d5)))) (q (q (q (w 0x1fec58589c30d5e 0x33b25d9c68b1006 0x248c2a4891506ee 0x147a5d9c93b1766) (w 0x2cd45d983010306 0x131c34286410b76 0x232c0d88b690c32 0x1ac03685e70bda)) (q (w 0x289c1f583e90fd2 0x1aec34084c7099e 0xcdc0c483d705f2 0x3bc18a886a8307) (w 0xcde159891485f3 0x1b0a0e5c72d0395 0x1aee3ff886f0ab6 0x1cb61db8319101d))) (q (q (w 0x349a418c1611061 0xeda59ac6851786 0x9b410e46b78d6e 0x1962136c3330662) (w 0x236a122c65f048a 0x5d40954b69956e 0x14842ad87fe9767 0x110c5394c258a3a)) (q (w 0xa6614c825e94e7 0xeda547c443151d 0x2a94490420f841e 0x33b62a4894e9913) (w 0x345e48f80571201 0x15e49080571205 0x2eae5d58c89123d 0x3aa644c5f50cb5))))) (q (q (q (q (w 0x33fa075c2e7062e 0x35cc5dd87ff0126 0x34b40c14317898e 0x131c6b984da9a7f) (w 0xf9c236869b1a8b 0x60c69f85b70cfe 0x345668a80148307 0x334a69fc57b1269)) (q (w 0xf5c2d987f705d6 0xfa40c187e91482 0x35864ee8d249abf 0xaec1a281ad01d5) (w 0x1ac6af87f706c2 0x6243f48a4107d6 0x27e2075ca270306 0x23c6b44d5f81ee))) (q (q (w 0x89c10f813b0fe6 0x1bc1a289ed0446 0xaec1eb83e506ce 0x35b615d8c549acf) (w 0x23c2b28b9b1ad1 0x35b43f98043011a 0x34cc33f872507ae 0x6240c180e11ace)) (q (w 0x3ac26384db01ce 0x236c6af88ee9acf 0x27ec6ad8a831256 0x1f3a6adc68b0ffa) (w 0x3dc2c781130e3a 0x237c022857b0bf2 0x23cc4978947122a 0x131c6b6471d9ab6)))) (q (q (q (w 0x2341198cce9ab7 0x2904036897f1ab6 0x359c20d867f07ce 0x3ac26382bb0312) (w 0x27f45d04d5b8306 0x1f743db86010956 0x315400f87b50b06 0x16dc2d885b90d0e)) (q (w 0xf5c26d8cf901c2 0x3ac2638d5b0576 0x1ede6ad869b0306 0x28a41b38b750ca5) (w 0x3ac3db846d09aa 0x3ae0c181890576 0x35523dbc22f0699 0x27f6046808f0116))) (q (q (w 0x1ed434586011835 0x2dd63f987c3003e 0x60c1eb899105d6 0x16ec2d987e9099e) (w 0x1fa626380eb07d2 0x1fcc00f8cbb0fd5 0x82e105828a9323 0x1f0c3da81af0fd5)) (q (w 0x34b43f441af8fe6 0xb1c4fe47e9898e 0x1fac63887f09837 0x7b400a4c71803e) (w 0x32ee16385871a2a 0xbe268ac08d0fad 0x34542c380150c9a 0xf5c1d9855b1a86)))))) (q (q (q (q (q (w 0x356429e8c709a5b 0x126c2d74c7187ae 0x320c6384d5b892e 0x2eec09d813d1a5a) (w 0x1fa40c181891a92 0x6be1eb81ae98e3 0x23bc48881c71055 0x31ea696c9471202)) (q (w 0x15ec646895d0982 0xaac1bf837d0bf2 0x22544628905122a 0x6ba63dcd6510ba) (w 0x3ac2da8a411906 0x60c63885b30cfe 0x104c1fe41af8fd2 0x2e6e3e981891736))) (q (q (w 0x27fa5bac98516e9 0x1fcc00f87f10906 0x3236164868698e3 0xf5c5ba853d18e2) (w 0x60c2c187e901d6 0x1fc25bac1af1736 0x179c29e87f3147a 0x16ec33f8d331482)) (q (w 0x60c2c187e916ea 0x329a5bac1af1736 0x4ec1a64b9b8b66 0xb1c117801518e3) (w 0x1f4c0078b9b16ea 0x6be0c18189035e 0x1474230813500dd 0x1b3460644618a36)))) (q (q (q (w 0xb1c3db4b758c7e 0x1fc451e85e88f6f 0x28f616483390fe6 0x2daa653c2c916ad) (w 0x145c2f24b6b858e 0x145c3db45e58d06 0x16dc33f4d5f85d6 0x340e68185ec9acf)) (q (w 0x1fa46b385210b06 0x1a1a6b3c183035e 0x1f946074d6d836e 0x2e842db89fb0fba) (w 0x1fac00f87f10bea 0x303e60b8a4107ae 0x8a40db8d5b0029 0x303c1638b83068a))) (q (q (w 0x6de60b87250b62 0xc74074869b09b5 0x1c2c00a4c0f8fee 0x6dc2ad8c0f058e) (w 0x29042908725026a 0xb1c54a41b7982e 0x6240db8d5908c2 0x6bc3f4818301d6)) (q (w 0x25645d040eb9ace 0x16c400f8d250bea 0x305c52083d70fd6 0xcec1a781af18aa) (w 0x1fa46b38c170a42 0x31520d7c18301d6 0x3ac0d78d591316 0x3ae3f481831ace))))) (q (q (q (q (w 0x1c945478b17002d 0x346c03741af899a 0x19ca0dbc21f0506 0x356a230c48d0936) (w 0x9341a282c1010a 0x97a385c01708c2 0xf3c385829b036e 0x262e0f98d5a8fd3)) (q (w 0x16ba54ac01d002e 0x2a5431d867304f2 0x1fa40378467166e 0x740ea83cf0792) (w 0x24140e08d3a8ce7 0x34b46b28c7b0af6 0x330403783e3166e 0x11d4230898904aa))) (q (q (w 0x14f41e784cd07ae 0x2a9c3394255869e 0x148409a85b50312 0x3ac26683cb0e4a) (w 0x11842338c0c88c3 0x19cc12a80170c76 0xf3c0d781350312 0xf2c26685210e4a)) (q (w 0x8ca12ac5b501d6 0x6da230c01d0e16 0xf3c1a2846104ee 0x16d412a82bb06c2) (w 0x148409a87250312 0xf2c1e781af099a 0x82c12f41b781d6 0x1f645b2420b843e)))) (q (q (q (w 0x215449582558c52 0x22c435782751506 0x27cc4fd8a3f1386 0x1a2c3fe88030ff6) (w 0x1764605875488c3 0x2ccc3e887c116ca 0x15ec60c87c50f9a 0x251c49788f30bf2)) (q (w 0x118442e88c5120a 0x5c23a8d411312 0x8e412f8213043e 0xee41eb84fd00de) (w 0x118600e81d50a7a 0x1ff44fd8a831269 0x11841f189390d1a 0x1c72339c65107ae))) (q (q (w 0x2cdc32980cf01ca 0xf5c03783ed049e 0x8ca385c3cf099a 0xd14385806d15e2) (w 0x740c486730576 0x198c09a83cf0792 0x198e2da85b30cd6 0x1334290833b1a99)) (q (w 0x14840db86630796 0xf3c0d784cd0e4a 0xa620dbc0eb0796 0x198e1b18299843e) (w 0x19ae15086d10e59 0x251c4a58c6f1709 0x170c0c4866a8ce7 0x4d41f1806f07c2))))))) (q (q (q (q (q (q (w 0xf5c61383e3154e 0x1c2e1b383448cd7 0x133429081b70cd5 0x3ac1e583cf035e) (w 0x19ae6808b74836f 0x6dc392855b002e 0x1c7607584cd0796 0xf84396c7a30b85)) (q (w 0x156c00b871d1a92 0x133439283c9036e 0x3ac1e583cf035e 0x252c2f98672836f) (w 0x71c4754673928e 0x834145471d91fa 0x27345d54755853a 0x15c3ae8d168fd3))) (q (q (w 0x35bc6ae475d9a12 0x271c48248b19312 0x286c2fc82fd170a 0x22c4491894711e6) (w 0x14f4458c5b51312 0xf3c0d789c787ae 0x286e07581b70796 0x1fa2107c6d1041d)) (q (w 0x34bc339875d05fa 0x20fc29e83d7041e 0x286c00d8ba902aa 0xf3c0d787250312) (w 0xf2c2668521036e 0x2dd400b420f81d6 0x3ac26683cb0e4a 0x1d76107855b1a02)))) (q (q (q (w 0x1fa64868a7711ad 0x1ade3aa829d0d6d 0x1adc6a483e10b85 0x1a411a8155107e) (w 0x7400d85211752 0xf2c392855b002e 0x6bc107875d099a 0x3ac1e783cb0312)) (q (w 0x17e448f41b7836e 0x13340db851a841f 0x16c40dbc0eb0796 0xd4603583508d6f) (w 0x1d765c28c1911dd 0x2ccc3ae8b851201 0xf2400e8d3c8ebb 0x1d744094a1b879e))) (q (q (w 0xf3c59b8a1a8ebb 0x133400b849b1507 0x133439281b71a52 0x5a54ac0eb0796) (w 0x156c3658af19576 0x1c940db8189152a 0x2a5607583cb099a 0x193a5b2c69b1419)) (q (w 0x30fc48c4c0d8936 0x16f406f8d1700ae 0x13345b24c0f96ee 0x204c59983a496cb) (w 0x74c162834f0d46 0x303c035806d0572 0x16dc1eb8b7707da 0x16e400e801b1436))))) (q (q (q (q (w 0x6dc6958c0d16ca 0x3ac1e583cf035e 0x1662162ca950d6e 0x2ea403583ed0d36) (w 0x9f435f43a5984a 0xe942e086cb076e 0x2ea441f806902aa 0x2a541628c250aba)) (q (w 0x6dc266801b0312 0x3ac1e583cf035e 0xc0c69e41558d6e 0x55428d41b7981e) (w 0x3ae07584cd0796 0xd341138a29144d 0x28a43fb41558a1e 0x1a0c16485ed044e))) (q (q (w 0x60c2868d5f02aa 0x2d5a0aac0eb0312 0xd3213ec08d0fae 0x9f2162c2c70446) (w 0x28a41628c9b0592 0x11b41f5850f07ae 0x3ac0c4818302aa 0x9f6357894e82ab)) (q (w 0x6040c48b43076d 0x25c4514824d04a2 0xf3c58b8a73002e 0xe960aa80eb0a1a) (w 0xe942ccc6d1076d 0x6245148251049a 0x5c2ae818112e2 0x14341e78b1714e6)))) (q (q (q (w 0x1aba1d2c15501d6 0x157429e893b18d6 0x2c5c30c8017074a 0x3ac286895514e6) (w 0x11821d2c155079e 0x11b41a4824d0b6a 0x14dc0aa83e1074a 0x143c5148c9b0576)) (q (w 0x2a9c07586510312 0xc7a230c0eb08da 0x6042da804f023e 0x135426883e108c2) (w 0x326c16081050576 0x624075850f1452 0x1f5a082c1550036 0x414230c55b0cd6))) (q (q (w 0xd22082c3a507ae 0x19ae10f85c1954e 0x2ddc4c48a5b0ce5 0x19cc3d187d68ce7) (w 0x41435bc5c30a7a 0xf3c1e4852507ae 0x3ac0aa83e1074a 0xf5c23089c6820b)) (q (w 0xf8435b83a5020a 0xf24075852507ae 0x4161d28155079e 0x11b408285b307d9) (w 0x2bec49a415581d6 0x24dc34587fd13ba 0x14940aa84619272 0x41608283a501d6)))))) (q (q (q (q (q (w 0x5562ad855d15e1 0x326a1d2c5b10209 0x6240c182c5194e 0xeda35bc0eb0a1e) (w 0x15940c086978d2e 0x25c45398251049a 0x1adc08283cf0312 0x303a4c4c0eb1452)) (q (w 0x303469e8a830606 0xf3c1f085b91312 0x142c51486b7003a 0x11b44da83a5020a) (w 0x11b45268d2b01d6 0x5521d2c10501d6 0x11b42db83e70d96 0xe940c4810501d6))) (q (q (w 0x24846218902820b 0x11b41f6415591e2 0x28f42a487f0874b 0xb1464d83490592) (w 0x142e51485ed0a26 0xb1464d82c91871 0x29743f542c58a46 0x1e7a4c4c01f0d6f)) (q (w 0x93c38549c79ad2 0x249a385c6530576 0x4143714a1b8956 0x3ac23683eb099a) (w 0x142e113850a87d7 0x1ef251ecafd0d15 0x71c2bb8a111666 0x28f44798947120a)))) (q (q (q (w 0x127c33483b70322 0xa6400b8639093a 0x740ea8aa70546 0x2e6c2d985b51a66) (w 0x28a426a870b0a4a 0x3ac23689b50312 0x131c08285230276 0x2bac647429987d6)) (q (w 0x321c334cd230ce6 0x160c2c389908ce7 0x4f414c8673079e 0x28a429283d70a46) (w 0xfac263810501d6 0xb14341850a8533 0xa641e585131936 0x6241f584c71452))) (q (q (w 0x334a14cc0eb020a 0xb161eb83ed0b66 0x8fc3fe86090dc1 0x22c417e8ced0d1a) (w 0x16d40278d19023e 0x134426a83e10cd2 0x48429283d7058a 0x31400d813f02fe)) (q (w 0x13341e5852302b6 0x9342cc404f88da 0x13c4b88b9b04a2 0x56c09f806f02fe) (w 0x6c26683cb0a46 0x11b40c482990306 0x148a027c10501d6 0x47e26680170276))))) (q (q (q (q (w 0x131c291813b138d 0xf5c56b811f144e 0xdb412f415b88da 0xa8418282cb03a2) (w 0x11841f086870b86 0x8dc291813100de 0x6c00e84cd002e 0x11b4292815b0306)) (q (w 0x192c42f88a701d6 0x2dcc363886f0b2e 0x13e0c48105009e 0x1c2c5bb875d0d41) (w 0x14940c483d71a06 0x28a426a85b90b62 0x139433f81050a46 0x11b452684c70b6e))) (q (q (w 0x6da0adc04f01d6 0x16c42dc85b70c9e 0x94412686968307 0x28a40c4818312e2) (w 0x24c272801d136a 0x6c09f817f0122 0x414291815b07ce 0x293429b84c70cfe)) (q (w 0x13c2db80eb08da 0x13c0828189165a 0xd2c1408232809f 0x1b439040eb93da) (w 0x56e21f8016820b 0x5fe36c87490529 0x13ea0c1cc9b1451 0x62626b84df01ca)))) (q (q (q (w 0x33aa0dbc35b0d49 0x1a141a641d18582 0x1334267808a846f 0x946009879e847f) (w 0x14ea14cc9dd16d9 0x148c514816508c6 0x4f44c28c9b068e 0x4d421c806e8543)) (q (w 0xb16266851d0a36 0x1ac2165ca2909bd 0xb242d1436d946a 0xcfc21f8522879f) (w 0xfb62ad88a287d7 0x295221fcd571309 0xb0458944619452 0xcba2cccaa70a17))) (q (q (w 0xb2a2d1c355055a 0x2382165c4c701ce 0x131c4a94669808a 0x1e54411467389ea) (w 0x24844b189128dc3 0x251460186588e17 0x1e7e07083c68e43 0xa6640f83250531)) (q (w 0x298c29288670a35 0x2842192c6ff13ba 0x1c745084867838e 0x17e127805e9147) (w 0x1ba127c53114c1 0x11742c748b1844e 0x202e2c4880a92a7 0x1ac4133827103fd)))))))) (q (q (q (q (q (q (w 0x4d445842719862 0xaec458c347068a 0x4c4dc499186ce 0x28404e8576938f) (w 0xb2c0738cf28aef 0x2b9a513ca29098e 0x312c1ef4a359452 0x25742568ab4947b)) (q (w 0x12b602d89770f42 0x2a1a3d0c2c90541 0x1182526c58b058e 0x4a530c13b1936) (w 0xa8616482a1113e 0x227e2c484451011 0x29ce22d895903f9 0xe14458caa71161))) (q (q (w 0x1f443e24a838582 0x146c53c851e950f 0x2a5615687ee94f3 0xd2a55ac281068d) (w 0x13d467c4ae7858e 0x6e611781b895e3 0x277435182cf1721 0x2c4e4048a3495fb)) (q (w 0x23a596c4f509ad 0x2fc426d4b65827a 0x1f564f887d49723 0x2642405c4cd1015) (w 0x289c03749918716 0xb2e03482ca944f 0x6be2c48445035d 0x230c0b989871371)))) (q (q (q (w 0x293404649b98026 0x5c5514b9b873a 0x71c4504aa38972 0x60e2878182981b) (w 0x1fda5a5c6cd1695 0x303e0098017002a 0x94242fc38b10bd 0x18fc35f4c2787da)) (q (w 0xe541c98c268c7f 0x2c4e2218b12984f 0xf1a618c2c90305 0x33fa621ca5519fe) (w 0x315652a83c7030a 0x31ae0b983551185 0x1e82637c4630a45 0xe7c04587a1899e))) (q (q (w 0x73650f81cc98f7 0x287e035847114f1 0x29e65bb852514b5 0x32a2653c2470ee5) (w 0x1a82654c013002a 0x214a660c9dd16c6 0xe443634cd38886 0x33ce221880899d7)) (q (w 0x254a67cc8ad0ee5 0x2b4490495388b2 0x3406035844899ff 0x942681c4950891) (w 0x148a684c393072a 0x291a4d6c51b135a 0x287c6694a478d96 0x345e00a8d38943f))))) (q (q (q (q (w 0x22c047808d1545 0x346e23886169a33 0x1a9a691c0571299 0x2fec4724d2993ba) (w 0x9640374d2f91ea 0x34ee2a5895c9a73 0x23f449b887711d5 0x35060af818e9a7b)) (q (w 0x2a6a3afc75f1a25 0x9740184a9b8982 0x216e1e5885a8063 0x279a455c2bb1155) (w 0x254457444f889e 0x279e3408b34915f 0x25f2544c58b1511 0x161c557497d898e))) (q (q (w 0x2cd60c68d20955f 0x2e6a262c2ad0989 0xab40444b9b8c92 0x263e00e898e8113) (w 0xc5a689c18d1a61 0x5c654431789aa 0x11f6166847c89ab 0x33ba5a4c0911691)) (q (w 0xaec0754ca98b0e 0x306e3418c1a81d7 0x33e20bfc09f02fd 0x155c07a4cef908a) (w 0x155e400883a81eb 0xa82400ccdb16b5 0x283426b42a1827a 0x28365f58ce29077)))) (q (q (q (w 0x2192256cbeb0959 0x6345a4486597d6 0x2d6e1648c1a9693 0x20ea0ebc55703ad) (w 0x17d414c4557898e 0x1bce31386f28533 0x1f7241dc02715f9 0x1f760098017002a)) (q (w 0x2bf61c986c90c7d 0x306e4708ab7122d 0x11ae33a846b0cdd 0x1b02671cadb1591) (w 0x18fa613c6cd184e 0x309c1f689db1a12 0xacc5f3463f8d9a 0x309e2c48c7297cf))) (q (q (w 0x1abc1b886191499 0x41468d4c738d66 0x348604b83f499f3 0x1624698c4450bdd) (w 0x2e6e324822d1736 0x31ec6a4c445023d 0x4ec3db80910aba 0xb2409e806498f7)) (q (w 0x6542b840659736 0x25740b785749737 0x8ca133c2670cae 0x74457646579936) (w 0x2cc00b800d19ba 0x1bc09a80ea801b 0x346c4c640eb86ce 0x344463d41d18c2e)))))) (q (q (q (q (q (w 0x13e24c6c065002a 0x34d42904aed863a 0x1643524c7b8886 0x97612e81d080b3) (w 0x14726a6c25903b1 0x318a3b2c5230eca 0x17e449a4c63858e 0x24026aec6a31aaf)) (q (w 0x2ad41a54d5f8bf2 0x28ce5198d5c956b 0x47c11984630b81 0x24c048813b0116) (w 0x223445e89789acb 0x28cc3574d6790aa 0x1ac03486169467 0x35c61c586c09adf))) (q (q (w 0x352604880931a91 0x4ec3d087b70115 0xb140464d499a92 0x35de4c28229043e) (w 0x8de6bb82370a39 0x1d026bccb790d65 0xaac5f247418592 0xf3c163808c97cb)) (q (w 0x1042d54d7b956a 0x12642d54d7d87fa 0x12442d244998b4e 0x129c2d24d7f892a) (w 0x16143fb44a78b56 0x122421047f78b0e 0x146c6ac80430056 0x6c46384d81930a)))) (q (q (q (w 0x290a6c1c5af05f2 0x169c0f681b118e2 0x31c630d893483db 0x303a6c2c9850fed) (w 0x361e1fe82f90c8a 0x52592cb2505f1 0x34e26c4ca4d0c8a 0x4d428c834508e6)) (q (w 0x193c11b8d7713ce 0x27f41f486871b06 0x7a42d5423796b6 0x5c6c34d398b72) (w 0x540218b249b17 0x1e846a4800f002e 0x2bcc526808e964b 0x146a6c6c9850c86))) (q (q (w 0x25404984cd02b6 0x363e67c87d282b7 0x10c2d585b71b0d 0xd8c5b58d918082) (w 0x4ec4c28af315b2 0x18443314ad98a3a 0xd8c69c83450f16 0xb166bb82c507a2)) (q (w 0x1a1a3c5c40503b1 0x2b646aa82c516b6 0xb1628d851d0276 0x362456cc4cd1b21) (w 0x34e616289851a92 0x261425b83fd046d 0x34e430882c5099a 0xd8c18d81d8846f))))) (q (q (q (q (w 0x279c141834506c2 0x8dc2db81ed0c9e 0x1a142668d3913fa 0x16ba0ecc985058a) (w 0x2abc2dc8aa70192 0x12546bf84350922 0x122c2d24237812a 0x2e0c5538473091e)) (q (w 0x2a2c49a42c58932 0x357440689c3126e 0x122c2d744b7869e 0x88c0378473091e) (w 0xfa425b8b83068a 0x88e3088b5b1276 0xd3c5bb875d1ab9 0x266c5c183d70622))) (q (q (w 0x16dc1fc8499058a 0x8dc28f81350446 0x36340ad89fd0c22 0x56e4c28d8503b2) (w 0x2c9400785b71b15 0x56c3d08d4919f2 0x2ccc18d88a283b3 0x1e3449a8a631026)) (q (w 0x56c29289fd099a 0x1e2a111c1d90f42 0x2f0c141834506c2 0xb1c08281ed0c9e) (w 0xd14141864e846f 0x24ec1fe84b71b06 0x7416382370b6e 0x56c3d081d90446)))) (q (q (q (w 0x88e1fd896083b3 0x1fdc69a89fd0dc6 0xb1625b893a846f 0xb141a385110d0d) (w 0x7646c78237058e 0x56e3d087f702b6 0x21ac09a8d2713a1 0x2c9431786f101de)) (q (w 0x10a0ecc7a11a92 0x147409d84a707a2 0x10c2d542378a36 0x18ec23543e98082) (w 0x129c00b83f7053e 0x133411b81051aca 0x1e842d881d907d2 0xebc46341d98d9e))) (q (w 0x4ec1a38309063a 0x7641638a53002a 0x19d20ecc7a10b62 0x23c5c186cf075a) (w 0x12642d283fb0916 0x16c43fb81d90c72 0xadc15b0f42 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,17613853160288775911932482322849480708),(6,9408767321931125080118),(7,129758144192687),(8,169328347734036),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,1080970574069645424),(16,9408713264989821378611),(21,106663500726409),(22,188186834760201105790816354310),(23,1540281105843150873),(24,15906611389),(25,106663500726279),(26,188579666862087),(30,106663500726289),(31,12618833999395054362644),(32,106663836401810),(33,109414427410578),(35,145140366901257),(36,145140367032329),(37,11275534473),(38,13423018121),(39,129758010237125),(43,8855274923878597517424),(44,414364154624098324),(45,15089778950057228369924),(46,15348114446727673856025),(47,11476992165),(48,1396146124611698710),(49,1540300897052647497),(50,1148547112294113455),(51,8670825501388973662362),(55,13691617436),(64,140754603065531),(65,14942214005766452543494),(66,819753550150434983),(67,208914457518133),(68,59377587757076),(69,106663500832914),(70,106664373272722),(71,113812473921682),(75,188021991923734),(76,140203907702971),(81,572008834420686870),(82,8781713157805590405283),(83,193522570059856),(84,1396185707433091110),(86,66528037658660),(87,1396148323769171990),(88,1148550411298611366),(89,113261375971486),(92,10404224894390134603803),(94,130869245464505973024653331),(98,102265051635863),(99,15167840403),(100,57430913249739798144680103),(106,1243008891927830546),(107,113262516822174),(111,139650057699387),(116,810733705035423890),(117,70730241040197231972810914),(119,1071980969953968286),(121,8781695138457600770206),(122,227057674887247),(127,119998506065966369440251928),(128,86871620378770),(129,100065759912082),(130,14832795821),(132,544964695325745172),(136,140754603040951),(143,67103463590368790980288686),(162,188022797180995),(164,9777116656828877504516),(166,1585329197550215197),(170,8855274923878597394524),(173,76775977023997187978674363),(181,188023132897350),(184,1085496718383431846),(185,927840490963058740),(190,1927017100693637863179502787624964),(191,33852800861986789043453958),(193,67405768890801585246396594),(196,74961518342881623808704693),(203,1297054836638056472),(206,88521290514584),(212,3947868974391180419094),(215,1062978719441445059),(218,9482689401816670871715),(219,208913383727149),(220,71032730672951778725888163),(225,66498779337643690846019736),(229,1541591888941272553707278082113540),(230,1711499812279844956),(232,8855504628902889095322),(233,94569275629730),(234,98967322140834),(235,8781505961982738923685),(241,1324083581899038754),(242,1324087980348203042),(246,4827787958159715387323821547995299),(249,819750800968704162),(254,25501802541),(261,39549320100205198233345256197312585897),(263,128655343591482),(266,572011034853228594),(269,1342104578082299938),(272,860287045637144723),(273,8338914725097725526211),(277,1058459173606678686),(285,15234908266),(286,1342130966160039973),(287,120410684539039),(290,1657386792661942317),(295,3113037),(296,1117005968963780728),(298,571692987870727545146988693267986841206788),(302,8855504628902889234586),(305,1769969080590188548),(307,65139311481448758735695417424637722630),(309,127554489802823),(310,6369414459848786694579663816376346),(311,25501851693),(312,14094645607625941917732),(313,102266125508775),(317,837753097467387927),(318,14094456522966945349726),(323,1076460377775333538),(329,1369121227842879528),(330,1369155862660497452),(331,1369155862660481064),(332,115758816687716191296962619),(336,549711573879893098299791671443),(339,1080961229026328744),(354,1144046262452650173),(357,986405429537317021),(362,178125917454405),(365,193522570068048),(373,1062978718233223331),(379,188572821504050),(380,71939425123242140522234002),(384,8228198220861722239142),(389,508966137829752905),(393,1657386792527667248),(394,130855172694179),(395,8634062631925674623125),(402,15385584477001659301995),(404,492786358603101778691407981207159686275131),(411,1116992771199557683),(424,552187756521978180129649016978),(425,8670987650768714547362),(435,112162871140533),(438,572017633064091710),(439,59379936886864),(444,1720444884227678255),(449,2767335909264548052996),(466,121510263587013),(473,631420150387336677060953809086),(478,1630365194897940554),(480,1878046129221296178),(483,990912328840544404),(487,986391685037899923),(495,1459208065542299714),(499,112163609419970),(500,1044959371384340626),(501,549711573879897606298606723251),(502,1153061708514418895),(504,130307363242181),(506,1468216364308684866),(510,113263121064130),(512,12986931216838931570757),(513,8855509141298811019459),(514,14228611241),(515,23575750731575332442406918),(516,139649251500085),(517,1541619128760588146333754964705284),(524,14020606488585172320348),(527,7139687983347417645198686195736580),(529,72544109439017634902868104),(531,112161730027669),(533,145655974592827369775372087065332959723524),(535,7748194939218750526739385363333126),(543,8117553783566612283539),(551,1486237360290619461),(557,195720250826797),(560,999919528095088794),(565,77380144857964063674138800),(572,1657386792527847503),(573,195720317820963),(574,69822948220969),(577,7158066364011812626543),(580,16107839691),(588,127558517121190),(595,1044959372189941918),(598,3925083617061781419952412678152535570640846852),(600,1004406083547447455),(601,114912791199944),(602,8855437074908613066961),(603,1080992567657996415),(604,7600896323567142273179),(609,14647124667723489001476),(610,1414162722144469018),(618,1080977171944816749),(626,124808261599429),(631,1080994767620882541),(645,103366643867802),(659,1585318751988457545),(682,1720444882751307807),(683,70730757621106484413374650),(687,17047478490),(689,124258908283043),(694,8121057340),(699,23623073809),(716,112162736890010),(721,1414164371814653994),(724,140203504746662),(734,1144016572014461054),(736,918838790138970266),(741,1039908020416364322709259640882),(742,208914793062453),(743,549711876443420933127109247128),(754,71032767728592055201939643),(769,202317723713613),(776,16108069098),(777,71939757254703061325463722),(799,1148554260596351096),(809,918837140468826260),(811,579413369261873683508621492378),(817,1062952328142102692),(820,9371630605861944369161),(821,7527127368818780119194),(825,8080633281519486935193),(827,8781713157805590569165),(831,13624737989),(842,90717830348898),(843,9187527991886756577440),(859,70729318513819818130284636),(861,77380661348776582005170366),(866,140203907596463),(873,140754603040943),(874,16624574878776999966588936),(875,14499438098204019703812),(876,14351918195407746891782),(877,14647012050793696116740),(878,14794631044877875544068),(879,15089787958356128956422),(880,3137899),(882,3481897),(883,1657386792662171721),(884,3547433),(885,113263322398919),(887,3252489),(888,132507057873052),(889,7707630119709252583934787307225092),(890,14610163604140780027908),(891,8117540287063797620936),(892,14942204997467551956996),(893,4169446090902021226537),(894,4685788276936268890137),(895,3416427),(896,14610172612439680614406),(897,231453774987314),(898,3514711),(899,210015244394575),(900,3514715),(901,115461271048122061541998702),(902,1747423596542001192),(903,3252501),(904,162731278016529),(907,131953878474810),(909,119860995547231),(910,116560313516069),(911,3186971),(912,111230030895653536008077418),(914,990912328639266975),(917,614090803668639489091309125658),(918,631424382291846665559384572079),(919,3186983),(921,3252519),(925,3449129),(926,1724940787072729136),(928,986392784549527699),(929,208911236177957),(930,479136349876861461947115259306474276438020),(936,67103463608383188885553298),(937,3449141),(938,8781699622264273977513),(939,837761893560393765),(941,3547445),(943,1873531533538009113),(944,486442642000461874),(945,130857454584003),(946,70730351788228314702299290),(947,3547447),(948,3383611),(949,3416379),(950,572019280586596425),(951,3383643),(953,188185324230183448801647394820),(954,102266796671027),(955,1396207697397170198),(957,106663500726277),(958,3416411),(959,229254751731762),(961,3219781),(962,3252549),(964,3187015),(966,124258908332213),(969,508967238280904784),(970,3481963),(971,3514697),(972,3187019),(973,12212095882857438904326),(975,8117553797861740028051),(977,1148542163082404009),(979,3449175),(980,7379206587923457818631),(981,8670956116225205797063),(983,981891382267494490),(984,873800593164091450),(986,873790697559441448),(987,1058450378587398298),(992,3514721),(993,873797294629208116),(995,508967238280806460),(996,140204444573918),(997,3481957),(1000,3383659),(1001,129758144454863),(1002,2973817),(1003,77078171639458092874580036),(1004,3187055),(1006,927851486079336520),(1009,1724940787072729168),(1012,11437936188886683631654),(1013,1053948976305422442),(1015,227055728476210),(1016,1144020968852832382),(1017,1116999371088609400),(1018,873798394140835894),(1019,15235448978),(1020,119859250438202),(1023,128656686538949),(1024,13135541006139197554724),(1028,1071985919098699949),(1029,1058466322244468931),(1031,10805797016),(1032,1711487717651939436),(1036,14056842373115293614154),(1037,414364154624098340),(1038,562167573919715774491444159240730038108166),(1044,71939757254721205549359317),(1045,544968543952085028),(1046,169328750534697),(1047,111225344864161880439496749),(1048,1153025970023932053),(1049,16624574865259053319356424),(1051,69827109019703),(1053,8458032229392571431407925252628496),(1055,851282594758877330),(1057,140203907727543),(1059,56830784941254772807666778495619842070),(1061,1148548761762881719),(1063,140203706269887),(1065,8855509141299683492042),(1067,7018411948854286449054533474811925),(1069,119860593516741),(1071,1148550411768807611),(1073,210015244001311),(1074,63478344985927295086000614549741420548),(1075,195720250826793),(1076,1396161518982586406),(1077,1071980969148563602),(1079,131407344656581),(1080,1144016572014460980),(1081,245135098992517561557031370756),(1083,62126366826537),(1085,74962256325243360108675238),(1087,1544804495136317462),(1089,1148547112294277310),(1091,8781713157805590323373),(1093,72544330885527005354639528),(1095,981884784526180375),(1097,124259109609619),(1099,65289853518029061671288978),(1101,8043753310768959422660),(1103,1071985918628880557),(1107,140202632265903),(1109,106665178718260),(1111,932356736383549611),(1112,8670956115124821647538),(1113,119860459299015),(1115,860289794953273506),(1117,981897980142665818),(1119,9408897930168072683666),(1121,927843789497942074),(1125,71335294344902343740719266),(1192,66525956980758),(1193,195719647174733),(1194,1071986469458452675),(1195,66527030820914),(1196,3121509),(1197,25300926556),(1198,14462598659850004201478),(1199,1582191371073917402547305542893572),(1201,1720444884026351671),(1202,104466155479194),(1203,9408897944465281007823),(1204,2809977),(1205,3383607),(1206,3088695),(1207,65592084932391524614971538),(1208,1062978719374139562),(1209,14351864145614343290884),(1210,208914793013293),(1211,14499483139698522718212),(1212,1582216129875072045039775274549252),(1213,8781708649255677542556),(1214,986405430141468826),(1215,15772303538),(1216,3468303168071438483481),(1217,1396149973036711961),(1218,999920078253678739),(1219,66524413337641),(1220,72544183126891644503138396),(1221,68312536988428612933058722),(1222,9408897943914652590243),(1223,8560181070142050295976),(1224,9408897943914518372533),(1225,131404995747998),(1226,3121515),(1227,199018987479114),(1228,132506923385002),(1230,1630365194897940522),(1231,1071985917487964323),(1232,140203773190302),(1233,2711877),(1234,169328750534692),(1235,4685968424769788723238),(1236,3137879),(1237,2433145),(1238,8191340772507713486999),(1239,169337273360389),(1240,1148550409621127334),(1241,68312057278507104712540306),(1242,128106796474565),(1243,18790686725),(1244,62266542709692424164458617),(1245,25502113852),(1246,3088753),(1247,66527701794852),(1248,66527030706212),(1249,3383679),(1250,572023679438250039),(1251,927837192025522216),(1252,66524144902149),(1253,58487938591320069111708987278722465796),(1254,3137657),(1255,3407993),(1257,210015244632155),(1258,3383639),(1259,210015244476478),(1260,140200283381914),(1261,9408956492909703970936),(1262,3416445),(1263,8120926268),(1264,140754603090110),(1265,62128984391748),(1266,69827109306430),(1268,945882304302586260768028016670),(1269,8523817022),(1270,855787295844245658),(1271,210015244378174),(1272,3448953),(1273,3449209),(1274,1153058409979510985),(1275,3514649),(1276,4464440851152175808532),(1277,3416421),(1278,76775645036650903817699474),(1279,69827109437534),(1280,3416373),(1281,208913316667445),(1282,1720568580225490976),(1283,140754200436952),(1284,3088737),(1285,136354676752504),(1286,58487938588842074040215266024526757892),(1287,140754602934479),(1288,23891632164),(1289,25636626494),(1290,1148521271623344282),(1291,208914793062445),(1292,1540282755714572313),(1293,116561655242833),(1294,1387138925356941332),(1295,326710621584488502368468679596648783364254),(1296,1261042532360593416),(1297,1414164371814653978),(1298,1585329197550215200),(1299,70428009625835318516555948),(1300,121510733455532),(1301,4259921471595009711509078536024762669326188548),(1302,9150562458790488350867),(1303,25569517630),(1304,1148554810352296158),(1305,8634031059443443810364),(1306,8670969634171584471212),(1307,15704367109),(1308,210015244214327),(1309,1711563576638349353),(1310,12619032164378748715077),(1311,3481929),(1312,990912328102273171),(1313,1071984268488851614),(1314,1148545462221480102),(1315,140204444467383),(1316,77380661380308926490812592),(1317,188023938105423),(1318,1071985916682657955),(1319,1071961176664260777),(1320,1071984269831037091),(1321,132506721837219),(1322,999920078253891738),(1323,104465886896278),(1324,3121273),(1325,8121057372),(1326,66528037658716),(1327,23958749276),(1328,67103463621887390765170847),(1329,25502244956),(1330,8121049180),(1331,9445881487010913714336),(1332,25636626542),(1333,132505044328614),(1334,1585318752055189529),(1335,14315015698961427202052),(1336,1071980969618620585),(1337,7181082669),(1338,12101964941685715771400),(1339,1396146124410372121),(1340,131957100617849),(1341,269893900405549592242462785540),(1342,153826075057111709574152350216366183202820),(1343,8892402629447102578844),(1344,195720653922372),(1345,1058466322647048375),(1346,3615985221895981555737),(1347,2974053),(1348,8892402629444485013660),(1349,210015244656747),(1350,25502244924),(1351,71335294344912241560273103),(1352,1121524414145945794),(1353,130305551278274),(1354,1860040527677186101),(1355,62128984391716),(1356,60480320667690),(1357,1751945887061426180),(1358,195719647043657),(1359,486442641329111076),(1360,210563725279268),(1361,38884422113922013366774196199052525724),(1362,1720444884228071518),(1363,13691756731),(1364,66527702040612),(1365,1585329197416144969),(1366,127556637876387),(1367,130855172759715),(1368,66527634563113),(1369,8892393620597372223599),(1370,846779546229661850),(1371,1540282755110592537),(1372,14094708658021262049311),(1373,140754602672303),(1374,117572721930475793989894150),(1375,8670915577230012965010),(1376,572019282465882185),(1377,130857723322570),(1378,3449143),(1379,3137847),(1380,1585329197550370889),(1381,2891897),(1382,544997683627786313),(1383,1044959371787255974),(1384,508965585724809257),(1385,72241988714110318246510746),(1386,71939757254709658328064167),(1387,70730351788226115544768659),(1388,41376988294677458954666267591792902290),(1389,3121505),(1390,1950085029682249736),(1391,28186607676),(1392,209465488818270),(1393,572017633064108124),(1394,25703448636),(1395,846779545692692634),(1396,414364154624098345),(1397,8121098332),(1398,136903762018504),(1399,140754603065503),(1400,8117526774615043907737),(1401,1058467972988494019),(1402,14832050289),(1403,114912388505794),(1404,14094344355),(1405,208914793455708),(1406,140204444623023),(1407,124258908299445),(1408,27985281115),(1409,180325209153544),(1410,140203907596478),(1411,1603343596931948585),(1412,131407411396759),(1413,3481969),(1414,1071984269830987939),(1415,1144027566728003710),(1416,1711570176124502061),(1417,589330491430671611160809824443),(1418,140754603040990),(1419,1062978719843958959),(1420,1720444884227645487),(1421,1153024870512328767),(1422,202317723713616),(1423,140203907727582),(1424,12684566620),(1425,28186492957),(1427,3449161),(1428,140754603040958),(1429,16712081624),(1430,8117526774615044030617),(1431,3449113),(1432,188574767890526),(1433,3449189),(1434,9408843900718385979579),(1435,124258908332215),(1436,14351828114618972332050),(1437,17114734814),(1438,140203706269883),(1439,22951976982),(1440,129206912049330),(1441,9482711950605160300746),(1442,589330793994154389098380648603),(1443,1751954682080706564),(1444,8634080632029593223327),(1445,17114734767),(1446,1153061708514156719),(1447,38387564232380472663433271),(1448,210015244214303),(1449,210015244181535),(1450,188022796754963),(1451,1144036913919049874),(1452,11585127268431583174682),(1454,62642161486028824744802605112313823236),(1455,14631469149),(1456,14631469139),(1457,16107864173),(1458,8080606256072827879579),(1459,208922041262187),(1460,103371791337882714293026871),(1461,1058450378654703779),(1462,208914793455676),(1463,8523817070),(1464,1720444882952609847),(1465,140203504943294),(1466,1148550411970019503),(1467,16108044397),(1468,25703579708),(1469,25502253147),(1470,208921840746604),(1471,572019282465882160),(1472,579413369298807706251911594146),(1474,195720318378052),(1475,71939425087204546068152482),(1476,140203773296739),(1477,1396146124410462255),(1478,51509126435983885304090856279800676356),(1479,188188649182078809048271159300),(1480,66498890031626628566835352),(1481,208914793455707),(1482,188181697009966716149051817988),(1483,13577312604387119833129),(1484,188025011920966),(1485,1585318752055173145),(1486,25501851677),(1487,130857655910566),(1488,107603031895715890569510980),(1489,208913383727133),(1490,25501802525),(1491,1603421121025130564),(1492,1004404981955256466),(1493,115461271264297046370148446),(1494,139653681234029),(1495,128657491050589),(1496,131956362322120),(1497,10404369016175146000402),(1498,8338932739496235008195),(1499,995399983804268701),(1500,71939757146614470708412578),(1501,8634067138824910708890),(1502,77378263064861623882858652),(1503,66528037584932),(1504,842270998262964375),(1506,122606352302232),(1507,139652607492189),(1508,10920801280799883427865),(1509,71939646574234220149145762),(1510,128655075156022),(1511,1540282754305286169),(1512,279798931323641768027426439172),(1513,8634062630276407222431),(1514,136354072559709),(1515,1396149973305188390),(1516,17047437407),(1517,8117526774614708166811),(1518,119858847801396),(1519,17114734782),(1520,93700901289807439196512309),(1521,188180185373013794954013704196),(1522,1724932538856038453),(1523,4685914399168258334775),(1524,1270046982970499095),(1525,23623090193),(1526,140754200232137),(1527,140754200207561),(1528,98966449619093),(1529,188180185188519328770460614660),(1530,21103076649220553042591711637287256068),(1531,13577312605486631477289),(1532,13135036635968764207157),(1533,1396185707433091094),(1534,25502294093),(1535,1071980969417171119),(1536,207264250822736),(1537,1080992566852010065),(1538,89471357580218671389024264),(1539,209463274078288),(1540,1153025970829393953),(1541,193520355352649),(1542,92362533806097),(1543,116562058395806),(1544,1607814207385141268),(1545,14093884491596361588791),(1546,132506923630790),(1547,128657827389637),(1548,1603340845535633449),(1549,103372529342778942411227218),(1550,14316384831183379365892),(1551,12101424440460393652249),(1552,945885326617211867331729629209),(1553,115465550999020521906536510),(1554,77077655067571434596901018),(1555,129207314702514),(1556,7139640941020871595131666516082692),(1557,1657386792661655593),(1558,1720568580225597519),(1559,14094319715),(1560,67405768890801585246396563),(1561,855784546461147286),(1562,136355146301539),(1563,162730472669201),(1564,1053953926456688786),(1565,9372026982009962094644),(1566,128654940856372),(1567,572019282331656265),(1568,91889283267630803605291016),(1569,67103500542409780936261790),(1570,1630372891680661546),(1571,12961514535936590303646308439838212100),(1572,193520221020191),(1573,188022797148227),(1574,229254751805490),(1575,139652272644191),(1576,188022796804115),(1577,1720444884228071486),(1578,67103500542409780936302778),(1579,100063678734341),(1580,193520355352608),(1581,118479416146543790858043398),(1582,106396097874054522259865624),(1583,1873559574775955536),(1584,12765570287405265018909),(1585,129206710657187),(1586,129206710624419),(1587,11437553315291882471449),(1588,124259512279187),(1589,7600896326866750914621),(1590,1720444884227596335),(1591,8191349784655307579546),(1592,1053958869560991855),(1593,14094370921041806483550),(1594,1896077572711030825),(1595,24696987665),(1596,188025011920918),(1597,8670960626971926872218),(1598,1085496718383661222),(1599,74962256307203669542961260),(1600,1387141674135920659),(1601,14094393507),(1602,1396146124410445846),(1603,8707921672961711890605),(1604,1657386792662163504),(1605,196271349309547),(1606,124258908332179),(1607,139654083772511),(1608,1387163115082653732),(1609,1896074820777844772),(1610,3023205),(1611,851279295821291666),(1612,544997684701659216),(1613,855786745484386458),(1614,1143997876691984407),(1615,1540274507968077849),(1616,209464213651524),(1617,15906717853),(1618,990912328840634522),(1619,188185324230183444953356697604),(1620,130855978188963),(1621,927837191354384408),(1622,72846340938953988660068514),(1623,140204444467387),(1624,195717969240100),(1625,1004406083547381919),(1626,544994935116832809),(1627,1837510434241421378),(1628,71637525696216612669448346),(1629,927844338582708382),(1630,14094708658021262049327),(1631,1585317651738239001),(1632,229264282255452),(1633,98967321829435),(1634,66527701721141),(1635,1261038134381191188),(1636,210015244656719),(1637,17114710238),(1638,22951977030),(1639,855786745685754026),(1640,1540282755110592543),(1641,72544330885527008173482188),(1642,1860016886029533206),(1643,66527634800690),(1644,140204444598462),(1645,23891640325),(1646,927841590474686518),(1647,17181958319),(1648,140754602934431),(1649,1715933586744115273),(1650,1071984269831037097),(1651,3137883),(1652,1878060973500547109),(1653,140203706269879),(1654,139654620708959),(1655,56217854791930927072509980),(1656,1080992561550344260),(1657,8781708649257691111597),(1658,206725233705086),(1659,13135468926553383272468),(1660,131957301944532),(1661,14094852773211955413023),(1662,837759151493054619),(1663,8855274891438910292004),(1664,1053955576127045789),(1665,1076488967493869762),(1666,1062978719843868847),(1667,25502244955),(1668,1148554258247311480),(1669,559603305986690145413538037923),(1670,927846539149467806),(1671,878300893853974677),(1672,1148531167496462499),(1673,8117553787416043864223),(1674,5172628537921050188430562118746180),(1675,8855365003568129228912),(1676,38884422113922013292942183907135291538),(1677,131957301944492),(1678,990912328840503455),(1679,25703571492),(1680,103375185223521609693282326),(1681,9372026955621683495024),(1682,208923317321788),(1683,120410684645538),(1684,229255422902332),(1685,17047478447),(1686,74962034712087604405026876),(1687,93701122785870700609863702),(1688,8781708649257691013290),(1689,8191340772507579359426),(1690,120410684907682),(1691,113263121064133),(1693,14462675238636929286150),(1694,1080980470882435131),(1695,15705210979),(1696,67103537305263849730162838),(1697,128106930692293),(1698,8117553799512148492474),(1699,114857103529442897447780472),(1700,8670969634170040967327),(1701,837768498012176421),(1702,103915929796773),(1703,18791727109),(1704,918833841732616340),(1705,9372062984418702459000),(1706,76775645036650904623104158),(1707,15705210989),(1708,579423041886100376784526074018),(1709,124259780911270),(1710,208922914488380),(1711,128654940938292),(1712,229264282435644),(1713,130855172620387),(1715,579387977797812130688010534940),(1716,8634004063687424286788),(1717,5172628537921050188437159993917508),(1718,115460667695267),(1719,16108069021),(1720,140754602934459),(1721,8117553796212875280533),(1722,7748447747163028619411),(1723,8191345281054136459435),(1724,572016532612694076),(1725,66195846807381092649484442),(1726,70126036393821296271835282),(1727,127558517121227),(1728,326709956869046373637753005264153272082594),(1729,323986368441972135435429821753691666145426),(1730,8375821729542390317243),(1731,581900130595284294491230683282)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474132 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac20ecc4cf1919 0x15ec11bc5d30dc2 0x169a1d7c61b0be6 0x123e25380d71326) (w 0x144626684cf07d1 0x58c150808b1b0d 0x111467c853b1a0a 0x56c291851d08c6)) (q (w 0x33e44b842a18b6e 0x4f41a08d8715e6 0x16dc0ad82a10276 0x133c0458ad88543) (w 0x123c6aa82a1099a 0xa860ad8389070e 0x56c15083891a19 0x147e6378ad68543))) (q (q (w 0x160c3fb8d85027a 0x23a150c2a10d02 0x34d40ec868707d6 0x110c67c851a83b3) (w 0xfec1ea43eb8fa6 0x56c0ec82a08dc3 0x12542488aae83b3 0x4141a08d0a8dc7)) (q (w 0xb1c3c6851b0a46 0x1e2e321899e8ebb 0x2ddc49d8a2f0d41 0x35fc28d85250f43) (w 0x167c2ce849c9147 0x8da24ec5b90eba 0x24dc49a857b0c36 0x228c49d849d0852)))) (q (q (q (w 0xdc425a83eb16ee 0x8de0ad81d90542 0x23f21f5c4430f15 0x15ec30d86b117ca) (w 0x24ec49b8935121a 0x8dc1f584bb0622 0x56c1b881d9070a 0x5941e741d98542)) (q (w 0x41411bc53b0466 0x4f44c2852308c6 0x16142c38583011e 0xa8404a81d90d02) (w 0x16c41c4848e83b3 0x2d92150c1d902b6 0x35fc2d2852307f6 0x16c428882a10c72))) (q (q (w 0xe9c33a43cf83b2 0x3cc2d28af70d9e 0x294c15080930c72 0x16c40ad83cf003a) (w 0x147c4c2415b83b2 0x10d411b41d9827a 0x7642918105012a 0x160c3fb813d130a)) (q (w 0x56e0ad86810b0e 0x8de435844510a5 0x2441c4864f1b05 0xa86163801d0032) (w 0xf3e113860f0bd1 0x24da21ac1c711d1 0xa0c2d3449d98e2 0x195c1a644b584fe))))) (q (q (q (q (w 0x111412e8d7a8a3f 0x191411685ef0a2e 0xff418a425d801e 0xd3424782890b6e) (w 0x169229dc0150452 0x15942cec4970936 0x17023aec15b0caf 0x15923c5c5170872)) (q (w 0x142c0f947f78446 0x159469584b71ab6 0x1fdc4fe813d1276 0x184402785b902b6) (w 0xd2a25bcc830eba 0x14ec6ad81b1058a 0x1334267851513fa 0x12de0ad84b70d0a))) (q (q (w 0x16e46ad8b3703e5 0x12ac3c9451584ba 0x97428a8c0e8a77 0x14560ad84b70cae) (w 0x97428a83eb0029 0x159212ec4b702b6 0x13342678b5707d6 0x9760ad84b704ba)) (q (w 0x169c1f5c40503e5 0x2d2404880930c9e 0x8ca25bc15b04ba 0xb146598697049a) (w 0x6340c08091096e 0x7b2162c15b04ba 0x7416382a11522 0xb1404880930c9e)))) (q (q (q (w 0xa860ad825d031a 0x2a9c2cc84050191 0xfdc2d583d508da 0x634392813b0122) (w 0xa84222815b04ba 0x24c4300830a858b 0x330440f446d929a 0x1aba236c46d0d5e)) (q (w 0x186449d84b795ca 0x74439285e70a4a 0x22c464d834f087a 0xb1404582c90962) (w 0x4ec15087b70a7a 0x7460ad825d031a 0x11141ea83a50e49 0x2441f585aa858b))) (q (q (w 0x63409d82a10f6e 0xe960ad825d166e 0x346c2f3861908d9 0xf443928525020a) (w 0x14f40e883a507fa 0x56c12e82a10126 0x41468d85e683a3 0x111416287250b36)) (q (w 0x16dc34382c916ae 0x4ec15087b703a2 0x8fc0ad825d031a 0x4ec0c682a10f6e) (w 0x52082c15b04ba 0x16c432b41d194a6 0x281a11fc15b020a 0x7cc2d583f715da)))))) (q (q (q (q (q (w 0x97636785b1003a 0x24404582c90a3d 0xd3c519893a8543 0xb1c0f684b10c32) (w 0x9742ce853d0542 0x6342d8831b166e 0x8fc048815b0276 0x1edc5e5425d820a)) (q (w 0x24459b825d0c5e 0x16c418d818d0276 0x9760ad823f020a 0x84c30c8a991269) (w 0xd343db81ed069e 0x97434285110962 0x167411f813b031a 0x4160ad81050b62))) (q (q (w 0x147c29283710f41 0x34ac5ab813d087e 0x161c2c2868302b6 0x29aa11fc1050b06) (w 0x159469584f903e6 0x1b3c18d869d063a 0x16c4082858702b6 0x7c42d6423f847e)) (q (w 0x8fe184823e83e3 0x8fc09d818d0541 0x4142c285870b06 0xfec2d2410582b6) (w 0xe74453415b8c96 0x2341fb8762847f 0x19340f6425d8c9a 0x161c16380151a22)))) (q (q (q (w 0xff4326831483db 0x303a162c01d002a 0xe2c6578abb0ab6 0x290a1d2c1050d96) (w 0x157465743eb8c6e 0x193a082c105074a 0x2341f485ad0b06 0x17ba1d2c0430082)) (q (w 0xff4253443f8c8a 0x13e63218cd288db 0x3382288c64519c9 0xfaa28ac6cb0aba) (w 0x166e57e83eb8b62 0xfb628a86cb07da 0x19622cec311112d 0x195e2558b07192a))) (q (q (w 0x16723aec611009d 0x12ac62f459d863a 0x13cc58387dd13f6 0x165c188869d0f86) (w 0x186400a8013002e 0x2cbc06781128f43 0x196429287e7078e 0x13c25580450f26)) (q (w 0xfa42db86110fba 0x1fac2fa86190f42 0x4c00a8017003e 0x13c34d859c87d3) (w 0x3dc1f485ad0c22 0x271c021830919ba 0x4c05980151956 0x145418e84c7002e))))) (q (q (q (q (w 0x1b2c66f831b07da 0xfb62ad8a0e87d3 0x2cc00a88bf07d1 0x337c1f680170026) (w 0xf1a1f4c6cb0a2a 0xd222cec4c7184a 0xfc402747a1992e 0x3a41e98d008fef)) (q (w 0x3a626384df1ae6 0x17ac33f83f10bdd 0x1745e743d38cfe 0x17640989dd0f4e) (w 0xfc626b867f1a89 0xae00980170055 0x228e2ad855d002d 0x1d8a458c3a11865))) (q (q (w 0x6143b2852307a2 0x13c25348c78d8e 0x258629a84e50c22 0x47e2c2815b023d) (w 0x56e2ad855d08d9 0x11243b2806b0189 0x71c48240c5935a 0x2ccc4f985910d1a)) (q (w 0x87c4518d7c88db 0x60c2e086830592 0x7b451485350a1e 0x264e1c5855b0aba) (w 0xf1c26b811d09f5 0x264c4cdc3e9098e 0x26b62fc89469327 0x7b400b898904a1)))) (q (q (q (w 0x24bc29d894a93a3 0x225a4f3cb770a77 0x263c4fec31909f6 0x1d942918c9b07a2) (w 0x149451489d10276 0x2cf432581d9047e 0xe2c263899307d2 0x28be2558c98931f)) (q (w 0x1f7400b8251003e 0x263c28e813b03da 0x76430c8b77047e 0xfa42638b3d0c96) (w 0x4ec4e8498f9326 0x263c0c489650a4a 0x2cf432581d90716 0xfa44c9823f098e))) (q (q (w 0x9443ea8996931f 0x192c530800c8fab 0xba4425839b0582 0xe6e4c9898f047e) (w 0x15ec531846d1025 0x11b64a388f3135a 0xe6e4c98b3b0735 0x16144b08a411a29)) (q (w 0x305c0f68d37094e 0xf5c1f4855b0aba 0x19fc08f41ed8736 0x25f208fc23f1a66) (w 0x1d8c272808d027a 0x34dc31b84a71486 0x156c2ae81ed03a2 0x131c1cd867f023e))))))) (q (q (q (q (q (q (w 0x14d4287866a823f 0x82c03741d19452 0x18442398aa7053a 0x1e8c1e88521026a) (w 0x170c3268bb10b0a 0x131c1ce81d1023e 0x28b426b41ed87d2 0x7b4046813d0b3a)) (q (w 0xb14263839d03a2 0x7461f4855d0ab6 0x53401081c91719 0x1f040b989530cc2) (w 0x6244fd8b0b12d6 0x1ff440187fb100a 0x15ec2f9868b0a4a 0x1dec25580ad159a))) (q (q (w 0x1f7400f87eb007a 0x276c451800d0026 0xb1429e84c703a2 0x170c0fa855d0ab6) (w 0x228a010c11f07d2 0x13c3fb8a930f46 0xfa42e180211a86 0x27f2010c55b023e)) (q (w 0xe7c09d851f0576 0x742c28223002e 0x8fc1f484c70036 0x1f543f541d18042) (w 0x2cf430c864b058a 0x14744c284290276 0x8411f84c70a36 0xb144c441ed87d2)))) (q (q (q (w 0x279c0ec87650276 0x149459e86190c96 0x8426381d103da 0x1d7408f83e90b86) (w 0x2cd45ef4021823e 0x1b345a641d18042 0x32d40c487c283db 0x1fac6b187f70bf2)) (q (w 0x4c05980ef138e 0x7441fe81ed13b6 0x16d431b83e9098e 0x156c162811f0042) (w 0x167c1ea41d18aba 0xa6c332828b009e 0x2cd445189e1043e 0x2320f6c6370b0a))) (q (q (w 0x1faa105c39d1862 0x276c111c01314ca 0x28a428681ed0416 0x157416281d10a4a) (w 0x841f484c70ab6 0x47c010885f023e 0x156c2ae80ee8043 0x2dcc1cf80ee823f)) (q (w 0x1904032811f1626 0x1d52010c0210b06 0x4fc03482350726 0xff41e8801b0a42) (w 0xb1426385c30f46 0xfa4326855b0aba 0x28b41e341d18042 0x16143fb8557011a))))) (q (q (q (q (w 0xb1401083e903a2 0x32620e8c55b0aba 0x276c30c81ed8be6 0x33c044420b87d2) (w 0x6241e385f30f86 0x12ac105811f0fee 0x1f74009801f0fd6 0x131c0e888c31146)) (q (w 0x156c2ae82c50042 0xc2c4a541d187d2 0x14945bb8a5b125e 0xfa429e81d1046b) (w 0x247c3ab8cfe83a3 0x7ec206428b810e 0x238c18984ab015a 0x28fc14588fb1202))) (q (q (w 0x1ff440189dd1616 0x2412145cb770d16 0x251c479892315a2 0x7a45bb8c7f0516) (w 0xf244d081890b4e 0x56c25388a307de 0x15742ad8021098e 0x82a0adc1d107d2)) (q (w 0x4c00f87eb0956 0x15742ad87dd1486 0x248c43b89048417 0xc3c63f8cf111e6) (w 0xf5c18b84db09f6 0x16b45bb81e91336 0x16141fe820b0c9a 0x84263815b0af2)))) (q (q (q (w 0xfa42ad855d058a 0xfa429e823503a2 0x4fa0e8cb4b02b7 0x82e0278bbb1946) (w 0x4c10581891371 0xfa426381d113b6 0x16d42ad855d0042 0x228c11141d182b6)) (q (w 0x7442928b4b13b6 0xfa42ad855d058a 0x2d2c52141d182b6 0x15742ad863703a2) (w 0xe4c453415b82b6 0x1c842bd85d283a3 0x1ff440186ff1616 0x12ac1aa87c68417))) (q (q (w 0x24bc4a58923120a 0x82e5bb820b0d16 0x88e4ad868b0a75 0x8d62c285870115) (w 0x1b1c30c86370415 0x10a433f818918aa 0x56c01084c70a36 0x24c463420b87d2)) (q (w 0x56e0ad8cca8517 0x18dc1f48b770445 0x82c292815b0c32 0x82e39684a682b7) (w 0x6c2228351046d 0xfa4263820b07fa 0x1904414811f0042 0x1574162815b0b06)))))) (q (q (q (q (q (w 0x160c08f8b4b0ab6 0x3ba010c15b0c82 0x259c28e81d1030a 0x2dcc3208583098e) (w 0x88e1ca80ee8417 0x160c5148cf303a2 0x82c11bc64116e6 0x1d92010c15b0042)) (q (w 0x34441a2415b8272 0x82e16380150452 0x2aca114c38b1609 0xfa431f429d893e) (w 0xd461ca8b04858b 0x9dc338439b9886 0x19fc1f385eb08ce 0x11ce5d9833288cf))) (q (q (w 0x173a253c6d91839 0x2bd40c444e5898e 0x1bc45a2450f87ae 0x146c28e843d0262) (w 0x82c046453b95e6 0x9fc3c545579482 0xfdc2c285af07aa 0x2ad22cec4c707c2)) (q (w 0x234164813d0762 0x75e03681d71976 0x75c2248aa70aad 0x156c01086bf0b3a) (w 0xf1a0ebc39d0aba 0x155e26384d712de 0x136606e84f509b1 0x167e2c285870119)))) (q (q (q (w 0xaec1f2879f0d0e 0x3aa2e7c4c70042 0xd9c1058345043e 0xe740eb82bb0b9e) (w 0x20ea075c55d0ab6 0x841ff817308b6 0x228c3f5857b007a 0x15742ad80150026)) (q (w 0xc344e341d793f6 0x2adc089886903f2 0x32ac06780f7179e 0xf5c0eb8af1078e) (w 0x25ac4ea89f71742 0x1ff43fd880513f6 0x1fac2f980ad0d16 0x4c00a800d003e))) (q (q (w 0x8426380eb1146 0x362ae855b0a7a 0x3ae03583e50aad 0xf4400e8bff1365) (w 0x13d46b980e90892 0x3426384d7078e 0x3a62ad802101d6 0x23426d84111951)) (q (w 0x131c07483e1062e 0x23e2074c00d0042 0x14cc37a835706b6 0xf7c3c284191a4a) (w 0x1dfc3e083bf17d6 0x1ff4402802913ba 0x30cc3ba868b19e2 0xffc34385790726))))) (q (q (q (q (w 0x30c05f84490896 0x14f426383c71ae6 0x3ae010801b0ab6 0x2eec0658c2f19e1) (w 0x131c07480eb07ae 0xfdc1ea40cb801a 0x1164229856e81d3 0x9742c385a681d7)) (q (w 0x289a0ebc5bb03d2 0x10412e825f0872 0xb7c170827904fe 0x167c343887b057a) (w 0x841f484c703ae 0x3426b83c71ae6 0x10630884c70196 0xaf41738c2f0d29))) (q (q (w 0xc5c5dd808d107e 0x32c2ae804107c2 0x345bb84c70042 0x30bc1eb8cf08083) (w 0x32c02082bf0f3e 0xfd42744041898e 0x174c10c861d1536 0xf1c6b984290bb2)) (q (w 0x3ac1ef87810f12 0x1f042c783d71896 0x20144fd86ff13aa 0x15ec34587fd0ff6) (w 0x1fac3bd80330be6 0x4c00a88c3003e 0x131c00680411146 0x156c29e802107fe)))) (q (q (q (w 0x2bac63f400d8aba 0x167c528404196ee 0x3653c800c8197 0xf1c27a8bf10f41) (w 0x82a0fcc4c709ae 0x1934006425d86ce 0xb544d1844e84bf 0x7b43ea87d7094a)) (q (w 0x4c00a801f0fd6 0x3430c825f1146 0x841ff83e909fa 0x32ea006c55d0ab6) (w 0x1fcc0eb820b1a9a 0x1e5440a8a8c83db 0x10a41a385d9069e 0x2904164813d0426))) (q (q (w 0x7b212fc57b0e82 0x15742ad80210b3a 0x97c1f489db073a 0x252c2f989db073a) (w 0xa0c0fc41ed87d2 0x841ce825f03da 0x251c4a585f313b6 0xbea0f6c3e9001a)) (q (w 0xf1c48a80bf0742 0x237c1f78683179e 0x7a426c85ad0b4e 0x8426381d70b76) (w 0x19341f489db0a7a 0x2ccc3d38b0711e6 0x276c0f68d471026 0x3448289471296)))))))) (q (q (q (q (q (q (q (w 0x2f3c46f40bf87d2 0xfbc1828319122a 0x19342dd81e90b5a 0x2ccc3d38b0711e6) (w 0x2fc2928a631026 0x252c4ed853d0042 0xfa40068905128e 0x82c12c8cba817f)) (q (w 0x290409a87f300de 0x293a0f6c55d0ab6 0x2c1c26288f30426 0x20341b88b330ed2) (w 0x19346a3872b1026 0x484482894b13b6 0x305c5dd81ed1246 0x2fc01083e107ca))) (q (q (w 0x7e61f4800d128e 0x7e4105c52513c5 0x252c2bd80bf07ae 0x2fe1f4800d128e) (w 0x282c0fcc2dd0d0d 0xfa4263879f078e 0x97e05f800d04b3 0x65413cc19317a1)) (q (w 0x205c3e0856f0ae2 0x1494514823914c6 0x8433988df04be 0x251c44a885d0a7a) (w 0x344ed82611296 0x30720cac0bf07d2 0x2a140d4805d1536 0x7a448a88f301ee)))) (q (q (q (w 0x19342d682fd03b6 0x252c462889510ba 0x3514208841b0af6 0x2eec46f81ed1246) (w 0x276c29e84c715e2 0x2fc1f4800d128e 0x305c01083e507c2 0x6541eb820b032a)) (q (w 0x344a3894b0af6 0xd54490400d87d2 0x124465440bf9206 0x35643ff886f032b) (w 0x146c4c280210aae 0x131c006851d026a 0x26544cb41a994f2 0x148c292842915f6))) (q (q (w 0x192c128813b0a3a 0x131c11f8b3d0c32 0x251c0f4c3e91296 0x6a600683e90352) (w 0x8ec00f852514b9 0x192c2cb81d91b02 0x1a1c2c38585167a 0x6a415d8021098e)) (q (w 0x340f441a9801a 0x6a61f481a9128e 0x7662638b2d09c9 0x1ac21c808b027d) (w 0x8400681d8827f 0x6520f6ca7903d3 0x65600e84491a06 0x82e24883d10ec9))))) (q (q (q (q (w 0x1c0414984a50cb9 0x1b1c36d86190e9a 0xdc41b983750432 0x225442e872b098a) (w 0x24144a58947118a 0xcb45f042199246 0x122420e85d909ea 0x484291820b0852)) (q (w 0x2a5426084bf0432 0x28a411c84c7122a 0x2b142bd892316ee 0x1da440a87951616) (w 0x2c1c47985bb101a 0x6a46a388131666 0x24144a3894b03d2 0xfa40f68021001a))) (q (q (w 0x2ccc58388f3060a 0x252c0d48d471026 0xfa40f68905128e 0x7b62bc8cf083d3) (w 0x184402783d70b4a 0x7a43ff849110de 0x866263800d0a36 0x131c14581ed01e5)) (q (w 0x744308804f07ae 0x7b601081e9001a 0x8d468c81b50d0d 0x1d945e981390d82) (w 0x1040f6864b1546 0x6a41f283e1098e 0x28a429b85250c22 0xfa40e881e90432)))) (q (q (q (w 0x351a020c021001a 0x252c2bd85f31942 0x7a41eb8041128e 0x7e2020c1a907d2) (w 0x1e7c62183c7046a 0x6a4020800d098e 0x7a61d486c6836b 0x3a434382bd1a31)) (q (w 0x7b62918139046a 0x12e20daca790369 0x1d9406282fb030a 0x74432585850b42) (w 0x213a062cceb098e 0x7e628d83b310de 0x64522830d03e5 0x148c01087510972))) (q (q (w 0x158c0454219898e 0x148c10c8139046a 0x8240f94139898e 0x291461c84250442) (w 0x1ffc0ca820b0d8e 0x4e4244851310de 0x131c0fc853709a2 0x1844027831707c2)) (q (w 0x4e601083e503a2 0x1a1c28d85370189 0x4e467582b910de 0x6a402080c5898e) (w 0x7b209cc1b5001a 0x1e5412885d30852 0x332c40a86190c96 0x964292853515f6)))))) (q (q (q (q (q (w 0x131c5bb81d10af6 0xb2c0d489471296 0xfa4010800d0272 0x6a402080c50082) (w 0x4c45f400d801a 0x263445180b30083 0x15742ad800d00ca 0x75c0d9887a818b)) (q (w 0x35cc0618445011a 0x131c26b83c712fe 0x19042c1802107d2 0x190408f80c5001a) (w 0x20a2062c00d0b06 0x4e600686490b06 0x228c05980150081 0x156c2ae80c50272))) (q (q (w 0x840ec8041801a 0x4e64c8800c818b 0x1e7c09c8abf1885 0x2bcc28d843d018a) (w 0x8dc020800d098e 0x32a020c00d0082 0xbe408f886b0826 0x15742ad85830c82)) (q (w 0x34020802107c2 0x123c4da82f8818b 0x160c32089671a3a 0x34263823716e6) (w 0x31401083e507c2 0x106c2d240c58082 0x20a406184db0822 0x84263858312fe)))) (q (q (q (w 0x156c2ae80130c92 0x30e00680c50082 0x35c24789b50b5d 0x160c32089671a3a) (w 0x34263823716e6 0x104061802107ca 0x229438888a0801b 0x30e5a5800c8083)) (q (w 0x64436682a514cd 0x1f041a78c6b0aea 0x127c34788050ada 0x32d43da85bf0842) (w 0x10c0b9857b0bf2 0x543f580150056 0xfa406189db1146 0x156c29e800d0042))) (q (q (w 0x30c6b5402b8aba 0x156c1f4802b07ae 0xb941db402b8aba 0xf1c366829f0726) (w 0x84339819d001a 0x31601582cb0aba 0x1b341c9836b076d 0x340628a290536)) (q (w 0x15740108673033a 0x26c2062c02b0596 0x228c05980150086 0x156c0068021018a) (w 0x105c5ba40c58aba 0x2eec5d48d451946 0x23412e8c17001a 0x157401083e507c2))))) (q (q (q (q (w 0x73c6a840cb8ab6 0x97418b80cb1452 0x15742ad808d057a 0x3141f283e10056) (w 0x3141eb8d6b0042 0xae2ae855b07d2 0x15740158b4b0025 0x1b14015c00d0ab6)) (q (w 0x8a400640c5801a 0x82c29140cb8056 0x47e58f800c81af 0x2a8a09cc39b0019) (w 0x4e429b853519c2 0x32c366811f0c7a 0xac00684c7018a 0x148c09d8d68818b))) (q (q (w 0xe2c36186bb0c7a 0x1b141eb84c7058a 0x1852065c00d0d9a 0x12bc524866d0546) (w 0x47e366886f0ffe 0x292425c8bd30d81 0x148c29b8a290546 0x1b34065811f0a36)) (q (w 0x131c06283e50d8a 0xac010800d0b66 0x3436686d28057 0x32e151866e818b) (w 0x156c2ae80c51485 0x342d9802b0c62 0x14ec52140c58042 0xac31884c712ce)))) (q (q (q (w 0x314010800d0b66 0x1b3406540c38186 0x30c29b8a290de2 0xac31880210b66) (w 0xae4458400d801a 0x2b45838ca68043 0x2c8c57d8b6d0a62 0x1ff44f989fb13ba)) (q (w 0x24dc20288eb0d16 0x24e442688b5126a 0xc840068b4b0a7a 0x1d1418788d68057) (w 0x21c32c88fd0c3a 0x277458587c1142e 0x1a2c3fe8803100a 0x22d442689271436))) (q (q (w 0x2a02061c5f5110a 0x14c437a8785147a 0x27545918a1715f6 0x1fec4f989fb13ba) (w 0x22d4426853d0ffa 0x30c34583ff001a 0x24e449a89371236 0x345a582610a7a)) (q (w 0xd3c604402b8056 0xac3658cde8187 0x107c5e889ca8057 0x3162788bcf01fa) (w 0x3b447e80db1ae9 0x1fa41788cc505f2 0x17bc2f884450a2e 0x349c0ed827f0bd2))))))) (q (q (q (q (q (q (w 0x3141f783150b52 0x156c29e890d0566 0x160c32482610aba 0x246c44288b5109a) (w 0x2692062c00d00ca 0xc1447e88eb037a 0x13c454d80ed0042 0x3145ff83ef09d2)) (q (w 0x1f045918a17183a 0x2774500896b13aa 0x1ff43fd880513e6 0x221449b891b0d16) (w 0x19429e884d116a 0x160c5a5800d0c92 0x8600689390056 0x16a42f785b70f55))) (q (q (w 0x156c1428281091e 0x1962c186490aba 0x8403286cb1651 0x3460740218056) (w 0x4c00a86b68057 0x15740108c0e80cb 0x16ba010c00d0ab6 0x840e840c587fa)) (q (w 0x36e2a58cd08197 0x1b644b980fb012d 0x47e30f8bf6812f 0x4e609d839f068d) (w 0x17d4607816916b9 0x23ac49b86190c96 0xe2c2028b050d8e 0x65644288b5109a)))) (q (q (q (w 0x23f43478cc51236 0x67659d89370bea 0xaec3258139181d 0x32c0068b3d06c2) (w 0x12ec3bf41398042 0x2e2434587fd064a 0x1b1c0d4c619001a 0x840658c0f072a)) (q (w 0xfb20d9c00d126a 0xacc0d9864b03d2 0x24340ce81391236 0x3449a80210196) (w 0x6560ca868c8273 0x65448d82ad0351 0xbf447e4195801a 0x24d409c8ceb032a))) (q (q (w 0x4e6010800d0196 0x1b6c04b80fb1909 0x19204bc6f514de 0x4e449c4065802e) (w 0x220c0154139801a 0x8409c8d490196 0x6c40f9402b8716 0x19042c18222832b)) (q (w 0x4e4065802116e6 0x6a65758936833b 0x160c3e98b3b143d 0x67422186470126) (w 0xae01081390056 0x1d92058c1e70161 0x4fc22441398276 0x4c3b287510026))))) (q (q (q (q (w 0x845078c0e827f 0xac365800d0196 0x246a006c02b0a2a 0x35843fe40219a7a) (w 0x543f5402b8d1a 0x9b2065c0170026 0x5c68b419d8256 0x183c443866e8367)) (q (w 0x6f6006893a836b 0x5be0b7816d05dd 0xef20e7c1db0b59 0x22448241d18c36) (w 0x12f401741d79246 0x247404388fe805f 0x132426587f083b3 0xac406882d683d3))) (q (q (w 0x1584006856483db 0x1a0c34283d483f3 0x23e437e88d28413 0x2e6a105c9251212) (w 0x1b3c4fa42198a56 0x80c08582d68443 0x25ac374875b00c2 0x88e15587c50f9e)) (q (w 0x324a114c4f71939 0x2dea11ac1c70c02 0x21ca11bc52919c6 0x24c460c859107ba) (w 0x21845f6835b0c02 0x8fe0e388c91132 0x2dac1eb81e909b9 0x20b430089251832)))) (q (q (q (w 0x2c1c4a4823f0752 0x3440a78b2b129a 0xb5c49d834f019e 0x23d418f81c705a6) (w 0xba416687531666 0x24f20f4c8e10556 0x7cc2d6423f8bf2 0x24ec0068b6084b3)) (q (w 0x97e6498ade84bb 0x14fc48b800d121d 0x3446442838a92 0x18c442142859172) (w 0x34487893f127a 0xa1e14385aa8517 0x1dfa14dc5f7172d 0x1bea162c4bf0b02))) (q (q (w 0x13cc11042cb897a 0x71c68f8a688443 0x16b460a86190196 0x271c02180b30b62) (w 0x2c3c0098015002e 0xb762d88c1485ab 0xc6c16a831102e5 0xb2c06542d587d6)) (q (w 0x2cc00685a91176 0x4c02182d5003e 0xb2e1558017002a 0x2c0a16fc31d1955) (w 0x99a07ac0f50f1e 0x180c32f865912ee 0x1f9c35a814d048a 0x28fc59389c30f7e)))))) (q (q (q (q (q (w 0x99e2a484ab0f1e 0x5342ba828f188d 0x2c2c3e082450cbe 0xf745348823104a) (w 0x120c07a8267183e 0xf43bd80330a92 0x5c16a801f0956 0xb7c02280150026)) (q (w 0x5cc17e87f481eb 0x1e9c583802f029b 0x5c16a801f1666 0x3445d80150026) (w 0x47c0c98a7c848b 0x15d429386590536 0x1ecc3de87e718c2 0x1b2c6b887b1048a))) (q (q (w 0x32c25e853f0be6 0x2c3c00685a91176 0xcc05982df01ea 0x12ac0fc803d0ef6) (w 0x5c16a801f0086 0x1ed207ac0150026 0x4c00b80f50636 0x16dc1d240f5802a)) (q (w 0x5c16a80f50fba 0x271a07ac013002a 0xc6c66e81730596 0x7e407a8a470622) (w 0x31e42a88b3081eb 0x5c62da8170823f 0x1b342da863708d5 0x1920c9c2a51362)))) (q (q (q (w 0x7c07a82510a52 0x4c02185a90326 0x3445d8015002e 0x101c2b840658166) (w 0x4c2414193985a 0x1945878015002e 0x9140b881b2848b 0x4c00a80430166)) (q (w 0x16d42d64171802e 0x5c4065861b0366 0x4c02180b30c32 0x1945878015002e) (w 0x3d45b7825082e3 0x1960b88065161e 0x4c021858305f1 0x2e020b8c017002a))) (q (q (w 0x147c0a0806906d2 0x5400981731156 0x18640b841b3802e 0x1a042c1813e82e3) (w 0x1ebc17c8017002a 0x1acc30c853d0aa2 0x1fec4e180430d62 0x5407a82510d16)) (q (w 0x53209fc0170026 0x1ec409f847d06ee 0x271c00b80150026 0x254c3b9413f80ca) (w 0x2a34531823902a6 0x8ec2c183450466 0xf43bd80ef0af2 0x1a2c3fe89dd13f6))))) (q (q (q (q (w 0x22ac19080f504a2 0x5c1b8813f06c2 0x5360098173002a 0x1ff434083250365) (w 0x32c07a82510d16 0x54c0e287728367 0x298c508857b153a 0x32b42d987dd151a)) (q (w 0x1dec065864f0366 0x1944e38043007a 0x1a2c3fe89dd13f6 0xbf419080f504a2) (w 0x4c0b98015002e 0x11543b941738c32 0x2bac3518c9902a6 0x277401e877b09aa))) (q (q (w 0x7c61583210ffa 0x1abc29e81730c5e 0x4fc1b887fb1386 0x5400b80130d56) (w 0x53430c8065138e 0x94434588031616 0x7141af401f81ea 0x2a345318a1102a6)) (q (w 0xf40198abd0ee2 0x27744fd8065138e 0x4c09f83210ffa 0x1ac42ac8015002e) (w 0x1fec4e1801f0d66 0xce07a82510d16 0x1864019823b01dd 0x270c009801f0d62)))) (q (q (q (w 0x3d4128868b0ff6 0x1fec4e18a68803f 0x3d4128868b02e2 0xf62fe86a08067) (w 0x3be2ff835b0d45 0x7c01988670195 0x1ff44fd8065138e 0x7e07a82510d16)) (q (w 0x3445d8d070195 0x1a443fe89dd0b52 0x5400b80130086 0x944059801f161e) (w 0x17cc495401381ea 0x5e3008b7a802b 0x102a00fc4bd0a05 0x14a43c940339442))) (q (q (w 0x9d435940438956 0x18443c40658d5e 0x17ba059c0370072 0x53c5f940cb84e6) (w 0x704003801105a6 0x275c4d48c788023 0x5360d581f2827f 0x2d4c0a7c0651419)) (q (w 0x11bc27c41718a86 0x146c39281f9151e 0x93415341738cfe 0x6ce2c18c7c8357) (w 0x124c6ad8ad51331 0x18e43668b150132 0x14a40ec423b8b06 0x4a0eccb770832))))))))) (q (q (q (q (q (q (q (q (w 0x6ca122c63b0c72 0xeda128c1eb0b6a 0x1482133caa70712 0x117c2f341318262) (w 0x18bc2c1860d0ce2 0x1fec33e8cd4854f 0x238407b869312a2 0x94448b894f0632)) (q (w 0x16941f781b303b6 0x9462da862f0b06 0x1382165ca5916f5 0x176c2d242d589f6) (w 0x23c046801285bf 0x24c45e3830a811b 0x232047cbd9129a 0x2b449f408b8116))) (q (q (w 0x186c4a5408d927a 0x133c266808a815b 0x169c24c864e85c3 0xbe61c4801285cb) (w 0x4a140c8b70502 0xb7a18ac6430c8a 0xb7e2c184651166 0x16a218bc70b1299)) (q (w 0x32e2c186410196 0x4a12dc25b03a5 0x186c46d431f9316 0x20645bd432591c2) (w 0x2b9a1afc529065b 0x26140454367845e 0x153c253436995e6 0x2fc4553834686d7)))) (q (q (q (w 0xdce26b84db07ca 0x19a1cdc54315c5 0x6340094067872e 0xe7635e86bf169a) (w 0x17a42f78465088d 0x17a424a85ec8743 0xf6c4bb43a58d02 0x18d400943b38dae)) (q (w 0x2b6c55543bd8c66 0x2f1c1edcb7b07ab 0x161c56743e99286 0xb2404543eb803a) (w 0xfb624d81f88593 0xaf615e82bf0115 0xafe07b887f156d 0x2f742a4800d120d))) (q (q (w 0x48e091833087eb 0x9e62b882790add 0x2892143c2870b49 0x23ba208c68b1412) (w 0x1b2c04044138bf2 0x10661f781ce882f 0x250a066c0cd0115 0x10b4215441b897a)) (q (w 0x191c3248012883b 0x96604a8258883f 0x56a215c57b152d 0x56e267801b0126) (w 0x56c2918c39112d 0x9142d6415b898e 0x2eec1f284268893 0x131c51484d709b6))))) (q (q (q (q (w 0xaac0e38a9e884f 0x116e25e857b089f 0x117e03e807f0c51 0x11962018a930bcd) (w 0x11921cdc5290735 0x3449f44658cfe 0x15c41ab8be28907 0x2c8c35280db0a4e)) (q (w 0x27cc4ee89d50f82 0x12f43fe87fb100a 0x15c2244c5290a7e 0x335a247c14b02a6) (w 0x202406544a7897a 0x120c64740cb8b06 0x190c07944838a7e 0xb1c16440f38026))) (q (q (w 0xde4147873c8593 0x133628880f28973 0x133e6348c650115 0x1cec101810b05e1) (w 0x2d04045410b958a 0x31c08144d59126 0x23fc044891c818f 0x136618e88dc8113)) (q (w 0x502080c0190201 0x6c08140198032 0x2ae055808a8037 0x22a060c0c10115) (w 0x4f404541038996 0x37606e808a827b 0x22a06cc0d90115 0x4cc0454137826e)))) (q (q (q (w 0x22e070808a8267 0x2b0a070c4c90205 0xb0403341038c82 0x5061708d5880cf) (w 0x319a150c1370541 0x190406544c98566 0x119e31a84668197 0x1a1a051c5490145)) (q (w 0x12f454244cb81c2 0x163c0e083b289f3 0x29b21d9c2630b22 0x218c2b845118a9e) (w 0x218c0cb45138a9e 0x121c13486d88a2b 0x145e4e18b52890f 0x1e94295c9dd002d))) (q (q (w 0x2b743e7453b805e 0xfbc0ed820a8aaf 0x181c41786a28417 0xdf40f082f48ab7) (w 0x156c37a87450db6 0x13b41f9867d0982 0x2c2c3e0814509e2 0x209456287a713ba)) (q (w 0x29a4410881f1046 0x7e20f0c4ab0a92 0x17d461f42f58e4a 0x11141a982f48ab7) (w 0x133c63282f595e6 0x14942ad891f0b06 0x246c294891d098e 0x14940b943539232)))))) (q (q (q (q (q (w 0x247426385830ca2 0x3122aec91b0a52 0x20cc222844303b6 0x15741e380cf1ae6) (w 0x18642c186870552 0x9ec2ad81e1123e 0x246402283531212 0x149442288ad10fa)) (q (w 0x2474263831b11ce 0x316469891b0a52 0x1dd46a58c111831 0x1c5c06783d711f2) (w 0x136c26b83090622 0x194448d852509e6 0x13dc1f841e191ce 0x247426381e1018a))) (q (q (w 0xc6c48d85250a52 0x78600687f8818b 0x249429985310189 0x13dc68740c583c2) (w 0x29bc0ee8a9a83c3 0x15ec539844f0daa 0x22b443e8d4b0bf2 0x1dd447388f9108a)) (q (w 0x239c022890904f6 0x6ca1a9c8d31232 0xd4c48f8c150416 0x16c427b84f30636) (w 0x31459589208417 0x247400683090416 0xc4429485330a62 0x31648d80c51242)))) (q (q (q (w 0x82e40b87c105b5 0x246430c85b70b4d 0x29bc22983dd0f26 0x3440858b4703b6) (w 0x16542c882d70af2 0xd6c1ae8b330ea6 0x21f4350881b1026 0x18040628845115a)) (q (w 0xc74469831111f2 0x352c18489090eea 0x42e18d831111ce 0x247c2fc8a5f10cd) (w 0x9ec36a81db0366 0x352c4848775008a 0xc6c184891911ce 0x42c49085b10442))) (q (q (w 0x23e418e88d3018a 0x160c26740c58622 0x316062891a8217 0x9ca16dc485179d) (w 0x2ae20dac1b3036a 0x150c4a042738556 0x27cc4e1868f0d66 0x2021a9c813101a)) (q (w 0x19b2040c6cd0c6e 0x2cea1f8c5b3095e 0x1b3431b866d091a 0x15761598cd6899f) (w 0x4a2b0c5f911b5 0x24aa1c6c38d071e 0x156467d438f8bf2 0x17e43058d668ab3))))) (q (q (q (q (w 0x182c42a82548ac7 0x27cc5bb86510bf2 0x1fec4e186af00ca 0x43428a42558d1e) (w 0x182c36e8b030e52 0x28141f9885509e2 0x28fc29982550c4a 0x270c35789d51006)) (q (w 0x20143e08beb0ff6 0xfce2a4868f08ba 0x2fac1f98c2d04a9 0x1fec40289c30f82) (w 0x30b212ac5490d1e 0xa9433843f39596 0x158c4f88b228a2b 0xfcc5658c0b1892))) (q (q (w 0x27342a486b300ca 0x4c14f866e87e7 0x37c0624565848a 0x3418881050636) (w 0x2f3c4d48a688b2f 0xa1c2d383ef0c32 0x16c40f982a10b0a 0x16760488bcd16ee)) (q (w 0x1864562882114d1 0xff40ed85a500c2 0x167400e83eb0b0e 0xc446af80930712) (w 0x2eb45e680f70b62 0x16b21f5cb770102 0x122c1d383ad0192 0x1594336866f012a)))) (q (q (q (w 0x16c42f883eb048a 0x28e22cecb770d9e 0x1686264859f958e 0xb342dfc00d01bd) (w 0x14a457445cf8636 0xd5415685cf047e 0x158a2e7c31b0826 0x2c8c032857110c6)) (q (w 0x20144f989c30f82 0x14a42a1868b0ff6 0x12bc1d586708ba7 0x8846ab43ab87e2) (w 0x32dc4e045db96ee 0x182c304802d00b6 0xdc05b8679097e 0x2c8c27884e917d6))) (q (q (w 0x8fc0068bad0a92 0x27dc3e08ccd1a9e 0x1fec40289f313aa 0x104c2ed89ad0d26) (w 0xc1c1f7838f060a 0x2ab41cc82a08bb7 0x3122fbcb770b66 0x20b448f460f8b9e)) (q (w 0x1a3c3fe8a010bf2 0x183c4d683050826 0x17de17e8d5f0bee 0x17dc12281f10025) (w 0x2ddc1c785b30bb6 0x26b430c8b6e83e3 0x1d8c2edc637175a 0xc245bb83f70b66))))))) (q (q (q (q (q (q (w 0x19c20f8c38f03e2 0x18e41f884af076a 0x17c41c785b303e2 0x176c5bb41f196ee) (w 0x1942b143b58612 0xed44218b7687e3 0x125c248851a876b 0x17de0e382708bb7)) (q (w 0x2eb418482551359 0xe3a0f8c1f1076a 0x9565bb85b304aa 0x1a321dac88d085d) (w 0x14f424f85291802 0x2c145ba823f0c1f 0x18565bb85f1001a 0x185412ac2551759))) (q (q (w 0x1442fc83b48c2b 0x2ddc328854f0ac6 0x18ce4f786b30c12 0x1441ac85cb0769) (w 0x83c1598ab90ac6 0x27cc4e1896b13de 0xe4c5d6868d0ff6 0x98430a8371070e)) (q (w 0x7c45e686090ca2 0xf14005426196ee 0x3e40bd85050a06 0xbbc34f8359034e) (w 0x25ac198833517ae 0x1ff43fd876b0efa 0x1a34092807f0566 0x5a41d1800d047e)))) (q (q (q (w 0x83c1b88bcd0c12 0x48a005c60b10aa 0x4c23a8d6706b2 0x18240068395047e) (w 0x2eb207cc60b06e2 0x2f5c0ef80f9085e 0x17e444688bd0016 0x2f34328820f0566)) (q (w 0x270c3fe876b03e2 0x98434687fb12d6 0xdc45bb85b50826 0x11418785608017) (w 0x9a415582051abe 0x3e61c78cbd03be 0x48e0f88b531799 0x194445e80f90769))) (q (q (w 0x200c37281f1179a 0xdc409186b112d6 0x270c0058081175a 0x104c2d9868d0ff6) (w 0x2e2fc8b770b6a 0x3e63048b5307e1 0x48e50c8a370911 0x3e45d68081041e)) (q (w 0x27cc0f88bcd1646 0x11d43fd89d51386 0x1f0411f85290aee 0x16cc1c7868d100a) (w 0x2c145d6417b96ee 0x5ec0d3c53d0a86 0x5ee11f800b16ee 0x8fc00581a716ed))))) (q (q (q (q (w 0x10cc446879a8017 0x140c1e284810b92 0x14bc4ef81470a0a 0x130c40e414780a2) (w 0x34b415580110d3e 0x182c37a830f1abe 0x3084312856110aa 0x51c2b1807500f6)) (q (w 0x1824328806513fe 0x280434481f1179a 0x200c51f87fd0efa 0xe3c34687fb1386) (w 0x2ddc2da84130b66 0x5ec0098169047e 0x48a0a3c00b04c2 0x2eb4040820f17d6))) (q (q (w 0x2f3411f800b028e 0x1f043fd89d503e2 0x16cc1c7868d100a 0x4ec4b2400b96ee) (w 0x2c00682548247 0x19c4234806e8017 0x7e414f821f1aee 0x14cc07c41478026)) (q (w 0x2eb42a483f3139a 0x12bc28a80c882f7 0x11d40bd838f14d6 0xd1409a8147012a) (w 0x2f3415d836112ca 0x2ddc005824503e2 0x28aa0a3c00d0be2 0x158c2428bcf0c16)))) (q (q (q (w 0x2c8c03280b317d6 0x25ac4ea85170f82 0x1fec40289f31386 0x15245b789c90d1e) (w 0x357c5e68bad0c12 0x340f881470167 0x5ec1d5838e828f 0x51c1c3801308ea)) (q (w 0x2c12281f1179a 0x51e00685f116ee 0x5ee5d688371799 0x1fec4b58cbd0c65) (w 0x83c15983770d1e 0x83a0d3c1f1179a 0x7c4006814702f6 0x1b342678564828f))) (q (q (w 0x127c56580a682f7 0x51c11f829f0ce2 0x17c4005817b175a 0x174a053cb77048a) (w 0x2eb4053801308ea 0x17c40a3823f02f6 0x29e005860916ee 0x1f045918c2d01f1)) (q (w 0x1fec40289f31386 0x1a2c07cc5430a52 0x2ca0a3c1f1179a 0x270c0d383890246) (w 0x29c0f8868f0ff6 0x2ce0a3823f0d56 0xd4411f860f0cd9 0x2cc5d6800d0d9a)))))) (q (q (q (q (q (w 0x29c0058b770be2 0x158c5d28d5e8017 0x15341b8837d0246 0x258c35786b1041e) (w 0x3e44ee89c3047e 0x5a430487fd0ff6 0x29c0f88bcd0d16 0x2c31b8bad0c32)) (q (w 0xc446af400b96ee 0x29e00589ad0b9e 0x1b246b8848d0739 0x2cc05380c48167) (w 0x16c42f886c90cda 0x2ce5bb800b135a 0x167207cc7a7005d 0x2c4d681f10a92))) (q (q (w 0x26b45f78d56828f 0xc6c0a3417b8016 0x158400589ad02f6 0x13dc5034147975a) (w 0x51c0d3cd5702f7 0x2c4d680a7018a 0x2ddc36780b316ee 0x69a053c00b135a)) (q (w 0x2c4d68b770d9e 0x7c407c8bcc8167 0x3e441089d281f3 0x186411f80b30ac2) (w 0x2ddc0538637175a 0x3142a483ea8167 0x914188822101be 0x7c40538637175a)))) (q (q (q (w 0x355c5bb800b135a 0x29e00589ad0636 0x29c2b0817b0b2d 0x2c4d680b30d9e) (w 0x14bc5d1400b96ee 0x29bc1938b38814f 0x1dfc281816d016a 0x13b424785710aee)) (q (w 0x1a94125877d097a 0x20144ee89d50f82 0x14fc29487fd0ff6 0x2d64fd88668167) (w 0x97c5098c0b0065 0x9940628081122e 0x1d6c1018207105a 0x270c4fb87c10dd2))) (q (q (w 0x219c3e287cd0f9e 0x23dc1418045038e 0x2fbc18888e51216 0x234442088a90636) (w 0xc7400589110d9e 0x1d8207cc3090067 0x14a425e835f0ba2 0x20845a986f2828f)) (q (w 0x330c06241a79026 0xd541a280c483e3 0x5841a4420f869e 0x95615e8686843f) (w 0x1a1a0dbc529036d 0x2e52130c105098e 0x1964330824104d2 0x9960058b848483))))) (q (q (q (q (w 0xbbe1ad87431921 0x2b244488859029d 0x1a8412585110a86 0x1ef440988210d4a) (w 0x4c68985e4829f 0x4f40338521194a 0x131c59b8c6506d2 0x42a033c2c1184e)) (q (w 0x162417a4327898e 0xbd62638c65064e 0x186405f8c8f096d 0x25345a0889f0572) (w 0x1494514810b001a 0x2a0a085c4c705ea 0x19e08580670a6a 0x2ddc4a28a5f1421))) (q (q (w 0x71c1888c3a8217 0xc6c47a8525152e 0x344a689490af6 0x7dc0be82f285eb) (w 0xa6c206874502a6 0x164435186a10626 0x28fc4b587bd153a 0x2cbc4fd89dd1616)) (q (w 0x44c38a87190e26 0x13dc25588e1008a 0xf1c26b80cf0452 0x2ddc48b81bd098e) (w 0x218444c8611009e 0x15ec18d88f51192 0x24c44a4861f0c3a 0xbd4006894d0b6e)))) (q (q (q (w 0x25dc69d874482fb 0x27ec3e087e50536 0x14c429984ab0f9a 0x219c1818c3a83ef) (w 0x2324430889903ee 0x187c30e831b11ea 0x8a6006894d1292 0x103456484e70225)) (q (w 0x205c5978b270f82 0x1141148a631026 0x33c27b84ab11c2 0x13c26383c709ae) (w 0x252418d88f50c22 0x344a685b71262 0x24ec1f4817d05ea 0x25342db89310bea))) (q (q (w 0xe4466c417d9292 0x2ddc2db808e8453 0x144410c8978811f 0x2ccc0e287c1153a) (w 0x150c0a7810b102e 0x22445bb852916f6 0x23c449f88c110b2 0x189c31284d9125a)) (q (w 0x16dc2bd808f0c36 0x1dbc00f408f8b72 0x31409285450a52 0x1be200fc619082e) (w 0x2a7435381c506b2 0x7c3e2880d1422 0x1aac31587df0106 0x224430c8417018a)))))))) (q (q (q (q (q (w 0x7e29488c110b2 0x1df437f83290d4d 0x1214206879113ba 0x14a42508541085a) (w 0x168c3b487c48107 0x9d4188890310ce 0x24fc041801f042e 0x11430c8417018a)) (q (w 0x14a41ea8afa803f 0x42e18888fe8107 0x31400f808315a2 0x236200fc619082e) (w 0xf5400b4083863a 0x1364041c0830a52 0x7e0478b77003e 0x2ccc583831111f5))) (q (q (w 0x24b449480171026 0x7e2bd85b7003e 0xf744668cbf0481 0x278c58587c1063a) (w 0x14a440a8817152e 0x23a42bd80170956 0x20e445088f111da 0x2ddc2dc85b7003e)) (q (w 0x24f45d783da803f 0x31e2047c9451256 0x7c047412581ee 0x1a8200fcb770b6e) (w 0x53e00689490416 0x24d4263869b09ad 0x2ddc601814f0a4a 0x7c2db8611009e)))) (q (q (q (w 0x82e1888902829f 0x69c105421990ce 0xc2448982191666 0x23c446088591122) (w 0x5f40a7861b0b72 0x23ea00fc01f001a 0x23a400a890b08b6 0x5649689291256)) (q (w 0x53e14886070625 0x188431185490e89 0x186c45e8855111a 0x169c341837282fb) (w 0x754213866303e6 0xea427984c71906 0x14945d781d597de 0x24ac184854904f2))) (q (q (w 0x3141ae835b02fa 0x2ddc0e3887704be 0x186418d88ef0c22 0x21544468623003e) (w 0xc4461d83250c36 0x24420bec49d0d56 0x14c46b38b530612 0x2e944ba800b0d42)) (q (w 0x1eec3dc89dd1386 0x188c1888c3b02fa 0x5f6355861b0c42 0x82e2c285870115) (w 0x13c20bec31d02f9 0x2b143d380610832 0xc2448981a701ee 0x230442c88910c32))))) (q (q (q (q (w 0x1aac6478c3b09b2 0xc440be801f128a 0x1e942e38d2882fb 0x8a4489802f150a) (w 0x12f420b80c5017e 0x24fc29484d90a7e 0x25341888619001a 0x98205fc94502fa)) (q (w 0x7dc54b42198592 0x187c30e857b160e 0x105c4a4889910c2 0x71c30c8877018a) (w 0x10ac04741f7850a 0x5f40fb84fd0a52 0x23e5bb81c7017e 0x23fc47b83f509f1))) (q (q (w 0xc4411480c5187a 0x7de30c800d082e 0x241a130ca77122d 0x23c0fb82798622) (w 0x8a400a408f82fa 0x1864498800d0622 0x14fc0a341f782fa 0xc4411488ed0eea)) (q (w 0x23d42f9800d082e 0x5f430c808f11de 0x20a047c1f7017e 0x5f404788e1001a) (w 0xc6c18e81f7017e 0x1e9c1c184e88107 0xd7c40982b7056a 0x23e29f8b7b028e)))) (q (q (q (w 0x31420b831d1835 0x51c40982b30f4e 0x14fc25e861916fa 0xffc430808e828f) (w 0x51c5f786cb097a 0x1b2c5f78932811f 0x2fbc48641479286 0x24d20fbc9170d96)) (q (w 0x23c4a486cb17de 0x20c0be814703ee 0x7544098b66811f 0x184461d85bd03d2) (w 0x6f4279831d0622 0x23c0068949122e 0x20c0be801f0c32 0xc6c5bb8309017e))) (w 0x3f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(5,1917037),(6,2089179),(7,129758144192687),(8,6247170340830797850856372251525124),(9,13825851550),(10,594281949061111223888777642056),(11,25502294107),(12,981874339568910491),(13,107214598766743),(15,136905305702511),(16,1080980471285186728),(21,131957099798588),(22,188186834760201105790816354310),(23,188022595706905),(24,15906611389),(25,9187564044874709123126),(26,188579666862087),(30,208914390679629),(31,12618833999395054362644),(32,162739801882641),(33,508967238280896585),(35,145140366901257),(36,145140367032329),(37,11275534473),(38,13423018121),(39,129758010237125),(43,8855274923878597517424),(44,414364154624098324),(45,15089778950057228369924),(46,1715923138765963289),(47,11476992165),(48,1396146124611698710),(49,1540300897052647497),(50,210015244501039),(51,8855495621703835770992),(55,13691617436),(64,17114734779),(66,819753550150434983),(67,208914457518133),(68,8043618184631350411284),(69,959373385405841557),(70,8855491117548277809188),(75,255943100211847720779724360998503375313814477254737924),(76,140203907702971),(81,69823686492182),(82,8781713157805590405283),(83,208913316618269),(84,1396185707433091110),(85,13020446739),(86,9150665994297548857451),(87,1396148323769171990),(88,1148550411298611363),(89,13909335977818562592772),(90,229255355473961),(92,10404224894390134603803),(94,130869245464505973024653331),(96,106663500800149),(97,1153025970023145505),(98,16711630906),(99,124257028997271),(100,57430913249739798144680103),(101,1148547111153352890),(102,63475763668198435427893396),(106,1243008891927830546),(107,8634076146023964139674),(108,873787398689071253),(109,188021991727135),(110,959373384130699413),(111,139650057699387),(112,14295916706),(116,8338874188302630027459),(117,193520355352645),(119,208914390360109),(121,8671014674015343460510),(122,136903023509662),(124,1121528814071619638),(127,119998506065966369440251928),(128,89620802109591),(129,140203572158666),(130,136903896236219),(132,544964695325745172),(133,136903828127796),(136,140754603040951),(143,69826371084310),(145,986392784549617823),(146,1540300897656430617),(152,8117553796212875059357),(153,873801142919995547),(155,873801142920011931),(156,579423041849166354041236054175),(158,986394983572717723),(159,69825095778326),(160,70730351792736861527957666),(162,188022797180995),(164,9777116656828877504516),(166,819750800968704165),(167,1657386790178627625),(170,8855274923878597394524),(173,38884422113923827013649935588545216664),(181,188023132897350),(183,1396146124410331167),(184,520009945263102336607190717095668625752068),(185,594282251587804125060950196421),(189,1153058409979486361),(191,33852800861986789043453958),(193,67405768890801585246396594),(196,74961518342881623808704693),(201,63477776521375401448801641810792480774),(202,819750801170038951),(203,1297054836638056472),(206,28685292827509674815923575552947507181664432521234),(211,8518926503855319409912520997126148),(212,131955623403612),(213,1080961229026320552),(215,1062978719441445059),(217,132506923630758),(218,633898146676455134712823234731),(219,208913316618285),(220,71032730672951778725888163),(225,66498779337643690846019736),(229,1541591888941272553707278082113540),(230,1711499812279844956),(231,130857454583847),(232,1630372891680661578),(233,94569275629730),(235,9150422829054728962068),(236,14020606488587319853236),(240,75263639117312591165358229),(241,1324083581899038754),(242,1324087980348203042),(246,1387137824704372755),(248,1121498573877608575),(249,819750800968704162),(252,14966964382),(254,25501802541),(260,909835989534924979),(261,124808865423509),(263,9187334330504500977717),(266,572011034853228594),(268,1121520566727622843),(269,1342104578082299938),(271,7010605014608973611157),(272,136905372639433),(273,107898658781167084682641433),(277,1058459173606678686),(282,1896077569556914217),(283,508966137829744713),(285,140203907702991),(286,1342130966160039973),(287,128657491075162),(288,61146779985810572598452726305787084804),(290,16175194270),(295,3113037),(296,9372063014658963218558),(298,124258908389557),(300,71939646488674623858999458),(301,130303403532450),(302,14228111443),(303,59377654865956),(304,93701122785847610261684249),(305,1769969080590188548),(306,195728774094916),(307,9445651802879423676575),(309,127554489802823),(310,6369414459848786694579663816376346),(311,25501851693),(312,14094645607625941917732),(313,14094708658021262073887),(316,139654687866932),(317,837753097467387927),(318,14094456522966945349726),(320,927846538142900386),(321,12214591542),(322,8456454161),(323,8560307172580884021410),(325,1148479484744908854),(329,1369121227842879528),(330,1369155862660497452),(331,1369155862660481064),(332,115758816687716191296962619),(334,8892393620595224207441),(336,8633950029289935356063),(339,1085496718383489200),(350,13020602547),(351,4685896378171135549465),(354,229255355588658),(356,13020651699),(357,8121057371),(362,74961518342876125981769876),(365,12618072897658319986713),(366,136905372819654),(367,1067482319874113739),(368,14698569890),(370,76775645036654204500164774),(373,1062978718233223331),(375,1711537189835677741),(379,188572821504050),(380,113262516986030),(384,8228198220861722239142),(389,508966137829752905),(393,1657386792527667248),(394,16040943774),(395,115461787800152708001693806),(399,68312536875834223799582878),(406,3984920108869878431818),(411,1116992771199557683),(425,1716007812100775998),(435,1058449279075770522),(437,63140905945606331469744279400877178884),(438,572017633064091710),(439,59379936886864),(444,1720444884227678255),(454,13825990839),(461,69826371223643),(464,71939757254718455763452074),(466,1062978718837366954),(471,572019282264277054),(473,65305546098163960627262069445190795268),(478,132507192090782),(480,1878046129221296178),(487,8892402629447102455981),(489,1071985917353828522),(495,1459208065542299714),(499,112163609419970),(500,9371927843440035725385),(502,16040845470),(510,113263121064130),(512,12986931216838931570757),(513,8855509141298811019459),(514,14228611241),(515,23575750731575332442406918),(516,139649251500085),(517,1541619128760588146333754964705284),(520,544997683627630624),(523,140204444598459),(525,139652607492179),(526,17780270328602092265278209970992627716),(527,140203773485214),(529,72544109439017634902868104),(531,8634062633576015929516),(535,7748194939218750526739385363333126),(538,900812289283104805),(543,1058470170803429546),(548,1085495066834026654),(551,3984938117768413618217),(557,3984978655112862277673),(559,1648379043718709279),(560,999919528095088794),(562,72544330885527007770771653),(563,596758434229925215344109568175),(565,77380144857964063674138800),(566,9150639001840064069724),(569,52177918696914427649436388845980712978),(572,1657386792527847503),(573,195720317820963),(574,69822948220969),(577,16107044959),(579,117572131562575955409108998),(588,127558517121190),(595,66527634874418),(598,3925083617061781419952412678152535570640846852),(600,1004406083547447455),(601,114912791199944),(602,127558516859051),(603,572017632124567612),(604,38387564232380471254048809),(609,14647124667723489001476),(610,1414162722144469018),(612,1396185707433091097),(613,124259109585058),(614,8671014674015343419550),(618,8670987645269411512482),(620,136905304703000),(626,67103500542409780936212632),(631,1080994767620882541),(645,103366643867802),(647,614082642533976425750927908933),(649,1720568580225597471),(651,227057674412063),(655,70729171052474814881349786),(659,1585318751988457545),(661,27985322075),(669,62128514326553),(682,1720444882751307807),(683,1607811458002092040),(684,1720563082667376671),(685,69826572542025),(686,544994384287326263),(687,17047478490),(694,8121057340),(699,23623073809),(716,112162736890010),(717,1148554810352058526),(719,170982581428279),(720,69822948237337),(721,1414164371814653994),(724,140203504746662),(734,1144016572014461054),(735,120408604213307),(736,918838790138970266),(742,208914793062453),(749,990912328639307975),(763,14094645607626344620073),(769,202317723713613),(776,16108069098),(777,71939757254703061325463722),(809,918837140468826260),(811,34156213174257078814285865),(820,9371630605861944369161),(825,8080633281519486935193),(827,8781713157805590569165),(831,13624737989),(843,9187527991886756577440),(875,14499438098204019703812),(876,14351918195407746891782),(877,14647012050793696116740),(878,14794631044877875544068),(879,15089787958356128956422),(880,8338874191051476205763),(881,113813078073507),(882,3481897),(883,1657386792662171721),(884,3547433),(885,113263322398919),(887,3252489),(888,132507057873052),(889,7707630119709252583934787307225092),(890,14610163604140780027908),(891,8117540287063797620936),(892,14942204997467551956996),(895,3416427),(896,14610172612439680614406),(897,231453774987314),(898,3514711),(899,210015244394575),(900,3514715),(902,1747423596542001192),(903,3252501),(904,162731278016529),(909,119860995547231),(910,116560313516069),(911,3186971),(914,990912328639266975),(919,3186983),(921,3252519),(925,3449129),(930,479136349876861461947115259306474276438020),(937,3449141),(941,3547445),(943,1873531533538009113),(944,486442642000461874),(947,3547447),(949,3416379),(950,572019280586596425),(951,3383643),(953,188185324230183448801647394820),(954,102266796671027),(955,1396207697397170198),(958,3416411),(959,229254751731762),(961,3219781),(962,3252549),(964,3187015),(966,124258908332213),(971,3514697),(972,3187019),(979,3449175),(980,7379206587923457818631),(987,1058450378587398298),(992,3514721),(996,140204444573918),(997,3481957),(1000,3383659),(1004,3187055),(1009,1724940787072729168),(1015,227055728476210),(1023,128656686538949),(1024,13135541006139197554724),(1028,1071985919098699949),(1029,1058466322244468931),(1031,10805797016),(1032,1711487717651939436),(1037,414364154624098340),(1038,562167573919715774491444159240730038108166),(1045,544968543952085028),(1048,1153025970023932053),(1053,8458032229392571431407925252628496),(1059,56830784941254772807666778495619842070),(1061,1148548761762881719),(1065,8855509141299683492042),(1067,7018411948854286449054533474811925),(1069,119860593516741),(1073,210015244001311),(1074,63478344985927295086000614549741420548),(1075,195720250826793),(1076,1396161518982586406),(1080,1144016572014460980),(1083,62126366826537),(1093,72544330885527005354639528),(1095,981884784526180375),(1101,8043753310768959422660),(1107,140202632265903),(1111,932356736383549611),(1113,119860459299015),(1117,981897980142665818),(1125,71335294344902343740719266),(1192,66525956980758),(1193,195719647174733),(1194,1071986469458452675),(1195,66527030820914),(1196,3121509),(1198,14462598659850004201478),(1199,1582191371073917402547305542893572),(1201,1720444884026351671),(1202,104466155479194),(1204,2809977),(1205,3383607),(1206,3088695),(1208,1062978719374139562),(1209,14351864145614343290884),(1210,208914793013293),(1211,14499483139698522718212),(1213,8781708649255677542556),(1214,986405430141468826),(1215,15772303538),(1216,3468303168071438483481),(1217,1396149973036711961),(1219,66524413337641),(1227,199018987479114),(1228,132506923385002),(1230,1630365194897940522),(1231,1071985917487964323),(1234,169328750534692),(1235,4685968424769788723238),(1237,2433145),(1238,136355146301549),(1239,169337273360389),(1243,18790686725),(1245,25502113852),(1246,3088753),(1247,66527701794852),(1248,66527030706212),(1249,3383679),(1250,572023679438250039),(1255,3407993),(1257,210015244632155),(1258,3383639),(1259,210015244476478),(1260,140200283381914),(1262,3416445),(1263,8120926268),(1266,69827109306430),(1268,945882304302586260768028016670),(1269,8523817022),(1270,855787295844245658),(1273,3449209),(1275,3514649),(1276,4464440851152175808532),(1277,3416421),(1279,69827109437534),(1280,3416373),(1281,208913316667445),(1282,1720568580225490976),(1286,58487938588842074040215266024526757892),(1288,23891632164),(1289,25636626494),(1290,1148521271623344282),(1291,208914793062445),(1292,1540282755714572313),(1294,1387138925356941332),(1296,1261042532360593416),(1297,1414164371814653978),(1298,1585329197550215200),(1300,121510733455532),(1301,4259921471595009711509078536024762669326188548),(1303,544997684701659209),(1304,1148554810352296158),(1306,8670969634171584471212),(1308,210015244214327),(1309,1711563576638349353),(1310,12619032164378748715077),(1311,3481929),(1317,188023938105423),(1318,1071985916682657955),(1322,999920078253891738),(1323,104465886896278),(1325,8121057372),(1329,25502244956),(1332,25636626542),(1333,132505044328614),(1335,14315015698961427202052),(1336,1071980969618620585),(1337,7181082669),(1338,12101964941685715771400),(1341,269893900405549592242462785540),(1343,8892402629447102578844),(1346,3615985221895981555737),(1347,2974053),(1348,8892402629444485013660),(1349,210015244656747),(1350,25502244924),(1353,130305551278274),(1357,1751945887061426180),(1358,195719647043657),(1360,210563725279268),(1362,1720444884228071518),(1363,13691756731),(1364,66527702040612),(1368,66527634563113),(1371,1540282755110592537),(1372,14094708658021262049311),(1374,117572721930475793989894150),(1376,572019282465882185),(1378,3449143),(1380,1585329197550370889),(1382,544997683627786313),(1385,72241988714110318246510746),(1392,209465488818270),(1393,572017633064108124),(1397,8121098332),(1398,136903762018504),(1399,140754603065503),(1400,8117526774615043907737),(1401,1058467972988494019),(1404,14094344355),(1405,208914793455708),(1407,124258908299445),(1408,27985281115),(1409,180325209153544),(1411,1603343596931948585),(1412,131407411396759),(1413,3481969),(1414,1071984269830987939),(1416,1711570176124502061),(1418,140754603040990),(1419,1062978719843958959),(1420,1720444884227645487),(1421,1153024870512328767),(1422,202317723713616),(1424,12684566620),(1425,28186492957),(1428,140754603040958),(1429,16712081624),(1431,3449113),(1433,3449189),(1437,17114734814),(1439,22951976982),(1440,129206912049330),(1441,9482711950605160300746),(1443,1751954682080706564),(1444,8634080632029593223327),(1445,17114734767),(1447,38387564232380472663433271),(1448,210015244214303),(1449,210015244181535),(1450,188022796754963),(1452,11585127268431583174682),(1455,14631469149),(1456,14631469139),(1457,16107864173),(1460,103371791337882714293026871),(1461,1058450378654703779),(1462,208914793455676),(1463,8523817070),(1464,1720444882952609847),(1465,140203504943294),(1467,16108044397),(1468,25703579708),(1469,25502253147),(1470,208921840746604),(1471,572019282465882160),(1474,195720318378052),(1475,71939425087204546068152482),(1477,1396146124410462255),(1479,188188649182078809048271159300),(1480,66498890031626628566835352),(1481,208914793455707),(1482,188181697009966716149051817988),(1484,188025011920966),(1486,25501851677),(1487,130857655910566),(1490,25501802525),(1491,1603421121025130564),(1493,115461271264297046370148446),(1498,8338932739496235008195),(1499,995399983804268701),(1500,71939757146614470708412578),(1502,77378263064861623882858652),(1503,66528037584932),(1504,842270998262964375),(1506,122606352302232),(1508,10920801280799883427865),(1511,1540282754305286169),(1512,279798931323641768027426439172),(1514,136354072559709),(1516,17047437407),(1517,8117526774614708166811),(1521,188180185373013794954013704196),(1523,4685914399168258334775),(1524,1270046982970499095),(1525,23623090193),(1527,140754200207561),(1528,98966449619093),(1530,21103076649220553042591711637287256068),(1532,13135036635968764207157),(1533,1396185707433091094),(1534,25502294093),(1538,89471357580218671389024264),(1539,209463274078288),(1541,193520355352649),(1542,92362533806097),(1545,14093884491596361588791),(1546,132506923630790),(1547,128657827389637),(1548,1603340845535633449),(1550,14316384831183379365892),(1551,12101424440460393652249),(1553,115465550999020521906536510),(1555,129207314702514),(1556,7139640941020871595131666516082692),(1557,1657386792661655593),(1558,1720568580225597519),(1562,136355146301539),(1563,162730472669201),(1566,128654940856372),(1568,91889283267630803605291016),(1570,1630372891680661546),(1573,188022797148227),(1574,229254751805490),(1575,139652272644191),(1576,188022796804115),(1577,1720444884228071486),(1579,100063678734341),(1580,193520355352608),(1581,118479416146543790858043398),(1582,106396097874054522259865624),(1584,12765570287405265018909),(1585,129206710657187),(1586,129206710624419),(1590,1720444884227596335),(1593,14094370921041806483550),(1594,1896077572711030825),(1595,24696987665),(1597,8670960626971926872218),(1599,74962256307203669542961260),(1600,1387141674135920659),(1601,14094393507),(1602,1396146124410445846),(1603,8707921672961711890605),(1604,1657386792662163504),(1605,196271349309547),(1608,1387163115082653732),(1609,1896074820777844772),(1613,855786745484386458),(1615,1540274507968077849),(1618,990912328840634522),(1624,195717969240100),(1625,1004406083547381919),(1626,544994935116832809),(1628,71637525696216612669448346),(1629,927844338582708382),(1630,14094708658021262049327),(1634,66527701721141),(1635,1261038134381191188),(1636,210015244656719),(1639,855786745685754026),(1645,23891640325),(1651,3137883),(1652,1878060973500547109),(1653,140203706269879),(1654,139654620708959),(1655,56217854791930927072509980),(1657,8781708649257691111597),(1658,206725233705086),(1659,13135468926553383272468),(1662,837759151493054619),(1668,1148554258247311480),(1671,878300893853974677),(1677,131957301944492),(1680,103375185223521609693282326),(1681,9372026955621683495024),(1682,208923317321788),(1687,93701122785870700609863702),(1688,8781708649257691013290),(1689,8191340772507579359426),(1695,15705210979),(1696,67103537305263849730162838),(1697,128106930692293),(1698,8117553799512148492474),(1701,837768498012176421),(1703,18791727109),(1704,918833841732616340),(1705,9372062984418702459000),(1709,124259780911270),(1710,208922914488380),(1715,579387977797812130688010534940),(1718,115460667695267),(1719,16108069021),(1720,140754602934459),(1724,572016532612694076),(1727,127558517121227)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474132 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9c5998b0704f1 0x3512041c5f50dce 0x10c4004821b0642 0x16c25287470f3a) (w 0x322432c84290df2 0x1f944cb899d1856 0x2e143e289fb0fa2 0x24c427984d707ae)) (q (w 0x131c18d88f50106 0x250c29285330a62 0x218400f801714c6 0x25342fa893b1192) (w 0x1b9c4a640839292 0x20c63a8812811f 0xc444838949129a 0x20c18d88f48107))) (q (q (w 0x2fe15587768107 0xd141cc83970025 0x17b424a8446828f 0x25ec1b3417d8bd2) (w 0x6f615d84d5045e 0x136a0c2c1850031 0x34436d40dd81ba 0x15fc1ee86f505ae)) (q (w 0x30640a78ba50cf6 0x1fb43ac8cb10b22 0x18040e387cd102e 0x160c405821883ab) (w 0x103c20683d707de 0xfa406281d50f2e 0x2534255860110ee 0x11446488611132)))) (q (q (q (w 0x7de1f782dc83d3 0x25ac13082c10b79 0xaa40ed82030e6e 0x160c2d886870366) (w 0x23841668931008a 0x131c47a81c7063a 0x23d418e88e103d2 0x106c27442199262)) (q (w 0x7a40fb821917b2 0x24c447a831d11c2 0x16c40d941f78e0a 0x1cfc101c20303b6) (w 0x1140e381e903ee 0x23d418e88e11262 0xb4c1b880c283d3 0x3dc1558983022a))) (q (q (w 0x81c14686cf01f2 0x25ac4fb86e90eb6 0x219c3e287cd0f9e 0x7a40418949038e) (w 0xc744708931008a 0x30e13c893b11ea 0x7a634383f70591 0x30c2db8309050e)) (q (w 0x2dac07080830b06 0x24ec5f783a90762 0x241c0618877018a 0x20c4a688f50622) (w 0x20c110893a8107 0xb2434340838186 0x23fc23e891c8187 0x111406641f791da))))) (q (q (q (q (w 0xb840b281610262 0x1a2c4de8660819b 0x1c940fc851a8263 0x14c41ad8b8e82cb) (w 0x1a84351857d0a66 0x25a10ccaa90b2a 0x14c4182891701b6 0x19e433d857d15d6)) (q (w 0x72446488611132 0x159c51e421b8382 0x14c437a82410f0a 0x45c18c88e08453) (w 0x1241ef8c4b0ad6 0x1bd412086ef0f0a 0xffc58588c910c2 0x9a4386426183ea))) (q (q (w 0x3ac098854b090e 0xb4413084530c06 0x86c2c782290d52 0x7240fa8b0b1132) (w 0x232430083ff0432 0x14cc354421b90c2 0x86c47a426186ba 0x23244308219038e)) (q (w 0x9841ff89fb129e 0x253430089dd120e 0x27544b588030ffa 0x20143e089f70ff6) (w 0xa3c098421999ea 0xfc23c85670db2 0x6fc1ef8a9b1896 0x1bd411480cf0f0a)))) (q (q (q (w 0x14c412384df14de 0x2bac35185250a66 0x163c1eb867311c2 0x23244308899177e) (w 0x18045bd8943098e 0x34844a8403f87fe 0x29bc016878901e2 0x4b2016c2470396)) (q (w 0xd5c05e84ed02ee 0x2d1c02d80cf01e2 0x1e043c384df0e3e 0xb42ca880107ae) (w 0x14cc2988af111c2 0x15f457586a30a4a 0xfc33c867b0afe 0x22641ff8219059a))) (q (q (w 0x201c4a788c910c2 0x27544018b0b13f6 0x131c40289f70ff6 0x1ff44ee8b7b1286) (w 0xb64a6860119ea 0x252429281730311 0x131c2bc857b15d6 0x1ff44ee8b7b1286)) (q (w 0xb44a6860119ea 0x143c2c7403f929e 0x250c26389fb007e 0xb43fe89dd16f6) (w 0x25343008cf5129e 0x11e40cb8a24807f 0x71c31681ed00fe 0x2e543ec8b470e52)))))) (q (q (q (q (q (w 0x25d42988a6f0dba 0xc4c134857b15d6 0x2a74120407f8c02 0x98403f8bbf196a) (w 0x12ac047803f120e 0x218444c802d1262 0x27ec300894f1192 0x2c2c3fe8a0113ba)) (q (w 0x33d440287c11006 0x1482016c93b129a 0xfe1708141182e 0x3403fc31b0105) (w 0xf8468784dc8107 0x2f61df83c0811f 0x2faa078c00d1111 0x1a3c40287c10a92))) (q (q (w 0x21a096c4fd050a 0xab44d28c4d0b1a 0x277409688b91402 0x5063008130825b) (w 0x28044d2831b1819 0x17a2096c12d118a 0x18bc36785b1036a 0x17346ae89370b06)) (q (w 0xd5419080870be2 0x1f4095417393ba 0x26946408197847a 0x244c5ac83770b46) (w 0x1b7403387470e46 0x26ec299893f0df2 0x2a3469284d910b2 0x1a9422e85cd03fa)))) (q (q (q (w 0x28044ee8355010e 0x19e0b9812d0ed6 0x65a0dac31b11c9 0xddc5f385a30176) (w 0xdec10e85a2832f 0x3194055812b00fa 0x147429e8197036a 0x1d1c391826d0242)) (q (w 0x7042c686f90dba 0x1dac1568027038e 0x11745d289bb025a 0x5cc26381fd0b8a) (w 0xd543528525035e 0x2ae4ee80870be2 0x126c67e823107a5 0x1b40b2897d0e4a))) (q (q (w 0x19fc2338d3300d6 0x136c02784f307ce 0x2ac16c80cf09be 0xab419084c7035e) (w 0x17c403381731402 0x2c1aa86a50a4a 0x2692033c9dd010e 0xc6c47640ab9402)) (q (w 0x26ec03380ab038e 0x24fa033c9dd06aa 0x19c03f41739406 0x17aa0cbc00d00cf) (w 0x168c0fc82130926 0x6d635f8371031a 0x84c2f584930b35 0x1afc1b8818d0b46))))) (q (q (q (q (w 0x72e3648a310c62 0x5ca0dac1b50d79 0x1dac2f881cb0c02 0x2774043800b032e) (w 0x26ec49f406780ce 0x27741aa80870c02 0x17c43b581b482e7 0x2774043800b0c62)) (q (w 0x5cc366800d02e6 0x68c2624173801a 0x257a0cbc4ff0986 0x168a0dac89510ba) (w 0x65c67441cb847a 0x1a94043876b055a 0x7e20cbc9dd06aa 0x65c37a4219994a))) (q (q (w 0x1174013812d0a5e 0x21c12483550d4a 0x6720cbc0ab13ba 0x1dc00289bb151a) (w 0x5d40e540038006 0x9b405d812b00fa 0x1c8c3b582ad151a 0x9c37c87470dba)) (q (w 0xd54352845d025a 0x2ac4ee80870492 0xccc1bd812a800b 0x1400381a3065e) (w 0x16343bf8003032e 0x1b7437c87230e8e 0x9c096876b055a 0x1a9422e80ab0492)))) (q (q (q (w 0x14cc4ee808706aa 0xe4ee83550d4a 0x288c0d184ff0009 0x1a94055876b0b46) (w 0x2e7203ec9dd06aa 0x68c23940bb93ba 0x1dfc03e8005000e 0x117436e858d0e46)) (q (w 0x26ec04386a50492 0x1dac4ee8355055a 0x2ec0558027025a 0x1e6368292800b) (w 0x27dc08b830f1139 0x50203ec691100a 0x16ba055c09f0142 0x28431785b314ea))) (q (q (w 0x230205dc5830136 0x8140ed80bb0156 0x1a3440186e5147e 0x1fa055c09f0136) (w 0x1f9c63b40bb8a92 0x4ae18888c4822f 0x1cec08b41418156 0x23040fa81410082)) (q (w 0x10605588c50b62 0x2ae46289ab0e21 0x6ca08bc1db0365 0x26c10041418082) (w 0xb7a0cbc1c7013e 0x26642f486f1026a 0x1ce409688ad0696 0x160c0a081db032e))))))) (q (q (q (q (q (q (w 0x506020862f114a 0x65c45680050e71 0x26641e881db0592 0x6760208c150366) (w 0x4b4456836512f5 0x45c0cb412d8e72 0x160c0ce8141025a 0x45e31788a50082)) (q (w 0x200c34683091189 0x6cc0ed81970dca 0x12d40d881f30082 0x1042c181f50366) (w 0x1c42020c117114a 0x198445287e70e76 0x28402088c10c02 0x3dc08a4041813e))) (q (q (w 0x131c5798254822f 0x149429488b9116a 0x1f045f585770a7a 0xc44462868b100a) (w 0x296a020c0410b06 0x2c2b6412d8016 0x50602082e7069e 0x33c04d809d00f9)) (q (w 0x1f9a03ec12b0282 0x230400f865d18ea 0x45405a87148257 0x26c04e80f901ee) (w 0x1cc03a80511ace 0x4ac029805500e2 0x27c050831d113a 0x1c46b385f9116a)))) (q (q (q (w 0x1d402a807300a2 0x27e02088a500a6 0x1f445280ab00fa 0x1ce44fd8a1080fb) (w 0x1440388d67186e 0x14c03a805500e6 0x106020807d0376 0x22a404d809d022d)) (q (w 0x1a3440289f70572 0xc4444e88c50082 0x2ac04f8041861e 0xa12020c041114a) (w 0x1f045f5853f0a92 0x1ba028c68f100a 0xc6c45040538266 0x10602888c50082))) (q (q (w 0x10401181490091 0x258c14186ae8047 0x4bc21d806e8093 0x1461178227026e) (w 0x18a202ac0f11131 0x25dc20587db151a 0x2c8c43a81fd1302 0xc74534886d0622)) (q (w 0x27743de88211816 0x13c405187a50f4e 0xdc413803b0a92 0x1ec03c803900ee) (w 0x19c43e40718082 0x1e94188808110ea 0x222425e853f09d6 0x22440388899001a))))) (q (q (q (q (w 0x13aa033c0370076 0x222425e853f006a 0xffc01b803b001a 0x15243d4403580ce) (w 0x19c1ff80370076 0x15201ac0351132 0xec2788b3f0a92 0x260443c4037806e)) (q (w 0xec18e830910da 0xe644c85490072 0xe601c831110e9 0xe43658bef1109) (w 0xda01ac0351102 0xd601a889512d2 0x64a01bc00b16f5 0xe601a80651646))) (q (q (w 0x133201dc2770355 0xe8202ac5bb0b06 0x248a033c5ef0926 0x61c1f64071866e) (w 0x1d618880de80e7 0x1de02080350de5 0x25da03cc04114dd 0x10437a407b8082)) (q (w 0x16e020805a80fb 0x1b7204dc0410df1 0x10436f409d8082 0xd436c409f806a) (w 0x10438040a18082 0x1044ae40a3806a 0xd44b940ab806a 0x3c601a86da816b)))) (q (q (q (w 0x219208ac0350dad 0xd45e84117806a 0x4ce01a84068257 0x50601a80411455) (w 0x526020803517e9 0x64e01a804118b5 0x1d120cbc03504c5 0x30720cec0350082)) (q (w 0xd450641a38082 0x72e020840a8357 0x2072100c0350985 0x29ea102c0350082) (w 0x10455e421b8082 0xd45a3421d806a 0x10401a842e8453 0x92601a84ac847b))) (q (q (w 0x20ea0bfc03502fd 0x1043b942638082 0x9de0208b9484db 0x25a13cc0351535) (w 0xdaa04bc0350082 0x5c2142c0350082 0x1040084171806a 0x10401a83b28023)) (q (w 0x10401a841c851b 0xd402081d4851f 0xd402081a683ab 0x69e0208240806b) (w 0x6d2120c04117c5 0x28403c40418082 0xa4625e88fe836b 0x1eec40f802f0071)))))) (q (q (q (q (q (w 0x1dfc381837f0f4a 0xe210ac4bd042a 0xd7406a40398f7a 0x3c40d28c9105ae) (w 0xe405187530e1e 0x35607d82ab00ca 0x2e940db85271851 0x207c41289dd0f82)) (q (w 0x18c59f80db01aa 0x14a410a84bd028a 0x6dc0b840638556 0x27743de88210d4a) (w 0x14a403187a50f4e 0x356112806e80c7 0x13dc46a883500c5 0x344a0406389e6))) (q (q (w 0x14820b8cced0a7e 0x2a9a0d2c2e1027a 0x8cc3928cb30872 0x7404884c71452) (w 0x1edc066806e836f 0x4ec1a38c9b087a 0x2b60568946819b 0x4ec1a68d6d0541)) (q (w 0xb240498139031a 0x219c47a4139898e 0x270c3578949120e 0x1a3c3fe87fb13f6) (w 0x60c06687248537 0xb24263818d0316 0xe2464d40cd8272 0x4ec16480cd08c2)))) (q (q (q (w 0x4e600586a0819b 0x25f451482270b81 0x4ec26384450e4a 0xb920c1c389019a) (w 0x11b20c5c6970d9e 0x137468783190536 0x16ac2d383c90c32 0x4b6096846c8537)) (q (w 0x62c368829b0b6a 0x3429e8091098e 0xc64096418b8302 0x134434c80e909f6) (w 0x1a3c13e412d8a4a 0x204c40689f31386 0x12cc33886190272 0xc6c18c86d1011e))) (q (q (w 0x4b40c58085041a 0x1704129824d04ce 0x14dc29a850d06c6 0x24c26385251452) (w 0x24428f86830246 0x60429e83890276 0x33400e81831692 0x474687412d801a)) (q (w 0x137c26b81b700d2 0x4ec263812d007e 0xe2409180cd003a 0x46426e411d8306) (w 0x1a0c0c780c70236 0x74048851f0582 0x131c29187ff019a 0x4ec08e81830126))))) (q (q (q (q (w 0x5c42b840938712 0x205c4f987c10d1e 0xa1a08cc1391026 0x64408c831b0d36) (w 0x1494049819902b6 0x4741608a5501ae 0x48c0c1851f0d06 0x4ec04884c70712)) (q (w 0x2b2049c0cd003a 0x4f401f40ad803e 0x33627a84e0807f 0x126206bc58501d1) (w 0x21604a8687010a 0x3a62c186430bdd 0x1e1a08cc79900f1 0x125c065411b80b6))) (q (q (w 0xe2c68480cb8926 0x7e208ecb151652 0x333a04ac0950122 0x82416441238576) (w 0x56e2f98656825b 0x24f20c0c27900f1 0x188405541838ab6 0x6740b682408317)) (q (w 0x7f451d8ba50aea 0x1e9c4ee87c109da 0x208440f88251666 0x2b043b68c730c46) (w 0x214463184bb189e 0x23fc300831b11da 0x24cc0c184ab0622 0x14941b7416d80fe)))) (q (q (q (w 0x2b0430c846509ae 0x13dc25586510a92 0x160c49486011266 0x188c0ce419980fe) (w 0x1f045ec8ac11606 0x23640ea80450f2e 0x38412f835b0332 0x2144494818302da)) (q (w 0x71c03f86011266 0xc6c476831111fe 0xa1c07081e882db 0x219a0c1c58316d6) (w 0x60c49e81999916 0x16dc18483a90762 0x24cc476816d17de 0xc4447f807f0636))) (q (q (w 0x1fc18d831103ee 0x1abc2a6817e82db 0xd40ef8b53040e 0x2ccc11189c30dd2) (w 0x29cc43387c50f9e 0x114428893d01f2 0x23b40e382211252 0x24fc18e88d90636)) (q (w 0x2c0c0328628806b 0x1cfc3cb8bd914d2 0x1ec3a587db1882 0x20840fe8ba5049e) (w 0x24a402288511026 0xc6c47681c70442 0x171449f831d11b2 0x1fc499816d006a)))))))) (q (q (q (q (q (q (q (w 0x3e439d820281f3 0x11403f81c7006a 0xc6c476831d11b2 0x5b449f82211252) (w 0x6d201ac10b1266 0x188c25c40f98a66 0x269404080c482db 0xd443387cf0eb6)) (q (w 0x23fc18d88ed038e 0xdc43af417f8622 0x18c406286bf02e6 0x5fc49e828b0132) (w 0x1b24328831d11b2 0x26618888ff006a 0x14941a486851721 0xd3c10784f3063a))) (q (q (w 0x2df409c82130716 0x20544ce81d916da 0x1f143e589290fa2 0x23b41668b0702b6) (w 0x24fc30080350636 0x56e04c801f127a 0x27646b88073082d 0x56c08540738d96)) (q (w 0xe5406581f88217 0x1f2436580731652 0x32e320841680e7 0x1cc47f8877018a) (w 0x26449f831b11da 0x250201ac10b006a 0x1092039c0350d16 0x136a04cc3f9095e)))) (q (q (q (w 0x3401a410b8d02 0x56e2a4853f00fe 0x2ee29e87c90175 0x15d20bfc27f0329) (w 0xf7c2c941338266 0x6d62cf8bfa832b 0x6de31181df134d 0x2aa0ecc4090189)) (q (w 0x2d5411441df80ca 0x7de09b834683d3 0x80e00f8ae10271 0xf2103cd7f0dd5) (w 0x270c289403d8a62 0x82640287c10ff6 0x836476800d11e9 0x86a107c2b912fd))) (q (q (w 0x1a84352811708ae 0x204c4108b230ade 0x3448b41178f7a 0x81c4cc4223806a) (w 0x5fc60a85830442 0xcc0d9c5b10366 0x88a019c31b121a 0x244400f855b0086)) (q (w 0x30a111c9130c02 0x160c01a84c71016 0xa0c56482230a52 0x307c20683d707de) (w 0x12ac0ea87970f82 0x31446880451082 0xc7447b891310ee 0x242c188831b11ca))))) (q (q (q (q (w 0x66448841d58066 0x23dc48b81d90306 0xc441d883a90d96 0x23940ea85b717de) (w 0x243401989130636 0x27cc10480388067 0x329411680128073 0x6bc164813d069a)) (q (w 0x18bc33841838126 0x27741a288108333 0x1a3c2b687fd069e 0x6e616381b8835f) (w 0x14f45ec86311095 0x2d42c983bb09d2 0x117449f890f00f2 0x19f415582af127a))) (q (q (w 0x2a34352856d177e 0x25044288c9105a6 0x78a0eac1fd006a 0xad417641d988f6) (w 0x9a4149422388f6 0x12ac3008b1d0626 0x112c04d874f049b 0x21445af811684a7)) (q (w 0xd44a0868f13e6 0x9a6304807a84cf 0xbe213ec0e5111d 0x464218427f870e) (w 0x175c2c0845108fe 0x14c2cc41198baa 0x4c4878437115e 0x8b4113816904e6)))) (q (q (q (w 0x10dc4578052850f 0x8b411380510026 0x14e1558cbc80a3 0xa240c6849b0025) (w 0xa2e00289ce8513 0x23fa14dcbc11611 0xa2c47f42a185fa 0xa2e01a894105fa)) (q (w 0x1a3c3fe81730541 0x24fa150c0351282 0xa8448e808115d6 0x2efa15ac0351282) (w 0x71c03c81ed0452 0x1ff450089dd03fa 0x250442882b78d1e 0x23fc18288ed006a))) (q (q (w 0x2474040893f05fa 0xad429885330542 0xa8418388d88543 0x996132893c8543) (w 0x14cc29884ab034d 0x2bac55489291616 0x1cc49f85bb1006 0x23b40f380b10b4e)) (q (w 0x24f411f857b196a 0x161c4a08851149a 0xf0c27440b1806a 0x1e43cc8431078a) (w 0x8cc29885d90472 0x2c8c1a28a630426 0xd3c4ee86ff13aa 0x15b43fe87fb13e6)))))) (q (q (q (q (q (w 0x2504428823f0d1e 0x69e49e857b006a 0x79e320838b1499 0x3944b5898311b1) (w 0x180434680890ff6 0xd44a08b3b127e 0x79c48e82b3019e 0x2261b882a1121e)) (q (w 0x6340d88d5b0455 0x74044818d80ce 0x13c2044c6410b16 0x4244ea88ff04fa) (w 0x16ec34588ed0ff6 0x16bc2d383ef07fa 0x14f403381b11ab6 0x2474159808916e6))) (q (q (w 0xa84320890f03ce 0x162c01a8941003a 0xa1411e4089819e 0x1fec4e1896b197a) (w 0xd4c347854f0a9a 0xd44a08851138a 0xa6a0f3c2b306ee 0xa2c48e8a4d045e)) (q (w 0x3e2119c2c314ae 0x1a941be86050c0e 0x1534358893f0d46 0x2d4c30c862f069e) (w 0x270c5268b6b18e6 0x1ff43fd891d13ba 0x1714428868f03ce 0x8cc48780351282)))) (q (q (q (w 0x2f6435940f99286 0xdc434787fb1386 0xd44a0894301f2 0x22420a84e081f3) (w 0x216c23181b10b4e 0x124445983a107fa 0x3e4320858b003a 0x3e41d48b148467)) (q (w 0x19042c5801d031a 0x346c270418d81f2 0x40c5a184150112 0x356c11983fd1a86) (w 0x6c411285a90b4e 0x6345b98b2900ce 0x162c00e80f90c82 0x61c0ac801880cf))) (q (q (w 0x2502044cb6b0f6e 0x223a07cc03513d6 0x23fc52b8159861e 0x13b403b837101da) (w 0x313c5b780f90ab2 0x12ec49e88511286 0x270c3fe89dd00ce 0x250434787fb13aa)) (q (w 0xbf40ac418d806a 0x25c3938c5c8363 0x1fbc16282ef022a 0x36c55b80fb0556) (w 0x25ac3fe8a0113ba 0x27cc59188050f82 0x1a3c3fd89d509da 0x894150890e844b))))) (q (q (q (q (w 0x214427681b111fe 0x19c25d893d033e 0x250434787fb13aa 0x4620cfc18d006a) (w 0x17d44ba81af0426 0x1b3430c893f15f6 0x24741c58d710d8e 0x214447f8173174a)) (q (w 0x1a3c3fe86ff13ba 0x5ce29e80351282 0x24fc663856915f5 0x236417386cd019e) (w 0xd846b8890f035a 0xe2c17e8123061e 0x20144fb87fd13ba 0x14f401a89410d1e))) (q (q (w 0x1a140c6819f02e6 0x4620b9c067127a 0x17d4050861f042e 0x2e740d18a1715f6) (w 0x46459d893e8233 0x151c2a58173123a 0x24f4428819f0a7a 0x1ff437f89dd00ce)) (q (w 0x63401a89410d1e 0x17fc1ab856c8233 0x14c42fe8a5a82e7 0x14cc1238096831b) (w 0x67e06d8a5b0ada 0x68e2ff82470ad9 0x36c5ce8173012d 0x5cc03c82b304f2)))) (q (q (q (w 0xb1417881a1173a 0xbf4447890f0566 0x634299830f04da 0x4e45468a110346) (w 0x27ec4ee896b13aa 0x214434587fd0ff6 0xd44a085c5059a 0x68e5af8aea8343)) (q (w 0x250c0f3878d1239 0x3842c182fd121e 0x6b60d0893d00ce 0x2ee41408095114d) (w 0xf441fd85ef1012 0xbc20d7c6410b06 0x6bc2d481db02b2 0x1a3c3fd896b121e))) (q (q (w 0xaa401a894105fa 0x3844bf82bb057a 0x6b40d0893d00ce 0x56601a89410346) (w 0x1ac073825b0ca5 0x14453f85e7061a 0x31cc1b8812312ca 0x24745ec80f904ce)) (q (w 0x243c166894303ce 0xbf434787fb1386 0x18bc2c180351282 0x68449e8159127e) (w 0x8ec57788ba81f3 0x18bc07c8b4b0d9a 0x68449e8159127e 0xb9c18681d281f3))))))) (q (q (q (q (q (q (w 0x3820acc3610576 0x8b445d41a180ce 0xb241a38345026e 0x16a449e41a396d6) (w 0x23fc058886703e6 0x23b41c582a101f2 0x69c1eb812c835b 0x1a3c3fe89fb04ca)) (q (w 0x24a20d3c0351282 0x160c02a885304a6 0x18040fa8261034e 0x24fc05881ad03fa) (w 0x2c2c48e80810716 0x200c4fd89dd000a 0x11d424b84930ffa 0x2541f681f90d1e))) (q (q (w 0x3e447f88510abe 0x25629e80351282 0x67a058c6ab0abd 0xee440081c104f2) (w 0x1e143a782c9049a 0x1f404d80790962 0x2bac2b68531069e 0x180413086010556)) (q (w 0x250c040893f03fa 0x23b4182890f0162 0x27ec04a894110a2 0x25ac4018b0b13ba) (w 0x1448e87fb13aa 0x23fc01a80730ffa 0xfbc0b540b181f2 0x190449f81ad177e)))) (q (q (q (w 0x24429e89410102 0x24743fd89d5012a 0x24f40e381f5000a 0x3e447f80b110ce) (w 0xd403987fd13f6 0x1dc35740738abe 0x1ff43fd89dd1386 0x250c66481de812b)) (q (w 0x250434787fb1386 0xe2c5b940b1806a 0x1ec298856e82d7 0x1f0442880b10256) (w 0x27744ba8ba5100a 0x19407c88ff0ffa 0x1a3c3fd89c31286 0x11a058c0351282))) (q (q (w 0x1bbc3998c05056e 0xc1403e865511da 0x243c62c8575144a 0x1940588b5310c6) (w 0x200c37288510d5e 0x20143e087fb1386 0x27744ba8ba51286 0xd44a0868f0ffa)) (q (w 0x2c65ec80f911fe 0x1a3c3fe89dd049d 0x6b601a8941034f 0x1442858053121d) (w 0x17a403d822f0156 0x17c4125834f0bce 0x82435086a5185a 0x1fec4b589c310a2))))) (q (q (q (q (w 0x250c2c188050f82 0x24fc31789dd174a 0x1448e816b0162 0xd44a0868f0ffa) (w 0x6b403980f911fe 0x6c65ec8064835f 0x5ac4a187fb1386 0x1a3c3fe8005123a)) (q (w 0x23fc01a894100e6 0x78c03041d381f2 0x63c0e381c101da 0xe0445d819103aa) (w 0x11d45028c8106e2 0x74c0558141047a 0x26c03d87330ef2 0x28044fd885100fa))) (q (q (w 0x171440287c113aa 0x1a7c0d689dd174a 0x17a41438051001e 0x25ac0d78b5f00ce) (w 0x17c42f387fb1386 0x160c058893f0c5e 0x1448e816b1286 0x2504039868f0ffa)) (q (w 0x7f407c88ff006a 0x250434787fd13ba 0x75607c88ff006a 0xf4407680bf0b5d) (w 0x22ec0d18191031e 0x8f423a8a0506e2 0x243c1558cbd0156 0x17a402882870a16)))) (q (q (q (w 0x25ac4e1800f0bce 0x171440287c10ff6 0x2c449f862f0b06 0xd3c0d78b5f00ce) (w 0x754351835b00f6 0x24740b58ba51286 0x277407c88ff000a 0x2504039868f0ffa)) (q (w 0x19e42881ad006a 0xdc442d81c30b81 0x50411e8475020e 0x1f043fd89c30156) (w 0x68429285c5100a 0xd6c03d81af16be 0x2e944a181d50d46 0x183442881ad13ba))) (q (q (w 0x24740b580b1127e 0x250434787fd000a 0x1cc07c88ff006a 0x1aba05fc0670bbe) (w 0x2fa076c54f08be 0x26c3ef80ed0362 0x2e940ea86a306b6 0x2c40d6885113ba)) (q (w 0x1448e816b1286 0x171407c88ff0ffa 0x1cc34787fb1386 0x63a05fc0351282) (w 0x4c0c8812f0036 0x41c1b882e90346 0x8f40e58475140a 0x8b40e980ab0282)))))) (q (q (q (q (q (w 0x1bc407680bf1332 0x26c03d87df00ce 0x754351834f06b6 0x2e94058893f035a) (w 0x21442e2816b1286 0x1f043fd89c313ba 0x1ff4002891d100a 0xd44a080730d1e)) (q (w 0x2aa033c0f911fe 0x23b2058c0950a9a 0x2fe487830510ce 0x270c4fd80b116a6) (w 0xf4077807b0ff6 0x19c5d28851127a 0x1ff44ee80f911fe 0xf601a89410d1e))) (q (q (w 0x27ec01e8053017d 0x1ff43fd896b1386 0x23fc01a89410d1e 0xf6033893d01f2) (w 0x234132857b04c5 0x18642fa89750dce 0x2cec1c586c7127e 0x19c49e803d1286)) (q (w 0x27740028b0b123a 0x1a3c3fe880313f6 0x250407c88ff00e6 0xac40784035806a) (w 0x19e07583de807b 0x292039c11901c1 0x1fc4a7408d8b16 0x2c60628922814b)))) (q (q (q (w 0x2fe26b81e109bd 0x25fa075c67700dd 0x150c10140ef8582 0x6e207cc07f0a52) (w 0x1c7c03c41078b16 0x15bc0a18be9089a 0x2cbc08f8d4f0ae2 0x140428187c11042)) (q (w 0x12f44e988250e12 0x13dc06e41198a86 0x1a0c67940dd81c2 0x2a9c11382890696) (w 0x110c29a8a290a46 0x318c263827f18f6 0x160c0614143898e 0x17c41cd419181c2))) (q (q (w 0xcf42f785ed0c32 0xd45a085890882 0xe2c03f827f0286 0x18bc6b741918322) (w 0x25ec30c839a8343 0x17c41c5836500fe 0xd9c117858b006a 0x9fa0a1c1430322)) (q (w 0x318c1178143074a 0x207c63941438322 0x10a45ec85090efa 0x1cc25d8121133e) (w 0xe2c263807f0286 0x1ac0be81a118c6 0x318c2c584c7030a 0x50c19f8b410682))))) (q (q (q (q (w 0x5f62c184ca80d7 0x1ae0a1833f00d6 0x136c26f84f307a5 0x50e0358a4d01c2) (w 0x1ac0a18bb70a71 0x11c423185ea830b 0x50e0a181850323 0x1ac5db81910a71)) (q (w 0x343c5f8821e830b 0x17bc1e584d709ee 0x38434182bb0592 0x6140a1806b149a) (w 0x2d04060834c830b 0x1ac5268143030a 0x2d0409e834c8287 0x1a0c69882c8830b))) (q (q (w 0x1ac5268143030a 0x6941a18c268287 0x28a40098493194a 0x8b41138093146a) (w 0x12f417b84ec830b 0x3dc03188ce8323 0x1ac526817c80c7 0x20c4333869c82fb)) (q (w 0x100c4aa806f0d9e 0x118c2f341a187c6 0x68e26b889b08e2 0x57c34e86670d2d) (w 0x68403786cf09b6 0x68c1f1840312aa 0xf2418d8b868343 0x1a0c1648309045a)))) (q (q (q (w 0x1ac526814302fa 0x63c1fd80128347 0x11c4096806f02be 0x157c1a1822d0bbe) (w 0x68427b80c7082e 0x89c0c282c90672 0xc240be86830286 0x293407081a309be)) (q (w 0x350407a41a580d6 0x179c21d844100de 0x8b40d184df034a 0x31c20b855f0686) (w 0xb2419c81a109ee 0x3840a18227030a 0x5f4341806b149a 0xfec09641a38612))) (q (q (w 0x5740c780130882 0x31c0d184d31a1e 0x105c2af81a109ee 0x8b411380e10612) (w 0x1a0c0358a4d030a 0xd0c19c82c90576 0x321a0a1c14302fa 0x5f634182c90796)) (q (w 0x6861648ad30185 0x6e184831d0035 0x157c0c7864301e9 0x57c00d818f8206) (w 0x17b40c28b1709b6 0x1ac0a181a10b12 0x18c08f401b98c6 0x1fc27b861900c7))))))))) (q (q (q (q (q (q (q (q (w 0x2d0415d803317b2 0x318c2f68185006a 0x50c0d085890036 0x6e081830900d6) (w 0xf2c2f18bb709bd 0x1ac0a181a10036 0x8b42f1818e8037 0x5741a48183018e)) (q (w 0x6c0b0816301c6 0x6842c48c630612 0x25c200dc06b0286 0xc7468740c7830a) (w 0x6c5a082bb01c7 0x47e03581430342 0x1abc41087a71731 0x4b41f7864100fe))) (q (q (w 0x186426885390876 0xd405d8b410286 0x5f4037412d818e 0x4b426f415d87c6) (w 0x6c08f815d09ba 0x50c0d08b4118c6 0x5840f0401b80d6 0x170208fc4df09ae)) (q (w 0xd24018811f07c6 0x2d0415d801b0bba 0x6e0a1806b0342 0x1a409783bd0c2d) (w 0xeda018c1430036 0x1ac27b880f0d32 0x47e5a0801b0676 0x95c08f80e309b5)))) (q (q (q (w 0xaec1f1803100de 0x55c0f040319682 0x6c01884df09ae 0x20a018cb410576) (w 0x149405d853915c6 0x17c40188bb708e2 0xd0c0a1861900d6 0x1aba018c01b1682)) (q (w 0x14e405f408399ce 0x10ec63180c70576 0x162401885ed0796 0x2fe00d8b410686) (w 0xf2c05f8bb717b5 0x16241a180310bda 0xc600d806b1682 0x1864019806300fd))) (q (q (w 0x107c5ec80350612 0x42c09e8143026e 0x37400d80c10186 0x1b40ac8c630062) (w 0x137c08584f307ce 0x6c01880c30182 0x2f6425b406398c6 0x18c292834f00fe)) (q (w 0x4dc2f0841f068a 0xc416480c3027a 0x18640358c630036 0x20c284401b8286) (w 0x1fc05d86190852 0x17c45bc8c728063 0x18c01882ea80c7 0x50c05d87c900fe))))) (q (q (q (q (w 0xd3c04480730976 0x1edc2638b6b0242 0x6e035801b01c2 0x1e9c4ee824f012d) (w 0x208440f80fd158a 0x812018c6b3027e 0x1eec3dc89dd002e 0xc41be837f0356)) (q (w 0x249c10a857f0afa 0xb7c21f4031909a 0x3cc2c1822d001e 0x160c00d81050b6e) (w 0x24dc277830a80c7 0x12642d785b10922 0x160c00981f30c86 0x17c4214832c80d7))) (q (q (w 0x1ac116800f087e 0x2d7c1848b610176 0x160c2028105006a 0x18e00d8063124e) (w 0x18643178b630735 0x169c30c811880d7 0xd7401885b7063a 0xc8403f881b06b6)) (q (w 0x160c01a8b5f0b8a 0xc4447e82ab0e3a 0x2ec0828b610066 0x1014031809103e6) (w 0xc6065801b0612 0x31cc2f88b01103d 0xd40358031011a 0x414065807f0e36)))) (q (q (q (w 0x2c227401b8036 0x6c49a88fd0af6 0x4145b0840511d6 0xc618883090066) (w 0x2332031c02f119d 0x116c478406b805e 0x10e0218903128a 0x13c2c2808502c9)) (q (w 0x862027c03f0cfe 0x13c26f84e517e2 0x131c0498c83063a 0xc6c018801b0612) (w 0x3e401a404f8622 0x1fc1018525009e 0x13e0ad801b0c22 0x3401a80430029))) (q (q (w 0xc6c1848033009e 0x56188801b003e 0xd4365839b00fd 0x545f7801b003e) (w 0x149401f401f8062 0x80c0258423011e 0xc74641806d00d2 0x34263842700fe)) (q (w 0x5427985b7003e 0xc6c018801b02b6 0x219c03140158622 0x30b404f87e10c52) (w 0xe6c5a9806500d6 0xc6c18480330a86 0x204c3d38b330ca2 0x205c3e0880d1386)))))) (q (q (q (q (q (w 0xc4400a85290d42 0x54040807f063a 0x28a42ed8448803f 0xe9c1d680c901ea) (w 0xc6c184829f0546 0xc404984c70b62 0x11ac2458258807f 0x884367803f0cea)) (q (w 0x320c2d8831b0612 0xc40498245098e 0x5600a801f006a 0x5200fc0f70321) (w 0xd200ac01b0016 0x143d2401b801a 0x340da807e8063 0xa3a01fc015018a))) (q (q (w 0x14a42808b010bfe 0xdc41ba8b291256 0x1b2c6308983190a 0x1eb4052877d0ece) (w 0x12f459f82bf0f4a 0x212407b803f006a 0xacc0ad868911aa 0xfe0198015018a)) (q (w 0x3145f786cb00e9 0xc7418d803f002a 0xcac0cb8760807f 0x284c2818193024e) (w 0xfa021c81f0ede 0xc4447e403f8612 0x31451c881f000a 0xcc01f807f002a)))) (q (q (q (w 0x31418280de809f 0x13e0278311002a 0x235c47e8031156d 0xc4400a80c502b6) (w 0xc618e86ab04ba 0xc2010c0150041 0xca018c04f007e 0x732018c0310612)) (q (w 0xd42558529180e 0x7c40ad80a5001a 0xfe01880150d12 0x3401a852902a9) (w 0x1a2400a8057014a 0x71c035403f807e 0x1e944098753134a 0x540628005010e))) (q (q (w 0x2c01986cf02f6 0x13e01f83090366 0xa444678c3d1509 0x5406284fd009e) (w 0x6cc01986cf02f6 0xce01f815b0612 0x31401985bf0069 0x2caa00ac31b002a)) (q (w 0x5401883ff15da 0x5418d80208063 0x1f8200ac3110062 0x1442f34021813e) (w 0xb240fb40318bd2 0x1ff44ee80368067 0x219a027c68d007f 0x23cc4828b9312b2))))) (q (q (q (q (w 0x31fc1658015128e 0xd40408b7705fa 0x15e1828015001a 0x1402031c5bb0969) (w 0xd425e817117aa 0x7e2006c015001a 0x18c459d823b15de 0x81c2d240698d9a)) (q (w 0x141c0bb80b880d7 0xc6402640738a02 0x542e1404d8422 0x1fe00a88de80eb) (w 0x24e2041c0151209 0x5427d4085802a 0x22600a892e810f 0x252a047c0150da1))) (q (q (w 0x5448a4091802a 0x27e00a89468127 0x23ca05cc01510b9 0x546a940bb802a) (w 0x30600a8188817f 0x75a061c0151359 0x5412840c5802a 0x32600a8c34818f)) (q (w 0x1c2020c0150081 0x540164071802a 0x32e00a811c805b 0x5c206ec01505a9) (w 0xc40f4015802a 0x148c01a400396e2 0x3ce28d803481c7 0x25d403288630281)))) (q (q (q (w 0x14c44ee89c30f82 0x1ff43fd88050a66 0x3d63458acd0822 0x2e2063c069018d) (w 0x8bc02840f998ae 0x4162c1843e80a3 0x262085c2c1028d 0x6a404240998b66)) (q (w 0x47666d828c8233 0x4208fc37d036d 0x131c01a40018002 0x48617080348023) (w 0xd2093c43d0069 0x110c01a412d888a 0x4de28c8034825f 0xd209dc13b0069))) (q (q (w 0x14dc01a4135826a 0x50e29a8034827f 0xd209ec13d0069 0x148401a41478a3a) (w 0x6627e8018806b 0x1ca018c08d0061 0xabc00040738cfa 0x1e00382968003)) (q (w 0x6c0aac52b0ff9 0xfa0abc0830d16 0x6c0ab890300d2 0xbf401fc0830d16) (w 0x56e1c68bbc82af 0x45a0aec42901e5 0x15c049415f8a86 0x48a02bc2ab0162))))))) (q (q (q (q (q (q (w 0xa9402641618426 0x58e1be80a0809b 0xd20b2c27f068d 0x14a401c4171826a) (w 0xe63fd89c30a86 0x4ca0bbc12f0bcd 0x90c35140db81b6 0x14cc29889dd04ee)) (q (w 0x4c43118aeb0ffa 0x4c62558a2f0d16 0x48406c812d0069 0x36609a836702ce) (w 0x8da099c4bd0ec1 0x59e0448091002a 0x1f8c664417b8036 0x1020bec4a30c42))) (q (q (w 0x412020c0fd01f6 0x50207ec0130456 0x15ba082c37d06fe 0x5da0c1c6af053a) (w 0x1aba0bbc5830c86 0x61658c8b530316 0xca0c4c6230315 0x49c13f8013154e)) (q (w 0x2342f3812f025a 0x5ea0c5c00f0b06 0x4bc13f417b8c02 0x3cc0c380fc831f) (w 0x5dc09388cb006a 0x61e2c38b0c81fb 0x64612789591539 0x64e09685890bcd)))) (q (q (q (w 0x4d40c98a890279 0x4c09d89ec8343 0xd840bb800f04fe 0x68e018896482ef) (w 0x69609086e10279 0x17642ea86250861 0xbec18381008353 0x74164838503de)) (q (w 0x40609780f2803b 0x33206bc3e101ad 0x190403540cd87ca 0xf34549406b8206) (w 0x33206ec0dd09b6 0x21c06e40cd81ca 0x39637180e881bb 0x24944a482b3094d))) (q (q (w 0x1bdc07941ab922e 0x4ec1de41ad8022 0x49c01a81a18342 0x35e09680d6824f) (w 0xf20d7c1c11381 0x65c4ab403d855e 0x8601086288363 0x20f20d9ccbd0479)) (q (w 0x33dc41e40f981f2 0x960148025004e 0x15ec2fd81c50b21 0xa62ab8590804f) (w 0x5be2a2816f0ae1 0x62407d84e30361 0x2ae44e2896317f6 0x1a3c3fd89c312d6))))) (q (q (q (q (w 0x74429e815c8363 0x10145fc415d954a 0x24820dac93511fa 0x6de4898483138a) (w 0x35a08ac4c10229 0x9ec42340d78022 0x1fec4ea896b138a 0x4ec00941b98d1e)) (q (w 0x2372080c101028e 0x26720a3c913005e 0x314c30d837102c2 0x153431289fe82c3) (w 0x164454381608387 0x2ac44a441c59542 0x101448d41cd91ea 0x17e465a88eb198a))) (q (q (w 0x23920e8c9351a7e 0x6820e9c0530bee 0x75609a81a18de2 0x1e1c05a83df035d) (w 0x13040d7c05b00f2 0xab402b41d7897e 0x77e317818a80af 0x2405e82ab03c9)) (q (w 0x7b41148593035e 0x310414a804703fe 0x1014475871d04e2 0x200c3728a0113f6) (w 0x1448d87fb1386 0x1f439986ef00f2 0x21340fe807b0e96 0x1ff44ee8ba5049e)))) (q (q (q (w 0x1a449d88fd0d1e 0x23f41ff865103a2 0x1140768140835f 0x23ac38e8c4104e2) (w 0x270c40186e5080a 0x246c40287c10ff6 0x1ec3ed874b000a 0x7f45d2884d049e)) (q (w 0x23f434587fd13ba 0x7442e280691276 0x23f40d789270ca2 0x2dac09041af810a) (w 0x2aa077c38501de 0x3bc48681d316a6 0x1ec1a781b5080a 0x7f4351891b1992))) (q (q (w 0x1b944e1896b1276 0x6c4fd89dd000a 0x14cc3fe88030ff6 0x2bac34685310a52) (w 0x6bc49b8601109a 0x14a408c41af91fa 0x219c04f41198036 0x6d618280ef0176)) (q (w 0x27c10987d11889 0x6d407783450f8a 0x2c41a783850582 0x3be30085cd0d46) (w 0x2ac0c487071639 0xd6c0e48c92836b 0x32402b87ee83a3 0x6be0d7808483c3)))))) (q (q (q (q (q (w 0xc42948b210a15 0x2c2c1862f0316 0x68448041e78be2 0x9b41a38027026a) (w 0x1a8c5bd8533069e 0xb041c281e714b6 0x238c06f8871049e 0x27744fd8903107a)) (q (w 0x686182868d0ffa 0x1a320f3c21d13a5 0x11bc0d2415582aa 0x160c0c58b6b00a2) (w 0x240418a806f02b6 0x4ec09a803b0472 0x142c1a2826d02ba 0x21c429882c1070a))) (q (q (w 0x1494328808f01be 0xd3c3fd89c30dfe 0x1ff44ee86a302a6 0x4457586010d1a) (w 0x20f448381a102aa 0x2c8a0adc305035e 0x277c06f821b0a86 0x241c41e86090a52)) (q (w 0x576165868d13e6 0x6861bb8ab90365 0x18bc0c588f90eea 0x23dc2f8800b0bf2) (w 0x696481896b1386 0x1bc409a8cb902e1 0x8f431783710316 0x91c01382711202)))) (q (q (q (w 0x23e42988b5304da 0x14941a7815301be 0x20f40d28a5b0d46 0x27ec0ad88f7120e) (w 0x200c37287fd13ba 0x238c34687fb1386 0x6bc0ae80111206 0x91c0a7880082bb)) (q (w 0x37c051826d0f0a 0x27ec2988cc916a6 0x270c58c88031616 0x54c41e89070ff6) (w 0x1ff44ee86010d46 0x57457588e30d1a 0x86a0a7c15b11ee 0x1f045b885730296))) (q (q (w 0x277c3fd88051386 0x127c29485430d1a 0x17c400586090332 0x56c47b8907107a) (w 0x52e0a782a50b6a 0x2a465e822303c5 0x9b439882b306ee 0x270c3fe89fb00f6)) (q (w 0x2a634687fb12d6 0x52e481814b0595 0x5c41b885df0b81 0x62c037823d026a) (w 0x19ec31782a7197a 0x28442c888f91202 0x2a411c824704de 0x14940a9853116a6))))) (q (q (q (q (w 0x25ac0d286a10d46 0x1fec4fd89dd1386 0x23dc41e868d0ffa 0xa940d780111206) (w 0x52c48185b503ea 0x4d60a7815b120e 0x6d412387831001 0x4c42988b530152)) (q (w 0x2c644018b0b13f6 0x1a8c0a987fb1386 0x180434687fd13ba 0x53c0fa813515d6) (w 0x20f4483815b11ee 0x15fc5e481948153 0x7fc0f280090002 0x260e38271052a))) (q (q (w 0x150c4eb80ed13d1 0x1404d87790fbe 0x29c2fc860b0c12 0x277450089c3004a) (w 0x1a343fe87fb13f6 0x81209ac2e90152 0x1a7c05582010aa6 0x7fc415827303ba)) (q (w 0x28044fd81c70012 0x25ac4e188030dca 0x1cd403d85f90ff6 0x1d3c14a807d0f0a) (w 0x277405386090136 0x52e305868d0ffa 0x9cc05585291859 0x74c03d814b11ca)))) (q (q (q (w 0x943058609014e 0x1b944e1896b0f82 0x20144fd89dd1402 0x4d43fe88030ff6) (w 0x4d616580a90d1a 0xb4c100869f10ad 0x11401e80010212 0x28044c381c71962)) (q (w 0x274391807d0efa 0x277451d81fd014e 0x27634687fd13f6 0x11c0f682290165) (w 0x28040e38c41013a 0x1d3c03c88030dca 0x29c03d86ed0136 0x277451d81fd10c2))) (q (q (w 0x18bc2f885e70852 0x219c4a48583129a 0x23d434687fd13f6 0x1a343fe89dd16f6) (w 0x60a023c0a9026a 0x27745bd85290be2 0x1f043fd89c30ffa 0x274c4eb86ad100a)) (q (w 0xa942da87fb1386 0x9cc61680aa813b 0x93c489806500f6 0x216418285290a86) (w 0x25ac4e18047013a 0x29c40287c10ff6 0x2a43fe89dd03fa 0x31c027409d8d1a)))))))) (q (q (q (q (q (w 0x11e023809d129a 0x504502810f1439 0x310407686290012 0x1cd43a787df0f0a) (w 0x2dbc032809b00fa 0x152447389af1646 0x1824317818b1a96 0x27cc2f8800b0bf2)) (q (w 0x200c3728a0113f6 0x20143e087fb1386 0x1a3c3fe89dd03fa 0x1e1462580668013) (w 0x54c22c807d0a92 0x25c13a81ca80cf 0x93c5098b6f0ab2 0x70416786790afa))) (q (q (w 0x27ec03389bf0b1e 0x1fec4ea896b1386 0x54c0fe88050f82 0x1ff44ee86a30d42) (w 0x28044fd80250d1e 0x1dfa033c68f0ffa 0x72a04bc2cf04f2 0x70413c819f0ab2)) (q (w 0x2765b78a1304ea 0x2742c881e905ad 0x1f42a48145007a 0x270c50089fb00f2) (w 0x7f43fd89d512d6 0x277435186a102a6 0x50201ec68f0ffa 0x93c01e409d808a)))) (q (q (q (w 0x28040048067004a 0x1a3c3fe89fb13ba 0x2606f80470152 0x2002059c4351001) (w 0x18640c585f1013a 0x3104050854d0d5e 0x1f643a7878501da 0x251403c809b00fa)) (q (w 0x7f41278ba504e2 0x1b944e187c110ce 0x1fec40289fb13ba 0x1a340e387fd1006) (w 0x2442c8d2311e2 0x2a004c0470152 0x36204ec5f103be 0x1bc4553813f0336))) (q (q (w 0x6e206cc1df0c1a 0x24245348a130632 0x2742c185490eea 0x270c18285b50016) (w 0x72a076c68f0ff6 0x234435980651442 0x121464f41098506 0x504050854d0d5e)) (q (w 0x424029cb5300a6 0x7d41ff83190046 0x1fec4ea896b1386 0x1e440287c113ee) (w 0x1a8c1ae830501f2 0x1ff44ee800501da 0xf448540238d1e 0x93c03c802300a6))))) (q (q (q (w 0x7f407686a306ba 0x270c4b589d50f82 0x1fec40289dd000a 0xc1434780f90ffa) (w 0x41416d80a08047 0x1e418289130a2e 0x7f412786b300ca 0x270c4ea87c11646)) (q (w 0x1fec40289f313ba 0x120c3478b6f0ffa 0x11c054802310b2 0x27440040098012) (w 0x2e9451d807d0f0a 0x1ff44fd89dd03fa 0x23d42de81c70d1a 0x21844a680470152))) (w 0x238012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,11363536652116775165976),(1,572008833682432053),(2,27984879669),(3,14094681636423095124008),(4,1144013269922422896),(5,1917037),(6,190232625348682),(7,129758144192687),(8,14295916634),(9,13825851550),(10,983135),(11,25502294107),(12,734173611150237787),(13,2089050),(14,102816619454622),(15,3615985226843515404313),(16,4132570630348928827422),(17,9371756729744476733512),(18,195733740748805),(19,195720250761257),(20,3984938099075776282632),(21,131957099798588),(22,17047617662),(23,188022595706905),(24,8781713157805590405275),(25,7158192487895150117023),(26,990907380299677786),(27,25503285339),(28,207266465407000),(29,131953275003048),(31,17114234932),(32,36270652577782188994740247),(33,566298482527857442610393163512627866329092),(35,1144013269519695963),(36,1720475121737383995),(37,11275534473),(38,8892375588604059369636),(39,15704465499),(40,1058457525413044379),(42,129206106529950),(43,1148546555893424179),(44,414364154624098324),(45,1842014031989407748),(46,1715923138765963289),(47,11476992165),(48,1396146124611698710),(49,1017924028449775785),(50,210015244501039),(51,6641399890215816462389),(52,17114734827),(53,9408902456312118132936),(55,13691617436),(56,102266796179507),(57,856739739850376759401481920540),(58,131957033337000),(59,114852638836342879890423812),(60,1747438439814627332),(61,1769956437951479812),(62,1783467236833591300),(63,10201530392),(64,17114734779),(65,12080578612),(66,1736824),(67,14564262040),(68,13422755912),(69,959373385405841557),(70,1071986469458370723),(71,17249059056),(72,16107110512),(73,12214796342),(74,113945944453610362674331652),(75,1032559564415801259116992937988),(76,1085486271345270920),(77,1823999633479925764),(78,132503701397594),(79,15704457322),(80,213860246470686),(81,217708537167902),(82,17046683768),(83,208913316618269),(84,139650057314356),(85,215509513912350),(86,1080992561953177711),(87,1396148323769171990),(88,12483231802),(89,881511238342033834291275300917),(90,1751936541212688388),(92,983045),(93,11275272232),(94,229252805451826),(95,1144016572014461048),(96,8117526774614976921781),(97,15704457325),(98,837768494791360532),(99,132506923114622),(100,15704457315),(101,140754603040888),(102,8117526771866264838297),(106,1058458074095050908),(107,1058463023910903898),(108,8892389106550974914650),(109,58492968631378260595836454995511967768),(110,8744747599967760351380),(111,139650057699387),(112,14295916706),(113,999914579554418778),(114,1058459724167856291),(116,129206509453482),(117,71939794188743397942329500),(119,114854704943743880250736693),(120,1787965338231652356),(121,999920077649821786),(122,314473344153917471515975286788),(126,4787230566592684670268368638804058),(127,119998506065966369440251928),(128,71032583247635570348114010),(129,140203572158666),(131,1058448727910678691),(133,927844889882189994),(136,140754603040951),(138,1769960287718621188),(139,15495837030751920357380),(140,17114726612),(141,1463711663290286084),(142,118790096345335697382801426),(143,4685981931720044568617),(144,14161297498),(145,104466155479210),(146,1540300897656430617),(147,596758434229871177646676074586),(149,34155142983842989261160452),(150,129206240960602),(151,129206509461594),(152,38387859393796450428452868),(153,486442642000535602),(155,116012101099610),(156,25503285340),(157,102815008776282),(158,873801142919979098),(159,121510330343514),(161,121510330736730),(163,12618653910393661816923),(164,314460346836157933512206548996),(166,819750800968704165),(170,8121098331),(171,17114259508),(172,842272647664648340),(175,15495837029652341620740),(176,115465772058179096544157803),(177,14352138889383889002526),(178,927844889882149018),(179,1080973869785645147),(181,140203504943291),(182,4685981960857706684457),(183,106396909521794264484691999),(185,66527634612269),(187,1062978717226541146),(189,1148549859797565553),(190,572019282331426889),(191,100067035119783),(192,3062501813999003467780),(194,14463967798672516431927),(195,130857454346403),(196,1765480880501809182),(198,8121049165),(199,1058457525681610842),(200,6577299529),(201,1071986469458436186),(203,216060678782980),(206,7139687983346901266978908468879364),(208,945879886451028119942538387506),(209,71939794188743396801601717),(211,991309),(212,60154260318906063223797990903155015722),(213,76775423459525043369746523),(214,8191345279406614052954),(215,1736884),(216,38387859393769511185694724),(219,8855274924975357632624),(222,589330491430631061169829544090),(225,69827109412943),(226,463044283272051745643356241956),(230,9371999924124690358325),(231,130857454583847),(232,231454445838381),(234,1085496715363180634),(235,2454414223377567042222570042785796),(236,13135405898148362911783),(240,15238159151439983296565),(243,14353287334229856444446),(254,25501802541),(258,8376949636931952454022231090675742),(260,207266465415199),(261,124808865423509),(262,92367433187368),(263,129206710624437),(270,1751970081485447198),(282,1896077569556914217),(288,22971214034791723016847364),(292,479136183723361989740284750751041939775492),(295,3113037),(298,124258908389557),(303,59377654865956),(305,1032474637377022879810537750565),(308,1769974579893338116),(309,127554489802823),(310,22971841336692315527544836),(311,25501851693),(316,213860581916676),(319,13825990843),(321,12214591542),(329,1369121227842879528),(330,1369155862660497452),(332,115758816687716191296962619),(347,299615644465609952325743616004),(350,13020602547),(356,13020651699),(357,8121057371),(384,8228198220861722239142),(394,16040943774),(395,115461787800152708001693806),(399,68312536875834223799582878),(435,1058449279075770522),(438,572017633064091710),(444,1720444884227678255),(461,69826371223643),(471,572019282264277054),(487,8892402629447102455981),(502,16040845470),(512,12986931216838931570757),(513,8855509141298811019459),(514,14228611241),(548,1085495066834026654),(600,1004406083547447455),(612,1396185707433091097),(618,8670987645269411512482),(645,103366643867802),(651,227057674412063),(669,62128514326553),(682,1720444882751307807),(686,544994384287326263),(694,8121057340),(720,69822948237337),(736,918838790138970266),(777,71939757254703061325463722),(820,9371630605861944369161),(882,3481897),(883,1657386792662171721),(888,132507057873052),(895,3416427),(900,3514715),(911,3186971),(919,3186983),(921,3252519),(937,3449141),(944,486442642000461874),(951,3383643),(958,3416411),(959,229254751731762),(962,3252549),(972,3187019),(979,3449175),(992,3514721),(1000,3383659),(1015,227055728476210),(1024,13135541006139197554724),(1028,1071985919098699949),(1031,10805797016),(1065,8855509141299683492042),(1075,195720250826793),(1076,1396161518982586406),(1093,72544330885527005354639528),(1192,66525956980758),(1193,195719647174733),(1201,1720444884026351671),(1202,104466155479194),(1205,3383607),(1206,3088695),(1210,208914793013293),(1217,1396149973036711961),(1243,18790686725),(1249,3383679),(1258,3383639),(1262,3416445),(1263,8120926268),(1266,69827109306430),(1273,3449209),(1275,3514649),(1276,4464440851152175808532),(1277,3416421),(1280,3416373),(1282,1720568580225490976),(1288,23891632164),(1290,1148521271623344282),(1291,208914793062445),(1292,1540282755714572313),(1303,544997684701659209),(1308,210015244214327),(1309,1711563576638349353),(1317,188023938105423),(1318,1071985916682657955),(1325,8121057372),(1329,25502244956),(1332,25636626542),(1333,132505044328614),(1336,1071980969618620585),(1337,7181082669),(1349,210015244656747),(1350,25502244924),(1360,210563725279268),(1362,1720444884228071518),(1363,13691756731),(1371,1540282755110592537),(1378,3449143),(1380,1585329197550370889),(1397,8121098332),(1404,14094344355),(1407,124258908299445),(1408,27985281115),(1413,3481969),(1416,1711570176124502061),(1421,1153024870512328767),(1422,202317723713616),(1425,28186492957),(1431,3449113),(1433,3449189),(1447,38387564232380472663433271),(1448,210015244214303),(1449,210015244181535),(1460,103371791337882714293026871),(1461,1058450378654703779),(1469,25502253147),(1471,572019282465882160),(1474,195720318378052),(1477,1396146124410462255),(1486,25501851677),(1487,130857655910566),(1490,25501802525),(1491,1603421121025130564),(1493,115461271264297046370148446),(1498,8338932739496235008195),(1506,122606352302232),(1511,1540282754305286169),(1534,25502294093),(1538,89471357580218671389024264),(1545,14093884491596361588791),(1548,1603340845535633449),(1553,115465550999020521906536510),(1558,1720568580225597519),(1568,91889283267630803605291016),(1576,188022796804115),(1593,14094370921041806483550),(1602,1396146124410445846),(1629,927844338582708382),(1636,210015244656719),(1645,23891640325),(1653,140203706269879),(1655,56217854791930927072509980),(1682,208923317321788),(1687,93701122785870700609863702),(1703,18791727109),(1704,918833841732616340),(1719,16108069021),(1724,572016532612694076)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474132 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1dfc531853103ad 0xaac4ee835b06ba 0x245c3fe856d0af6 0xc14347800b1292) (w 0x2a41ff8023018e 0x8e0048861129a 0x1d3c62080d90cd1 0x7340e38a3b0136)) (q (w 0x7f4430894d11ea 0x76c05b8060807b 0x6ec0e0804d016a 0xf64155877f00f2) (w 0x245c2bd818d1422 0x31c1828949174e 0x2e94492803d0b6a 0x14372896b03fa))) (q (q (w 0x200c3fd89fb13ba 0x8c498868b0ffa 0x11c004894d10c2 0x19a004c0a9035e) (w 0x153c07a402387fe 0x4c451782b70312 0x1ec3c280230166 0x336c351835d00fa)) (q (w 0x25d44fd8601049e 0x2434687fd13ba 0x9e427640238152 0x159c0c486b302f2) (w 0x2004330865b0382 0x1e43a78785000e 0x93c04d807d00f6 0xd744ba81f507fe)))) (q (q (q (w 0x61201ec6010d46 0x1c48586610ace 0x26c03d874f060a 0xd7401e824f0262) (w 0x275466d89750d46 0x27ec4ee8b0b1386 0x1a343fe88030ff6 0x8c0fa860115d6)) (q (w 0xb2011c0a90012 0x2600480230ca2 0x8e00d8069006d 0x5a401bcc510251) (w 0x285429e831f0a0a 0x234018816b0852 0x1c7c1a78103001e 0x277c2f885830c82))) (q (q (w 0x14a45bd894500f2 0x23c449088671476 0x7f405380250046 0x28043be800513aa) (w 0x1ff43fd89fb13ba 0x2401f801b0d1a 0x1cc0b78036801f 0x1c7c29e89130a0a)) (q (w 0x1e40b583050852 0x4e42f886090206 0x94490852916f6 0x1f040fe80a70046) (w 0x1df4002896b13aa 0x20144fd89dd1402 0x6c34687fd0ff6 0x5540078009007e))))) (q (q (q (q (w 0x1642004c0090036 0x3e30586a3048e 0x8e0a1860d024d 0x13a012c1c1012d) (w 0xd2018c01b00d2 0xb24037812d027e 0x2a9c2e08347044e 0xd2011c02303aa)) (q (w 0x440ea8023031e 0x14cc0698058806b 0x9a201bc355055a 0x2ccc08e403d8c16) (w 0x97c40980d10392 0xdc01e86a3018a 0x20c05883550172 0x8140ba8502806f))) (q (q (w 0x15340b1403f8ede 0x2d4c03b86af0d62 0x2e143738262808f 0x208c5508b331616) (w 0x29cc3008821103e 0x2dec2928034809b 0x24a029c6a1006b 0x20c00180df060a)) (q (w 0x292c3144059814a 0x1abc5d2803d0fb6 0x1e9c40f881700ca 0x14043d9877d0e12) (w 0x14a425e85e70852 0x17e404e85830c5e 0x194405c85f10186 0x14a425e803e807b)))) (q (q (q (w 0x31cc1b880e10046 0x14c40689c30d66 0x6a2011c6510b8a 0x84c1dc87c50fa2) (w 0x2ec1a2813d10ce 0xc14160850b003a 0xdc403b809302d2 0x32435986af008e)) (q (w 0x1e645bd8a8d069e 0x29cc05c8ba500f2 0x6bc01e8023013e 0x284200ec24f0106) (w 0x208440f8b33004a 0x93c5d28079003a 0x29cc06480b9151a 0x6bc01e8023013e))) (q (q (w 0x12fc08a401d8106 0xaac5a987ef0156 0x2ec31283050126 0x219c03286af0382) (w 0x203459989c31422 0x27c064801d1026 0x164058803d0046 0x29404180b9035e)) (q (w 0x3fa00ec009002a 0x27c30c8b9f006e 0x33240f580ab0146 0x2d441bc8aa50d5e) (w 0xc3d2881f0126 0x20c05880bf000a 0xe0488015014a 0x1600984031769)))))) (q (q (q (q (q (w 0x1ec0c280ef0125 0x7f405c824f174a 0x4e048860116f6 0x8b418a800501e5) (w 0xd1409d8051027a 0xe14160850b16d6 0xbb2002c0110b06 0x188c0c481d906fe)) (q (w 0x196c5c58292804b 0x13b2012c74b004a 0x19e42bf817d0082 0x47c2c88801017a) (w 0xaac01281c71832 0x1e9c58580050126 0x207c4118b33158a 0x1cbc3c380131042))) (q (q (w 0x1ec02d834f0a4a 0x1a8c3508b7b00f2 0x2e40fe824f174a 0x203a002c0910c02) (w 0xd3c1db850b060e 0x2ec30982350076 0x160c04883050582 0x3c425f87608027)) (q (w 0x3ec2998001032e 0xbc4254812b01ee 0x180400381d90cc2 0x1ccc05087490556) (w 0x66648b530146 0x65c09580d101b5 0x164416b835d0cf2 0x2d4c00081c7046a)))) (q (q (q (w 0x4c04982ab030a 0x1abc66483710c32 0x270c3e086b300ca 0x2b143d381d11616) (w 0x203440b8b330ea6 0x2e40028813102a 0x18040478015014a 0x13454540018122)) (q (w 0x404f80c9015a 0x6bc00e80910006 0x600480a50106 0x6c29480570265) (w 0x32403480c30106 0xe004800100d2 0xe5411883b10065 0x15403183f7030e))) (q (q (w 0x160c05d8a710b76 0x46a002c0cb0c82 0x71c11a880106ba 0x17bc429844b000a) (w 0x59c56484291012 0x160c3208015001a 0x1dbc59985290172 0x74440b87c1101a)) (q (w 0x180400d80171026 0x20c00080030122 0x12f40f040058012 0x6c00b880d000a) (w 0x20c00180910002 0xf3c07540018012 0x4bc16481648007 0x160ea80e3025a))))) (q (q (q (q (w 0x26dc0108095022d 0x1abc0328209185a 0x270c4f985430072 0x20143e089f70ff6) (w 0x27e446d40078a52 0x2ff403d40099256 0x244a009ccc90156 0x155200ec8dd024a)) (q (w 0xb34000402186f6 0xce17e8000804b 0x132201bc52902bd 0xda01cc69312da) (w 0x244774037804a 0x5240b989108013 0x6a01dc6b112c6 0x3c136403d8596))) (q (q (w 0x2020c025007f 0x73c434404785fe 0x2adc5e7861907de 0x234c2a489090d5e) (w 0x28e4468404d924a 0x3014472405191c2 0x13c414a830d021a 0x281424287310e96)) (q (w 0x2e74032824900f6 0xa0c1378049049e 0x277432883ff122e 0x1f0440186e50ffa) (w 0x25ac4ea804d00a2 0x353c2d987fb1386 0xc3c347880513ee 0x1e2029c0010066)))) (q (q (q (w 0x254413c8679001e 0x34bc0d383ef03ba 0x27ec31780c70b5a 0x1fec4b580af03b6) (w 0x1a3c3fe89dd173a 0x176424080aa80ab 0x5cc191807b0baa 0x252429886a30af6)) (q (w 0x2e7402a81390016 0xe44c18c8506ea 0x14402980f70566 0x27544fb8d4f009a) (w 0x277437f89c312d6 0x1a3c3fe87fb100a 0x42d98033061e 0xc3c00040398062))) (q (q (w 0x1b40a180fc809b 0x4a028c0110b06 0x277450b837916a2 0x353c3fd89c30ffa) (w 0x4e346880513ee 0x93c55b86790081 0x4c46985491212 0x180452d86a302a6)) (q (w 0x27ec01681b71a9e 0x1fec4ea87fd13ba 0x4e346880513ee 0x160c00880d704a9) (w 0xdc01640538002 0xcc009405593e6 0x55a02bc04d0072 0x5c0a34059804a))))))) (q (q (q (q (q (q (w 0x1fec4ea87fd13ba 0xc3c00d80618d1a 0x401c805700b2 0x15e10780008073) (w 0x202cc2b30341 0x3540454063861a 0x17c15e8d5101ce 0x160c02885e90326)) (q (w 0xc3c06e40518002 0x14437880e7027e 0x196000862f00c6 0x270c48680591235) (w 0x1a4432887fb12d6 0xe403280331276 0xb2032c01b0b8a 0x11540a98cef0092))) (q (q (w 0x180458e8b110d46 0x14430c831715d6 0x2c2c3fe89dd00c6 0x1a343fd89c31006) (w 0x94019801b00ca 0x14602c89128093 0x14448682b30361 0x246c49d896b1386)) (q (w 0xcc024884d00cf 0x19434687fb0b8a 0x15c00940498036 0x6c0328011061e) (w 0xcc03340138002 0x1242f88cdb0026 0x1fec3fe89fb0b8a 0x4e00d80650d1a)))) (q (q (q (w 0x15c4159816f0481 0x249448b860b1432 0x14fc59181a710c2 0x4c0038b7b0a52) (w 0x25ac3fe89dd13e6 0x20143e087fb13aa 0xcc03486510d1a 0x25340288920800f)) (q (w 0x180466d80548093 0x14634687fd13f6 0x4c023830f00c1 0x336a023c001000e) (w 0x14402440558c02 0x270c00985c50066 0x1c34687fb12d6 0x1ac2f88b7a8093))) (q (q (w 0x277402380750092 0xe4003868d0ffa 0x102003c0130b06 0x54c48f857b12a6) (w 0x2c66d81390d46 0xe602c89108027 0x70c03c821d0075 0x54c2bd895316a2)) (q (w 0x1fec4e187fd13f6 0x270c01c83570d1a 0x27ec66d87fb12d6 0x1c005868d0ffa) (w 0xee003800b14b6 0x157422c81bf0301 0x245c1068ba71422 0xd5c019803b1292))))) (q (q (q (q (w 0x15b452d801302a6 0x1ff44fd8cdb13ba 0x18c003800b0d22 0x79c01c403b8ca2) (w 0xcc03c81ab0042 0x336c00986a306ae 0x27ec4ee89c312d6 0x1ff43fd852f0a5a)) (q (w 0x1c005868d14b6 0x302009c03b0ca2 0x14940088b8507ae 0xcc5d540218002) (w 0x270c003802d0a92 0x4e009868d0ff6 0x13a01ccaff0001 0x1e009801b000e))) (q (q (w 0x15a009c01d1299 0x2c01e401d8022 0x279429e80048077 0xd9c49d83710242) (w 0x1c1b081d512ca 0xdc49d40058002 0x15442c403d909a 0x336c4a9803e8083)) (q (w 0x1a840a980070642 0x24d401fc0250af6 0x11e3fe89fb13ba 0x2024c2e30001) (w 0xaec000404f86c2 0x156173800080a3 0x202bc2b90001 0x39c000405992ca)))) (q (q (q (w 0x196180800080c3 0x9b2033c0c10001 0x6f40004025804a 0x1b6091800080d7) (w 0x2037caf90001 0x56400040738416 0x1de26a800080eb 0x203dc1a30001)) (q (w 0x334000407d82ee 0x22e0b080008107 0x1a1a000c1c50001 0x1da04ac0510022) (w 0x1442c18641011a 0xe1c116806c812f 0x28620280068137 0xf634589f30079))) (q (q (w 0x9fc03a80610005 0xe1e7807b011a 0xc2f8803514b5 0x18bc34687fd13ba) (w 0x4f2001c0070b06 0x29ac2248cbb07ee 0x2201ac13b0b66 0x13446d891101ee)) (q (w 0x15406780350042 0x164036805f02fe 0x2c4fd804f00a2 0x1a2c3fe89dd0272) (w 0x2600380630066 0x53421084d300a9 0x29ac04c84af07f2 0x14f461140218b66)))))) (q (q (q (q (q (w 0x21c03381ad07ae 0xdc413f83870042 0x14400880330012 0x27ec0258007009e) (w 0x4e429287fb1386 0x13434587fd13ba 0x27745bd800300c6 0xc005868b0ffa)) (q (w 0xc01e80048007 0x15b4023868a800b 0xe00180050016 0x1c002c5830129) (w 0x27944458b1a8013 0x14f425883ed178a 0x26c03e81011ade 0x160c003804d00a2))) (q (q (w 0x27540aa80128043 0xc026868d0ff6 0x41c024810a8027 0x1dc11781ef01ca) (w 0x4c00380510b06 0x19e400740098012 0x14c42a4802516d2 0x13400383211222)) (q (w 0x27ec52d803f02a6 0x1fec4ea87fd13ba 0x104015800b0d1a 0xb434687fd13f6) (w 0x2600480030066 0x3a413f400b8142 0x8bc1b38b6b026e 0x82007c04f0242)))) (q (q (q (w 0x1494007893b011e 0x13c03e85f10d42 0x1a2c3fe89dd0006 0x2e003800b0012) (w 0x240058155126d 0x22c49b400b8006 0x1bfc001893b126a 0x1a2c3fd89c30ffa)) (q (w 0xe003800b0012 0xe7c00c40098062 0x1dc6b78a4d00d6 0x1442c180970c82) (w 0xc004803b0036 0x4640014007800e 0x152001c009000e 0xc05c4007819e))) (q (q (w 0x2e00180848013 0x3e01787a7006d 0x1fc01985a10125 0xc05880a5009a) (w 0x1bc03980748027 0x9411c8011012a 0x93c3508a8d0a66 0x274011809f0642)) (q (w 0x240098015014a 0x9ac53440118006 0x1e9c4e181db09e2 0x44409880d00ba) (w 0x3dc00a80a50b66 0x13403f80330126 0x90c01440118006 0x2a342998025048e))))) (q (q (q (q (w 0x1e200cc0090d42 0x29a410e840102a2 0x2e14013811309e2 0x1e9c4e185170f82) (w 0x203440b8b33165e 0x1140c880191026 0x18c05d80110112 0x274011809f0192)) (q (w 0x540098321014a 0x24c026807f01ee 0x3c00180090066 0x24c052804d00fe) (w 0x3e00180090066 0x284408981bb000d 0x7a003cb33165e 0xc049807f002a))) (q (q (w 0x324019808100e2 0x3c026801b00d2 0x3e00180850006 0x4600780030121) (w 0x13403f40138a76 0xc049801b0026 0x7e30080108033 0x2c0440686210085)) (q (w 0x180400b85290736 0x4400484bd0aa2 0x14c0588003014a 0x67403f40218006) (w 0x20941ab87c1009a 0xddc00a8a391af2 0x2ec0b6801d0126 0x1804031817d0162)))) (q (q (q (w 0x29400880090006 0x5600180210112 0x3c001860102cd 0x21400a80210022) (w 0x2c00280158006 0x160c6398076800b 0xc052854300a2 0x1804580881f010a)) (q (w 0x140018011002a 0x1ae40f78064800b 0xe4675811100ee 0x2e320858300ae) (w 0x40c42984710105 0x34009842900fe 0x19042c1800b0126 0x6c00b880d0ede))) (q (q (w 0x44001800f000a 0x12005c003010a 0x3c008800302f6 0xc04f40058016) (w 0x11dc5a7400b800a 0xd6402d879d0862 0xf142288d2504de 0xa641b683af13ba)) (q (w 0x2b46098377103e 0x3240198093014a 0x44001800b001e 0x260028009003e) (w 0x2dfc41081fb000d 0x2c03f80ad1516 0x140018011003e 0x3dc05d8001001e)))))))) (q (q (w 0x294026807f00c6 0x14406480330126 0x2c00480b1009e 0x44001801f000a) (w 0x7c05280ad0736 0x60028003001e 0x80330031 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h42 h43 h44 h48 h50 h52 h58 h59 h61 h62 h64 h92 h96 h107 h112 h114 h115 h122 h123 h125 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474132 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z974 u52 52),Z1800,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u7 Z297 7),Z3955,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1150 71),(R u7 Z1974 7),(R u121 Z2942 121)⟩,⟨⟨(R Z522 u107 107),Z4058,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u92 Z1404 92),(R Z2297 u61 61),Z3385⟩,⟨(R u71 Z721 71),(R Z1555 u32 32),(R u57 Z2505 57),Z3632⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,Z1034,Z1848,Z2814⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3981,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 Z1200 96),(R u48 Z2016 48),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z580,Z4086,Z580,Z580⟩,Z1428,(R Z2327 u125 125),Z3443⟩,⟨(R u1 Z795 1),Z1578,(R u115 Z2633 115),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3909,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1069 6),Z1890,(R u115 Z2843 115)⟩,⟨⟨(R u65 Z399 65),Z4007,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1255 121),(R u57 (R u43 Z2080 43) 57),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4137,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1468,(R u48 Z2384 48),Z3515⟩,⟨(R u50 Z854 50),(R u1 Z1650 1),Z2693,Z3762⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3937,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1110,(R u70 Z1938 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z457,Z4031,Z457,Z457⟩,Z1303,(R Z2169 u122 122),Z3331⟩,⟨(R u70 Z676 70),(R u96 Z1508 96),(R (R Z2430 u107 107) u112 112),Z3575⟩,⟨Z909,Z1721,Z2739,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,Z980,(R Z1821 u44 44),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u71 Z303 71),Z3961,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1156 71),(R u71 Z1988 71),Z3052⟩,⟨⟨Z528,Z4063,Z528,Z528⟩,(R u96 (R u92 Z1408 92) 96),(R Z2302 u61 61),Z3410⟩,⟨(R u71 Z729 71),(R u96 Z1563 96),(R u121 Z2531 121),Z3642⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3896,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1041,Z1852,(R Z2829 u51 51)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3985,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1216,(R u48 Z2025 48),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R Z601 u5 5),Z4104,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1436,(R u62 (R u48 Z2332 48) 62),Z3472⟩,⟨Z814,(R u96 (R u92 Z1620 92) 96),(R u115 Z2643 115),Z3721⟩⟩,⟨⟨⟨Z164,Z3915,Z164,Z164⟩,(R u6 Z1076 6),(R Z1901 u69 69),Z2847⟩,⟨⟨(R u65 Z409 65),Z4013,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1261 121),(R u121 Z2098 121),Z3295⟩,⟨⟨(R u6 Z644 6),Z4161,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1478 u125 125),(R u48 (R u43 Z2388 43) 48),Z3545⟩,⟨(R u50 Z863 50),(R u65 Z1670 65),Z2703,Z3778⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3941,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),(R u70 Z1946 70),Z2902⟩,⟨⟨Z468,Z4036,Z468,Z468⟩,Z1322,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3339⟩,⟨Z686,Z1513,(R u48 Z2439 48),Z3589⟩,⟨(R u115 Z931 115),(R Z1743 u114 114),(R Z2748 u125 125),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1000,Z1827,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u71 Z311 71),Z3971,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1176,(R u71 Z1997 71),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4072,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u96 (R u92 Z1414 92) 96),Z2309,Z3425⟩,⟨Z739,(R u96 Z1567 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3653⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3901,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1051 u69 69),(R Z1874 u5 5),Z2834⟩,⟨⟨(R u1 Z377 1),Z3991,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1226 57),Z2049,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z610,Z4112,Z610,Z610⟩,(R Z1451 u61 61),(R u62 (R u48 Z2343 48) 62),Z3500⟩,⟨(R u65 Z830 65),(R u96 (R u92 Z1626 92) 96),(R u115 Z2678 115),Z3735⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3921,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),(R u6 Z1914 6),Z2859⟩,⟨⟨Z424,Z4017,Z424,Z424⟩,Z1286,Z2154,(R (R Z3311 u112 112) u126 126)⟩,⟨(R u6 Z651 6),Z1486,(R u43 Z2394 43),Z3563⟩,⟨Z882,(R u65 Z1679 65),Z2712,Z3801⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3945,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1127 7),(R u70 Z1951 70),Z2908⟩,⟨⟨(R u43 Z478 43),Z4044,(R u43 Z478 43),(R u43 Z478 43)⟩,(R (R Z1346 u28 28) u59 59),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3372⟩,⟨(R u7 Z695 7),Z1534,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3598⟩,⟨(R u115 Z942 115),(R u43 Z1748 43),Z2753,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,Z1837,Z2806⟩,⟨⟨Z315,Z3977,Z315,Z315⟩,(R u96 Z1191 96),(R u71 Z2003 71),(R u92 Z3097 92)⟩,⟨⟨(R u92 Z556 92),Z4078,(R u92 Z556 92),(R u92 Z556 92)⟩,(R u96 (R u92 Z1418 92) 96),Z2320,Z3436⟩,⟨(R u96 Z771 96),Z1572,(R u115 Z2624 115),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3905,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1057,Z1883,(R u115 Z2838 115)⟩,⟨⟨(R u1 Z385 1),Z3997,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1246 121),(R Z2063 u112 112),Z3247⟩,⟨⟨Z619,(R Z4120 u42 42),Z619,Z619⟩,Z1459,(R (R Z2379 u112 112) u126 126),Z3509⟩,⟨Z840,Z1640,(R u115 Z2682 115),Z3758⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3931,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1100 70),(R u6 Z1923 6),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z448,Z4023,Z448,Z448⟩,(R Z1294 u58 58),Z2165,Z3320⟩,⟨(R u70 Z667 70),(R u62 Z1491 62),(R u43 Z2401 43),Z3569⟩,⟨(R Z897 u114 114),(R u50 Z1696 50),(R Z2725 u61 61),Z3818⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3949,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u71 Z1142 71),(R u7 Z1967 7),(R u57 Z2926 57)⟩,⟨⟨Z486,Z4049,Z486,Z486⟩,Z1359,(R (R Z2271 u107 107) u112 112),Z3378⟩,⟨(R u7 Z703 7),Z1549,Z2488,Z3611⟩,⟨Z954,(R u115 Z1778 115),(R u62 (R u50 Z2758 50) 62),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z975 u28 28) u52 52),Z1803,(R u50 Z2765 50)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3956,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1152 71),(R u7 Z1976 7),(R u121 Z2943 121)⟩,⟨⟨(R Z524 u107 107),Z4059,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u92 Z1405 92),(R Z2299 u61 61),Z3386⟩,⟨(R u71 Z723 71),(R Z1558 u32 32),(R u121 (R u115 Z2525 115) 121),Z3633⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3884,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1035,Z1849,Z2815⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3982,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u96 Z1204 96),Z2017,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z590,Z4087,Z590,Z590⟩,Z1430,(R Z2328 u125 125),Z3446⟩,⟨(R u1 Z798 1),Z1586,(R u115 Z2636 115),Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3910,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1071 6),Z1892,(R u115 Z2844 115)⟩,⟨⟨(R u65 Z402 65),Z4008,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1257 121),(R u57 Z2081 57),(R Z3261 u125 125)⟩,⟨⟨(R u6 Z635 6),Z4139,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1471,(R u48 Z2385 48),Z3517⟩,⟨Z856,(R u1 Z1653 1),(R Z2699 u114 114),Z3763⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3938,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1113 7),(R u70 Z1940 70),Z2890⟩,⟨⟨Z460,Z4032,Z460,Z460⟩,(R u92 Z1306 92),(R u43 Z2183 43),Z3333⟩,⟨(R u70 Z677 70),(R u96 Z1509 96),(R (R Z2431 u107 107) u112 112),Z3577⟩,⟨(R Z921 u51 51),Z1724,Z2742,Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,(R (R Z1823 u44 44) u52 52),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u71 Z308 71),Z3962,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1158,(R u71 Z1991 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z529,Z4065,Z529,Z529⟩,(R u92 Z1411 92),Z2303,Z3412⟩,⟨(R u71 Z730 71),(R u96 Z1564 96),(R u121 Z2532 121),Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3897,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1043,Z1860,(R Z2831 u51 51)⟩,⟨⟨Z368,Z3986,Z368,Z368⟩,(R u57 Z1220 57),(R u48 Z2028 48),Z3211⟩,⟨⟨(R Z602 u5 5),Z4108,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1440,(R u48 Z2333 48),Z3483⟩,⟨(R u65 Z821 65),(R u96 Z1622 96),(R (R u115 Z2644 115) u123 123),Z3722⟩⟩,⟨⟨⟨Z188,Z3916,Z188,Z188⟩,(R u6 Z1077 6),Z1905,(R u115 Z2849 115)⟩,⟨⟨(R u65 Z411 65),Z4014,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1263,(R u121 Z2100 121),(R u96 Z3297 96)⟩,⟨⟨(R u6 Z647 6),Z4162,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1479 u125 125),(R u48 (R u43 Z2389 43) 48),Z3546⟩,⟨Z866,(R u65 Z1673 65),Z2704,Z3780⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3942,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1122 7),(R u70 Z1947 70),Z2903⟩,⟨⟨Z469,(R Z4037 u42 42),Z469,Z469⟩,Z1334,(R (R u43 Z2192 43) u44 44),Z3341⟩,⟨(R u7 Z688 7),(R u96 Z1518 96),(R u48 Z2444 48),Z3591⟩,⟨(R u115 Z933 115),(R Z1744 u114 114),(R Z2750 u125 125),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1004,Z1828,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u71 Z312 71),Z3972,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1184 u32 32),(R u71 Z1999 71),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4073,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u92 Z1415 92),Z2311,Z3432⟩,⟨(R u48 Z746 48),(R u96 Z1569 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3654⟩⟩,⟨⟨⟨Z88,Z3902,Z88,Z88⟩,(R Z1053 u69 69),(R Z1875 u5 5),Z2835⟩,⟨⟨(R u1 Z379 1),Z3992,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1229 57),(R Z2059 u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z612,(R Z4114 u42 42),Z612,Z612⟩,(R Z1453 u61 61),(R u62 (R u48 Z2345 48) 62),Z3501⟩,⟨(R u65 Z832 65),(R u96 Z1628 96),(R u115 Z2679 115),Z3737⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3922,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),(R u6 Z1918 6),Z2862⟩,⟨⟨Z433,Z4018,Z433,Z433⟩,(R (R Z1291 u28 28) u58 58),Z2158,Z3317⟩,⟨(R u6 Z653 6),Z1487,Z2396,Z3564⟩,⟨(R Z894 u114 114),(R u65 Z1685 65),(R Z2721 u61 61),Z3803⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3946,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1129 7),Z1952,Z2909⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,(R (R Z1347 u28 28) u59 59),Z2263,Z3373⟩,⟨(R u7 Z697 7),Z1545,(R (R u48 Z2459 48) u64 64),Z3602⟩,⟨Z945,(R u43 Z1751 43),(R u50 Z2754 50),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1025 u5 5),Z1839,Z2808⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3978,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1193,(R u71 Z2004 71),(R u92 Z3098 92)⟩,⟨⟨(R u92 Z563 92),(R Z4079 u42 42),(R u92 Z563 92),(R u92 Z563 92)⟩,(R u96 (R u92 Z1419 92) 96),(R Z2323 u125 125),Z3437⟩,⟨(R u96 Z777 96),Z1573,(R u115 Z2626 115),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3906,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1060 6),Z1884,(R u115 Z2839 115)⟩,⟨⟨(R u1 Z386 1),Z3998,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1249 121),Z2064,Z3257⟩,⟨⟨Z622,(R Z4122 u42 42),Z622,Z622⟩,Z1460,(R (R Z2381 u112 112) u126 126),Z3510⟩,⟨Z845,(R u1 Z1644 1),(R u115 Z2683 115),Z3759⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3932,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1102 70),(R u6 Z1924 6),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z450,Z4027,Z450,Z450⟩,(R (R Z1295 u28 28) u58 58),(R Z2166 u122 122),Z3321⟩,⟨(R u70 Z668 70),(R u62 Z1499 62),Z2422,Z3570⟩,⟨Z898,(R u50 Z1699 50),Z2729,Z3820⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3950,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1144 71),(R u7 Z1968 7),(R u57 Z2927 57)⟩,⟨⟨(R u43 Z490 43),Z4051,(R u43 Z490 43),(R u43 Z490 43)⟩,(R Z1374 u123 123),(R (R Z2274 u107 107) u112 112),Z3380⟩,⟨(R u7 Z704 7),Z1550,(R u57 (R u50 Z2493 50) 57),Z3613⟩,⟨Z963,(R u115 Z1784 115),(R u50 Z2760 50),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3863,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z976 u28 28) u52 52),Z1806,(R u62 Z2767 62)⟩,⟨⟨(R u71 Z301 71),(R Z3957 u42 42),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1153 71),(R u7 Z1977 7),(R u121 Z2944 121)⟩,⟨⟨(R Z526 u107 107),Z4060,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u96 (R u92 Z1406 92) 96),(R Z2300 u61 61),Z3388⟩,⟨(R u71 Z726 71),(R u96 Z1561 96),(R u121 (R u115 Z2528 115) 121),Z3635⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3885,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1037,Z1850,Z2820⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3983,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u96 Z1207 96),(R u48 Z2019 48),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z596,Z4089,Z596,Z596⟩,Z1433,Z2329,Z3469⟩,⟨(R u1 Z802 1),(R u96 (R u92 Z1614 92) 96),(R (R u115 Z2641 115) u123 123),Z3718⟩⟩,⟨⟨⟨Z161,Z3911,Z161,Z161⟩,(R u6 Z1073 6),Z1895,(R u115 Z2845 115)⟩,⟨⟨(R u65 Z405 65),Z4009,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1258 121),(R u57 Z2083 57),(R Z3262 u123 123)⟩,⟨⟨(R u6 Z638 6),Z4158,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1476 u125 125),(R u48 Z2386 48),Z3519⟩,⟨(R u50 Z858 50),(R u1 Z1658 1),Z2700,Z3775⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3939,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1116 7),(R u70 Z1941 70),Z2896⟩,⟨⟨Z463,Z4033,Z463,Z463⟩,(R u92 Z1307 92),(R u43 Z2185 43),Z3335⟩,⟨(R u70 Z679 70),(R u96 Z1510 96),(R (R Z2433 u107 107) u112 112),Z3578⟩,⟨(R Z924 u51 51),Z1730,Z2745,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 Z986 92),(R (R Z1824 u44 44) u52 52),Z2782⟩,⟨⟨(R u71 Z309 71),Z3969,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1163,(R u71 Z1993 71),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z532,(R Z4066 u42 42),Z532,Z532⟩,(R u96 (R u92 Z1412 92) 96),Z2304,Z3413⟩,⟨(R u71 Z732 71),(R u96 Z1565 96),(R u50 Z2548 50),Z3651⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3898,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1045,Z1866,(R Z2832 u51 51)⟩,⟨⟨(R u1 Z370 1),Z3987,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1223 57),Z2034,Z3231⟩,⟨⟨(R Z604 u5 5),Z4109,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1442,(R u62 Z2337 62),Z3491⟩,⟨(R u65 Z824 65),(R u96 (R u92 Z1624 92) 96),(R (R u115 Z2645 115) u123 123),Z3724⟩⟩,⟨⟨⟨Z189,(R Z3917 u42 42),Z189,Z189⟩,(R u70 Z1086 70),(R u6 Z1909 6),(R u115 Z2850 115)⟩,⟨⟨Z417,Z4015,Z417,Z417⟩,Z1269,(R u121 Z2107 121),(R u96 Z3299 96)⟩,⟨⟨(R u6 Z648 6),Z4164,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1480 u125 125),(R u48 Z2390 48),Z3547⟩,⟨Z872,(R u65 Z1675 65),Z2707,Z3782⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3943,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1124 7),(R u70 Z1949 70),Z2906⟩,⟨⟨Z474,Z4039,Z474,Z474⟩,(R (R Z1344 u28 28) u59 59),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3352⟩,⟨(R u7 Z691 7),(R u96 Z1519 96),(R u48 Z2450 48),Z3593⟩,⟨(R u115 Z937 115),(R Z1745 u114 114),(R Z2751 u125 125),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1013,Z1833,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u71 Z313 71),Z3973,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1187 u32 32),(R u71 Z2000 71),Z3095⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4074,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u92 Z1416 92),Z2315,Z3433⟩,⟨(R u48 Z752 48),(R u96 Z1570 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3903,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1055 u69 69),Z1880,Z2836⟩,⟨⟨(R u1 Z382 1),(R Z3993 u42 42),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1231 57),(R Z2061 u112 112),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z616,(R Z4118 u42 42),Z616,Z616⟩,(R Z1454 u61 61),Z2360,Z3505⟩,⟨(R u65 Z835 65),(R u96 (R u92 Z1631 92) 96),(R u115 Z2680 115),Z3739⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3929,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),(R u6 Z1920 6),Z2869⟩,⟨⟨(R Z443 u42 42),Z4020,(R Z443 u42 42),(R Z443 u42 42)⟩,(R (R Z1292 u28 28) u58 58),Z2161,Z3318⟩,⟨(R u70 Z661 70),(R u62 Z1488 62),Z2398,Z3566⟩,⟨(R Z895 u114 114),Z1687,(R Z2722 u61 61),Z3805⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3947,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1130 7),Z1958,Z2910⟩,⟨⟨(R u43 Z481 43),Z4047,(R u43 Z481 43),(R u43 Z481 43)⟩,(R Z1348 u59 59),Z2264,Z3375⟩,⟨(R u7 Z700 7),Z1546,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3606⟩,⟨Z951,(R Z1769 u51 51),(R u62 Z2755 62),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1027 u5 5),Z1846,Z2809⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3979,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u96 Z1194 96),Z2005,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u92 Z569 92),Z4081,(R u92 Z569 92),(R u92 Z569 92)⟩,(R u96 (R u92 Z1420 92) 96),(R Z2325 u125 125),Z3439⟩,⟨(R Z787 u112 112),Z1575,(R u115 Z2627 115),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3907,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1063 6),Z1886,Z2840⟩,⟨⟨Z391,Z4005,Z391,Z391⟩,(R u121 Z1251 121),(R u57 (R u43 Z2076 43) 57),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z625,Z4135,Z625,Z625⟩,Z1465,Z2382,Z3512⟩,⟨Z847,(R u1 Z1647 1),Z2690,Z3760⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3933,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1103 70),(R u6 Z1925 6),(R Z2883 u64 64)⟩,⟨⟨Z451,Z4028,Z451,Z451⟩,(R u92 Z1298 92),(R Z2167 u122 122),Z3327⟩,⟨(R u70 Z670 70),(R u62 Z1500 62),Z2424,Z3572⟩,⟨Z900,(R u50 Z1705 50),Z2730,Z3823⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3951,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1146 71),(R u7 Z1971 7),(R u57 Z2928 57)⟩,⟨⟨(R u43 Z493 43),(R Z4052 u42 42),(R u43 Z493 43),(R u43 Z493 43)⟩,(R u96 (R u92 Z1402 92) 96),Z2276,Z3382⟩,⟨(R u7 Z706 7),Z1552,(R u57 (R u50 Z2496 50) 57),Z3620⟩,⟨(R Z972 u28 28),(R Z1794 u107 107),(R u62 Z2761 62),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3864,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z977 u28 28) u52 52),(R (R Z1820 u44 44) u52 52),(R u62 Z2768 62)⟩,⟨⟨(R u71 Z302 71),(R Z3958 u42 42),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1155 71),(R u7 Z1978 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z527,Z4062,Z527,Z527⟩,(R u96 (R u92 Z1407 92) 96),(R Z2301 u61 61),Z3390⟩,⟨(R u71 Z727 71),(R u96 Z1562 96),(R u121 (R u115 Z2529 115) 121),Z3641⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3895,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1039,Z1851,Z2821⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3984,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1212,(R u48 Z2022 48),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z599,(R Z4102 u42 42),Z599,Z599⟩,Z1434,(R u48 Z2331 48),Z3470⟩,⟨(R u1 Z804 1),(R u96 (R u92 Z1618 92) 96),(R (R u115 Z2642 115) u123 123),Z3719⟩⟩,⟨⟨⟨Z163,Z3912,Z163,Z163⟩,(R u6 Z1074 6),(R Z1900 u69 69),Z2846⟩,⟨⟨(R u65 Z408 65),Z4010,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1260 121),(R u121 Z2096 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u6 Z641 6),Z4159,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1477 u125 125),(R u48 (R u43 Z2387 43) 48),Z3524⟩,⟨(R u50 Z860 50),Z1661,Z2701,Z3776⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3940,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1118 7),(R u70 Z1944 70),Z2898⟩,⟨⟨Z466,Z4034,Z466,Z466⟩,(R Z1320 u122 122),(R u43 Z2188 43),Z3337⟩,⟨Z682,Z1512,(R u48 Z2437 48),Z3579⟩,⟨(R u115 Z928 115),(R Z1742 u114 114),(R Z2747 u125 125),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z995 92),(R (R Z1825 u44 44) u52 52),Z2783⟩,⟨⟨(R u71 Z310 71),Z3970,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1170,(R u71 Z1994 71),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z538,Z4068,Z538,Z538⟩,(R u96 (R u92 Z1413 92) 96),Z2306,Z3415⟩,⟨Z735,(R u96 Z1566 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3652⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3900,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1048,Z1869,(R u115 Z2833 115)⟩,⟨⟨(R u1 Z373 1),Z3988,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1225 57),Z2043,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z609,Z4110,Z609,Z609⟩,(R Z1450 u61 61),(R u62 Z2339 62),Z3498⟩,⟨(R u65 Z828 65),(R u96 (R u92 Z1625 92) 96),(R (R u115 Z2646 115) u123 123),Z3733⟩⟩,⟨⟨⟨Z190,(R Z3918 u42 42),Z190,Z190⟩,(R u70 Z1089 70),(R u6 Z1912 6),Z2856⟩,⟨⟨Z421,Z4016,Z421,Z421⟩,Z1274,(R u121 Z2109 121),(R u96 Z3308 96)⟩,⟨⟨(R u6 Z650 6),Z4166,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1481,(R u48 Z2392 48),Z3550⟩,⟨Z876,(R u65 Z1676 65),Z2710,Z3783⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3944,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1126 7),(R u70 Z1950 70),Z2907⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,(R (R Z1345 u28 28) u59 59),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3353⟩,⟨(R u7 Z694 7),(R Z1532 u126 126),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3596⟩,⟨(R u115 Z939 115),Z1746,(R Z2752 u125 125),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1019,Z1836,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3974,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1189 u32 32),(R u71 Z2002 71),(R u92 Z3096 92)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4076,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u92 Z1417 92),Z2317,Z3434⟩,⟨(R Z760 u32 32),Z1571,(R u115 Z2621 115),Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1056 u69 69),Z1881,(R u115 Z2837 115)⟩,⟨⟨(R u1 Z383 1),(R Z3994 u42 42),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1232 57),(R Z2062 u112 112),Z3245⟩,⟨⟨Z618,(R Z4119 u42 42),Z618,Z618⟩,Z1457,Z2362,Z3508⟩,⟨(R u65 Z837 65),(R u96 Z1637 96),(R u115 Z2681 115),Z3756⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3930,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1099 70),(R u6 Z1921 6),Z2875⟩,⟨⟨(R Z446 u42 42),(R Z4021 u42 42),(R Z446 u42 42),(R Z446 u42 42)⟩,(R (R Z1293 u28 28) u58 58),(R Z2164 u122 122),Z3319⟩,⟨(R u70 Z664 70),(R u62 Z1490 62),(R u43 Z2399 43),Z3568⟩,⟨(R Z896 u114 114),Z1693,(R Z2724 u61 61),Z3806⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3948,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u71 Z1139 71),(R u7 Z1962 7),Z2911⟩,⟨⟨(R u43 Z484 43),Z4048,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u92 Z1349 92),Z2265,Z3376⟩,⟨(R u7 Z701 7),Z1547,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3610⟩,⟨Z952,(R u115 Z1775 115),Z2757,Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3882,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1032,Z1847,Z2810⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3980,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 Z1198 96),Z2011,(R u62 Z3178 62)⟩,⟨⟨Z575,Z4085,Z575,Z575⟩,(R u92 Z1425 92),(R Z2326 u125 125),Z3441⟩,⟨Z792,Z1576,(R u115 Z2630 115),Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3908,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1067 6),Z1889,Z2841⟩,⟨⟨(R u65 Z396 65),Z4006,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1252 121),(R u57 (R u43 Z2078 43) 57),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z627 u69 69),Z4136,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1466,(R u48 (R u43 Z2383 43) 48),Z3514⟩,⟨(R u50 Z849 50),(R u1 Z1649 1),Z2692,Z3761⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3934,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1105,(R u70 Z1935 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z454,Z4029,Z454,Z454⟩,Z1301,(R Z2168 u122 122),Z3328⟩,⟨(R u70 Z674 70),(R Z1502 u32 32),(R (R Z2429 u107 107) u112 112),Z3574⟩,⟨Z903,(R Z1715 u42 42),Z2736,Z3824⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3952,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1148 71),(R u7 Z1973 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z495,Z4054,Z495,Z495⟩,(R u92 Z1403 92),Z2283,Z3384⟩,⟨(R u71 Z714 71),Z1553,(R u57 (R u50 Z2497 50) 57),Z3629⟩,⟨(R (R Z973 u28 28) u52 52),Z1799,(R u62 Z2762 62),Z3860⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
