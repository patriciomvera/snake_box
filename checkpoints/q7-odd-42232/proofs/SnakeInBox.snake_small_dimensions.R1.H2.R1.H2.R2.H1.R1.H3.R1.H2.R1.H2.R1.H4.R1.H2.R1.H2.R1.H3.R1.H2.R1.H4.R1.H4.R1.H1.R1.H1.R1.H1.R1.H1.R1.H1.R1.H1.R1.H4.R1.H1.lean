import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375457) (lf 286739) (lf 286739)) (lf 58827831877675) (lf 5570617411) (lf 131407277777063)) (node (node (lf 954862087250813074) (lf 138548666662936) (lf 954862087250813074) (lf 954862087250813074)) (lf 11215908654132681343016) (lf 129206509478091) (lf 7449927727)) (node (node (lf 4093911069) (lf 139651399532616) (lf 4093911069) (lf 4093911069)) (lf 106115288719513) (lf 6107603027) (lf 17114833089)) (node (lf 1368227) (lf 139100905971869) (lf 6241820749) (lf 3244331))) (node (node (node (lf 630813) (lf 3457387) (lf 630813) (lf 630813)) (lf 1417261) (lf 112163609419970) (lf 8121032745)) (node (node (lf 18143619768341) (lf 102266661453876) (lf 18143619768341) (lf 18143619768341)) (lf 837769598329962642) (lf 7315529805) (lf 1144045712696983758)) (node (node (lf 2214846491) (lf 2064508) (lf 2214846491) (lf 2214846491)) (lf 9150449853405433594008) (lf 121510599237781) (lf 3416479)) (node (lf 56627600613411) (lf 69823216705591) (lf 1135028616763703452) (lf 3522871))) (node (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (lf 15906250925) (lf 113263121064130) (lf 13355938164705535475754)) (node (node (lf 119309428007061) (lf 1490998) (lf 119309428007061) (lf 119309428007061)) (lf 1396149973103861798) (lf 5436465227) (lf 2039929)) (node (lf 12819095707) (lf 855787295844155546) (lf 136903762026697) (lf 3211535)) (node (lf 127005875298467) (lf 140200551866543) (lf 69825364451407) (lf 3178821))) (node (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 128107668906181) (lf 68726792478765)) (node (node (lf 102814874558611) (lf 109964048269376) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023607) (lf 14966972615) (lf 16980484317)) (node (lf 106113677893785) (lf 95507501207548606221221916) (lf 122610379350171) (lf 3195163)) (node (lf 128104447402149) (lf 11806208974138999439392) (lf 193520221159456) (lf 3391829)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (lf 10994736874783114616866) (lf 13624713411) (lf 130857454854310)) (node (node (lf 2080579607) (lf 102265856147496) (lf 2080579607) (lf 2080579607)) (lf 106114751766697) (lf 120410416439491) (lf 69826438324303)) (node (node (lf 6241624093) (lf 128657088397396) (lf 6241624093) (lf 6241624093)) (lf 136901614297241) (lf 680003) (lf 17047716032)) (node (lf 29140078338083) (lf 9298023808194401632412) (lf 8389369885) (lf 3211569))) (node (node (node (lf 1679517) (lf 3408241) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 1630279) (lf 136904835915945)) (node (node (lf 10330428896601853558792) (lf 119858847760436) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1387141674337476628) (lf 14027432139) (lf 1144045712428351662)) (node (node (lf 2080595991) (lf 138553901154406) (lf 2080595991) (lf 2080595991)) (lf 11584834534455803985946) (lf 990910679573102740) (lf 3547567)) (node (lf 30239724199971) (lf 69823216672799) (lf 778331) (lf 3506491))) (node (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 1646665) (lf 130307900137643)) (node (node (lf 7969822186296669536392) (lf 138550679928886) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416639143) (lf 5302214727) (lf 206716307046456)) (node (lf 14966841503) (lf 68723839311931) (lf 136354006204616) (lf 3326223)) (node (lf 1035927981531652258) (lf 7084410014100092207262) (lf 140202699612367) (lf 3162439))) (node (node (node (lf 10182981059645553156114) (lf 92369177608216) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16040452267) (lf 128107668906121) (lf 139104127639725)) (node (node (lf 120409073901723) (lf 126456722931776) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542185) (lf 1712209) (lf 2089087)) (node (lf 105563922071704) (lf 106115557187757) (lf 122060556427418) (lf 3178785)) (node (lf 97318121808009) (lf 12953575585) (lf 7181459523) (lf 3359063)))) (node (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 46734412128323) (lf 1908841)) (node (node (lf 10256632915856673923090) (lf 119858042454056) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1532085) (lf 981897982156300482) (lf 110621361574202983892762670)) (node (node (lf 14832345243) (lf 1785946) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 51132995624981) (lf 3187075)) (node (lf 99517145063587) (lf 35738356244527) (lf 121510733455565) (lf 3473717))) (node (node (node (lf 148439304618014) (lf 3359091) (lf 148439304618014) (lf 148439304618014)) (lf 7315234853) (lf 5302181955) (lf 136355080093864)) (node (node (lf 119307280507029) (lf 136351522422836) (lf 119307280507029) (lf 119307280507029)) (lf 12416622741) (lf 14027432133) (lf 7449944145)) (node (node (lf 6375596055) (lf 139653681234026) (lf 6375596055) (lf 6375596055)) (lf 1414164371814563866) (lf 990910679573102740) (lf 3227913)) (node (lf 10847144907794660253730) (lf 140200686117051) (lf 778319) (lf 3277119))) (node (node (node (lf 1237139) (lf 3416479) (lf 1237139) (lf 1237139)) (lf 4228259887) (lf 12101532530700077023240) (lf 1071986469458493610)) (node (node (lf 50031738724379) (lf 116560715481146) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 7449862223) (lf 16711884985)) (node (lf 2214846489) (lf 68723570860077) (lf 1794139) (lf 3277077)) (node (lf 31338833158153) (lf 9371810785588483047582) (lf 139652943790238) (lf 3408201))) (node (node (node (lf 117108525670547) (lf 105563317338136) (lf 117108525670547) (lf 117108525670547)) (lf 8781505959783715651750) (lf 8560262138234951729288) (lf 138554371571884)) (node (node (lf 981886983818403986) (lf 139650862661696) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279119913) (lf 5436448841) (lf 210015244501054)) (node (lf 6644080675) (lf 139100906021037) (lf 1810525) (lf 3227941)) (node (lf 8560118009301034123428) (lf 12953460897) (lf 61029808365639) (lf 3490135)))) (node (node (node (node (lf 11275534473) (lf 3506535) (lf 11275534473) (lf 11275534473)) (lf 837765199746654370) (lf 112713432342723) (lf 66527500755017)) (node (node (lf 86871620378770) (lf 136350717116456) (lf 86871620378770) (lf 86871620378770)) (lf 1499299) (lf 5436448843) (lf 140203773485263)) (node (node (lf 14832345237) (lf 139652607492186) (lf 14832345237) (lf 14832345237)) (lf 136902151184553) (lf 1531274456545771540) (lf 3260675)) (node (lf 98967322140834) (lf 35738356211743) (lf 139103053766813) (lf 3408183))) (node (node (node (lf 13825851550) (lf 3252619) (lf 13825851550) (lf 13825851550)) (lf 12684992683) (lf 113812943986883) (lf 59930565173291)) (node (node (lf 88520954912905) (lf 105565330604086) (lf 88520954912905) (lf 88520954912905)) (lf 103915996881045) (lf 15906480325) (lf 1657385142991847472)) (node (lf 10805829783) (lf 12819325099) (lf 188022797254726) (lf 3260685)) (node (lf 100617059377319) (lf 140200686117039) (lf 8523603999) (lf 3440961))) (node (node (node (lf 46730922074131) (lf 3539325) (lf 46730922074131) (lf 46730922074131)) (lf 4228243495) (lf 110514274869385) (lf 8389501035)) (node (node (lf 10404368998033204142098) (lf 128655343566906) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813337) (lf 16040730831) (lf 208915598770268)) (node (lf 4362346521) (lf 68723839311925) (lf 12765570287955625000986) (lf 3277079)) (node (lf 89464347826474012186542088) (lf 35738222010401) (lf 193520355475536) (lf 3162443))) (node (node (node (lf 117110136316053) (lf 1245208) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605737) (lf 12175256455500821782594) (lf 7449960527)) (node (node (lf 1946378261) (lf 126457259802696) (lf 1946378261) (lf 1946378261)) (lf 66524816023577) (lf 14027440332) (lf 17114718399)) (node (lf 11208532131) (lf 139101174472885) (lf 6241869853) (lf 3424553)) (node (lf 8560118009301034107016) (lf 5033730115) (lf 13208364209916567371814) (lf 3490139))))) (node (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (lf 32438747488291) (lf 6644359235) (lf 128108608413863)) (node (node (lf 954862087519248530) (lf 139648178307096) (lf 954862087519248530) (lf 954862087519248530)) (lf 97318524526761) (lf 120410282221763) (lf 8523735119)) (node (node (lf 6241394717) (lf 119860995244116) (lf 6241394717) (lf 6241394717)) (lf 136902151184567) (lf 5704933443) (lf 17114800321)) (node (lf 1400995) (lf 7084401006900703232156) (lf 8389369941) (lf 3260715))) (node (node (node (lf 630829) (lf 3285391) (lf 630829) (lf 630829)) (lf 3288703019) (lf 116561655931074) (lf 7047028777)) (node (node (lf 13745439023113) (lf 105565196386356) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 6241755205) (lf 1144045712696983726)) (node (node (lf 2214846487) (lf 2080894) (lf 2214846487) (lf 2214846487)) (lf 9150449853405433495704) (lf 119311307415701) (lf 3449251)) (node (lf 30239724216359) (lf 69823216705583) (lf 1135028616763637916) (lf 3359035))) (node (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 126457260597442) (lf 13355929156955920744490)) (node (node (lf 6789122479188201341064) (lf 126456051843126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1396149973103861782) (lf 5436465223) (lf 25233924200)) (node (lf 14966579355) (lf 1548349) (lf 119311307448473) (lf 3244303)) (node (lf 127005875364007) (lf 140200551866527) (lf 69825364451359) (lf 3195205))) (node (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 119310502109321) (lf 8389501005)) (node (node (lf 120407060603027) (lf 116561118134336) (lf 120407060603027) (lf 120407060603027)) (lf 31339772715033) (lf 16040714439) (lf 16980484285)) (node (lf 88521290514584) (lf 95509714830349899919622172) (lf 121510733373595) (lf 3244315)) (node (lf 128104984289447) (lf 12953575613) (lf 7181492323) (lf 3424597)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (lf 102816082665643) (lf 13624729795) (lf 127558852591782)) (node (node (lf 3691192343) (lf 105564391079976) (lf 3691192343) (lf 3691192343)) (lf 105564995961004) (lf 129206509461699) (lf 69826438324271)) (node (node (lf 10805813403) (lf 136353669906516) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 679955) (lf 17047683264)) (node (lf 29140078370853) (lf 9298023808193998979228) (lf 68725718556749) (lf 3375413))) (node (node (node (lf 1679533) (lf 3441009) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 4899528771) (lf 128108608430249)) (node (node (lf 88520954929301) (lf 1474612) (lf 88520954929301) (lf 88520954929301)) (lf 1387139475112755220) (lf 13758980293) (lf 7449976937)) (node (node (lf 4228112411) (lf 139653412798566) (lf 4228112411) (lf 4228112411)) (lf 1414164371881812010) (lf 120960776315028) (lf 3383707)) (node (lf 56628003266595) (lf 96111964126363120197550110) (lf 6376087631) (lf 3522875))) (node (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 44535120453701) (lf 131407411765419)) (node (node (lf 7969822190145161576584) (lf 139650191573046) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091751) (lf 7449731147) (lf 206716307046456)) (node (lf 8191210140627843104918) (lf 33539064504365) (lf 119311240331416) (lf 3178773)) (node (lf 1384489) (lf 9371810785588751548590) (lf 140202699612319) (lf 3227975))) (node (node (node (lf 99516071190675) (lf 98966247473176) (lf 99516071190675) (lf 99516071190675)) (lf 12819226791) (lf 8560262142083443769540) (lf 138554371817676)) (node (node (lf 120409073868947) (lf 128655746220096) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542169) (lf 5436465225) (lf 69826438225983)) (node (lf 1335331) (lf 106115557187741) (lf 999920078253801626) (lf 3211553)) (node (lf 128104984289445) (lf 12953559225) (lf 7181459491) (lf 3408215)))) (node (node (node (node (lf 145138219417609) (lf 3408231) (lf 145138219417609) (lf 145138219417609)) (lf 129204361715875) (lf 46734412161093) (lf 8121032807)) (node (node (lf 87421443301523) (lf 1376296) (lf 87421443301523) (lf 87421443301523)) (lf 1482915) (lf 1053955576194228418) (lf 140203773485287)) (node (node (lf 10805813397) (lf 126458467762266) (lf 10805813397) (lf 10805813397)) (lf 136901614280873) (lf 46734814781461) (lf 3195139)) (node (lf 99517413499043) (lf 35738356244511) (lf 139103053766869) (lf 3506485))) (node (node (node (lf 1433759) (lf 3391859) (lf 1433759) (lf 1433759)) (lf 7315365933) (lf 6912794691) (lf 128108541313192)) (node (node (lf 119307817394327) (lf 138550545711156) (lf 119307817394327) (lf 119307817394327)) (lf 12685058197) (lf 14832771277) (lf 1657385143260479568)) (node (node (lf 6375858207) (lf 138555109113976) (lf 6375858207) (lf 6375858207)) (lf 12819341499) (lf 6376022039) (lf 3178765)) (node (lf 96218610196643) (lf 106115691372719) (lf 1040479) (lf 3350935))) (node (node (node (lf 1269907) (lf 3441021) (lf 1269907) (lf 1269907)) (lf 7449485359) (lf 12101532530700077006856) (lf 129758144315562)) (node (node (lf 50031738740763) (lf 119859250413626) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 14027448523) (lf 136904835801273)) (node (lf 4362346527) (lf 68723570860061) (lf 52233044189211) (lf 3326229)) (node (lf 57728185999397) (lf 9371806279240076607646) (lf 139652943691934) (lf 3424585))) (node (node (node (lf 117110136283283) (lf 109961363914776) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 8560262142083443769480) (lf 1957999)) (node (node (lf 981886983952621714) (lf 116561655005256) (lf 981886983952621714) (lf 981886983952621714)) (lf 66524279119897) (lf 663629) (lf 1720444884026638398)) (node (lf 2886000675) (lf 139100906021021) (lf 6241869909) (lf 3309861)) (node (lf 8560081976655523119240) (lf 7121298999747529801888) (lf 56631493189671) (lf 3359067)))) (node (node (node (node (lf 13423018121) (lf 3539303) (lf 13423018121) (lf 13423018121)) (lf 1053937981860438178) (lf 117111478853827) (lf 66527500754985)) (node (node (lf 100065759912082) (lf 138549740404776) (lf 100065759912082) (lf 100065759912082)) (lf 1499283) (lf 5167996997) (lf 140203773485231)) (node (node (lf 14832607389) (lf 1884262) (lf 14832607389) (lf 14832607389)) (lf 136902151184537) (lf 1531270608053633044) (lf 3293443)) (node (lf 98967590576290) (lf 69823350956087) (lf 139103053717709) (lf 3424567))) (node (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 127007083520195) (lf 61030076801099)) (node (node (lf 119307817394325) (lf 109963377180726) (lf 119307817394325) (lf 119307817394325)) (lf 846777897163456660) (lf 15906611405) (lf 1657384043480219696)) (node (lf 12819112095) (lf 12819325083) (lf 188022797254678) (lf 3293453)) (node (lf 127005338443943) (lf 140200686117023) (lf 6376087631) (lf 3506497))) (node (node (node (lf 46732801122323) (lf 3359103) (lf 46732801122323) (lf 46732801122323)) (lf 7449468967) (lf 128107668906183) (lf 7315742797)) (node (node (lf 87421711769747) (lf 136351925076026) (lf 87421711769747) (lf 87421711769747)) (lf 66524279136309) (lf 13893198023) (lf 208915598770236)) (node (lf 10625612834976808796184) (lf 68723839311901) (lf 12765570287955624935450) (lf 3375385)) (node (lf 89464347826477860678565896) (lf 11806208975238779568176) (lf 193520355475488) (lf 3195211))) (node (node (node (lf 117110136348821) (lf 126454038577176) (lf 117110136348821) (lf 117110136348821)) (lf 3288703017) (lf 12175328513094859710530) (lf 7449960495)) (node (node (lf 4093878299) (lf 128656283091016) (lf 4093878299) (lf 4093878299)) (lf 66524279021593) (lf 14027440328) (lf 17114587327)) (node (lf 11476967587) (lf 139101174472877) (lf 68725718605909) (lf 3457321)) (node (lf 1400875) (lf 5570601027) (lf 13208337187768711561254) (lf 3539291))))) (node (node (node (node (node (lf 141841429446674) (lf 3440993) (lf 141841429446674) (lf 141841429446674)) (lf 58827831894059) (lf 6644392003) (lf 131407143297191)) (node (node (lf 1237015) (lf 98967321215016) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 129206375243971) (lf 8523735087)) (node (node (lf 4093878293) (lf 1736788) (lf 4093878293) (lf 4093878293)) (lf 101717107875993) (lf 5704933395) (lf 16980582593)) (node (lf 1351717) (lf 9298023808194401697964) (lf 6241820701) (lf 3309867))) (node (node (node (lf 147339658756124) (lf 3342703) (lf 147339658756124) (lf 147339658756124)) (lf 3020251173) (lf 116561924366530) (lf 66527500509225)) (node (node (lf 18143619768329) (lf 109963242962996) (lf 18143619768329) (lf 18143619768329)) (lf 33538661720085) (lf 7315497029) (lf 1076488969238724782)) (node (node (lf 4228128799) (lf 128658296356966) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 121510330671253) (lf 3482023)) (node (lf 56628003282983) (lf 69823216705567) (lf 1135028616360984732) (lf 3391803))) (node (node (node (lf 5570224147) (lf 3506553) (lf 5570224147) (lf 5570224147)) (lf 15906218149) (lf 126457663258823) (lf 131407546245323)) (node (node (lf 7969714099905612644488) (lf 128655075131446) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1396146674501730326) (lf 6376005711) (lf 206716307046456)) (node (lf 12819095703) (lf 35738222026805) (lf 136903762026649) (lf 3260687)) (node (lf 819750800968704162) (lf 140200551833775) (lf 8523604047) (lf 3227973))) (node (node (node (lf 10182836931263069331474) (lf 3506559) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11745452199) (lf 128106595131529) (lf 8389500973)) (node (node (lf 120409073885339) (lf 119859653066816) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 16040845519) (lf 16980353213)) (node (lf 105563922088092) (lf 95509714816837451367415836) (lf 122610245001371) (lf 3277083)) (node (lf 128105521160359) (lf 12953575609) (lf 6913024067) (lf 3490133)))) (node (node (node (node (lf 13020446866) (lf 3539297) (lf 13020446866) (lf 13020446866)) (lf 129204361732267) (lf 111063963566275) (lf 1071984270166769830)) (node (node (lf 3691175955) (lf 109962437656616) (lf 3691175955) (lf 3691175955)) (lf 105564995961000) (lf 129207314800843) (lf 69826438291535)) (node (node (lf 10537361557) (lf 138552693194836) (lf 10537361557) (lf 10537361557)) (lf 106115288703129) (lf 6107586627) (lf 16913465536)) (node (lf 1315075283132653602) (lf 1564735) (lf 68725718556701) (lf 3391797))) (node (node (node (lf 13691617436) (lf 3457393) (lf 13691617436) (lf 13691617436)) (lf 7315267629) (lf 5302198343) (lf 136904835670185)) (node (node (lf 84122774184073) (lf 126455917625396) (lf 84122774184073) (lf 84122774184073)) (lf 1387141674136010772) (lf 14832738507) (lf 7449976913)) (node (node (lf 6375596059) (lf 136355146301546) (lf 6375596059) (lf 6375596059)) (lf 1414164371881811994) (lf 118761551593620) (lf 3178761)) (node (lf 56628540137507) (lf 106115691405487) (lf 8523604059) (lf 3277117))) (node (node (node (lf 1220755) (lf 3375485) (lf 1220755) (lf 1220755)) (lf 3288719403) (lf 57729796874311) (lf 130857723322570)) (node (node (lf 7969822190145161560200) (lf 105565599039546) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12819292327) (lf 6375989319) (lf 16712016089)) (node (lf 1318945) (lf 33539064504349) (lf 136354006204568) (lf 3195157)) (node (lf 26940786663433) (lf 9371810785588751548574) (lf 139652943790286) (lf 3342663))) (node (node (node (lf 117108257235091) (lf 100065759117336) (lf 117108257235091) (lf 117108257235091)) (lf 16040452263) (lf 7969930299079227113608) (lf 138554371817644)) (node (node (lf 837756402579759250) (lf 136352327729216) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023605) (lf 663631) (lf 210015244632158)) (node (lf 2617548835) (lf 139101174472891) (lf 120960977551514) (lf 3277089)) (node (lf 128104447385737) (lf 106115557105825) (lf 13060772241828601151522) (lf 3424599)))) (node (node (node (node (lf 145140366901257) (lf 3424615) (lf 145140366901257) (lf 145140366901257)) (lf 129205167055019) (lf 1459208065542299714) (lf 7047274569)) (node (node (lf 100615582834835) (lf 126455112319016) (lf 100615582834835) (lf 100615582834835)) (lf 1482899) (lf 1053962173398221003) (lf 131407411994831)) (node (node (lf 14832378013) (lf 136354072559706) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 51132995510293) (lf 3219847)) (node (lf 99517413531813) (lf 69823350956091) (lf 121510733455517) (lf 3522869))) (node (node (node (lf 1695903) (lf 3424627) (lf 1695903) (lf 1695903)) (lf 11879686315) (lf 6912860231) (lf 136355079848104)) (node (node (lf 119307280507017) (lf 139650057355316) (lf 119307280507017) (lf 119307280507017)) (lf 12148056213) (lf 15906513101) (lf 1657385143260479536)) (node (node (lf 86441664369572614550798358) (lf 139654620758136) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12685107371) (lf 5570617367) (lf 3195149)) (node (lf 100616656707747) (lf 106115691372703) (lf 778271) (lf 3375425))) (node (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (lf 4228243499) (lf 119310502125765) (lf 130857655943338)) (node (node (lf 50031738707987) (lf 1523770) (lf 50031738707987) (lf 50031738707987)) (lf 35737953558581) (lf 14027448519) (lf 136904768684216)) (node (lf 2214830105) (lf 35738221977645) (lf 51133398278171) (lf 3162391)) (node (lf 89462576903014139050622984) (lf 1581121) (lf 6376103969) (lf 3457353))) (node (node (node (lf 99516339658901) (lf 116558433779736) (lf 99516339658901) (lf 99516339658901)) (lf 3288719401) (lf 8560262142083443753096) (lf 7449960551)) (node (node (lf 1286173) (lf 119860189937736) (lf 1286173) (lf 1286173)) (lf 35737953443865) (lf 663625) (lf 1720444884026638398)) (node (lf 6644097059) (lf 106115557138605) (lf 6241869901) (lf 3211559)) (node (lf 8560118005452542083208) (lf 1597507) (lf 61029808136231) (lf 3391835)))) (node (node (node (node (lf 13423149193) (lf 3359083) (lf 13423149193) (lf 13423149193)) (lf 1053944578930204834) (lf 117111747289283) (lf 57731273269289)) (node (node (lf 100066162565266) (lf 139649252048936) (lf 100066162565266) (lf 100066162565266)) (lf 1532067) (lf 5436448837) (lf 140203773452495)) (node (node (lf 8117414157133615939732) (lf 1917034) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614182553) (lf 12544200348022960848916) (lf 3326211)) (node (lf 1368103) (lf 34638576148527) (lf 139103053717661) (lf 3473719))) (node (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 127007486189767) (lf 61030076801067)) (node (node (lf 101715094446217) (lf 116560447045686) (lf 101715094446217) (lf 101715094446217)) (lf 1499191) (lf 8707854109071898132676) (lf 811091)) (node (lf 14966595743) (lf 105015911211163) (lf 188021991850006) (lf 3326221)) (node (lf 127005875314855) (lf 105015911309487) (lf 8523604059) (lf 3522881))) (node (node (node (lf 29139004497941) (lf 3383707) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 119310502125705) (lf 7315742765)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 35737953558569) (lf 14966972619) (lf 208915598639164)) (node (lf 106113677910173) (lf 68723570810925) (lf 12765570287405265141786) (lf 3490073)) (node (lf 97318121824421) (lf 11806208975238779568160) (lf 1585318752055590944) (lf 3342667))) (node (node (node (lf 810733705035423890) (lf 128653061865496) (lf 810733705035423890) (lf 810733705035423890)) (lf 4362477613) (lf 113813212455107) (lf 8523735143)) (node (node (lf 6241361947) (lf 136352864600136) (lf 6241361947) (lf 6241361947)) (lf 136901614297269) (lf 14027423944) (lf 140203706269886)) (node (lf 1351843) (lf 139101174472861) (lf 68725718605901) (lf 3162411)) (node (lf 32438747504683) (lf 6644342851) (lf 13208364209916567142438) (lf 3342685))))) (node (node (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (lf 58827831861283) (lf 13356277955) (lf 130857454854342)) (node (node (lf 1677910035) (lf 100066832859176) (lf 1677910035) (lf 1677910035)) (lf 106114751783081) (lf 129207314784459) (lf 69826438324327)) (node (node (lf 6241361941) (lf 126458065109076) (lf 6241361941) (lf 6241361941)) (lf 136901614297257) (lf 745555) (lf 17047716088)) (node (lf 29139809902627) (lf 9298023808194401697948) (lf 8389369933) (lf 3178801))) (node (node (node (lf 1417373) (lf 3375473) (lf 1417373) (lf 1417373)) (lf 7315234859) (lf 116561924391109) (lf 136904835915977)) (node (node (lf 10330428900450345598996) (lf 116560312827956) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1387141674337476644) (lf 7315628109) (lf 1144045712696787118)) (node (node (lf 6375612447) (lf 136354877866086) (lf 6375612447) (lf 6375612447)) (lf 34638710399003) (lf 120960776315076) (lf 3514795)) (node (lf 56628540153895) (lf 69823216672815) (lf 1826911) (lf 3440955))) (node (node (node (lf 5570256915) (lf 3539321) (lf 5570256915) (lf 5570256915)) (lf 15906349229) (lf 126457663250626) (lf 131407546245291)) (node (node (lf 7969822190145161576596) (lf 136351656640566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396149973036613654) (lf 7449747535) (lf 25233924152)) (node (lf 14966579351) (lf 35738222026797) (lf 136903761928345) (lf 3293455)) (node (lf 1035923583082487970) (lf 140200551833759) (lf 8523603999) (lf 3342661))) (node (node (node (lf 10182981046451145187346) (lf 3539327) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 12819226795) (lf 128107668971721) (lf 139104127639757)) (node (node (lf 120407194820755) (lf 1572928) (lf 120407194820755) (lf 120407194820755)) (lf 66524279136281) (lf 8781650092566125297862) (lf 139104060407996)) (node (lf 105563922088088) (lf 106115557187765) (lf 122060556427466) (lf 3408159)) (node (lf 128104447402121) (lf 12953575601) (lf 6913024035) (lf 3539285)))) (node (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 1613893) (lf 130857387475110)) (node (node (lf 3691241495) (lf 116559507521576) (lf 3691241495) (lf 3691241495)) (lf 1499317) (lf 129207314768067) (lf 69826438291503)) (node (node (lf 12684861595) (lf 139652204838996) (lf 12684861595) (lf 12684861595)) (lf 136902151184565) (lf 1744981) (lf 3162371)) (node (lf 95119098552483) (lf 35738356244535) (lf 105181121517887267174711324) (lf 3424565))) (node (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (lf 4094009381) (lf 6912811079) (lf 136355080093896)) (node (node (lf 101715094462613) (lf 128654940913716) (lf 101715094462613) (lf 101715094462613)) (lf 12416622757) (lf 15906480331) (lf 7449976881)) (node (node (lf 4228112407) (lf 138554169589866) (lf 4228112407) (lf 4228112407)) (lf 1414163272302936090) (lf 120960574849172) (lf 3211529)) (node (lf 56628540203047) (lf 106115691405471) (lf 6376087583) (lf 3309885))) (node (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (lf 3288719399) (lf 12101532530700077023300) (lf 130857723322538)) (node (node (lf 1269787) (lf 109963645616186) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 7449731143) (lf 16712016057)) (node (lf 35736342749209) (lf 68723570860085) (lf 136354006106264) (lf 3227925)) (node (lf 26940786647049) (lf 9371810785588751483038) (lf 122610177917086) (lf 3375433))) (node (node (node (lf 99516339626131) (lf 102264782405656) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 8560226109437932765320) (lf 130307833036972)) (node (node (lf 981871590655615122) (lf 138551351017536) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 5436448841) (lf 210015244632126)) (node (lf 2885984291) (lf 139100906021045) (lf 122060489179290) (lf 3178789)) (node (lf 6789194545579406164104) (lf 12953559217) (lf 1892455) (lf 3473751)))) (node (node (node (node (lf 110512261243017) (lf 3457383) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 1459212463857246274) (lf 7047274537)) (node (node (lf 100615985504407) (lf 128654135607336) (lf 100615985504407) (lf 100615985504407)) (lf 1532087) (lf 1679437) (lf 131407411994799)) (node (node (lf 12684861589) (lf 138553095848026) (lf 12684861589) (lf 12684861589)) (lf 106115288604825) (lf 1531274456545771588) (lf 3227907)) (node (lf 94569275629730) (lf 35738356211759) (lf 139103053766861) (lf 3359031))) (node (node (node (lf 1695919) (lf 3506547) (lf 1695919) (lf 1695919)) (lf 11611234469) (lf 12027736546106405347394) (lf 1925227)) (node (node (lf 119309428007063) (lf 102266795671606) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447573) (lf 14832738501) (lf 1657385143260282928)) (node (node (lf 10805829787) (lf 139654889193596) (lf 10805829787) (lf 10805829787)) (lf 12685107355) (lf 6375923735) (lf 3244301)) (node (lf 127004935774371) (lf 140200686117047) (lf 8523604047) (lf 3408193))) (node (node (node (lf 29138736029715) (lf 3506557) (lf 29138736029715) (lf 29138736029715)) (lf 7449468971) (lf 128106595147973) (lf 1941613)) (node (node (lf 10404224882845128286226) (lf 126456320278586) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813353) (lf 14966989007) (lf 2072701)) (node (lf 4362346525) (lf 35738221977629) (lf 12765570287955625001034) (lf 3211543)) (node (lf 89464347826477860678582308) (lf 35738356162593) (lf 6376005665) (lf 3490121))) (node (node (node (lf 117108525703317) (lf 119856968712216) (lf 117108525703317) (lf 117108525703317)) (lf 4362477615) (lf 1663051) (lf 8523735147)) (node (node (lf 2214830107) (lf 1638472) (lf 2214830107) (lf 2214830107)) (lf 66524816023593) (lf 114912858317001) (lf 17114718431)) (node (lf 6644129827) (lf 106115557138589) (lf 8389369947) (lf 3309863)) (node (lf 8560118009301034123400) (lf 4765294659) (lf 13208364209916567371846) (lf 3440987)))) (node (node (node (node (lf 368669) (lf 3391851) (lf 368669) (lf 368669)) (lf 1053944579064422562) (lf 117111747322053) (lf 8121032777)) (node (node (lf 1253401) (lf 100067638165556) (lf 1253401) (lf 1253401)) (lf 1532051) (lf 6241787981) (lf 140203773452463)) (node (node (lf 1302559) (lf 2031736) (lf 1302559) (lf 1302559)) (lf 7084382990303170461848) (lf 121510599237829) (lf 3350935)) (node (lf 30239321546787) (lf 34638576148511) (lf 1135028616763703500) (lf 3506487))) (node (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 127007486173379) (lf 13355938164705535475786)) (node (node (lf 119307280490633) (lf 119858981978166) (lf 119307280490633) (lf 119307280490633)) (lf 34638441930775) (lf 1695823) (lf 24831082578)) (node (lf 10671579287) (lf 12550758555) (lf 188022797156374) (lf 3162383)) (node (lf 127005338427555) (lf 140200551866551) (lf 6376087583) (lf 3547567))) (node (node (node (lf 46731190542357) (lf 3408255) (lf 46731190542357) (lf 46731190542357)) (lf 11879702695) (lf 128107132035269) (lf 68726792478797)) (node (node (lf 120407194837147) (lf 139650460008506) (lf 120407194837147) (lf 120407194837147)) (lf 35737953558553) (lf 16040714443) (lf 1711436585126035516)) (node (lf 106113677910169) (lf 68723570810909) (lf 122610379350219) (lf 3162395)) (node (lf 92919941079177) (lf 11806208975238511067168) (lf 193520355377184) (lf 3375445))) (node (node (node (lf 954848893111279762) (lf 136349643374616) (lf 954848893111279762) (lf 954848893111279762)) (lf 4362477609) (lf 120410416455883) (lf 7449927759)) (node (node (lf 2214830101) (lf 138551887888456) (lf 2214830101) (lf 2214830101)) (lf 106115288719529) (lf 696403) (lf 17114833145)) (node (lf 11476983971) (lf 139100905971885) (lf 68725718605853) (lf 3195179)) (node (lf 32438613270563) (lf 5033746499) (lf 131407277777095) (lf 3318163))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x246a49cc10d0059 0x228a49dc91f0c26 0x227a49ec2db05c2 0x24fe49e88b905da) (w 0x22e24a0c613120d 0x184c361494385da 0x251e03c852c928b 0x1b124a4c1bd0c15)) (q (w 0x1024326494b8c26 0x253e3918852929b 0x1d0401849518db2 0x1c4c425874092a7) (w 0x6bc4aac0050062 0x12242064957835a 0x1b6a4adc43912b3 0xe84377495d86b2))) (q (q (w 0x25862e4856692bf 0x199c0164963891a 0x20442fb49658cd2 0x25a641d86c292cf) (w 0x21743cb496b8e56 0x1cca4b7c83b12db 0x14012870f1092 0x25ce247865292e3)) (q (w 0x17e24bac70f0009 0x1c5439a49778cea 0x1d044bcc0250e2b 0x25f634c803892f7) (w 0x121c016497f8d36 0x260e14f800c9303 0xdc40164985853a 0x25924c4c373130f)))) (q (q (q (w 0x165c016498b86e6 0x263e39587de931b 0x172c4c8c5c90071 0x1c443e084149327) (w 0x1fa24cac0310e7e 0x69c160498f931e 0x266604582c2932f 0x52a4cdc0eb0ad1)) (q (w 0x20bc40b499d82d2 0x255a4cfc79d102f 0x20f24d0c08f011a 0xf0401c49a390a2) (w 0x82c1a049a58786 0x26a60748038934f 0xe24d5c4af0ad9 0x217440e49ad84de))) (q (q (w 0x18a4305481d909a 0x85c32a49af836e 0x26ce27180389363 0x138c4d649b58d3e) (w 0x1f6442487c0935b 0xfe424d8479082a 0x26e61ba802c936f 0x168c25684bb0ca5)) (q (w 0x217440849bb8236 0x26fe1a782a6937b 0x1e0e3b288230f05 0x14e24d1c9a30f19) (w 0x16ee28385bb086a 0x1d0c3e5c8390f95 0x270e42088609383 0x13442fb49c58fda))))) (q (q (q (q (w 0x1f5a4e3c4350a72 0x1cac3d147d78e4e 0x1b724e4c32b0f47 0x210441549cb8aee) (w 0x217442d49cd907e 0x1bbc4e8c83b139f 0x275618986d493a7 0x1e4a4ebc8510fc1)) (q (w 0xaac3f289d99016 0x1c9e39387e493b7 0xb24eec9d10d8d 0x20f436349df86f6) (w 0x1f84390c72113c3 0x1e56394879493c7 0x1822390c7210f19 0x16b437849e58ce6))) (q (q (w 0x27a6428884e93cf 0x27b636e89eb907a 0x1b72392c7250ef5 0x13fc28d477b8692) (w 0x1cac42d86f093df 0x27ce34186ec93e3 0x27d629c84cf0dd9 0x1d824fbc48f0ad9)) (q (w 0x3643a087619096 0x134437749f98062 0x18b44ea49fb8de2 0x20fc42087b893fb) (w 0x1d7e424875e93ff 0x1ed2500c723107d 0x1bba501c79710ba 0x19f44e949c39386)))) (q (q (q (w 0x202c3ae49d39296 0x1e36428878c8ebb 0x177c502c4c70dd9 0x1e343db4a078b6e) (w 0x282e2bb85da9413 0xe2391c7231009 0x273c4004a0d84d6 0x1bc2508c6ed141f)) (q (w 0x6f43044a138b66 0x285e4a787e2942b 0x1de24a7c94f0f1d 0x1a3437647799082) (w 0x286617e86d48d1b 0x200a50dc62303b5 0x15623f0c7e110a2 0x1f3a50ec5070b52))) (q (q (w 0x177a50fc81110ba 0xd3c1964a2189ea 0xc438f87489447 0x13162628a048e3f) (w 0x184c3a4c42f0bed 0x1ec2512c5e3140b 0xc41d587451046 0x1ec642e87e88757)) (q (w 0x14e23f6c8410fd9 0x16cc5098a27938a 0xe6c3784a29885e 0x2132516c5b31457) (w 0x1fa429c4a2f939e 0x275c41e4a318e56 0x28d61d08a129467 0x1b2a51bc19d0581)))))) (q (q (q (q (q (w 0x10a43074a399466 0x28f62d485da9477 0x1b0a3eac82f0fa9 0x7d251fc8611402) (w 0x20f43614a418366 0x291617086c69487 0x1b1a523c28903f1 0x1a7401c4a4985da)) (q (w 0x293621e86069497 0x224a4c6c5991319 0x1092527c8f70c46 0x6fc3044a51896e) (w 0x277e1be89de94a7 0xbfc52ac1bd03ed 0x1cac42d895e94af 0xe1252cc6dd109a))) (q (q (w 0x10921c2c387004e 0x1f621c3c4090956 0xe5437947d99092 0x296e03082a88de7) (w 0x146252ec3590db9 0x14e2393c8450e4e 0x1c444ba4a5f885e 0x25d6207846e8e23)) (q (w 0x13fc530c0610a31 0x25464a8883e94c7 0x92532c2f30d8d 0x18ac3034a678e66) (w 0xbb41a282a694d3 0x25ae4b5881094d7 0xaa24f7c06113dd 0x21744b34a6d80ba)))) (q (q (q (w 0x10bc27a86b3104e 0x29be04582c492cf 0x29c6117822907c1 0xc2539c08b0a79) (w 0x212c389497b92f6 0xb044e1879a8e27 0x1e5c42e875a9387 0x140c28289708eb7)) (q (w 0x29d61c782c28f2f 0x14243884a778116 0x29ee34385f894f3 0x1aca53ec4f50d75) (w 0x16cc3764a7f89ea 0x2a0e34385f69503 0x15ba394c7290f79 0x56451047bd8926))) (q (q (w 0x2a1e308846e950b 0x1cca544c1c10c1d 0x11e601284790fb2 0x159a399c4ff0a31) (w 0x19dc3764a8b8b26 0x2a3e3d8878a951b 0x145a548c5a90bb1 0x9fc35a4a9389fe)) (q (w 0x2a3e54782a8952b 0x20ea54bc08b0a75 0x5642ed4a998f62 0x1cac40085da9537) (w 0x56429d872b8fd2 0x1c8c41f47e98116 0x20fe36385db0e47 0x20ca54ec2f902b2))))) (q (q (q (q (w 0x1e7a54fc7eb10a2 0x1b22550c7f11016 0x1462393c0610e4e 0x2a8e03089e393c6) (w 0x218440ac8411029 0x1e6e420879a954b 0x28ac1608aa790c2 0x13d42ec4aa98736)) (q (w 0x2ab60d385f89557 0x1b0a557c0610555 0x27040184ab18e46 0x2ace207846c9383) (w 0x2ac630f8ab11555 0x2ad633a85e30bed 0x1b7455bc9e91005 0x25443624ab98bb6))) (q (q (w 0x2af651786ec9577 0x28bc36e4abf8db2 0x209e42e88269583 0x2b0e359885b90b6) (w 0x1bb2562c9bd1099 0x1ec44004ac78cfa 0x2b2e1a786dc9593 0x123c4b9833f0add)) (q (w 0x2b3e4f586de959b 0x1ef2320c81d0c81 0x1b623dec00901d6 0x202c404481d8cb2) (w 0x2b4639186ca9013 0x1b0a569ca0f0bb5 0x2b5630f881d13d6 0xc24a8c9510d85)))) (q (q (q (w 0x268416047438e86 0x2a841614ad78586 0x22c16f8a970736 0x10bc51386ec95b3) (w 0x20f43644adb8cfa 0x2b7e1ca86ee95bb 0x1f963f289d90551 0x145a4eccac90a71)) (q (w 0x113a570c6c31466 0x20b2571c42f09ea 0x10a429c482d905e 0x2b9e0db860895cb) (w 0x1b0c574c9d10dd9 0x1fbe40b87ee95d7 0x10bc576c5390bee 0x2bc618b83f295df))) (q (q (w 0x1e82579c05301d9 0x1e6c16147a18f7e 0x21043e94af590a6 0x297416a8af48fa7) (w 0x2be618f86d495ef 0x1fc440588650dd9 0x1f8e42087e295f7 0x2bf636c8a170a2d)) (q (w 0x32c06680490139 0x1d14411875895ff 0x1c323acc0310122 0x14e2580c6fd0762) (w 0x124a581c6bf153e 0x212439f4b058812 0x1afc54f8a968e7f 0x2c1e00582a0953f))))))) (q (q (q (q (q (q (w 0xe2584c3b90071 0xeec01c4b0b878a 0x20ce41986be961b 0xb74587c38f0581) (w 0x185432c86b29623 0xe0a589c4f50cea 0x14e258ac0290056 0x2c5e2d885df0986)) (q (w 0x2c662ce859b0059 0xea458dc5c70de1 0x1b7408085da963b 0x2c7e42988050b12) (w 0x10bc3618a990a7d 0xcc1e54b218c32 0x9c33743cb879a 0xe5445c43cd8052))) (q (q (w 0x2c964af86ef1647 0x1f22593c3a10659 0x1cfc3c347c99092 0x2cae1408b298062) (w 0x19ae335802b0cd9 0x1b6c336c9e91051 0x240a597c6b5165b 0x209c4084b318a0e)) (q (w 0x58a413c6b31023 0x66a599c1370216 0x139401c4b3582f2 0x2bae2d68aea966f) (w 0x1b6a59cc6870dd9 0x2a5a427c851109e 0x15c42ed4b3b938a 0x2cfe32b884e967b)))) (q (q (q (w 0x32a5a0c5770db1 0x1ad25a1c0170a8e 0x5c0614b4590b6 0x2d260bd819a968f) (w 0x2d2e025810d0105 0xb023e1c84b0f85 0x1f125a6c251049e 0x1c543c447c59072)) (q (w 0x1238ac281004a 0x28bc40e47138e26 0x2cb659686b28f13 0x1b745a7c9e90fd5) (w 0xb14550853e96a3 0x2a025a9c08b05b2 0x240a561c4f51586 0x196436d4b558aee))) (q (q (w 0x16f4283853896af 0x943ff873a96b3 0x2d6e20584408e77 0xaa25aec1070551) (w 0xb0202ec05d06be 0x925afc25d04b6 0x1b641af835d0b0e 0xd7c36e4b618db6)) (q (w 0x17825b2c58916c7 0x1cfc0184b67829a 0x213e427883c8e7f 0x2d84330865f0049) (w 0xc43a0884b0e6a 0x207a32fcb650d12 0x21043c7466190a2 0x1d064e78a8c8e6b))))) (q (q (q (q (w 0x3323c7c9dd1501 0x2804363481f802e 0x11ba5b4c85316c3 0x213c3634b6b83be) (w 0x20864178820909f 0x139a417c2d91331 0x1a543264b6d891a 0x5e40e44b6f891a)) (q (w 0x2dce00b80ca96e3 0x46c2d2802b0715 0x56417583dc96eb 0x1c3c424876e96ef) (w 0x17942f38005031a 0x1dbe2558b048e1f 0x2d0a582c2371691 0x19d45124b43863a))) (q (q (w 0x1c9e1798726944b 0x1238bc7170009 0x1c6c00247198e32 0x1638e80048e37) (w 0x9238ec7390049 0x1cf401247378e6e 0x1ce63a28030804b 0x4d2018c7470061)) (q (w 0x203c2f641358ece 0x1cf641886be8bdb 0x1afa3a2c8350d7d 0x202c3f846bf906e) (w 0x1d9e40587f88e8f 0x1fca3d5c7bf0f55 0x217439e47bf90ba 0x1e9642887a48e7b)))) (q (q (q (w 0x20ca3f8c8510fe9 0x21043a247f390a2 0x1d5642487548e8b 0x1d323bec8490ef9) (w 0x212c3bf474d9096 0x1f6e42587da8eff 0x1d3a398c8390e61 0x20e43b8474f9072)) (q (w 0x1c5e41c87168ee3 0x1c7238cc8230e31 0x208c39c471d9046 0x1c6e3ff871a8e73) (w 0x1d4a018c7ff0061 0x1ecc00247538f66 0x963d98024800b 0xf6a3d9c57711a5))) (q (q (w 0x69c16087f59406 0x323fcc38f05ba 0x123c0c187ff8536 0xf82405c64f0c9a) (w 0x1952407c15905ea 0x103211dc64d0476 0xb741ed4823891e 0x189c36a4831871e)) (q (w 0x1b6241ac5411067 0x108429347b38f66 0x20de24784870abe 0xb241cc1230e7d) (w 0x21062af85950476 0x2126296852b096e 0x212e460830910f1 0x2146326823b0ce1)))))) (q (q (q (q (q (w 0x1fcc2fd85350589 0xa40764535834e 0x183c22d863490bb 0x2b2c4554b498c12) (w 0x102420e885096f3 0xd3c2bb88a896f7 0x21025becb790db6 0x46429348418b22)) (q (w 0x168c2934b7f8a5a 0x2df43d94b8196fe 0x2df613280388f67 0x2de45c1c5771221) (w 0x2e1e32c891c970b 0x2e2617a82dd10d9 0x2e2444382df10d1 0xaec14981969713))) (q (q (w 0x2e36310891e9717 0x11b25c7c1470139 0x51c04c4b918836 0x174401a85cc9727) (w 0x174601985d28b9b 0x11425cac4e50d52 0x1bc25cbc4f50022 0x28ac45b4b998742)) (q (w 0x50c0764b9b919a 0x2e7e33a863e973b 0x2e865cc8a8d1189 0x2c8e3788b991645) (w 0x2e8e1ca83a11171 0x29ea5cdcb231735 0x13842234a7b8bc6 0x2e9e26b84fa974b)))) (q (q (q (w 0x2ea643d8b1310e5 0x2eae27084dd0819 0x2eb632a823b0431 0x153a5d7c03709ba) (w 0x2ec6295852f0836 0x231c46d8b991269 0x2ed60df860e9767 0x2ede17382e510d1)) (q (w 0x2edc44382fb10d9 0x2ee6045853e976f 0x2eee27984ed12f5 0x17640aa815182a2) (w 0x11ca5dec87f0bb6 0x19425dfc4d709c2 0x16a448c4bc1841a 0xb6c4434bc38b66))) (q (q (w 0xbc444f4bc5910a 0x239a5e2cbc505ca 0xbc44514bc7872a 0xbb44424bc99116) (w 0x25ea5e4cbc905ee 0x2f2e2ed8a070b02 0x1fda5e6c76112a5 0x3fc2ac85190fc6)) (q (w 0x1ce43b6815b01ee 0x15cc2ec85db098a 0x1da40ad47f78a02 0x2f462d48910979f) (w 0x22a25e9c5a91205 0x143e64bd58b52 0x1db25ebc4c9086e 0x2f6e0ad8bd98e3a))))) (q (q (q (q (w 0x2e645eec7f310bd 0x71e14c81c697bf 0x10da5f0c3a30eb1 0x1f043e487110bce) (w 0xdf44b24be3882a 0x10c07b80d686fb 0x2f3406b4be58246 0x112c24e8be2979b)) (q (w 0x130c28c851700b6 0x143e3444b8806 0x9fc3fc4005882a 0x14e422585d88ff3) (w 0x270421b4be39012 0x2f9e1d186ed099e 0xc9c0ad82ef054d 0xf4177806697d3))) (q (q (w 0x299c1a582ad054e 0x2fa25f5c5790aea 0x2fac2ac85db01a2 0x1ce439f87510eda) (w 0x4bc1d186ed099e 0x2fae06a897097d3 0x1b1a5f4cbe90a75 0x2fa45814bed85e2)) (q (w 0x1d1c39e878b1002 0x1bc41ca86bf0ece 0x1afe28387f310be 0x1d1e1d283a312f5) (w 0x11025f4c2750d71 0x217c3764bef89c6 0x178c3438bf18fe6 0x2fd61d082c297e7)))) (q (q (q (w 0x364033874f0ec5 0xf7407b803f0242 0x2fde154832d16ee 0x2fe613f82e907b5) (w 0x2ddc5fdc72910cd 0x13fc56d4bfd9426 0x30065648aaa97ff 0x1d4c3e34c038a72)) (q (w 0x2aaa602c41500ca 0x2422508c67d1422 0x20242ec4c07951a 0x28c6518883a9813) (w 0x1f8c3f68be30e89 0x2f8e27f886110ca 0x29ea605c4f511f5 0x9fc4074a7b834e))) (q (q (w 0x303e3e487c0981b 0xd2c608c18b054d 0x305613f83da9827 0x15d4277c4ef0bb1) (w 0x306657486c4982f 0x6960d281a112a9 0x17a4286c50d0fe5 0x307631288f69837)) (q (w 0x307e27a86770d65 0x276e03089db14c1 0xc9c1544c2185de 0x1f9c3df87950ab2) (w 0xbbc0308a610fbe 0x1e5a193c5730a02 0x10523cbc1870316 0x15d44bc47e787fa)))))))) (q (q (q (q (q (q (q (w 0x30961788c129847 0x309e2c2858112f1 0x1dba614c5e712a9 0x1d3c3a14c2b89ba) (w 0x95c4fc4c2d80ce 0xe541a28bf693f3 0x217c3d288610e6a 0x247a5fbc8670e52)) (q (w 0x56c2ee4b6196c2 0x460088452985f 0x824197803f01b1 0xcb2618c7610efe) (w 0x632619c2a901f2 0x18c1544c358ee2 0x22c4344c37869a 0xd140a983dc9873))) (q (q (w 0x30f627f853a9877 0xaa261fc20f0c9d 0x28260308b771412 0x310628185e90e89) (w 0x1ad435982751775 0x310e5ed85da84eb 0x311618d830310d9 0x1e0e06c87830411)) (q (w 0x146a623c67d11d1 0x13142ec4c4980b6 0x1dac39f8c271897 0x1b1c48f4c4d8ed2) (w 0x145a3cac795108e 0x278a208c5030822 0x1c5c627c50500b6 0x254c5338c270822)))) (q (q (q (w 0xe8c628c73f0e86 0x1bb437785b90b6e 0x30dc41d89cf13ae 0x314e363883d0f1a) (w 0x1d0c06c82570661 0x1c6638c87170eca 0x145c62ac3fd0fe5 0x1c6662787190a06)) (q (w 0xff419582a50a35 0x1a2c34782570bda 0x1e5c39d89530fe6 0x62c0c38581184e) (w 0x61c38c87a513ae 0x1e3461b87a513ae 0x16dc2dc86ef107a 0x1b1c41d89cf0de2))) (q (q (w 0x20f44eb8c50854b 0xff42f6468f8d8e 0x5238cc7f30a36 0x36431287630e62) (w 0x96c0ea833103ae 0x17820eac25304ae 0x299c613815b09e6 0x75439f89530ed2)) (q (w 0x1bbc37885b90b6e 0x273c42187250f4a 0x30dc42288091076 0xaac030805b1826) (w 0x756363883d0f1a 0x94e626815b1795 0x1cca12bc2990ffd 0xe3c46546258fca))))) (q (q (q (q (w 0xd145044bcb91e2 0x68400a81d89413 0xe8c37582528343 0x61c1528c53074a) (w 0x2114404883b139e 0x20f43c68c13186e 0xa9453541d98d8e 0x313e1d98038989b)) (q (w 0x3625f0c3a517c1 0x314638b81290ec6 0x1042629c17f0431 0x1d0c38b8a67184e) (w 0x1c4a62bc73f12a6 0x2984281c5030a0a 0x16cc61e4c59984e 0x299c208871298b7))) (q (q (w 0x16602f80590823 0x309c02c850313c5 0x22b202cc73f12a6 0x2eec2ec405f8cfa) (w 0x1cfc208895298bb 0x312e2db8c4a8823 0x317e2e28a270d19 0x27d2630c4cf0a71)) (q (w 0x16c28c49f58b8a 0x16c06c4c638a0a 0x1e2a632cc370552 0x272660982271392) (w 0x177a633c75f14cd 0x3092634c4c502b6 0x31a44a94c6b8e42 0x31a643088050ed6)))) (q (q (q (w 0x1c7401f876501b1 0x31a2636cc130552 0x304c4bc89530b6e 0x31a6363883d0f1a) (w 0x31be28580430a75 0x304c4b8c18712e1 0xe946344c71854e 0x1bb2634c3950746)) (q (w 0x1e142db82090cbe 0x25e439d832f12a6 0xa9c6098c6d030e 0x2d941d183a5069e) (w 0x21843d38acb0b0e 0x1e565b085510f2a 0xfc3a2863d065d 0x1d4461880670082))) (q (q (w 0x214a31ec73912a6 0x8223cac79516c2 0x2f6c2ef46398c72 0x2df43274b618b0e) (w 0x31ce27585de96fb 0x19a63ac18b0559 0x1ce431e87510002 0x142c048853e8c7b)) (q (w 0x31de2ef8b170986 0x31e601e850b0a75 0x1bb463dc68312a5 0x8c42d9897918fb) (w 0x2d9436d82a70b0e 0x27a43c689cf1596 0xd3c363883d1076 0x24263fc3a3074a)))))) (q (q (q (q (q (w 0x320629f8539008a 0x1dac4a9815b18ed 0x161c277476b8eae 0x215c40485da89df) (w 0x1e94636832c98ef 0x1bbc430885f0e6a 0x27244bc89530d0a 0xd3c56586db0b0e)) (q (w 0x27e2641c5b70b72 0xcb419586ef00ae 0x1cd43d189cf0552 0xd3c6418853109a) (w 0x1724fcc5b70b72 0x30ca02ecb65129e 0x214c42687350f46 0x100438b4c3396ca))) (q (q (w 0x4a40c3853f0a76 0x31bc03380d9055a 0xbc32c82088803 0x299c0c38c6d0efa) (w 0x1e94153832d0656 0x1bc4430885f0e6a 0x1b6c2c389c91906 0x15444e4c34f1596)) (q (w 0x1d3c4fc80669907 0xfc2dc80d90ec6 0x273c154832d0de2 0x214c42687350f46) (w 0x27e62a8834f1906 0x2724619c34f1865 0x1d3c3b284009393 0x1cda200c7370e3a)))) (q (q (q (w 0x4ac6364c83986a 0x4cc2d88952990b 0x4a402180d8990f 0x132c20289549913) (w 0x56c39f87688997 0x323651786f09917 0x323e2bb85ad1596 0x2f3a648c1150199)) (q (w 0x176c5e7c73f01fe 0x5c42654c939896 0x140402d87450aae 0x2d562c18b548997) (w 0xf7264ac0a10bb5 0x25ea64bc34902b2 0x176462583510942 0xe8c1d286dd0db2))) (q (q (w 0x39c0064c998de2 0x32761ca8c969937 0x131626284cf08a1 0x327e1d283a312a5) (w 0xcaa5f4c68517d1 0x32861a886db044e 0x32635c2f118d5 0x268c61b4ca38816)) (q (w 0x752652c2f10d8e 0x94a0eac2f103b2 0x7665f688451012 0xe8c1d28c6b194a) (w 0x193a129c6f1072a 0x25941978ca783f6 0x56c07a834d01ee 0x1e9e3d388050bb6))))) (q (q (q (q (w 0x1fb46318be11879 0x1cfc3b487a70fc6 0x2a34341892d1953 0xe9415e82531266) (w 0x19cc37883950746 0x1da43d34cab8dda 0x1a0c362873f1402 0x242c1788c070c42)) (q (w 0xe543398cab121a 0x1bc437683a50746 0x32a444b47a78b66 0xe543398a8d0d06) (w 0x1bc437683a50746 0x1e9c44d888f0b66 0x61c02c47a7857a 0x20f44eb878d0556))) (q (q (w 0x1841778a6518d6 0x16dc1d1891f00b3 0xa9415548978b72 0xbbc532883d0f1a) (w 0x154448f82a580c2 0xd345364897912e 0x224c44b890494db 0x21144048c4a912f)) (q (w 0xaaa603ca6500b2 0x1f8c39a8c59030e 0x18404f8bbd100a 0x7c06c4c5985de) (w 0x140c3d181ff065e 0x304c610878b0a0a 0x1d8462c834b0316 0x1bb46038683193e)))) (q (q (q (w 0xbbc37883a3074a 0x20245368c5c83ff 0x31ac41e88450f1a 0xbbc0ff890b14ca) (w 0x141637883a3074a 0xaa42ec834b1775 0x21143c68809186e 0xbcc5328061107a)) (q (w 0xe8c2828899111e 0x1e9c44b86f1074a 0x31340ea47a78aa2 0xbc45f6883d0f1a) (w 0x1641d182a483ab 0x94a152c5b70b72 0x2ecc44388bd0a0a 0xc943d385b31732))) (q (q (w 0x309c4a945058aa2 0xe9463581d88f4f 0x76637883950746 0x177c20184f517cd) (w 0x1cf444bc8090a72 0xe943c587930f62 0x301e376867d0de2 0x7662c281d9123d)) (q (w 0x30860ad8bbb0bbd 0x30845aec34d16b9 0x1db43c68809184a 0x1b1439c883d108a) (w 0x242c17886210d06 0xe8c1d286ed03b2 0x1c620ecc6f1072a 0x1cec34686890f2e))))))) (q (q (q (q (q (q (w 0x1e34155818700b2 0x2994635883d13ae 0x1bc41d183a50dda 0x247c02cc06105de) (w 0x76448285850b02 0x8943d2832e83b3 0x1b1c1538c65107a 0x1ec444b46898696)) (q (w 0x20f441d88450fe6 0x1bb433e86f1074a 0x177c21489d88d1b 0x1b0c30886b10c0e) (w 0x19cc0ad84ff0d1a 0x1a0c39c876d072a 0x225437883a3074a 0x1a22346c6ed0cfa))) (q (q (w 0x1a341798a651346 0x1a0c4a98761184e 0x76444c888f0b0a 0x1bc437683a50746) (w 0x7662a885050b66 0x1db40ad8bbb0bc1 0x327c4048739184e 0x75442283a3072a)) (q (w 0xa946358bed194a 0x16dc4488903122a 0x11ea0eac5ad0b72 0x145c2ab83fd0936) (w 0x200c3f187450fe2 0xa9628087f7100a 0x2a343418c9f0fb6 0xe943768253122a)))) (q (q (q (w 0x94e37883950746 0xbc45f68a0118d1 0x15cc2c28581122a 0xaa2129c6f104a6) (w 0xe546108c93069a 0x1bb434187390eda 0x141637883a3074a 0x309428285791845)) (q (w 0x20f4422878d1012 0x188434186c5193e 0x94c485890305e2 0x162129c6f10dda) (w 0x7fc48a85850b02 0x176202cc6f1064e 0x327c4bc8bbb0aea 0x1e34404868314da))) (q (q (w 0x2994635883d108a 0xbbc02c890b1206 0xe8c1d286ed04a6 0xbcc55140598de2) (w 0x1a0c64f87db054a 0x223c2808573151a 0xe5402c88911132 0x1bc437683a50746)) (q (w 0x1b9a02cc1d903aa 0x277c37341d592ca 0x7fe086852e83b3 0xd345ae8c930551) (w 0x1bc41ca83a3074a 0x434025807c84a7 0x1184303891a854b 0x2442193c42108aa))))) (q (q (q (q (w 0x327c2ec89790aea 0x14161d183a51776 0x27c2978bb1064d 0x327c4bc84970b26) (w 0x1a262018538864f 0x21c38985090fe6 0xaac0c381cf0152 0xc9c29540a98f1a)) (q (w 0x327c2c980a900aa 0x129c35d878d14da 0x327c5dd89790bb2 0x1e3453683a3074a) (w 0x1884341867d0a0a 0x31ac37686730de2 0x20ec3d88843105a 0x29b442288090eba))) (q (q (w 0xbc4532883d0f1a 0x73e0e1860e8153 0x3202193c48f0019 0x281c0ad87690eaa) (w 0x176a282c6ed099e 0x56c346c5df093e 0x31a428287390eda 0x1e343d8880904a6)) (q (w 0x20f441d88451402 0xe8c1d28b9917da 0x94e378839505e2 0x14162ed8c4b1915) (w 0x1642d980a904a5 0x94e5dd8c2e8153 0x14c358c2990019 0x164c2b38569091e)))) (q (q (q (w 0x1d560a1856c8e33 0x2ebc24787978ba6 0x1fde14d8299001a 0x15b2054c0a91125) (w 0x2a44904891854a 0x225e0ce8a3a8153 0xa940e18b491091 0x195411d856d0432)) (q (w 0xa6c14c800d091e 0x42424c5cd0b26 0x100c5f3849b0c46 0x1d143f885390aae) (w 0x201440187d30fda 0x2eec4bc8575177a 0x327c33e83a3074a 0x27c37886ed0d06))) (q (q (w 0x301c53640118a0e 0x29450d449b82aa 0x14e429d840317ce 0x1e2c60387250f62) (w 0x9ec60986bf0f22 0x141c24d80110316 0x1bb433e86f1074a 0x212438c891505de)) (q (w 0x2264339850f013e 0x19f44938a8d125a 0x461928bb30dda 0x9ee2c987f70e31) (w 0x156429d80d517c1 0x200c2ba87ed0fe2 0xe546108979100a 0xe8c39c876d193e)))))) (q (q (q (q (q (w 0xcba24dc507074a 0x193c3fd81fb0f56 0xd3406889650ab2 0x15721a6c0f50af2) (w 0x31e423d87eb0fe2 0xab4033800301aa 0x301c011834b0316 0x1d345468b990936)) (q (w 0x56c2838c9f0fb6 0x1a0c39c876d072a 0x1bc41d283a30dda 0x1afe23d855c8937) (w 0x3238cc41b0019 0xd3424d41c18382 0x4413d89150a0e 0x24cc5d98a8d125a))) (q (q (w 0x1bb433980a91132 0x16428783250b66 0x16606885588023 0x2a634a86970071) (w 0x9ee278865b0d65 0x177a1a6c3a11331 0x126e27a8aab0206 0x2fb2278c2e917ed)) (q (w 0x224c00888611402 0x1e461a28b768023 0x13cc5ec47f7872a 0x176c2ec812302b6) (w 0x1662bc80588ff7 0x247a424c77d0411 0x1e544fc40118022 0x24443ca8c330a1e)))) (q (q (q (w 0x1b1c4f58aca8f2b 0x31fc50949d98b06 0x15dc3ca49f98022 0x27e442f89e91596) (w 0x444ec89050022 0xbc444940119126 0x4648f80110f2b 0x10823aac7550acd)) (q (w 0x239a4fcc40708ae 0xd2c63a4a078e0a 0x28ee5ce856c9437 0x13e2278c4f111cd) (w 0xe5437844d589aa 0x2d761a28bf89547 0xbbc5368c1312f1 0x2ec63df880094db))) (q (q (w 0x13d42ef849b02b5 0x309c3b682529767 0x20ca129c9530e72 0x30c44a948338a8e) (w 0x4b42d686850cee 0x1bbc4fd80f9030e 0xa9c609832d0de2 0x1cd43d289cf0552)) (q (w 0xf6c3dc87b70f6a 0xe541a282e904fe 0x14e2096c70511ce 0x4b44904bbd89fe) (w 0x2822096c8930022 0x19945334a0985d6 0x2b2c36d873f0b0e 0xbbc02e834f10a6))))) (q (q (q (q (w 0x1ea25ecc3a3074a 0x29b461885871812 0xe9402e8c9f1776 0x304c1a782a90746) (w 0x1ea617789bf030e 0x2a343418bd90e6a 0x4b42a886f10dda 0x1fcc2848c7094db)) (q (w 0x299c197877d0c72 0x161c1d283a318da 0x272436d818700ae 0x26fc1548c131596) (w 0x217c39a89e90f4a 0xbbc02e8a6d10c2 0x27262a8812d069e 0x202a536c8351235))) (q (q (w 0x24745d98803167e 0x1cfc3b488c111ee 0x29b41d183a5069e 0x2cfe55588f69017) (w 0x1a0c33e86731015 0x31143788a8d0dda 0x822405c3d51732 0xab45f0c32f030e)) (q (w 0x2f9e00f80ff01ee 0xe841d289790ed5 0x2b2c2c38b650746 0x1dae1a786db0cca) (w 0xcb42a8850f0801 0x2b2c2c38b650ed6 0x20241a786db0cca 0x1cd43f689e90f4a)))) (q (q (q (w 0x202c430885f10ca 0x441ea812d1392 0x217c4f48b848803 0x202e2bb8aca8ed7) (w 0x27265658ab70bb1 0x304c5dd87a90aee 0xbbc02e8bd90e6a 0x2a3434183a3074a)) (q (w 0x1d123d4c6f10dda 0x161c63885090d12 0x27a41548acb00ae 0x218442f87350fda) (w 0xd3c177805d0f52 0xe8464788768d13 0x1d1a3d4cc450636 0x2d943d985870cca))) (q (q (w 0x2eca3d9c3251596 0x29b439c88f50eda 0x20241d183a50aee 0x23d23b6c7b310ae) (w 0x215c4048a6d1556 0x101423d4a6d8f66 0x13cc28387450aae 0x2f9c6454b858bba)) (q (w 0x327c3bf87db170a 0x1efc404876d14da 0x213442b87350f46 0xf541a787b310a6) (w 0x4b420086890f52 0xe8c1d28a8d0022 0x1bb433e86830de2 0x16cc09684010ed6))))))))) (q (q (q (q (q (q (q (q (w 0x100628485388023 0x2f1c64784f10de1 0x4b400885b30a1e 0x26fc6428be08023) (w 0x218442f87350f4a 0x1cec34187850dda 0x15dc32c86650e8e 0xd3c56586db0b0e)) (q (w 0x176177805d0746 0x1cd415480611209 0xd3c177805d10a6 0x13c62c1890480bb) (w 0x1a0c3a346899596 0x1a0c31e476b8b0e 0x1db603189048c7b 0x18f61d183a50c79))) (q (q (w 0x327c6188c410e25 0xe9431e805b0d06 0x1db4376834f0746 0x18f61a787350552) (w 0x18f42bb84cb1209 0x26fc1548c13030e 0x1efc3d183a3074a 0x1bb41a788530e6a)) (q (w 0x132e344884d139e 0x94a31ec5890ed5 0xe541d183a50d06 0x140c64f42538dda) (w 0x1472262c4c50a32 0x1f0c28187450fce 0x1a0c64f45038fc6 0x7440c384c50a06)))) (q (q (q (w 0x8403182ad03a6 0x1f8c31e890504a6 0xd3c42987350fa6 0x202442689cf0dda) (w 0x19a010c68910ae 0x1a0c64f874d18f2 0x7c50d8c930b06 0xe541d183a50042)) (q (w 0x1bb442987ed0e6a 0x215c404884d139e 0x7e02e84cb0d12 0x7a010c94f0551) (w 0x27a4344401f8b66 0x16cc378885f00bb 0x224c0968011003e 0x7e4f487988023))) (q (q (w 0x1aca096c4ff15c9 0x5dc31c41d1894e 0x94e2c9852a83a7 0x176a262c0111245) (w 0x1002265c157020e 0x33c19745038856 0x1294359451d83f6 0x49c2f0463989e6)) (q (w 0x1cc439b463d8bb2 0x1dae217844e8d13 0x2b2a2eec8090bb9 0xa94297476d98ee) (w 0x131626288aa8eff 0x10243d4c4ab0841 0x1f0e1da8c4e8f67 0x1f6e17a815907bd))))) (q (q (q (q (w 0x30f23f3cab70db1 0x1fb44048733192a 0x253e43088650fc6 0xd4450dc6650db5) (w 0x105c3e2873694db 0x2ade1a986dc882f 0x198c36c4b858b12 0x29b45c28a670b0e)) (q (w 0x2f6617a8c9c9767 0x2f862fb86bd0a71 0x178c3f94be7885e 0x2fde209844e97db) (w 0xe8c5fcc6850ddd 0x2a3433e8924980f 0x1fb45f34c218dda 0x102c26d84409847))) (q (q (w 0x296e1758a5a985f 0x30c606a80d100cd 0x28c23d5c7ab10b1 0x1efc2ab4c3389fe) (w 0x1d7c6444c41909a 0x15f42bf8746988b 0x313654c86c68e8f 0x822627c1710319)) (q (w 0xaa262cc16f044a 0x18453289a39346 0x3196280855898bb 0x1bb2634c5bd1221) (w 0x178c4bb4c6b8b82 0x6f418381f492ef 0xb0c12c82c498db 0x31d640886b498e3)))) (q (q (q (w 0xb0c63883990e7d 0xe6c57a895c98ff 0x9fc31086b895eb 0x32164e686c49903) (w 0x2ee2647c3490ff1 0x101c2234c938b62 0x327e072856c992b 0x1404652c57314c1)) (q (w 0xdfc1c0802c9953 0x10cc21a89549957 0xb140468716995b 0x592657c1a70bca) (w 0x5041e44cb1827a 0x32d626e856c9967 0x2bb265bc6951759 0x5342ed4aed8bc6))) (q (q (w 0x2a5c4c78a609973 0x1cf44264cbb89fe 0x32fe31686d4997b 0x11023f3c7e71555) (w 0x1f842ed4cc18c4e 0x33160ac8a631987 0x135623884d508e9 0x331e27f8c0114bd)) (q (w 0x334064813902c9 0x1845478a969993 0x10bc55a4a8f89fe 0x20c613f88309997) (w 0x1eea666c27f03ad 0x50c1a04ccf8fae 0xe6c1604cd18292 0x1b1c4f58a5c99a7)))))) (q (q (q (q (q (w 0x335e10a864e99ab 0x33661d38b5f0ddd 0x336e0dc83b305a1 0x2aaa66ec34f109d) (w 0xcd410c4cdf8b52 0x1a0c2db86ec99c3 0x1ae41eb85e099c7 0x21144048843105a)) (q (w 0x424082873299cb 0x40c07f8732820b 0x2a4a084c10507ba 0xf6a24fc49d093e) (w 0x3172673c3df0202 0xe9458d4c5d85e6 0x30ee1c98c3a9637 0x33a61c685a70df9))) (q (q (w 0x159a675c73d1075 0x1eb41b04ced8b96 0x25b416243618e3a 0x33c6047853a99df) (w 0x1b623d0c7a10589 0x1c743d64cf38b16 0x33d654c853c8f5b 0x1bc250dc35d1435)) (q (w 0x4c61d482c30262 0x1b6a67bc1c50c1d 0x1f945314cf98042 0x16c463947e580c2) (w 0x1cd44298a5c98e7 0xd6403085830552 0x33f64f58a4499f7 0x27267fc6290da9)))) (q (q (q (w 0x340606681398272 0x14e2681ca9914bd 0xf72682c5c5085a 0x25c24ffc6c713fe) (w 0x23c16149718316 0x342616a83991a0f 0xf42685c35907b5 0x1a2400943d184de)) (q (w 0x1a262c18aca8027 0x34361ab815713fd 0x3042687c22907b5 0x13d435c435586aa) (w 0x15ec28c4c1184fe 0x15ec36e4d118a02 0x96412783da9a27 0x9662b886d8849f))) (q (q (w 0x345613f8359165d 0x49e09281270de1 0x345e34c85c90df9 0x159c68cc4e50c99) (w 0x347627f87f29a37 0x2a4a636c62918d9 0x16a429d4d1f8b06 0x16f429d4d218a0e)) (q (w 0x349634386ee9a47 0x14e2691c5071a45 0x10bc693c5070b52 0x335e34b8cd69a53) (w 0x29a519ca330a35 0xbfc16840a78116 0x14ea696c3b71a57 0x1b7a266c53d099a))))) (q (q (q (q (w 0x16cc2ec4d2f86b2 0x34ce11b82189a63 0x27fa69ac10f01d9 0xa2a69bc2f902b2) (w 0x8e46704d39847e 0x34ee01e871099c3 0x1f269ec5430189 0x16f43764d3f8a86)) (q (w 0x350e25c84209a83 0x351608d81110681 0x25ea200c3f70801 0x1fe44504d4784fa) (w 0x2214456889f1146 0x69c045887a9a93 0x22ba6a5c2c10586 0x45c03e4d4d8cea))) (q (q (w 0x55c2c285da9a9f 0x13cc2c08d309aa3 0x355616a82c09aa7 0x18c6a887e10e65) (w 0x32d665a85688fc3 0x320e0c43b0381 0x7043034d578876 0x12bc33841c18c12)) (q (w 0x35661498291175a 0xa4c6adc2950019 0x1b742ea89fe9abb 0x4044bd45d596d2) (w 0x13bc2ec85db09d6 0x13ae0dd86088203 0x155c09580fd1799 0x46c0164bcd8aba)))) (q (q (q (w 0xd43534d5f8976 0x21926b0c26f07a6 0x642374d638ece 0xc4c18a80189acb) (w 0x26f43d88be09acf 0x198c1a98a6697c3 0x27526b4c6d90dba 0x9445fc49d58c52)) (q (w 0x14e4267843684a3 0x20925fcc5b30dda 0x85c3294d6b8e3e 0x237c53d88d8842f) (w 0x25343d44d6d916e 0x22e41a488b68f53 0x19326b7c291051e 0x11d26b8c4470816))) (q (q (w 0x14aa6b9c473192a 0x6743054d7580f2 0x35e618b80ca9aef 0x7124f9c9cf13e5) (w 0x2f744f34d7b8302 0x27a440e4d7d8a0e 0x35fe58985831052 0x29fa6c0c0eb0ad9)) (q (w 0x160c40e4d838c2a 0x205c4318a809b0b 0x2bf632c8afc9b0f 0x153a6c4c3590551) (w 0x340c3614d8b80da 0x25ae4b58a249a07 0x1abc373834307b5 0x178c57746af8cae))))))) (q (q (q (q (q (q (w 0x187c3614a258c2a 0x3636247856695df 0x1b6a6c7c39b1331 0x273c4fa4d918692) (w 0x134463049f58f62 0x1a141d386ee89a3 0x11dc32b864c98c3 0x3126c9c5570db2)) (q (w 0x71c1684d95810a 0x199413e86b4838f 0x351e13b8d469b2f 0x2b826ccc58d0db9) (w 0x4bc29d4d9b89fe 0x25e26cfc6f11b3b 0x297a6d0c57f0afa 0xf726d1c5070b7a))) (q (q (w 0x1a1435c4da58206 0x36a62c1877a9b4f 0x7da6d5c5ad1455 0x65a59ac1f9166a) (w 0xbac67d4dad82f2 0x2d3e5a786d899f7 0x1f26d7c5830db1 0x2c2204db18012)) (q (w 0x35ae6b586909b67 0x36d639f84351925 0xc442a18079103d 0x1b0c54c8d209b6f) (w 0x36ee2a1852a9b73 0x1b9a6dec7ad06c9 0x5ec0cb4dbf86de 0x370e2058bac9b83)))) (q (q (q (w 0x75a3d0c7a11035 0x355240dc22f0456 0xd3c36d4dc58736 0x37261a488309b8f) (w 0x307a6e5c34f19f1 0x2da436c4c1f8c46 0x14fc4e28a129b9b 0x37462d98a8c9b9f)) (q (w 0x17626d3c2511b4d 0x1dea6e9c5ad0aee 0xb541534dd58aee 0xb026ecc3591baf) (w 0x293401c4ddb8742 0x5ee0bd8d32949b 0x314a670c18319c1 0x89c0e94c5384ca))) (q (q (w 0x89e17f8cda83a7 0x332a17fc6930c1d 0x178c5414cdb8c2a 0x2ebe2728bae9507) (w 0xd525ebc3ff17ad 0xb64547435585d2 0x2bd616a8af4951f 0x28924b5c61912d5)) (q (w 0x1ba40084a258cea 0x34ce15184c48023 0x13126eec6e90989 0xa42d04ddf8396) (w 0xdc351459f8b3e 0xb7c6c745a18d42 0x4615180108d43 0x377a351c1cb1bb9))))) (q (q (q (q (w 0x1af42254d8f8546 0x378613680388897 0x2c2a6f1c01703f1 0x19345c34b0b878e) (w 0x12c42124de58cae 0x379e223847108e6 0x59c08980170191 0x12dc2d24de982ca)) (q (w 0xe1c2b785670222 0x134c25484f89bd7 0x37b625985a489a7 0x134c2b785670222) (w 0x35366a688ac9bdf 0x325a6f8c69b0071 0x22846f9c2df071e 0x37d6451889f10d6))) (q (q (w 0x16926fbc04f01d9 0x4440764df9804e 0x35226fdc56f0ace 0x37f645188a10692) (w 0x13fc6ffccbd0db1 0x380e16a8a749c03 0x2a8a702c4ad0925 0x70c3044e07945e)) (q (w 0x382e0db81f49c13 0x32706c0e70d61 0xe841634e0f8126 0x2c261dd8b089c23) (w 0x1532709c1fb0491 0x5cc4244e15802e 0x3f432c8a67049e 0xb04196832b094e)))) (q (q (q (w 0xd243bd8d9114da 0x25b441e87a513d2 0x212642387291076 0xe270bc4ed0d65) (w 0x386e1378e198292 0x37da70ec57b0db1 0x1a7c37e4df7827e 0x388600480989c3f)) (q (w 0x1822711c29d0019 0x1fbc29f4e258c52 0x17ea3f7c42f19b6 0x2a0230ec1a70c3a) (w 0x205c4318e278cfa 0x38ae13382189c53 0x38b61c782e115ad 0x194c32682690431))) (q (q (w 0x38be1cd86f48433 0x712718c5910ad9 0x38ce305860704da 0x1aca71ac1111bed) (w 0x24ec3614e378cda 0x263424185669c73 0x25943274e3b805a 0x11ac2a380189c7b)) (q (w 0x2e2a71fc62708de 0xaea720c075061a 0xb0a721c247048a 0x1b124cfcab5133e) (w 0x252a424c2e11092 0x14aa722c2ed19d6 0x392603c8e47822a 0x392e2ca85910059)))))) (q (q (q (q (q (w 0x1b1a726c43d0c19 0x393e27f8ceb99d6 0x24521b0c23306c1 0x186c48d4e518ae6) (w 0x1b46dd4e539126 0x38ae19e8e2a9cab 0x23e2687c22f1a1d 0x241c44a887b1b6e)) (q (w 0xda40164e57915a 0x178c722436b86d6 0x396e10980389cb3 0x35a2424c38f1091) (w 0x170c39f89531b42 0x27a453686f113f6 0x20ec4e78c07107a 0x1d1c39f8d688b87))) (q (q (w 0x31aa3a3c3a514da 0x301c2e187470d06 0x20f441d89e9139e 0x1d1e32b8a7e8b87) (w 0x2fbe3048bef0c15 0x272a3edc27f0fb5 0xf1470f4c6b93d2 0x25244da8a149b43)) (q (w 0x26d60de8d2d012e 0xbe617c82e71171 0xbe443882e110d9 0x150418386d485f3) (w 0xc1c00c4e5d8c5a 0x179456b4e5f8612 0x2602730c79b0e8a 0x26062b4856701ca)))) (q (q (q (w 0x1b0a4dcc3771371 0x2fda67ac4ff19ea 0x19f45764bf7893e 0x241448d89230a02) (w 0x2c0a576c91d1222 0xa4c0064e6389fe 0x399e00e80ca9ccb 0x1bf2734c9e91681)) (q (w 0x8f41454e6b8d32 0x1fa736c1f703ea 0x31ac3db4e6f8232 0x2cba635c349192e) (w 0x123c10c4b2f84fe 0x39c63b88736992f 0x9e6687827903b5 0xf7270dc4e51c35))) (q (q (w 0x25c1684e7386b2 0x393273bc3c71ceb 0xa1c0f74e4d8d3a 0x39ee3158e4c9cf3) (w 0x252273ec3051ced 0x149a73fc62b0876 0xb42740c52f0162 0x2dfc03e4e838372)) (q (w 0xf1c01c4e858a5a 0x394e72986ca9d0f 0x371c744c7ab0659 0x30744494e8b869e) (w 0x2e5e5cb8880983b 0x712746c38708dd 0xbdc60a4e8f84d6 0x3460688bea982b))))) (q (q (q (q (w 0x29f25f5c5710d5d 0x5640094c85990a 0x65415d401382ae 0xbdc13f8c849d23) (w 0x1a4c37e4e938c3e 0x382e0c88e0a9d2b 0x106423784a90819 0x15439082a89d2f)) (q (w 0x1dbc2b647218a5e 0x18643644e99996a 0xe7c4a946c985e6 0x13c04e4e9b873a) (w 0x12841b04e9d827e 0x3a7e14882a486c3 0x257436c858311c5 0x3a8e5c389e91d43))) (q (q (w 0x22ec4628b131185 0x3a9e4c486e69d4b 0x248a754c58315f9 0x33ec43c4eab8b66) (w 0x1b9c1b6870a9d5b 0x3ac633b8ac29d5f 0x247c759ca3f0de1 0xe343088eb59246)) (q (w 0x3aac75a4eb78b4e 0x2b8275cc38d0c22 0x3aa44854ebb8b06 0x347c4874ea9925a) (w 0x24742f1891a9d7b 0x2ea65d4887c9d7f 0x24bc4948e2919b5 0x2fec3ed4ec1926e)))) (q (q (q (w 0x2254492887b1ba2 0x24da761c92b11d2 0x336c47b4ec58b66 0x3b2648e8ec79236) (w 0x248c6108861102a 0x3b0676088fe9d97 0x2804766c6c3123d 0x243a767c6ef10c2)) (q (w 0x3aee49a89371d76 0x246a768cbc90d95 0x3b3c769c91d0d0e 0x3b5676986ee9d9f) (w 0x1b12767cecf1245 0x169c75a4ed7978a 0x23dc2178a829db3 0x2054541c91d1236))) (q (q (w 0x3b7643086f09db7 0x15b276fc3870ad9 0x2c212802901da 0xa7401a8387000e) (w 0x3b8e27886d89dc3 0x1c32772c4ff11a1 0x178c4834ee7876e 0x44c0414ee99212)) (q (w 0x1b0a775c0c90196 0x6043074a339466 0x22bc66d88a49ddb 0x20445894eef915a) (w 0x3bc6230852a9627 0x108401480ed1969 0xd414e800b000e 0x3bd608680ec9de7)))))))) (q (q (q (q (q (q (q (w 0x14aa77bc4c511a9 0xd40038cb51dea 0xa747708ef308c2 0x5240a0856a9dc3) (w 0x3b437d856a9de7 0x18447674ef9800e 0x239c1a48b569df7 0x27a446a891d1242)) (q (w 0x15ac77c85d29dfb 0x3bcc014800701da 0x3b840058425070e 0x9bc133864e9df3) (w 0x34945528a7a9dff 0x224c48d891d1182 0x18b4692c923154b 0xef45da8efb1e03))) (q (q (w 0x3a401c826f0782 0x85c1c686110ad6 0xe41e08eb69df7 0xef45da8f010292) (w 0x52470d80390782 0x108c10b84571df6 0x2c1c68611070e 0x108210bcef91dc2)) (q (w 0x3bd401483bd9de2 0x2c0038e9901da 0x85e77f8033042e 0x1b6c46a834f1155) (w 0x3bee5c389209df3 0x239a781cbfb17b1 0x5042b44f0584fe 0x22c3f74f078292)))) (q (q (q (w 0x3c1c10b80388fdf 0xd6442742179dc2 0x239c1ac88aa9dc3 0x217c4f486db1e13) (w 0x2e1c4918f0b8de2 0x85e14e82169e1b 0x3c3e22b84070845 0xe26014802b0711)) (q (w 0x108c213800910b9 0x3c465c386da90bb 0x27a44908b871dc5 0x26477a80cc9e27) (w 0x13fc754404f809e 0x20f204cc90b1266 0x3c32754c6c31e26 0x27a44908f111ade))) (q (q (w 0x248c15e86f110be 0x1bec2d3838d0796 0x3bd26b7c3870ace 0x3c3c3074ef58096) (w 0x1844767826b04de 0x189c7804ecf871a 0x1bec6b783b31d9e 0x21742b3838d0c22)) (q (w 0xece01983870ada 0x1b9a6b7c6fb1d6d 0xcc0298eb79a6a 0xece1c3856d0766) (w 0xe2731c42f1cc5 0x3bda767c38712c2 0x3b643168f01851e 0xf4c76f885d0ace))))) (q (q (q (q (w 0x3bcc1c686111d9e 0x250a1d9c3b3070e 0xb54476485d927a 0x15b242ec85d118e) (w 0xecc4a1c3870676 0x3b3e0d389768767 0x3b7e2b680eb0019 0x92267bc62919ed)) (q (w 0x10241de4f0d8332 0x50477a85670956 0x21e21dec3b31d32 0x230448e891b0fde) (w 0x1bec1de4f0f91ee 0x3c4e2038440877b 0x3c5601b876f0acd 0x224c43c8f031545))) (q (q (w 0x3c0e46a88e71246 0x3a6278bc0370ba5 0x3c4a78cc52b1dea 0x1cc0064f1b88ae) (w 0x22ac16d88c09e3b 0x126024800c9e3f 0x22d278ccf071e31 0x1ffa790c8cb05b6)) (q (w 0x224a791c5670812 0x307e47b891d183e 0x1bc44318f25905a 0x3b2a793cefb1246) (w 0x118475a8f270c52 0x169c1c686111e32 0x3c5c1e94eb59e46 0xf4c78a8f071d6a)))) (q (q (q (w 0x3c1c10b83bd1d6a 0x3c5c1e743bd8766 0x11843d985670df6 0x3a6477a83e304a6) (w 0xecc78383bd0dce 0xef6204800c8767 0xece1d9833b1d31 0x229a75ac0370791)) (q (w 0x22b445288af1afe 0x3c5e1a2832c9e2b 0x3c664708cdb11d1 0x3c8e7728a9710dd) (w 0x235a793c6591261 0x19647454f298cfa 0x3cae46d892d1162 0x236c49a86a31131))) (q (q (w 0x235c6b688889e5b 0x22d47938dc69adb 0x2422793c8df126e 0x3cbe36e858316ae) (w 0x23244948a7b1135 0x13746c04a7b925e 0xef42b34f318072 0x9bc3264f339336)) (q (w 0xe45d785669e6b 0x3bce1c38ef31e6a 0x3cde46082e710f1 0x3bfc1d94f398d8a) (w 0x1ecc77a8ef09e77 0x193279ec5670ad2 0x139477a8ef10f52 0x3c1c79e8039196a)))))) (q (q (q (q (q (w 0x3cec10b83b31de6 0x159c24680388f53 0x3cfe31386a89de7 0x1ea27a0ce1b0c99) (w 0x266c00649439286 0xecc10b8f439b1a 0x1ecc7a04f458f52 0x3cc41d982170e32)) (q (w 0x3c1c3d48f451e76 0x50407642179286 0x1b6449043b38222 0x20f44a1c9e90f53) (w 0x3cee3f18a929e63 0x241d986fb0add 0x273c76a89229e83 0x3bec76ac6d9109a))) (q (q (w 0x3d1e1d9856e9e8b 0x29441c38f498012 0x248a7a6c2171e97 0x2482646c6d9191a) (w 0x3d3476c86271e8a 0x15c41c686111e82 0x12dc2138a51070e 0x366c48f4ed9842e)) (q (w 0x1c141e74f41920a 0x1bec6b785d3006e 0xecc76c856f0292 0x85c1c38a510012) (w 0x35be579856e879f 0x165401b80330ede 0x15ba76cc217079e 0x3d1601a81410ede)))) (q (q (q (w 0x250a7a6c2570791 0x290e52189439df6 0x15c43088f4f923e 0x3d363818f4c9ea3) (w 0x85c2c98ed91ea2 0x3d1a76cc3cf1e8a 0x85c76c80090812 0x3d463078ebe9db3)) (q (w 0x239c7a9cdc91125 0x250c3db88d51182 0x24a43fc889a9eab 0x3d5e46e88c911de) (w 0xf4a76cc6fb1db1 0xa5477b4f59806e 0x3b0676a8ec09eb7 0x3ae276ac1bd0c1d))) (q (q (w 0x64c0064eb99db2 0x1ecc7a484208327 0x3d7610b8f49896e 0xa540c9c1930575) (w 0x3bdc384830f1372 0x3ae47ae841b0c5a 0x392c2c98525096e 0x3ae676c8217079e)) (q (w 0x323677d8c8d1241 0xb36166860f1d95 0xf4c166841b04ad 0x5242e9803709ca) (w 0xf3c76c8eb90b4e 0xb3610b84b713f2 0xf3e46a877b11cd 0x2db401c4eb990a6))))) (q (q (q (q (w 0xf144bec97d1db3 0xd244514f5d878e 0x164c3864f5f869e 0x2b2c3d5832a9ec3) (w 0x37f446a834f1ec7 0x3d5e1a28f569ecb 0x3d9446e88ef1166 0x3414a864f03f6)) (q (w 0x164c2b8838d187e 0x18b431386f91c96 0x25f27aecf5d1ec2 0x27e47ae83bb0772) (w 0x3d2c20d845f096e 0x25f610b82cd1e92 0x327aeceff07a5 0x3bda7adcc3f1eb6))) (q (q (w 0x30fc354862b0526 0x3d965bc88d49ec3 0x24da7b3c83d13d2 0x3d9c46e88c9146a) (w 0xa54766883b139e 0xd40198f61001a 0x392c2b886111eba 0x3cfc7ad4f618b26)) (q (w 0x18b47ae80350066 0x106c4be82571ec2 0x85c7a48f4b1c96 0x5244c8497d859a) (w 0x3cfc12b83d29e7f 0x25f42af8f350292 0x253279fc2cd042e 0x157c79a8f3f166e)))) (q (q (q (w 0x85c166897d0292 0x25f651c8a92859b 0x13144688ee515c1 0x336c4944a399e5a) (w 0x236279ac92f11fe 0xd47ac4f3f903a 0x3d2e40e88ae9e93 0x131446f4f599596)) (q (w 0x242478f469eb7 0xaec14a807e9e8f 0x37f66fe88b29ebb 0x1aa27b0cf5f1ec5) (w 0x3d8e2af864d09ca 0x2c7a38baf1c31 0xce419982489c33 0x3da632c88c49ecf))) (q (q (w 0x2db62e4869916d9 0xb327b5c29d0331 0x5247a24f6d930a 0x3dbe27380389e8b) (w 0x194a4bec97d121d 0x29744554f718422 0x3c7c3624f7391ce 0x3dde19d856e9eeb)) (q (w 0x139a4c8c3c11321 0xf0401c85c90d3a 0x103c3088f409ef3 0x3df610b8f7b8ae2) (w 0xcf42b78149166d 0x10243298eff129a 0x3de47558c8c966f 0x164c20d84fd0c5e))))))) (q (q (q (q (q (q (w 0x12dc2b8838d1efa 0x3d142038409042e 0x32361668f6d166e 0x98613382610491) (w 0x3d9a133c2911ed5 0x3d9e1e083b1051a 0x34927b5c9911eed 0x18447b5838d052e)) (q (w 0x12dc213862d0c4e 0x3d142048c8d042e 0x34961668f6d166e 0x3dda7bcc3ad0e11) (w 0x3b0414b8cf709ca 0x3bec7b58f790072 0xe3469285930836 0x2c64682170ae2))) (q (q (w 0x2cdc7a284070812 0x3d2a10bc2cd1eda 0x239a166ceef158a 0x23544608ac5871e) (w 0x24142788d9a966f 0x2bca646c921123e 0x3b062b68d258052 0x3cf47a2c0350edd)) (q (w 0x164c5284f6b8ace 0x23641ca88ea9edb 0x3de625b85669eef 0x23527bec7b30842) (w 0x3dac1c34bc7978e 0x4e40644f7f8ace 0x235209cc0cd052a 0x3e0637888c10742)))) (q (q (q (w 0x3e0e49e885d113d 0x1b127c2cbc70de1 0x14c5ce4f87976e 0x3e2e21985389f13) (w 0x327c6c1431de9 0x30fc0064f8f80e2 0x15a449c804b1f23 0x159c7c4856c9f27)) (q (w 0x10941c380291f13 0x159c7c6856c9f2b 0x3e467c8802c9f2f 0x194a7ccca8111e1) (w 0x396c3274f9b841e 0x3e7e1a7832e9f3b 0x3e86466839b116d 0x3e527d1c2391c79))) (q (q (w 0x172c77a4fa594a2 0x3e9e7b58e990a56 0x1dba7d4c5711e9d 0x3e342954fab89be) (w 0x24827d6cf6b1d32 0x23527d7cf4f09e2 0x21744554fb19ebe 0x118469284209f67)) (q (w 0x3dac74c8fad0286 0x34963088fa91f2a 0x183a7b5c40f1919 0x24827cac69f0376) (w 0x1b0c41e89e91df2 0x396c10c4fb59df6 0xe1c01586530eaa 0x3ede5b78a51084a))))) (q (q (q (q (w 0x172c37b8b7d05fd 0x357477b4b7d96de 0x2df65be8e949f73 0x18d431884571f72) (w 0xe27dccd25042e 0x193471886970286 0x3edc3d984211efa 0x1c327ddc62b16de)) (q (w 0x4dc6ae82a51af2 0x21244734d79827e 0x3cf2424c8d51182 0x37ac232852b1af2) (w 0x3ee47dd862f08c2 0x7ba6bccd250ad2 0x63c0c0824907d6 0x24827dec2890306))) (q (q (w 0x20f44f48fbf9eca 0x35747e1c6c31f83 0x8343274fc5923e 0x15c47e24fc78d36) (w 0x1aa26bcc6111af2 0x3cf47c98fc58066 0x3e4e2b3848d0a56 0x3b0621283871d81)) (q (w 0x327e4c5cb14a2 0xe434d8fcb9f3a 0xb6c154407180e2 0x2f027e6c8c11156) (w 0x3f1c01c4bc18d36 0x14ac038802d1f8f 0x2db47e4841f0b96 0x11846bc845708be)))) (q (q (q (w 0x34947dc8fbb0c5e 0x1c47e38e4a80e3 0x172c22f8b6d1f92 0x3eec31784571af2) (w 0x248a038cd251f72 0x2e64461445f8dda 0x1c1a692c67d11ae 0x257c460407180e2)) (q (w 0x248c7dcc8d51af3 0x21b27e4c9cf1f8f 0x22ac7e7c2db05e6 0x193413486529fa3) (w 0x3f560878af29fa7 0x1c47b686e71d32 0x2a3e547887e9faf 0x174a5d0cba111a9))) (q (q (w 0x18d479e845716fa 0x85c5b78fb71f76 0x3ede7eb80711eda 0x3b027ddc38f11c5) (w 0x1bdc7d14ec19eda 0x32ac08b870b0706 0x107c1298f3d03b2 0x18bc2308ec10dce)) (q (w 0x3f5c0388f6d1f6e 0x3c8e79188b69d83 0x1b127d1c4ff152d 0x23465649a39346) (w 0xb4c4d1891e9f6f 0x4fc15288ab0196 0x18442e58569026e 0x1b9c1a184651956)))))) (q (q (q (q (q (w 0x15401a876f090e 0xe1c3d9846104a6 0x1c47b68ec10eaa 0x121c37389df0e16) (w 0x3b0401a87550ede 0x32038c0711eda 0x224a760c039176a 0x3f5e35a8f059e0a)) (q (w 0x23ca7ddcfbb1179 0x230a7ecc90714be 0x230a3b5c8bb0ed6 0x18727edc8bb14be) (w 0x13d43b54fdd885e 0x37c016476b9176 0xcb412a82089fbf 0x30344714fe1865e))) (q (q (w 0x1aca7f1c875111e 0x21ea116c6b9045a 0x1fe44634fe5952e 0x1fe644c892711da) (w 0x4ae195812b01b1 0x15a42b685c90edd 0x238c68f88ee9133 0x3fa63fc88da9fcf)) (q (w 0x92268cc48d1a31 0x346a142c20d050a 0x42c5794d1b891a 0x349669286ec9fd7) (w 0x15aa7f6c4ff121d 0x16cc49a4fef827e 0x3fbe0a38fee9fe3 0x3fce46b839511d1)))) (q (q (q (w 0x234275dcfed1d75 0x237a7fac8dd0b06 0x444574bcb9796 0x1a1c7f94ff791b2) (w 0x2422343c6f11eee 0x23827bbc92f1a3e 0x1bb27f9c8cf072a 0x2432623caa3188e)) (q (w 0x33bc3ef4d9b9b36 0x24a457188fe99df 0x228452e88cc9ff3 0x2c427fdc6dd1ebe) (w 0x381c3bd4b11834e 0x1e644eb8a929c0f 0x160c4944ffd9622 0x3d5e7ab88ee9fff))) (q (q (w 0x1ad2800cfff120d 0x160c49050039052 0x3d567aa8920a00b 0x21bc45b87ef11b1) (w 0x23023f7c8cf11ae 0x401e44988e7191e 0x7e588801f0ef5 0x108401484b71f11)) (q (w 0x13435850098f66 0x246c12b9006a017 0x2484038862d11aa 0x3e5c366852aa01b) (w 0x1ecc210900f896e 0x4044381900ca023 0x1c2806c0711f4a 0x403c21150118dfe))))) (q (q (q (q (w 0x108e31387b30842 0x40360389011201a 0x1dbc807c0351de9 0x2a92808cf971d32) (w 0x20546b688c10742 0x377446a4d6d90c2 0x345ca8c3e9bbb 0xb4039900d1f26)) (q (w 0x107c230852b00f6 0x3e9429590111f4a 0x40343844f9388c2 0x14940c98e4aa027) (w 0xc3c4dc82951f26 0x404c7d2841f00e2 0x4034038862d1dee 0x3e4e7cb852a8327))) (q (q (w 0x3b2e49185b31d95 0x2e6a0c9c1932011 0x17426b6cd6d0b66 0x108c0c945d1806e) (w 0x2f1c552419380e2 0x32ac2558f888847 0x64c7b686e70702 0x10843168ef68957)) (q (w 0x1b9c38284ab162a 0x1c480681931eda 0x19347e986a880e3 0x12ae33a8b2e8327) (w 0xe2597cfd30071 0x250c8014cd799ae 0x2474278867504fe 0x246c490889311ce)))) (q (q (q (w 0x160c4844f6d9df6 0x400e1cd88e69f4b 0x2304473839b1549 0x40261ac8b56954b) (w 0x404e474839b1185 0x3cd280ac1e104e1 0x2d5a50fcff9143e 0x3b0a320c6590c82)) (q (w 0x1c0c7b64ec3a026 0x405e7698abc9ff3 0x248a761cec31255 0x36047115019954a) (w 0x1384272860ea037 0x2a3433b8b44a03b 0x407e4c28070968b 0x40867998c2b1dbd))) (q (q (w 0x408e4828c5d10f1 0x408c4858a8f118d 0x2a3e74e88ab018a 0x3cca811c33f0ca5) (w 0x3c444905025853a 0x3b4c376885f13d2 0x38a454150279246 0x13d447b4a839246)) (q (w 0x1d5468d8b2ea053 0x23ac51588c4965f 0x40ae12f860e9a37 0x405610590150491) (w 0x2494816c4ff14bd 0x3e8c438502f9212 0x239c51588c0a063 0x40d641d89cf2067)))))))))) (q (q (q (q (q (q (w 0x92281bca8d1a35 0x3e5431a50398686 0x3dac20d862f2077 0x184438385c90072) (w 0x407c2048755080e 0x40f61b886e69ed7 0x261a817d02f11f5 0x1b0a4c3c6e7083a)) (q (w 0x169c14b891f206a 0x1844373836d1246 0x9a430750359ed6 0x1bdc80a503f84ca) (w 0xb41b890418506 0x410e31786310832 0x106454790390059 0x97c0e1846108ca))) (q (q (w 0x32c431a819904ca 0x1a7c3808f950c1e 0x40d42e480392086 0x169c203800b042e) (w 0x244c380830eaa 0x15b40728f6b1b7e 0x1bb2547d01f0812 0x79413846878d0e)) (q (w 0x23520f2c28707e6 0x1d5475b4ac5958a 0x245478f6b0ada 0x10242b3901f0812) (w 0x398c48d4a8fa03e 0x28ea731c8f7120a 0x98c8154a3b8052 0x18cc19b82670492)))) (q (q (q (w 0xd0c81342678416 0x18a414185a1202a 0x106c20e802d04ce 0x402447345a1880e) (w 0x27a4490891d1156 0x40dc4914eb790be 0xa5c1488eb71ed7 0x33dc7654eb78b4e)) (q (w 0xa5c01c84e5204f 0x2c10b841b0b42 0x169c5978a8f080e 0x10242b680e50eaa) (w 0x3bec77145a1a03e 0x217c40a89e914f6 0x248c3088c2110c2 0x29ee203800b19ee))) (q (q (w 0x2afa771c6291d95 0x40ae48e84f10cee 0x248281ac5831179 0x168477d89232056) (w 0x407c20485a7165e 0x40ae54787030b43 0x2c20d8297204d 0x189c7b65027880e)) (q (w 0x3c6678c88eaa073 0xb419b904104cd 0x4106203841b083a 0x1f8c7f38ead1209) (w 0x22ac4908ea110a6 0x1b3c0e18aff0522 0x7434f860f0d9a 0x184481c8efb0c66))))) (q (q (q (q (w 0x3dda756c407081e 0x3a8442987e31d8e 0x287c75188131df6 0x3a841488f149d43) (w 0x3ab43168629143e 0x16842e480392082 0x103c308902b1962 0x1d545978a8f042e)) (q (w 0x407c204856d01ca 0x3b8c5c58ef68b43 0x2e7469a86d3004e 0x15b43aa8f971f5a) (w 0x287e27286a68da7 0x13147fb8eb1119d 0x1b4a750cefb1eb6 0x1b4e20480090836))) (q (q (w 0x29ea751c28f1d41 0x3afc7314a7b9e02 0x1b4c53d862d0c52 0x2a3c2e885a7143e) (w 0x168480f8409165e 0x109c3668fa68da7 0x398e44c8b9d0052 0x106c31686271ff1)) (q (w 0x18442d086d31cc6 0x10245978a8f0012 0xcdc69a45a1a03e 0x1b4e373856d0eaa) (w 0x33da547c5451ae9 0x18443198ea1051e 0x1b4c2d085669cc7 0x168680f80090812)))) (q (q (q (w 0x1c1a369c8091555 0x346401c85cb0b26 0x3a862d0855f1fa6 0x28043618a931215) (w 0x3aec37688610fc6 0x169c2b88211131a 0x25f449a4ead8b96 0xe844f887de92fb)) (q (w 0x236c46384ff0a2e 0xb4c4be8c191216 0x28e4147870b07e6 0x18ac2d38571081e) (w 0x8e411a8193084e 0x4f47508ead0432 0x3f4c33980390b96 0x18444a689731a32))) (q (q (w 0x157c25b8217081e 0x25f680f800b0b42 0x3d3a4f8cf951325 0x16842b886110b26) (w 0x3dec2d0497d92fa 0x20747bb497d92fa 0x1b0c41e89d713d2 0x269a51cc0991b36)) (q (w 0x2c4447049a786e2 0x233c44688f91176 0x194410880709b37 0x3a862d0855f129a) (w 0x3a84756ca831235 0x407c20d8611172a 0xfca750c5a11c96 0x2aac47f4eb18d9e)))))) (q (w 0x2a0443288091e06 0x3147588ebb9246 0x8d42e98147027a 0x346433982110472) (w 0x15c410b894d12e6 0x74292851f0b4e 0x106c4be8ea10c52 0x34662d08e4b203e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2804229396314603143186),(8,92367500042293),(9,2804197857371571363849),(15,37782732306603249683062825),(16,1715904447135522836),(18,224855228514332),(24,222656339492894),(36,106663500767381),(39,534846318811018840950361481352),(44,12765570287405265018909),(46,1878117601235132469),(47,1035926878865449012),(56,8707912661913830965434),(76,9298276034514290409540),(83,10330428913095199105044),(84,131407411994782),(104,27505866598602031528951835),(128,7139717693908360624947816386887710),(130,186922681475101),(132,102770500966292360578662429),(147,210015244001311),(149,6369374840931826283947951225266194),(150,188029843783765),(152,14094708658021329199135),(154,125731753507048062728749078),(156,65288783480763748801740936),(168,2988579729715277037593),(189,102266259726501),(201,9372008968164564648138),(208,49186790657699912006230327920691535896),(210,31132717844412317951049746),(224,8781695141206379913362),(227,69520245219352135603650710),(231,1071983718196240559),(232,13577299091390087168077),(233,1342132618984276011),(234,1139539913106489500),(236,1139540462862434497),(242,4827790424065085954034364730122400),(255,990909029164490907),(267,1062977619862528191),(268,8707921659766498492578),(275,869295345141883030),(278,1657385142991847469),(285,130857655943341),(295,11806208974138999431207),(296,210015244132399),(297,1139531116745236628),(299,1589431),(300,208922041360492),(304,8707723493685574607012),(307,4787225606973697940913651210059931),(314,911157118359044403102577049628),(316,6491103965106261146749767719919624),(317,13577299093040092782665),(322,71335294196275858717909156),(338,98966449619093),(358,70730646850548603024015412),(380,864791194214801465),(383,1148547113099509926),(403,1058466322579734674),(422,11437553315291949621273),(426,1387144422915153961),(432,32946217245302501107204124),(437,112163139592379),(446,1139541013624791229),(450,1135012671898730676),(451,14228742341),(452,1135019818925662394),(469,23576414949485369715179550),(473,995400533492850834),(478,111613651992722),(485,1144019871287689398),(486,15906717853),(487,1711473424000327772),(488,9372022455321329320094),(512,188022797148227),(520,56494056013015842981386567069385064466),(523,3099395315892465532956),(529,579425458704573303732327932008),(549,102762347536947974739910709),(559,210023767457886),(572,27203708975719462916685852),(589,193520355319837),(591,186922681638989),(597,309517654766546326476800098345),(610,139650057699387),(613,1585318750243233813),(614,188021991923734),(616,188023938105423),(617,1712331),(618,8560262139884420497544),(629,1071984270166581417),(631,1585335794620014665),(632,14228103261),(641,188022797180995),(642,63477776521375401448882715400312422424),(646,229254751805507),(654,1414224301640876091),(666,8458651263486463305888565633146921),(719,138553297944788),(720,1062977619929817285),(733,188023401308239),(737,1697926886896394299),(742,17047478490),(744,17047478447),(746,37783396402900702310400056),(750,1932095923363119136),(758,14905446649199556313122),(782,108202661326181395658629161),(786,3394583748519991353364),(796,1657385142991822917),(798,193520221159455),(800,4612181473216847904810),(815,940872817863847750213086593054),(816,3416427),(821,16913375466),(822,3121521),(835,115461049885357062149365854),(836,1711436583582261301),(838,193520355352608),(839,20106297634198736015212106583418060828),(848,1396185707835744281),(849,98964569808937),(855,792358097817801353149326803000),(856,13020618898),(863,57495804275338517997267879484906291226),(868,13872496535614242856985),(873,235851553144905),(889,14093884489946221781051),(903,3800475159739217780754),(904,213859441066002),(905,216058464321554),(906,22971951976621062603735068),(907,218257487577106),(908,959377234770280594),(909,222655534088210),(910,220457182003228),(911,224855362748446),(912,66498779274552056322916405),(913,3088737),(914,3481897),(915,36573843380487764587225113),(916,3547457),(917,188572553150496),(920,3252489),(921,186923151433748),(922,3449141),(923,217708402933788),(924,220457316237342),(925,222656205258780),(926,27716763730),(927,213860246470686),(928,227057674838110),(929,217708537167902),(930,28253634642),(931,1657454962383061065),(932,13208364209916567371849),(934,3219733),(935,3252501),(937,3350805),(938,120960977551519),(940,23576045938027306682605586),(941,2547993),(942,3514649),(943,3186971),(944,3219739),(947,3514715),(949,99140403611493486731755574),(950,4612109407373855465504),(951,128656686538949),(952,3252517),(956,3449129),(957,1711436584052072507),(958,3186987),(959,8117526766917053014168),(961,17614096474918247351157474233877225490),(964,210564866203740),(966,3416373),(967,69827109437496),(968,11806208975238712434713),(970,92367097372725),(971,9371950413122333425866),(973,3449143),(976,1616823056242884630),(977,3383611),(978,3416379),(979,3431477246562343944222),(980,208924121595996),(981,3121467),(982,174277693636636),(984,3383639),(985,13624737989),(990,70730351788226115544768659),(991,3383643),(993,113262651236535),(994,3252549),(996,3187015),(997,3252551),(1001,3449161),(1002,3481929),(1003,3514697),(1004,3187019),(1005,1441187619047546905),(1008,3468402263756720480285),(1009,3449173),(1010,3394583748519991353369),(1011,563009333358198857),(1012,3468402262107453055001),(1014,3449175),(1015,579425458999721208910606745658),(1016,3416411),(1017,27985199186),(1018,11474167581912007639088),(1019,11806488200064876847129),(1020,614087779804545929331190759483),(1021,871538200808157821444433313815),(1023,13020618914),(1028,3514721),(1029,1711436583984914485),(1031,11806208974138462511129),(1032,3023207),(1034,3449191),(1035,3481959),(1037,89464347849000257130405926),(1038,208915598762076),(1039,65289410679062857581273236),(1040,3481963),(1041,1058466322244468931),(1043,1616852746614145104),(1046,3481969),(1047,1396149973036736537),(1048,11806208974139200823337),(1049,1121523314298650777),(1050,1121523315104096440),(1051,71032620136623418419798216),(1052,1751943139087884311),(1055,544987238132809760),(1056,8781708647608557986005),(1060,7084387493899106459752),(1061,136901613240344),(1063,563016481123041336),(1064,1135037963753324746),(1069,3137905),(1070,9150449851756030926901),(1096,8117553791813352095893),(1099,130857386434599),(1100,9408893440865653530778),(1180,112161730027669),(1181,16644882537),(1182,864790092622274615),(1183,864791196093849657),(1184,1035944470648791124),(1185,229265087742044),(1186,25233924199),(1187,972894630655205529),(1188,1044962120432017577),(1189,206716307038264),(1190,1071986469458452675),(1191,1724930340504117273),(1192,563016481123401820),(1193,215509513912350),(1194,2877989338365145890834),(1195,31132717844420014532444178),(1196,986402131136774339),(1197,986402131338100931),(1198,1711436585125814325),(1199,1720444884026351671),(1200,1148538865957069002),(1201,1148547112361484495),(1202,139104127639708),(1203,4058770142157375029321),(1204,27649843304),(1205,66527634972745),(1206,3383607),(1207,3088695),(1208,22972025781609006702493714),(1209,1062978719374139562),(1210,8560226109437932273733),(1211,1612347497450889254),(1212,216059135492124),(1213,2878034374362090684444),(1214,9150648038180068745413),(1215,140203773485214),(1216,8670969634721742938284),(1217,13020651682),(1218,1589435),(1219,626468994619286449688080244892),(1220,139101912670395),(1221,1139541013624758459),(1222,139103053766828),(1223,2810197),(1224,9408843900718117511326),(1225,140202699612334),(1226,23576857711881583510011934),(1227,11437445230550160171049),(1228,1396149973103861785),(1229,999920078253678739),(1230,549703412892529250378221551766),(1231,264950604278725924433657520150),(1232,3800380596242677555223),(1233,4464580473188065386516),(1234,140201558532283),(1235,9334908288042316177562),(1236,986401580642582683),(1237,1067474072664383642),(1238,131404995747998),(1239,1121523314097201315),(1240,1071985917487964323),(1241,131404995608734),(1242,77077581330120440196440217),(1243,405366852450582597),(1244,112163139592373),(1245,9298217480572712231082),(1246,3383655),(1247,11363757331797856657444),(1248,179775386009630),(1249,4685968424769855873062),(1250,3137879),(1251,108211478896886721142210639),(1252,4612109407375264800821),(1253,208915598630972),(1254,3088753),(1255,3383679),(1256,3137913),(1257,572023680042254392),(1258,1121523315305259177),(1259,3416405),(1260,4612231000715503796277),(1261,27808430166954960969039897),(1262,25703686200),(1263,139101912703165),(1264,27918278712),(1265,4464526443738177142804),(1266,127558852329583),(1267,210015244476478),(1268,3416445),(1269,3121529),(1270,207266331197500),(1271,1531270607113986073),(1272,9408879931716038869161),(1273,227057674731599),(1274,227057674633295),(1275,1058466873409560730),(1276,128106796474565),(1277,210015244378174),(1278,1121515067961417897),(1279,4464404833902378024992),(1280,3449209),(1281,2629943),(1282,13208413752811003330633),(1283,16980582464),(1284,3136239260595223175193),(1285,1585335794620129312),(1286,113262516822174),(1287,3137889),(1288,572013783833870409),(1289,25636626494),(1290,1071984270166646953),(1291,3121493),(1292,1121523865061089461),(1293,208915598319661),(1294,190221686366234),(1295,1144045712696926382),(1296,193520355319840),(1297,11585118262331840045082),(1298,481941791286378569),(1299,210562785624134),(1300,572013783028408382),(1301,1720444882952658999),(1302,210015244263479),(1303,3137917),(1304,207264250740806),(1305,4464580486933705687060),(1306,210015244214327),(1307,1396207697866981431),(1308,76171477274741065961406532),(1309,67405731997309040586080402),(1310,193520221249568),(1311,25703686248),(1312,70124486727690471777525896),(1313,1135035757078839388),(1314,206716306726967),(1315,70124818809618394554597512),(1316,206716306726965),(1317,1148549312122568862),(1318,8781695141206379839646),(1319,13423149161),(1320,121510263562434),(1321,1071984270166581411),(1322,70126220762173494508462216),(1323,70126220802705891154796680),(1324,38388006954229444257472567),(1325,11363577191111565156377),(1326,1711436584052072501),(1327,1540287703718445129),(1328,12544200348022960726041),(1329,1531274456545533977),(1330,206716306628633),(1331,213310356422684),(1332,1071983718397690025),(1333,11363739320698083385380),(1334,208915598368813),(1335,1396146674501730329),(1336,11806208971939237896224),(1337,1540276157235519513),(1338,11437274092115052650518),(1339,11437274092115052650521),(1340,213860581916690),(1341,23204148725483885417789432469748545349013374042206),(1342,1657384043480162352),(1343,1657385143260479561),(1344,25636626542),(1345,9371999958214516736103),(1346,1585318750780399641),(1347,7674750867053080543337),(1348,1071983718196240547),(1349,1139532766214004938),(1350,210015244607582),(1351,1121517267789979801),(1352,193520221249616),(1353,186923151433796),(1354,13577299093589848498217),(1355,1540282755110592537),(1356,3088727),(1357,1585318752055468057),(1358,544987238132883481),(1359,441404446032191513),(1360,2810167),(1361,1720444882952659003),(1362,70730646814520908402647144),(1363,3137847),(1364,4685896368825085386790),(1365,193520355475529),(1366,108202919607636519910039593),(1367,11363577186163292930073),(1368,66526762467401),(1369,7969930299079226622021),(1370,1612347497450889286),(1371,1711436584052023325),(1372,563001636642324512),(1373,4612231013362907709496),(1374,209465488818270),(1375,4686036005156035477596),(1376,210564866080828),(1377,572017633064190025),(1378,105565599031351),(1379,210015244574814),(1380,2892119),(1381,1711436584052023349),(1382,8707921670763829551291),(1383,1697925786243924028),(1384,194071923327032),(1385,210562785706016),(1386,563016481056194633),(1387,93695551400730004187185207),(1388,4685896378171538202649),(1389,572013783833788489),(1390,228706539601976),(1391,1720444884026400827),(1392,4464580490782197825604),(1393,1477237859294978116),(1394,188029843783762),(1395,1071984270166532259),(1396,207266465562718),(1397,572023680512360539),(1398,628944270603904810635848564806),(1399,25233924169),(1400,58337681405927365620793497),(1401,102265185861787),(1402,38388006945207401260163094),(1403,37782326356634788598030358),(1404,616564265231515256430517354648),(1405,188574767890526),(1406,4612167954170756350020),(1407,65288783480752204265234568),(1408,9408974521053384261819),(1409,53882378666054),(1410,12080996517),(1411,878304194133917842),(1412,140201558548671),(1413,140201558532279),(1414,1148531167630713006),(1415,11437274092115052650534),(1416,11437445232199628939305),(1417,1616860992884236361),(1418,923343489412317364),(1419,1585455090826338336),(1420,139103053717676),(1421,210015244214303),(1422,210015244181535),(1423,230905831211037),(1424,544992186069491734),(1425,14094177263506634293307),(1426,14094177263506634424379),(1427,11585127268431583174682),(1428,167680758104094),(1429,23576414886428377191088158),(1430,4612181473767006535740),(1431,1062978719441445066),(1432,119860995194963),(1433,10805797016),(1434,70124486750212318741995656),(1435,105565600006207),(1436,1720444883825385566),(1437,1724930339832782873),(1438,193528878317600),(1439,193527469031516),(1440,208915598770267),(1441,9187383865151929393302),(1442,4685959442312834302000),(1443,60755311598650549368701076),(1444,9150657044279408787622),(1445,116560313409685),(1446,1396146674501820463),(1447,188574633656412),(1448,188574633525308),(1449,3468303168071438483481),(1450,119860995530845),(1451,208915598762044),(1452,188025011920966),(1453,113263322398919),(1454,11806208975238712434729),(1455,1396176911138742319),(1456,58488567348497592729295342229042462744),(1457,1711436584051974173),(1458,208915598319645),(1459,193524851769424),(1460,25569468472),(1461,574467049787519346391219757221),(1462,9408897943914786971846),(1463,1062978720179642575),(1464,1035927981531652261),(1465,65289410679062857581273238),(1466,9298154425228381888692),(1467,11806208975238779543577),(1468,1711466822836650043),(1469,9298230999067840258243),(1470,77077728922108321519419582),(1471,118761551593629),(1472,9298140916629932441796),(1473,14630756445),(1474,208915598368797),(1475,15704498285),(1476,819747501359243321),(1477,6936804533563573993620),(1478,16643858473),(1479,122607761547410),(1480,65289853509024612403929224),(1481,122605748281490),(1482,139654017630431),(1483,812164833706213883912833777705),(1484,1720444882952609847),(1485,14094177265709348806750),(1486,1004404981955256466),(1487,13355929156956256485450),(1488,14094366416893698367582),(1489,864791192536604731),(1490,126458804101314),(1491,14966989000),(1492,111229809516710255802687512),(1493,122609439637699),(1494,8781708636061336715426),(1495,1058468521871622306),(1496,2892123),(1497,213330758180923),(1498,1071983718196175011),(1499,819747501359702073),(1500,1540282754305286169),(1501,364816861537484828),(1502,188022797279302),(1503,8560293671679284551816),(1504,9408902456310104449197),(1505,17047437407),(1506,819754099503210553),(1507,105565599555647),(1508,864790095776915513),(1509,9371810782839703584831),(1510,57491017589530227767376192838092308498),(1511,23576414872910430543740949),(1512,1785951),(1513,119860995285076),(1514,119858847801396),(1515,3763473600595984924690),(1516,96718751605150747711578137),(1517,22971951954095916701679640),(1518,25703497810),(1519,4685914399168258334775),(1520,15237506058024618016838),(1521,1724930340504117301),(1522,1270046982970499095),(1523,108211478923908868997890121),(1524,13577375652582879780905),(1525,792358093796402129085296787512),(1526,229255355883602),(1527,1044962120566325414),(1528,572017632393019474),(1529,572015983461122130),(1530,11437553315291949621270),(1531,102770796199776928974577734),(1532,945889565199456730109268525122),(1533,3137857),(1534,4685765762786892619801),(1535,572013783833813065),(1536,188572553150537),(1537,423388948011229254),(1538,1541641414099589639752234892959762),(1539,210015244214319),(1540,235851553144912),(1541,128656283091025),(1542,1441187618913329177),(1543,2679109),(1544,13577299091388744867881),(1545,11363460092572981370921),(1546,11806461178467314008105),(1547,1585318751988457545),(1548,4686017990757257560120),(1549,229255355785283),(1550,109962438058089),(1551,13577857590525472792684),(1552,1720503715952058462),(1553,127252650878649637205164105),(1554,11363739317399145783337),(1555,216060276678700),(1556,31133492661720353645772818),(1557,128657827389637),(1558,207997502350661949616833077266),(1559,13624737991),(1560,83419239239165634297397269),(1561,207264250765382),(1562,1787953244006555682),(1563,11363577187812761837597),(1564,756688303973269527),(1565,11806208973589243666463),(1566,188022797279254),(1567,1071986469458256035),(1568,14056842373115293614154),(1569,7139640941020871685211355779137560),(1570,1751949734949642263),(1571,14094348405790032511035),(1572,12544168821175362166803),(1573,1720568580225597519),(1574,23019331640),(1575,1315105519970877477),(1576,27203266064684668397215762),(1577,102266125508775),(1578,229253677883459),(1579,6896229738623997239905925789351954),(1580,1342130966160039973),(1581,188025011871766),(1582,544982288182976537),(1583,572013783028457542),(1584,210015244181551),(1585,1531274456545533971),(1586,12765570287955625025562),(1587,155585995964444),(1588,14630772831),(1589,37782289463146641447387161),(1590,9187518980837935972488),(1591,188022796804115),(1592,1396146674501804054),(1593,193519348686880),(1594,1616852746614145072),(1595,209463274078240),(1596,188022796754963),(1597,1765480880367058974),(1598,14463967798671240970270),(1599,117579473290164895983525910),(1600,13577348634283650588713),(1601,2804103279580172009500),(1602,4464598511776971554864),(1603,215510654902318),(1604,1270064574820999191),(1605,23576414872910430543773720),(1606,1135043459767140420),(1607,4612149924927094841385),(1608,66801121355896757796634760),(1609,1540274507968077849),(1610,126457663250629),(1611,71335294313373298058428578),(1612,7748821409414953153040499568238620),(1613,986394981894971547),(1614,96718751605150747711701017),(1615,990912328102273181),(1616,14020939695025891532845),(1617,111613786210450),(1618,12544195844423333355545),(1619,130857723322411),(1620,1531273906789720089),(1621,139101912670389),(1622,3800349060048760324114),(1623,983018086744087238368238575650),(1624,122608432717980),(1625,7084410014100092207259),(1626,120960977592474),(1627,71032915230477703850606754),(1628,193524851785820),(1629,3468402263756049391641),(1630,25569280082),(1631,1121515067961442473),(1632,9187528014427953094850),(1633,187473041522720),(1634,3468402263756720480281),(1635,463922444840378441),(1636,65289078637662383513960584),(1637,1612347497450889289),(1638,89464347867014655371427876),(1639,2695489),(1640,1004406083547381919),(1641,11437553318590484504614),(1642,4612231004564197146677),(1643,8707921675710759395486),(1644,14094708658021329199151),(1645,196819762864201),(1646,4612231013359887515701),(1647,193520221249609),(1648,12685000875),(1649,25636626511),(1650,113945317250799959968063551),(1651,11806208975238511067165),(1652,140203705229375),(1653,66527030820920),(1654,1148538865957027999),(1655,1535758262950215702),(1656,1540282755110592543),(1657,1711436585125978189),(1658,544992735221301270),(1659,616566079247609626062098907298),(1660,4612172440176251281428),(1661,562996687028002841),(1662,209465085796407),(1663,1121523315305283753),(1664,534845714274290528294783828104),(1665,4464580496830115758153),(1666,1540300897052647497),(1667,1396149973103861791),(1668,1396151622304178207),(1669,96718677547956825762471984),(1670,4464404833902109564957),(1671,11806208975238511042597),(1672,1531292598890307604),(1673,1711436583985127484),(1674,37782990633099316534091817),(1675,1148547112294277310),(1676,5152356032442618495780239204589765),(1677,115461049714214774791553118),(1678,27985199189),(1679,186925366026308),(1680,22951976982),(1681,188025011920918),(1682,14094348402495188885598),(1683,22951977030),(1684,188023401308233),(1685,7121298996997744017558),(1686,9408708772936610529430),(1687,14020088505352482988085),(1688,193522570068048),(1689,139649251500085),(1690,851282594758877330),(1691,544971293200973849),(1692,105565801291950),(1693,1751936541212729365),(1694,64382716206256697879199880),(1695,65592084932391524614971538),(1696,210015244632155),(1697,130305551278274),(1698,995399983804268701),(1699,2878034384807786692636),(1700,569510453373624978173438951476),(1701,93700237206988899412795433),(1702,1053968768722395188),(1703,851279295821291666),(1704,1585318751585706013),(1705,193522570010701),(1706,11437274093764252966950),(1707,1040442028197167250),(1708,76171108353383040204259500),(1709,13020602530),(1710,1589429),(1711,130306960498860),(1712,9372022478411073536182),(1713,3137883),(1714,70125372288515545213763736),(1715,136901614280841),(1716,14316384837782664077356),(1717,38085258972482823352860702),(1718,5152311464786228860986334154580072),(1719,8191340768108593004700),(1720,8781713157805858996423),(1721,70126184012814281074090120),(1722,990910679572979865),(1723,127558852591655),(1724,1720475121737383995),(1725,100067236446375),(1726,69825565777982),(1727,563008784206307401),(1728,990912328102273171),(1729,1657385143260471369),(1730,208915598762069),(1731,24093122670),(1732,11363757335096391540756),(1733,9150562458790488350867),(1734,1058467972988494019),(1735,139641936584745),(1736,1711436585125814331),(1737,7708172375834577044036901709504594),(1738,7969714099905478328343),(1739,13577366648683770683437),(1740,1711436583582269469),(1741,767592344971126034494074978376),(1742,1540282755110658079),(1743,14094852773211955413023),(1744,1148544913472151727),(1745,1540300898462031945),(1746,96717496956336108619628573),(1747,14094969866802938118191),(1748,1711436583582310459),(1749,1720444882751332407),(1750,94569275646117),(1751,208915598770261),(1752,878300893853974677),(1753,113263121064099),(1754,117580653994370105849659417),(1755,7859218298442515480729),(1756,66527433547798),(1757,990909029500002452),(1758,37479504587904174864564252),(1759,1139540462862295221),(1760,94569476980901),(1761,71939757133108620098388130),(1762,11437553318590417379366),(1763,1711436585125765173),(1764,11806479192865622122537),(1765,4612172439626495467540),(1766,563016481123303480),(1767,572008834420686870),(1768,25636626539),(1769,1585336896212131920),(1770,1711436583984963643),(1771,11363487116369903132708),(1772,11363757335096324431908),(1773,11437553315291949621286),(1774,102266662355071),(1775,139650056806441),(1776,131405465313438),(1777,70125113957525223174865049),(1778,130855440719981),(1779,574473699432992604957456220296),(1780,534850852578098393427893010582),(1781,1135029166586626245),(1782,1135028616361025692),(1783,1135029166586626257),(1784,1148549312391266462),(1785,11806479192865622122521),(1786,792339660444993427654208102452),(1787,102265051635863),(1788,1135028616360984749),(1789,8191340768108593004690),(1790,623991300118846993629502046260),(1791,563009333626634322),(1792,563009333626634325),(1793,11437274092114985525270),(1794,1053963822665654466),(1795,4686035996358868475963),(1796,1071984270166646959),(1797,70126220762172394527023240),(1798,986394983304257691),(1799,873787398823288983),(1800,11437553315291882373142),(1801,8707709976289488437291),(1802,9150562458240799809673),(1803,1657385143260479567),(1804,71032546349635577232965806),(1805,16040845503),(1806,1711436585126027349),(1807,1148544913472209071),(1808,107212988154007),(1809,13020651666),(1810,1121527164602491046),(1811,25636626535),(1812,24093122663),(1813,860282098304696475),(1814,767559398163359709213340688439),(1815,14093884489946221781047),(1816,986405430141468826),(1817,8560329690579020873890),(1818,121508518387863),(1819,1715931938416296016),(1820,206724830904441),(1821,9335052420823920246940),(1822,1139541563380416668),(1823,75264155603631956639121576),(1824,58337607587423674300604569),(1825,1067454278904684692),(1826,4464575990480903872565),(1827,972894628306198676),(1828,7969952806079764340889),(1829,121510733455532),(1830,9408884439712907468966),(1831,66527030845496),(1832,1117012562409136213),(1833,1693479915003781176),(1834,990909029500002451),(1835,569500778867573644611941629976),(1836,4464594007628192423989),(1837,1058459173606678686),(1838,1121513418693992617),(1839,136901614297225),(1840,127243242913056959364530231),(1841,2832537686216294606663748638062492609164935330),(1842,13020602514),(1843,65289373785574160406356118),(1844,229256563884123),(1845,1148547112495603902),(1846,70124781916130796891324552),(1847,995412076083191954),(1848,161083554103324),(1849,96718677547956825762471968),(1850,7010591510957521100953),(1851,9408668240539762811033),(1852,58337459986447837458366600),(1853,9408879922918737649830),(1854,9408663729243554046105),(1855,1040442027928903849),(1856,990909029164458135),(1857,7010591510958125162646),(1858,7969952814327376576658),(1859,1148531167496429742),(1860,1715905546915635226),(1861,4612172441275964235802),(1862,70125519893996081396629640),(1863,860287595661549730),(1864,6936804533563641110676),(1865,544994933439209513),(1866,1148547113099706558),(1867,8560212598639050645640),(1868,1053963273782206618),(1869,1765453939111059511),(1870,12215083159),(1871,102814740316309),(1872,628944875177549131643254120645),(1873,628949710917585949975169532008),(1874,111229809516710257815953462),(1875,1139540462862434491),(1876,1135035763185885288),(1877,2080863),(1878,1144042963649233000),(1879,9372085536505458294971),(1880,75264229323048209081565344),(1881,572023680109625406),(1882,7637816842660053696670),(1883,9372081025208376885435),(1884,1891617409095147612),(1885,42208100528625250202081804758878503004),(1886,12544930000984536490052),(1887,15705358435),(1888,71939609590682877617750162),(1889,628944270603787700557157957734),(1890,139654889177183),(1891,196828018049131),(1892,196828286730440),(1893,139653682086088),(1894,25234964584),(1895,13208350699117684908073),(1896,13872816333525359730792),(1897,128658296529007),(1898,1071983718196240553),(1899,13872771297529086025832),(1900,589330491283084141723930443934),(1901,15533212478833507164264),(1902,230905965428798),(1903,8117553791814291906722),(1904,4612231013360290168885),(1906,116560715472954),(1907,1148556460089139383),(1908,1053968770869780564),(1909,534854176828936405283429826696),(1910,130857387475107),(1911,13208922725546104094772),(1912,8597173647378151415956),(1913,8670969634721742831774),(1914,102265185853589),(1915,139650460450984),(1916,1711470125062791276),(1917,16913350765),(1918,1878139598783643834),(1919,129758144225455),(1920,139650460475560),(1922,12886278193),(1923,120960977461407),(1924,105565196886077),(1925,58035080741394615225794622),(1926,584364524697841972512619298978),(1927,8634112164373743206494),(1928,208922913775676),(1929,113263121064133),(1931,11584848046354197815322),(1932,13208922725546104193088),(1933,128106930692293),(1934,959373385405841557),(1935,100067638714425),(1936,9371765743541136859193),(1937,103370979834307643737620538),(1938,15680786414928361676908),(1939,114857324944414977490845822),(1940,1035930177400332346),(1941,614088988508995584237096124442),(1942,9372062984418702459000),(1943,1711496515489341500),(1944,207274854154332),(1945,8191345281054807646370),(1946,13209003792540433449084),(1947,100065759666233),(1948,1693453525650972776),(1949,231453372358724),(1950,576947161807529617883995259038),(1951,14020579440595034669114),(1952,1117009262800502852),(1953,8670969634721742938274),(1954,128656485163167),(1955,71032583252144118314819770),(1956,1144028117624897718),(1957,14020579437296499785780),(1958,77078208352784660798226590),(1959,1135043461243535452),(1960,1071985367463542883),(1961,11806672880635350573111),(1962,76170960576741529328353372),(1963,5111736730573594571806280740462645),(1964,14020579437296499785787),(1966,64080005244108909296451736),(1967,864790092890742843),(1968,475423381359569067556051787818),(1969,628944875251336107938226593966),(1970,1711470125062791260),(1971,77077728723925745572053156),(1972,1053942376752324662),(1973,14094456515275196383326),(1974,76170960747892609490681960),(1975,71939277558298949392384158),(1976,1062978718233223341),(1977,1711473423597674588),(1978,1693453527530020968),(1980,999919527558463685),(1981,1117020815525314757),(1982,999919527222878402),(1983,70730757630114233625125050),(1984,1720477324451766366),(1985,9150449851756031451193),(1986,1720480623255085150),(1987,13872771290930942517352),(1988,990912328102264988),(1989,1540287703718445123),(1990,122608030015637),(1991,959373384130732181),(1992,71939794188731302441877650),(1993,8117553799512148492474),(1994,1148544911861473449),(1995,990912328102264981),(1996,1720514708518060096),(1997,1062978718233108643),(1998,8781713157804248031390),(1999,11585118260682169860122),(2000,7084387493899240202298),(2001,1540282755311919129),(2002,1053958869426716765),(2004,1135043461244493928),(2005,131407344656581),(2007,1135043461244420200),(2008,864793395117137981),(2009,1116998272919437369),(2010,9298212957729080680552),(2011,31132459540458438559776791),(2012,1720477324451766382),(2013,7822284278442500808763),(2014,8707732492638089404552),(2015,1711506409349611612),(2016,1697995610467500124),(2017,9297996781644472451164),(2018,1144045712428351647),(2019,1720514708115996782),(2020,1860126296564482158),(2021,71939794188732401953521810),(2022,11364014103501432389652),(2023,819738703185780789),(2024,819754098429468729),(2025,129758144315567),(2026,103916332368027),(2027,13577668421745044717672),(2028,103371644034197779305365586),(2029,103371643980144688172253238),(2030,13208332681418627276841),(2031,986400480124199067),(2032,777516413555760094552778883098),(2033,96721887853441084459483196),(2034,103371643763927925593358391),(2036,614087779804563951429503352892),(2037,102265387204763),(2038,139652204838995),(2039,990912328102043799),(2040,139654620708959),(2041,7379562422875380580415),(2042,1135023666812919866),(2045,14020390289414376366172),(2046,255043456522892246143610576937),(2047,1135033556780425301),(2048,1135033564162474077),(2049,105561639608375),(2050,16912195669),(2051,7084369471804015435835),(2052,1711436585058705461),(2053,13020618901),(2054,77077728913094523718484154),(2055,113811936993429),(2056,8634067138823836876949),(2057,8486367065098930667583),(2058,39549320100205198233345256197312585897),(2059,1716000116324687966),(2060,76775423657688928290668648),(2061,990912328102330555),(2062,127008559980710),(2063,1062977619862528194),(2064,70730278001244872233148578),(2065,1062978718233223323),(2066,999920078253760699),(2067,42208039775492577688062017072438665390),(2068,1638481),(2070,1540287703718469705),(2071,103371791689221766457933918),(2072,103370241811373925016797239),(2073,1720480622986649694),(2074,954863184950042678),(2075,14094366420192233250910),(2077,77078171634958890018848943),(2078,1139540462862295213),(2079,127006881996971)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x287c67b90271d45 0x106c75086291a32 0x25f4308901f0016 0x17442d084b713f2) (w 0x86c6a28a7a9a33 0x189c0138b951ec6 0x109c2d2800b0c5a 0x85c2e88d19084a)) (q (w 0x25f42d085a7096e 0xa5c382901894f7 0x3ff44654b958c22 0x243c478889d11be) (w 0xa3c0668ec30846 0x32ac3678249056a 0x1c14658828d1dee 0x189c7b18b95043e))) (q (q (w 0x109c23084650c5a 0x164c80f85d10016 0x184453d898d0b32 0x168425b8571081e) (w 0xc74063442392fa 0xd041b58cb11e1e 0x169c31980390416 0x29ee14f8297171e)) (q (w 0x29ec5c7c41b1309 0x200c59f4a7b9ee2 0x2f042d38b959286 0x29ec806841b0072) (w 0x15842af84b70ae2 0x25f42e585c9042e 0x392c29285950a3e 0x2e5253dc4230b42)))) (q (q (q (w 0x15c453d862716fa 0x85c4be85a10b4e 0x29ee21185c91e36 0xe43818fd31ed9) (w 0x29ec213862d0c4e 0x16842af84b70c22 0x108c2e585c912fa 0x108e4be84230dfe)) (q (w 0x109a4bec36b0681 0x8e43294a7b896e 0x2e56313842696fb 0x1c3268cc34911bd) (w 0x3dc42b18ea192fa 0x3d3c2c98e4b0422 0x1844317841b00e2 0x164c25b8571042e))) (q (q (w 0xcbc46f4ea38b42 0x21344e787a31502 0x34647cc4ec38dba 0x27a41e74d199502) (w 0x34667618d1910be 0x35b64918f011ad9 0x392c4c2821112e5 0x217c7558c209d87)) (q (w 0x15c476189231286 0x3ab2761c5a10b26 0x15bc07680350326 0x1c400484090836) (w 0x16842ca86111d86 0x204453e4ec38846 0x3afc47b891b0e92 0x1cd46ec4ee39df6))))) (q (q (q (q (w 0x20a44298f191d4a 0x3bec4a186d91026 0x9240c28921059a 0xcdc19f8ee304e6) (w 0x1ecc2b79023052e 0x15c43088291171e 0x19cc38185931c96 0x168476182170dfa)) (q (w 0x3e7a166cea30846 0x22ac46a83cf0f56 0x8e411b82bb1242 0xcc352897303f6) (w 0x15bc06780ed006a 0xb3480680090812 0x3b0c37e86cf0e06 0x149472585931d46))) (q (q (w 0x16842b882170b2a 0x69c45e42cd8846 0x13d447947ab911e 0x2e8e5d18bca971f) (w 0x3a8e2d082cd1ef5 0x3a9616684231bd5 0x18447b882972031 0x1c143168387131a)) (q (w 0x12dc2138ea31d4a 0x35b2761c2cd0b42 0x3b0c07680350326 0x15bc2cc80090c22) (w 0x109c212862d070e 0x108c16685a1096e 0x1bfc7528ea30e0a 0x40ca166cea51d46)))) (q (q (q (w 0x164c7bd44258b66 0x15ba6b6c5a10e0e 0x28e2751c03901d2 0x92251cc611081e) (w 0x34b415081951372 0x106c38686350512 0x37c09f802d1472 0x2c01c821f0ade)) (q (w 0x15c475180710012 0x1a7470f85a1096e 0x3a5437e8fab0c02 0x85c16684231ada) (w 0x1c42c98f4080e3 0x16842b8840f0c22 0x1ea4792885480e3 0x33dc751869d1246))) (q (q (w 0x408c14b82671df6 0x392c4fc86290ae2 0x15bc210800b0b26 0x2e5431387b30846) (w 0xb3403885a1096e 0x189c3538e6284cf 0x34647624a398c52 0x8e411a8eb11d76)) (q (w 0x25344b9867303f6 0x392c2b882171472 0x33c00589f90b26 0x4dc0628033006a) (w 0x147c210800901da 0x15bc1338df70a4a 0x2e542ca87b30846 0x18a400e85a1096e)))))) (q (q (q (q (q (w 0x8e616680710c4e 0x1c0c30082d11ea9 0x8e474a86fd0d9e 0x85c2b782671bee) (w 0x165431487b30ae2 0x189c2118b950b26 0x168425b82cd00e2 0x85e0158df880e3)) (q (w 0x153a11cc4890071 0x99e293852f00f2 0x32166c35d0db9 0x34fc293442392b6) (w 0x256e72585a18a5e 0x159c07284830059 0x392c2974a398ad2 0x193427181929a33))) (q (q (w 0x15ba0c9c48f081a 0x23ca696c33b0912 0x10340064d3f8b06 0x34fe69f88fe9adb) (w 0x404a6fcce4b0ad1 0x398e37886ed0cfa 0x15b4752c48f1309 0x222417288b69d77)) (q (w 0x3b8e1a7832a9d87 0x3462780c0e30ad1 0x392c3bf4d1980f6 0x17942fb4f039bf2) (w 0x3c5603a82ba9e1f 0x299a792c543128d 0x2eda7a7c58d0b16 0x1aca7aac2d31e2a)))) (q (q (q (w 0x29fc47c4f5b9816 0x20b47ad863f0bc6 0x18fe41e88430cc2 0x327adc0730a5d) (w 0x371c7774f638906 0x14bc2a182a49edb 0x273c5404f778a4e 0x23027bdc6c31076)) (q (w 0x8dc6e04f99851e 0x3e9e09385de9b83 0x23526ccc35f1b31 0x369436e4fad8522) (w 0x1ca441e89e906b6 0x32ac373435b908e 0x346403d8ef09b4b 0x39475d4ef19c96))) (q (q (w 0x260672589809fcf 0x3fde1d683af0071 0x23827fcc1950491 0x23a27fec8cf0ef6) (w 0x8ea806c8d70ef6 0x83c1245013891e 0x2c64b5019831e 0x407e30886c2992f)) (q (w 0x1b0c41d87b12059 0x408e48d88f7120a 0x409e4508aa31145 0x40ae1a282ed07b5) (w 0x40e6185819503dd 0x1cca820c4ff1179 0x150c6ba504380aa 0x246c33e8f7aa08b))))) (q (q (q (q (w 0x411e16d82c29ef7 0x3dea0d9c1b31cf1 0x392a73cc91f0c22 0x8ec4c04f7b9c86) (w 0x39e673c8922a093 0x26342cc81951eb9 0x3d7618583790b26 0xa4403783271f2d)) (q (w 0xa4c1bc86e712ca 0x22b2825c3790576 0x2bfa826c8e905da 0x16cc717504f852e) (w 0x90c11f81eea0a3 0x41562a18526a0a7 0x134c27c84d90c99 0x4166152852aa0af))) (q (q (w 0xa9a5f8c4ff17e1 0x14ba114c34b0452 0x18f44a9505b9f2e 0x30f231ec6810d5a) (w 0x1dc6dd46ad8ff6 0x417e27883cea0bb 0xaea830c48f1ab5 0x34fc7fe506383da)) (q (w 0x418c0644d3f91fe 0x3bc40164ffd8622 0x34660138d189de3 0x2cba831c9bf1be9) (w 0x3bd42974b2f891e 0x419e7af86daa0cb 0x29a82fd05f1241 0x21f4462906982b2)))) (q (q (q (w 0x27a482f506b91d6 0x2b14196505f907a 0x13fc39e506d9182 0x2412838c8f320df) (w 0x21e2839c91b205a 0x41d647388c120d2 0x24127d2cfa5125d 0x407c41d9077a0de)) (q (w 0x41ee0048492a0f3 0x23da83ec9570bf5 0xb9429a5073a0e6 0x25b44218817107a) (w 0x123482445359076 0x41968328568a093 0x15a429781411de9 0x30dc0c3868ea0ff))) (q (q (w 0xbdc5358c251876 0x1eac16088bc986f 0x4206256856e8f57 0x40364838fff2019) (w 0x2dfc29780770a9d 0x39e434c864ca107 0x12ec2b35085891a 0x12348428851210f)) (q (w 0x1ea2842ce790d32 0x41fc3d4cefb0ae2 0x4226361883d13d2 0x1bf426f8fa90acd) (w 0x1c473c86112112 0x24327d4d0850cd6 0x18447d7506fa0de 0x1c327d4cfa9210a))))))) (q (q (q (q (q (q (w 0x3cf48324b099612 0x2cae59586ba9e7b 0x4dc1f9830b1ec9 0x27a436e83430ade) (w 0xa547b24faf907a 0x40647d7848f001a 0x1b741a18e4b0512 0x3d962b8883d13d2)) (q (w 0x27a47b286570db1 0x15c430886c3107a 0x3d9637e869b0072 0x3ebe82984690a4d) (w 0x17945d98d3b0589 0x23544608f1f1f9a 0x1e3440b896d0bf2 0x20f4421883b13d2))) (q (q (w 0xa647d7819d0d86 0x9241a183eb06ea 0x1c40b5818f0512 0x1914325800d005a) (w 0x33b407380df090e 0xe47b28d8d0ad2 0x184437e86730d36 0x34ee14483f299db)) (q (w 0x1c345848ced1235 0x39e4318862f1f52 0x50437e4ced9242 0x3ebe1dc86fc9ecb) (w 0x3ea473c8b090df9 0x40661dd86fc9613 0x3bec308857112a1 0x2c2435280331e7a)))) (q (q (q (w 0x25464908ced1f52 0xaea676cd1d1209 0x17da7d4c30b0322 0x1f1420a83fd07ee) (w 0x1b6464686630e6e 0x184436e835306a2 0x235427889e90892 0x205c41e86731236)) (q (w 0x2544584901f1086 0x32a1fbc9210c5e 0x21423e2c13b028a 0x3b9c37e4951891a) (w 0x3236246823a9613 0x2e7a79fcf591e7d 0x33c1984b9f8bc6 0xa4c14a84229eb3))) (q (q (w 0x32b46438538a0a7 0x321e2f285e70e26 0x1cf2842c23712e5 0x3e6c64d50898bc6) (w 0x25ac46c4f9b8ade 0x1a924b5c8d7119e 0x35b2845c0350066 0x2c2a846c4e309be)) (q (w 0x30d43c0508f92c6 0x1bf413083c8986b 0x208c6ad5091832a 0x30fc84880351ae2) (w 0x263437086e500e2 0x38c7324c3f9cf2 0x159c2438da512ca 0x38e61f85691b1a))))) (q (q (q (q (w 0x61419582731c25 0x22ac53583452056 0x1b9446a8c3f91ce 0x1e943c6898d0dc2) (w 0x20f437e908f071a 0xfdc80f88470e52 0xe3461f4d719cf2 0x19a4709c6fd0dca)) (q (w 0x3c5c473508f931a 0x423c2b480cf1156 0x1e346b888d5166e 0x211c394883d0f4a) (w 0x35c673c83f7203e 0xfdc6b8828f01c5 0x22ac17688e681c7 0x39e438080e29ae3))) (q (q (w 0x298443640e387ee 0x15ba80fc8bd113e 0x95c24789730a3a 0x1b0c41e87a5068a) (w 0x184446a88ab11ce 0x14761fb898d0cd2 0x1ca446a8b37187d 0x20f4423878d0f4a)) (q (w 0x1b9428e8f830d8a 0xfdc4c686690c22 0x93409087828a3b 0x3d62126c3db07ba) (w 0x123c4b9856f03f6 0x20f43d28b371aba 0x147414788d50d86 0xfdc308898d0cd2)))) (q (q (q (w 0x1e9483688d48a3b 0x1e0e7c186c5107a 0x1b9c6d2834304ae 0x159c06784870c8a) (w 0x184428e85691b1a 0x39e438080e307ee 0x384a071c63107ee 0x211c3c687a50e52)) (q (w 0x39e44c686c3107a 0x147630883f711aa 0x2424480ed0add 0xf1c37e4489806a) (w 0x384e21a8ab4987f 0x2ad27acc3c50df9 0x81c0908907195a 0xcac19685130082))) (q (q (w 0x3afc4d1891d0e7a 0x205c41e87a51076 0x211c39483dd1086 0x393c45340418d8a) (w 0x39e4380851c840f 0xd475a451d87ee 0x9dc1a28040956b 0x3e0c10388e72056)) (q (w 0x211c3948f411d7e 0x2b5c45e40418d86 0x1b8428e4eb5920e 0xf34373451d87ee) (w 0x14c69a80ed20db 0x102848cc3f211f 0x393c4714041966e 0x1e0c46a8207068a)))))) (q (q (q (q (q (w 0x33c7bb90911f06 0x14747bf85690e02 0x18bc1fb8e790c22 0x3ad2103c0e31d7e) (w 0xfec27f89071c26 0x205c41e8b370fe6 0x1b0c41d896d1086 0x241228ecebf123a)) (q (w 0x3afc83c478389fe 0x384e1fb859301c6 0x233445b906910dd 0x23a48348e569d6b) (w 0x11dc32b8b9f1186 0x230c58788e89caf 0x34e40f7819d12ee 0x395c37382b9056e))) (q (q (w 0x15417c906b1d6a 0x4114019813708d2 0x143c79e85270a5e 0xa8c22481cb0c22) (w 0xade2b385691efe 0x11a675f8e4f1209 0x25b43ae82b719d9 0x20ec4228661102e)) (q (w 0x4244361883d1086 0x81c3808e130ad2 0x18bc1fb8e790c22 0x81e31880e31d7e) (w 0xd144d185131209 0x3afc39e88e705da 0x235445586c31076 0x15c42c98f41051e)))) (q (q (q (w 0xade07183f70c22 0xfdc15b908f0ad1 0xade07182072116 0x7ba020c04111a9) (w 0x414c3528de104c6 0x147416982f9002e 0x3d042078041032a 0x18442b88593131a)) (q (w 0x422c318862f07ee 0x10615b80e3040e 0xbe45a3810b02c9 0x3a7479e846905a6) (w 0xadc02085691dea 0x81c84586310c5e 0x3afc83b404181c6 0x102071c6c31076))) (q (q (w 0x1061fb8e790e02 0x21f2103c59320c9 0x137c24942b782b2 0x36441c78e8887ef) (w 0x160c70044698692 0x106020891e8a27 0x14766c68c9b0ad1 0x36433284690121)) (q (w 0x1c4c3b187370eae 0x18c39e85e70e2e 0x214c3f1884d14c6 0xf427f83490dba) (w 0x159c71a856e8d4b 0x33b676989229937 0x13c447385b31c0d 0x38060bc800c9a73))))) (q (q (q (q (w 0x1e418a85450271 0x384e54b86ac8273 0x19941a987ed1012 0x2afc52c886110ca) (w 0x230433e84ff1732 0xa3c48284f10b66 0x374252ccd3907aa 0x1e2648e84f10f12)) (q (w 0x241427885b3198d 0x296446a4d3991ee 0x1c0c64788e69c6b 0x248c449828f1182) (w 0x323e46a8e350082 0x28c0a680c310f1 0x178402a800f010a 0x202428c84510a7a))) (q (q (w 0x215c3f187d30fda 0x13d438183cf10a6 0x2414278842f09fe 0x28e189892311ee) (w 0x1043088c8f0c5a 0x421c4a84c8f9c6a 0x323e64789209c6b 0x1c2271bce370db1)) (q (w 0x15bc1208b3307e6 0x123c0c982b10566 0x392c149800d1e8e 0x3c9429680730a4e) (w 0x64e02086330a82 0x64c72bc41b1ab9 0x19d449841938c66 0x31d42fb4e899da6)))) (q (q (q (w 0xecc75882731d12 0x10a4205856f1666 0x3424484f908da 0x184438489b90526) (w 0x6468c8efb1d7e 0x1cc29385911e4a 0x64c33580710a5a 0x323c02086330a82)) (q (w 0x31d680388d48327 0x1bf2744c7031242 0x3a240c94eb5a116 0x11120c9c28f0082) (w 0x3574744c8230912 0x3bd6020862d1a32 0x107433885251c85 0x1ecc7be80710ace))) (q (q (w 0xc4c3168ef51eff 0x323c3088a830082 0x2a0e02081930c5a 0x10bc04582df133d) (w 0x21e4473891d158a 0x1b344a388f71182 0x3dfc77a86110e06 0x2a0c020862d0626)) (q (w 0x64e647828f0326 0x248a4cfc67d1245 0x19c2541c9211a72 0xd47e24c8f8976) (w 0x3dfe33e89369deb 0x3bda7c1c26b0391 0x18b45414fc58326 0x1a92541cfc50082)))))))) (q (q (q (q (q (q (q (w 0x1ccc5fb853d0bca 0x1f8c3e987ed0e8a 0x10bc66388530b6a 0x13c447383cf09fe) (w 0x241446a88f71156 0x1f4e30889210d4b 0x2d7461d8391190d 0x18943f6872900b6)) (q (w 0xba442988590e8a 0x239c1e78f5f09fe 0x235444988ab09e2 0x1f4c490862d120a) (w 0x1040c985510e06 0x1c0c63a47d39506 0x2fde7ab88dc9507 0x2a047148c2310c1))) (q (q (w 0x23dc49185b3133e 0x3c1c79e4c238c22 0x13f42218ed89c53 0xf1c71485911e8e) (w 0x19d437e891d078a 0x329c5c34ed98ce6 0x15c471b8f610cae 0x184437e838d1c52)) (q (w 0x254a653c8d51156 0x9dc79e8c73023e 0x18e42b889790026 0x29b422784510d72) (w 0x202441583cf16ca 0x206440a89e90fae 0x13d446a86111026 0x326c168401391ce)))) (q (q (q (w 0x346c6848f1c32 0x67434d82990536 0x4c3a485fd1d7e 0x1c0c1838ed9194e) (w 0x22ac31981cb0c22 0x23dc02084f5085e 0x329e38180409033 0x272442985331cc1)) (q (w 0x38a42b883cf15ee 0x2354339867f0dfa 0x14ce47382d5158a 0x195c57bc0710a4d) (w 0x23541e78dc70ae2 0x39842d88be09c33 0x3862714c853109a 0x1d2435e8e290d9a))) (q (q (w 0x2b1416a85330026 0x20644608ca711ce 0x23dc455842f09ea 0x18cc0e581930c22) (w 0x248402087d31846 0x14b423280cc8027 0x1540a688791096 0x1ca415483e1101e)) (q (w 0x2164174827f0e6a 0x1c0c70c88e710a6 0x18b44498541057a 0x22ac54188d5069e) (w 0x4c31687d31dee 0x4e49081930082 0x22045cb8ccf101d 0x1fd46aa419384fe))))) (q (q (q (q (w 0xb5c177886c8a67 0x3bbc58988ae85df 0x4c48d47d3914a 0x1fd6026807e8027) (w 0x23040d382dd1551 0x239c44989230b66 0x4c382828f1033 0x1fd4721484b8082)) (q (w 0x16cc5ff89048feb 0x246a541c8f71246 0x2a0c48d484b9096 0x3bdc020884b0c5a) (w 0x13fc5e38a289097 0x23dc49189050e0a 0x212c31680131236 0x2fec3fb484b8082))) (q (q (w 0x21e41ca8a089627 0x23544558923120a 0x1ca47f14b9791ce 0x241fb856e9847) (w 0x212a667c053194f 0x212e02080130dfe 0x43403889652021 0x1b3429585690a4e)) (q (w 0x104009884b0b26 0xc3c18c8ef68027 0x16cc70388e88083 0x212e46b89291256) (w 0x238c3d58a0317b1 0x243c7dd888f10ea 0x331444047ab921a 0x2e5a5eccec511de)))) (q (q (q (w 0xc7436a4cc5863a 0x12c086807e9c0f 0x212e800884a80ff 0x32744368b1110d1) (w 0x214c42c879b0e52 0x32762c188e70ef6 0x23c4465801f1139 0x1b5200fc583193a)) (q (w 0x34e40098c9d8a8e 0x253c5404d399246 0x160c4cf88790b66 0x248449189051a72) (w 0x24dc7628bf0929f 0x253e4a7891a97e3 0xc4c18a801f0f55 0x3bda00fc2d305fa))) (q (q (w 0x10446a801f198a 0x253c020884b1242 0x1a9430a88f6803f 0x33ec43c8551193a) (w 0x4c48288ab11ce 0xc2463a40419236 0x3d7c3f28879063a 0xb4c2c188d51156)) (q (w 0x106020891b120a 0x235443c8df31f31 0xf3c42c872911ce 0xa3c63a46a589e2) (w 0x151c47b86150146 0x4c36a891b0d4a 0x28e020801f0dd2 0xc4c352cc751235)))))) (q (q (q (q (q (w 0x248402080a305fa 0x21c200fc01f0e06 0x11aa020c2d505b2 0x29da051c42909d2) (w 0x1f9650187ab85be 0x212e438838f10d9 0x1bf24a7c1150295 0x2fec5094a77956a)) (q (w 0x1a044a94cc58fee 0xf44d087130bfa 0x1ccc29e85e50bce 0x1f8c3f688150e8a) (w 0x9f46134d3989fe 0x1edc58b83e112a6 0x1e4c3c687b11012 0x18941c983910f16))) (q (q (w 0x1841758a0914b6 0x18961a284ff02b2 0x1e2e02082df10d5 0x1e4e5658a1714c5) (w 0x2232504c50b14f1 0x36253cc6150c2e 0x280c4174b178ebe 0x1bfc00f47918f22)) (q (w 0x38a63828b969c33 0xe0a730c4af0cdd 0x3b6673086e7021e 0x238c43a87ab1179) (w 0x3d7e7f288c29eaf 0x3d8646087ab10f1 0x32727e2c08b18b5 0x38644915001863a)))) (q (q (q (w 0x3864714801ea00f 0x38a48008ef69c53 0x3d82714ce190026 0x3f1445c4f618f36) (w 0x21843f68f6110e2 0x1e6c7ab867d164a 0x3d8633e8b2510c2 0x218427f87ed1fc9)) (q (w 0x284c48385b31186 0x38ba7e2cba31ec2 0x22dc33e85b31676 0x235c77288cd10de) (w 0x3864382828f1f8a 0x7e00f8e29200e 0x38a400f83151939 0x2ffc47b401f8026))) (q (q (w 0x7c48d89050b66 0x32f47fd401fa00e 0x327601f8fe097ff 0x17c637685f11c9d) (w 0x17e270cc67f12a5 0x176a0d5c6810356 0x1cca714c5b502a6 0x27fa7e2c0630b0a)) (q (w 0x10524ffc39302a6 0x16d47c54fe18c72 0x3e2e533868f0e22 0x2b2a6f1c3171bc5) (w 0x1c427f2c583197a 0x25e453389530356 0x357e1238d5ea003 0x3f527f5c1371fd5))))) (q (q (q (q (w 0x13842204fd5866e 0x2176151885ca00f 0x1e2a829c5930a4d 0xc945d1478b87aa) (w 0x26460a489909747 0x40e27a3cf471b19 0x165482e50398512 0x34361768d0ca0bb)) (q (w 0x38ca548c5731521 0x149480850698016 0x3d567aa8bc48a4b 0x1a8a0d5c5e70355) (w 0x16143f046a38546 0x39060138e408fc3 0x13a642c61f1909 0x164c7bb404f827e))) (q (q (w 0x317e21a8c5e9eef 0x22aa2e2c5c513e5 0xb5429949f3a08a 0x1f4e2f787d28a67) (w 0x14d27cdc9731f35 0x185c76745358c36 0x39061bb8e408c37 0x32ba6b4ca6d1ad1)) (q (w 0x1a2c32f4caf8bce 0x1a2e35e8c868cbf 0x321e03185850a31 0x2c0a767c01f123d) (w 0x3f92808c5090866 0x41ae4828fe589fe 0x235283bc4b509f1 0x1bfc490506ba0d6)))) (q (q (q (w 0x311a835d06b20f3 0x4f45a1508f97ba 0x18b45df85d3028e 0x248a848c547002e) (w 0x169c83584ff211e 0x41ae46a8ecf120a 0x1c147f28f7f17e1 0x41ac46a89050e06)) (q (w 0x3dfe42f8aa297e3 0x14e25f8cbf11235 0x214c3f187ed0896 0xa8c2c18ffb1392) (w 0x169c46a89210d7a 0x3f9638186ff120a 0x2a0a7fdc2a3172d 0xa8c2628ffb2122))) (q (q (w 0x21e27fdc8d51fca 0x41ae49084f10f26 0x13c4839834f16a1 0x169c83590911242) (w 0x3f9415184c5120a 0x246c7fd870511aa 0x21e25a8cecf17e2 0x247a52dc8e714b6)) (q (w 0xc147414b5196a2 0x2ffe2c18bfe97e3 0x1cf4438884d1b51 0x31da6d4c4ff153e) (w 0x21b43bd8c7782b2 0x151c6d488b9206a 0x31d427f8bff13fa 0x21342178d3e98eb))))))) (q (q (q (q (q (q (w 0x31d427f873d1606 0x13fc5ff4b039242 0x13fc65e877a97ff 0xa3c5ff4c758b06) (w 0x2ffe00f85a71606 0x2c0c5ff828f1165 0x1eaa581c01f0b4e 0x23045ffca971542)) (q (w 0x1bfc5814cbd90f2 0x42447b089229607 0x24145818a831a7f 0x2062541cb51003e) (w 0x2a0c5a889051606 0x21843f68c5a9507 0x22948488b969b53 0x22d445183951452))) (q (q (w 0x2c0c00f828f09fe 0x3d8614784c49d9f 0x24145418b031d9e 0x2a0e48d88d516a2) (w 0x14e4714803d1959 0x1fb44048733187a 0x1b7442988570fc6 0x179c35e83490b06)) (q (w 0x2c0c12580389607 0x2c0e482892111ce 0x176401e849f0009 0x347c399902d187a) (w 0x215c3f187ed1012 0xd242c186dd10a6 0x2c0a714c5e70bca 0x7c2e585c90b4e)))) (q (q (q (w 0x34fc40c4b038dfe 0x2f1c51488f7051e 0x2d4458188ab1246 0x235454186bd003e) (w 0x2964491401f9236 0x235438287031242 0x2d4400f891b1156 0x1b845e0401f923e)) (q (w 0x29a40cc55f131a 0x56416f87ab0eb6 0x7d412f81c8814f 0x214c5d9475b83f2) (w 0x14dc0468d390e22 0x29662da85b10b06 0x2972541c08f1f6d 0x22f44878a2d145e))) (q (q (w 0x323a517c8e3121a 0x2af452e4b03842e 0x246c47385b3133e 0x2d4649189050b06) (w 0x323c5e3c33d0ca1 0x1a644b0856f042e 0x34e62e48d17091a 0x854711848f0ca9)) (q (w 0x123c7514d3f8d36 0x381e3168e069d9f 0x3b3c4c14fb78a8e 0x1d127f2c0330b96) (w 0xa747f24ffb9d7e 0x34fe14f8d3ea0d7 0x423e83590738072 0x3fec4294d399a72))))) (q (q (q (q (w 0x13fc69c8b871a5e 0x7c48288e709e2 0x41ac01c4d398d82 0x34e669c89209ff7) (w 0x22ac69c8b511241 0x336c30a882696a3 0x2d42413c67509ea 0xb5456b4b518dfe)) (q (w 0xf5c35c4cdb8736 0x20ac40285df0dea 0x5542ed43d790c2 0x230269cc58502ab) (w 0x10cc66d9093852e 0x1e6c3f68539086a 0x424a66dc4ff1236 0x267c66d88611c5e))) (q (q (w 0x248c48d88e70b66 0x2d44360801f120a 0x19b46974b519156 0x198c27985870d66) (w 0x16242c38d4699b7 0x42562c080049c5f 0x299c00a818b03b5 0x10cc787418b8e5a)) (q (w 0x27bc043909483b7 0x351c35c472d94c6 0x9dc1ef4a6389ea 0x345c7fd4f0f872e) (w 0x158c1a050959a7e 0x186c4088a94a12f 0x9fc5a248118c2e 0x426641388e0968b)))) (q (q (q (w 0x426e47f8827125d 0x26aa408c6751021 0x2d424d5c671191e 0x2d46360801f0522) (w 0x427647881591105 0x427e3608291003d 0x248c44986171549 0x185c2554aa59236)) (q (w 0x239c4498921123a 0x12342b644ab9236 0x2a045f188aaa143 0x246c2d985830cfa) (w 0x1c1448289211246 0x2d465a8870316a2 0x2a06491899f1501 0x427c5a850a3939e))) (q (q (w 0x427e01086dc96a3 0x109a84bd0971ee1 0x98c0fb50a58972 0x177c5078b38a14f) (w 0x2ce616a82c2941f 0x42a637384bd1311 0x42ae16a82dd1109 0x159c273859709f9)) (q (w 0x56427a8a0ea15b 0x239c48e887911ee 0xadc60585de941f 0x15bc70285689817) (w 0x42be10d83409c0b 0x29e444a862311f1 0x29e61838cbe8c47 0x238c43a82df1179)))))) (q (q (q (q (q (w 0x11c425884f8a163 0x1f1c20a50b388e6 0x33ec43650b5804a 0x40344944cfb913e) (w 0x42de5538b9aa01b 0x7da85cc1b903ed 0x405c36c50bb8392 0xa40138670a02f)) (q (w 0x12ae77d84aaa17b 0x3b3e01980351d9d 0xb5484f50bf930a 0xb140458870a183) (w 0x9140cd50c399a6 0x23047ee8892a18b 0x22e27eec8f71236 0x69c4e15031a062))) (q (q (w 0x432624184bca18f 0x432e28c806110f1 0x433630484e30c15 0x181a867c2971af5) (w 0x32868c4df09b6 0x181a869c441135e 0x3a486ac60b1bc2 0x159c2b490d78816)) (q (w 0x434e314899b21a6 0x2ef2566c9651599 0x436648289230b66 0x248c2d98be320a1) (w 0x414286dc8ab120a 0x436c4605051944e 0x182433990db91ce 0x2d443148ea30376)))) (q (q (q (w 0x181c4d386a6a1bb 0x437e4c6840b0ac6 0xa440068acd21ba 0x166414b829d053e) (w 0x2d4431490d30ae2 0x15a486b8984a1a7 0x2b6443c50d78ace 0x2b6649185b31182)) (q (w 0x248c46085b320a1 0x2d4431490d6a0a3 0x25941089096a1bb 0x165c4c4898d0b32) (w 0x182c0dd8ea2a12f 0x425c4c2843b21be 0x434c5a8862921ba 0x239c27f8ad8a1a7))) (q (q (w 0x19dc4914ad9920a 0x32456c50dd923a 0x39474e86cf0106 0x15a486b82910d9a) (w 0x744cd8b51052e 0x189c86b4083a1a6 0x436a041cb510106 0xa5c148857121ba)) (q (w 0x33da041c083212e 0x10ec8344ad98d4e 0x181c13686a6a1a7 0x20c38450d78c16) (w 0x42fe85f8cd68107 0x2482517ca2f114d 0x388a86dc9230f12 0x159a86fc99b1b1a))))) (q (q (q (q (w 0x261401b80350472 0x425c58150e18106 0x8e485650e396de 0xa7c4c2908d087e) (w 0xd42cb8427053a 0x438c86d8b51006e 0x42b60418b5121c2 0x1092871d0e321b5)) (q (w 0x24142d988ab17c6 0x1e2c0458cee884b 0x23c446588831526 0x108c2078425121e) (w 0x3a7414f82911686 0x59414b89af0ade 0x434421e8599219e 0x42b431390cd033a))) (q (q (w 0x2d440418037006a 0x108a677d0e10ae2 0x294471f44239bd6 0xa7c211800b135e) (w 0x293426c90e119de 0x2d448568627087a 0x20e0418037006a 0x436a211cdd111f5)) (q (w 0x20c86f89af8e0a 0x1c1458190be94a3 0x33be5288b510106 0x33be67789af0105) (w 0x33ba4acc43f12b1 0x20c3828a5121c6 0x2dd41a0408396a2 0x3a465190d494a3)))) (q (q (q (w 0x2672651c5670ad2 0x1fb486c499d8136 0x2b3420590d699df 0x328c19d85990ade) (w 0x2b3400650ad801a 0x9bc135860e959b 0x2b34006840b15b2 0xcec2b4856f0b32)) (q (w 0x2b3614f90ad052e 0x2b32137c26f0d4d 0x2b360418b51053a 0x435450689ad0c11) (w 0x15bc2478982935b 0x3634581897295b3 0x2b64075833d001a 0x2b3486d8acd0106))) (q (q (w 0x42043de433d853a 0xa7c696800c8f7b 0x1032041c083067a 0x136c544433d887e) (w 0xa74041497389be 0x123434a89b08107 0x2a2618d88329363 0x2b362b884251245)) (q (w 0x15a256cd05111cd 0x1ef44cd4b7596ea 0x123c42847bd81d6 0x296c4824d2d801a) (w 0x420614b81c4a0a3 0x22d4465882f1105 0x23044178878a15b 0x433a86fc8ab217f))))))))) (q (q (q (q (q (q (q (q (w 0x138427286070c52 0x20c5a88037203a 0x9941348608a19f 0x98c12f860884d3) (w 0x248412c8754a1c3 0x27a44c28efb0816 0xa5c491903710be 0x433c04185a70072)) (q (w 0x20c5a890d70ba2 0x1bb475e4259a19e 0x214c42687e3139e 0x2f644594ebd9ee6) (w 0x28bc21390911d7a 0x1d542078571096e 0x41a42d3848f1046 0x13fc56c4bd996a2))) (q (q (w 0x15c45178bd90852 0x19cc14b848f0eaa 0x123c3aa8b030c9a 0xa44041829f001a) (w 0x433c04185d304b2 0x28be75b808284b3 0x85456ccea50ca9 0x17fc4114bd98d2e)) (q (w 0x1d54581864d00e2 0xe414f800d091e 0x433c12c8a2f17b2 0x2e5212cc29d16a2) (w 0x174c0414a2f8972 0x3fb460189009d4b 0x102c3aa8571084a 0x169c86b84290876)))) (q (q (q (w 0x2d4414f800d0522 0xa5c04190cf1d4a 0x27de84b89f6884b 0x33dc2058acd0ea9) (w 0x344fb86a7084a 0x3a9401980e90292 0x433c0418291052e 0xa745a88259053e)) (q (w 0x1384272860684b3 0x27de8208538884b 0x2b36477839b1191 0x25f23a0c7411239) (w 0x962601c5650906 0x2f6401c49af935e 0x420480e4ea5884a 0x2f6401c8bd90c52))) (q (q (w 0x2d4404189af1d4a 0x3a944d880389d4b 0x26c64d78b5117b2 0x2f663768f3b10c1) (w 0x22d44658cbb1105 0xa5c544890517b2 0x169c21d840d081e 0x193433985710522)) (q (w 0x1c143aa8217191e 0x20c4d88b5104b2 0x21825ecc9af091e 0x248c752c6ed19de) (w 0x2b0656086ec9d6f 0x2f6614e8bd91305 0x123c2068a7b0ea9 0x2f644d7829d1306))))) (q (q (q (q (w 0x19cc75b4a7b9362 0x1d5410b8c8f0c9a 0x29ec21484410816 0x1c1401a85a717b2) (w 0x20c4d88259135e 0x9663cd8b388107 0x26be34e843f0c0d 0x26bc4d68e1f0071)) (q (w 0x152c57c49b1801a 0x2d2c0b280c494f7 0x1b440614af981ca 0x226c0c988fe9673) (w 0x3c141ed419391de 0x3ade1e08e1e97b3 0x344ac86ff1bd5 0x3adc01c808316a2))) (q (q (w 0xa7414f8b510106 0x3421d86069d7b 0x2d4401c8f3b8d3e 0x42060418ebd0b92) (w 0x2d2c57c8cb11671 0x29442b64b3981ca 0x294459c8a7a94a3 0x9a414881bb003a)) (q (w 0x34303840b0c12 0x2d4401c869f0782 0x3af4840809d0b92 0x294604186ff0106) (w 0x294253dc3151065 0x22aa528c29d053e 0x2d5c429873520a2 0x3bac490891d1e12)))) (q (q (q (w 0x1bfc36686cf0522 0x742e480391a7e 0x2d4452886270c52 0x29460418ebd013a) (w 0xe4220869f1769 0xa7c5284b398016 0x2d2e381808294a3 0x29465a5829714a1)) (q (w 0x15a45ba8217215d 0xf0c2e580330522 0x3a5437f829d01d2 0x29442e583c30e06) (w 0x1222528cb510106 0x4462b785670222 0x238a5a5c6970ca9 0x123c6fd4b75a062))) (q (q (w 0x2d4451780709d7b 0x434420590d4945f 0x414622090d4a063 0x13aa4a8c69512a1) (w 0x43442b750818d2e 0x1e8430e5091884a 0x10bc0d382e30116 0x10bc35e8a728c3b)) (q (w 0x19ac038461d8c3a 0x29ce84c88e88f43 0x14ba3e9c7d31159 0xd6415348999132) (w 0x37d469788e6a133 0x2352857c7b910a6 0x433e43c88c1014e 0x280e1618a031ce5)))))) (q (q (q (q (q (w 0x1952539ca7311d5 0x34bc4504e738f66 0x1a945fb5067a0ce 0x36246fa4bf79bfa) (w 0x214c42c87350e52 0x372c4514d89a0ce 0x22026c4cd89119a 0x237447788c9014e)) (q (w 0x1e444594d899b12 0x237447788c91102 0x342e6858df48f23 0x1cd439490991be9) (w 0x177a6fec85310b2 0x1f946f950679592 0x27f62a089fca133 0x438e43c8df31181))) (q (q (w 0x2374464838f0f21 0x23ac32c8a72a1cb 0x21e484c88c094e7 0x1d4c3fe50e791aa) (w 0x1a34265858f00d2 0xa8c28588090bb6 0x1e445ff80a70f3e 0x22041c781590f56)) (q (w 0x154487388dd1192 0x1bfc38188e70a1e 0x209c46240698b4e 0x1c436a47539ed2) (w 0x1e7e2a28315128e 0x19c7018c450e95 0x214c01f80f90f36 0x364423482d519f2)))) (q (q (q (w 0x3bec335879f0fa6 0xd2404f850f0aa2 0xc547bd879e928f 0x1e7e2a28d7500f2) (w 0x235c46c8827119d 0x23664608efb128e 0x11a406788410ad9 0x20dc4608de5106e)) (q (w 0x236646c88d50a8a 0x151446c8e070d49 0x83414182708d4b 0x149c3d98f9291b3) (w 0x238427a89c90ae2 0x1a944734947919a 0x1c0c37b80691242 0x378485340698dfe))) (q (q (w 0x439c47346a58072 0x41626bac703188b 0x24826c8cdf91c96 0x2fda6bac6ff1aea) (w 0xc7438186ff0f3e 0x1a400985450daa 0x2fde14880699aea 0x280a6bac5c9211d)) (q (w 0x1d4c45d4e03871a 0x302c5648bb88ea7 0x19cc6748a029817 0x209c4b3808b1816) (w 0x302e0ac8615085e 0x21f2674c6751659 0x185427a8ce91816 0x1e2c3e988f706b2))))) (q (q (q (q (w 0x3bec75f875317ee 0x16d47174bf78dfe 0x31cc2ef85e114fa 0x302e27a88031052) (w 0x345a5fbcbf71235 0x22c84788ab1c06 0x23043c5887902b2 0x2fde0348bf70522)) (q (w 0x15c402a80211a5d 0x1b5403885270a5a 0x3bec2a284ab063a 0x1d4c16a83590cd6) (w 0x1d4e48d879f0fa6 0x391a639c0351fc9 0x4122674c1650226 0xe4701c5c90d32))) (q (q (w 0x31ce14e8c731a7e 0x1a45fb87030ea6 0x31cc53947538dfe 0x1d4e03487030ea6) (w 0x230448e88111125 0x204677d89fd1236 0xb142848c9312ad 0x1e6c3f68745195a)) (q (w 0x214c02b82550732 0x33e40b586411406 0x19d40ac808b16ae 0x21e478488ab001a) (w 0x3bec75f88c1123a 0x1c436a82d31236 0x15044088e850836 0x12aa02bc29f0cd6)))) (q (q (q (w 0x1e7c70384ab9e12 0x1c0c639854100ae 0x239c3a980690dfe 0x101c7be40578e06) (w 0x34bc16a802080d3 0xd64860402186b2 0x24a477d909a8ea7 0x1bfc02b89209023)) (q (w 0x2e4a501c28f00af 0xe40dc82d10536 0x2fde2e485cb0df6 0x14c1d98eb501d9) (w 0xece2b3856f0b2a 0x23ec15b86151815 0x215441089e9173e 0xecc23b891b12ba))) (q (q (w 0x12ac1838bf71df6 0x1bfc5398a030fa6 0x15c14b80570e06 0x111414c8d6c856f) (w 0x4a1d9c5c90abe 0x1b41d987d3852e 0x1b5403885270a5a 0x19ac15b85450612)) (q (w 0x425215bc0570dfe 0x236472543b3877e 0x20dc01c8f930372 0x17242e586fb0dee) (w 0xc2436a86330026 0xefe02b83b30a8a 0x18ce3198bf70025 0x3c0c0138e8904ad))))))) (q (q (q (q (q (q (w 0x23ee02b83b3077e 0x29ce7be851f1b19 0x1b54539828f11f5 0x18ce1d983bf0c66) (w 0x18cc15b48fb80ae 0x208c3ff463380ae 0x29cc5bd87fe94e7 0x18cc2e486f7088a)) (q (w 0xadc02b82990dfe 0x29ce14d8e848c67 0x34540c64c0b80ae 0x3e6c3c086570ee2) (w 0xe440fd816f18b2 0xa9c46a8f171f3e 0x214c42687350f46 0x88431b83590dba))) (q (q (w 0x15c406788ab11ce 0x36342b78ebd0ce6 0x3df43d9800916f6 0xecc3818d911816) (w 0x188c36882d3077e 0x1bfc02b82fd060e 0x1e066e588d48ee3 0x1bdc41b88411f25)) (q (w 0xecc31986d10ee2 0x204415bc057056e 0xd1445946338dfe 0x1854477828f0326) (w 0x23ea3b8c92911fe 0xefc3b8830717ee 0x24a421780570e06 0x18cc63988dd11fe)))) (q (q (q (w 0x12aa15bc2b70dfe 0x3a121dfce5d0f3e 0xa6c15b85411406 0x24823b8c0570c67) (w 0x1b540388771077e 0x15c15b85410e06 0x24821dfc6ff0cd6 0x1c0c1df82fd0956)) (q (w 0x15c15b8e5d0dfe 0x12ae4208526877f 0x1194006806d0199 0x1ffa232c4ab0836) (w 0x33a42328a730836 0x1b543e985cb0dee 0xa3c14c85410e06 0x119602b82b7077e))) (q (q (w 0x15c23283090c65 0x18ce64a90b28957 0x288c1ee815910dd 0x213442c87a30e52) (w 0x22ac47383590dba 0x24842e4856f019e 0x345c2468571071a 0x397c255863312c6)) (q (w 0x119416983090d9e 0x15041df83b3051e 0x15c37f8703056e 0x180473b803880af) (w 0x3215bcda10d3a 0x37ec01c823912e6 0x368415b86fd078e 0xefe555888c8767))))) (q (q (q (q (w 0x2292232c2e90f01 0xefc23284ab9556 0x11944a388a288cb 0x248479f88571012) (w 0x1b414b83b30b4e 0x149c296857100aa 0x1bfc77d866b00e2 0x15143cf8cff0daa)) (q (w 0x3a12232c0570e06 0x39b23b8c29b051e 0x293c7eb4781837a 0x1ffe10f8f0c8fa7) (w 0xa3414783851e06 0x1b3437f866b0f02 0x15c14c87031b42 0x1bdc70480389023))) (q (q (w 0x20442e485cb0d9a 0x119414b801b0ee2 0x94c3d0446580ae 0x3c4c86a47718daa) (w 0x1d544b086cd1023 0x14943b888fb8a3e 0x15c14b84650f66 0xc243688a7288cb)) (q (w 0x1b3c30542fd85fa 0x73a3b8c0690592 0x172478989930d3e 0x119402b82fd0ee2) (w 0x1bfc5bd905a85fb 0x34247823b1c96 0xbf4349829b052e 0x2bfa17ec0570532)))) (q (q (q (w 0x34bc7a5446599d2 0x1dc63e9882913d2 0x1bf4339892111ce 0x742b884650f8a) (w 0x33fc82985271df6 0x15c38185450f3e 0x3a44ce446585fa 0x25ce4d883c3128f)) (q (w 0x25cc4d785951945 0x39b40db829f001a 0x15c75b87030c52 0x1a744a3803892e7) (w 0x6647b38eb70dfa 0x251e37f866b004e 0x172c00e8cb115fd 0x15142328cff16fe))) (q (q (w 0x119617e80570e06 0x1c0c781829f128d 0xa4402b829d05fa 0xbf4232801b12e6) (w 0xe40dd8e24928f 0xa4474249738dee 0x202459f499d853e 0x1b7c501c8571363)) (q (w 0x392c12483430326 0x19ac77d8a4f0ae2 0x64c448852e8327 0x181c13490e10852) (w 0x3437f86cd2062 0x169c38189930d3e 0x15c14e81990b96 0x172c4b98291053e)))))) (q (q (q (q (q (w 0x251c4ce80570b92 0x3724467419388ca 0xefc13f8a7d1176 0x216441688090e52) (w 0x6661e7885510ae 0x66442b86d311c1 0x29da0ccc921079e 0x110430343bf8d3a)) (q (w 0x1f6e3f287da8da7 0x21544168a951125 0x239a3f2ca4f079e 0x251e02a8891a19e) (w 0x102c67b49738a5e 0x504702856f0016 0x181a4cec0330dfa 0x38142b78a738816))) (q (q (w 0x233a5fbc6fd0282 0x302e45d88731be6 0x1784649c15910f1 0x1ca44738c0b09ea) (w 0xf3c42b88591012 0x302c2b889729817 0x1c0c23286ff1242 0x1e820c9c19305fa)) (q (w 0x2352232c6d50dfe 0x11923d0c8c108d2 0x64c02b87b311f6 0x1196158831e8327) (w 0x23ee189829f1d09 0x1196296870308ca 0x1cd440482a90955 0x2482255c85310ae)))) (q (q (q (w 0xd041a184ab0dbe 0x1b3c37d803904d2 0x169c0c982d300ae 0x15c477d85cb0b92) (w 0x154232879f0ac2 0x1b4482985270a5a 0x64a232c19305fa 0xa4418f44ab8da2)) (q (w 0x1c0c0c982fd11f6 0x27943b846df8956 0x714367892111ce 0x15c436f879f063a) (w 0x12ac82985271df6 0xbf438184651d6e 0x119602b829d0326 0x66677d8a4f0331))) (q (q (w 0x110436fc1bb0c19 0x3a1437b80090072 0x172c0cc86290626 0x15c38185a70b92) (w 0x414c232819305fa 0x66625585270ae2 0x3a1415280091c09 0x1c0c0cc83bf0562)) (q (w 0x11940c982fd00ae 0x2ce20ccc4ab0a5a 0x92414680370066 0xe14150818302fa) (w 0x6643cf831d00da 0x149c296866b1c96 0x15c38184ab20a6 0x666232819305fa))))) (q (q (q (q (w 0x11962e485cb1021 0x64c0cc86cf00ae 0x20464d78ea28957 0x1b3c2558eb71efa) (w 0x6643d9819300ae 0x41a418982a091f7 0x1a47be80090016 0xbf402b86cf0956)) (q (w 0x1a647d81990326 0x64e2e485cb20a1 0x14bc7cb804d064d 0x17242e588411672) (w 0x1a463980570d26 0x3bb41358cf68333 0x3d1c22082ff0c0e 0xc9e3498e95077e))) (q (q (w 0xe4789903f1ce5 0xc9c2e485cb0332 0xbf4034869318e6 0x37da034c0570e06) (w 0x326c2498e050052 0xbf614f8f3a8333 0x189c2e485cb0072 0xc9e02b829d00d2)) (q (w 0x3427c843b08d5 0x12ae38c85270b22 0x1a7452647198f7a 0xc9c75b8719006a) (w 0x15c313829d18e6 0x3622193c0690a82 0x11d46b38e5f017a 0x15c42c8805509f2)))) (q (q (q (w 0xb4c2a085270a5a 0x6ec69e831e8e33 0x182414a805108b2 0x189c41a803921aa) (w 0x22140ac876c863f 0x324c1f0476d90d2 0x23541a4876d04fe 0x248479f88590e52)) (q (w 0x397450c830911ce 0x33a42d382d3063e 0x1c64292852b0ae2 0x150431388351df6) (w 0x340c08608863f 0x1bdc38c841b063e 0x20d438185c90b96 0x189c37f8efb064e))) (q (q (w 0x21ba18fc06900ae 0xd641f081591096 0x21643948df51a16 0x9cc47390e51e7e) (w 0xe1422c8249018a 0x60409b82930c16 0x37ec0c1829902fa 0x1dbc33582d30956)) (q (w 0x15c420d8e050332 0x1c64292852b1c96 0x150431388351df6 0x1ca483188cc8307) (w 0x61442c87351bfa 0x1e441308f3f215e 0xe343358efb070a 0x23541a4832c8edb)))))))) (q (q (q (q (q (q (w 0x1e8e1e7884d0f46 0x226c46e87db1101 0x27f447387a31192 0x183422c80c50eda) (w 0x368470f838d141a 0x39c01c8ce90d3e 0x33c2b88e4b0306 0x149470281990a56)) (q (w 0xb4c38187190836 0x1bfc77d8327106a 0x1a402b85410c4e 0xb2c37e4183863e) (w 0x60c34e83bf1c9a 0x20d43138703063e 0x60e193805700d2 0x4ec0628c450f21))) (q (q (w 0x210474a838d141a 0x144296852b08b2 0x604006804d052a 0x182421d843d0592) (w 0xc9c0c186930c0e 0x189c37f88350e06 0x15e034854100ae 0x1a648f8ab111ed)) (q (w 0x247c47b8e931125 0x6ec32b88e7018b 0x3481886092152 0x1b45d386f70072) (w 0x172c14e80570a5e 0x153c38685930b92 0x164c297418380ae 0xb2602b870c8333)))) (q (q (q (w 0x60e164818320a5 0x15844be820b1325 0xb2e1d88e4b0b22 0x43842b68fd507e5) (w 0x1b44c9800d2062 0x149c2a780c10176 0xa7402b85cb0a5e 0x60e0c182cb0762)) (q (w 0x3a12165c15f15e1 0x41a418fc2cb0a9e 0x38142b782350816 0xda401c80e912fa) (w 0x1ef475b8e4b0b22 0x60c02b8b010d3a 0x26a42b443278762 0x2c0434e8eb7064e))) (q (q (w 0xa440c180570592 0x3a486880388593 0xb242c985690ace 0x60e14b81831d6e) (w 0x1ecc40842c988ca 0x60c1648eb71efa 0x15841058ea08307 0xb2672585910b26)) (q (w 0xdac14390150059 0xc9e335870d097a 0x247c49f8c8511ed 0xcfc32b827104e6) (w 0xc9c38090a9052e 0x3e54205856d01ca 0x18d40dd869f174e 0xf0416482670306))))) (q (q (q (q (w 0x362c293432780ae 0x34075889908cb 0x2ce41e082c9064e 0x264c02b85cb0b92) (w 0xb2478d89f08593 0x17240c180570c6a 0xdac144831e8593 0x37e42c982910e1a)) (q (w 0x120c1e180e90ad2 0x244ac8ea30072 0x26141648eb700ae 0xc7e0c180570c6a) (w 0x1c43d98a8b0cd5 0x60e1648183063e 0x15b4301833f04e1 0x256401c42c9881a))) (q (q (w 0x60e6398182863f 0x101c2058f970331 0x15c81d8327a00e 0x79438644bd8306) (w 0x237478b88ee83cb 0x257474588cc8e33 0x1c664f487a50e32 0x1b2c3b6cf2b1265)) (q (w 0x22ac42e8719107a 0x7941c683b91616 0x34d4013810b043a 0x242b680cf01da) (w 0x1c4220840b04ce 0x18d477d866b1f2a 0x18442e485cb1672 0x60c25e80570d3e)))) (q (q (q (w 0x87625786e683cb 0x17242e581e50071 0x1b6455888fe83cb 0x12f6361883d13d2) (w 0x12f447e87e71265 0x15c42c984bd9df6 0x169c30881e50e33 0x101c82d41e580ae)) (q (w 0x60c0c990d52062 0x1e460f285cb0b92 0x238445d88311119 0x1ef634f84ea8f47) (w 0x164c25e8a4f1326 0x169c0f287910ae2 0xb9446041e580ae 0xadc58384928f23))) (q (q (w 0x3b6401a86fd0056 0x41fc2a7804b0182 0x414c0cc87011e7a 0x1ecc13385690306) (w 0xade02b81e50ace 0x210c4168a7f11ed 0x13d41a78b2c8fb7 0x23f449988db1162)) (q (w 0x204677d87db0d86 0x19cc425d07f0df9 0x60c13382b71022 0x159c3d980570c22) (w 0xee438642b783ca 0x2caa44cce1f110b 0x24bc2da84f50cf6 0x27a441686d911fe)))))) (q (q (q (q (q (w 0x3bec41e88430fb6 0xf5401c84bf1d9a 0x72c37e870d0776 0x12f472582210c6a) (w 0x164c44c86110ae2 0x12f602b81e5056e 0x20b436c8a7f11fd 0x1b0c41e884313d2)) (q (w 0x12f433987db923e 0xadc2b885931df6 0x23ba15bc61100ae 0x1f4a25ec89b152a) (w 0x247a47dc843105a 0x23ee52788fb1da2 0xd0c48f8bc91345 0x23ec32b88ab0dce))) (q (q (w 0x102c1508949149e 0xac24986730016 0x154025803517ee 0x1c040cc82071db2) (w 0x159c3d9856900ae 0x5f40c081f491f7 0x3044da80bf0542 0x39c2978527054a)) (q (w 0x212c34e870d0072 0x99c47d88990ad2 0xadc02b85670f66 0x2044527818303ca) (w 0x23ec83f86fd0ce6 0x60c2b387b304ce 0x212e02b82b703ca 0x280447dcf1f0d8d)))) (q (q (q (w 0x26a679f897390a6 0x33c14a876d1242 0xe4868856f1bf6 0x22643868ee70776) (w 0x1db637e838d00ae 0x26b24f2c03517ed 0x1db24f8c6fd077e 0x15c415b81e50306)) (q (w 0x23da0f2c84b0b26 0x247c3ed82b78c3e 0x3cfa3b6c0571df6 0x19cc3b647db93d6) (w 0x212c2c9857103ca 0x1db617c86c683cb 0x34b2425d03b21a9 0xc9c004848f1476))) (q (q (w 0x60c02b884b0882 0x79434988411326 0xc9e2e485cb1672 0x226451dcb0d0e19) (w 0x15c7258593191a 0x41fc545c6931d2a 0x3a547a38f7d1d2a 0x60e0f28183064e)) (q (w 0x79649087db0d85 0x23ec41e89e91df1 0x39c70243279242 0x120c4d3802c8fb7) (w 0x1dc4c9840d0aca 0x414c14f854f1c46 0x172422280570332 0x420c01648fb8306))))) (q (q (q (q (w 0x1594241897d0416 0x17242228985081a 0x15c47d870d0306 0x25dc48e420b9326) (w 0x1b0c42188171236 0x24b4413892691f7 0x67447d8af191fa 0x195c337824104e2)) (q (w 0x261c19f8993083a 0x15c0c1893b1c46 0x3a640728c2b1b02 0x205c764420b8416) (w 0x3bec57886c31086 0x60c49d820b04e3 0x1c644c886f700ae 0x15c0c1893b0b4e))) (q (q (w 0xd1417687208417 0x210c40b8eef1e32 0x24ec48f86c312d6 0x15c38088fb84ce) (w 0x3cd24c8c20b0306 0x210c4f488171eda 0x247c361896b107a 0x24ec13389911df6)) (q (w 0x264610580570306 0x14c69a906d1739 0x2bc449d827095e3 0x60c02b89911d32) (w 0x24ec38c820b0b96 0x82e2d3818300ae 0xaea138cbe112d1 0x54c6a3471980f2)))) (q (q (w 0x1a9414b8fdc92d3 0x1b0c42188170dfa 0xdc75f862f1276 0x30405f83c10066) (w 0x434025829100fa 0x15c0cc905320ca 0x1dbc01985690306 0x1c3401b820b0ace)) (w 0x6a580ae 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2804229396314603143186),(8,92367500042293),(9,1049465171914481850),(15,1035948325047058552),(16,37782916774043986510127124),(18,224855228514332),(24,222656339492894),(32,864774695164502069),(36,106663500767381),(39,65288857276735698156839048),(43,140204444442837),(44,12765570287405265018909),(46,1878117601235132469),(47,1035926878865449012),(52,136352864387164),(56,129758010237125),(63,116558635663509),(65,1144051209248342203),(76,9298276034514290409540),(81,8560262138234816569415),(83,292766415063293972),(84,131407411994782),(98,1117002670025834561),(104,27505866598602031528951835),(113,1053968770869960808),(128,7139717693908360624947816386887710),(130,186922681475101),(132,102770500966292360578662429),(136,8191340770858446119098),(147,210015244001311),(149,6369374840931826283947951225266194),(150,188029843783765),(152,14094708658021329199135),(154,125731753507048062728749078),(156,9187437915495692705928),(168,2988579729715277037593),(170,1585318752055173145),(189,102266259726501),(193,1148544913271070920),(197,528167417006699324610930960604385333444632),(201,77077581330136935287029954),(204,1139531116543770772),(208,49186790657699912006230327920691535896),(210,31132717844412317951049746),(213,1612345848115879971),(217,58337459986447837324140680),(224,8781695141206379913362),(227,69520245219352135603650710),(231,1071983718196240559),(232,13577299091390087168077),(233,1342132618984276011),(234,1139539913106489500),(236,1139540462862434497),(237,1612349146718330947),(242,76170960549716628935082076),(255,990909029164490907),(259,76472749431399451878441118),(261,9408893442514921103560),(267,138553297895597),(268,8707921659766498492578),(270,1139531665762771132),(275,869295345141883030),(276,11363460092572981403693),(278,1657385142991847469),(284,986399931912011934),(285,130857655943341),(294,29231214808626033813761762493379106538569716686866),(295,11806208974138999431207),(296,210015244132399),(297,1139531116745236628),(299,1589431),(300,15532451278127773425686),(304,8707723493685574607012),(307,9150575969589370847413),(308,127558852403371),(311,1144045712696787135),(312,4464607518978239873094),(314,911157118359044403102577049628),(316,6491103965106261146749767719919624),(317,13577299093040092782665),(322,71335294196275858717909156),(338,98966449619093),(347,13422764137),(356,2654105860177035519171742730059061154838610095),(357,58337681405927365620785305),(358,1711436584051974189),(375,819738698890780713),(380,864791194214801465),(382,77077581330124838511435938),(383,1148547113099509926),(399,8523382158137434161310),(403,9297996782747943641196),(414,1040445326933655747),(422,11437553315291949621273),(426,1387144422915153961),(429,13909408017268712341533),(432,32946217245302501107204124),(437,112163139592379),(446,1139541013624791229),(450,1135012671898730676),(451,14228742341),(452,1135019818925662394),(469,23576414949485369715179550),(473,42373868739077245901363603661403660434),(478,111613651992722),(479,77077544396107593316516022),(485,1144019871287689398),(486,15906717853),(487,1711473424000327772),(488,9372022455321329320094),(491,126941897027983925494546497),(507,1076488967493869762),(512,188022797148227),(520,56494056013015842981386567069385064466),(523,3099395315892465532956),(529,1720503713938792520),(530,127558852796623),(549,102762347536947974739910709),(559,210023767457886),(562,74961518342876125981745299),(564,4612172442925231693850),(572,27203708975719462916685852),(580,8191340770857976283292),(589,193520355319837),(591,186922681638989),(597,4706091022541995960763539352993938),(606,911200038324982001182731763816),(610,139650057699387),(613,1585318750243233813),(614,188021991923734),(616,188023938105423),(617,1712331),(618,8560262139884420497544),(629,1071984270166581417),(631,1585335794620014665),(632,14228103261),(641,188022797180995),(642,63477776521375401448882715400312422424),(646,229254751805507),(649,68726725296213),(654,8670969634721742733471),(658,8634062631925674623125),(665,19647332235249081842532390),(666,13909390023763339698217),(719,138553297944788),(720,66498779297111294199693458),(733,188023401308239),(737,1697926886896394299),(738,27717001295),(742,17047478490),(744,17047478447),(746,37783396402900702310400056),(750,1932095923363119136),(758,14905446649199556313122),(760,945824577873379282781309820984),(781,1612347497383387177),(782,12618036857314818203673),(785,126457260343401),(786,382841706414252057),(793,70126184012813181226885256),(796,1657385142991822917),(798,118487717330021039580348494),(799,933477520268027237392915955786),(800,4612181473216847904810),(815,114852638899395477320933406),(816,3416427),(821,16913375466),(822,3121521),(835,115461049885357062149365854),(836,1711436583582261301),(837,103366958052220979418218514),(838,193520355352608),(839,20106297634198736015212106583418060828),(848,1396185707835744281),(849,69822948220969),(850,5172593871368562228160775939547257),(854,7140254959885410534031967268339736),(855,792358097817801353149326803000),(856,13020618898),(863,57495804275338517997267879484906291226),(868,13872496535614242856985),(873,8781695141206715596994),(879,8781695141206178521257),(889,14093884489946221781051),(903,3800475159739217780754),(904,213859441066002),(905,216058464321554),(906,22971951976621062603735068),(907,218257487577106),(908,7859159753297432445081),(909,222655534088210),(910,220457182003228),(911,224855362748446),(912,66498779274552056322916405),(913,3088737),(914,3481897),(915,36573843380487764587225113),(916,3547457),(917,188572553150496),(918,841824919044353811130288906263),(920,3252489),(921,186923151433748),(922,3449141),(923,217708402933788),(924,220457316237342),(925,222656205258780),(926,27716763730),(927,213860246470686),(928,227064855650398),(929,217708537167902),(930,28253634642),(931,1657454962383061065),(932,13208364209916567371849),(934,3219733),(935,3252501),(937,4612100385330925314068),(938,120960977551519),(940,23576045938027306682605586),(941,574473698252265855907775398024),(942,3514649),(943,3186971),(944,3219739),(947,3514715),(949,99140403611493486731755574),(950,1693459025222631545),(951,128656686538949),(952,38883975834052902562658849037801455681),(956,3449129),(957,1711436584052072507),(958,3186987),(959,8117526766917053014168),(960,574474000778877679640929181832),(961,1736787),(964,128657088569469),(965,810731500172943415),(966,3416373),(967,69827109437496),(968,100063678767145),(969,4612100396326310027289),(970,92367097372725),(971,9371950413122333425866),(973,3449143),(975,1121516718034165913),(976,6863008519278859657242),(977,792342078517993579194633125947),(978,3416379),(979,3431477246562343944222),(980,208924122628317),(981,1396151622572630041),(982,174277693636636),(984,3383639),(985,13624737989),(990,1148545463831879849),(991,3383643),(993,113262651236535),(994,7969853728537095381128),(996,3187015),(997,3252551),(1001,13577704463740095545452),(1002,3481929),(1003,3514697),(1004,3187019),(1005,70730351788226114873450643),(1008,423385098579517469),(1009,3449173),(1010,4056957345926668951914468363436097),(1011,563009333358198857),(1012,3468402262107453055001),(1014,3449175),(1015,579425458999721208910606745658),(1016,3416411),(1017,27985199186),(1018,71636677060415880300822680),(1019,11806488200064876847129),(1020,614087779804545929331190759483),(1021,871538200808157821444433313815),(1023,39216972425023949205077171292744253602),(1028,3514721),(1029,1711436583984914485),(1031,11806208974138462511129),(1032,623996741834624814246196527208),(1034,3449191),(1035,3481959),(1036,77078356111402429732053167),(1037,89464347849000257130405926),(1038,208915598762076),(1039,65289410679062857581273236),(1040,3481963),(1041,1058466322244468931),(1043,59380809392201),(1046,3481969),(1047,1396149973036736537),(1048,11806208974139200823337),(1049,1121523314298650777),(1050,1121523315104096440),(1051,71032620136623418419798216),(1052,1751943139087884311),(1055,544987238132809760),(1056,8781708647608557986005),(1060,7084387493899106459752),(1061,631424381959683660748888072350),(1063,563016481123041336),(1064,1135037963753324746),(1069,3137905),(1070,1116998272918429749),(1090,1148556460089139375),(1096,864793395251576852),(1099,130857386434599),(1100,9408974521052914499759),(1132,71939757092565227463319718),(1149,5030617007165351977717865804988602),(1180,112161730027669),(1181,16644882537),(1182,864790092622274615),(1183,864791196093849657),(1184,1035944470648791124),(1185,229265087742044),(1186,25233924199),(1187,864793395251576981),(1188,1044962120432017577),(1189,206716307038264),(1190,1071986469458452675),(1191,67103537305263849730162838),(1192,9298217486070337626316),(1193,215509513912350),(1194,2877989338365145890834),(1195,31132717844420014532444178),(1196,1040451924338966723),(1197,542282119923364961535164383378),(1198,1711436585125814325),(1199,1720444884026351671),(1200,1148538865957069002),(1201,1148547112361484495),(1202,139104127639708),(1203,4058770142157375029321),(1204,2878034384807786717212),(1205,8634112164374011387962),(1206,3383607),(1207,3088695),(1208,22972025781609006702493714),(1209,209469180379257),(1210,8560226109437932273733),(1211,1612347497450889254),(1212,216059135492124),(1213,2878034374362090684444),(1214,7527140881267734954138),(1215,140203773485214),(1216,8670969634171584471212),(1217,13020651682),(1218,1589435),(1219,626468994619286449688080244892),(1220,139101912670395),(1221,1139541013624758459),(1222,139103053766828),(1223,2810197),(1225,140202699612334),(1226,23576857711881583510011934),(1227,11437445230550160171049),(1228,1396149973103861785),(1229,999920078253678739),(1230,347129391308518950275121737676984262508703),(1231,17046560871),(1232,3800380596242677555223),(1233,4464580473188065386516),(1234,140201558532283),(1235,9334908288042316177562),(1236,70729023456005323291041884),(1237,1135037412923506842),(1238,1044962120968954014),(1239,1148545463832142019),(1240,235858666700892),(1241,131404995608734),(1242,77077581330120440196440217),(1243,405366852450582597),(1244,112163139592373),(1245,9298217480572712231082),(1246,3383655),(1247,11363757331797856657444),(1248,179775386009630),(1249,4685968424769855873062),(1250,3137879),(1251,108211478896886721142210639),(1252,4612109407375264800821),(1253,208915598630972),(1254,3088753),(1255,3383679),(1256,3137913),(1257,572023680042254392),(1258,1121523315305259177),(1259,3416405),(1260,4612231000715503796277),(1261,27808430166954960969039897),(1262,25703686200),(1263,139101912703165),(1264,27918278712),(1265,4464526443738177142804),(1266,631421359755932199252561453215),(1267,210015244476478),(1268,3416445),(1269,3121529),(1270,207266331197500),(1271,1531270607113986073),(1272,5172603778516096732432629883125918),(1273,990909029500002356),(1274,227057674633295),(1275,12618527809600202784822),(1276,128106796474565),(1277,210015244378174),(1278,1121513418693976233),(1279,4464404832802799288351),(1280,3449209),(1281,209470387634268),(1282,13208413752811003330633),(1283,16980582464),(1284,26106028066),(1285,1585335794620129312),(1286,113262516822174),(1287,70729540009859990403473502),(1288,572013783833870409),(1289,25636626494),(1290,1071984270166646953),(1291,3121493),(1292,1121523865061089461),(1293,208915598319661),(1294,190221686366234),(1295,1144045712696926382),(1296,193520355319840),(1297,11585118262331840045082),(1298,481941791286378569),(1299,210562785624134),(1300,572013783028408382),(1301,1720444882952658999),(1302,210015244263479),(1303,1121524415018467525),(1304,207264250740806),(1305,4464580486933705687060),(1306,210015244214327),(1307,1396207697866981431),(1308,8191345281054673428652),(1309,9408974521051236524206),(1310,193520221249568),(1311,25703686248),(1312,70124486727690471777525896),(1313,1135035757078839388),(1314,206716306726967),(1315,70124818809618394554597512),(1316,206716306726965),(1317,1148549312122568862),(1318,8781695141206379839646),(1319,13423149161),(1320,136903896236219),(1321,1071984270166581411),(1322,70126220762173494508462216),(1323,70126220802705891154796680),(1324,20771297059782453505094022448447504407),(1325,11364059124102127386677),(1326,1711436584052072501),(1327,1540287703718445129),(1328,12544200348022960726041),(1329,7464199112387406844042631729889308),(1330,206716306628633),(1331,213310356422684),(1332,1071983718397690025),(1333,11363739320698083385380),(1334,208915598368813),(1335,1396146674501730329),(1336,11806208971939237896224),(1337,1071984270166810819),(1338,11437274092115052650518),(1339,77077802650524625250238646),(1340,1121515067961434281),(1341,1121523314298626201),(1342,1657384043480162352),(1343,1657385143260479561),(1344,25637666919),(1345,3800349064997367988247),(1346,1585318750780399641),(1347,7674750867053080543337),(1348,1121523314298724505),(1349,77077692010600827922899157),(1350,210015244607582),(1351,1121517267789979801),(1352,193520154091600),(1353,186923151433796),(1354,13577299093589848498217),(1355,1540282755110592537),(1356,3088727),(1357,1585318752055468057),(1358,544987238132883481),(1359,441404446032191513),(1360,2810167),(1361,1720444882952659003),(1362,9371999958213980504232),(1363,3137847),(1364,4685896368825085386790),(1365,193520355475529),(1366,108202919607636519910039593),(1367,11363577186163292930073),(1368,66526762467401),(1369,7969930299079226622021),(1370,932350688801276086),(1371,1711436584052023325),(1372,563001636642324512),(1373,4612231013362907709496),(1374,209465488818270),(1375,4686036005156035477596),(1376,4686036005155095937084),(1377,572017633064190025),(1378,105565599031351),(1379,210015244574814),(1380,2892119),(1381,1711436584052023349),(1382,9298023804342151118911),(1383,1697925786243924028),(1384,194071923327032),(1385,210562785706016),(1386,563016481056194633),(1387,93695551400730004187185207),(1388,1071985918628815018),(1389,572013783833788489),(1390,228706539601976),(1391,1720444884026400827),(1392,4464580490782197825604),(1393,1477237859294978116),(1394,188029843783762),(1395,1071984270166532259),(1396,207266465562718),(1397,572023680512360539),(1398,628944270603904810635848564806),(1399,25233924169),(1400,76473192171275467036541083),(1401,102265185861787),(1402,38388006945207401260163094),(1403,8707912662465063354581),(1404,298123246878974548195647881307647959548040),(1405,188574767890526),(1406,4612167954170756350020),(1407,65288783480752204265234568),(1408,9408974521053384261819),(1409,138554371711188),(1410,12080996517),(1412,9408974521053384261815),(1415,11437274092115052650534),(1416,11437445232199628939305),(1417,14130777953352280350745),(1418,923343489412317364),(1419,14351972229807048187922),(1420,139103053717676),(1421,210015244214303),(1422,210015244181535),(1423,230905831211037),(1424,544992186069491734),(1425,14094177263506634293307),(1426,14094177263506634424379),(1427,11585127268431583174682),(1428,167680758104094),(1431,1062978719441445059),(1432,119860995194963),(1433,10805797016),(1434,70124486750212318741995656),(1435,105565600006207),(1436,9408879922368914677918),(1437,1724930339832782873),(1438,193528878317600),(1439,193527469031516),(1440,208915598770267),(1441,9187383865151929393302),(1442,38387379751426738602123305),(1443,60755311598650549368701076),(1444,9150657044279408787622),(1445,1058472919582498986),(1446,1396146674501820463),(1447,188574633656412),(1448,136904634491092),(1449,3468303168071438483481),(1450,119860995530845),(1451,208915598762044),(1452,188025011920966),(1453,113263322398919),(1454,11806208975238712434729),(1455,1396176911138742319),(1456,58488567348497592729295342229042462744),(1457,1711436584051974173),(1458,208915598319645),(1459,193524851769424),(1460,25569468472),(1461,574467049787519346391219757221),(1462,9408897943914786971846),(1463,1062978720179642575),(1464,1035927981531652261),(1465,65289410679062857581273238),(1466,103370979861329241501843520),(1467,11806208975238779543577),(1468,1711466822836650043),(1469,9298230999067840258243),(1470,1062978718233239725),(1471,118761551593629),(1472,9298140916629932441796),(1473,14630756445),(1474,208915598368797),(1475,15704498285),(1476,819747501359243321),(1477,6936804533563573993620),(1478,16643858473),(1479,116561655005265),(1480,65289853509024612403929224),(1481,122605748281490),(1482,9187528014428355788997),(1483,9371900858131054755992),(1484,1720444882952609847),(1485,14094177265709348806750),(1486,1004404981955256466),(1487,1630362445917511754),(1488,14094366416893698367582),(1489,1144019870682701883),(1490,126458804101314),(1491,14966989000),(1492,111229809516710255802687512),(1493,122609439637699),(1494,8781708636061336715426),(1495,1058468521871622306),(1496,2892123),(1497,213330758180923),(1498,1071983718196175011),(1499,819747501359702073),(1500,1540282754305286169),(1501,364816861537484828),(1502,188022797279302),(1503,8560293671679284551816),(1504,9408902456310104449197),(1505,17047437407),(1506,819754099503210553),(1507,71939794188730202729177243),(1508,864790095776915513),(1509,9371810782839703584831),(1510,57491017589530227767376192838092308498),(1511,23576414872910430543740949),(1512,1785951),(1513,119860995285076),(1514,119858847801396),(1515,3763473600595984924690),(1516,96721149875535114131701816),(1517,22971951954095916701679640),(1518,25703497810),(1519,4685914399168258334775),(1520,15237506058024618016838),(1521,1724930340504117301),(1522,1270046982970499095),(1523,108211478923908868997890121),(1524,13577375652582879780905),(1525,792358093796402129085296787512),(1526,229255355883602),(1527,1044962120566325414),(1528,7010587002960048496790),(1529,572015983461122130),(1530,11437553315291949621270),(1531,5172603779120596576276983425122463),(1532,945889565199456730109268525122),(1533,3137857),(1534,4685765762786892619801),(1535,3468357216764927860761),(1536,188572553150537),(1537,552187453700159905521364066474),(1538,1541641414099589639752234892959762),(1539,210015244214319),(1540,235851553144912),(1542,1441187618913329177),(1543,2679109),(1544,13577299091388744867881),(1545,11363460092572981370921),(1546,11806461178467314008105),(1547,1585318751988457545),(1548,4686017990757257560120),(1549,229255355785283),(1550,109962438058089),(1551,13577857590525472792684),(1552,1720503715952058462),(1553,130874042257554358644932668),(1554,11363739317399145783337),(1555,216060276678700),(1556,31133492661720353645772818),(1557,128657827389637),(1558,207997502350661949616833077266),(1559,13624737991),(1560,83419239239165634297397269),(1561,207264250765382),(1562,1346600480524247074),(1563,53175367113161741689356537473779744809),(1564,756688303973269527),(1565,11806208973589243666463),(1566,188022797279254),(1567,1148548761762848927),(1568,14056842373115293614154),(1569,7139640941020871685211355779137560),(1571,14094348405790032511035),(1572,12544168821175362166803),(1573,1720568580225597519),(1574,23019331640),(1575,1315105519970877477),(1576,27203266064684668397215762),(1577,102266125508775),(1578,229253677883459),(1579,6896229738623997239905925789351954),(1580,1342130966160039973),(1581,188025011871766),(1582,544982288182976537),(1583,69825901248591),(1584,210015244181551),(1585,1531274456545533971),(1586,12765570287955625025562),(1587,155585995964444),(1588,14630772831),(1589,37782289463146641447387161),(1590,9187518980837935972488),(1591,188022796804115),(1592,1396146674501804054),(1593,1148547112294326459),(1594,563003835195859003),(1595,1715923141249212441),(1596,188022796754963),(1597,1765480880367058974),(1598,14463967798671240970270),(1599,117579473290164895983525910),(1600,13577348634283650588713),(1601,2804103279580172009500),(1603,1531270608053510173),(1604,1270064574820999191),(1605,23576414872910430543773720),(1606,1071985918628978861),(1607,138554371711148),(1608,66801121355896757796634760),(1609,10201079841),(1611,8707921669112951423148),(1612,7748821409414953153040499568238620),(1613,999919527357005975),(1614,6369414459848786694576364610297875),(1615,990912328102273181),(1616,14020939695025891532845),(1618,12544195844423333355545),(1619,72241951798120116749811859),(1620,1531273906789720089),(1621,139101912670389),(1622,3800349060048760324114),(1623,119997325042002836714872873),(1625,7084410014100092207259),(1626,120960977592474),(1627,71032915230477703850606754),(1628,193524851785820),(1629,3468402263756049391641),(1630,6715299441656187068475),(1631,1121515067961442473),(1632,9187528014427953094850),(1633,187473041522720),(1634,4685765762786825510937),(1635,463922444840378441),(1636,65289078637662383513960584),(1637,1612347497450889289),(1638,89464347867014655371427876),(1639,8818597631606459564179),(1640,1004406083547381919),(1641,11437553318590484504614),(1642,4612231004564197146677),(1643,8707921675710759395486),(1644,14094708658021329199151),(1645,4612181471566171217973),(1646,4612231013359887515701),(1647,193520221249609),(1648,12685000875),(1649,25636626511),(1650,113945317250799959968063551),(1651,11806208975238511067165),(1652,972894630386606238),(1653,66527030820920),(1654,139653682085999),(1655,231464245035078),(1656,1540282755110592543),(1657,1711436585125978189),(1658,544992735221301270),(1659,616566079247609626062098907298),(1661,55012766304948031429550134),(1662,209465085796407),(1663,1121523315305283753),(1664,534845714274290528294783828104),(1665,4464580496830115758153),(1666,1540300897052647497),(1667,1396149973103861791),(1668,1396151622304178207),(1670,544971293200916509),(1671,11806208975238511042597),(1672,1531292598890307604),(1673,1711436583985127484),(1674,37782990633099316534091817),(1676,986405429537317021),(1677,115461049714214774791553118),(1678,27985199189),(1679,186925366026308),(1680,22951976982),(1681,188025011920918),(1682,14094348402495188885598),(1683,22951977030),(1684,188023401308233),(1685,7121298996997744017558),(1688,193522570068048),(1689,139649251500085),(1690,851282594758877330),(1691,544971293200973849),(1692,1585318751585411097),(1693,58337681405931763935813792),(1695,1148547112294113455),(1696,210015244632155),(1697,130305551278274),(1698,995399983804268701),(1699,2878034384807786692636),(1700,569510453373624978173438951476),(1701,93700237206988899412795433),(1702,1053968768722395188),(1703,851279295821291666),(1704,1585318751585706013),(1705,193522570010701),(1706,11437274093764252966950),(1707,1040442028197167250),(1708,76171108353383040204259500),(1709,13020602530),(1710,1589429),(1711,15906611389),(1712,9372022478411073536182),(1713,3137883),(1714,70125372288515545213763736),(1716,1747605571018391611),(1717,38085258972482823352860702),(1719,8191340768108593004700),(1720,105565196853305),(1721,70126184012814281074090120),(1722,1148547112562811067),(1723,127558852591655),(1724,1720475121737383995),(1725,100067236446375),(1726,69825565777982),(1727,563008784206307401),(1729,1657385143260471369),(1730,208915598762069),(1731,24093122670),(1734,1058467972988494019),(1735,139641936584745),(1737,7708172375834577044036901709504594),(1738,7969714099905478328343),(1739,13577366648683770683437),(1740,1711436583582212125),(1741,767592344971126034494074978376),(1742,1540282755110658079),(1743,14094852773211955413023),(1744,1148544913472151727),(1745,1540300898462031945),(1746,1139540462862434485),(1747,14094969866802938118191),(1748,210565000241174),(1749,1720444882751332407),(1750,94569275646117),(1751,208915598770261),(1752,878300893853974677),(1753,113263121064099),(1754,117580653994370105849659417),(1755,7859218298442515480729),(1756,66527433547798),(1757,990909029500002452),(1758,37479504587904174864564252),(1759,1139540462862295221),(1760,11476992165),(1761,71939757133108620098388130),(1762,11437553318590417379366),(1763,1711436585125765173),(1764,11806479192865622122537),(1766,563016481123303480),(1767,572008834420686870),(1768,25636626539),(1769,1585336896212131920),(1770,1711436583984963643),(1771,11363487116369903132708),(1772,11363757335096324431908),(1773,11437553315291949621286),(1774,102266662355071),(1775,139650056806441),(1776,131405465313438),(1777,70125113998057619821199513),(1778,130855440719981),(1779,574473699432992604957456220296),(1780,534850852578098393427893010582),(1781,1135029166586626245),(1782,1135028616361025692),(1783,1135029166586626257),(1784,1148549312391266462),(1788,999919528095088794),(1789,8191340768108593004690),(1791,563009333626634322),(1792,106663836426386),(1793,9408897943915122516155),(1794,8634076146023695663258),(1795,1121515067961319577),(1796,1071984270166646959),(1797,70126220762172394527023240),(1798,986394983304257691),(1799,873787398823288983),(1800,11437553315291882373142),(1801,58492968631381283094870951652460167196),(1802,9150562458240799809673),(1803,1657385143260479567),(1804,1765472083737165854),(1805,16040845503),(1806,1711436585126027349),(1807,1148544913472209071),(1808,107212988154007),(1809,13020651666),(1811,25636626535),(1812,37782732338144391738171451),(1813,860282098304696475),(1814,767559398163359709213340688439),(1816,986405430141468826),(1817,8560329690579020873890),(1818,623993719630913887896302379210),(1819,4612181473767006634064),(1820,206724830904441),(1821,9335052420823920246940),(1822,1139541563380416668),(1823,75264155603631956639121576),(1824,869294245160394905),(1825,1067454278904684692),(1826,4464575990480903872565),(1828,7969952806079764340889),(1829,121510733455532),(1831,66527030845496),(1832,1117012562409136213),(1833,1693479915003781176),(1834,990909029500002451),(1835,117111478853813),(1836,4464594007628192423989),(1837,1058459173606678686),(1838,1121513418693992617),(1840,130307833028780),(1841,14094348405793723768926),(1842,13020602514),(1843,65289373785574160406356118),(1844,229256563884123),(1845,1148547112495603902),(1847,995412076083191954),(1848,161083554103324),(1849,1071985917353828522),(1850,7010591510957521100953),(1852,139654621634790),(1853,9408879922918737649830),(1854,9408663729243554046105),(1855,1040442027928903849),(1856,990909029164458135),(1857,7010591510958125162646),(1858,7969952814327376576658),(1859,1148531167496429742),(1862,70125519893996081396629640),(1863,860287595661549730),(1864,6936804533563641110676),(1865,544994933439209513),(1866,1148547113099706558),(1867,8560212598639050645640),(1868,1053963273782206618),(1869,1765453939111059511),(1870,12215083159),(1871,102814740316309),(1873,8191340770308690239662),(1874,9371900822391825875014),(1875,1139540462862434491),(1876,1135035763185885288),(1877,2080863),(1878,1144042963649233000),(1879,9372085536505458294971),(1880,75264229323048209081565344),(1881,572023680109625406),(1883,1148544913472184495),(1884,1891617409095147612),(1885,1058466873409495194),(1886,71032583243123724316295314),(1887,15705358435),(1888,71939609590682877617750162),(1889,6863008542919232012345),(1890,139654889177183),(1891,196828018049131),(1893,139653682086088),(1894,25234964584),(1895,8670969634170376511647),(1897,128658296529007),(1898,1071983718196240553),(1899,13872771297529086025832),(1900,5132029052160668496919233169817755),(1901,15533212478833507164264),(1902,230905965428798),(1903,8117553791814291906722),(1904,4612231013360290168885),(1905,11585118262331840045098),(1906,116560715472954),(1908,1053968770869780564),(1909,534854176828936405283429826696),(1910,130857387475107),(1911,13208922725546104094772),(1912,70428009625835318516555948),(1913,8670969634721742831774),(1914,139654017630367),(1915,139650460450984),(1917,16913350765),(1918,1878139598783643834),(1919,129758144225455),(1920,999920078253432979),(1922,12886278193),(1923,120960977461407),(1924,105565196886077),(1925,58035080741394615225794622),(1927,11806208971939909066784),(1928,208922913775676),(1929,113263121064133),(1930,6936804533563037032601),(1931,11584848046354197815322),(1932,13208922725546104193088),(1934,959373385405841557),(1935,100067638714425),(1936,9371765743541136859193),(1937,103370979834307643737620538),(1938,959377234703327385),(1939,114857324944414977490845822),(1940,1035930177400332346),(1942,9372062984418702459000),(1943,1711496515489341500),(1944,207274854154332),(1945,8191345281054807646370),(1946,13209003792540433449084),(1947,100065759666233),(1948,1693453525650972776),(1949,77077581330124837706023058),(1951,14020579440598725927004),(1952,1117009262800502852),(1953,8670969634721742938274),(1954,128656485163167),(1955,8670969634170376544442),(1956,1144028117624897718),(1958,77078208352784660798226590),(1959,1747465381138309164),(1960,1071985367463542883),(1961,11806672880635350573111),(1962,56826228893425309376782393),(1963,93699573304412208104112187),(1964,1148548761762848943),(1965,990909029164687507),(1966,76472712537900308336287896),(1967,103371643899063402742136914),(1968,139650259025979),(1969,986401031960412306),(1970,1148548761762652315),(1973,14094456515275196383326),(1975,71939277558298949392384158),(1976,1062978718233223341),(1977,1711473423597674588),(1978,1693453527530020968),(1979,76472638723906814787092635),(1980,999919527558463685),(1982,999919527222878402),(1983,1873567270283255867),(1984,1720477324451766366),(1985,1035932929870848162),(1986,1720480623255085150),(1987,13872771290930942517352),(1988,990912328102264988),(1989,255925836457926826897706328109451893143644412940877842),(1990,122608030015637),(1991,959373384130732181),(1992,71939794188731302441877650),(1993,8117553799512148492474),(1994,1148544911861473449),(1995,990912328102264981),(1996,1482806),(1998,8781713157804248031390),(1999,11585118260682169860122),(2000,7084387493899240202298),(2001,1540282755311919129),(2002,1135035763185762397),(2003,14094897809208229101599),(2004,7121289988698977624212),(2005,131407344656581),(2006,1482810),(2007,1148548761762930863),(2008,864793395117137981),(2009,1116998272919437369),(2010,9298212957729080680552),(2011,136902687924377),(2012,1720477324451766382),(2013,7822284278442500808763),(2014,8707732492638089404552),(2015,1711506409349611612),(2016,1697995610467500124),(2017,9297996781644472451164),(2018,186922681409565),(2019,1720514708115996782),(2020,1860126296564482158),(2021,71939794188732401953521810),(2022,11364014103501432389652),(2023,819738703185780789),(2024,819754098429468729),(2025,129758144315567),(2028,103371644034197779305365586),(2029,103371643980144688172253238),(2031,986400480124199067),(2032,111233129390158786310217794),(2033,96721887853441084459483196),(2035,1058466873409495197),(2036,614087779804563951429503352892),(2037,12483567771),(2038,139652204838995),(2039,990912328102043799),(2040,139654620708959),(2041,7379562422875380580415),(2042,1135023666812919866),(2043,113262651236539),(2044,71333560148283137287602345),(2045,9408897943914652590254),(2046,576945347238037414244772921492),(2047,1135033556780425301),(2048,487301631484059932586579860380762268467218),(2049,105561639608375),(2050,16912195669),(2052,1711436585058705461),(2053,13020618901),(2054,114857251058347396625285222),(2055,113811936993429),(2056,56631426269251),(2057,1071985918628880557),(2059,70730646521755592515371100),(2060,1148548761762930847),(2061,990912328102330555),(2062,127008559980710),(2063,841863306497923736609925775414),(2064,70730278001244872233148578),(2065,8486457146986680090718),(2066,999920078253760699),(2067,115459500160689885913268276),(2068,1638481),(2069,96718529974004236287385648),(2070,1540287703718469705),(2071,103371791689221766457933918),(2072,1044962120767660190),(2073,1720480622986649694),(2074,954863184950042678),(2075,14094366420192233250910),(2076,7121258459103539544200),(2078,1139540462862295213),(2079,127006881996971),(2080,116560447037494),(2081,186926976696405),(2082,990909029500231833),(2083,11437526295343385714710),(2085,626468692387858565428789289124),(2086,8486367063999016386617),(2087,65288894170223845777285256),(2089,1139531116745236676),(2090,990909029500354713),(2091,129758144372940),(2094,986405429872664729),(2095,1697995612212428986),(2096,1058466322579890338),(2098,67103500542409780936261790),(2099,188572553052192),(2100,8560329690579893403816),(2101,9408897943914652590239),(2102,1139539363350675613),(2103,1860125198797209698),(2104,1860103207759134792),(2105,9408897943914652590238),(2106,10331041472471563173908),(2107,15906513102),(2108,17114800252),(2109,1053955576194228371),(2110,59485062437019034739545715265859993618),(2111,67103500542409780936302778),(2112,1058473471284469929),(2114,8707921669112951316645),(2115,1067475172176011466),(2116,227056332628050),(2117,131407344877727),(2118,1076474123549687954),(2120,1044962121841500314),(2121,1531958),(2122,1148547112294138043),(2123,9335110968720198451387),(2124,562985691509088281),(2126,1144019868669952033),(2127,4612100382582213353492),(2128,1058466873409659034),(2129,27718041703),(2130,130306356609221),(2132,76473265944734366996922555),(2133,810740296265965623),(2134,93701122785877303921459262),(2136,7822284278447064383545),(2137,8560262140983932141704),(2138,2804229396314603225116),(2139,11474739607242592477278),(2140,70124486763723117825433736),(2141,4706088536082561923127191480320136),(2142,16913375389),(2143,1396215950244036661),(2145,93698835254475031614775334),(2146,130304208838818),(2147,38387453520365542636445737),(2148,71334740911058234872725699),(2149,12544470567849095217205),(2150,127558852665510),(2152,127558852665547),(2153,8560329692229160845480),(2154,1044962120969011358),(2155,9371999959316109574342),(2156,188033535737926),(2157,139654890078420),(2158,17047568495),(2159,1396215952123822142),(2161,11806735945877567316027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0c58086730c7d 0x11dc0c1893b1df6 0x82c35287010ace 0x19cc408463f80ae) (w 0x99c31f86fd1276 0xdc3b7818300ae 0x1a9438083b90ace 0x8e4711463f8416)) (q (w 0x159c352c99b01d2 0x2646105863f0ad2 0x60c4c887b311f5 0x23ee02b820b0ace) (w 0x27a440b8dc71e69 0x204441e88431a9a 0x25ac49d8efb0d86 0x1c04352805704ce))) (q (q (w 0x159c2b4863f11f6 0x159c3d981830416 0x1b6479a420b8416 0x20f442189e9102e) (w 0x15c449d8efb0d86 0x15c0c1820b0b26 0x214c5008e388417 0x1a964b986d88c7f)) (q (w 0x18fe77d863f0db1 0x247a408c5931241 0x82e10588fb80ae 0x23da4b9d08b1ec9) (w 0x210c40b891b140a 0x31e42168c2c9323 0x41c3ea87b1089e 0x27fc4d188431076)))) (q (q (q (w 0xd14524824b1562 0x413401c861f09ea 0x23a447c88ad11ae 0x1af4263907c940b) (w 0x113c5f08045011e 0x10bc590850314be 0x1ec442188170faa 0x11630c86c31076)) (q (w 0x1b0c42187d50ed6 0xcc446a4b078c32 0x1d64097865503f6 0x142c26385fb04b6) (w 0x297c2278be10d7a 0x15b4067842f1642 0x164c7cb8199081e 0x1f5441e87a5013e))) (q (q (w 0x20ec3d88843102e 0x2c1c15e86190d86 0x664207809f140a 0x4be28785931f2e) (w 0x1cfc33f843517c1 0x132c63c80670e96 0x27fc4d187b11012 0xd14125883b108a)) (q (w 0xe4309894505da 0x4bc47088a5119e 0x664207809f140a 0x153c28785931f2e) (w 0x3e42097c5931f26 0x96e036807712ca 0x121c24787b30332 0x172c37b8d75025e))))) (q (q (q (q (w 0x15c0c185a70b92 0x153c41b44c78416 0x60c02b812f098e 0x1bdc2e585c90b4e) (w 0x742097c20b1aea 0x1ff4412858f0d22 0x177c21681530e3e 0x1f54404844f0936)) (q (w 0x1b0c4218845105a 0x92c27a861f1562 0x74647488f90072 0x1f54022828f0ed5) (w 0x23dc263c6c31086 0x99c207893b03a2 0x143c3748551025e 0x17242d3820b0c6e))) (q (q (w 0x1b5c02b81830b96 0x4be02b870d0b26 0x3e5c2a7848704b5 0x164c0cc90531046) (w 0x17ec4d0875883a3 0x1af4285812302b2 0x140c29f867f0bbe 0x1ec45f0880714be)) (q (w 0x10bc3e787d5137a 0x1c3212dc4f50c2a 0x96c227840f03a2 0x1a6c217861509ea) (w 0x249c476824b1a7e 0x82c09788fd1326 0x60c2e484450b4e 0x1194297412f80ae)))) (q (q (q (w 0x60c48d41d1801a 0x48c0528c8a84b7 0x19fc22880a58bbe 0x10bc590849b09ea) (w 0x205c3ea88ff17ce 0x202441d87b11086 0x4002232c6c3108a 0x142c2ef8a1b0246)) (q (w 0x126c27a867f0d7a 0x2c845f08a5f0a06 0x27a445084ef085e 0x1ec44218817107a) (w 0x1b0c42288091076 0x11440e687148997 0x2e141a884f514fa 0x7420e6c6db09de))) (q (q (w 0x17ec0e686571f3a 0x172c2178a5f0d7a 0x20b441e89e90d36 0x202441d87b1102e) (w 0x92c23284cb108a 0x210c3ea83d50e02 0x96c0978d750d86 0x111441185a700ae)) (q (w 0x73610581830b92 0x1f5402282570ed5 0x103c5bd86c31086 0x7342b88b78808b) (w 0x27a434d84cb008a 0x11940c186c3107a 0x82c6ba87010496 0x169c09783d504b6)))))) (q (q (q (q (q (w 0x172c2e4803911ee 0x131a022c25b0c26 0x19420e6c40f0c26 0x157c36c820d0cae) (w 0x73413385711c96 0x1b0c41e89e90306 0x1c04232869b008a 0x96c12586130416)) (q (w 0x169c02b812f07aa 0x73632b8bc0808b 0x172401c804511ed 0x179480840458b96) (w 0x105e536841683a3 0x202429f867f0149 0x213442b87ed17c2 0x113c228841710a6))) (q (q (w 0x16242c38615085e 0x2960e884f51392 0x14fc33f88390bbd 0x1ec45f088071766) (w 0x1f443e787d513d2 0x157c0e687e688a3 0x22c413385711c96 0x114422780a5081e)) (q (w 0x24cc1ea85a70a1e 0x10bc125812f0e02 0x82c4c98d3f11b6 0x13d40c189270c2a) (w 0x11602b804511fa 0x164c1038d8d1ef9 0x34fc019870d014b 0x4be02b80450416)))) (q (q (q (w 0x114105869b1f5d 0x19a481e412f825e 0x15c58041cd8b26 0x82c0228981039a) (w 0x81c34c8ffa840f 0x3522103c12f0416 0x1f405f872103e6 0x14bc2938181127e)) (q (w 0x8fc12187b30532 0xb44b286e70686 0x121c06f851d01ce 0x15a43808567014a) (w 0x114009820b0b26 0x81c38680a58306 0x13f45b640bf80ae 0x123408885910886))) (q (q (w 0x114105818312c6 0x4bc80c80388223 0x81c08880bf008a 0x76c20b844e817f) (w 0x13d43598663085e 0x210c40b87d5105a 0x1b0c41e89e9170a 0x19cc28788d50c26)) (q (w 0x2fc12d892111ee 0x15a2052c207014a 0x3df413340bf8efe 0x29449085931b1a) (w 0x11602b820b008a 0x1cfc34081af0bf9 0x15c455585b11182 0x10bc227840f04ce))))) (q (q (q (q (w 0x27a446a8bb309ea 0x210c40b87d5107a 0x82e36188451012 0x22c1738c711b69) (w 0x96c10588f6882f 0x11401c828f023e 0x15c103812f0222 0x60c02b893b014a)) (q (w 0x2967018ffa808b 0x269a022c04511f5 0x2420d895b1eee 0x12bc7bb856c8223) (w 0x124c80d412f883e 0x17240228111025e 0x1d7483a41118782 0x60e365812f908a))) (q (q (w 0xa44088420780aa 0x1db2088c66b079a 0x256a097c2f9025e 0xdcc20f820b853e) (w 0x36fc373898906e2 0x300a088c111008a 0x10ec307840d04ca 0x15c38689850836)) (q (w 0x96e08883c1008a 0xdc602b81110e19 0x107c01580290415 0x110e2a185288417) (w 0x2472105c20b0089 0x11dc0fd86610c86 0x1b0c2b6897d107a 0x3bec1e085a101ca)))) (q (q (q (w 0x15c49d8ebf0222 0x11414e800d0836 0xdc412d820b053e 0x172c2e480390522) (w 0xa420f85a08223 0x96e0e782a08417 0x1c321b8c6311ac9 0x96c1b882a1044e)) (q (w 0x124c20586e70016 0x3e5c08b83cd1726 0x149c29785a10a86 0x82c27c811100ae) (w 0x3ed2105c5c9008a 0x3bb4373825b9276 0x2e7469a8455079a 0x149474c800d0a56))) (q (q (w 0x11402b820b0836 0x1b9a105c1110b96 0xd3c46a444f962a 0x3f3c4f089e91e22) (w 0x14ba228c9211156 0x2b1485f44c7809a 0x20ec4b684cb9182 0x337446a451d9156)) (q (w 0x131c0298e988a53 0x10ec206420b8416 0x163e31584ea898f 0x1276251849d0bb1) (w 0x81a30cc40b1749 0x3cea103d04505f2 0x18c6308893b0526 0x1c04297828f040d))))))) (q (q (q (q (q (q (w 0x15c022820b0c62 0x81c5788e98840f 0x3bc2103c1110b96 0x3479d82490906) (w 0xacc15a825f04ca 0x15c2c78b490526 0xfcc386425f808a 0xad4158828304c2)) (q (w 0x15c241802d0566 0x97c30c83711cca 0x34647cb816309a6 0x4442e585270a5e) (w 0x15c022820b208a 0x3992088c2070cd6 0x82c08882078836 0xe41058295008a))) (q (q (w 0x1b1a088c5cb0b92 0x1b0a105cbc51e62 0x11d4308825f9e62 0x98677d820b002e) (w 0x131c1b8c93b1485 0x150c1308299001a 0x2d240e1820a8c33 0x186474283710b1e)) (q (w 0xdc22c7c5711df6 0x106c038800d14a6 0x15c402280570b1e 0x17242c884f90abe) (w 0xe408885930cd6 0x9822c7c5cb0b92 0x28043638fcf0a86 0x248445586d910a6)))) (q (q (q (w 0x14a2130c29b1df6 0x7dc49088ab05a6 0xa0c0dd860d08b2 0xdc414d8efb0416) (w 0xe44c1826100e2 0x15c2c780070012 0x392c2b885cb008a 0x19ac2e4859109f2)) (q (w 0x3992130c1110b26 0x24ec12f4283898e 0x157c2b880450506 0x164c13080571df6) (w 0x98402282070222 0x44637b8261052a 0x81e6d283cd15e5 0x44602b8111123d))) (q (q (w 0x15a407290250b41 0x97e08880451336 0xfca130ceb70071 0xdac0af80bd046a) (w 0x1c342058b9112fa 0xf0c074856f1c0a 0x2c0434e84f904c2 0x164c2c88e4b00ae)) (q (w 0xdc2130c0450a86 0x97c2b8859300ae 0x1142a1852d04c2 0x97a130c25f0222) (w 0x3f3c6e644f99022 0x15c414b84f91156 0x98412f85931df6 0x3eac34e8ea284c3))))) (q (q (q (q (w 0xdc402b8eb71602 0x15c4088805704c2 0x15c48f825f0b26 0x415405f425f8522) (w 0xdc618b8b7284c3 0x98227ccfd10d8d 0x82a294c0450222 0x1174742420b9df6)) (q (w 0xa247de860b1bc6 0x5f40c0820b0c56 0x131c12b82a10e1a 0x19ac725857100ae) (w 0x158c022825f0b26 0x3cc427c417d8a52 0x1a742968b090a86 0x5f407380390096))) (q (q (w 0x226477d8571008a 0x15c29485930222 0x1b0c00c8a8682fb 0x2f41d9445d8a86) (w 0x14b45c88e850956 0x39fc4a1883d08ba 0x34244843b0542 0x164c2ca8571008a)) (q (w 0x15bc269825f0a52 0x3bb205ec11102fa 0x2c24983f709b6 0x18ac5b582488767) (w 0x82c1f383e31cf6 0x2c2437e84db0e1a 0x2f40048ca70926 0x392c2b883b3043e)))) (q (q (q (w 0x226412f866b0b22 0x11402b85290b26 0x4440be856f09a6 0x15c49d81e4817b) (w 0x14a42c9857104be 0x102c70240bd817a 0x2f448f417d89b6 0x9c57940bd80ae)) (q (w 0x159c3b78ed9006a 0x4442c985690e02 0x43420f2c0bd04be 0x1dbc0f2866b00e2) (w 0x96c0888567017a 0x96e12f81e500ae 0xf941f4881f08a1 0x14944f286fd0792))) (q (q (w 0x226428f866b00e2 0x79412f81110416 0x11405e825b0ae2 0x116430543c980ae) (w 0x3438681b71f7a 0x1a7401c8e0501ce 0x1c420d820b0792 0x96c72585710cd6)) (q (w 0x15c0f28899017a 0x38120dbc0450222 0x2c2434e80391c1a 0x44402b8899036e) (w 0x79402280bd0836 0x250c41e8f74836f 0x422c7d58dfa8417 0x24ec1058b090536)))))) (q (q (q (q (q (w 0x79412d8571036e 0x2f412f811100ae 0x4ba05ec057123e 0x1143808f25051e) (w 0x4be05e819900aa 0x1844421882d0d69 0x9cc144906908ba 0x341f989390876)) (q (w 0xa4c15882b31ec6 0x2ccc37e870d0ce6 0x41fc297852709a6 0x15c2b385691eb6) (w 0x2f40228f250222 0x6de0978efb04be 0x1c341dd831f1ab9 0x79602b88990dfa))) (q (q (w 0x3c943b68efd1079 0x4bc12f80bd008a 0x15bc07382828417 0x2edc1f88ff884b7) (w 0x20f404d86c70296 0xecc4a18ca7043e 0xdd41dd825b0ac6 0x79434e80390416)) (q (w 0x6dc2b88e4b0b22 0x11479281111132 0x4bc335825f017a 0x25cc83241b780ae) (w 0x79612f81110ad2 0xa4c01c84891ab5 0x1bf438683b90776 0x4bc521420b80ae)))) (q (q (q (w 0x7942b880571276 0x4be05e828f036e 0x15a42b38f45040d 0x43443b741b78b26) (w 0x39c73241e58ace 0xef2103c56f1ade 0x165410383b3052a 0x19ac038841b03ca)) (q (w 0x796022841f036e 0x15a402982930779 0x333c6fd42078ace 0x16541058fab2116) (w 0x11420f81b7040e 0x97c088812f03ca 0x2f602b891f017a 0xe4760845b14a5))) (q (q (w 0x446349804d001a 0x21143ae893f20e9 0x29c43f412f8d86 0x4bc46d88ed118e) (w 0x154380893b2016 0x34644b28da4814f 0x123c2438111014e 0x6642a18d751f2e)) (q (w 0x11402b859320a6 0x29e2e585c9017a 0x172c2e490730179 0x9c4d58f9c8223) (w 0x3d6c732412f801a 0xa9409785a0836f 0x13429385430a5e 0x11405385cb0b92))))) (q (q (q (q (w 0x4442978f97091e 0x29e4c980bd0d36 0x2144338848f1f95 0x105a097c029004e) (w 0x123c73241e5873e 0x29c7ad852f1f2e 0x2102053c111017a 0x29c05e89930d36)) (q (w 0x44620b8bb2814f 0x81e46a88791182 0x6dc05382610089 0x6de05380bd1b1a) (w 0x1a6c105c8850df9 0x2f42c98057043f 0x24841a78fcc84b7 0x37ea12fc8ab11aa))) (q (q (w 0x292130c035091a 0x2f405381b704b6 0x23241798a6e84b7 0x3b32141c8811166) (w 0x164c2b8893b1f82 0x29c12d80571516 0x266212dc1b7017a 0x220445988c905e6)) (q (w 0x21bc41788b68563 0x25b41588b791142 0x1b0c41e883b13d2 0x15c37e838d123e) (w 0x3f0a052c0bd014a 0x31cc05e42b19276 0xcc75e8e6486eb 0x2484103891a8767)))) (q (q (q (w 0x20ec4f4896d0f62 0xa3c48f86c3107a 0xecc01c811f1276 0x164c02b837504c2) (w 0x2f405381b71516 0xa54022825b1e4a 0x115c52940a784b6 0x1a4c7608993001a)) (q (w 0x3f2a0dbc5cb0b92 0x172482e89650dee 0x11405e841b0b96 0x154805889084b7) (w 0x11420d846104a6 0x96c05e8d750e02 0xa9c4554375814e 0x29042658d488767))) (q (q (w 0x4741a183b3030a 0x3410986550aca 0x20f43c6893f02ce 0xe4361883b12da) (w 0x118c49d8321123e 0x3f2a0c2c41b0a46 0x14ac20d818512ca 0x1ac46f88593128e)) (q (w 0x1c046ba825b06ea 0x106c0db85cb0b92 0x15c02280bd014e 0x195c193891e830b) (w 0x1a6c0068f9d0532 0x35d42e585c91326 0x29c022841b030a 0x3b020c2c057017a)))))))) (q (q (q (q (q (q (q (w 0x258c78389ad13f2 0x2f45458e950d26 0x6de022841f0836 0x73601681cd01d9) (w 0x247c109c51d0d85 0x417449d86b104b7 0x2f402b81cd01ca 0x6dc022841f0836)) (q (w 0x164c3808569014e 0x5c7f441cd830a 0x15442e86331346 0x24ec2a18dbb13e6) (w 0x1fe2193c0130b26 0xc840f888d50426 0x8fc1218181064e 0x259414c86e70686))) (q (q (w 0x37c0068013005a 0x15a438081cd01d2 0x107c20d80bd0b26 0x29c0c281b71276) (w 0xe20e6c057008a 0x61405e8057043e 0x1e3412f4213839a 0x3efa10fced7107a)) (q (w 0x87c02a8dbb0ae2 0x247c76b883d13d2 0x24ec2a18633002e 0x3f7c6fc421f8026) (w 0x7d4144832084bf 0x81c14141f383e6 0x7ce0c781f2840f 0x23040d3811110d1)))) (q (q (q (w 0x118c295411191aa 0x3efc088857103e6 0x246c103819d1242 0x20ec4f4896d0f62) (w 0x47c49d86c3107a 0x44620f825f0026 0x6140db8057043d 0x3414c81cd20d6)) (q (w 0x114053841b0426 0x1f408841f3817a 0x97c013891f03e6 0x84c835800d0532) (w 0x107c20d80bd039a 0x1140538185036e 0x380c130411180ae 0x44605e81850222))) (q (q (w 0x61622a84610c0d 0x6de022804d04a6 0x239a0e6c93b04b5 0x21e44498f05101e) (w 0x73414d811083e7 0x164c3808e55036e 0x34fc053804500ae 0x4442e580390d36)) (q (w 0x39520dbc0bd0b92 0x172c01c869b1082 0x11405e85c90222 0x1340c2852a839b) (w 0xe434d80451082 0x2eca0c2c5c90b96 0x248446090bf03ca 0x1ec44b688ab10f2))))) (q (q (q (q (w 0x27a448d88d51076 0x24ec48f86c3107a 0x6dc02b81cd030a 0x4442e580391a7e) (w 0xa6c05380bd0b92 0x27e430741858222 0x15a20dbca0d135a 0x614088859300a6)) (q (w 0x258c78381b6839b 0x2f45458e950d26 0x82a0dbc045083e 0x1a6c0e68057030a) (w 0x123464d41e5817a 0xf941f48039018e 0x1b437e870d0776 0x31cc02280570a86))) (q (q (w 0x15c4158406d817a 0x31cc48f80e70ad2 0x6140db80bd0222 0x292103c057014e) (w 0x1b41038ef30ae2 0x6dc49d8111017a 0x73402b80a7030a 0x15c47e1406d83ca)) (q (w 0x1a6401c80e70ad2 0x31cc48f893b00da 0x6dc0e680bd0222 0x79402b80a7030a) (w 0x399402bc1110536 0xa5402280a70836 0x2f24363404580ae 0x1b61e186fc80af)))) (q (q (q (w 0x3a52052c17d0add 0x29e0198037135a 0x210c41690290d75 0xb24139891f0d86) (w 0xb43178e610972 0x2f632b86110782 0x90421385650591 0x2f4317802b134e)) (q (w 0xf04022800d079a 0x332c48340bd853e 0x43244c1411191e6 0x2e9c05e80711d4e) (w 0x2f459c862e817b 0x2f638685cb0b92 0x20ec3d880c516e9 0x293c32b891f0d86))) (q (q (w 0x15b404e8af92152 0x18248188f130386 0x2e9c2d3800d0c0e 0x7438680450a92) (w 0x172c59c80bd0f7a 0x408a05ec29f0b92 0x169c48f80c59276 0x269a05ec0bd008a)) (q (w 0x1c3405e898d0ac2 0x187c47c40bd8782 0x264436141858c26 0x1a7c48f893b1d7e) (w 0x41b205ec0bd0ce6 0x242b68f891a6a 0x6de30784410816 0x1a7c05e86350376)))))) (q (q (q (q (q (w 0xa820e6c5c90b96 0x6dc0c981c30012 0x17242e58b390d3e 0x64e38681cd017a) (w 0x169c0c9857100d1 0x23e42f190708327 0x21ec6ca8c3c836f 0x114c72c814d001e)) (q (w 0x15428a85110bbe 0x268c62e8ab109ea 0xbb41a28111036e 0x202478c8eef205e) (w 0x21143ea88170f62 0x25ac36188431076 0x2f40c9801f030a 0x2f602285a70a92))) (q (q (w 0x120c13289890681 0x10ec263860f0aca 0x103c14f829d001a 0x1c340228f410223) (w 0x64e05e869f0782 0x4461e0869f0221 0x674388818703ad 0x2ed4006860f07ea)) (q (w 0x27bc0c5805b053e 0x224c782851b0852 0x275c27f85391156 0x1ec44218725107a) (w 0x4445e486c31076 0x160434f84490c56 0x1142d389050b0a 0x62e096860c8223)))) (q (q (q (w 0x4440dbc29d05f9 0x73631586de8223 0x1c3405e81110325 0x44430881b68223) (w 0x3202088c91f017a 0x30dc5dd81938cf2 0x224c3f08c3b1826 0x1e345e488d511ce)) (q (w 0x1ca4421882d107a 0x6ec0c541b7908e 0x1ec412581b70c56 0x22ac48e86c31076) (w 0x62e2d3869f120a 0x18840dbc4eb1125 0x11434f818b0c22 0x2f648f8111017a))) (q (q (w 0x10d421989a12125 0x246c5de8c3d12ee 0x1ec44218817120a 0x44648e86c31076) (w 0x114071c93b01c5 0x3f8462440bd817a 0x6b468487c1195a 0x10d427f82d518fe)) (q (w 0x2f448f418b8866 0x75e0228904817b 0x79621484491095 0x393c160819d1ea1) (w 0x224c46082f7158a 0x1a7c0f288f7039a 0xa3c5de842912da 0x736361883b0f62))))) (q (q (q (q (w 0x10b453e89690bbd 0x17240e641e589ea 0xa440eb85a70b96 0x6da0e6c8e7017a) (w 0x6de30886210d3e 0x3e620e6c91f039a 0x271c21989771342 0x210c40b8ebf1236)) (q (w 0x241461e8bbd09fe 0x20ec3d885a7017a 0x73449d80450d86 0x100451940bd923a) (w 0x1d343e58065086e 0x2a5c5de89530e86 0x1ec429d808d011e 0x73627f86c31076))) (q (q (w 0x1ef205ec0bd123d 0x13c44e442078c52 0x2354455892109ea 0x14ca105c6ff11ee) (w 0x22ac782819d068a 0x239c460838f0c12 0x235410382139c12 0x1a7c2d3820b0c4e)) (q (w 0xb0444b8bbc8417 0x248210fc79b0fda 0x2aac53e8c1117d6 0x1ee4402882b1b92) (w 0x230416e838f043e 0x239c47b88931e0a 0xa3c34f820711aa 0x239c27f8cbc843f)))) (q (q (q (w 0x87c53d825b91aa 0x75c105828f0b4e 0x2f40228b5114a2 0x87e1038a4e8417) (w 0x1844103869f0425 0x96c482420791aa 0x169c103828f14f6 0x2d44105821f14a2)) (q (w 0x20ea05ec0bd008a 0xbb466a4207a0de 0x48c0508c8a8417 0x87e7148c748427) (w 0x27a477d8daf1241 0x75c05e8701107a 0x96c0db86c284b7 0x169c06241b7923e))) (q (q (w 0x2f2062c1b7008a 0x3614494425b8e02 0x20f44f48d1d0bc6 0x2d1c43d425f8d86) (w 0x28404282d3029a 0x30f436385db00aa 0x1fb450088090e66 0x361442988570fc6)) (q (w 0x18844948fff112a 0x2f3a12fc25f0c26 0x176c05084350246 0x20243998c3d177a) (w 0x20ec42289d70f62 0x24947d28945107a 0x75c12d83d504be 0x2f412585a7018a))))))) (q (q (q (q (q (q (w 0x26da062c1b7008a 0x20845de8b9f086a 0x35fc42988550fda 0x242c04c86591b0a) (w 0x249c380892d1266 0x1142a881b7018a 0x2f438180bd0b4e 0x1884840888e8133)) (q (w 0x2c3c46040bd8c22 0x31641d896d11aa 0x228c0478c131775 0x31446688b91116) (w 0xa5408e814d0bbe 0x36b47608f55009a 0x9c371848f0aca 0x38f4327865501ea))) (q (q (w 0x73c7ca819d04ca 0x30f45de842905fe 0x92c2e585c90b4e 0x20f43c6869b1a7e) (w 0x2114404883b0f62 0x1360eb80991032 0x15c32a81bf20c1 0x184484082690c12)) (q (w 0x26434d804d0d86 0x393a026c70d123e 0x2340478cad0bce 0x22dc29c853b05c2) (w 0x15e77288cd11ae 0x7c062cc330d85 0x1142d380991a7e 0x10cc71688c0836f)))) (q (q (q (w 0x25b448d825b886a 0x1b0c41d87b100ae 0x92c04c8d3f003e 0x239c0db80450b4e) (w 0x26469f88d4836f 0x13b42678c8084bf 0x31e45f88759112a 0x189461d89a310f6)) (q (w 0x92c82688ad068a 0x211c3948843105a 0x1ec461e8085057a 0x208a130c6c31076) (w 0x31e40068a33081e 0x1b0c41d87b10076 0xd1c1f0428389fe 0x5642c08c271a8e))) (q (q (w 0xa864a98759153a 0x92c1508c3b1155 0x2f22150cd51057a 0xa84158c2d31d06) (w 0xa6413084350506 0x20ec3d88c3d010a 0x211440488470e52 0x31421483c50d86)) (q (w 0x1142d38d3f003e 0x98604c81b7051e 0x3e2c39781870341 0x2fc44458c2512f2) (w 0x48c044868d10e2 0x210c392878d0496 0x40b427f88451012 0x275c7e28bbd086a))))) (q (q (q (q (w 0x1ec461e8085107a 0x309a0d0c6c31076 0x32b43938aaf0312 0xa0c0d089530eb2) (w 0x10a404282990562 0x13fc5de8c3d086a 0x97c13088e91146 0x6dc15e83c5051e)) (q (w 0x20f441d878d0f62 0x7c12585a70d86 0x26469f8045009a 0x136026893b03ae) (w 0x62646490350ef5 0xb040b98c6f0499 0x1ca4650832b065a 0x27a43d2896d0f62))) (q (q (w 0xd6c41e883b108e 0xd247dd82e1148a 0x238c48688d1117a 0x403467e88c28343) (w 0x1fec5dd8b60836f 0x93629f8bb9011e 0x33747608295114d 0x19541728657091e)) (q (w 0x3e54132888f0c9e 0x22f4126842905fe 0x92c2e585c90b4e 0x11469f88d10d36) (w 0xb4c0c389be849b 0x89c16888a7111e 0x14fc5048085051e 0x70c0e784290a72)))) (q (q (q (w 0x2c7c5368bb3049a 0x27a43c687b11012 0x20f441d88451402 0x243446880bd0d86) (w 0xf5434d8d3f0b4e 0x13402287010772 0x206c5dd40bd8132 0x1b6c2ec808f020a)) (q (w 0x3fd445b8ec31112 0x1344645410591ba 0x30945dd82750bbe 0x22ca0c3c4ff190e) (w 0x2a5c0478187052a 0x30f427f88c91136 0x123c76081051b5e 0x184432786550cae))) (q (q (w 0x43547ca819d04ca 0x2ef461e842905fe 0x20b439287b11012 0x21144eb89e90f1a) (w 0x169c41e88431076 0x34fc12585cb0b92 0x11438083d50d36 0x41605e8099009a)) (q (w 0x340358e431355 0x19540df848f0aca 0x18245e28bb70c9e 0x1844169908104d2) (w 0x1a6c08286c30d8e 0x41604c804d0e02 0x182421486110189 0x169c08281c3039e)))))) (q (q (q (q (q (w 0x2f605e80990d36 0x202458f8a6d1c25 0x211450089e90f62 0x160c27f883d1076) (w 0x2f605e891e818b 0x179c5de8a831879 0x20f441d87f30f62 0x24a4464894509fe)) (q (w 0x176c2618212820b 0x1ccc5de8c3d0bb2 0x275c3d88809163e 0x20f441d88451402) (w 0x6fe71c81878b06 0x4161ea824b020a 0x7c02687010b4e 0x26469f8045017a))) (q (q (w 0x16043fd421383ae 0x20242f3872d1f16 0x10cc21a8c3d108a 0x321c41d87b1177a) (w 0x251441e89d709fe 0x226c1788c250fe6 0xa3c11382831166 0x30f421480850532)) (q (w 0x1e343d88449177a 0x184c41e883b08ca 0x92c49488dd128a 0x75c10984ff07aa) (w 0x1c0405e8d3f003e 0x169c04c8045009a 0xf5412585a7037e 0x34fc02280bd003e)))) (q (q (q (w 0x136026809903ae 0x399a05ec6292101 0x41e402641bf8d9a 0x13a40968e3e8427) (w 0x2aac2ec840f0f46 0x1fb440487291a3e 0x214c42b88590fc6 0x2d4405e85830ef6)) (q (w 0x23544738349008a 0x34fc026870303ae 0x4b610985a70132 0x4bc7e98c8f1f11) (w 0x110414d848f2026 0x70c0e786090c4e 0x1a6c69f85cb0b92 0x4b40228b510dfe))) (q (q (w 0x1364c98099009a 0x3fc64581ab0009 0x31e42ed808f086a 0x1ccc61e8bbd152e) (w 0x1ec44048401093a 0x211457089d7102e 0x2ac441e88431076 0x26627f89450c26)) (q (w 0x3c0207fc40b1bf5 0x4b63278e3d0dc2 0xbfc7a882e11c9d 0x20ec3d88bbd0852) (w 0x230434f82e10d8e 0x387c1e2826b123e 0x183a097c1d7009a 0x104207fc00901fe))))) (q (q (q (q (w 0xb040d88279184e 0x1d0c3bb8731002a 0x22c084803112a6 0x20f44eb82e1011a) (w 0x20ec4b688430e4a 0x230436188470e52 0x10a4308844919ea 0x183c4d6816b1672)) (q (w 0x17bc1258033001a 0x1a7c13583c5071a 0x5b45354015806e 0x16044f1841100ca) (w 0x20f43c689d70046 0x8e39c87510d8e 0xd1c1ed82230651 0x1eac0118a6682d7))) (q (q (w 0x36446a82c102d6 0x42439c873f0eca 0x275c3d2896d0e52 0x1b1c41e883b108e) (w 0x16c42da84ff05c2 0x5401d88c10047 0xf141c6824b0aa2 0x4bc48f85b10b6a)) (q (w 0xcc75b80ff03ae 0x1a7c0268e1f04d6 0x3a3200ac70111ce 0x76c716403b89a6) (w 0x210c41d881712da 0x1bf2097c2e10d96 0x22aa0b6c3c1009a 0x20f44eb896d0316)))) (q (q (q (w 0x210c41685371076 0x1d242fb88c10d86 0x210c40b891b0bf2 0x44414b8ebf0d86) (w 0x24ec0b686730522 0x34fc00a80450496 0x9ec531411183ae 0x446088891e82db)) (q (w 0x5408880e3003d 0x96c02b40e3808a 0x1ec44b683d50a72 0x3d6427f86c31076) (w 0x75c00f804d0d36 0x15e1258045002a 0xe3c71680030045 0x2354460818b8b62))) (q (q (w 0x1b0c41d896d00ae 0x38c34d8f591236 0x444026801f1276 0x92c022801503ae) (w 0x13b40c940158aa2 0x1c4c3ba89530362 0x23404785e90bd6 0xe3c58782c30fe6)) (q (w 0x210c416883d05c2 0x239a00fc83b12da 0x27c200ac0150e02 0x417c48f86c30c22) (w 0x3adc34f83b9078a 0x54019804d1c3e 0x130423c4057808a 0x76c2c385890456))))))))) (q (q (q (q (q (q (q (q (w 0x3cbc5cf86b50d66 0x19844168817103a 0x19d441e884313d2 0x241c4a089450cb2) (w 0x16d467840e39212 0x27a46c289208223 0x24ec48e86c3107a 0x75c00a8d3f00ae)) (q (w 0x70e17085d48327 0x41408885b10e7d 0x235442488c11ad2 0x1a6c7ac89210b06) (w 0x20ec4f487b11d52 0x92c49d86c3107a 0x1340c98045002a 0x560eb84ff00ae))) (q (q (w 0x230402bc2e111cd 0x64e0db88e8820b 0x24bc2f182071289 0x5ae644816a836f) (w 0x11aa00ac015123d 0xe1c269803b1c2a 0x2ce4029800c839f 0x26b2029c033006e)) (q (w 0x3fc70280530c4e 0x387c135803314a2 0x545a8869f009a 0xbfa029c037008a) (w 0xdc02980a71982 0x294470f826b01fe 0x11400a8b510d3e 0x229200ac04d0066)))) (q (q (q (w 0x3c3c27a8bbb1f8a 0x275c40487290bc2 0x24f441e8845108e 0x411c45540538d86) (w 0x175c0a58ce5010a 0x23044b68053029a 0x247c36180691076 0x14e08f890511ce)) (q (w 0x14c053c2b7123d 0xa442b8898d0442 0x11401c80e90ad2 0x1a74339804d002a) (w 0x42d2029c04d0dfa 0x20b431c88ab00c6 0x24fc36189e31086 0x3d04482891f09fe))) (q (q (w 0x41a207fc4490c22 0xfd411080ff039e 0x38140be8571131a 0x3a42b4856f0522) (w 0x19cc02280151496 0x14c02686fd0d3a 0x3fe5c6889280a7 0x16d433d841312f5)) (q (w 0x247447388f70212 0x20f442389d70e52 0x12fc49f86c300d2 0x3d041108493123e) (w 0x15c44c685970472 0x241419d85690ade 0x14c1c683c30c22 0xa440228015009a))))) (q (q (q (q (w 0x239c6aa88aa80d3 0x5f4306819d1182 0x25b41c6833b0ade 0x14c05386c31076) (w 0xa44034891f009a 0x3434088816c80d3 0x23dc45584bf09fe 0x20b43d88039123a)) (q (w 0x239c36188431076 0x14c1c683c3120a 0x11403488c1002a 0x292c148891f014e) (w 0x1a602983c3002a 0x5f600a862b1499 0xd54160819f0d1d 0x12fc0848d090cf6))) (q (q (w 0x247447388931156 0x275c49f80391182 0x20ec4b6883d0f1a 0x241436188470e52) (w 0x3fc0228015071a 0x14c1e1806902fa 0x1aec32e8364839f 0x73401885d70f5e)) (q (w 0x19ec60a8ce707be 0x12fc27f811105c2 0x247447388931e0a 0x73c15180391182) (w 0x211c41687b10e52 0x1b5c36188431076 0x241422483250bde 0x3fc0228015071a)))) (q (q (q (w 0x14c1e1806902fa 0x68c5dd41cd923e 0xd546408d551a12 0x20ec3c6882d12da) (w 0x1b0c686883d1086 0x230447388931156 0x3fc0e6838d123e 0x14c1e1806902fa)) (q (w 0x196c32e8dbc8347 0x1ca40848a95182a 0x210c42389d7105a 0x224c36182e1107a) (w 0x247c460891d11ce 0x1b5c07f81a30546 0x1141c68905064a 0x14c1e1806902fa))) (q (q (w 0xf0c00a8a4b039a 0x564439405380a6 0x14e14b805280d3 0x23520bec62b13c9) (w 0x314419841a3871e 0x23410281a90bd2 0xb0c160801f1c9e 0x230459b84ff0212)) (q (w 0x1e944b6872911aa 0x20f441d884713ae 0x7e2f785510d8e 0x7c0d4c2e11181) (w 0x14c482891d11ce 0x16c45de401f808a 0x7e00f891e839b 0x1cfc388808d0999)))))) (q (q (q (q (q (w 0x17a42f58954839f 0x1cf44d1803f04ee 0xd1461d8f172056 0x81e05382059156) (w 0x812109c1bd1cf5 0x13fc103821301fe 0x1ca441d883d0f4a 0x247425f86c7108e)) (q (w 0x81e33d897a840b 0x2354482828f0409 0x13434e86fd071a 0x816022801f00a6) (w 0x1d0c3ab80910999 0x17ac02d87170e26 0x189439e82a90bd2 0x1e3427f88ab068a))) (q (q (w 0x1b1c41d87b1107a 0x24615e828f0722 0x2472109c1bd1cf9 0x224a048c11f0122) (w 0xd145ae8a5b0426 0x88e14788aa8427 0x1ca441e878d0426 0x241404886c7108e)) (q (w 0x54102803911aa 0x14e022801f00a6 0x7c02982ed0445 0x7e380891f11ce) (w 0xe2029c4350399 0x13fc8444091987e 0x75c48e89451076 0x7e48f801f1236)))) (q (q (q (w 0x38c48641cd8e1a 0x8160468c7081c7 0x84e0d783970581 0x2482115cbed1239) (w 0x3641974239803e 0x1d8c100834b0497 0x806388871714ce 0x299c38b8205039d)) (q (w 0x160c35241cf8e6e 0x75c00f82911df6 0x5f452642058472 0x9362c189a882fb) (w 0x162c0e7839f1a0d 0x27a44b687b1103a 0x17a42f5835306a2 0x393c427883d1076))) (q (q (w 0x73e32c84ff0d8e 0x11bc5a3843b1c1d 0x1a7401c8def02be 0x5c02a817d1c16) (w 0x224c43c87330c56 0xb94173840f0fc6 0x2bf442988f705a6 0x247436c8ad5039e)) (q (w 0x11446a8efb1182 0x13fc2c1804d002a 0x75c11c8205049a 0x21e20bec01f039a) (w 0x22ac07f8793136a 0x2804361861111aa 0xa3c2c18f3f10a6 0x5f414b823903ae))))) (q (q (q (q (w 0x361448e417d839a 0x24ec361883d13d2 0x6de0db8928839b 0x378a071c0e3039a) (w 0x5f407141cd96e2 0x247c022801f0aa2 0x15bc3708bc6803f 0x1bf401c848d12c2)) (q (w 0x1b6026801500da 0xa7400690971335 0x1a644d280391d9e 0x7c00a804d00da) (w 0x269484a801e80db 0x38c34c8b0081c7 0x1b6036801f009a 0x6bc2fa818b1779))) (q (q (w 0x25b40d182c1025e 0x1b0c41d87b100a6 0x38e48d88d505c2 0x3a54482812f9276) (w 0x114036801f009a 0x230438088e70aa2 0xf7c2eb86b882fb 0x2ef40118b4d16be)) (q (w 0x674046860f0852 0x184446a8b0f0586 0x25b4421882d0aa2 0x211c394883b0f62) (w 0x1822011c2e10d8e 0x20ec4b68023146e 0x1c0447382e10d8e 0x5f4036838d1182)))) (q (q (q (w 0x1b4097402383ae 0x230438088e70aa2 0x239a011c1d70046 0x103c57040e381c6) (w 0x4be6c688230ae2 0x75c2a880e31181 0x8c349893b00da 0x3a52011c701003e)) (q (w 0x5404840e39d0e 0x38c48d4091809a 0x29aa0bec04d002a 0x69447388d50e1e) (w 0x17dc2fe803d1156 0x1ccc110828f0a7a 0x15c44c6811f0852 0x1c046c68039025e))) (q (q (w 0x13fc41e878d13ae 0x14c421881703b6 0x95c361883b0f62 0x1b4048867302fa) (w 0x8c071893b03ae 0x8e00f804d002a 0x1bf455a8f4704ad 0x1a64026806d0e02)) (q (w 0x712011c01f0046 0x28ec74a409182fe 0x8c00f8015009a 0x3eec1a481c2825f) (w 0x68446888bd11c6 0x5ac62b417d921a 0x6b44a9808d0ec2 0x2c3c08482c3035e))))))) (q (q (q (q (q (q (w 0x6240298111071e 0x1e944b687b10e52 0x20ec42389d713d2 0x6a427f86c7107a) (w 0x64c473817d11aa 0x5ae01189208213 0x6bc0ed8a59058d 0x31431e81ab1d36)) (q (w 0x12944bc89531182 0x2e1408f86d906a2 0xe42c18d1f0dba 0xf5402988d502d6) (w 0x210c40b89d703ae 0x202441d87b112da 0x20f44f4891b108a 0x1b4084893b0d86))) (q (q (w 0x7c2a880150c6e 0x14e09780450046 0x24842c18acb0445 0x20f44f4890511aa) (w 0x14c071893b0d86 0x7c0228015009a 0x35a2029c02300da 0x1522036ca6d1e9e)) (q (w 0x57c06381c7168e 0x2dba062c301012e 0x14c24686991c6a 0x426026801f0046) (w 0x75c2c18de50db1 0x24ec361883d13d2 0x42434c8921091a 0x247c00f802300a6)))) (q (q (q (w 0x8e3d28f16803f 0x1bf2029c6ff003d 0x2d4400a804d1496 0xc7c7a6801f008a) (w 0x2d4400a804d1bd6 0x11400f8a5100a6 0x4be14687fe8213 0x1145a8899d17ed)) (q (w 0x13437e83c7006a 0x12f20b5c01f0212 0x3bf4414817d8fca 0x184431488e71df6) (w 0x7c3818a5116a2 0x114029816b0ce6 0x2304234892082ff 0x21416341899df6))) (q (q (w 0x182c08a819d0296 0x3814241838f0b4a 0x15bc2b48efd0f32 0x239c0c480cf014a) (w 0x2d44026817f11aa 0x424381803514a2 0x14c0b588c10df2 0x239a0bfc045003e)) (q (w 0x3fd42b480cf0312 0x2944026817f0ae2 0x14c00f8703008a 0x6263b8892082ff) (w 0xa3c09f82d1060e 0x2d440268605014a 0x1140298efb11ce 0x7c08487030ce6))))) (q (q (q (q (w 0x64e31489488317 0x10347b1802d025e 0xa3c14c8385001a 0x39e33580e701be) (w 0x3bec308862902f9 0x28640de8188825f 0x20a477d812f0c16 0x52c04b854b1dfa)) (q (w 0x15a424185a5022a 0x62c0738e050ade 0x29445a8801511ce 0x7c0848703006a) (w 0x14c0268deb0ce6 0x2d6c073412f808a 0x4bc2b885690eaa 0x540268deb02fe))) (q (q (w 0x14c0228a5116a2 0x7c0848703006a 0x2482073c16b0df2 0x1edc47388d521c6) (w 0x10ec23585471dfa 0x1e84490412f8c4e 0x381406788e71df6 0xd45288b51025e)) (q (w 0x37ac07381090e06 0x13402280531bde 0x10ec71f4109803e 0x37bc08482571cfe) (w 0x1145a8804d1bd6 0x39e0738053003e 0x29445a88703077d 0x18a46bd4109808a)))) (q (q (q (w 0x42422082ff0c0e 0x294474a8f47002a 0x1345a880e70d26 0x2542084c045003e) (w 0x38c2468b6f210e 0x2c0c629864e81c7 0x189c3048569042e 0x14c0718cb30212)) (q (w 0x39c74a86930e06 0x294400a804d16a2 0x33ca00ac045003e 0xb7c43f401f8cc6) (w 0x3e0078452808b 0x20ea026c0151245 0x22ba029c6c50e82 0x28fc5d08a8d0522))) (q (q (w 0x169c026805305b6 0x411443c40539182 0x1b1c46082e71e3e 0x247454688611402) (w 0x5402980a71246 0x2a32029c5930b4e 0x169c026891d147e 0x287c214860681c7)) (q (w 0x21843f685d121b2 0x1844491891d151a 0x14c2d3801501c6 0x14c49d80e280a7) (w 0xb0a029c91f1242 0x325a071c1250246 0x1be40a540e7a10a 0x10c429c41098dee)))))) (q (q (q (q (q (w 0x1c4c01885090b62 0xc60d887750eee 0xc542a28e490199 0x2d5449040cd80f6) (w 0x6dc5aa863e824b 0x2404e412f923e 0x6d40fa416b888e 0x340bec09d0322)) (q (w 0xdc019816a82ff 0x3a44016416b8392 0x58425881899372 0x5c40f847308e2) (w 0x28341f9418b862e 0xdc019828703ee 0xfcc16781c88343 0x245a0d1c1a103ee))) (q (q (w 0x356a0d4cb550ae6 0x316c49141ab8832 0x247c361883b0f62 0x151c2a1893b120a) (w 0x2d5436e41b1810a 0x6d46908916836b 0x20f441d89e90f62 0xd0c1bc893b1d9a)) (q (w 0x542a18547010a 0xa5404e41b78362 0x139c240812e8387 0x474233845b005a) (w 0xf9c01c8e9d0346 0x1be41dc83bb076e 0xaec0ca8fa90df6 0x4be00a87010b3e)))) (q (q (q (w 0x135c27089751525 0x18fc41e8e6b13ae 0x71e49d86c3120a 0x230448885a90131) (w 0x71c01c80c51236 0x24845aa891f120a 0x4bc1f981eb050e 0x1c0415d801507aa)) (q (w 0x150c0598017036e 0x6c418b85470162 0x31669089108133 0xc5c00b8e0b0355) (w 0x11ba097c0990c56 0x6c621e81ab89ee 0x10ec0dbc1dd0c15 0x24c0a2800d07e6))) (q (q (w 0x2cc15d81a10072 0x18ac18b80171c16 0x3a5a059c0b10132 0x71e049800d0876) (w 0x73e0dd828703ed 0x18ac00b812f0361 0x295c0e1412f8132 0x6dc15d41b18c56)) (q (w 0x10f409789b90362 0x18ac0e780b10072 0x2c600b83170132 0xd405981c71371) (w 0x2643158e0b0162 0xb204cc317002e 0x12c4058c9b91a76 0x10ec03a847308e2))))) (q (q (q (q (w 0x5140af800d103e 0x5c70580990126 0x272049c62b062e 0x11cc03584d9142a) (w 0x24c01c843d0316 0xc5c00b862b039e 0xa240d140938132 0x12420c89b9005a)) (q (w 0x27414390b88167 0x2cc23884390072 0x1d4055817d0092 0x26418b801700d6) (w 0x6e40b5409d8126 0xa1c6f181f70322 0x62c0498317002e 0xfc40fb40ab8132))) (q (q (w 0x5fc00380950392 0x62c05580390872 0xc5c00b809d103e 0x1d6a003c0930132) (w 0x25c00b8095856a 0x1c0af881f0126 0x379a04ec099062e 0x57c6db809d0016)) (q (w 0x26400b8007006a 0x2b2454840078126 0x27648589151a42 0x2ae27f81a90a31) (w 0x1ec40558d211205 0x1b0c41e883b13ae 0xde4373409d813a 0x12d42548fef013a)))) (q (q (q (w 0x106423684e90966 0x184404282930092 0x51405880550c5a 0x241467a891e8093) (w 0x207c03a80490852 0x21418b801702be 0x1c31686110132 0x27600a8e788093)) (q (w 0x312059ca991879 0x316361883b0f62 0x39442d4872b1a41 0x240a062c0c5122a) (w 0x316062890b1b72 0x5c0248aff029a 0x184404c8085062e 0x24c003862d013a))) (q (q (w 0x36dc0af81c2800f 0x207a003c28f000e 0x12618b807502c2 0x11b481c84190059) (w 0x24e01b84d70392 0x13dc83b84b30dcd 0x394204cc41908da 0x24147a084ff1466)) (q (w 0x378c308862d025f 0xdc83b8ab300aa 0x4c12480170392 0x378c31581c904ca) (w 0x40e41488289051e 0xde404c802d032a 0x1e40248293001a 0xc5c00380c900d6)))))))) (q (q (w 0x19545764013802e 0x7bc308826d04ca 0x10ec20584291bc6 0xe414387011786) (w 0x341b8815f0872 0x32403580790526 0xad400b8317000e 0x1c00b83170192)) (q (w 0x39e40ca875a828b 0x5ae00a8b511c76 0x10e401c8227028a 0xdc40af80130876) (w 0x1e40248293001a 0xc5c00380c900d6 0x13802e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2804229396314603143186),(3,7416460411876467220631),(7,12101681162682389569604),(8,92367500042293),(9,626464763231289800500800987289),(10,2089179),(15,208915598581837),(16,37782916774043986510127124),(17,15384877325538365448218),(18,224855228514332),(24,846781816176880901284088234002),(29,8560244124936155218056),(32,864774695164502069),(34,9150269673678358126647),(36,65289410719601851901386905),(38,1794174),(39,65288857276735698156839048),(41,9150639025482987126908),(43,105561236906039),(44,12765570287405265018909),(46,1878117601235132469),(47,1035926878865449012),(52,900803493190180897),(54,1747605571018334267),(56,129758010237125),(63,116558635663509),(65,1144051209248342203),(72,819750801170038951),(73,172126804899919695749076020144117764187139913618260104),(74,4706088536082561945642440368234632),(76,626462949436732011685147541640),(78,136355080093915),(81,8560262138234816569415),(82,1053964373293850778),(83,16644636777),(84,131407411994782),(85,12544920997089587666964),(88,505137873709823067874733064348),(89,207264250765334),(94,1121525515335098537),(95,67103500542409780936212632),(98,9150566961833916497942),(102,9187437914944326279304),(104,27505866598602031528951835),(113,1396146674501689375),(115,8707921669112951423141),(127,16644374633),(128,7139717693908360624947816386887710),(130,105565331071033),(132,9408915925874414665878),(136,188021991727135),(146,138553096568925),(147,210015244001311),(149,6369374840931826283947951225266194),(150,76473339799272353967718547),(151,9150566961833916792852),(152,14094708658021329199135),(154,125731753507048062728749078),(156,9187437915495692705928),(168,2988579729715277037593),(170,1585318752055173145),(181,23112559528199867158288698859203533471820371165320),(182,7464199113295060448452635762343964),(189,102266259726501),(193,58035154640958701456261140),(194,126457259958377),(195,13909408033213174513710),(196,61662338072320388378099860),(201,1121523314097316009),(204,1139531116543770772),(208,574462515836017383675710931080),(210,31132717844412317951049746),(213,70125335413043445706031240),(217,58337459986447837324140680),(218,1711487719396319292),(223,616564566872638313234162720918),(224,8781695141206379913362),(230,38552277329681633377334761016601665689),(231,70126220802706440843501704),(232,6912983107),(233,1342132618984276011),(234,1139539913106489500),(236,1139540462862434497),(242,61151627481713099566846673508117258268),(249,1441257445150359612),(255,990909029164490907),(256,427412433102747384523873289462322477367314),(259,33551639448860288771932188),(261,563016480049340469),(265,11437445232199427612719),(268,8707921659766498492578),(270,1139531665762771132),(271,4612149940871758356539),(273,1499188),(275,869295345141883030),(276,11363460092572981403693),(277,229263878709330),(278,1657385142991847469),(285,130857655943341),(293,6369374840931826283947951359492114),(295,11806208974138999431207),(296,210015244132399),(297,1139531116745236628),(299,1589431),(300,15532451278127773425686),(307,9150575969589370847413),(311,1144045712696787135),(312,4464607518978239873094),(322,71335294196275858717909156),(338,98966449619093),(357,58337681405927365620785305),(358,1711436584051974189),(375,819738698890780713),(380,864791194214801465),(383,1148547113099509926),(399,8523382158137434161310),(414,1040445326933655747),(422,11437553315291949621273),(432,32946217245302501107204124),(437,112163139592379),(440,65289410719595254227607702),(446,1139541013624791229),(452,1135019818925662394),(469,23576414949485369715179550),(478,111613651992722),(485,1144019871287689398),(486,15906717853),(487,1711473424000327772),(488,9372022455321329320094),(491,126941897027983925494546497),(507,1076488967493869762),(512,188022797148227),(529,1720503713938792520),(530,127558852796623),(545,8117526769666905809044),(549,102762347536947974739910709),(551,76473265944732717058310324),(559,210023767457886),(589,193520355319837),(590,193520355352645),(591,186922681638989),(610,139650057699387),(611,1040442578087477443),(616,188023938105423),(617,1712331),(618,8560262139884420497544),(631,1585335794620014665),(632,14228103261),(641,188022797180995),(642,63477776521375401448882715400312422424),(646,229254751805507),(649,68726725296213),(658,8634062631925674623125),(666,13909390023763339698217),(733,188023401308239),(737,1697926886896394299),(738,27717001295),(742,17047478490),(744,17047478447),(750,1932095923363119136),(758,14905446649199556313122),(760,945824577873379282781309820984),(781,1612347497383387177),(782,12618036857314818203673),(785,126457260343401),(800,4612181473216847904810),(815,114852638899395477320933406),(821,16913375466),(822,3121521),(835,115461049885357062149365854),(836,1711436583582261301),(837,103366958052220979418218514),(838,193520355352608),(848,1396185707835744281),(849,69822948220969),(854,7140254959885410534031967268339736),(855,792358097817801353149326803000),(863,57495804275338517997267879484906291226),(868,13872496535614242856985),(873,8781695141206715596994),(889,14093884489946221781051),(903,3800475159739217780754),(904,213859441066002),(905,216058464321554),(906,22971951976621062603735068),(907,218257487577106),(908,7859159753297432445081),(909,222655534088210),(910,220457182003228),(911,224855362748446),(913,3088737),(916,3547457),(917,188572553150496),(921,186923151433748),(922,3449141),(923,217708402933788),(924,220457316237342),(925,222656205258780),(926,27716763730),(927,213860246470686),(929,217708537167902),(930,28253634642),(931,1657454962383061065),(932,13208364209916567371849),(935,3252501),(937,4612100385330925314068),(938,120960977551519),(940,23576045938027306682605586),(941,574473698252265855907775398024),(942,3514649),(943,3186971),(944,3219739),(947,3514715),(950,1693459025222631545),(951,128656686538949),(956,3449129),(957,1711436584052072507),(958,3186987),(960,574474000778877679640929181832),(961,1736787),(964,128657088569469),(965,810731500172943415),(966,3416373),(967,69827109437496),(968,100063678767145),(970,92367097372725),(971,9371950413122333425866),(973,3449143),(975,1121516718034165913),(978,3416379),(979,3431477246562343944222),(980,208924122628317),(981,1396151622572630041),(982,174277693636636),(984,3383639),(985,13624737989),(991,3383643),(993,113262651236535),(994,7969853728537095381128),(996,3187015),(997,3252551),(1001,13577704463740095545452),(1002,3481929),(1003,3514697),(1004,3187019),(1005,70730351788226114873450643),(1009,3449173),(1012,3468402262107453055001),(1014,3449175),(1015,579425458999721208910606745658),(1016,3416411),(1017,27985199186),(1018,71636677060415880300822680),(1019,11806488200064876847129),(1021,871538200808157821444433313815),(1028,3514721),(1029,1711436583984914485),(1034,3449191),(1035,3481959),(1041,1058466322244468931),(1043,59380809392201),(1046,3481969),(1048,11806208974139200823337),(1049,1121523314298650777),(1050,1121523315104096440),(1055,544987238132809760),(1060,7084387493899106459752),(1069,3137905),(1132,71939757092565227463319718),(1180,112161730027669),(1181,16644882537),(1185,229265087742044),(1186,25233924199),(1189,206716307038264),(1190,1071986469458452675),(1191,67103537305263849730162838),(1195,31132717844420014532444178),(1196,1040451924338966723),(1198,1711436585125814325),(1199,1720444884026351671),(1202,139104127639708),(1203,4058770142157375029321),(1204,2878034384807786717212),(1206,3383607),(1207,3088695),(1208,22972025781609006702493714),(1212,216059135492124),(1213,2878034374362090684444),(1214,7527140881267734954138),(1215,140203773485214),(1218,1589435),(1219,626468994619286449688080244892),(1220,139101912670395),(1221,1139541013624758459),(1222,139103053766828),(1223,2810197),(1226,23576857711881583510011934),(1227,11437445230550160171049),(1231,17046560871),(1232,3800380596242677555223),(1233,4464580473188065386516),(1234,140201558532283),(1238,1044962120968954014),(1239,1148545463832142019),(1240,235858666700892),(1241,131404995608734),(1244,112163139592373),(1245,9298217480572712231082),(1248,179775386009630),(1249,4685968424769855873062),(1250,3137879),(1252,4612109407375264800821),(1253,208915598630972),(1254,3088753),(1255,3383679),(1256,3137913),(1257,572023680042254392),(1258,1121523315305259177),(1259,3416405),(1260,4612231000715503796277),(1261,27808430166954960969039897),(1262,25703686200),(1263,139101912703165),(1265,4464526443738177142804),(1267,210015244476478),(1268,3416445),(1269,3121529),(1270,207266331197500),(1271,1531270607113986073),(1274,227057674633295),(1275,12618527809600202784822),(1276,128106796474565),(1277,210015244378174),(1278,1121513418693976233),(1280,3449209),(1281,209470387634268),(1283,16980582464),(1285,1585335794620129312),(1286,113262516822174),(1287,70729540009859990403473502),(1288,572013783833870409),(1289,25636626494),(1290,1071984270166646953),(1291,3121493),(1293,208915598319661),(1294,190221686366234),(1295,1144045712696926382),(1296,193520355319840),(1297,11585118262331840045082),(1298,481941791286378569),(1299,210562785624134),(1300,572013783028408382),(1301,1720444882952658999),(1302,210015244263479),(1303,1121524415018467525),(1304,207264250740806),(1306,210015244214327),(1308,8191345281054673428652),(1310,193520221249568),(1314,206716306726967),(1315,70124818809618394554597512),(1316,206716306726965),(1318,8781695141206379839646),(1319,13423149161),(1320,136903896236219),(1322,70126220762173494508462216),(1326,1711436584052072501),(1327,1540287703718445129),(1328,12544200348022960726041),(1329,7464199112387406844042631729889308),(1330,206716306628633),(1331,213310356422684),(1332,1071983718397690025),(1333,11363739320698083385380),(1334,208915598368813),(1336,11806208971939237896224),(1337,1071984270166810819),(1338,11437274092115052650518),(1339,77077802650524625250238646),(1340,1121515067961434281),(1341,1121523314298626201),(1342,1657384043480162352),(1343,1657385143260479561),(1344,25637666919),(1346,1585318750780399641),(1348,1121523314298724505),(1350,210015244607582),(1351,1121517267789979801),(1352,193520154091600),(1353,186923151433796),(1354,13577299093589848498217),(1355,1540282755110592537),(1357,1585318752055468057),(1359,441404446032191513),(1360,2810167),(1361,1720444882952659003),(1362,9371999958213980504232),(1363,3137847),(1364,4685896368825085386790),(1365,193520355475529),(1366,108202919607636519910039593),(1367,11363577186163292930073),(1368,66526762467401),(1371,1711436584052023325),(1372,563001636642324512),(1373,4612231013362907709496),(1374,209465488818270),(1375,4686036005156035477596),(1376,4686036005155095937084),(1377,572017633064190025),(1379,210015244574814),(1380,2892119),(1381,1711436584052023349),(1382,9298023804342151118911),(1383,1697925786243924028),(1384,194071923327032),(1385,210562785706016),(1387,93695551400730004187185207),(1388,1071985918628815018),(1389,572013783833788489),(1390,228706539601976),(1391,1720444884026400827),(1393,1477237859294978116),(1394,188029843783762),(1395,1071984270166532259),(1396,207266465562718),(1397,572023680512360539),(1398,628944270603904810635848564806),(1399,25233924169),(1400,76473192171275467036541083),(1402,38388006945207401260163094),(1403,8707912662465063354581),(1405,188574767890526),(1407,65288783480752204265234568),(1410,12080996517),(1415,11437274092115052650534),(1416,11437445232199628939305),(1417,14130777953352280350745),(1418,923343489412317364),(1419,14351972229807048187922),(1420,139103053717676),(1421,210015244214303),(1422,210015244181535),(1423,230905831211037),(1425,14094177263506634293307),(1426,14094177263506634424379),(1427,11585127268431583174682),(1428,167680758104094),(1431,1062978719441445059),(1432,119860995194963),(1433,10805797016),(1434,70124486750212318741995656),(1435,105565600006207),(1437,1724930339832782873),(1438,193528878317600),(1439,193527469031516),(1440,208915598770267),(1441,9187383865151929393302),(1442,38387379751426738602123305),(1443,60755311598650549368701076),(1445,1058472919582498986),(1447,188574633656412),(1448,136904634491092),(1449,3468303168071438483481),(1450,119860995530845),(1451,208915598762044),(1452,188025011920966),(1454,11806208975238712434729),(1455,1396176911138742319),(1457,1711436584051974173),(1458,208915598319645),(1459,193524851769424),(1460,25569468472),(1467,11806208975238779543577),(1468,1711466822836650043),(1469,9298230999067840258243),(1470,1062978718233239725),(1471,118761551593629),(1472,9298140916629932441796),(1473,14630756445),(1474,208915598368797),(1475,15704498285),(1476,819747501359243321),(1477,6936804533563573993620),(1479,116561655005265),(1482,9187528014428355788997),(1483,9371900858131054755992),(1484,1720444882952609847),(1485,14094177265709348806750),(1486,1004404981955256466),(1488,14094366416893698367582),(1489,1144019870682701883),(1491,14966989000),(1492,111229809516710255802687512),(1493,122609439637699),(1494,8781708636061336715426),(1495,1058468521871622306),(1496,2892123),(1497,213330758180923),(1499,819747501359702073),(1500,1540282754305286169),(1501,364816861537484828),(1502,188022797279302),(1503,8560293671679284551816),(1505,17047437407),(1509,9371810782839703584831),(1510,57491017589530227767376192838092308498),(1512,1785951),(1513,119860995285076),(1514,119858847801396),(1515,3763473600595984924690),(1516,96721149875535114131701816),(1517,22971951954095916701679640),(1518,25703497810),(1519,4685914399168258334775),(1520,15237506058024618016838),(1521,1724930340504117301),(1522,1270046982970499095),(1523,108211478923908868997890121),(1524,13577375652582879780905),(1527,1044962120566325414),(1529,572015983461122130),(1530,11437553315291949621270),(1532,945889565199456730109268525122),(1533,3137857),(1534,4685765762786892619801),(1535,3468357216764927860761),(1536,188572553150537),(1538,1541641414099589639752234892959762),(1539,210015244214319),(1540,235851553144912),(1542,1441187618913329177),(1543,2679109),(1544,13577299091388744867881),(1547,1585318751988457545),(1548,4686017990757257560120),(1549,229255355785283),(1550,109962438058089),(1551,13577857590525472792684),(1552,1720503715952058462),(1553,130874042257554358644932668),(1556,31133492661720353645772818),(1557,128657827389637),(1559,13624737991),(1560,83419239239165634297397269),(1562,1346600480524247074),(1564,756688303973269527),(1565,11806208973589243666463),(1566,188022797279254),(1568,14056842373115293614154),(1569,7139640941020871685211355779137560),(1571,14094348405790032511035),(1573,1720568580225597519),(1574,23019331640),(1575,1315105519970877477),(1577,102266125508775),(1578,229253677883459),(1580,1342130966160039973),(1582,544982288182976537),(1583,69825901248591),(1584,210015244181551),(1585,1531274456545533971),(1586,12765570287955625025562),(1587,155585995964444),(1588,14630772831),(1589,37782289463146641447387161),(1590,9187518980837935972488),(1591,188022796804115),(1595,1715923141249212441),(1596,188022796754963),(1597,1765480880367058974),(1598,14463967798671240970270),(1601,2804103279580172009500),(1604,1270064574820999191),(1605,23576414872910430543773720),(1606,1071985918628978861),(1607,138554371711148),(1608,66801121355896757796634760),(1609,10201079841),(1612,7748821409414953153040499568238620),(1614,6369414459848786694576364610297875),(1615,990912328102273181),(1616,14020939695025891532845),(1618,12544195844423333355545),(1620,1531273906789720089),(1621,139101912670389),(1622,3800349060048760324114),(1623,119997325042002836714872873),(1626,120960977592474),(1627,71032915230477703850606754),(1628,193524851785820),(1629,3468402263756049391641),(1630,6715299441656187068475),(1631,1121515067961442473),(1633,187473041522720),(1634,4685765762786825510937),(1635,463922444840378441),(1636,65289078637662383513960584),(1638,89464347867014655371427876),(1640,1004406083547381919),(1641,11437553318590484504614),(1643,8707921675710759395486),(1644,14094708658021329199151),(1645,4612181471566171217973),(1647,193520221249609),(1648,12685000875),(1649,25636626511),(1652,972894630386606238),(1653,66527030820920),(1654,139653682085999),(1655,231464245035078),(1659,616566079247609626062098907298),(1661,55012766304948031429550134),(1663,1121523315305283753),(1664,534845714274290528294783828104),(1665,4464580496830115758153),(1666,1540300897052647497),(1668,1396151622304178207),(1671,11806208975238511042597),(1672,1531292598890307604),(1673,1711436583985127484),(1674,37782990633099316534091817),(1676,986405429537317021),(1677,115461049714214774791553118),(1680,22951976982),(1681,188025011920918),(1682,14094348402495188885598),(1683,22951977030),(1684,188023401308233),(1685,7121298996997744017558),(1688,193522570068048),(1689,139649251500085),(1691,544971293200973849),(1692,1585318751585411097),(1693,58337681405931763935813792),(1696,210015244632155),(1697,130305551278274),(1698,995399983804268701),(1701,93700237206988899412795433),(1703,851279295821291666),(1704,1585318751585706013),(1705,193522570010701),(1707,1040442028197167250),(1708,76171108353383040204259500),(1710,1589429),(1711,15906611389),(1712,9372022478411073536182),(1713,3137883),(1717,38085258972482823352860702),(1720,105565196853305),(1721,70126184012814281074090120),(1723,127558852591655),(1724,1720475121737383995),(1725,100067236446375),(1726,69825565777982),(1729,1657385143260471369),(1731,24093122670),(1734,1058467972988494019),(1735,139641936584745),(1737,7708172375834577044036901709504594),(1739,13577366648683770683437),(1740,1711436583582212125),(1741,767592344971126034494074978376),(1742,1540282755110658079),(1743,14094852773211955413023),(1744,1148544913472151727),(1745,1540300898462031945),(1746,1139540462862434485),(1747,14094969866802938118191),(1748,210565000241174),(1749,1720444882751332407),(1752,878300893853974677),(1753,113263121064099),(1759,1139540462862295221),(1760,11476992165),(1761,71939757133108620098388130),(1762,11437553318590417379366),(1763,1711436585125765173),(1767,572008834420686870),(1768,25636626539),(1769,1585336896212131920),(1770,1711436583984963643),(1771,11363487116369903132708),(1772,11363757335096324431908),(1773,11437553315291949621286),(1774,102266662355071),(1775,139650056806441),(1776,131405465313438),(1777,70125113998057619821199513),(1778,130855440719981),(1780,534850852578098393427893010582),(1782,1135028616361025692),(1788,999919528095088794),(1791,563009333626634322),(1792,106663836426386),(1795,1121515067961319577),(1797,70126220762172394527023240),(1800,11437553315291882373142),(1803,1657385143260479567),(1804,1765472083737165854),(1805,16040845503),(1806,1711436585126027349),(1808,107212988154007),(1811,25636626535),(1813,860282098304696475),(1816,986405430141468826),(1817,8560329690579020873890),(1819,4612181473767006634064),(1822,1139541563380416668),(1824,869294245160394905),(1825,1067454278904684692),(1826,4464575990480903872565),(1829,121510733455532),(1831,66527030845496),(1832,1117012562409136213),(1833,1693479915003781176),(1835,117111478853813),(1837,1058459173606678686),(1838,1121513418693992617),(1840,130307833028780),(1841,14094348405793723768926),(1844,229256563884123),(1847,995412076083191954),(1848,161083554103324),(1849,1071985917353828522),(1850,7010591510957521100953),(1855,1040442027928903849),(1856,990909029164458135),(1858,7969952814327376576658),(1863,860287595661549730),(1864,6936804533563641110676),(1865,544994933439209513),(1866,1148547113099706558),(1867,8560212598639050645640),(1868,1053963273782206618),(1870,12215083159),(1871,102814740316309),(1874,9371900822391825875014),(1877,2080863),(1878,1144042963649233000),(1879,9372085536505458294971),(1880,75264229323048209081565344),(1881,572023680109625406),(1883,1148544913472184495),(1884,1891617409095147612),(1885,1058466873409495194),(1887,15705358435),(1890,139654889177183),(1891,196828018049131),(1893,139653682086088),(1895,8670969634170376511647),(1897,128658296529007),(1898,1071983718196240553),(1899,13872771297529086025832),(1901,15533212478833507164264),(1902,230905965428798),(1903,8117553791814291906722),(1904,4612231013360290168885),(1905,11585118262331840045098),(1906,116560715472954),(1908,1053968770869780564),(1909,534854176828936405283429826696),(1914,139654017630367),(1915,139650460450984),(1917,16913350765),(1918,1878139598783643834),(1919,129758144225455),(1924,105565196886077),(1925,58035080741394615225794622),(1928,208922913775676),(1930,6936804533563037032601),(1932,13208922725546104193088),(1934,959373385405841557),(1935,100067638714425),(1936,9371765743541136859193),(1937,103370979834307643737620538),(1939,114857324944414977490845822),(1940,1035930177400332346),(1942,9372062984418702459000),(1945,8191345281054807646370),(1947,100065759666233),(1948,1693453525650972776),(1953,8670969634721742938274),(1955,8670969634170376544442),(1956,1144028117624897718),(1961,11806672880635350573111),(1963,93699573304412208104112187),(1965,990909029164687507),(1966,76472712537900308336287896),(1967,103371643899063402742136914),(1968,139650259025979),(1973,14094456515275196383326),(1975,71939277558298949392384158),(1976,1062978718233223341),(1977,1711473423597674588),(1980,999919527558463685),(1983,1873567270283255867),(1984,1720477324451766366),(1985,1035932929870848162),(1986,1720480623255085150),(1987,13872771290930942517352),(1988,990912328102264988),(1990,122608030015637),(1991,959373384130732181),(1993,8117553799512148492474),(1994,1148544911861473449),(1995,990912328102264981),(1996,1482806),(1999,11585118260682169860122),(2000,7084387493899240202298),(2001,1540282755311919129),(2002,1135035763185762397),(2003,14094897809208229101599),(2004,7121289988698977624212),(2006,1482810),(2008,864793395117137981),(2009,1116998272919437369),(2011,136902687924377),(2012,1720477324451766382),(2013,7822284278442500808763),(2019,1720514708115996782),(2020,1860126296564482158),(2024,819754098429468729),(2025,129758144315567),(2028,103371644034197779305365586),(2029,103371643980144688172253238),(2033,96721887853441084459483196),(2035,1058466873409495197),(2037,12483567771),(2038,139652204838995),(2040,139654620708959),(2041,7379562422875380580415),(2042,1135023666812919866),(2043,113262651236539),(2046,576945347238037414244772921492),(2049,105561639608375),(2050,16912195669),(2052,1711436585058705461),(2055,113811936993429),(2057,1071985918628880557),(2059,70730646521755592515371100),(2062,127008559980710),(2063,841863306497923736609925775414),(2064,70730278001244872233148578),(2067,115459500160689885913268276),(2072,1044962120767660190),(2073,1720480622986649694),(2075,14094366420192233250910),(2076,7121258459103539544200),(2079,127006881996971),(2080,116560447037494),(2081,186926976696405),(2082,990909029500231833),(2085,626468692387858565428789289124),(2087,65288894170223845777285256),(2089,1139531116745236676),(2091,129758144372940),(2099,188572553052192),(2100,8560329690579893403816),(2102,1139539363350675613),(2106,10331041472471563173908),(2108,17114800252),(2109,1053955576194228371),(2112,1058473471284469929),(2118,1076474123549687954),(2120,1044962121841500314),(2121,1531958),(2124,562985691509088281),(2126,1144019868669952033),(2127,4612100382582213353492),(2128,1058466873409659034),(2129,27718041703),(2130,130306356609221),(2133,810740296265965623),(2134,93701122785877303921459262),(2136,7822284278447064383545),(2137,8560262140983932141704),(2138,2804229396314603225116),(2139,11474739607242592477278),(2141,4706088536082561923127191480320136),(2142,16913375389),(2145,93698835254475031614775334),(2146,130304208838818),(2147,38387453520365542636445737),(2148,71334740911058234872725699),(2149,12544470567849095217205),(2150,127558852665510),(2152,127558852665547),(2153,8560329692229160845480),(2154,1044962120969011358),(2155,9371999959316109574342),(2157,139654890078420),(2158,17047568495),(2159,1396215952123822142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5162e780150ba5 0x24c0a2417d8872 0xa246f1828f0c56 0x5f404c802d032a) (w 0xde4149800d0026 0xc5c064806b0092 0x1c1b8815f002e 0x6440d980388027)) (q (w 0xdc40af81448127 0x2d544864099800e 0x275c40480ab0bb6 0x4ba0bec83d108a) (w 0x18b404e846d081e 0x138426b86110c56 0x1e402a8099177e 0x1c00b83170192))) (q (q (w 0x2ac2d48cc28133 0x4be48589151ca2 0x2ac48185371a4d 0x20ec0be89d70f62) (w 0x31409786c3107a 0x2aa062c6110157 0x1e402a80ab9276 0x53400b83170192)) (q (w 0x4be009800706e2 0x29e41f882932175 0xc5c00b812f0c5a 0x4be01b800706e2) (w 0x5f60ca82891bc5 0x10f423984f7005a 0x5fe02480170c56 0x65421c8e970059)))) (q (q (q (w 0x7dc6f18179001a 0x2d4404e806b0092 0x5c18b80c900f2 0x11d20bcc17f000e) (w 0xb427b847f1ef2 0x2d4404e81790512 0x32403c8049025e 0x26400b8317000e)) (q (w 0x37b46b9412f82fe 0x5e65a8809d0ace 0x10ec01c82270129 0x4bc0af8093001a) (w 0x5c18b80c900d6 0x3120bfc00706e2 0x102c0bc817f0c5a 0x154024800d0876))) (q (q (w 0x24c009814d00f2 0x2641b8815f025e 0x5c18b80c900d6 0x18b40554049800e) (w 0x73c01c4093a166 0x5c18b862b0133 0x4bc003837102be 0x2d4404e90b28157)) (q (w 0x4bc02480ab0126 0x15403c814d0026 0xc5c00b80c906e2 0x10640064013800e) (w 0x5c0e681f68093 0xed41654093862e 0x1d40b08b468157 0x722062c007062e))))) (q (q (q (q (w 0x1462055c1dd0156 0x1b0c41e89d7200a 0x24ec482891f09fe 0x4be00985430a8e) (w 0x2d1c15d83ed1bc5 0x1bf20bcc007062e 0xdc136826b028a 0x1c1c0bfc28f0126)) (q (w 0x2d1c0af817903ba 0x1c18b812f00aa 0x6aa0c5c0130a8e 0x68e20c80390872) (w 0x7dc14381a9801a 0x5c0bc81910316 0x2d1c0af80c50312 0x1c18b812f00aa))) (q (q (w 0x2d545e885da82f3 0x245c2b98a3c8317 0x2114404818b121a 0x184404e891f0d86) (w 0x4c2a1854702f2 0x4bc02a8b47029a 0x246a097c007062e 0xa5409741799502)) (q (w 0x68405581a2825f 0x4c03580bb1c02 0x5c0fb812f06f2 0x6540168191062e) (w 0x2bb2055c0c51bc6 0x38f40b5893b1786 0x9942e88e970852 0x57c0bf800d04da)))) (q (q (q (w 0xa3c5a38093052a 0x6540c8802d0156 0xc5c00b81f71bc6 0x4c2a18547000e) (w 0x6a2049c12f018a 0x2d1c7d4829502be 0xde40038317002e 0xa4c14780948157)) (q (w 0xa24143802d0156 0x31418b80170126 0x11f42064093825e 0x1ac149800d0072) (w 0x246c4cf8fc8812b 0x247c055c6c31076 0x7ac1f983af02d7 0x52a0bfc7010c22))) (q (q (w 0xa440f780f107ce 0x25438085cd02fe 0xde418b828f0392 0x1ac14980bb013a) (w 0xeb41dc816a812b 0x254143822707e6 0x18441bc83170176 0x1034256821c812b)) (q (w 0x2547d48295001a 0xa3c7c1409586f2 0x2ec81c82930162 0x116c04a8189005a) (w 0x5c097809308c2 0x4c2a38007062e 0x18ac0be4007818a 0xec2634093800e)))))) (q (q (q (q (q (w 0x5c003862b0a86 0x18ac705800d0026 0x355c0038317002e 0x5c3158e0b0092) (w 0x24c0168007062e 0x1cca003c295018a 0x66a009c90b1ca2 0xee0fb81f50512)) (q (w 0x1264918cef1db9 0x14e43ac8003086d 0x1c7c3e684ff187a 0x2560a381448127) (w 0x3f1a058d0d10925 0x17ac3f940c5a1ba 0x51e2bc8154825f 0x1bba0aac08b1a41))) (q (q (w 0x22fa0b5cb251f42 0x964430417d8b5a 0xb020bfca2b0736 0x13fc598418b9746) (w 0x22fc1cd88e48343 0x6a62bd89048347 0x1bbc37685bd0345 0x2f2c5d18fa08347)) (q (w 0x3fb400a81a08357 0x284c4e28bbc8363 0x1e6c35041b38b66 0x6e651681b790c2) (w 0x24dc76281b71455 0x29cc86886d2836f 0x23bc0db88c88387 0x71e3398606836f)))) (q (q (q (w 0xf3a0dbc1b71101 0x736473887918ee 0x21e20ebc5ad1245 0x5448841db82aa) (w 0x1d22102c92303ef 0x1af456d42179b0e 0x19f430a82170b66 0x8766048864842f)) (q (w 0x16a44658015117d 0x2cbc76f42218b66 0x10245be802c844f 0x8e66af811b096e) (w 0x1b0a124c9ed0d89 0x2ba44a2424d959e 0x1a0461442598cfa 0x1fca12dc5fd0bf6))) (q (q (w 0x96a12fc7170bce 0x1b1a12dc08d1342 0x17a43f940b38166 0x84471e42618a12) (w 0x2a841624269804e 0x69c16b808b0c3a 0x9b62d487e884d7 0x9d669185bd15f5)) (q (w 0x16fc04480230269 0x8e069814f0726 0x4d62b9850113b5 0x2f3429c83ff08f5) (w 0xa2a0a7c5070b7a 0x32bc3a142798482 0xe7c3d885bb0a6a 0x25b40d382c1073a))))) (q (q (q (q (w 0x145a13dc2e51076 0x16b45514283893a 0xa8637f8922851b 0x149c29584b91271) (w 0x21ec54288f88563 0x2402163ca0f056f 0xb26498892b104e 0x149a167c07b12c9)) (q (w 0x32f446a42dd8972 0x15dc71b42df91ce 0x18a400842e589ea 0x1bb412e86f085db) (w 0xbf63cb856685ef 0x2392180cc530ca9 0x279a18bc8f1002a 0x348a190c5bd144e))) (q (q (w 0x402193c9e7138a 0x4062d68b1d05ee 0xca67cb8e9f0ad9 0x14e21a3c9dd1731) (w 0xa6c0e043518fda 0x7063088a15149e 0x23a446187ab10f5 0x2f0c16f435591ae)) (q (w 0x12e42a7853086b7 0x57c4b28189191e 0xd961858e4302ba 0xdc61858e431ab1) (w 0xa54006848b1759 0xdc41be8fa90522 0x18a41b280390d2a 0x27e429743658c56)))) (q (q (q (w 0x390c3338b190c1e 0x19c425c852e86e3 0x6ec1b88375991e 0xdc61858e430d2e) (w 0xdd61858e4306e9 0x7ac1f9814107a5 0xa3c15d811d0522 0x1c044b2837d1632)) (q (w 0x390c1b8836506ea 0x5041f943658616 0x7746f0815d023a 0x101c739860b0d2a) (w 0x340bd852f0836 0xaec7d48291052a 0x390c4b2837d1632 0x42041ba83650616))) (q (q (w 0x6c0fa417b86ca 0x356420684c70c0a 0x7d6840802b095e 0x106c016801b148d) (w 0x191430343658972 0x7e400d843b098e 0xd940fa802d0512 0x1e4039830b001a)) (q (w 0xad4149807b12ca 0x2cec5cc407382f6 0x231c46d85bd0a0e 0x7d649a887f122a) (w 0x3441185a304cd 0xb400d90390c06 0x5ec03d807912ca 0x18a431582950526))))))) (q (q (q (q (q (q (w 0x3d240b183f286e3 0x3d741334163806a 0x10343808163092a 0x1e400d90390c06) (w 0x19bc00681890512 0x26e41b8866b079a 0xa3c14882930616 0x58e314862b052a)) (q (w 0x18ac0b184bb04cd 0x6c81c41638c52 0x2dec0bd860100f2 0x12e4210866b0ce2) (w 0xb3c0bd43718c56 0x273c5d0892282f7 0xdd636182cf9076 0x1e43808bc303ea))) (q (q (w 0x5ec1e681890a4a 0x18a40b184b906e2 0xa3c148830b0c22 0x91403c836482c7) (w 0x12e41e6866f0312 0x5424a417b8616 0x131c30390d10d4e 0x7c400d81bb0876)) (q (w 0x7c6337828903f2 0x12bc25d84c704cd 0x91403c81f086cb 0xf341b2866f0312) (w 0x34185870502f6 0x58c03982950526 0x58c039866a82f7 0x141c190407382f6)))) (q (q (q (w 0x3120bdc91102c7 0x435c2148cef10c2 0x35720f8c28f0522 0x1c040f843218876) (w 0x35720f8c0730cce 0x12e425781f1067a 0xf343fa866e83e3 0xb9c04580b2867b)) (q (w 0x2ce44188cb121e 0x7c4039830b0679 0xe48188cb683e3 0xd9679b86c6867b) (w 0x1bc41b8c8611402 0x2cc19e814b071a 0x412c2e68bc303ea 0xa3c15a800d0136))) (q (q (w 0x1bc08982930522 0x1c04370830b021a 0x1c140f8908112ca 0x19cc752406f80e6) (w 0x2cc30586090852 0xfcc5e181f503ba 0x57408e814101be 0xa4414a800d067a)) (q (w 0x1bc15d8fa9051e 0xc2c0f889652102 0x1c04382837900e6 0x2a5c460406f8dc2) (w 0xd9441d87b110f2 0x55206fc1a11786 0x231c0098915131e 0x1d52009c0df10fe))))) (q (q (q (q (w 0xa5401c800d091e 0x37e2e88053203a 0x1924322812d0019 0x37c2b38e61091e) (w 0x78406fc6e10dae 0x14a096c2450322 0xaec03f85692096 0x1b5c039830b025a)) (q (w 0x1b84380870506f2 0x154009407f80de 0x183c21489f68027 0x1bc479186730742) (w 0x20ec4e787b10dda 0xa440fa80b306ca 0x4c5e182bb03c2 0x1bc1bc830b00fe))) (q (q (w 0xa3c380870500e6 0x20ec4e780c48027 0x182486686a680df 0x3e245e1804880ff) (w 0x2832024c4290816 0x12430781e70f8a 0xa446b08f490a92 0x1d4003830b071a)) (q (w 0x126035800d051e 0x6ec0f182cb0071 0x2f0c1ba891e8167 0x57c69d80df025b) (w 0x2cc1488611051e 0x1c0437082930092 0x4c03987050616 0x2e40f740df86f2)))) (q (q (q (w 0x37c01c828707e6 0x1b8414980490166 0x1c14009830b0e02 0x12615a807306f2) (w 0xd401b831f0259 0x3414782910092 0x1c04382806b0526 0x1c0398611214a)) (q (w 0x423486b40498026 0x2f0c16740b38c0e 0x247c7c480a70d86 0x3414880b30816) (w 0x37e05386c28173 0xa3c02490a50171 0x1cc03a806b0526 0x1c0400980070e0a))) (q (q (w 0x34047fe40498dc2 0xa5405c81ed0a92 0x3ea414783cd214a 0x1c0437080490576) (w 0x1c382837900e6 0x30a024c30b0026 0x7ac0f4833d027e 0x123c5a5406b850e)) (q (w 0x38ac0a083d301e6 0x1b8408e806b07e6 0xa4414a800d0e02 0x1d415d8fa9051e) (w 0x1244b2866902c2 0x4e18583790026 0x12630381e10c1d 0xbfa035cb8f0bb1)))))) (q (q (q (q (q (w 0x435205cc6930602 0x9140cb412d884a 0x10ec20d846a827f 0x65e2f2850c8323) (w 0x6ee2bb8c411681 0x78670e8a171a21 0x243c4818b8f1ba5 0x79e2d68abe83c7)) (q (w 0x68466f8ac914bd 0x21c20f5c8f31206 0x7be45188b91976 0x21920f8c67d1a81) (w 0x111c85941f59362 0x2d0c0048de9006a 0x151c00b862d1dd6 0xad66008d28850f))) (q (q (w 0x14aa165c5731231 0x28aa08dc0770236 0x12bc24842cf97ba 0x194a180c64f0caa) (w 0x2fba18fc64f09be 0xc1473a43758016 0x304442d8ade860b 0xe16272814486fb)) (q (w 0x155a034c06911c1 0x1d464843879ac6 0xe5e2d48cc68727 0x22d21cecda91ba1) (w 0xe7e5ea85b3002a 0x176210ec21d1545 0x3c520a8c5db02a2 0x1c8c51043ad8622)))) (q (q (q (w 0x3ba454f43b395de 0x141c48843b5917a 0x225216fc2df076f 0x22fa1dcc88d14be) (w 0x329445643bb8a0e 0x228a1dfc87b1226 0x243a020c78b0082 0x1a1411642cb8596)) (q (w 0x2cc20583288783 0x2ce00680150332 0x169c2b387b3017d 0x2d140bf8886878b) (w 0x7406580851156 0x4b430886cf0c52 0x261c20382970cae 0x3ccc00685a70836))) (q (q (w 0xa94075804d053a 0x1c140b282530522 0x149c74c80e501d2 0x59482740eb8b26) (w 0x2bc074870501ca 0x149c74c82a5015a 0x2b612982910b26 0x308443088151d8d)) (q (w 0x2d0c3d985670b4e 0x3ac0568297154a 0x39407482a502ca 0x5429382531d32) (w 0x1342c987050522 0x219440482c6815b 0x287c27086071842 0x159c2d385d1028a))))) (q (q (q (q (w 0x5474c80e90f66 0x151402685930e0a 0x3ae05685410d9a 0x1f603e8d4f20d9) (w 0x15140758199053e 0x24741488593015a 0x159a056c70511ce 0x3a643d9875515e2)) (q (w 0x149412985410b26 0xae41c140eb815a 0x41ea096c1170486 0x1f458a8243996a) (w 0xacc2c98f97054a 0x151405681990e0a 0x2a9214fc0eb20a6 0x3d6c149828f0166))) (q (q (w 0x9040fc8705002a 0x12bc33782450da2 0xa7c37381991f2e 0x6c05686cd0b26) (w 0x3ac82985410a8a 0xa94121807c8167 0x12bc82985450166 0x6647cb829f0dce)) (q (w 0x1f62c980ad01d6 0x1a9c1fb80332061 0x29cc05840ad89be 0x20c77b40ad815a) (w 0x1fd4058c07d002a 0x18a433783cd0d9e 0x2d4400a84af015a 0x1ca40f940b380fa)))) (q (q (q (w 0x36942418d5c81d7 0x1f45a886290162 0x357458a40b18166 0x1c1405880ad0906) (w 0x5404180b30dce 0x3692058c07d16a2 0x3e22059c029079a 0x2c403e80150106)) (q (w 0x1b9c087856c83e7 0x2c605881f3079a 0x2e5a087c4af089d 0x7ce00a807d0106) (w 0x224a121c30719fd 0x293c47390dd06fa 0x2354491829f91ee 0x29ec7db8ef68573))) (q (q (w 0x1f45a880150106 0x13414f88d4858f 0x2c4163807d0106 0x3b214fc705002a) (w 0xd484880b3052a 0x160486b82011156 0x2343d285eb0b0a 0x874214842b011e)) (q (w 0x6cc1ce885f17be 0x23dc06285b309ea 0x230431488e7120a 0x154438281ab123a) (w 0xa7c00a80831246 0x1f405882c716a2 0x5403e808311aa 0x13a059c07d0f06)))))))) (q (q (q (q (q (q (q (w 0x3bac04a85691fd6 0x20c51789590d9a 0x340588309002a 0x1f45a882990536) (w 0x43c056404f8166 0x159c21282fc812b 0x20c0278705012a 0xa3c03e8b51002a)) (q (w 0x102c17e404f8166 0x6f40068193219a 0x13c00e829b0c52 0x5416380b30532) (w 0x13e058807d16a2 0x23542d984f50439 0x20c49188e711ee 0xb1c2b8807d002a))) (q (q (w 0x5415c4095809e 0x25638280948163 0x2c2059c70503e6 0x35741478e330876) (w 0x2d4400a80830526 0x3b603e80b30e0a 0x20c07686270161 0x1f43828b51002a)) (q (w 0xaec14a8e6e8107 0xdfc04181950626 0x13c4c680950166 0x120c056404f80fa) (w 0x5486d407d802a 0xd43ed4083809e 0x8f40cd40958012 0x1c22056cc6d14aa)))) (q (q (q (w 0x33fa058c04f002a 0x2c2059c545063a 0x3a12076ccff0632 0x25604a856f077a) (w 0x22d2087c1b910d5 0xb120cdc8a30736 0xbac45c41b3954e 0x106020886d113e)) (q (w 0x2b631483070159 0x1c5201dc3750075 0x22c0d941f38b0e 0x16cc46082d90dda) (w 0x54455887921ba 0xec0ce80151246 0x2cc00d80b10632 0x18a404180ed0a82))) (q (q (w 0x2c418c803b037a 0x3b42a0801b0c52 0xca201dc0830166 0x77415d8d5d00fa) (w 0xa241f78e4b00fe 0x13ec86441b3802a 0x1ec291802d12b2 0x287c02441dd9c96)) (q (w 0x77429784070ace 0x392c00a800d00fa 0x6cc0fc8295032a 0x382c3358709039e) (w 0x150400d803b0626 0x5431480b301da 0x248201dc083009e 0x16cc610407d809e))))) (q (q (q (q (w 0x21344e7892301db 0x3bec03e86db0367 0xd0c00a803b009e 0x7768018f0a839f) (w 0x3b6c416844d0d6d 0xe8443088631b9e 0x13476980ed11ee 0xfcc139808b1df6)) (q (w 0x2e7408583d30fde 0xa5414885a70ba2 0x1ecc2b3856d0eaa 0x3b600a88c110f2) (w 0x13ec51c900f0ad5 0xb424190c9174e 0x3d6c2978d19001a 0x1d6c0ca8e4b01da))) (q (q (w 0x1e7c147801b0cd6 0x20c01d870913fa 0x73c1498015009e 0x42e57a804c81db) (w 0x3b2a0cac2171235 0x63c0fc41cf802a 0xa940068289002e 0x3a6420d89390096)) (q (w 0x12e293852b083e 0x12c2b881b30db1 0x3bec0e785410e12 0x13c076807d002a) (w 0x239a025c0830076 0x3bec0db808b0216 0x22ac18e88790632 0x12c18388c10626)))) (q (q (q (w 0x23da025c04f002a 0x3bec1648ed31586 0x18b400a804f00fb 0x12e01d804b0c22) (w 0x3322041c1570bbd 0x107c49c40ed80f2 0x392c293852b1d32 0x5260a489ac8217)) (q (w 0x7520c7c37707e5 0x13c2c9825300ee 0x350c32641b38a8a 0x15dc0f341cf96f6) (w 0x73e3d981ce83cf 0x14aa09cc01d0271 0xbda100c0770b2a 0x61e41d8187139e))) (q (q (w 0x1da410ec7c9086d 0x1764200815b0986 0x8f65de8a930bb6 0xa261d38b5f0de9) (w 0x293205cc23b0171 0x27d214ac0390d2a 0x28c4363429b89fe 0x420414a429f89fe)) (q (w 0xae65448708852b 0x244a163d03f1695 0x31ac47142c98b5a 0x243448188d110ea) (w 0x222c17188b885fb 0x21ca189cb8910e2 0x3f6c29d8a5f0116 0x14404d43759ebe)))))) (q (q (q (q (q (w 0x29fc54a88e080a3 0x66e0cd889e86ef 0x241a1becacd126d 0x311c794439d877e) (w 0x18545f343bd8dda 0x9b6283826c877f 0x19f46c143c78aee 0xf2648c891311ea)) (q (w 0x63a1e9c5a9122d 0x2d74437418f8616 0x33321efc87110d2 0x2404d42f585ea) (w 0x3ce00480f28137 0x3c2077c00901dd 0x2404040f18012 0x20606d800c8013))) (q (q (w 0x95a006c0e10019 0x1a4c32640db9cfe 0x2e634980b881c3 0x9320c5c2bd0315) (w 0x1b0406f424d8b06 0xf8630a896681bf 0xcf21f1c5b31b9d 0x17c414f433d8016)) (q (w 0x96e047825a853f 0x49e2dc81270bb5 0x1c2a1f2c9cf1639 0x431a0ecc59303b2) (w 0x2d421f3c2e90736 0x5c3d943e98f3e 0xe0c038823f03f2 0x94c7c98965025a)))) (q (q (q (w 0x13c0d9859320a6 0x4b62a28201063a 0x34a20d9c5450da9 0x8062bb85a90e56) (w 0xe5a11fc67d07cd 0x1d540a242538ae6 0x95c6c6848f084a 0xe5e2a28db08707)) (q (w 0x20ca09cca7b0271 0x27ac6cc43e78612 0xc35f43ed8d86 0x1fc4283814f18de) (w 0x53e41d87b1107a 0x23521f8c5c71b3d 0xa4445543f7852e 0xede00a83b68823))) (q (q (w 0x28d2135c26b11ed 0x27446a04413954e 0x13141fb44178d8e 0x109e52288c08833) (w 0x812215c57f16c5 0x3b2218c5b30b52 0x10a469344358622 0x16fc044853a8873)) (q (w 0x18ec6ff44478a0e 0x11362bb85070376 0x2852227c0111145 0xb8c44f44518c52) (w 0x1dea177c2ef10d6 0x1a0470c44538af6 0x115e08b834088ab 0x3842166c5770599))))) (q (q (q (q (w 0x116604584291aee 0x9c222dc42f1771 0x3062138c615085e 0x327222ec6830b82) (w 0xc5a000c0670002 0x1f218bc5a90b66 0x184c6814461949e 0x151406680ec88c7)) (q (w 0x1ec469140cd862a 0x2c4c14640ed8fbe 0x11963818922851b 0x6ca233c31b0365) (w 0x19645a044698612 0x248437f90dc88d7 0xcc0a28eb688db 0x113448e446f806e))) (q (q (w 0x54236891117a2 0x11b436b8efb21ba 0x11b669988d4889b 0x193c32984df0921) (w 0x89c7b88e4a88e3 0x1dc4b28986844f 0x3572239c52b0a4e 0x2ef223ac28f21a6)) (q (w 0x2a4c20785d90146 0x49480b89208147 0x241223ccbc31df6 0x68443087e30a32) (w 0xa44692447d824a 0x230454b87ed10c2 0x6841478bc31246 0x151c23a8b5110f2)))) (q (q (q (w 0x2b1a23ac30f0daa 0x11f65e1891b08fa 0x248442f89e90369 0x6d61a183671a4a) (w 0x11dc3f885571221 0x3704692865310be 0x2e2c15d8291048a 0x2f0c0d0830f036a)) (q (w 0x2d44092892308f2 0x2d4423e8055051e 0x1c1423a86271246 0x21e47d188c0836b) (w 0x91643087ed18d2 0x1c22187c5470145 0x164c37341b5836a 0x11c6005847088eb))) (q (q (w 0x14ac29682390841 0x1d540a285668473 0x11e64f48d988843 0x11f627685ab0bb1) (w 0x11fe7998c2b0ad9 0x120620d8db10a59 0x122620a8c0f086d 0x320a1fdc3fb18a9)) (q (w 0xaa415682e902de 0x3642a986f285d3 0x1ed40178685139e 0xe548048b5d18b2) (w 0x5bc0c68a5d01fa 0xbc0e987f28927 0x19c229851101b2 0x1d7c24982a705d6))))))) (q (q (q (q (q (q (w 0x299c3b987850e9e 0xba401f873b0e6e 0x3b8c650878d069e 0x288c07e895d094e) (w 0x27a452e87a5072a 0xbae0928aca85d3 0xbb4233841321bd 0x2cbc12b88c10742)) (q (w 0xa8c4e589111e22 0x15c46e3865700ba 0x114e4f4834f0dba 0x38440d681af0411) (w 0x21846448ee30f36 0x23047dc8b270742 0x23da0d6c34f064a 0x1df40d68e5d042e))) (q (q (w 0x286c5d980110ebe 0x1e9448d899f16ae 0x1b742c489cb00ba 0x114c4f4834f0dd2) (w 0x3620d6c2e911ce 0xb64434402f805e 0x36615182ef110e 0x1320a4c4250291)) (q (w 0x1b5c17541ad835a 0x313a0d7c1ad13d2 0x2442104c2311ce2 0x27a40d682d99016) (w 0x544f482d8835b 0xba66d981c485b3 0x3162175c1ad123d 0xd3c1968f9f04aa)))) (q (q (q (w 0x288c01781d284ab 0x74c125402f9dc6 0x95a0e9c3a3074a 0x3c9c48c8f21165e) (w 0x16c3f9802f03a6 0x1d443c280010a22 0x41c38e873b0eca 0xc9415382ad05e6)) (q (w 0x2d5c3d2878d0546 0x371c25386571436 0xb6436b86dd0ae2 0x4aa017c9e9069e) (w 0x63412a804702de 0x1d943b987850fe6 0x1e9438e873b0412 0x1b742538a1b16ae))) (q (q (w 0x11e4f48dc7069e 0x3e7c12a816f1869 0x2d5c3d2804701fa 0x27a41a786dd1436) (w 0xa8c6ef82eb005e 0x363c627402f85b2 0x9542aa87730fe6 0x129c2bf873b0f0a)) (q (w 0x2d5c50d86dd1b8e 0x1e944f4834f05b2 0xbcc48f4047805e 0x1cec3a887850002) (w 0x11c15382ad0e3a 0x174287802f0afe 0x1b745ab8a1b094e 0x1e344f4834f1b8e))))) (q (q (q (q (w 0xcf2000c1ad0f4a 0x89a017c48f0eaa 0x2614023c29d091e 0x41788adc80bb) (w 0x4ae128828081fb 0x3320b7c41b0a59 0x95a0c6c01d0e0a 0x16a45a941ad9b86)) (q (w 0x239c1e3887883a7 0x195c07042098e06 0x1fc42ab84771682 0x5642ed880313d2) (w 0xeec11088b90aee 0x1c0c22880150412 0x5448888790d26 0x2ffc7d688b28413))) (q (q (w 0xf4c464850703a6 0x21e4104891711de 0x6743038429002a 0x1bfc38184510c12) (w 0x2cfa0e9c6290d26 0x82629c87ed100a 0x181c214801517a2 0x49437481b10d26)) (q (w 0x2cc37f8833002a 0x74e0e98629063a 0x89e58290c50c9d 0x5ae0d18a5102d5) (w 0x3b6631808d01d9 0x234446e8d1311a5 0x9566268d268497 0x472140c61f14fd)))) (q (q (q (w 0x2060ae8f8f0102 0x5ba156c0071125 0xb666ae816f80f2 0x5ba156c7910559) (w 0x278a0b7cd5d0a86 0x3222175c5010ae6 0x3ee195833101f6 0x1c7c6a987dd029d)) (q (w 0x23441d486830cee 0x1bc437682f711a6 0x202441d89cf068e 0x9ec11e414f908a) (w 0x237c11ec0590222 0x227448c82cb121e 0x275c0d08bc3029e 0x20ec3d8883d0fe2))) (q (q (w 0xa4436388451012 0x11240b7809f07aa 0x53e46082ad000e 0x9ee17b8b1f0a09) (w 0xa4c6ae813f01cd 0x2e82073c2bb0522 0x273c148813f8b66 0xab449186c71076)) (q (w 0xde472081d48597 0xa7c3e6843685df 0x16cc38f84010a72 0x273c77289f50a2e) (w 0x7ec07d429f8f62 0x19cc39c864f0eca 0xe844af8bf513f6 0x15440988cd9053e)))))) (q (q (q (q (q (w 0x234207dc96d139e 0x1b8414880fb146a 0x273c16582ef0ae2 0x20f441d89d70f4a) (w 0x248c00384490d8e 0x3ee15688c1029e 0x24341f285b304f5 0x127c20a429f939e)) (q (w 0x393c6988a9307fa 0x1cfc3e0883d13ae 0x4c442288091896 0x20ec4e7896d19b2) (w 0x129420a41318d8e 0xb2e4eb851707f6 0x2652178c131053d 0x20f44b68cd907f6))) (q (q (w 0x20ec14d89cf163a 0x112428d84a30d8e 0x1b1c41e89d709fe 0xe9402a80e6874b) (w 0x3fd2073c4490262 0x39c14f8a350522 0x20ec4e78a0107aa 0x39e36388451012)) (q (w 0xcb42d380cf0ad5 0x15c47fa83a1068e 0xbc4363883d0f4a 0xd0c4dc8367090e) (w 0x20ec1ea844901ce 0x1b1c42288091402 0x28041ea82f081cf 0x1b1c42288091076)))) (q (q (q (w 0x4c46e88fa48263 0x1b1c41d89cf01ce 0x27c224892301f6 0x23041568007061a) (w 0x2432073c16f029e 0x68448b889b047a 0x20f43f889d7024a 0x2114404883b0f62)) (q (w 0x92c36e83d301f7 0x4c641e89e9024a 0xb2a0a7c7fb0a75 0x53a012c0250f8e) (w 0x68407d8a6d06a6 0x1ec441e89e9024a 0x4c442288091076 0x945e940fb864a))) (q (q (w 0x1b6453683530cc6 0xc9409880fb07a6 0x20f44f481250342 0x1b1c00a83d51f5a) (w 0x5bc003809f0892 0x1c0415688c101ce 0x257c469402581ce 0x39e3768aeb02fa)) (q (w 0x21e207dc62b0529 0x2184098c7ed08b6 0x5f61718892829f 0x244c43d808b04e9) (w 0x21e41358892847b 0x224c11f88aa8497 0x22a211fc91b11ce 0xc74143426b8a0e))))) (q (q (q (q (w 0x23d2143c923047e 0x229214ac91314be 0xa542b98cdf17c6 0x219440482871fb2) (w 0x1fb40d0853b010a 0x248c5e18e6310c2 0x217c0aa827a850f 0x1d141d487eb1006)) (q (w 0xa562838d7d0fe6 0x1c5c58e82f70e85 0x74414a85e717c6 0x3b6076850718be) (w 0x19a0e8c80504f5 0x5c415382ab06be 0x1d0c39a874f0e2e 0x284c17b81d1057e))) (q (q (w 0x305c62141d1811a 0x27a44048b65059a 0x4440e8885f10ca 0x141c2818d051a42) (w 0x402088c577052a 0x201443086dd059a 0x4443f587ed13d2 0x15042a288730aee)) (q (w 0x6e447341018a1e 0x6e640480a28223 0x24520e8cb1714cd 0x9ee7f885a9002a) (w 0x262408b836b0715 0x1d542978cd10906 0x2c0198e4b0436 0xa565c386d88437)))) (q (q (q (w 0x38c4725821112f9 0x2614074848f0eaa 0x54383429f875e 0xc642408460854f) (w 0xa9e00a82a70636 0x20f203fceb100fd 0xaae48f86c71286 0x5401982a700fe)) (q (w 0x1fe09e83f305a6 0x15c436882d30555 0x35ec18c8706854f 0x8d41f982a700fe) (w 0x16542c8836912fa 0xa442b885931c96 0x4f41d780e90066 0x544c2829f052e))) (q (q (w 0x36c406083f280ff 0xdac4be8027046a 0x120c29785270436 0x4f403f875508fe) (w 0xa444c2800b01d2 0x14b203fc29f075e 0xfcc02880b7015e 0x1dbc1b482970296)) (q (w 0x8d414f80350ade 0x15a42c8897d1bf2 0x2be1d780e900fe 0x2de4998ec5107d) (w 0x2024363827b0bb5 0xa5442988571402 0x38cc23040b7816e 0x542a086cd0096))))))))) (q (q (q (q (q (q (q (q (w 0x2dc7e8891e8183 0x5340af80950182 0x2942b88593015e 0xa7c03f82970ad2) (w 0x2c07480150522 0x27a432f407f930a 0x1bc40cd86c7107a 0x2567d986ed1a36)) (q (w 0x25445a8ee111e1 0x25648f8fb313ba 0x24dc37889d11491 0x296459837d11de) (w 0x247c0528b870129 0x2965b48294812b 0x169c76285690ae2 0x3ecc074811f012a))) (q (q (w 0xa5c00a807f123e 0x3dc41238cd0812b 0x123c3aa8e4b0422 0x254057c9851d9e) (w 0x2de00a8f6a812b 0x2dc1108a2d062d 0xa5442689cf1246 0x15c414b8921002a)) (q (w 0x3a4057807f0ad2 0x86c0138db08183 0xd42af876f0a5e 0x40da01ac0af130a) (w 0x15c414a884d139e 0x15140db80350eaa 0xa5c2d3892300fe 0x2bc0608015012a)))) (q (q (q (w 0x1ea423f8526806b 0xd405b885f13d2 0x3a406085a7052e 0x2bc03f89850016) (w 0x15a414b8052806b 0xd436b8593009e 0xd614880af01d2 0x472029cad11555)) (q (w 0x409c45a407f80ee 0x28844b48a7c812b 0x2be41588050c3e 0x2de6d58aa719a5) (w 0x21ec48983c71185 0x44413682048183 0x545e840e991ce 0xe543fb83de827b))) (q (q (w 0x43c44f415f91aa 0x76c460410f9146 0x6a0dbc9110337 0x108210dc0ad1cba) (w 0x35ec86642218b26 0xc447484235806e 0x2de0d380b684db 0x1e458c86e504d9)) (q (w 0x55c0a9816c84f7 0x169c2b58bc282db 0x21cc84c88e0853f 0x2ec40a342a79176) (w 0xcc0a2414780b2 0x10344c242ab806e 0xafe8338a5e855b 0xb2e40a87ed077d))))) (q (q (q (q (w 0x86a171c9cf1459 0xa64056421b8532 0x1f8c3f681b8815b 0xbc642988570373) (w 0x10d20a2ccb50289 0x5e00b83110726 0x2c642c9820f08e1 0x4c373420f8b36)) (q (w 0x2744073431186f2 0x19f416440e78d86 0xc6e38280a68593 0x9c218ec7011245) (w 0x16cc382891f0cfa 0x3e5a138c91b11ee 0x259402e81d9090e 0x24640cc859300ee))) (q (q (w 0x1ec45718d29081e 0x1b0c421883b0faa 0x9c449a89011256 0x17618d87010e0a) (w 0x246c2a88bc304b1 0x229402f82808333 0x23e433e8aea83b3 0xfbc1f58b3484e3)) (q (w 0x1c040cc435386f6 0xd4c77b4199863a 0x2763808705013a 0x8b435c87870255) (w 0x20b44e783a30e7e 0x20ec4e985b90b6e 0xbcc3518c191086 0x234c27a867d0d92)))) (q (q (q (w 0x244c48a88a910ee 0x8a4095435391ea 0x19f427a88f88453 0x1e1c11486b50d76) (w 0x301c58d8ce30e7e 0x19f414042298d46 0xbcc439887b06cf 0x210c416878d0452)) (q (w 0x1b0c41e883b139e 0x233c1b388d68453 0xbcc11481d885e7 0x247c3618843105a) (w 0x164c04e86e70cae 0x6c382831b07aa 0x3cb204ec31d00ba 0xdec1f5862f166a))) (q (q (w 0x1ae432b82730dce 0x15c4431882d14fe 0x13d433e8a110dda 0x23f449389150b5a) (w 0x16b455841d98036 0xf540cc83528453 0xc7402e809d03b2 0x17638087050636)) (q (w 0x2762c98fe703a9 0x3abc32b81990791 0x20b404e87010e0a 0x1741b686c31086) (w 0x8a413841998636 0x2740cc85711222 0xc6c18e805d06da 0x20b43a38eae8333)))))) (q (q (q (q (q (w 0x1bb450888630ae2 0x249c48a867d0b5a 0xdb404e819911fa 0x1c1418d831d00ba) (w 0x16b4508405d8e02 0x39c47e8927122a 0x2b4c22f409d8ae2 0xabc1f9814d1786)) (q (w 0xe477f828504c6 0x194c3398ef509be 0x15c423a87010c9e 0x1741bc86e71632) (w 0x666186871881cf 0x247a04ec2c90139 0x34944308a011f0e 0x6c81c8923013a))) (q (q (w 0x83414781c90332 0x83c58c80e7046e 0x1c0438284750dce 0x17414883790636) (w 0x1ec2a7852a813b 0x50411080f281cf 0x10240f4818f1e92 0x357474e852f0186)) (q (w 0xeb4186816100fe 0x1ec14780e705de 0xa4404e86e112ca 0x1c14380805d06f2) (w 0xddc53f888c80bb 0x65c4b68ad6813b 0xb42073c83d1076 0x6c05a84510df2)))) (q (q (q (w 0x6f412180db0f02 0x3ce31483071b42 0x2420a0c2ab0df9 0x10ec180809184ca) (w 0x1a4c3048607087a 0x150465f418f802a 0x7662098bf48393 0x6e643081b910c9)) (q (w 0x2e620f4cdb11a85 0x90a110c5ad15a6 0x74c0c742298a96 0x98e17b8150831f) (w 0x297467d82e31099 0x248c2c1843103de 0x16b47c041ef8546 0x244412284111246))) (q (q (w 0x3e8a132cfb71246 0x21e44608b99138a 0x99452888d50862 0x99628789231f6e) (w 0x2e64820830f203d 0xa8c31685830862 0x6bc42f88030fd6 0x1a2442987e30a1e)) (q (w 0x6be46a82651246 0x7be1328fb703dd 0xf5446080ed1235 0x16b4132858303de) (w 0x143c0d78a511222 0x143c3c440ed9246 0x99621d898483df 0x91437686730c0e))))) (q (q (q (q (w 0x24442d6862d1f6e 0x248c28781af14a2 0xa7471940ed81da 0x9142a381b8835f) (w 0x294421886270b06 0x3b436b81b51bba 0x7120dcc50f1246 0x19cc3048301042a)) (q (w 0x10ec0dc86ed053a 0x377452881af087a 0x143c21881ef036a 0x189c07689230dae) (w 0x273c4018262835f 0x1f7c4eb823106be 0x298409a81e1213e 0x160c43c80d900c2))) (q (q (w 0x177206cc5ad0a02 0xe9c1d48bdb1776 0x1994331835f10ca 0x2afc56086ed1386) (w 0x246c33e81a7016e 0x36404f889305ae 0x160c0da88c11156 0x2d4448885ad0dae)) (q (w 0x6bc07689230a1e 0x294451a88d4816f 0x36649188c10a1e 0x219440484311555) (w 0x2dc2c188f701b2 0x113455e829481b3 0x4d62c181f481db 0x1bc446083a11f59)))) (q (q (q (w 0x16b409a89230b5a 0x160c50141a79246 0x25ea0d7c9230b5a 0x23044558b1d16ca) (w 0x1b641198683003e 0xbdc0d785830dba 0x248c2d681350dda 0x36448880b7034e)) (q (w 0xfc07c80d6816f 0x4d609a817881b3 0x1f0a0bcc28f016d 0x69e31481bd219a) (w 0x8a404b80b50131 0x69c16880db219a 0x33fc0de86290e12 0x5e420c86d7060e))) (q (q (w 0x2f8a04bc0b70a1e 0x1a241fb40998b06 0xfc40f88092834f 0x1f8c3f689f51952) (w 0xbdc0d38853109a 0x22ac09a84490132 0x6844888923057a 0x5e404b850f16a2)) (q (w 0x192049c0b70862 0x156454d8d51007e 0x1f8c3df88090a32 0x1404429884d10ae) (w 0x2ef42258a9080cb 0x1fb43f1873d012f 0x213442b880910a6 0x14042c18d130133))))))) (q (q (q (q (q (q (w 0x24c00a89110862 0xa3c78440b78446 0x2de05b80930e06 0x11ec33d82030c81) (w 0x1d7c3ec873f01b2 0x48420a80050f82 0x1274555803f07f2 0x145c2ab855908fa)) (q (w 0x1f8c3df88090a32 0x2ae4429884d10ae 0x1628085831a26 0x19b43088b870139) (w 0x486314844d052a 0x160c1e782911ee5 0x3842458984826b 0x42f40b28afe82f3))) (q (q (w 0x59675b803902f2 0x23040b28f5311a9 0x48409a88590e52 0x1b34473801d0f8a) (w 0x160c36b86290d9e 0x24c37d8703016e 0x181c214820882cb 0x14042c181650862)) (q (w 0x24c37c80151222 0x18240c08e8e82cb 0x1be40b286271f6e 0x25a0b2c0b70126) (w 0x215c3f187ed1012 0x2e1c14a851310a6 0x82421486070d26 0x8720bcc5010b06)))) (q (q (q (w 0xffc404874b1556 0x6ec42b80650992 0xa5410488e702f2 0x17bc2808583170e) (w 0x1c0c00a89110862 0x50417440658126 0x3a543038609084a 0x2dc03281d30d26)) (q (w 0x280a032c09302ca 0x48474a81350b4e 0x24c2c1870300ca 0xbc414a406582ca) (w 0x151c05b818f0b06 0x10c404980650c4e 0x2304074887880cb 0x1c0c03280b70b06))) (q (q (w 0x32ec45540658126 0x2dc2c188c110f2 0x179c38840b78862 0x56c1ae8769000a) (w 0x10cc031805b0d5a 0x1fac6908123177a 0x162c188030bb6 0x214c58f8a1b0d59)) (q (w 0x200c00285190fc6 0x1628085830fd6 0x7c2ab83f92169 0x1fc423c85171436) (w 0x160c00289d713d2 0x297448d82530a02 0x14042c180990b06 0x10c405b809f1156))))) (q (q (q (q (w 0x19404980151222 0x16e3f681b6800b 0x12031cc9311cd 0x1c0c04940058522) (w 0x239c10f891a8127 0x194218800511aa 0x3ac42c40058126 0x193413c81f880cb)) (q (w 0x432c4554093844e 0xf416140998fc6 0x2de0028904807b 0x49a075c9c516b1) (w 0x2114404883b139e 0x27a43f88d928243 0x101c1638038824f 0x123c6c6852f175e))) (q (q (w 0x1b7464c8360826b 0x218458f85d90db2 0x4d20a0c80510a6 0x15dc55841358652) (w 0x596597898482b7 0x1e6c4e786f12159 0x24820bcc853109a 0x5c8224181800a)) (q (w 0x1b200bc0070a86 0x96a036cc070e7e 0x10bc5f0853f0cfe 0x9320c7c7b10a06) (w 0x3a520d3c35d0cca 0x84458c41af8762 0x6e637381b58c9e 0x385a0dac6e10369)))) (q (q (q (w 0xaa20e9c6130cfe 0x299c08381e186ae 0x272083c68d0bb6 0x218204ec863105a) (w 0xe5c29741ef8596 0x2dc49041f18a4e 0x80e2b98904816f 0x2d643768429038d)) (q (w 0x201440087ed139e 0x15dc2d680ec838f 0x185c44942099246 0x1264633421d9236) (w 0x176c2ec80f717ca 0x155c2ac880904ea 0x141c6a088650ece 0x2cc10d40f78b5a))) (q (q (w 0x392c80989848437 0x5414b83d11d76 0x386c646421f806a 0x42842468e4b0ade) (w 0xf4210fc21f1fee 0x195c0f3422392fe 0xce432a86530ce6 0x3fdc10f89110916)) (q (w 0xec449187051242 0x1d4c47341e7930a 0x19cc16680f68453 0x195c3278577021e) (w 0x151421881791682 0xa5c4918921064a 0x16f41c389e681ef 0x11dc488822904d6)))))) (q (q (q (q (q (w 0x149c296857100aa 0x122c4d2892301ee 0xe3414b88c10812 0x79c148821f1222) (w 0x3de49089850672 0x248c0d18e6910bd 0x19cc11186570786 0x248407b86550ca6)) (q (w 0x79c10f8911052e 0x15140b340f78672 0x437a087c13b19d2 0x21843cd81d500fe) (w 0x1bfc49182970de2 0x88e283855682f3 0x15c4370865308ee 0x217c3f8810f02f2))) (q (q (w 0x1bfc5e189230de2 0x87c488838d01ee 0xce419981e70522 0x14bc2a08e7281ef) (w 0x3de19d80f6821f 0x38f45bd85a30a5d 0x43c2954179930a 0x43c6a28178821f)) (q (w 0x12b4328417981ee 0x43c0bc81e78976 0x193c4b285a2821f 0x5e607b8d4503ce) (w 0x15146d882a508ad 0x261432a84090a4e 0x5e408780f70522 0xcfc65a410f95b2)))) (q (q (q (w 0x84401a8e4b0072 0x4044354179842a 0x1c145bd41018116 0x12ec256864c83cf) (w 0x1c145bd85271702 0x79e0f38984843f 0x9162838b4f06e9 0x4540a58039087e)) (q (w 0x192425d82ad005a 0xcfc48882150cae 0x173438289210862 0x151402885410e06) (w 0x8440bc8985043e 0x14bc2b88297021e 0xe2126c0f703ce 0x1214245802d129e))) (q (q (w 0x79c297824d0c9a 0x1c0c2e6833f042a 0x261410f854500a2 0x3dc087821102f2) (w 0x2e0c12241e7852e 0x19341568657087e 0x44c0a580390916 0x1440f385231b62)) (q (w 0x173410f85410a8a 0x1c1438189210862 0x5e44888215052e 0xcfc4c2829101ee) (w 0x31a40ee41e7821e 0x2dec5d586fd1246 0x5e414b88c11242 0x79c4c2829101ee))))) (q (q (q (q (w 0x398a0eec10f0cae 0x87e214843f01d6 0x1034273841b09f9 0xa7c2e68923043e) (w 0x77437f81b50cce 0x26140bc8911052e 0x43c32481e7067e 0x87e2a2847283bb)) (q (w 0x1b340499069047d 0x52c089852b0da2 0x173410f80510036 0x230437f81b51246) (w 0x3dc14e8179052e 0xe40f3833f0522 0xb420d821503ba 0x1924108840d083a))) (q (q (w 0x282a049c985021e 0x17340a5423f9012 0x106c04981ce848b 0x43c3248985081a) (w 0x43c1088c8e8127 0x36c40148670839f 0x73c29785270a8a 0x101c08782910422)) (q (w 0x52a0e7c9850126 0x14bc10f811300a2 0x1bfc0da89650b9a 0xe40498407039e) (w 0x5e410a829703ba 0x43c19f898501ee 0x239c12580c08127 0x7e430380c19156)))) (q (q (q (w 0x230436886cd0516 0x6e4490801b052e 0xb45bf85410a8a 0x2534242840b044e) (w 0x8440f380930c9a 0xa4414e8179042a 0x24e0878335130a 0xac2087c4bb05b9)) (q (w 0x3dc20e7c0271a8a 0x248a0eec9850812 0x23da0f3c67304ea 0x215c404821f99be) (w 0x79c3818f73044f 0x24844888093010a 0x4244bf41e78522 0x248c0fa86ec8213))) (q (q (w 0x45421881e70212 0x14ac20d85711632 0x5e4013867316fe 0x79e04989850ca6) (w 0x454156814b1365 0x40413a41158a3e 0x1bb411f88648203 0x1b9c08e8921029a)) (q (w 0x248c2e68bc3022a 0x244419a8fd30ce6 0x1514028865302f2 0xa5c07b809303ce) (w 0x1b340fc80c0822b 0x4740ae828b0da2 0x11142068b050a3e 0x3844bf86991242)))))))) (q (q (q (q (q (q (w 0x151400d81150dfe 0x5e419a81e70a82 0xa5c46086531fa6 0x9c04989850522) (w 0x192c6a2852e8183 0x24c4c280c10812 0x1a4c12240c181ee 0x138c2a084450072)) (q (w 0x3dc04982ad16fe 0x8f40a788f6822b 0x52c01c86950dda 0x19cc46089230b9a) (w 0x45420d81090862 0x59402882150c96 0x46403b81130682 0x261414b80c1022e))) (q (q (w 0xd02028c0f70126 0x1de3728b190422 0x102429340c188e6 0x4561a086531376) (w 0x248c4908f091581 0x119c2ff86a88233 0x46627186730232 0x46438182291155)) (q (w 0x107415685270ae2 0x84410a864b005a 0x3044908431022a 0x230402a8db10a8a) (w 0x11c0288291052e 0x30607b8093130a 0x14ac296841d0b45 0x248c07586ec822b)))) (q (q (q (w 0x10a427184450d26 0x147c2d18485055a 0x244421880930ce6 0xb2075c541008e) (w 0x3aa08cc41d03ba 0x464296852f00ee 0x3dc4c280510182 0x149c08b839680a3)) (q (w 0x107433840778a5e 0x91c6af898b00ee 0xa4402886470682 0x14604980f7130a) (w 0x1bb403bc05b10c1 0x15144bf89231786 0xa5c64f81cf01ba 0x14419f867301ee))) (q (q (w 0x214a060c0930c8a 0x2d0447b88950262 0x5448888e71a2a 0x1c244558a4f20d2) (w 0x1b4436683f303f2 0x6e00d89211182 0x6a075c3851e85 0xa5c2a284311666)) (q (w 0xcdc049867301ee 0x9aa00dc29100a2 0x1efc2bb85590452 0x544888b41109a) (w 0x230449084310e12 0xa4402880cf052e 0x4dc07580ee822f 0x36c408b84671d62))))) (q (q (q (q (w 0x90400d852b00aa 0x43140608965005a 0x3dc20e841b080e 0xcdc148829d0126) (w 0xe5a00dc65700a2 0x6c2978527021a 0x13200dc29100a2 0x15c421885a3157e)) (q (w 0x195c04986731242 0x6c6a289650976 0x6e07b8051067e 0x2f0c2ad8d630dd9) (w 0x15c42d186ff1246 0x7c448880930ce6 0x11dc0238291019e 0x6c3298409090a))) (q (q (w 0x7fa023c051067e 0x194c20480471a8a 0x14407b833f0036 0x2408e401b930a) (w 0x2834307828702ce 0x33dc30340479182 0x4740048287009b 0xcec02380330276)) (q (w 0x11e52882971182 0x15743f8885f2065 0xd0406781a11786 0x195423b840b008e) (w 0x262c14e82910602 0xa5c370870512ca 0x294448886ff1246 0x317c4d040478036)))) (q (q (q (w 0x1fb41ce90c30a76 0x10443087e30f36 0x248c46082871cc6 0x58a020cbc30342) (w 0x230402684292006 0xfd449189110082 0x1bfc1488a51052e 0x8544c2804d8e0a)) (q (w 0x11e14e801b008e 0x38ca028c6950081 0x10348528b951f6e 0x24c2148b588127) (w 0xd0409d811d0012 0x218401c87ed01ba 0x199c020816b0d2e 0x1b8414e898b12ca))) (q (q (w 0x191433989111246 0x26141fa80510c8e 0x294414886ff0e0a 0x132004c2970036) (w 0x26140048047006e 0x398a004c29d0036 0x248c020819710be 0x2f0a01bc5ef1222)) (q (w 0x10600d8a510dfe 0x1d8c06c81e101ad 0x10c09484050e2e 0x1cd43f885590aae) (w 0x2aa4430885f02ea 0xb54515817f059e 0xc944918a07008f 0x68448882971182)))))) (q (q (q (q (w 0x1044020801b14a2 0x15cc471404d8dfe 0x5c4127803080a3 0xb541678dc5006e) (w 0x1cd42b988a71bae 0x23404788670e52 0x21843f6879b0a76 0x68449180511456)) (q (w 0xde0e589111182 0xf6c13f8573111d 0x219c39480372156 0x248c028839b1456) (w 0x15c437383430dfe 0xa5c4608041009a 0xa4400d8a511222 0x2da004c0090e0a))) (q (q (w 0x2dda004c0090036 0x1d2c06c80670732 0x101438b87110ec6 0x6e07c803f02e2) (w 0x15cc2d680471155 0x29444888501064a 0xa5c46089230522 0x248438288e7120a)) (q (w 0x248437f8905000a 0x68a01bc905000a 0x24226804f00ee 0xfe14b86ff1246) (w 0x214a020c0370166 0x24445c38b4100b6 0x10400482971242 0x2401d80370166)))) (w 0x176c27a80688083 0x4d8bb2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229256563482677),(2,16711131221),(3,905329640121639065),(4,16712032443),(6,873801142919995547),(7,12101681162682389569604),(8,92367500042293),(9,9335119981415266427049),(10,2089179),(11,959377233696596121),(13,3568253997540615691689478095203745841820164117),(15,208915598581837),(16,37782916774043986510127124),(17,3357600187830067519513),(18,7416460412427028340857),(23,581901944685053052076166693038),(24,846781816176880901284088234002),(26,120410818961567),(27,16711844027),(29,1121524965579645097),(30,11437260579666835709971),(31,1139547607808827544),(32,1121523313694695593),(34,9150269673678358126647),(35,2576098780199799323221775570362421),(36,1071983718196125861),(37,136904902926505),(38,12987408653380316020828),(39,139104932937947),(40,954868680360681536),(41,4464580491882179141688),(43,105561236906039),(44,12765570287405265018909),(46,9335110973667598205121),(47,1035926878865449012),(49,12886147105),(50,1715977022419959868),(53,12987462700969998647380),(54,945901042652929911204654571550),(55,1697996713200402614),(56,129758010237125),(57,8744797139563191902377),(62,9372081025208846712936),(63,66498779238544706291056793),(64,544757999743667798651522244765),(65,1585318751250161693),(72,100067035119783),(74,115461787583979925753544756),(75,7140255034234606735296486410199093),(76,15532969241565427572818),(77,107214598766743),(78,115762026790513722113491048),(81,7140255034239514118719171275227221),(82,1053911040402358328),(83,16644636777),(84,131407411994782),(85,9371981919625543622760),(86,9187518980838674210952),(87,8518911647667674108887773517193244),(88,136904902926528),(89,1121523315103834265),(91,16913473748),(92,9408897950511454011578),(94,1121525515335098537),(95,67103500542409780936212632),(98,1720514711337255094),(102,9187437920993250844808),(104,27505866598602031528951835),(108,1270046982769172501),(109,127007083389097),(111,25234571385),(112,1148547663124029642),(113,1396146674501689375),(115,113945058937828435089096759),(116,105559290732569),(118,9187532460847539142748),(120,981891933634003099),(121,77078208519434889843892393),(125,1058472919515340958),(126,4612231011160864235561),(127,16644374633),(128,2776738177705896553581685500553979382681042999),(130,105565331071033),(131,7870446529095261423182131992297504),(132,9408915967106167816342),(133,8634062633576015929516),(135,130306625151181),(136,105561639542809),(138,76170370389032405958885524),(141,972894630185246873),(144,207266465415199),(146,138553096568925),(147,1032513932520806935981896458322),(149,115463631965586241928658984),(150,5132066190059984538305297040875673),(151,229255355711523),(152,15532843113837960437815),(154,319903810826732840024729975632503816568984),(156,75264155626139508274430105),(158,2089055),(159,1720503712999719039),(160,126941897095532422212616244),(162,1004423677880811674),(163,3468397758507422818329),(164,127558852796607),(168,106388940528329682208391193),(170,188022595706905),(173,563016480183771209),(175,792339660444930361864583913525),(177,69825095843902),(182,911157118322150933649003388961),(183,117111478722713),(189,119855290826814),(190,92362802389017),(192,16913473621),(193,58035154640958701456261140),(194,126457259958377),(195,13909417057455463637056),(196,61662338072320388378099860),(197,93701122830846773298651174),(198,76473745528550686597644441),(199,124834799212398230731563063),(200,70126220906305177406480579),(201,1121523314097316009),(202,15436079177),(203,229255087349827),(204,7859182273494592553113),(205,188028703408219),(208,14631469139),(210,31132717844412317951049746),(211,4612231011162609066029),(212,116556621914203),(213,1144019870952112191),(214,71939757133103672094736546),(215,9408897950512796147899),(216,14228111443),(217,1121523864859771033),(218,9335124487215796363451),(219,188031119573144),(220,76473339803783100018163899),(221,4612172458870298001482),(223,616564566872638313234162720918),(224,130857387352169),(225,1071984270166810824),(227,13024446278154609999963),(228,1121513418694000809),(230,7084387477406431821916),(232,27203635044603238440722450),(233,1657391190574424143),(234,1139539913106489500),(235,17046429787),(236,571989592027619350),(237,188026689642551),(241,106394844053978092248473684),(242,61151627481713099566846673508117258268),(244,71636234397104355530702997),(245,65894279489261099503288404),(247,1724939137335410761),(249,309513119708055051961377292316),(251,2089050),(256,563006584377647136),(257,14227841115),(258,1032282),(259,33551639448860288771932188),(260,1144051210254262363),(261,563016480049340469),(263,9335115480016541622435),(265,11437445232199427612719),(267,8523669577),(268,8707921659766498492578),(269,9187518997331550044329),(270,15436415081),(271,193527469015131),(272,4685887375919683133472),(273,1558297154291458122),(275,209470387617883),(277,229263878709330),(278,1657385142991847469),(282,1044962121035989160),(284,71032361855178190779555988),(285,130857655943341),(289,1121523315305275561),(292,4612231011163078885432),(295,11806208974138999431207),(296,210015244132399),(297,56630956433481),(298,66526560960568),(299,1589431),(300,69827109380190),(303,15386372543156184432658),(304,27985272899),(306,127007083520187),(307,9150575969589370847413),(308,1139541563380555949),(310,6936791018366443921556),(311,1144045712696787135),(317,9335047913924818444441),(320,1657391190708682825),(321,106398016335446438081871949),(324,115463853326531619587547183),(326,4685882858026404585497),(330,208922913775708),(333,227057674657871),(336,16980582526),(338,98966449619093),(339,60453375350194466657468475),(344,8744747601617900372123),(346,463922444840427593),(347,106393958529164768971571265),(348,9372081033455251038361),(351,3800452662634486505504),(357,1896075923175489609),(364,972894630990749849),(367,8043645209532616081502),(370,4612181473767006625865),(373,544985588395606036),(374,9187528014422650347573),(378,89464347867006408832876569),(379,210015244501039),(380,864791194214801465),(382,5111707026057502199687313281761336),(383,1148547113099509926),(386,7010586999661312336025),(392,9335092953770188251305),(393,864791195288797241),(395,12885680192),(399,129758144356522),(400,127007083520181),(403,69825095778326),(414,71032952232048394035904670),(419,4686017981958144327735),(422,11437553315291949621273),(424,231453506551878),(426,93700237387201062685048934),(429,76774833190738485209923666),(434,206720401080441),(440,210568691777657),(449,8671014676765397967031),(452,1135019818925662394),(463,12080373812),(469,23576414949485369715179550),(473,66526762311712),(474,579425459442425003898051379225),(475,2089043),(476,103371643980136991590858792),(478,14094348405793992204382),(480,13577375652582879780909),(482,66499000712085573265981535),(485,1144019871287689398),(486,15906717853),(487,1711473424000327772),(491,126941897027983925494546497),(496,495455339551670345),(497,69823686492182),(498,227057674412063),(499,1121523314298642585),(500,1121522765750771865),(502,4612231011162609066013),(504,1720563082667376671),(507,1499194),(512,188022797148227),(520,1531956),(523,572023680512254008),(524,139650259124392),(528,120960977584330),(529,1720503713938792520),(531,206720400826433),(533,1711436583984865309),(536,95),(540,22952861787),(545,8117526769666905809044),(547,188022595510297),(550,16712024175),(551,7084360464604894593083),(552,1121527164602605737),(554,215511728971806),(556,767592950577441177172701536281),(558,4686017987457850138680),(561,544992186069565513),(562,16711688318),(563,1121523864859844761),(564,1121523864859762841),(565,208915598762075),(566,139650460352565),(567,140203236221103),(572,1878069769794920477),(574,193520221249615),(576,65289853477496115269173400),(580,30830486434561701509111874),(589,193520355319837),(610,139650057699387),(611,1040442578087477443),(616,188023938105423),(617,1712331),(618,8560262139884420497544),(631,1585335794620014665),(632,14228103261),(733,188023401308239),(737,1697926886896394299),(738,27717001295),(742,17047478490),(758,14905446649199556313122),(781,1612347497383387177),(785,126457260343401),(821,16913375466),(835,115461049885357062149365854),(837,103366958052220979418218514),(838,193520355352608),(855,792358097817801353149326803000),(903,3800475159739217780754),(904,213859441066002),(905,216058464321554),(907,218257487577106),(909,222655534088210),(910,220457182003228),(913,3088737),(916,3547457),(921,186923151433748),(922,3449141),(923,217708402933788),(924,220457316237342),(926,27716763730),(929,217708537167902),(930,28253634642),(938,120960977551519),(942,3514649),(944,3219739),(950,1693459025222631545),(951,128656686538949),(956,3449129),(957,1711436584052072507),(966,3416373),(967,69827109437496),(970,92367097372725),(973,3449143),(975,1121516718034165913),(978,3416379),(979,3431477246562343944222),(982,174277693636636),(984,3383639),(985,13624737989),(991,3383643),(997,3252551),(1001,13577704463740095545452),(1003,3514697),(1009,3449173),(1014,3449175),(1016,3416411),(1017,27985199186),(1028,3514721),(1034,3449191),(1035,3481959),(1041,1058466322244468931),(1046,3481969),(1048,11806208974139200823337),(1050,1121523315104096440),(1060,7084387493899106459752),(1132,71939757092565227463319718),(1181,16644882537),(1189,206716307038264),(1195,31132717844420014532444178),(1196,1040451924338966723),(1198,1711436585125814325),(1202,139104127639708),(1206,3383607),(1207,3088695),(1208,22972025781609006702493714),(1212,216059135492124),(1213,2878034374362090684444),(1214,7527140881267734954138),(1218,1589435),(1222,139103053766828),(1227,11437445230550160171049),(1231,17046560871),(1233,4464580473188065386516),(1234,140201558532283),(1239,1148545463832142019),(1248,179775386009630),(1249,4685968424769855873062),(1252,4612109407375264800821),(1253,208915598630972),(1254,3088753),(1255,3383679),(1258,1121523315305259177),(1259,3416405),(1260,4612231000715503796277),(1262,25703686200),(1263,139101912703165),(1267,210015244476478),(1268,3416445),(1271,1531270607113986073),(1274,227057674633295),(1278,1121513418693976233),(1280,3449209),(1289,25636626494),(1293,208915598319661),(1294,190221686366234),(1296,193520355319840),(1298,481941791286378569),(1300,572013783028408382),(1303,1121524415018467525),(1306,210015244214327),(1310,193520221249568),(1319,13423149161),(1320,136903896236219),(1329,7464199112387406844042631729889308),(1330,206716306628633),(1332,1071983718397690025),(1333,11363739320698083385380),(1336,11806208971939237896224),(1338,11437274092115052650518),(1339,77077802650524625250238646),(1341,1121523314298626201),(1342,1657384043480162352),(1350,210015244607582),(1351,1121517267789979801),(1357,1585318752055468057),(1363,3137847),(1364,4685896368825085386790),(1365,193520355475529),(1366,108202919607636519910039593),(1367,11363577186163292930073),(1368,66526762467401),(1371,1711436584052023325),(1373,4612231013362907709496),(1394,188029843783762),(1395,1071984270166532259),(1397,572023680512360539),(1399,25233924169),(1403,8707912662465063354581),(1415,11437274092115052650534),(1416,11437445232199628939305),(1420,139103053717676),(1421,210015244214303),(1422,210015244181535),(1423,230905831211037),(1425,14094177263506634293307),(1427,11585127268431583174682),(1428,167680758104094),(1435,105565600006207),(1438,193528878317600),(1439,193527469031516),(1440,208915598770267),(1445,1058472919582498986),(1448,136904634491092),(1452,188025011920966),(1454,11806208975238712434729),(1455,1396176911138742319),(1458,208915598319645),(1459,193524851769424),(1468,1711466822836650043),(1473,14630756445),(1474,208915598368797),(1475,15704498285),(1479,116561655005265),(1484,1720444882952609847),(1485,14094177265709348806750),(1488,14094366416893698367582),(1492,111229809516710255802687512),(1499,819747501359702073),(1500,1540282754305286169),(1502,188022797279302),(1505,17047437407),(1510,57491017589530227767376192838092308498),(1513,119860995285076),(1515,3763473600595984924690),(1516,96721149875535114131701816),(1517,22971951954095916701679640),(1519,4685914399168258334775),(1521,1724930340504117301),(1522,1270046982970499095),(1524,13577375652582879780905),(1529,572015983461122130),(1530,11437553315291949621270),(1532,945889565199456730109268525122),(1533,3137857),(1534,4685765762786892619801),(1535,3468357216764927860761),(1538,1541641414099589639752234892959762),(1539,210015244214319),(1542,1441187618913329177),(1547,1585318751988457545),(1549,229255355785283),(1550,109962438058089),(1551,13577857590525472792684),(1552,1720503715952058462),(1553,130874042257554358644932668),(1557,128657827389637),(1559,13624737991),(1560,83419239239165634297397269),(1564,756688303973269527),(1565,11806208973589243666463),(1566,188022797279254),(1571,14094348405790032511035),(1582,544982288182976537),(1584,210015244181551),(1585,1531274456545533971),(1586,12765570287955625025562),(1596,188022796754963),(1597,1765480880367058974),(1598,14463967798671240970270),(1605,23576414872910430543773720),(1616,14020939695025891532845),(1620,1531273906789720089),(1621,139101912670389),(1622,3800349060048760324114),(1628,193524851785820),(1634,4685765762786825510937),(1636,65289078637662383513960584),(1643,8707921675710759395486),(1645,4612181471566171217973),(1647,193520221249609),(1648,12685000875),(1649,25636626511),(1653,66527030820920),(1654,139653682085999),(1663,1121523315305283753),(1668,1396151622304178207),(1671,11806208975238511042597),(1680,22951976982),(1682,14094348402495188885598),(1683,22951977030),(1684,188023401308233),(1685,7121298996997744017558),(1688,193522570068048),(1691,544971293200973849),(1692,1585318751585411097),(1693,58337681405931763935813792),(1696,210015244632155),(1697,130305551278274),(1701,93700237206988899412795433),(1705,193522570010701),(1710,1589429),(1717,38085258972482823352860702),(1720,105565196853305),(1724,1720475121737383995),(1739,13577366648683770683437),(1741,767592344971126034494074978376),(1742,1540282755110658079),(1745,1540300898462031945),(1747,14094969866802938118191),(1752,878300893853974677),(1759,1139540462862295221),(1768,25636626539),(1770,1711436583984963643),(1772,11363757335096324431908),(1773,11437553315291949621286),(1778,130855440719981),(1795,1121515067961319577),(1808,107212988154007),(1811,25636626535),(1817,8560329690579020873890),(1822,1139541563380416668),(1826,4464575990480903872565),(1833,1693479915003781176),(1835,117111478853813),(1837,1058459173606678686),(1838,1121513418693992617),(1844,229256563884123),(1856,990909029164458135),(1865,544994933439209513),(1866,1148547113099706558),(1877,2080863),(1878,1144042963649233000),(1879,9372085536505458294971),(1881,572023680109625406),(1884,1891617409095147612),(1887,15705358435),(1897,128658296529007),(1898,1071983718196240553),(1899,13872771297529086025832),(1915,139650460450984),(1917,16913350765),(1918,1878139598783643834),(1924,105565196886077),(1932,13208922725546104193088),(1934,959373385405841557),(1935,100067638714425),(1937,103370979834307643737620538),(1947,100065759666233),(1948,1693453525650972776),(1955,8670969634170376544442),(1963,93699573304412208104112187),(1967,103371643899063402742136914),(1968,139650259025979),(1975,71939277558298949392384158),(1976,1062978718233223341),(1983,1873567270283255867),(1986,1720480623255085150),(1990,122608030015637),(1994,1148544911861473449),(1996,1482806),(2001,1540282755311919129),(2003,14094897809208229101599),(2008,864793395117137981),(2011,136902687924377),(2013,7822284278442500808763),(2033,96721887853441084459483196),(2041,7379562422875380580415),(2043,113262651236539),(2049,105561639608375),(2055,113811936993429),(2064,70730278001244872233148578),(2080,116560447037494),(2081,186926976696405),(2091,129758144372940),(2106,10331041472471563173908),(2108,17114800252),(2121,1531958),(2126,1144019868669952033),(2129,27718041703),(2133,810740296265965623),(2136,7822284278447064383545),(2139,11474739607242592477278),(2155,9371999959316109574342),(2158,17047568495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230401d81011221 0x113467f83d50166 0x2438289210862 0xc6414b87031246) (w 0x230201dc0370082 0x113448882970202 0x10600489210862 0x21a201dc2910075)) (q (w 0x554438405b82aa 0x151457b846680d3 0x1c411a842080ef 0xa940a240718f66) (w 0x1dc038852f017e 0xec01b8297006a 0x82448840358522 0x218c41687d3006a))) (q (q (w 0x248c07686ed0ae2 0x10c4004866b089a 0x23da01ac03b1242 0xd400a891105ca) (w 0x24226803b149e 0x6c6ec40359242 0x1d1447383590042 0x1cd43df88ab0ab2)) (q (w 0x214c42687b70376 0x2d042bb8e690a0e 0x143c14b88c1064a 0xdc49084310522) (w 0x2e0c076401b9222 0x2400d87031246 0x408200dc9210862 0x6426a84810ae2)))) (q (q (q (w 0xa74015802701da 0x5408589230572 0xd42a086270036 0xdc00489210862) (w 0x182a00cc2910076 0xb4c4e1819d04ca 0xa5c46088350c4e 0x248c004844d006e)) (q (w 0x6c527809c8037 0xec46087052006 0x2f0c22689230dda 0xa5c0048019009e) (w 0x2f6200cc0190dfe 0x6cc47382d30736 0x219c3948343007e 0xec38285ad0dda))) (q (q (w 0x248c226804f1222 0xdc14b88c10dfe 0x2400c8b871242 0x15485582a88037) (w 0xd0c01f8cc911ce 0x218439a88ab06e6 0xa4438285ad0dda 0x248c226804f1222)) (q (w 0x1b3414b88c10dfe 0x645c389210d9e 0x6c313801d0012 0x11c473401b8076) (w 0x1bfc49185ad0a0e 0x1b9c45589110ae2 0x2e1c490804f0e0a 0x2414b88c1064a))))) (q (q (q (q (w 0x6c00c86570522 0x27a44ae84108033 0x33b4377401b90be 0x6c37480190012) (w 0x6e14b88c10736 0x6e00d8009170d 0x284c42f85070455 0x248402789110736)) (q (w 0xa5c46080090036 0x6c00c891a8037 0x8600290788037 0x6c4918027920a) (w 0x15047038892806b 0x204c47b88790c36 0x2e0c73483e101d2 0x230475f891d170e))) (q (q (w 0x242268019052e 0x24441ea86ff1242 0xd400d8923002a 0x240a00dc0191236) (w 0x24528890908d6 0x6c4734035800a 0x724308807c806f 0x239c18c87030daa)) (q (w 0x6c00c80090dae 0x1bfc5f989228077 0x6447488eb062e 0x244400d87050a0e) (w 0x248401fc009009e 0x141c512403b8076 0xc5c47588e911c2 0x13c4888705008f)))) (q (q (q (w 0x150400d80190012 0x12c02040718076 0x1c447387031246 0x6c004803b0a8a) (w 0x60201dc4110546 0xec020c9050e0a 0x3b200dc01b11ce 0xdc38189230862)) (q (w 0xee01f89210012 0x1cdc162819f0e2d 0x142c28488790116 0x224c3a2807705ae) (w 0xa5c4608ebf0cd6 0xd4430879b0036 0x217c4f484111436 0x1c0c49184311842))) (q (q (w 0x24840048019006e 0x161c2bb8911007e 0x10445b2803b0ae2 0x10c4610885f13d2) (w 0x1c0c00480191246 0x2601f8921006e 0x23046a58c3917e9 0x63200cc00911aa)) (q (w 0x2477b401b82de 0xbe004802e806b 0xde07986f708a1 0xa3c218800905bd) (w 0xa3c05981388077 0x4d201dc03b007f 0x1c22038c48f0eaa 0xa4c6ae80710b26)))))) (q (q (q (q (q (w 0x54004803f0162 0x3e8c43c403b8076 0x23544608f5700ef 0x1e6c01d84310012) (w 0xa3c59188610fda 0x248c218800911aa 0x8ec4c6407d802a 0x208c4ac85ff0842)) (q (w 0x24e027848f145e 0x10845de857100d5 0x27671982350852 0x1b94035904304d9) (w 0x2f40178571131a 0x35742478093013a 0x1f40278a7b0526 0x21843f687e30076))) (q (q (w 0x235459188651012 0x10c400a89230012 0xbe147803b016e 0xacc0a68b3d03a9) (w 0x1b3406480cb00ea 0x29ec18a801d1c66 0x2ec078814a80d7 0x15cc5c7407580ea)) (q (w 0xaea03ec5df0bb6 0x52c0ef80f10702 0x182c19e80750186 0x1ac4ea8629017a) (w 0x1ae18a80091aba 0x1aa03ac629037d 0x10a41e585cd0526 0x202403e814d02c6)))) (q (q (q (w 0x10c446a8b2310ca 0xa3c0d58327010a 0x1bfc491803b0012 0x1ae53d802f1222) (w 0x1c5c06881fd0e85 0x24e593832b02ee 0x24c27985751a61 0x435c25f88e707b2)) (q (w 0x182c0ce8ddb00d6 0x202403e814d00ea 0x234047879b0f4a 0x21942018429010a) (w 0x58c193886110be 0x23040d58b2317be 0x235437f8923051e 0x68448884310012))) (q (q (w 0xec53d8315005e 0x1fb414781b680d7 0x24142b9804d100a 0x1ac01789110862) (w 0x71c15040758076 0x10c447388791536 0xbc488857300d6 0x3e6203ac0750c4e)) (q (w 0x1d443a88e317fe 0x684218800911aa 0x1ae01d806b005e 0x1c247f180371ead) (w 0x1ca466f88f314f6 0x215c42c879b1012 0x238c1a4877b10a6 0x1ac4908125000a))))) (q (q (q (q (w 0x235401d802f1222 0x3eec17e402f8012 0x2484002800911aa 0x5342a380c6806f) (w 0x176c6cd808500aa 0x15cc55583270e66 0x1f8c3cd8809120a 0x218443289111786)) (q (w 0xc5400d8a1316a2 0x240d5802f1246 0x2a3a00dc28f0e12 0x15cc59f403b84f6) (w 0x2024384803b120a 0x16b41478b9b10ca 0x6c1f48fb71222 0x6e0048923005e))) (q (q (w 0x1ae4838bd303d5 0x8e2013c0270035 0x740f682bb0712 0x151403c86ff02de) (w 0x6c01380cd0366 0x13200dc009062a 0x10c41e788571012 0x24442bb80090036)) (q (w 0x62013c921002a 0x2a9c00c4075a16e 0x6ac18980748033 0x3e1203ac9230012) (w 0x4c41aa407d8012 0x1e6c14788c1054e 0x10c400d807d10c2 0x24840138923005e)))) (q (q (q (w 0xad2013c00911aa 0x7bc1de407d8aee 0x16cc47b80938cfa 0x9c37f80091246) (w 0xadc474409d805e 0xef44328809013a 0x248c00d802f0b66 0x9e00480270dfe)) (q (w 0x21c204ec43100e9 0xd5402d81551622 0x2446a879b0fda 0x24442bb8eb91182) (w 0x24490809d002a 0x6ac00c8a1280b7 0xbc00486ff1246 0x6c01389fd0626))) (q (q (w 0x9c00d89fd00b6 0x176a00cc28f005e 0x202443a81590862 0x2354471877b10ae) (w 0x42c2013c0050012 0xde4908037000a 0x42c428086ff06b5 0xa3c01b89110012)) (q (w 0xbc00c8b510036 0xff44ab887a80b7 0x38c23e803d0142 0x146428b818b17ea) (w 0x21943f1879b1012 0x2f7c11086f110c2 0x1bfc49181ab0b5a 0x15cc00488d51182))))))) (q (q (q (q (q (q (w 0x6c14780370a02 0x645a8891100b6 0x6600c8905005e 0x3afc226821d1559) (w 0xbc4cb879d102e 0x2cdc18988c10032 0xed200dc8930012 0x27f443a81a117a6)) (q (w 0x154400c802f0036 0x64058401b851e 0x1bfc6bc8922806f 0x2446a874510c2) (w 0x1134280802f1d7e 0x244400d80051242 0x246c1478019006e 0x16b403a401b805e))) (q (q (w 0x13c488802f1246 0xde37f828f0032 0xbc00c801b1d59 0xf6017801b0c46) (w 0x15dc00484310399 0x248401e80151222 0x2a6c5d44037806e 0x3bec73488031052)) (q (w 0x1bfc49084310aee 0xbc00a8911008e 0xada01ec01b0032 0x12c48888f71b46) (w 0x20543f6801b1e32 0x1a1c432880910c2 0x2449180370862 0x6e00c802f007a)))) (q (q (q (w 0xaec6ae811b0229 0x1e7c00e81ed0076 0x3340d9854500f2 0x1aa00ec01b062a) (w 0x2d44488891b04a6 0x80c47b802f003a 0xbc00e8b511222 0x16b45ef8f98803b)) (q (w 0x140449086ff1246 0x2d444888905000a 0x6475f800911aa 0x6c00e816f005e) (w 0x3dfa00dc0350033 0x2446a88e70002 0xcb427781d0803b 0x20240448b851942))) (q (q (w 0x142c1f189e90f4a 0x10bc42f88650402 0x2541ca81591452 0x228c456886b114a) (w 0x235472e8431003a 0x6400489211f62 0x89c5bc401d9246 0x6437f89210aee)) (q (w 0x2446a80151222 0x15dc0328b78805f 0xf9c37f89211f62 0x235400a8911005e) (w 0xbe00d80190012 0x21c4b881a505e9 0x87434684330a76 0x202448d85bb1a4e))))) (q (q (q (q (w 0x1ee43dd87790fda 0x5646068023028e 0x2446a83450862 0x5448888790a0e) (w 0x2fec0af4023805e 0x2446a8923188e 0xd40118892806b 0x644558431005e)) (q (w 0x64455402391ce 0x336c6cb8736806b 0x179c38b871308aa 0x35401a87450bca) (w 0x141c02c855901a6 0x215441688530c22 0x23543bd884d0f7e 0x248421885770012))) (q (q (w 0x5448886ff1236 0x8c23488e70036 0x6410d4023805e 0xde011891b005f) (w 0x24c439828d11c1 0x2446a89230b5a 0x23847f98cc48077 0xf600488d510e6)) (q (w 0x164c01e83c50125 0x248c00e803b1222 0xbc72e80190012 0xafa00ec0370046) (w 0x23dc28384f500c6 0x7400a8911027a 0x7601b80231cba 0x15dc0008803043d)))) (q (q (q (w 0x5448886ff1242 0x8c72e800911aa 0x1fb469488f68077 0x24442d98c4710c2) (w 0xec4918709025a 0xbc72e8019003a 0x2446a80370046 0xee1ca8bfc803b)) (q (w 0x54488807d20f1 0xf5a01ec019073e 0xf4491805f0596 0xe7c452861509ea) (w 0xbc01b801d1146 0x7600c80231cba 0x235400c80db089d 0x1bc2011c9230012))) (q (q (w 0x2f0c011839517c6 0x235401a86ff1246 0x9c49085510012 0x308a011c3e7003a) (w 0x5642ed880d01b6 0x238c5e98875068a 0xd400488d50046 0x8e00e83e70aa2)) (q (w 0x21d41a2803b0541 0x8c2b9812500a2 0x235401a801d07ce 0x6a011c5510012) (w 0x8c488801501b6 0x248437f801a8047 0x742a58243000a 0x3d1c0bd40278046)))))) (q (q (q (q (q (w 0x11041c6814904de 0x64c168842909c6 0x90c22880ad016a 0x248c00d8629037a) (w 0x2401383090042 0x7448280230032 0x15cc5f18c468043 0x235401a84310542)) (q (w 0x845a889110012 0x24140028921003a 0x483c401d803a 0x8600488d50f6e) (w 0xd1401088311125 0x2446a801d1182 0x6c47380191156 0xc433e82ca8033))) (q (q (w 0x93c0b98fb711ee 0x1fb43d287290656 0x217c433808f011a 0x764554887910c2) (w 0x72c2d98111146a 0x23541a2838f0032 0x230401a82d50012 0x272c83c401b803a)) (q (w 0xd1400a891110a6 0x248c004803511aa 0x2b9430540218036 0x10c43f680190c52) (w 0x248c00a89110a0e 0x1e6c160819d0036 0xe3c01a82d50042 0x2446a801d1182)))) (q (q (q (w 0x8e0e488f68033 0x246a013c43106a1 0x141c01387450be6 0x6c49180151222) (w 0xb54010879b0582 0x74460838f006a 0x239c00c800911aa 0x6418c80228033)) (q (w 0x22c0be81d88037 0x2446a892310f2 0x6c00c88c10e06 0x18b416c8ef68037) (w 0x119c2a287030012 0x6e00d88f70032 0x23540e487031ec1 0x23dc00c83030012))) (q (q (w 0x10400c401b8036 0x6200dc01b003b 0x200c66f40218e06 0x2446a88ad0002) (w 0x85c48885770036 0x6438289210036 0x6a011c01908ca 0x8c00a8923032a)) (q (w 0x21ac22c8bb88047 0x217c3cd87ed0002 0x2446a8b9910c2 0x11b2013c4310046) (w 0x6400488ab0e06 0x23040138920805f 0x1c0c10d87051246 0x6401780b30c52))))) (q (q (q (q (w 0x15c41c140278046 0x2e644e489091182 0x10c40f182ed151a 0x2e3c000880310be) (w 0x23544908005114e 0x8c00d84490012 0x1c140108923004e 0x26440240058032)) (q (w 0x8e2d685731556 0x3e62013ca290035 0x8449180270742 0x86002800911aa) (w 0xedc49182170035 0x3572010c91b0042 0x8401f829300e2 0x7600e80050012))) (q (q (w 0x248c0258b87183d 0x248400a801b0892 0x15c400e80190e0a 0x219441688090bb2) (w 0x23544608b9910c6 0x2400a89230862 0x14147801b09ea 0x161478004802b)) (q (w 0x244400d85771555 0x21944048921002a 0x2446a83a10de2 0x230400c87050862) (w 0x1600c8465000a 0x1144764009923e 0x5600282f9118e 0x6646080570011)))) (q (q (q (w 0x18d200dc0051275 0x142a7401d800a 0x9e002854c8043 0xc8a017c0050e15) (w 0x147574031800a 0xde0028266806b 0x29a01dc00501fd 0x3c7c0044005800a)) (q (w 0xfe1858188807b 0x22020c61f00a5 0xc9469240459092 0x8e2808022808f) (w 0x2442025c573012d 0x123c488404f890e 0x14e246891080a3 0x244202bc5971221))) (q (q (w 0x394488405b8b26 0x1962b1891080bf 0x2442035c5991221 0x159c48840718ad2) (w 0x1f62b6891080eb 0x1242043c5510b99 0x154424a40898aa2 0x23e2a880f08117)) (q (w 0x41d2049c5b3030d 0x16a40254015802a 0xfc417b87a68097 0x13fc2d9873313ea) (w 0x301204ac7b1139e 0x141c231409798f2 0x15ec28081268133 0x35ac12e86ae813b)))))))) (q (q (q (q (q (q (q (w 0x349c21681e514c6 0x1ec4421882d0dd2 0x305c42387291076 0x15c427a808303ee) (w 0x202451081530082 0x28630f86cb108a 0x196c0ab820702d9 0x19e414040a78cba)) (q (w 0x20e27a8083015e 0x2c33384dd0111 0x2440e2864f0caa 0x2762d3809c8113) (w 0x30ac3b7900f00e1 0x1d47c6807c80e3 0x2be2d68140815b 0x3742058c1bd1a55))) (q (q (w 0x2702059c83b139e 0xbdc1f88bf909a2 0x21e205ac5071a82 0xb6c17388ab002e) (w 0x322a05bc03b1182 0x30f40918bdb0782 0x20ec41687b10b8a 0x13d424d83b31086)) (q (w 0x354c2d98aef0c3e 0x17e02f807c8177 0x338c58d8c071915 0x944594812a817b) (w 0x16dc37586b9045a 0x14c32640bf8b72 0x2bbc4e6828080a7 0xe472d8b4a8183)))) (q (q (q (w 0x14e34a8052818f 0x3266308b1d18f9 0x2612065c68518f5 0x1eb41b140cd80a2) (w 0x25f2067c5850b02 0x8447b88ff700ca 0x1d40a180c680cb 0x14c027821900fa)) (q (w 0x19618f8064809f 0x17a03ac0510c99 0x16c02fc1d5019a 0x31e20d84c680fb) (w 0x3362d980051d65 0x7544b2836d009d 0x3672014c02b0052 0x103c007402b8266))) (q (q (w 0x15c40a6852f0186 0x1f5c4048cdf0bbe 0xdfc136400f89ea 0x661478018809f) (w 0x70a061c41f0885 0x30a068c0e10d26 0x8429540c380f2 0x34c02a801481a7)) (q (w 0x1436588450eba 0x366c74983b8802b 0x13c00e8e331e32 0x2c20385a90a0e) (w 0x195c25c8d430cde 0x1ec44b68843102e 0xdc00286cb1076 0x2400c801500f2))))) (q (q (q (q (w 0xa4401786e703ee 0xa4405c400b851e 0x1b9c6a184070f66 0x23dc694891a802b) (w 0x1ec40fb80150173 0x6401786cb1076 0xdc00580050012 0x15c42d4804c8017)) (q (w 0x1b2c422880900b6 0x2400c800b000a 0xde66f8d9a802b 0xdc14984391c65) (w 0x25b43d888090522 0x64365883b108a 0x1402d85710012 0x2c64027801d051e))) (q (q (w 0x2e005801500f2 0x75c4f3909d0bb5 0x20ec42289cf1012 0x6414881ab0d8e) (w 0x5602d85710012 0xde05680710a4d 0x60a026ce570a5d 0x1c602a804f8036)) (q (w 0x31c4d784af0115 0x64038862b1aba 0xbc005800903ee 0x137426f8a7680e3) (w 0xec0c1408b8116 0x154004801900e2 0x31a038c6e7051e 0xa4c78e82910116)))) (q (q (q (w 0x2400c804f03ee 0x1c42cd80550016 0x7da038c28f005e 0x1ec4693408b8116) (w 0x10a400d86cb1076 0x106c045840d098e 0x1342cd82911aba 0x7dc00580090032)) (q (w 0x5bc1478071005e 0x13400540718016 0x22e03881d500f6 0x18ac0484015802a) (w 0x10ec0c88e3d0c1e 0x5482b804f0d26 0x6402a85211e3a 0x16742cd800b0012))) (q (q (w 0x1c404586e1041e 0x13e0aa886e802b 0x29d44ab80430661 0x11f40278b0f071e) (w 0x1ec4404835500d2 0x20ec42287a512da 0x29a400d86cb107a 0xaec01c8031023e)) (q (w 0x8dc106848b0816 0x230471e864d03f6 0x23c017809b0212 0x541488d5d07ea) (w 0x15c400580090032 0x16740b48b1900b6 0xa3c038808b0dc2 0x220a005c00b02de)))))) (q (q (q (q (q (w 0x273c50988f11a6e 0x2400c86c71076 0x2c1b781ab0686 0xc603183dc802b) (w 0xc201cc0691171 0xe2018c8470e52 0x1db441d80310f62 0x2400c8b3703ee)) (q (w 0x54005836f0686 0x29c0414015851e 0x54c47b891d085a 0x7dc24b85a91a4e) (w 0x1ec4421882d1402 0xf7442288091076 0x1436588470e52 0x282018cb370186))) (q (q (w 0x16a445b88cf031e 0x10b447b403983ee 0x349c13b827d12f6 0x7dc24b815702a6) (w 0xf741ed883b0f62 0x1436588470e52 0x166c00a80c3005e 0x2c1a180091956)) (q (w 0x34a405040558032 0x16a401c838f1176 0x18dc02a87b103ee 0x20ec1b783430062) (w 0x143658843102e 0x166c00a80c3005e 0x2400c800b1956 0x2f6c5af822c8063)))) (q (q (q (w 0x2884071842d1916 0x141c69384f500b2 0x233447083171172 0x27c24b836f0062) (w 0x20b441e87f103ee 0x20ec3d8896d1086 0x1436588451012 0x166c00a80c3005e)) (q (w 0x2400c800b1956 0xf340f4400b851e 0x191c10a8f6e802b 0xc63d980ac8033) (w 0x2f3201cc2990359 0x3b4a001c00307fe 0x1f2c0018bf90bde 0x2d6401589f50e86))) (q (q (w 0x1ec44e787f10a0e 0x6e2015c25d0dd6 0x31a02ac6ed0ce6 0x4f4017405180a2) (w 0x79409180a680b3 0x305c51080a1085a 0x15e451e406383ee 0x264031406982ae)) (q (w 0x34846938843105a 0x2024034883b0f62 0x23dc0fb86c5108a 0x35c4017800500b2) (w 0x18e00488e70016 0x2614063848b1349 0x29a404440719d2a 0x1c414b869305fe))))) (q (q (q (q (w 0x35a038c46f03ee 0x2f5c38b855d0ec6 0x3424046812f1836 0xa5c28387f11182) (w 0x1c4473891d00d2 0x20f422483250bde 0x3484422880912da 0x14e421488ab00c6)) (q (w 0xbc0fb850700b2 0x35c4363883b0f62 0x1a2c3f940598016 0x84c684808d01ce) (w 0x141c4b6883d1182 0xa5c41d87b10b76 0x348402c88e71236 0x7dc363883b0f62))) (q (q (w 0x2c01788ab1ae2 0x1ec405c40598012 0x1c636280639076 0x19c0ac8a71020d) (w 0x5c463c87110e96 0xd1439e82610552 0x16a4034850714d6 0x1ec447388d5123a)) (q (w 0x1ca442288091076 0x1b1c41e878d108e 0xbc45581f70a1e 0x19e02c800b1ae2) (w 0x17b201cc0391da9 0x349c63c84030e36 0x1ec453582a902e2 0x20f441d878d0fe6)))) (q (q (q (w 0xd1436385070b52 0x19c31b88e711aa 0xbc45581f70bde 0x19e0058d7100b2) (w 0x2d72041c5071c89 0x31e43878cad0722 0x7dc0b885a91a4e 0x1d44618408994d6)) (q (w 0x5640e9832f0e72 0x29c411882250722 0x30ec04180891a1e 0x20b43d8872914d6) (w 0x20ec423878d0f4a 0x1b144d1883d1086 0x235448d83450036 0x143c6b8806711ce))) (q (q (w 0x2c01788ab03ee 0x2472005c00900b2 0x36463240599ba2 0x14044eb87f10a32) (w 0x20e2c0828280cf 0x5540348401012e 0xbac10f84490b52 0x140428b88e705c2)) (q (w 0x275c3d888090ae6 0x109c41e883b108a 0x2c47389051182 0xa3c01782a303ee) (w 0x202402540698012 0x20ec42289d70f62 0x33ac6b886c7107a 0x1ba400581b1120a))))))) (q (q (q (q (q (q (w 0x35c401788ab03ee 0x20c244400b80d2 0x16a46938cdf0802 0x12e2b9847d0a2e) (w 0x22034c19704bd 0x16f45d0400b8016 0x20e1b2883b139e 0x20ec4e782910189)) (q (w 0x14aa044c0051e72 0x5601a8527002a 0x105c4f386eb1555 0xda045c57100b6) (w 0x8429580150106 0x211440484230116 0xf4363883b139e 0x32e469d40158112))) (q (q (w 0x35044f3838d0dd6 0x20ec42289cf1012 0x15c402d8b191e72 0x141bc830b0622) (w 0xde005801500ba 0x176005836d00f9 0x101c04d814b0031 0xd043d9811309fa)) (q (w 0x14ac0ea810f1a86 0x6d40dc82b10a4e 0x21c339838d04d2 0xdb402e8d4113ce) (w 0x14aa00cc0210016 0x13a018c5270062 0x279c37588c1068e 0x21e01e804f9a82)))) (q (q (q (w 0x21c018c05b0061 0x1ec44e780210032 0xdc01e86c71076 0x10ec5344015802a) (w 0x141c7af4019930a 0x19cc3758019133e 0x273c00a8d4113ce 0xf4363883b0f62)) (q (w 0xde005836d00fa 0x11246a0802b13cd 0x20ec4e7883d064a 0x14ba015c03d0d8e) (w 0xf344c2841b1b62 0xdc015805b006a 0x3492015c291002a 0x273c02740358b5a))) (q (q (w 0xf4363883b0f62 0x14840c840378056 0x166c269803f1aba 0x4c188864d0b3a) (w 0x19cc3758d250c56 0xfe0058d4113ce 0xde40ea807b0099 0x2dc361404d8016)) (q (w 0xfc4308a0113ba 0xac00a80370106 0x2b9c04080fa806f 0x277c0ea80510c56) (w 0x349437680290ce6 0x1b1c41d89cf0016 0x16cc02d804d007a 0x5601b802b002a))))) (q (q (q (q (w 0xac00a8371027d 0xa601188a4802b 0xa4654802310e5 0x241406f883d13ae) (w 0x2c1b6805e8047 0xb410880648053 0x2c035805712ca 0x2e6479140298052)) (q (w 0x16cc015c7b1139e 0x20ec01180291182 0x3c8a011c01501be 0xa44011402d8b66) (w 0x2e6455588ba806f 0x202441d89cf0b5a 0xd201fc8d5108a 0x273c01f85710622))) (q (q (w 0x2c01180df1076 0x1d46ae4035806e 0x4e0058013007f 0x19cc00985b3008d) (w 0xdc01a802d1af2 0x20ec3d889cf0046 0x2ea011c01501be 0x108c46085b31f46)) (q (w 0x202441d87b1139e 0xf5448280df108a 0x8e00580150046 0x19c37687610195) (w 0x20f42b985ad0242 0xf4363883b139e 0x5419289050052 0x27bc2008bf8806b)))) (q (q (q (w 0x22f444f886d2082 0x273c41e89d70056 0xf4363883b0f62 0x19f43a187cb0b66) (w 0x301c6bc8b1b19c6 0x8c2248035005a 0x1b1c41d87b1139e 0x542015c015007a)) (q (w 0x2abc69c822f019e 0x21f4457828918ba 0xf5436b8a8d118a 0x24142d9803d0016) (w 0x273c41e878d064a 0x2114404883b12da 0xac00a803d0d8e 0x20ec4e7802b018a))) (q (q (w 0xa44015c03d0d8e 0x9c31580a2806b 0x1ec44048d250ae6 0x20ec42289d7139e) (w 0x9e4828365107a 0x35e402386730025 0x20ec3d889cf005a 0xac01a802706ca)) (q (w 0x4e2d980150046 0x4c01a806f06c9 0x21b422383aa8027 0x117437882f703b6) (w 0x273c1928bb707aa 0xec76b883b0f62 0x17400582910026 0x230403b8904802b)))))) (q (q (q (q (q (w 0xec361883b0f62 0x562d980150026 0xec48e80b30d95 0x540098bb70047) (w 0x3243b08066802b 0x28d2013c573163a 0x2354365883b139e 0x4c5db803b1182)) (q (w 0x16b40134013802a 0x5641d89cf107a 0x322c1fa8a210169 0x3d40b0807f001a) (w 0xf5402a81b512ca 0xa74005836d013e 0x1ec41f288090b5a 0x1a0c41d8845139e))) (q (q (w 0x1b1c12c86730d0a 0x1b1a006c5ad082e 0xc940068905002a 0x4c148803d0052) (w 0x2cc363400d9182 0x56006803d123a 0xe341f9857116cd 0x195c37782731b7e)) (q (w 0x20b44e788090d72 0x20ec42284f50182 0x1406f88f71086 0x437400a8025061a) (w 0x2c1b68013001a 0x562d98346801b 0x230400688d5007a 0x9c01280cc804f)))) (q (q (q (w 0x23541d080130016 0xc2006c8c1001a 0xcc01c867315d6 0x284c1c680b11c42) (w 0x8441d8257139e 0x3400580db0d86 0x3414b80db000a 0x4c713891a8027)) (q (w 0x22ac532883b139e 0x164006841910f2 0x22ac532883b139e 0xd2c04a401390f2) (w 0x20f44eb806118ba 0x24141fb8a651076 0x3400988791156 0x101c58c8e808027))) (q (q (w 0x2a401c8ed511b2 0x6f40588257060a 0xa5c00640218016 0x841c680cc804f) (w 0x16cc12c891b01b6 0x37c39180ba8043 0x241404f80db11ee 0x246c2d982588053)) (q (w 0x131401080290057 0x4c1ea802711aa 0x2f2010c00b001a 0x2fc1d98ab10206) (w 0xf5406d842309ea 0x273c421882d0396 0x273c50986c31076 0x9e04f86c31076))))) (q (q (q (q (w 0xac01380db0009 0x8414b88d5098a 0x4e006800b0026 0x248c009828f0019) (w 0x34380800a801b 0x54460400b8012 0x2c490400d91aa 0x5600083f68027)) (q (w 0x8601e80db0f29 0x4844bd8c612125 0x9e41d89cf19c6 0x8140d786930139) (w 0x7c14a80271246 0x23544f484791436 0x239c36389d9107a 0x2c49084f10416))) (q (q (w 0x20f406d80de804f 0x1e5414b88d50002 0x24844558027007a 0x20ea013c9050016) (w 0x14040344029a146 0xac0fb80288057 0x27a4631801f0e6e 0x69c1f6883d13ae)) (q (w 0x13c4455891b0d86 0x2c013801b1242 0x2d200fc009120a 0x14c66b40038006) (w 0x198c2be8aba804f 0x141c0018d268053 0x1fc43d889e70b5a 0x277441e883b0b86)))) (q (q (q (w 0x105c34286830d8e 0x4c2bb85ad0082 0x16e47d340038bde 0x47c013402b89ea) (w 0x1444c2402792f6 0x195c3318026805b 0x161c015897a804f 0x13d45f480270db2)) (q (w 0x2d94671802d11ee 0x286c011889311aa 0x27a441689cf1012 0x20f4421883b108a) (w 0x7c01d80110d8a 0x4600980031156 0x29f2011d0dd0f1d 0x9c55d895d03e6))) (q (q (w 0xb447b84f51b4e 0x286c5b288d519c6 0x27a4000882d139e 0x1b1441e88431076) (w 0x161c4bc80c8804f 0x70436c8a1b1182 0x1aac4f489cf163e 0x20f441d8a010ce6)) (q (w 0x9c2d986c70f1e 0x4c00881cb0046 0x248c455801f0006 0x24842bb80a48007) (w 0x46005800303ee 0x6bc23b85a70445 0x3c246f288d50fe2 0x92455d80fd107a))))))))) (q (q (q (q (q (q (w 0x22ac01d88930d8a 0x1a4c0fb89210aee 0x7e00580030022 0x169c0ad801911ed) (w 0xd3c78488d5035e 0x24842bb88ab0492 0xc008869303ee 0x95200cc00b003e)) (q (w 0x6430886070852 0xc0fb80110d26 0x248c4cf878e8007 0x2872008c0031236) (w 0x15dc6908a3d17ca 0x202441d87b10fe2 0x1c743b28001108a 0x20f44f48a1b0856))) (q (q (w 0xa4455891b1296 0xc00d801103ee 0x23fa001c00b1242 0x2c77e40118016) (w 0x20f400a80128017 0x235200ac01b0d86 0x6361883d0002 0xa00ac0151155)) (q (w 0x22f200ac015007a 0x1400040198126 0xf400a8021052e 0x2400988ab0006) (w 0x2001c2a30003 0x15dc0574015851e 0x862c68ab6803f 0x8e363896f0699)))) (q (q (q (w 0x3600a800d1245 0x20f2001c003003d 0x3754471401f9cd2 0x20f44f483cf0af6) (w 0x5c00d88d50d8a 0x400681f7000e 0xa60c28070804f 0x9e013800d03ee)) (q (w 0x92015c577079d 0xac0148001051e 0x394c41e89e903ee 0x2f6a013c00d004e) (w 0x4a014c5e10b5e 0x1a439b4027804e 0x10c7af85d90942 0x141c69085a9143a))) (q (q (w 0x2e145a089cb0466 0x7dc46a87f10aee 0x1ec401389e9002a 0x20f442288091076) (w 0x4c006801b0d8a 0xae00a8044804f 0x20f44f481a9079d 0x6600c88ca805b)) (q (w 0x248c460802310f1 0x400a802511aa 0x1a4c1908a688047 0x1ec40cd40318002) (w 0xd636280339076 0x940fb80330d8d 0x8e0008023002a 0xba019c03b0089))))) (q (q (q (q (w 0xc4019402f8046 0x5401780270046 0xb601686c68063 0x5c3b6800b1079) (w 0x400a80310046 0xb400a80230066 0x2e011802f03ee 0x2352006c1f70019)) (q (w 0x1b1400689230b86 0x66200bc00b000a 0x30bc7ca804919c2 0x1a4c070864f006a) (w 0x340398015002e 0x4013800b000a 0x141c02589048047 0x275c00685ef0046))) (q (q (w 0x202441d87b1107a 0x1401386c5108a 0x195c5a040238016 0x8c00e801701a2) (w 0x14362883d13d2 0xac00680270016 0x2aea006c00b000a 0x7dc0068b870aee)) (q (w 0x4c0058005002e 0x21e417d88928017 0x5e03186c2801b 0x3cda001ca010005) (w 0x940058023802a 0x2aa013c001002a 0x400a8007030a 0x62011c00b0046)))) (q (q (q (w 0x4c49188d5146a 0x14361883b139e 0x1bb4339803e8033 0x640398eab0006) (w 0x1b0c41d89cf018a 0xf5401380050026 0x400a80231246 0xa6c58d806c8007)) (q (w 0x200cc9cf13d2 0x28d4460402382de 0x273c49188d5002a 0x8c60e86c31076) (w 0xc005800d0006 0x20f400c80128047 0xec49186c31076 0x8c00188d5120a))) (q (q (w 0x6600a81048007 0x5a001c00b0006 0x16a40ad40178036 0x6e00181f711ee) (w 0x34842d48085001d 0x21143d8801b0022 0x1e400286c31076 0x7dc00582d3000e)) (q (w 0x2c79b80010006 0x7c361400f802a 0x56c01080288023 0x23dc4f4880909ea) (w 0x20f442286630cca 0x15dc06f8011120a 0x1400181f711aa 0x1c04f800f07aa)))))) (q (q (w 0x5479b80130002 0x34400b40058016 0x2d0414a8657003a 0x15dc361883d13d2) (w 0x540128c1d03ee 0x4c00080050006 0x640058005001a 0x2400082910016)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h58 h59 h61 h64 h89 h107 h112 h114 h120 h122 h123 h125 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have u48 := (R (R (R Z4140 u50 50) u112 112) u114 114)
  have u56 := (R (R (R Z4149 u50 50) u114 114) u120 120)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3758,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1013,(R u1 Z1655 1),Z2627⟩,⟨⟨(R Z471 u66 66),Z4030,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1184 u8 8),Z1881,(R u56 Z2813 56)⟩,⟨⟨(R u6 Z647 6),Z4112,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1407,(R u57 Z2070 57),(R u128 Z3294 128)⟩,⟨(R u89 (R u65 Z832 65) 89),Z1526,(R u48 Z2340 48),Z3521⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3806,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1057,(R (R Z1742 u66 66) u114 114),(R u56 Z2665 56)⟩,⟨⟨Z528,Z4049,Z528,Z528⟩,(R u89 Z1263 89),(R u6 Z1921 6),(R Z2853 u120 120)⟩,⟨⟨(R u7 Z688 7),(R (R Z4151 u50 50) u114 114),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1424,Z2156,Z3331⟩,⟨Z902,Z1547,(R Z2378 u112 112),Z3579⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3861,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1099 70),(R (R Z1794 u67 67) u107 107),(R Z2722 u61 61)⟩,⟨⟨Z569,(R (R Z4070 u50 50) u114 114),Z569,Z569⟩,(R (R Z1344 u25 25) u59 59),(R u7 Z1962 7),Z3052⟩,⟨(R u71 Z726 71),(R Z1478 u125 125),Z2263,Z3384⟩,⟨Z939,Z1575,Z2396,Z3632⟩⟩,⟨⟨⟨Z437,Z3883,Z437,Z437⟩,(R u71 Z1144 71),Z1839,Z2762⟩,⟨⟨Z612,Z4090,Z612,Z612⟩,Z1382,(R u71 Z2002 71),(R u128 Z3198 128)⟩,⟨Z777,Z1502,Z2306,Z3443⟩,⟨Z981,(R Z1613 u64 64),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1027 u5 5),(R u65 Z1673 65),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u43 Z481 43),Z4034,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1200,Z1889,Z2820⟩,⟨⟨(R u6 Z653 6),Z4118,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1411,(R u57 (R u43 Z2078 43) 57),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩,⟨Z850,Z1531,(R u48 Z2345 48),Z3546⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3827,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),Z1746,Z2682⟩,⟨⟨(R Z551 u44 44),Z4054,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1292 u25 25) u58 58),(R u70 Z1935 70),(R Z2857 u120 120)⟩,⟨⟨(R u7 Z697 7),Z4156,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1449 u25 25),(R Z2165 u105 105),Z3339⟩,⟨Z909,Z1553,(R u48 (R u43 Z2383 43) 48),Z3595⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3866,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,Z1799,Z2736⟩,⟨⟨Z577,Z4075,Z577,Z577⟩,(R u89 Z1350 89),(R u7 Z1971 7),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨(R u71 Z732 71),Z1485,(R (R Z2270 u107 107) u112 112),Z3390⟩,⟨(R Z950 u67 67),Z1581,Z2422,Z3642⟩⟩,⟨⟨⟨(R Z446 u2 2),Z4015,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u71 Z1152 71),Z1845,Z2788⟩,⟨⟨Z622,Z4096,Z622,Z622⟩,Z1386,Z2011,Z3211⟩,⟨(R (R Z791 u72 72) u112 112),Z1509,(R (R Z2325 u105 105) u125 125),Z3469⟩,⟨Z989,(R u128 Z1623 128),(R u57 Z2505 57),Z3716⟩⟩⟩,⟨⟨⟨⟨Z161,Z3784,Z161,Z161⟩,Z1039,Z1698,Z2647⟩,⟨⟨(R Z495 u3 3),Z4039,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u121 (R u89 Z1249 89) 121),(R Z1900 u69 69),Z2832⟩,⟨⟨(R u70 Z668 70),(R (R Z4133 u50 50) u114 114),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,Z2124,Z3318⟩,⟨Z873,Z1536,Z2360,Z3568⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3833,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1076 6),(R u43 Z1757 43),(R (R Z2695 u114 114) u120 120)⟩,⟨⟨Z557,Z4060,Z557,Z557⟩,(R u89 Z1298 89),(R u70 Z1944 70),(R u56 Z2865 56)⟩,⟨⟨(R u7 Z704 7),Z4161,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1454 u25 25) u61 61),(R Z2169 u122 122),Z3353⟩,⟨(R Z921 u3 3),Z1564,(R u48 (R u43 Z2387 43) 48),Z3610⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z3875,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R u7 Z1118 7),(R Z1824 u44 44),(R Z2750 u125 125)⟩,⟨⟨Z590,Z4079,Z590,Z590⟩,(R Z1373 u123 123),(R u7 Z1978 7),(R u128 Z3097 128)⟩,⟨(R u48 Z746 48),Z1490,Z2276,Z3417⟩,⟨Z965,Z1585,(R (R Z2431 u107 107) u112 112),Z3653⟩⟩,⟨⟨⟨Z454,Z4019,Z454,Z454⟩,Z1158,Z1849,(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R Z631 u69 69),Z4101,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1390,(R u56 Z2023 56),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z802 1),Z1516,Z2329,Z3491⟩,⟨Z999,(R u128 Z1633 128),Z2606,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3791,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1051 u69 69),Z1720,Z2655⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4045,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u121 (R u89 Z1257 89) 121),(R u6 Z1909 6),Z2846⟩,⟨⟨(R u70 Z677 70),Z4139,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1419,(R (R Z2140 u44 44) u58 58),Z3323⟩,⟨(R (R Z895 u66 66) u114 114),Z1540,Z2365,Z3574⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3854,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1091 70),Z1773,Z2707⟩,⟨⟨Z564,Z4064,Z564,Z564⟩,Z1312,(R u70 Z1950 70),(R (R u56 Z2884 56) u64 64)⟩,⟨(R u71 Z717 71),(R u89 Z1465 89),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3376⟩,⟨Z929,Z1569,(R u48 Z2392 48),Z3616⟩⟩,⟨⟨⟨Z425,Z3879,Z425,Z425⟩,(R u7 Z1127 7),Z1829,(R u56 Z2755 56)⟩,⟨⟨(R Z602 u5 5),Z4085,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1378,(R u71 Z1994 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u48 Z758 48),Z1494,(R Z2299 u61 61),Z3427⟩,⟨Z975,Z1599,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3661⟩⟩,⟨⟨⟨Z463,(R (R Z4025 u50 50) u114 114),Z463,Z463⟩,Z1174,(R Z1874 u5 5),(R u56 Z2809 56)⟩,⟨⟨(R u6 Z638 6),Z4107,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1394,(R (R (R Z2061 u72 72) u112 112) u120 120),(R u128 Z3246 128)⟩,⟨(R u65 Z821 65),Z1520,(R u48 Z2333 48),Z3510⟩,⟨Z1003,(R u1 Z1647 1),(R Z2616 u59 59),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1015,(R u1 Z1656 1),Z2630⟩,⟨⟨(R Z472 u66 66),Z4031,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1190,Z1883,(R u56 Z2814 56)⟩,⟨⟨(R u6 Z648 6),Z4114,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1408,(R u57 Z2072 57),(R u128 Z3297 128)⟩,⟨(R u89 (R u65 Z835 65) 89),Z1528,(R u48 Z2341 48),Z3522⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3823,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1060 6),(R (R Z1743 u66 66) u114 114),(R u56 Z2666 56)⟩,⟨⟨Z529,Z4050,Z529,Z529⟩,Z1269,(R u6 Z1923 6),(R Z2854 u120 120)⟩,⟨⟨(R u7 Z691 7),(R (R Z4152 u50 50) u114 114),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1426,Z2158,Z3333⟩,⟨Z903,Z1549,(R Z2379 u112 112),Z3589⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3862,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1100 70),(R (R Z1796 u67 67) u107 107),(R Z2725 u61 61)⟩,⟨⟨Z574,Z4071,Z574,Z574⟩,(R (R Z1345 u25 25) u59 59),(R u7 Z1965 7),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z727 71),Z1481,Z2264,Z3385⟩,⟨Z942,Z1576,Z2398,Z3633⟩⟩,⟨⟨⟨Z440,Z3884,Z440,Z440⟩,(R u71 Z1146 71),Z1840,(R u56 Z2767 56)⟩,⟨⟨Z613,Z4091,Z613,Z613⟩,Z1383,(R u71 Z2003 71),(R u128 Z3199 128)⟩,⟨(R (R Z787 u72 72) u112 112),Z1505,Z2311,Z3445⟩,⟨Z984,(R u128 Z1617 128),(R u57 Z2499 57),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1032,(R u65 Z1679 65),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u43 Z484 43),Z4035,(R u43 Z484 43),(R u43 Z484 43)⟩,(R (R Z1213 u72 72) u120 120),Z1890,Z2821⟩,⟨⟨(R u70 Z661 70),Z4120,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,(R u57 (R u43 Z2080 43) 57),(R u128 (R (R Z3315 u112 112) u120 120) 128)⟩,⟨Z856,Z1533,Z2346,Z3563⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3828,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),(R u43 Z1748 43),Z2683⟩,⟨⟨Z554,(R (R Z4056 u50 50) u114 114),Z554,Z554⟩,(R (R Z1293 u25 25) u58 58),(R u70 Z1938 70),(R u56 Z2860 56)⟩,⟨⟨(R u7 Z700 7),Z4157,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1450 u25 25) u61 61),(R (R Z2166 u105 105) u122 122),Z3341⟩,⟨Z911,Z1555,(R u48 Z2384 48),Z3596⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3868,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,Z1800,Z2742⟩,⟨⟨Z578,Z4076,Z578,Z578⟩,Z1353,(R u7 Z1974 7),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨Z735,Z1486,(R (R Z2271 u107 107) u112 112),Z3412⟩,⟨Z951,Z1582,Z2424,Z3645⟩⟩,⟨⟨⟨Z450,Z4016,Z450,Z450⟩,(R u71 Z1153 71),Z1846,(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z625,Z4097,Z625,Z625⟩,Z1387,(R u48 Z2016 48),Z3231⟩,⟨Z792,Z1510,(R Z2326 u125 125),Z3470⟩,⟨Z990,(R u128 Z1626 128),(R u57 Z2506 57),Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3786,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1043,Z1704,(R u56 Z2652 56)⟩,⟨⟨Z501,(R (R Z4041 u50 50) u114 114),Z501,Z501⟩,(R u121 (R u89 Z1251 89) 121),(R Z1901 u69 69),Z2843⟩,⟨⟨(R u70 Z670 70),Z4134,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1416,Z2126,Z3319⟩,⟨Z876,Z1537,Z2361,Z3569⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3835,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1077 6),(R u43 Z1760 43),(R (R Z2696 u114 114) u120 120)⟩,⟨⟨Z560,Z4061,Z560,Z560⟩,(R u89 Z1301 89),(R u70 Z1946 70),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4165,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u89 Z1455 89),(R u43 Z2183 43),Z3372⟩,⟨Z925,Z1565,(R u48 (R u43 Z2388 43) 48),Z3613⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z3876,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R u7 Z1120 7),(R Z1825 u44 44),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z596,Z4081,Z596,Z596⟩,Z1375,(R u71 Z1988 71),Z3098⟩,⟨(R u48 Z749 48),Z1491,Z2280,Z3420⟩,⟨Z966,Z1586,(R (R Z2433 u107 107) u112 112),Z3654⟩⟩,⟨⟨⟨Z457,Z4020,Z457,Z457⟩,Z1163,Z1850,Z2806⟩,⟨⟨(R Z632 u69 69),Z4102,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1391,(R u56 (R u48 Z2025 48) 56),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u1 Z804 1),Z1517,(R u48 Z2330 48),Z3495⟩,⟨Z1000,Z1634,Z2610,Z3733⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3792,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1053 u69 69),Z1721,Z2656⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4046,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u121 (R u89 Z1258 89) 121),(R u6 Z1912 6),Z2847⟩,⟨⟨(R u70 Z679 70),(R (R Z4147 u50 50) u114 114),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1420,(R (R Z2141 u44 44) u58 58),Z3325⟩,⟨(R (R Z896 u66 66) u114 114),Z1541,Z2372,Z3575⟩⟩,⟨⟨⟨Z368,Z3858,Z368,Z368⟩,(R u70 Z1093 70),Z1775,Z2712⟩,⟨⟨Z566,Z4065,Z566,Z566⟩,(R Z1321 u122 122),(R u70 Z1951 70),(R (R u56 Z2885 56) u64 64)⟩,⟨(R u71 Z720 71),(R u89 Z1466 89),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3378⟩,⟨Z931,Z1570,(R u43 Z2393 43),Z3618⟩⟩,⟨⟨⟨Z431,Z3880,Z431,Z431⟩,(R u7 Z1129 7),Z1833,(R u56 Z2756 56)⟩,⟨⟨Z607,Z4087,Z607,Z607⟩,Z1379,(R u71 Z1997 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z760 u8 8),Z1497,(R Z2300 u61 61),Z3432⟩,⟨Z977,(R Z1609 u64 64),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3663⟩⟩,⟨⟨⟨Z466,Z4026,Z466,Z466⟩,(R u56 Z1176 56),(R Z1875 u5 5),(R u56 Z2810 56)⟩,⟨⟨(R u6 Z641 6),Z4108,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1395,(R (R (R Z2062 u72 72) u112 112) u120 120),(R u128 Z3247 128)⟩,⟨(R u65 Z824 65),Z1522,Z2335,Z3512⟩,⟨Z1004,(R u1 Z1649 1),(R Z2618 u59 59),Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3760,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1019,(R u1 Z1659 1),Z2639⟩,⟨⟨Z474,Z4032,Z474,Z474⟩,Z1191,Z1884,(R u56 Z2815 56)⟩,⟨⟨(R u6 Z650 6),(R (R Z4116 u50 50) u114 114),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1409,(R u57 Z2074 57),(R u128 Z3303 128)⟩,⟨Z845,Z1529,(R u48 Z2342 48),Z3524⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3825,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1063 6),(R (R Z1744 u66 66) u114 114),Z2667⟩,⟨⟨Z532,Z4051,Z532,Z532⟩,Z1286,(R u6 Z1924 6),(R Z2855 u120 120)⟩,⟨⟨(R u7 Z694 7),Z4153,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,Z2161,Z3335⟩,⟨Z905,Z1550,(R Z2381 u112 112),Z3591⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3863,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1102 70),(R (R Z1797 u67 67) u107 107),Z2729⟩,⟨⟨Z575,Z4072,Z575,Z575⟩,(R (R Z1346 u25 25) u59 59),(R u7 Z1967 7),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u71 Z729 71),Z1482,Z2265,Z3386⟩,⟨(R Z945 u67 67),Z1578,(R u43 Z2399 43),Z3635⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3885,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1148 71),Z1841,(R u56 Z2768 56)⟩,⟨⟨Z616,Z4093,Z616,Z616⟩,Z1384,(R u71 Z2004 71),(R u128 Z3200 128)⟩,⟨(R (R Z789 u72 72) u112 112),Z1506,Z2317,Z3446⟩,⟨Z986,(R u128 Z1620 128),(R u57 Z2502 57),Z3713⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3764,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1034,(R (R Z1687 u105 105) u113 113),(R Z2645 u123 123)⟩,⟨⟨(R u43 Z490 43),Z4036,(R u43 Z490 43),(R u43 Z490 43)⟩,(R (R Z1214 u72 72) u120 120),Z1892,Z2823⟩,⟨⟨(R u70 Z664 70),Z4121,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1413,(R u57 Z2081 57),(R u128 (R (R Z3316 u112 112) u120 120) 128)⟩,⟨(R (R Z868 u2 2) u50 50),Z1534,Z2348,Z3564⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3829,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1073 6),(R u43 Z1751 43),Z2693⟩,⟨⟨Z555,Z4057,Z555,Z555⟩,(R (R Z1294 u25 25) u58 58),(R u70 Z1940 70),(R u56 Z2862 56)⟩,⟨⟨(R u7 Z701 7),Z4159,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1451 u25 25) u61 61),(R (R Z2167 u105 105) u122 122),Z3351⟩,⟨Z913,Z1562,(R u48 Z2385 48),Z3602⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z3873,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R u7 Z1113 7),Z1805,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z579,Z4077,Z579,Z579⟩,(R u89 Z1359 89),(R u7 Z1976 7),(R u128 Z3095 128)⟩,⟨Z739,Z1487,(R (R Z2272 u107 107) u112 112),Z3413⟩,⟨Z957,Z1583,(R (R Z2429 u107 107) u112 112),Z3651⟩⟩,⟨⟨⟨Z451,Z4017,Z451,Z451⟩,(R u71 Z1155 71),Z1847,(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R Z627 u69 69),Z4099,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1388,(R u56 (R u48 Z2019 48) 56),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z795 1),Z1511,(R (R Z2327 u105 105) u125 125),Z3472⟩,⟨Z993,Z1627,(R Z2511 u50 50),Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3787,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1045,(R (R Z1716 u2 2) u50 50),(R u56 Z2653 56)⟩,⟨⟨Z503,Z4042,Z503,Z503⟩,(R u121 (R u89 Z1252 89) 121),(R Z1902 u69 69),Z2844⟩,⟨⟨(R u70 Z674 70),Z4137,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,Z2135,Z3320⟩,⟨Z882,Z1538,Z2362,Z3570⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3837,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1086 70),(R u43 Z1763 43),(R (R Z2699 u114 114) u120 120)⟩,⟨⟨Z562,Z4062,Z562,Z562⟩,(R u89 Z1303 89),(R u70 Z1947 70),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z709,Z4166,Z709,Z709⟩,(R u89 Z1459 89),(R u43 Z2185 43),Z3373⟩,⟨Z926,Z1566,(R u48 (R u43 Z2389 43) 48),Z3614⟩⟩,⟨⟨⟨Z421,Z3877,Z421,Z421⟩,(R u7 Z1124 7),Z1827,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z599,(R (R Z4083 u50 50) u114 114),Z599,Z599⟩,Z1376,(R u71 Z1991 71),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u48 Z752 48),Z1492,Z2283,Z3422⟩,⟨Z972,Z1587,(R u48 Z2439 48),Z3656⟩⟩,⟨⟨⟨Z459,Z4021,Z459,Z459⟩,(R u56 Z1170 56),Z1851,(R u56 Z2807 56)⟩,⟨⟨Z633,Z4104,Z633,Z633⟩,Z1392,(R u56 (R u48 Z2028 48) 56),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z808 1),Z1518,(R u48 Z2331 48),Z3500⟩,⟨Z1001,Z1640,Z2613,Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3801,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1055 u69 69),Z1724,Z2657⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4047,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u121 (R u89 Z1260 89) 121),(R u6 Z1918 6),Z2849⟩,⟨⟨Z682,(R (R Z4148 u50 50) u114 114),Z682,Z682⟩,Z1421,(R Z2142 u58 58),Z3327⟩,⟨Z898,Z1545,Z2374,Z3577⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3859,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1095 70),Z1778,Z2713⟩,⟨⟨Z567,Z4066,Z567,Z567⟩,Z1322,Z1952,(R u57 Z2926 57)⟩,⟨(R u71 Z721 71),Z1468,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3380⟩,⟨Z933,Z1571,(R u43 Z2394 43),Z3619⟩⟩,⟨⟨⟨Z433,Z3881,Z433,Z433⟩,(R u7 Z1130 7),Z1834,(R u56 Z2757 56)⟩,⟨⟨Z609,Z4088,Z609,Z609⟩,Z1380,(R u71 Z1999 71),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z768,Z1499,(R Z2302 u61 61),Z3437⟩,⟨Z978,(R Z1610 u64 64),(R (R u48 Z2459 48) u64 64),Z3670⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4027,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u56 Z1178 56),Z1879,(R u56 Z2811 56)⟩,⟨⟨(R u6 Z642 6),Z4110,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1405,(R (R (R Z2063 u72 72) u112 112) u120 120),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u89 (R u65 Z826 65) 89),Z1523,Z2337,Z3517⟩,⟨Z1006,(R u1 Z1650 1),(R Z2619 u59 59),Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R u65 Z1670 65),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u43 Z478 43),Z4033,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1194,Z1886,Z2817⟩,⟨⟨(R u6 Z651 6),Z4117,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1410,(R u57 (R u43 Z2076 43) 57),(R u128 (R (R Z3311 u112 112) u120 120) 128)⟩,⟨Z847,Z1530,(R u48 Z2343 48),Z3545⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3826,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1067 6),(R (R Z1745 u66 66) u114 114),Z2681⟩,⟨⟨(R Z550 u44 44),Z4052,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1291 u25 25) u58 58),(R u6 Z1925 6),(R Z2856 u120 120)⟩,⟨⟨(R u7 Z695 7),Z4155,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1431,(R (R Z2164 u105 105) u122 122),Z3337⟩,⟨Z907,Z1552,Z2382,Z3593⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3864,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1103 70),(R (R Z1798 u67 67) u107 107),Z2730⟩,⟨⟨Z576,Z4074,Z576,Z576⟩,(R (R Z1348 u25 25) u59 59),(R u7 Z1968 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u71 Z730 71),Z1483,Z2269,Z3388⟩,⟨(R Z947 u67 67),Z1579,(R u43 Z2401 43),Z3641⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3886,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1150 71),Z1842,Z2787⟩,⟨⟨Z619,(R (R Z4095 u50 50) u114 114),Z619,Z619⟩,Z1385,Z2005,(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R Z790 u72 72) u112 112),Z1508,(R (R Z2323 u105 105) u125 125),Z3462⟩,⟨Z987,(R u128 Z1622 128),(R u57 Z2503 57),Z3715⟩⟩⟩,⟨⟨⟨⟨Z141,Z3773,Z141,Z141⟩,Z1037,Z1693,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u43 Z493 43),Z4037,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u121 (R u89 Z1246 89) 121),Z1895,Z2824⟩,⟨⟨(R u70 Z667 70),Z4122,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1414,Z2117,Z3317⟩,⟨Z872,Z1535,Z2354,Z3566⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3830,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1074 6),(R u43 Z1754 43),(R (R Z2694 u114 114) u120 120)⟩,⟨⟨Z556,Z4058,Z556,Z556⟩,(R u89 Z1297 89),(R u70 Z1941 70),(R u56 Z2863 56)⟩,⟨⟨(R u7 Z703 7),Z4160,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1453 u25 25) u61 61),(R (R Z2168 u105 105) u122 122),Z3352⟩,⟨Z916,Z1563,(R u48 Z2386 48),Z3603⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3874,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1116 7),(R Z1820 u44 44),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z580,Z4078,Z580,Z580⟩,Z1365,(R u7 Z1977 7),(R u128 Z3096 128)⟩,⟨Z745,Z1488,(R (R Z2274 u107 107) u112 112),Z3415⟩,⟨Z963,Z1584,(R (R Z2430 u107 107) u112 112),Z3652⟩⟩,⟨⟨⟨Z453,Z4018,Z453,Z453⟩,(R u71 Z1156 71),Z1848,(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R Z628 u69 69),Z4100,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1389,(R u48 Z2022 48),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u1 Z798 1),Z1514,(R (R Z2328 u105 105) u125 125),Z3488⟩,⟨Z998,(R u128 Z1628 128),Z2594,Z3721⟩⟩⟩,⟨⟨⟨⟨Z187,Z3789,Z187,Z187⟩,Z1048,(R (R Z1718 u2 2) u50 50),(R u56 Z2654 56)⟩,⟨⟨Z506,Z4043,Z506,Z506⟩,(R u121 (R u89 Z1255 89) 121),Z1905,Z2845⟩,⟨⟨(R u70 Z676 70),Z4138,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1418,(R (R Z2138 u44 44) u58 58),Z3321⟩,⟨(R (R Z894 u66 66) u114 114),Z1539,Z2363,Z3572⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3840,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1089 70),(R Z1769 u3 3),Z2700⟩,⟨⟨Z563,Z4063,Z563,Z563⟩,Z1307,(R u70 Z1949 70),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4167,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u89 Z1460 89),(R u43 Z2188 43),Z3375⟩,⟨Z928,Z1567,(R u48 Z2390 48),Z3615⟩⟩,⟨⟨⟨Z424,Z3878,Z424,Z424⟩,(R u7 Z1126 7),Z1828,Z2753⟩,⟨⟨(R Z601 u5 5),Z4084,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1377,(R u71 Z1993 71),Z3158⟩,⟨(R u48 Z755 48),Z1493,(R Z2297 u61 61),Z3424⟩,⟨Z973,Z1595,(R u48 Z2444 48),Z3658⟩⟩,⟨⟨⟨Z460,Z4023,Z460,Z460⟩,(R u56 Z1172 56),Z1852,(R u56 Z2808 56)⟩,⟨⟨(R u6 Z635 6),(R (R Z4106 u50 50) u114 114),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1393,Z2038,(R u128 Z3245 128)⟩,⟨(R u1 Z811 1),Z1519,(R u48 Z2332 48),Z3505⟩,⟨Z1002,(R u1 Z1644 1),(R Z2615 u59 59),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3803,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1056 u69 69),Z1730,(R u56 Z2664 56)⟩,⟨⟨Z527,Z4048,Z527,Z527⟩,(R u121 (R u89 Z1261 89) 121),(R u6 Z1920 6),Z2850⟩,⟨⟨Z686,(R (R Z4150 u50 50) u114 114),Z686,Z686⟩,Z1422,Z2154,Z3328⟩,⟨Z900,Z1546,(R Z2376 u112 112),Z3578⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3860,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1097 70),Z1784,(R Z2721 u61 61)⟩,⟨⟨Z568,Z4068,Z568,Z568⟩,Z1328,Z1958,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨(R u71 Z723 71),(R u89 Z1471 89),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3382⟩,⟨Z937,Z1573,(R u43 Z2395 43),Z3620⟩⟩,⟨⟨⟨Z434,Z3882,Z434,Z434⟩,(R u71 Z1142 71),Z1837,Z2761⟩,⟨⟨Z610,Z4089,Z610,Z610⟩,Z1381,(R u71 Z2000 71),(R (R Z3184 u58 58) u64 64)⟩,⟨Z771,Z1500,Z2304,Z3441⟩,⟨Z980,(R Z1612 u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3707⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4029,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u56 Z1181 56),Z1880,(R u56 Z2812 56)⟩,⟨⟨(R u6 Z644 6),Z4111,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1406,(R u57 (R u43 Z2067 43) 57),(R u128 Z3291 128)⟩,⟨(R u65 Z830 65),Z1525,Z2339,Z3519⟩,⟨Z1009,(R u1 Z1653 1),Z2626,Z3756⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
