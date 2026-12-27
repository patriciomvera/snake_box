import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139650057355316) (lf 286739) (lf 286739)) (lf 129205167038635) (lf 118211393167559) (lf 8121032745)) (node (node (lf 10256632915856673923090) (lf 128658296356966) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3959873587) (lf 15906611405) (lf 1144045712696983726)) (node (lf 6241394717) (lf 106115288604825) (lf 5973401673) (lf 3219847)) (node (lf 99517145063587) (lf 69823350956087) (lf 139103322218701) (lf 3293511))) (node (node (node (lf 368669) (lf 126456320278586) (lf 368669) (lf 368669)) (lf 7315234853) (lf 3837319128084159971396) (lf 495455339819909162)) (node (lf 1253401) (lf 1499191) (lf 16040714439) (lf 2039989)) (node (lf 4228128799) (lf 279255615845777434) (lf 66526963769369) (lf 3244303)) (node (lf 56628540137507) (lf 292768064666533936) (lf 69825364451359) (lf 3195235))) (node (node (node (lf 1812111379) (lf 123158724870216) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 58829979607107) (lf 8389500973)) (node (lf 119309428007061) (lf 35737953558581) (lf 745555) (lf 17249050861)) (node (lf 53328528777241) (lf 68723570860061) (lf 423388948615282762) (lf 3178785)) (node (lf 1035923583082487970) (lf 5570601027) (lf 1013430876934635680) (lf 119856968712216))) (node (node (node (lf 3556974613) (lf 1785946) (lf 3556974613) (lf 3556974613)) (lf 3288719401) (lf 7315497035) (lf 8523735119)) (node (lf 102814874558611) (lf 66524816023577) (lf 52232641470487) (lf 141304359002361)) (node (lf 2885984291) (lf 139100906021045) (lf 6241869853) (lf 3211569)) (node (lf 6789194545579406164104) (lf 112163609419970) (lf 495453140528185382) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 119858981978166) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 127007486173379) (lf 136904835915945)) (node (node (lf 100615582834835) (lf 138555109113976) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 5436465223) (lf 7449976913)) (node (lf 3394471143134332141588) (lf 9150418326558640242840) (lf 66526963769431) (lf 3350935)) (node (lf 94569275629730) (lf 34638576148511) (lf 53332690034775) (lf 3244363))) (node (node (node (lf 1679517) (lf 109964048269376) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 128107132035271) (lf 130307900137643)) (node (lf 3246879176145877778440) (lf 34638307581975) (lf 6510223439) (lf 17249018089)) (node (lf 6375596059) (lf 103366643761306) (lf 123709622509721) (lf 3178773)) (node (lf 10847144912193109418018) (lf 141300197728441) (lf 105785658228184424664121374) (lf 3285391))) (node (node (node (lf 5570256915) (lf 136352864600136) (lf 5570256915) (lf 5570256915)) (lf 4228243495) (lf 129206509478091) (lf 138554371817676)) (node (lf 7969822190145161576584) (lf 35737953558569) (lf 5839151171) (lf 16980484317)) (node (lf 10625756950164884652056) (lf 68723839311917) (lf 121510733373595) (lf 3178789)) (node (lf 3837174995301750325284) (lf 6644359235) (lf 9445746396616225063072) (lf 128653061865496))) (node (node (node (lf 99516071190675) (lf 139652607492186) (lf 99516071190675) (lf 99516071190675)) (lf 4362477609) (lf 6241755205) (lf 69826438324271)) (node (lf 120407194820755) (lf 101717107974313) (lf 423386749323591702) (lf 141304358969537)) (node (lf 6644097059) (lf 106115557138589) (lf 8389402717) (lf 3195197)) (node (lf 8560118009301034123400) (lf 47833655337027) (lf 130857454854310) (lf 139649252048936)))) (node (node (node (node (lf 1122313) (lf 128655075131446) (lf 1122313) (lf 1122313)) (lf 3288703019) (lf 1035941177416278210) (lf 136355080093864)) (node (lf 118209782161559) (lf 270246767524986916) (lf 6375989319) (lf 60480388137008)) (node (lf 14832345243) (lf 34638710399019) (lf 66526426882073) (lf 3178765)) (node (lf 1368103) (lf 69823216672815) (lf 53332690001999) (lf 3211601))) (node (node (node (lf 647199) (lf 1572928) (lf 647199) (lf 647199)) (lf 15906250925) (lf 128107668906181) (lf 1071986469458493610)) (node (lf 119307280507029) (lf 279253966913847318) (lf 12396644407632502292552) (lf 16712016057)) (node (lf 10805829787) (lf 35738222026805) (lf 136904298930377) (lf 3211543)) (node (lf 100617059377319) (lf 1153027620096901296) (lf 53332555735073) (lf 3219847))) (node (node (node (lf 10403111059) (lf 123159664394326) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 120410416439491) (lf 1957999)) (node (lf 32437673615379) (lf 66524279136281) (lf 6241804309) (lf 8523726942)) (node (lf 123708011454623) (lf 95507501207548606221221916) (lf 120960977551514) (lf 3162407)) (node (lf 97318121824421) (lf 13624729795) (lf 7181459523) (lf 98967321215016))) (node (node (node (lf 98966516727957) (lf 136354475212896) (lf 98966516727957) (lf 98966516727957)) (lf 106114751766697) (lf 13758980293) (lf 140203773485287)) (node (lf 981871590655615122) (lf 136902151184567) (lf 14497276102) (lf 1157564759124410592)) (node (lf 11476983971) (lf 9298010295745849426076) (lf 8389369933) (lf 3350935)) (node (lf 58827831894059) (lf 56630687899719) (lf 1908841) (lf 109963242962996)))) (node (node (node (node (lf 110512261243017) (lf 117660227125306) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 44535120453701) (lf 59930565173291)) (node (lf 118209782210711) (lf 270246767524872212) (lf 14027448519) (lf 811059)) (node (lf 14832607389) (lf 2287666513556575436826) (lf 8120901705) (lf 3293453)) (node (lf 56628003282983) (lf 1581121) (lf 69825498701855) (lf 3162463))) (node (node (node (lf 1695903) (lf 138551351017536) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 8560262138234951729288) (lf 8389501035)) (node (lf 119307280507017) (lf 12349530262) (lf 114912791199944) (lf 68726792364093)) (node (lf 35736342749209) (lf 33539064504365) (lf 1008925627905540248) (lf 3162395)) (node (lf 127005338427555) (lf 9445602263833815416992) (lf 436899747296051232) (lf 102264782405656))) (node (node (node (lf 1677893651) (lf 136353804124246) (lf 1677893651) (lf 1677893651)) (lf 16040452267) (lf 981897982156300482) (lf 7449960495)) (node (lf 10404369013426501156891) (lf 31339638497305) (lf 50583038361620) (lf 17181958382)) (node (lf 123708011454617) (lf 106115557187741) (lf 68725987057755) (lf 3162411)) (node (lf 97318121808009) (lf 5167947843) (lf 61029808136231) (lf 117659019165736))) (node (node (node (lf 30238650343447) (lf 1917034) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 14832771277) (lf 140203773485231)) (node (lf 4093878299) (lf 106115288703145) (lf 118761685827734) (lf 1157563659344150720)) (node (lf 29140078370853) (lf 35738356244511) (lf 139103322218715) (lf 3342661)) (node (lf 102816082665643) (lf 12027736546106405347394) (lf 66527500755017) (lf 1474612))))) (node (node (node (node (node (lf 548883) (lf 102266795671606) (lf 548883) (lf 548883)) (lf 102816082649251) (lf 127007486189767) (lf 7047028777)) (node (node (lf 10256777031044749778962) (lf 138553901154406) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3691405347) (lf 8707854109071898132676) (lf 1076488969238724782)) (node (lf 4093878293) (lf 136902151184553) (lf 8120901719) (lf 3227907)) (node (lf 99517413499043) (lf 69823350956079) (lf 139103322218653) (lf 3342663))) (node (node (node (lf 630829) (lf 128655343566906) (lf 630829) (lf 630829)) (lf 7315365933) (lf 3837319128084159971336) (lf 495454789460115498)) (node (lf 18143619768341) (lf 34638307680295) (lf 1071971074416656582) (lf 2072757)) (node (lf 6375612447) (lf 103916399583387) (lf 66526426767385) (lf 3260687)) (node (lf 56628540203047) (lf 292768064666533920) (lf 69825364418639) (lf 3309923))) (node (node (node (lf 3422724115) (lf 1638472) (lf 3422724115) (lf 3422724115)) (lf 3154468903) (lf 12175256455500821782594) (lf 13429788191944845393964)) (node (lf 6789122479188201341064) (lf 31339772813353) (lf 680003) (lf 17249050845)) (node (lf 53330676293661) (lf 35738221977645) (lf 423388948615282714) (lf 3211553)) (node (lf 1035927981531652258) (lf 6644342851) (lf 1153045214430691488) (lf 123155503644696))) (node (node (node (lf 3557007381) (lf 126458467762266) (lf 3557007381) (lf 3557007381)) (lf 4362477615) (lf 5436448837) (lf 8523735087)) (node (lf 120407060603027) (lf 66524279021593) (lf 47834326425623) (lf 141304359002337)) (node (lf 6644080675) (lf 139100906021037) (lf 68725718605901) (lf 3309873)) (node (lf 8560118009301034123428) (lf 13691822274) (lf 131407277777095) (lf 128654135607336)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 127008023044291) (lf 128108608430249)) (node (node (lf 118207768879251) (lf 139654620758136) (lf 118207768879251) (lf 118207768879251)) (lf 1482805) (lf 6376005711) (lf 7449976881)) (node (lf 10805813403) (lf 9150449853405299277976) (lf 53332287348761) (lf 3178761)) (node (lf 98967322140834) (lf 69823216705591) (lf 53332690034767) (lf 3260747))) (node (node (node (lf 1679533) (lf 117660629778496) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 128107668906183) (lf 131407411765419)) (node (lf 3246879176145877762056) (lf 279253966913945638) (lf 5436448841) (lf 17249018073)) (node (lf 4228112407) (lf 103366643761306) (lf 136903762043081) (lf 3227925)) (node (lf 96218610196643) (lf 141300197695665) (lf 1843297) (lf 3342703))) (node (node (node (lf 3025491222364862709779) (lf 138551887888456) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449468967) (lf 120410282221763) (lf 138554371817644)) (node (lf 7969822190145161560200) (lf 35737953558553) (lf 5839151123) (lf 1153060608667254972)) (node (lf 10625756967207516225564) (lf 68723839311901) (lf 14765744330) (lf 3195173)) (node (lf 3837174991453258285064) (lf 6644392003) (lf 7181492323) (lf 136349643374616))) (node (node (node (lf 99516339658901) (lf 1835104) (lf 99516339658901) (lf 99516339658901)) (lf 11215908654132681343016) (lf 7315497029) (lf 69826438291535)) (node (lf 120409073901723) (lf 101717107974297) (lf 396364601467912214) (lf 141304358772929)) (node (lf 6644129827) (lf 139101174472885) (lf 6510321693) (lf 3277117)) (node (lf 8560118009301034107016) (lf 56629748359235) (lf 127558852591782) (lf 100067638165556)))) (node (node (node (node (lf 40134926082057) (lf 138550679928886) (lf 40134926082057) (lf 40134926082057)) (lf 3020251173) (lf 1035945575865450695) (lf 128108541313192)) (node (lf 100615985488019) (lf 270246767524986900) (lf 7449731143) (lf 60480119504944)) (node (lf 12684894365) (lf 33539064487979) (lf 6510288969) (lf 3195149)) (node (lf 30239321546787) (lf 69823216672799) (lf 69825498701911) (lf 3342673))) (node (node (node (lf 647215) (lf 126456722931776) (lf 647215) (lf 647215)) (lf 12684992677) (lf 128107668971721) (lf 129758144315562)) (node (lf 88520954929289) (lf 279253416822489110) (lf 114912858317001) (lf 141303956185273)) (node (lf 10805829783) (lf 35738222026797) (lf 123709622395033) (lf 3227927)) (node (lf 127005338443943) (lf 1153027620096901280) (lf 436900847076180048) (lf 92369177608216))) (node (node (node (lf 84672462880915) (lf 1753174) (lf 84672462880915) (lf 84672462880915)) (lf 11879702695) (lf 129206509461699) (lf 7449960551)) (node (lf 50031738707987) (lf 35737953542185) (lf 50583441129540) (lf 8523726910)) (node (lf 106113677893785) (lf 95509714830349899919622172) (lf 14698496154) (lf 3211559)) (node (lf 97318121824393) (lf 111063963566275) (lf 7181459491) (lf 100066832859176))) (node (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 97318457409704) (lf 14832738507) (lf 131407411994831)) (node (lf 1286173) (lf 101717107875993) (lf 118761685827734) (lf 1157564759124410560)) (node (lf 93469629776035) (lf 9298023808193998979228) (lf 8389369885) (lf 3178821)) (node (lf 58827831861283) (lf 56630687883331) (lf 8121032807) (lf 117659824472116)))) (node (node (node (node (lf 11275534473) (lf 119859250413626) (lf 11275534473) (lf 11275534473)) (lf 4094042157) (lf 48933703852103) (lf 61030076801067)) (node (lf 819742003801809042) (lf 103915996881045) (lf 16040730831) (lf 679987)) (node (lf 8117414157133615939732) (lf 279256166205636650) (lf 5973286937) (lf 3326221)) (node (lf 56628540153895) (lf 35738356260913) (lf 52232909938767) (lf 3277151))) (node (node (node (lf 1695919) (lf 139650862661696) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 8560262142083443769480) (lf 7315742797)) (node (lf 119309428007063) (lf 101167352037526) (lf 123159329751244) (lf 8389492828)) (node (lf 53328528793625) (lf 33539064504349) (lf 1117015867454455960) (lf 3195163)) (node (lf 127005875298467) (lf 1597507) (lf 141302345474265) (lf 105563317338136))) (node (node (node (lf 3556941843) (lf 138552827412566) (lf 3556941843) (lf 3556941843)) (lf 16040452263) (lf 1053955576194228418) (lf 8523735143)) (node (lf 10404369013426501148690) (lf 66524279119913) (lf 50583441014804) (lf 2097407)) (node (lf 864779649745649816) (lf 139101174472891) (lf 53332555816989) (lf 3195179)) (node (lf 128104984289445) (lf 5167980613) (lf 495453140528414790) (lf 119858042454056))) (node (node (node (lf 47832447000599) (lf 2031736) (lf 47832447000599) (lf 47832447000599)) (lf 3959857203) (lf 15906513101) (lf 140203773452495)) (node (lf 6241361947) (lf 106115288703129) (lf 14430027926) (lf 3162371)) (node (lf 1315075283132653602) (lf 69823350956091) (lf 123709890977949) (lf 3162439)) (node (lf 129204361732267) (lf 113812943986883) (lf 66527500754985) (lf 126455917625396))))) (node (node (node (node (node (lf 548899) (lf 105565330604086) (lf 548899) (lf 548899)) (lf 129204361715875) (lf 127008023060679) (lf 66527500509225)) (node (node (lf 10256777044239291965458) (lf 139653412798566) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3691405331) (lf 1695823) (lf 1144045712696787118)) (node (lf 6241361941) (lf 136902151184537) (lf 5973401625) (lf 3260675)) (node (lf 99517413531813) (lf 69823350956063) (lf 1135028616763637916) (lf 3162443))) (node (node (node (lf 147339658756124) (lf 138550948364346) (lf 147339658756124) (lf 147339658756124)) (lf 11879686315) (lf 3837319128084159954952) (lf 131407546245323)) (node (lf 3246879176145877778452) (lf 34638307680279) (lf 1712209) (lf 16913465524)) (node (lf 2080595991) (lf 12617998506) (lf 123709622509769) (lf 3293455)) (node (lf 10846928735012546469922) (lf 292768064398032928) (lf 69825364418591) (lf 3309933))) (node (node (node (lf 1812127763) (lf 126457259802696) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 12175328513094859710530) (lf 139104127639757)) (node (lf 7969822190145161576596) (lf 31339772813337) (lf 679955) (lf 17249050813)) (node (lf 53330676293657) (lf 35738221977629) (lf 414381199000682522) (lf 3277089)) (node (lf 1384489) (lf 5033746499) (lf 1153045214430625952) (lf 1245208))) (node (node (node (lf 10182836931263069331474) (lf 128657491050586) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3288703017) (lf 6241787981) (lf 69826438324327)) (node (lf 120409073885339) (lf 94298575369917379513745432) (lf 52232641372183) (lf 141304359002305)) (node (lf 2886000675) (lf 139100906021021) (lf 68725718605853) (lf 3178809)) (node (lf 8560081976655523119240) (lf 13691846853) (lf 131407143297191) (lf 136350717116456)))) (node (node (node (node (lf 1597603) (lf 1490998) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 127008023109831) (lf 136904835670185)) (node (node (lf 100615985504407) (lf 139654889193596) (lf 100615985504407) (lf 100615985504407)) (lf 33538661834773) (lf 7449747535) (lf 7449944113)) (node (lf 10537361557) (lf 1531963) (lf 66526426882121) (lf 3211529)) (node (lf 98967590576290) (lf 69823216705583) (lf 69825498701915) (lf 3342667))) (node (node (node (lf 13691617436) (lf 119859653066816) (lf 13691617436) (lf 13691617436)) (lf 11879686309) (lf 119310502125705) (lf 130857723322570)) (node (lf 88520954929301) (lf 279253966913945622) (lf 6510223437) (lf 17249018041)) (node (lf 6375596055) (lf 12550750362) (lf 119311441666201) (lf 3277077)) (node (lf 100616656707747) (lf 141300197630113) (lf 53332690051153) (lf 3252619))) (node (node (node (lf 10134659219) (lf 139651399532616) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 129206375243971) (lf 130307833036972)) (node (lf 1269787) (lf 66524816023607) (lf 6107586627) (lf 2089087)) (node (lf 106113677910169) (lf 68723570810925) (lf 14765744282) (lf 3227941)) (node (lf 3837174995301750325256) (lf 13356277955) (lf 6913024067) (lf 138548666662936))) (node (node (node (lf 85772108734610) (lf 126458870415456) (lf 85772108734610) (lf 85772108734610)) (lf 106114751783085) (lf 7315628109) (lf 69826438291503)) (node (lf 120409073868947) (lf 106115288719529) (lf 423386749323493398) (lf 141304224555201)) (node (lf 11208532131) (lf 139101174472877) (lf 68725987057741) (lf 3162431)) (node (lf 1400875) (lf 47834058006599) (lf 1071984270166769830) (lf 102266661453876)))) (node (node (node (node (lf 145140366901257) (lf 139650191573046) (lf 145140366901257) (lf 145140366901257)) (lf 4094009387) (lf 1035945575865442498) (lf 136355079848104)) (node (lf 118208171532435) (lf 252230719546621972) (lf 7449862223) (lf 59380607877168)) (node (lf 14832378013) (lf 33539064487963) (lf 8120967257) (lf 3244301)) (node (lf 56627600613411) (lf 96111964126363120197550110) (lf 53332690001951) (lf 3277149))) (node (node (node (lf 148439304618014) (lf 128655746220096) (lf 148439304618014) (lf 148439304618014)) (lf 15906218149) (lf 7969930299079227113608) (lf 130857655943338)) (node (lf 119307817394327) (lf 101717107859607) (lf 123709085573321) (lf 1153058409375531192)) (node (lf 10671579287) (lf 35738222026781) (lf 136904298930329) (lf 3277079)) (node (lf 127005875314855) (lf 1153027620096835744) (lf 436900847076180000) (lf 98966247473176))) (node (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 129207314800843) (lf 8523735147)) (node (lf 10404224882845128286226) (lf 35737953542169) (lf 50583441129492) (lf 8523595838)) (node (lf 123705863938201) (lf 106115557187765) (lf 1810525) (lf 3227943)) (node (lf 128104984289447) (lf 1613893) (lf 13060772241828601151522) (lf 102265856147496))) (node (node (node (lf 30238247673875) (lf 139653010145376) (lf 30238247673875) (lf 30238247673875)) (lf 105564995961004) (lf 15906480331) (lf 131407411994799)) (node (lf 2214830107) (lf 136901614297257) (lf 14497276054) (lf 1157564759124213952)) (node (lf 1351717) (lf 35738356244535) (lf 105181121531399715726917660) (lf 3227973)) (node (lf 10994520702001000833058) (lf 56630687948871) (lf 7047274569) (lf 119858847760436)))) (node (node (node (node (lf 13423018121) (lf 123157785346106) (lf 13423018121) (lf 13423018121)) (lf 7315267629) (lf 44535120453641) (lf 495455339820105802)) (node (lf 963857191877664914) (lf 12148056213) (lf 13893198023) (lf 6577340466)) (node (lf 1302559) (lf 279256166205636634) (lf 8120901657) (lf 3162383)) (node (lf 30239724199971) (lf 35738356260897) (lf 69825364451415) (lf 3318163))) (node (node (node (lf 13825851550) (lf 117661166649416) (lf 13825851550) (lf 13825851550)) (lf 3288719399) (lf 8560262142083443753096) (lf 7315742765)) (node (lf 88520954912905) (lf 12282282134) (lf 123159329751240) (lf 8389492796)) (node (lf 53330676293663) (lf 68723570860085) (lf 1794139) (lf 3244315)) (node (lf 127005875364007) (lf 4765294659) (lf 141302345474209) (lf 109961363914776))) (node (node (node (lf 29139004497941) (lf 139652339056726) (lf 29139004497941) (lf 29139004497941)) (lf 1071953480082866342) (lf 1679437) (lf 7449927759)) (node (lf 102815008792731) (lf 66524279119897) (lf 1761367) (lf 17181958382)) (node (lf 1008894837821505688) (lf 103916399665325) (lf 6241869901) (lf 3309867)) (node (lf 128105521225897) (lf 1459208065542299714) (lf 495453140528414758) (lf 123156577386536))) (node (node (node (lf 47832446984211) (lf 2064508) (lf 47832446984211) (lf 47832446984211)) (lf 3557187619) (lf 14832738501) (lf 140203773452463)) (node (lf 2214830101) (lf 136902151184565) (lf 1777753) (lf 3187075)) (node (lf 1315079681447600162) (lf 35738356211759) (lf 139103053766861) (lf 3211591)) (node (lf 102815948431523) (lf 118210990497987) (lf 57731273269289) (lf 128654940913716))))) (node (node (node (node (node (lf 141841429446674) (lf 117659958689846) (lf 141841429446674) (lf 141841429446674)) (lf 129205167055019) (lf 118211393151171) (lf 136904835915977)) (node (node (lf 87421443301523) (lf 138554169589866) (lf 87421443301523) (lf 87421443301523)) (lf 3959840803) (lf 5436465227) (lf 1144045712428351662)) (node (lf 6241624093) (lf 136901614182553) (lf 53332287348809) (lf 3326211)) (node (lf 810742502202319010) (lf 34638576148527) (lf 1135030266232406172) (lf 3195211))) (node (node (node (lf 1417373) (lf 139650460008506) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 128106595147973) (lf 131407546245291)) (node (lf 3246879172297385738248) (lf 30239992635415) (lf 5436465225) (lf 2039929)) (node (lf 4228112411) (lf 12617998490) (lf 136904298930391) (lf 3326223)) (node (lf 10847144907794660253730) (lf 292766964886405152) (lf 105784551419033653416149022) (lf 3342701))) (node (node (node (lf 5570224147) (lf 128656283091016) (lf 5570224147) (lf 5570224147)) (lf 7449468971) (lf 120410416455883) (lf 139104127639725)) (node (lf 7969822186296669536392) (lf 66524279136309) (lf 6107619411) (lf 141304224653533)) (node (lf 10625612834976808796184) (lf 68723839311925) (lf 423388398255423514) (lf 3293473)) (node (lf 2066251531580122365960) (lf 5570617411) (lf 1153045214162190496) (lf 126454038577176))) (node (node (node (lf 86321931657363) (lf 138553095848026) (lf 86321931657363) (lf 86321931657363)) (lf 4362477613) (lf 7315529805) (lf 69826438324303)) (node (lf 102815008776339) (lf 106115288719541) (lf 423386749323591750) (lf 141304358969569)) (node (lf 3422871587) (lf 106115557138605) (lf 6510321741) (lf 3309881)) (node (lf 8560118005452542083208) (lf 1630279) (lf 130857454854342) (lf 138549740404776)))) (node (node (node (node (lf 13020446866) (lf 126456051843126) (lf 13020446866) (lf 13020446866)) (lf 1417261) (lf 963883583378350274) (lf 136355080093896)) (node (lf 118208171548823) (lf 33538661720085) (lf 6375989323) (lf 60480388137040)) (node (lf 12684861595) (lf 34638710399027) (lf 48934106505241) (lf 3227913)) (node (lf 98967590600869) (lf 69823216705567) (lf 53332690034719) (lf 3178833))) (node (node (node (lf 385055) (lf 123158187999296) (lf 385055) (lf 385055)) (lf 12685025453) (lf 128107132035269) (lf 130857723322538)) (node (lf 84122774184073) (lf 252231819058266134) (lf 6510223433) (lf 16712016089)) (node (lf 6375858207) (lf 1548349) (lf 136903762043033) (lf 3162391)) (node (lf 127004935774371) (lf 869298094524989600) (lf 53332689952801) (lf 3187075))) (node (node (node (lf 10403094675) (lf 119861129461846) (lf 10403094675) (lf 10403094675)) (lf 4058562945784431853606) (lf 129207314784459) (lf 138554371571884)) (node (lf 50031738724379) (lf 66524279136297) (lf 5973368853) (lf 69826438225983)) (node (lf 123705863954585) (lf 68723570810909) (lf 120960977551514) (lf 3309861)) (node (lf 3837174995301750308872) (lf 13624713411) (lf 6913024035) (lf 139648178307096))) (node (node (node (lf 98966516703378) (lf 128657893703776) (lf 98966516703378) (lf 98966516703378)) (lf 106114751783081) (lf 14027432139) (lf 110621361574202983892762670)) (node (lf 837756402579759250) (lf 106115288719513) (lf 119311441649815) (lf 141303956119745)) (node (lf 11476967587) (lf 139101174472861) (lf 68725987057693) (lf 3277119)) (node (lf 58827831877675) (lf 56630151028807) (lf 130857387475110) (lf 105565196386356)))) (node (node (node (node (lf 145140367032329) (lf 105565599039546) (lf 145140367032329) (lf 145140367032329)) (lf 7315234859) (lf 1646665) (lf 1925227)) (node (lf 118209782145171) (lf 270245118056103956) (lf 14027448523) (lf 811091)) (node (lf 14832345237) (lf 34638576115755) (lf 6510288921) (lf 3260685)) (node (lf 30239724216359) (lf 96114251522628260181950494) (lf 69825498701903) (lf 3342685))) (node (node (node (lf 1433759) (lf 136352327729216) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 8560226109437932765320) (lf 1941613)) (node (lf 101715094462601) (lf 12349530278) (lf 123709085556937) (lf 2072701)) (node (lf 1318945) (lf 68723839311931) (lf 136903761928345) (lf 3326231)) (node (lf 100617059360931) (lf 1153027619828400288) (lf 436900846807679008) (lf 100065759117336))) (node (node (node (lf 29138736029715) (lf 128657222615126) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 129207314768067) (lf 7449960527)) (node (lf 10404368998033204142098) (lf 66524816023605) (lf 48384015106068) (lf 69826371108926)) (node (lf 123708011454621) (lf 106115557187757) (lf 6510321755) (lf 3309863)) (node (lf 128105521160359) (lf 4899512387) (lf 1892455) (lf 105564391079976))) (node (node (node (lf 47830433718291) (lf 1884262) (lf 47830433718291) (lf 47830433718291)) (lf 105564995961000) (lf 14027432133) (lf 140203773485263)) (node (lf 1946378261) (lf 136901614297241) (lf 118761685827734) (lf 1157564758855778496)) (node (lf 29139809902627) (lf 35738356244527) (lf 123709890977997) (lf 3260741)) (node (lf 10994736874783114616866) (lf 12027664488512367419458) (lf 7047274537) (lf 123157382692916)))) (node (node (node (node (lf 13423149193) (lf 1523770) (lf 13423149193) (lf 13423149193)) (lf 4094009381) (lf 48933703852041) (lf 495455339820105770)) (node (lf 963870386419851410) (lf 846777897163456660) (lf 16040714443) (lf 2072825)) (node (lf 2214846487) (lf 270248416591036442) (lf 66526963769417) (lf 3211535)) (node (lf 56628003266595) (lf 35738356162593) (lf 69825364451407) (lf 3342687))) (node (node (node (lf 1543675923) (lf 119860189937736) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 1663051) (lf 8389501005)) (node (lf 119307280490633) (lf 1515577) (lf 712787) (lf 8389361724)) (node (lf 35736342732825) (lf 68723570860077) (lf 52233044189211) (lf 3277083)) (node (lf 819750800968704162) (lf 5033730115) (lf 1153045214430691536) (lf 117657945423896))) (node (node (node (lf 1946361877) (lf 123159932829786) (lf 1946361877) (lf 1946361877)) (lf 1450033) (lf 6241755211) (lf 7449927727)) (node (lf 120407194837147) (lf 66524816023593) (lf 52232641470535) (lf 2089198)) (node (lf 2617548835) (lf 103916399665309) (lf 8389369947) (lf 3178801)) (node (lf 128104984289417) (lf 112713432342723) (lf 468430992672604198) (lf 1376296))) (node (node (node (lf 47832447049751) (lf 2080894) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 15906480325) (lf 1144045712696983758)) (node (lf 4093911069) (lf 101716973658265) (lf 6510288983) (lf 3195139)) (node (lf 95119098552483) (lf 35738356211743) (lf 139103053766813) (lf 3227975)) (node (lf 129204227498147) (lf 127007083520195) (lf 8121032777) (lf 138550545711156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x223e42c84ff10e1 0x224628a850310a1 0x17cc43b488f911e 0x1434420489390f6) (w 0x147c41e48958a12 0x1f4a44ac89510a2 0xd244bc80505be 0x1ec438f48998e3e)) (q (w 0x226e00380350dfe 0xf4a44ec1a10346 0x1014278489f88a2 0x228e1a386bc9143) (w 0xc9a452c38b0da5 0x11542a548a786aa 0x191c322802c9153 0x1bec3d787109157))) (q (q (w 0x18ca456c007004a 0x1bec00348af88ae 0x22c632985dc8df7 0x94380c7010e25) (w 0xf2459c71f0e27 0xb245ac6790cee 0x11d401648b7889e 0x22e63178635046e)) (q (w 0x22ee1b283630059 0xb245ec3651155 0x1dcc1ee48bf8afa 0x230601a871d0dfa) (w 0xab2461c19b0555 0x3b42a648c580f6 0x1fc03e889c918f 0x232e075803c9193)))) (q (q (q (w 0x3a466c65310d9 0x17aa467c4570412 0x18d2468c1af0c12 0x128401e48d38412) (w 0x235e1b3802c91ab 0x236613d833d0521 0x236e37585250b8d 0x131c2cd83f509cd)) (q (w 0x1dfe3d6877e91bb 0x10142f548df8e42 0x139c24a85da91c3 0x1eb43aa48e387ea) (w 0x23962ac86be8eab 0xb2473c65b0da5 0x115c2a948e986da 0x23b617382b891d7))) (q (q (w 0x1afa477c58d0da9 0x198436848f1866e 0x139c24986d091e7 0x23de1ad832691eb) (w 0x1c7c39dc7b10e75 0x1b4a38fc03501ae 0x1ce247cc6d5092a 0x123436847398f5e)) (q (w 0x23f62cb85b711f7 0x1b6247fc4050bcd 0x164c36a49018cf6 0x24160da85e89207) (w 0xcb2483c66b0da1 0x16242a1490981da 0x12bc2db490b898e 0x243e19e831c921b))))) (q (q (q (q (w 0x1c2601a87090e4d 0x9bc1d747278f3e 0x1e663d787989223 0x176a47dc48b11f5) (w 0x24562f9891387e2 0x1ec43b449178b96 0x1c8c3d4876e8ed3 0xe5601a83950edf)) (q (w 0x164c48cc3810da9 0x24760c885e89237 0x240a48fc3810da5 0x6442f749218716) (w 0x249620084f89247 0xf2493c1ab03cd 0x100c2f349298cf6 0xc040ac80c89257))) (q (q (w 0x22fe2bf88be925b 0x2aa497c1330769 0x24ce16c89318026 0x180e42186030fbd) (w 0x170a49ac0990079 0xada49bc1570b06 0xdbc474493985da 0xf3c23883e291d3)) (q (w 0x1e163d787849277 0x1afa49ec0610525 0xfc4273493f868e 0x1bee37e86fa9283) (w 0x12fc37ec06109a9 0x251638880249287 0xa424a3c1b50579 0x252616b827b0662)))) (q (q (q (w 0x110a4a5c05d0525 0x2536311861f08c2 0x50c459c8b30069 0x1bfe3d886fe929f) (w 0x254626184c51159 0xab24a9c19b0bbd 0x17724aac07b06ea 0x12bc34749578cca)) (q (w 0x256e14082ac92b3 0x176a4aec5930da1 0x116c2a9495f8cca 0x258e0dd85ea92c3) (w 0x1c424b2c1bb0bdd 0x1c4601284430f0a 0x1b424b3c4bf09a9 0x16242d949698caa))) (q (q (w 0x25b625f84d292d7 0x13a24b7c2690d21 0x9a40e6497180f6 0x1afa4bac19b12e7) (w 0x2440644977865e 0x25ee28e86fc92f3 0x25f604882ef0191 0x144c4bfc4af0b65)) (q (w 0x260e0cd85dc9303 0xd24c2c0610529 0xe742da48df91be 0x12bc28f85b2873b) (w 0x194c2e585da930f 0x262e20286109313 0x1afa4c6c6870c59 0x3b44b0498f867a)))))) (q (q (q (q (q (w 0x18e435d49918016 0x265637286da9327 0xd24cbc3f109d5 0x232415547218e42) (w 0xaa42f04999855a 0x267632d86d09337 0x25fa4cfc37b0da5 0xc041d7497f8a0e)) (q (w 0x102c04d84fa9343 0xbb41dc49a38016 0x2c0288960934b 0x269e33886d892c3) (w 0x1b624d4c2690d29 0x13404f46e18dc2 0xa424d5c0c90196 0x1ea439a49ad84f6))) (q (q (w 0x26be01a80810e46 0x1c721e7c3cf08b5 0x9e4401471d8f5e 0xdd415549b184f6) (w 0x20d24dac2811367 0xae24dbc823066e 0x13fc4b649b9811a 0x17d431c868e9377)) (q (w 0xada4dec4af0ca6 0x160c01643a98752 0x143c27545838b02 0x169436a450f80f6) (w 0x16d24e0c393137f 0x270e2b786bf01fe 0xaf24e2c3f109d9 0xdec40249c78376)))) (q (q (q (w 0x272e45286d31393 0x2736140838b0639 0xada4e7c1b51271 0x1ebc3bd49d1836a) (w 0xd438e875e8ef7 0x1924015864a93a7 0x192e31b862e8c93 0xcb4192810f1171)) (q (w 0x275634b84ea9173 0x176a4ebc45307a5 0x42c0ae49d593aa 0x276e1d789d98262) (w 0x1b424eec2090649 0x199436849df8b1a 0x278e25b85c093c3 0x27960d085cf0bb9))) (q (q (w 0xc924f3c5590d75 0x6406149e982e2 0x27b60b7818c93d7 0x27be027810d00dd) (w 0xaaa4f8c2070649 0x1dd24f9c23f047a 0x1c043b047758f5a 0x1a380c26b004a)) (q (w 0x1dbc01a46ff8dfe 0x1dbe0ab83b48ec3 0x1af208ac1150059 0x39c00749f58c72) (w 0x27de26384e681cf 0x1e7438c49f98b3a 0x39c1934719804a 0x27f61e8840e93f7))))) (q (q (q (q (w 0xa4a4ffc1050525 0x1b5202ec05d069e 0x280e1c98a018b32 0x2816126824b0555) (w 0x281e2b7834f0d7d 0xd24eac3f113a9 0x55c455471d8e3a 0x282e10083249413)) (q (w 0xeca506c2010059 0x3ac1934a0f8216 0x284e31485509423 0x13c250ac0190195) (w 0xb144624a178a4a 0x1154339862c9433 0x28760a983b89437 0xdca50fc0190191))) (q (q (w 0x4642c38a218056 0x51416a83a29447 0xf3e23883ce944b 0x24da238c22713d9) (w 0xbbc4dc49378dda 0x245e329891693db 0x1a4e2c50d1389 0x1c1400347038e06)) (q (w 0x1e38380068e0b 0x92383c7170049 0x1c6c01247158e2a 0x1c5e3918034804b) (w 0x175201ac7250069 0x1e842ea471b8f46 0x1c8e3d7872e8bab 0x1d62392c7af0ea1)))) (q (q (q (w 0x1ebc3b6472f8f5e 0x1d2e3d8874a8ea3 0x1e1a3acc7b10eb5 0x1ec42ea475b8f62) (w 0x1c3e3d6870e8bab 0x1cca395c7ad0e55 0x1eb43a647338f5a 0x1c0e3d687028e9b)) (q (w 0x1e2a3b6c7a90eed 0x1ea438247778f52 0x1c1e3d487068e0b 0x1d1a38bc7a90e2d) (w 0x1e743c047478f3a 0xd63ce80348f03 0x1a39bc7710e6d 0x1dc401240078ee2))) (q (q (w 0xdd416488c2804b 0x89c0c342c98502 0x18b41158634830f 0x1e1e22b83d28ee3) (w 0x193a0c3c16f030d 0xaba3c5c62d0ee2 0x1e7634e85df09c6 0x17a42f7842b0c29)) (q (w 0x8c4112862e8f43 0x25c15c47a384e6 0x21ac29087c48f53 0x1ebe31c88788f5b) (w 0x21ba3d8c60110f5 0xe2c36a48cd919a 0x205c48c8802944f 0x28ae329861c9453))))))) (q (q (q (q (q (q (w 0x28b651389691021 0x272636a8a271391 0x28be1bd838b1009 0x255a4e4c9c91451) (w 0x96c0b949578b96 0x15644344a2984b2 0x4c0e74a3190ea 0xb3c3d94a3385c6)) (q (w 0xb8c3db4a3585a2 0x22ca3e9ca350fa6 0x4ec51ac4ad0952 0x28e610488b8946f) (w 0x21a251dc2810555 0x28f643a885d0b12 0x28fe2c68593109d 0x28fc42f859d10a1))) (q (q (w 0xdec4184a3d947a 0x22ca520c6d5147f 0x290e2da88fd0ace 0x150a522c73b1131) (w 0x1c5c3a2814701ea 0x155c2d985b511f6 0x1c1c3a24a478982 0x1c82525c1471493)) (q (w 0xe344d74a4d8e66 0x1bec2e783f8935f 0x293e1ee87730ef6 0x22aa528c69f10f9) (w 0x3d406a436f86de 0x35207ac11f008a 0x9ec34e4a45948a 0x10642318a4e94a7)))) (q (q (q (w 0x122426a84d300b6 0x1c3bc4a4f8792 0x13fc4294a5587ba 0x16244304a5790d6) (w 0x237c1fc4a5990a6 0x296e1c686d10926 0x29761c7838d1165 0xab2130c2610d25)) (q (w 0xb4c1d04a5f8716 0x14044204a6184d2 0x1e144a24a6389fe 0x299e257884694cb) (w 0x1dca534c19b12ad 0x57c0d44a6b8ef6 0xa420d4c1cf039a 0x29be19c8a6d82f2))) (q (q (w 0xe82538c0910571 0x29843f24a7384d2 0x6640ca889a8fcb 0x1336266869c94eb) (w 0x24427a4a778ba2 0x29ee2c6886094f3 0x1b523d3c0250f4d 0x145c37e4a7d86f6)) (q (w 0x130c26286fa94ff 0x2a0e34f887a9503 0x2a162ab84c114fd 0x2a1e0bb817912a1) (w 0x21f2544c65b1149 0x2a145234a839506 0x1b541bd838d071e 0x29ba523c51510c2))))) (q (q (q (q (w 0x2a2e16d8a6f84f6 0x2a362b585670e25 0x291e5418a7b148d 0x21fa53dc25f0d25) (w 0x19544524a47948e 0x1fe4523886a951f 0x1c7e123871e948f 0x1092548c2db10f5)) (q (w 0x4c0e644258026 0x2a563a6817a9527 0xcec54bc0630525 0x12fc2744a9984f6) (w 0x2a760ff862e9537 0x21e254fc6551069 0x12bc4214aa18caa 0x2a9602d84d69547))) (q (q (w 0x2a34553c8fb0b65 0x2aa63a087430e3a 0x16c18e871f0635 0x9ec29e8a990526) (w 0x20a555c33106f6 0x2ab61568a05149a 0x165c1bd8aab0da5 0x134a520ca410b32)) (q (w 0x13521ecc4c307b2 0x20c2555c4c500b6 0x2aac3814a419482 0x22644a28a8d07b2) (w 0xe34557c71d0e42 0x1b4436985990b2e 0xc82558c5151532 0x1cfc39080d7048e)))) (q (q (q (w 0x1a72559c7050e06 0x130c2698ab58786 0x135a559caab1566 0x1c6c1e1831b051e) (w 0x1a74334866d048e 0x2a3454387191132 0x5e40bb827b0ace 0x2a640bb827b1566)) (q (w 0x1b542cb85990da6 0x14545574ab38a2a 0x135c1e1871a955f 0x159c54387190d3a) (w 0x23ec48386670b66 0x2aa40a38061155e 0x1b3c1c7838d1486 0x145454c8ab11566))) (q (q (w 0x14f40bb817910f6 0x3a0bcc39904f6 0x1c3c00a471b87fa 0x35c302873d150f) (w 0x92c0e383210392 0x16e20e3c241048e 0x25145468147095a 0x90638e88990e82)) (q (w 0x1b542cc8597038e 0x16c5378a990da6 0x9ec28a829500c2 0x2aa40a38a42838f) (w 0x165c12042478a2a 0x71c1c7838d048e 0x2a64537829500c2 0x1f7c0bc887b0a2a)))))) (q (q (q (q (q (w 0x9ec29e8a410732 0x103401e41798d3e 0x14b420284f6838f 0x5e434f8a908483) (w 0x906048824082f3 0x20520bcc1790fbd 0x2172123c83b06ea 0xcc451244f7897e)) (q (w 0x291c0bc887e9077 0x26be1c789ae82f3 0x1c0c092873d01ad 0x29060b8820a944b) (w 0x290e26184c50dfd 0x135a0bcc17910f9 0x2aa64b38a4788d2 0x2a6a0bcc17910d5))) (q (q (w 0x10142f74ab18b26 0x25141ec86fe9567 0x2ade52184d487b3 0x1ff255cc3e70841) (w 0x5e43fc4abb8caa 0x1c741ec889882f3 0x2a9e2cb8aa687b3 0xc7a55ec569131d)) (q (w 0x29e44064abf83ee 0x168c4834ac190a6 0x2b1624984e69587 0x21aa47ac5a311e9) (w 0x5e60bc8ac7957a 0x251230dc61b03ed 0x263c2b8857314de 0x29bc3894ac98e3a)))) (q (q (q (w 0x10439f80d69597 0x9ec53782930e0e 0x132c02284e8959b 0x186630c81f6959f) (w 0x23ec2b68a4b0b6d 0x1c4c44c8597154e 0xfc26584e895a3 0x139c023808095a7)) (q (w 0x2a5438a4ad589da 0x2b5e0938acc952b 0x2b6609581210151 0x496092804501ad) (w 0x2b6e0a3871d0e81 0x21da56ec559131d 0x203442988430482 0x2b7443042418f8a))) (q (q (w 0xc7429f86d495bb 0xcfc23388b295bf 0x1afc35d85b3154e 0x2b8636a838d071e) (w 0x1fe2571c0e9001d 0xa0452f417982f2 0xe3c1c6889894bf 0x986331826095cb)) (q (w 0xcfc35e82170635 0x2ba61e8800e95cf 0x252a575c0030ba9 0xa524a5c27b0676) (w 0x7dc1904aed82ee 0x2bc6198831c95df 0x2b94347846d0e25 0x2a3444c4af38d9e))))) (q (q (q (q (w 0xcee19d89fe95eb 0x134c2e783db07f1 0x169c25f84eb0d3a 0x1c4c002877f0f36) (w 0x26bc1ec87210e2e 0xe341c5838f15ca 0x2bcc2328712935f 0x4a438f49ff95ca)) (q (w 0xa4c18e831b00b6 0x9ec19d471f84f6 0x38e071800e8677 0xada579c5e710ed) (w 0x139a57bc03d036e 0x1bfc264869d0792 0x1cc0534af980ee 0x16dc23285b495f7))) (q (q (w 0x16d45538ada95fb 0x2c06222854695ff 0xf2067c0cf0a85 0x2c163398b038cea) (w 0x24cc05480570109 0x18ec34740578026 0xe2c4624b078956 0x25fc08085b69613)) (q (w 0x2922585c507095e 0x16cc08f8147095a 0x156c0674a498b6a 0x156e39781f6819f) (w 0x3a586c4ad0b65 0x127422d4b0f8816 0xf3421383e09623 0x29861988a6087c3)))) (q (q (q (w 0x2b2e16c894b1595 0x152a589c52b1141 0xfe2363c62d0d8e 0x28ec4024b158792) (w 0x2c6625f84e6962f 0x7da58dc65b10ed 0x1a4258ec31f02ee 0x139a58fc2650c82)) (q (w 0x2b5c58e4b218992 0xb6449e4ad791b2 0x29d62e68a74963b 0x1d7419e827b15ad) (w 0x5ac30c4ad78e32 0x2c8e11f81cc8c33 0x134a592c03f0105 0x11ac3474b278982))) (q (q (w 0x48c2dc4b29895a 0x6542ee4b2b8b66 0x14b453c4b2d8b9e 0x2cc604b800e965f) (w 0xcfc599c6410d79 0x19041328694966b 0x2ce61a086be966f 0x18fc35d4b3b8ade)) (q (w 0x2cec4a28b3d8ada 0x192c34a4b3f966a 0x176c34b84e69683 0x2d16376887c9687) (w 0x1f925a3c37b1062 0x1b523f2c8370662 0x14944504b47968e 0x27fc55589ae9693)))))))) (q (q (q (q (q (q (q (w 0x168c13d8a990a06 0x18426b49af8b3a 0x35c0b48aee93ff 0x9ec147805b0396) (w 0x1c7c34e87131552 0x9ec25f8a990a06 0x1d6439d8a8b05b6 0xcc4539428f9132)) (q (w 0xb64554c8310e3f 0x16ac4d74b4b947e 0x2d3453c882a969b 0xb6c30085331516) (w 0xdec51788370f76 0x1c84543828e969f 0x198c3f28601051f 0x2d2c5a784170caa))) (q (q (w 0x1b4c2ce85a30b4a 0x2c5a543cb4b169e 0x17bc27c81910122 0x20cc4158533080a) (w 0x194432d871f0f76 0x2d2c5a78a870da6 0xb6c1698836950f 0x2d1c5a28a87162f)) (q (w 0x5a40e54a8782f2 0x2be427181770d3a 0x12ac05480570846 0x148c4a58acb0296) (w 0x180416d827b0026 0x2a630a85e680af 0x22242868ad507ce 0xe3c38b87351096)))) (q (q (q (w 0x25e20e5c883071a 0xbbc0e5885b0a52 0x1d1402b87cd02b2 0x198438b88990e6a) (w 0xe3440986510cb6 0x1b5451386d1071e 0x22241cc801f0b56 0x11ac21241cb9096)) (q (w 0x1b3c52e84ab0d1e 0x23ec248842289c7 0x1c5c3a2814a8847 0x25e603089330246) (w 0x108c27186d30cc6 0x16ac00985231296 0x2b2e16d8a6f0c02 0x175406b816b0641))) (q (q (w 0x108426b83e900b6 0x1a7438984ab07b6 0x226439f84bf1532 0x239c32a86630e2e) (w 0x168c2ce8b4d0da6 0x212c13d850d0b4a 0xfa616d8a6f0c02 0x2ab43ae804515dd)) (q (w 0x4b41258655006a 0x28ec452819311f2 0x25f4409838b055a 0x5641f4885b0a52) (w 0x29bc0e58acb0f9a 0x1bb4444884b05b6 0x175600f827b0732 0x1c5c39a874500ad))))) (q (q (q (q (w 0xe3c1c6866115ca 0x20a436a8a270da2 0xdec38f405794fa 0x2b562868ad48e8b) (w 0x20ac577c52914f1 0x2a41f38ad515f3 0x198441987170e6a 0xe3c1c686510cb6)) (q (w 0x1b5451386d11392 0x20dc41480570f76 0x2c5c2d5830d0e8a 0x148c21184e280af) (w 0x18041bd88290026 0x20a429189788153 0x23e4369871f0cc6 0x16ac537894b0152))) (q (q (w 0x20dc1bd87e48153 0x2a658b80a909c7 0x28bc3dd8b4d15f1 0x1574269471f86f6) (w 0x1304389873587b6 0x1c5c44c879b0b4e 0x29bc38f8aa88f37 0x15c05484e30c02)) (q (w 0x2a1c2ea8057962e 0x291c52e40a982f2 0x138e0308943097e 0xb644a58a6f0a22) (w 0x214575869c8bab 0x52c0bb80a51486 0x14743998741052a 0x2b94390871d00c2)))) (q (q (q (w 0xe3432d86610baa 0x289c3688969071e 0x9ec2d5894b0daa 0x5e443d82d90732) (w 0x139c1e48a5a8297 0xe3c25f85030d3a 0x1b4432d82410daa 0x90620b827b144e)) (q (w 0xf2625880250f25 0x170a120c24110f5 0x52c12045d58af2 0x9062e5869c8297) (w 0xf742ba876d0f29 0x250c26b83c308d2 0x5238fc4bf00c2 0x198c147476d8e16))) (q (q (w 0x2a2c30089af0da6 0x16742d185a505b6 0x1e5632a86d2851f 0x2a2c30089af051e) (w 0x140c2ce871f05b6 0x9ec25f869d1532 0xa3e20b85ab05b6 0x9ec02d80d30095)) (q (w 0x29d42f040d38982 0x14427a471f8cb6 0x17542a6815101de 0x160a2eac9370af2) (w 0x34c38f436d86da 0xf9c202807310ee 0x130434e84f109ea 0x1754430859f0b42)))))) (q (q (q (q (q (w 0x180418688530a4a 0x21f40bc828f04f6 0x34e054814b10f6 0x34c58b87451061) (w 0x564294897c81a7 0xa3e1ed84208297 0x146452e83e70956 0x180454c884315e6)) (q (w 0x198430a8a8b05b6 0x1b5436886510cb6 0x2ae42f3471f90f6 0x226438984ab07b6) (w 0x196c3318a9910ee 0xb6c54586010ca2 0x138c4d747458a1a 0x1d143698a990b46))) (q (q (w 0xb6c54586010b56 0x210c28685a30b4a 0x198c36944e38c2a 0x1e6a3f2c38d0e8b) (w 0x24ca414c5191532 0x14a409187c500c2 0x16ac42985d50f36 0x2a644308519061a)) (q (w 0x20a22eac2db1516 0x16ac24a85d50b42 0x175616d87e51516 0x1f14429814b1019) (w 0x2a643cd84230026 0x2a2c16d85ab0a32 0x175436988a5071e 0x138c30087e51086)))) (q (q (q (w 0x5e438f887b003e 0x1cc24c84f88847 0x11e41c582ad0972 0x52c2e185c71026) (w 0xfa40ac885b0a52 0x72c16d8acb0f9a 0xe6421188891096 0x7c054827b02f2)) (q (w 0x5e4069805701a6 0x2a63c784b080af 0x15e52880570fbd 0x34e1e8849d081d) (w 0x12e20a5c7270b4d 0xb5449e41cb892e 0x158c2b28a5c87d3 0x15cc2b88a5c8847))) (q (q (w 0x169e4c78b3509c7 0x1af419d863f14b9 0x1984537833d131e 0x15c36a8a910da2) (w 0x1cbc29f8abe8bab 0x9ec19e894515ae 0x4a4566453f8676 0x5dc29f831d15be)) (q (w 0x1f9419d863f0c72 0x263c35e8b350522 0x21ec19e827b05b6 0x23e40948ac882ef) (w 0xcf413d831d0fca 0x1c7e3f288988a7f 0x2cd42b985710e26 0x5dc2ea4727931e))))) (q (q (q (q (w 0x8bc139417780ae 0x138a2eac3b304a6 0x1b5459a898f11e6 0x15343d480ee89c7) (w 0x2034430885305e2 0x1bbc2e1815102ae 0x15542af85a3147e 0xe2c186898f0b4e)) (q (w 0x20a656087c48f37 0x1efa3cdc79b09c5 0x29a41bc5a3163a 0x20dc2d3493380c2) (w 0x14d4293827b067a 0x1c7a2d3c4e30f36 0x1c4c41485a50b46 0x263c59a85710ae6))) (q (q (w 0xb0e29f82c305b2 0x1efc41b85a50e4d 0x9ec19e853f05b2 0x169c16185350a4e) (w 0x15c0bc817709c6 0x58e0b1817a80af 0x7da0bbc3f909d5 0x2a6a109c1610426)) (q (w 0x84c18d42c38a06 0x138e02b87de85b3 0x150a29fc1590765 0x167442945a78982) (w 0x1c9e2cf86d08e3f 0x32a3cdc59f120d 0x172c458482982b2 0x6d417a81e6906f)))) (q (q (q (w 0xab412482ae9163 0x25f6097889892f3 0x1b6a4d7c1350135 0x19ec36f49c98dd6) (w 0x296e19e8292948f 0x154c08c84730059 0x11941e44a6f8a9a 0x1af435d834b0692)) (q (w 0x25e41bf871c94eb 0x4fc1d34a87855a 0x18043494a8b8696 0x5940fa4a9184d2) (w 0x8a419641f58486 0x14144a14229864e 0x250e1e684148487 0x2aa625f850513fd))) (q (q (w 0x2ae61f983f51135 0x1734157807d0e05 0x1ba436d4abf8336 0x250625f89409583) (w 0x12fc564c50512e1 0x2b361f889889597 0x18ba56bc65b0d21 0x28143694adf840e)) (q (w 0x6c415d4ae58722 0x2be619e86bc95d7 0x72a58bc58912fd 0x5642e185c50a66) (w 0x23ce2d188f28397 0x2d1633085970da1 0x2d1e349839f0b71 0x259a5a5c52d09e9))))))) (q (q (q (q (q (q (w 0x259a5a6c1070206 0x2d341d1810101fa 0x118c232896c969f 0x2d4e281896696a3) (w 0x13524f9c9f30d25 0xb7449e4b558982 0x2d661c78a0096af 0xc925adc25504e5)) (q (w 0xd6c1924b5d86aa 0x296e0308a5a96bf 0xcb2053c017014d 0x2d8607585530c56) (w 0xd46383876b06a1 0x20a25b1c07f09d1 0x15c435d48298a6a 0x1dae383876a96cb))) (q (q (w 0x1e61c980790559 0x3521a6c34d1665 0x4b436a4b678082 0x12c25b4c393055a) (w 0x199c38e4b6b91f6 0x2db61a3893c8ccf 0x2dbe36a88f90295 0xab254bc345152d)) (q (w 0x9e4160837f00fe 0x2dce2ce891896e3 0x18ba5bac2070659 0x12442ed4b7784ae) (w 0x2dee0a183a296f3 0x16c0254b7d868a 0xa4410c83a096ff 0xd0c5364b818686)))) (q (q (q (w 0x65e0cb82aa94db 0x2e0e13484af0d25 0x2e16260855f09a9 0x1a725c3c55f0d7d) (w 0xe825c4c285098a 0x57c1484b8b847a 0x9245c54b8d82ce 0x2e3e0ac83ae9717)) (q (w 0x1b525c8c2ef14e1 0x1b7a091c1210246 0x173c3814b938cee 0x18244584b958b9a) (w 0x131c2c484e89163 0x2e662ce86d4972f 0x2925cdc3851165 0x16742744b9d828a))) (q (q (w 0x2e8633286d2973f 0xeca5cfc4c7173d 0x96c5bb4ba38de2 0x26415e4b778382) (w 0xd2c2b286be974b 0x1d863b08396974f 0xfc4263858909cd 0x2eae2ce89689753)) (q (w 0x2b7a5d6c1350139 0x26415c4adf8cea 0x13ac24884e8975f 0x2ece2c985b29763) (w 0x2ed62d283850dad 0x1b424bec48b12f9 0x4441944bb78b3a 0xef45904bb98232))))) (q (q (q (q (w 0x2eee13388b29643 0x2ef60a1856b0b69 0x2efe25685671765 0x2f0613c82c10555) (w 0x1dde22287770e7d 0x229415586511245 0xa0c38149238716 0xffc0074b899712)) (q (w 0x20944d988129787 0xffc2f54bc59072 0x2f260d985e8978f 0x150409380fb1489) (w 0x42c0774a458a8e 0x2f3608580f09797 0x2f3e24081190059 0x25125e8c01b086d))) (q (q (w 0x1aec35f863f0682 0x8fe11f874497a7 0x22e25eac6790dbd 0x124c1fc4bd78c4a) (w 0x124e2c986d109ce 0xb23d5c7090f55 0x18ca5ecc35d06be 0x2c0364bdb8412)) (q (w 0x2f7e1b0832497bb 0x6245f0c1d1075d 0xc9419381710216 0x9c173829f056e) (w 0x2f8c08688a697c7 0xd43ab81a497c7 0x10ec4a1843c97cb 0x2bb613e8aec9287)))) (q (q (q (w 0x264a5f3c9e9037d 0x15a435d4be98ad2 0x2fb6076832a97d7 0x2fbe15e81d70571) (w 0x16d25f8c21d0741 0x75c30a413b8276 0xe9a0ebc5ef0bce 0x115c2a54bf384d2)) (q (w 0x23161c088c497eb 0x2fde24584950d1d 0x2b125fcc3370d79 0xd245994ac5892a) (w 0x1c243cf85a89667 0x198c1c886d297f7 0xb2c13c88c497fb 0x10fc31b862c97ff))) (q (q (w 0x1a42600c5410d76 0x2eea601c64104ce 0xf6c2694bbb84c6 0x8741d34c058ae2) (w 0x1afa603c3490d7a 0x302e1a58c098ae6 0x303636a812b09d1 0x303e2b285630e25)) (q (w 0x2462608c3d10821 0x13fc5584c138b1a 0x11b423385b89563 0x305e2c98b18982b) (w 0x1a3a50cc2791431 0x19ba60cc4a90cc2 0x9e4157466f8f56 0x256e1ba895a8f57)))))) (q (q (q (q (q (w 0x18ba60dc1ad056d 0x5bc0c44c1d8412 0x30862848b96983f 0x308e10f821b0391) (w 0x13525e0c3811781 0x164c4b44c258d2e 0x253e09e894e984f 0x28ea614c5691375)) (q (w 0x1445d64c2b8716 0x24ae495803c975b 0x30424d7c051135d 0x95c5204c11893a) (w 0x85e10b86189483 0x2b3230cc2ed15d5 0x172c4af4acd8bea 0x28ce3028a3292bf))) (q (q (w 0x2db2536c2d314d9 0x9ec52d4aeb85aa 0x138e14584e294b7 0x15a5b6c5fb1305) (w 0x1a645c440578d9a 0x19fc01d86809713 0x1a0616588c48cff 0x15a271c6cd09c5)) (q (w 0x1a5c5274057838a 0x248e1408922918b 0xf2527c09909e9 0x640f54c2d84b6) (w 0x30c64de8878985f 0xf8a619c6e70db5 0x30d621c843b08ee 0x10042784c37882a)))) (q (q (q (w 0x30ee18283b29873 0x22e261ec4bf0d39 0xb545ce48b9840e 0x6c415b42d580c2) (w 0x30fe04784f4973b 0x152c088847d0b0d 0x12ea620c93b0aa6 0x161a621c49708de)) (q (w 0x152c0888c4588f2 0xc92623cc430aa6 0x312e0078c498406 0x21e43168bd511a9) (w 0x21dc4358843137a 0x312c01e48d594a2 0x120446a840107fa 0x444511858701de))) (q (q (w 0x154c2a5813500a2 0x13d4374869f0d42 0x22c03780ca91ab 0x15a42af885e937b) (w 0x312e49f883090bf 0x1a843748c4d8ff2 0x3ba627ca5110be 0x15341928c5180a2)) (q (w 0xa4015847306e6 0xf433c825908b6 0x31564c7881e98a7 0x15541968c578ff2) (w 0x4d4341854d0c56 0x29443508c53006e 0x23541e8849d0dd2 0x13c427a86db189e))))) (q (q (q (q (w 0x9c2c346e98d3e 0x1ba637486de91ab 0x154c2a5811101dd 0x25ae27f896a94a3) (w 0x1faa627c47308b5 0x1fe2629c7ed0502 0x13fc60b4c598d42 0x316e29384f0982f)) (q (w 0x317604a80e900a5 0x24e262fc1af03cd 0x1aa42df4c618362 0x1445e54c638d5e) (w 0x21c0074bcb826a 0x319e0dc803c98cb 0x1b2a634c095001d 0x4a45b34c6b91d2))) (q (q (w 0x156a094c5450a82 0x18e44a28b8b02ca 0xc7418d846d01f6 0x23c45fc8b351476) (w 0x171a0b2c3370502 0x99c1d0455b82b2 0x3941954b678692 0x31be2af86ba98db)) (q (w 0x1b7a628c13518a1 0x25c15e4c718cfa 0x238630588e098e7 0x83263ac6090bd1) (w 0x1162229c00d08a6 0x177a22cc49d07a2 0x26622fec19b0bfa 0x82a63bc375059a)))) (q (q (q (w 0x31e6319862d04b2 0xc9463dc2590dbd 0x31fe0888c5098fb 0x32062a984fb0a96) (w 0x14b404d4c83893e 0x18ba642c4f109f6 0x8d414f4c879156 0x11e425c4c89846e)) (q (w 0x592645c5c30b8e 0x1a641574165859a 0xbcc5384c8d8bfa 0x3246119818c991f) (w 0x17b24cbc50d132d 0x39401645ed8806 0x324e19283270402 0x21da64ac22306a1))) (q (q (w 0x2fc264bc7df0bf6 0xd5c0164bf18446 0x81401e4c9986b2 0x5961ba8164840b) (w 0x7dc2ee86990635 0x98c134868b034a 0x303c5e9468b8742 0x23e42d0871d1132)) (q (w 0x303e3f28b350daa 0x2cd4211871d17a5 0x19843934423871e 0x1f9460784230e4f) (w 0x303e37186da8847 0x22da64dc3631415 0x22de2a6854b01ca 0x15121b4c36911ad))))))))) (q (q (q (q (q (q (q (q (w 0xe7448145458abe 0x14242c985690d7e 0x140c25f84ea873b 0xa3e5a8828e91af) (w 0x452333c6690ccd 0xc0c1d883b304e2 0x1ac0c4829e822b 0x19ec33e803c993b)) (q (w 0x327e1748b9c8cfb 0x7a40f3822d04e9 0x32861dd844484eb 0x31e2651c2e913a1) (w 0x179427d4c7988ae 0x1d3438a4ca58132 0x32a604b84fa994f 0x1ef2655c40b0bdd))) (q (q (w 0x3a656c51d0a32 0x26433e4cab9956 0x32be04682ba8cfb 0x7822f6c67b0bd9) (w 0xbcc6574cb184de 0x24417782ba995f 0x271c58784fa9967 0x31ca65ac6df0cfa)) (q (w 0x32d465486df0bca 0x32d649d84369953 0xf2539c2df14e5 0x13d42068cb7811e) (w 0x61414f4cb989e2 0x32f604a84fa9977 0x1a7265fc6710dbd 0x14242734cc18512)))) (q (q (q (w 0x317a661c4c70b12 0x11bc1e94c5f8302 0x331e1ef8437198b 0x33261c383891131) (w 0x218e441855f10c5 0x332e09a8051013d 0x31b2666c1350659 0x88c4594ccf97b2)) (q (w 0x334e2338c9499a3 0x21aa66ac3650059 0x24ec2a54cd78ad2 0x336e25f885299b3) (w 0x223c66d8cd709a5 0x164c4354cdb90fa 0x172c43b4cdd90a6 0x164c42a4cdf90f2))) (q (q (w 0x164c4394ce190da 0x21da671c88d10b6 0x1b4c332c8790cca 0x339e66b86ba99cb) (w 0x109e218842709e1 0x2db2674c4bf1031 0x204c44186530b96 0x33ae44488870fce)) (q (w 0x243a676c5cb0bb9 0x141c438490f84f6 0x225644a884910b2 0x207a677c10d01dd) (w 0x196c6704cf182f2 0x5ca670c6d50da6 0x1ebc43e4cf38406 0x33de134883099eb))))) (q (q (q (q (w 0x1fe267cc1830471 0xf9267dc831068e 0x21aa217c42f08ee 0x1ebc35e4cfd8a2a) (w 0x34063d78ce699ff 0x13c6774d0390fa 0x34160cd883699df 0x2142683c0ed001d)) (q (w 0x14404e4d098a26 0x1fe4163880c9a17 0x343e026800e9a1b 0x344640a82c71001) (w 0x1fca578c27b15e1 0x2aec40047f389c6 0x13c429789ae9003 0x29a43f34abb89f6))) (q (q (w 0x29a644388131106 0x344e40682d10f89 0x34562a584550079 0x3a68bc6070d0d) (w 0x1aec43e4d19918e 0x1aea68eccf51a37 0x140c2694d1f99ea 0x25b44294d21897e)) (q (w 0x1af443e4d23911e 0x14e029800e9a4b 0x349e40f88f11061 0x1fbe19e83370fdd) (w 0x1efa2adc6eb0ab5 0x3a694c51d0a06 0x15ec0164d2b82e6 0x34be16788c29a5b)))) (q (q (q (w 0x8e2698c65312dd 0x28643e64d338402 0x34d642d87ff1026 0x18ca69bc9af09f1) (w 0x348443d4d398402 0x13c46914d3b90a6 0x20341ba88309a47 0x11f42a54d3d903e)) (q (w 0x35062aa8d269a7f 0x350e412837b1071 0x207a51fca3f103d 0xe2c4094d458716) (w 0x145c3e54d47904a 0x33c2438c7ad10e2 0x26c46294cf18d46 0xb454e800e9363))) (q (q (w 0xaf40b8800e953b 0x2a72629c13501d2 0x18ba54ec0df01d2 0xcf418f4d49840a) (w 0x205c1c088029a97 0x353e66b887c9a9b 0x34926a8c7ef103d 0xbcc6854d2599ea)) (q (w 0x342e0d882b7057a 0x354e4118af90ff9 0x20c26aacd0b0079 0x59640f880d02ca) (w 0x18ba62bcc5710f9 0x1a1c54e41fb83f6 0x6ac0b94a9d806e 0x2084513880e9aaf)))))) (q (q (q (q (q (w 0x29f440f4d598cb6 0x207c452880c9ab7 0x19446afc87f1abb 0x18b412c86329ac3) (w 0x359633286d09ac7 0x2032516ca2d103d 0x33dc3ef4d678502 0x134a6b4c69119ef)) (q (w 0x27626b5c4d7020a 0x35b61d883b50602 0x283a6b7c56910a1 0x2fcc4154a0f821e) (w 0x9140fb4bf38fb2 0x1f2a0fbc31f063a 0x141669488590a0a 0x876349821d0d1d))) (q (q (w 0x216618d812701ad 0x34a63178c2d1a55 0x2a764548a9d0a99 0x34ae40e85931031) (w 0x8e26b8c20502e5 0x7741da4d7384da 0x356436841dd9746 0x35d609a854e9ab3)) (q (w 0x205a6bbc13509f5 0x15a440e4d798702 0x91c4134d7b904a 0x35f6028800e848f) (w 0x35fe41184e30ff9 0xe9a6c0c6390d21 0x24fc40b4d838202 0x361635f87ef0fda)))) (q (q (q (w 0x216a6c3cd211055 0x342441e4d899ade 0x15a443e4a6394c6 0x362e6198d4e9a13) (w 0x362c3508d8510f9 0x9dc11c4d859582 0x20c4164880c84ef 0x22a44c642c98fbe)) (q (w 0x2a243f5498d9ac6 0x21fc40f84e30ff6 0x362e0de82b68ff7 0x207c6c6c4e30ff1) (w 0x1a1a6c8c87f1b1f 0xf26b1c62d1ac6 0x6ac01e4cf399e6 0x2b7c01e4d9399e6))) (q (q (w 0x20341c088309b2b 0x20c41c08ce49b2f 0x8241964d99901a 0x36761a389f49b37) (w 0x203e4198381101d 0x21fa6cfc2791019 0x7f40b94d999b32 0x319e6338cf29b43)) (q (w 0x33ce01e80eb0659 0xc8e2a883230c65 0x1f7a624cc490079 0xc926d1c80d1306) (w 0x335c35f4da583f2 0x36a628c88429b4f 0x1f5a6d5c2250649 0x225e44b82cd059e))))) (q (q (q (q (w 0x20326d6c5191081 0x36be41889199232 0x35ce1ab81f91ae5 0x1f226d8c32f0d79) (w 0x1ff441a886f05aa 0x95c12c85ee9b67 0x140458c4db5841a 0x1b4443f4db787e2)) (q (w 0x210c28d87c49b73 0xc9412883b09b77 0x1fe46ce88309b7b 0x15a44374d9d90f2) (w 0x37062b4880a9b7f 0x212a6e1cc990651 0x181c1f24dc5895e 0x37262dd84f09b8f))) (q (q (w 0x28bc1234dcb8db6 0x10c41f084f0945f 0x34ec66c847d07ca 0x34ee66c855507aa) (w 0x15ec0168d391a39 0x11f449d85551882 0x349c5344dcd99b2 0x1acc377887f0576)) (q (w 0x4c46b181c10b8e 0x31440778039006e 0x17c462085530af6 0x10c4217893b0aaa) (w 0x18341f1800d0016 0x336423e83e51a76 0x30cc62040ef9b9a 0x348a077cd3b01de)))) (q (q (q (w 0x10c41f0855507aa 0x11f4077857907ca 0x1a7c07742bb99b2 0x3ac2a940ef8576) (w 0x11f46e342bb807a 0x3be0778d3b19b2 0x7e400784070575 0x7f62a980ed03fa)) (q (w 0x36b21f0c23306e5 0xac46a442f8a2a 0x1ace228803c8863 0x34b246ac66d0e39) (w 0x12fc4cb4a698aee 0x171421985c2932f 0x29be537832699b3 0x348e1ab89e91b41))) (q (q (w 0x161a537c22914dd 0x154c534811908e6 0x3b44638229064e 0x394225802c9a5b) (w 0x170269dc54d0a96 0xff41e94da182b2 0x18bc12d86869b5b 0x2f6c104817308aa)) (q (w 0x18b42508d628d0f 0x232a6e3c45707a6 0x210212ec32d04ba 0xf4c0074dcd8ad2) (w 0x374607283729b9f 0xee26e6cdcd1095 0xf2c3884dd38de2 0xc921e5c6210c3e))))))) (q (q (q (q (q (q (w 0xcaa6eac3570456 0x32641934dd78c52 0x6660cc8b229bb3 0x2c8e19e827b0635) (w 0x27526edc5cf17c9 0x266e28683f11336 0x13d24eac26b0d25 0x176a215c4fb0856)) (q (w 0x2240074ddd8b9a 0x13ce29284f29bbf 0x37862b985711289 0x299e4378a670d1d) (w 0x378e16f82e10f65 0x56a04bc0970e35 0xfda085c1310216 0xf1e24884df078e))) (q (q (w 0x37962b98b4d0d7d 0x169428188990e26 0x2e6e6058b9a9bcf 0x3022113c227183d) (w 0x11ac35d434f869e 0x379c2b8896d1813 0x113c2414c1f8a06 0x37a645f88b69bcf)) (q (w 0x22bc5f689dd001d 0xc921b1c20106c6 0x37ae1b48be3141a 0x1c4c2b7834b0d7d) (w 0x37b62cb85991132 0x33526f7cb3b14b9 0x2ae266acc931936 0x32646494df18512)))) (q (q (q (w 0x36b622b8dac9be7 0x2e6a67cc1ff19f1 0x113c64c4b9b8706 0xf26facbdb13ba) (w 0x29a445b4df7840e 0x333e667802c9bf3 0x333e667844f0c65 0x13d26fdcd2d001d)) (q (w 0xee26fec00f0116 0x8e21dcc30102b2 0x31e211cc17f03fe 0x1b414f4c79801a) (w 0x251446a86d29bff 0x165c2cc8b3b1bde 0x134c031895091ab 0x3044278495189b6))) (q (q (w 0x1ea40074def8a96 0x380e1768e019836 0x381617c818503c1 0x2a065408cc10df5) (w 0x33061ad8d6d064d 0x35b62bb84b70b7d 0x6045348d3b1a31 0x3940364d19830a)) (q (w 0x1b4c1c18c1e9c0f 0x140c47a8c030da2 0x364c6fe4e09897e 0x171c099857b02b6) (w 0x10a41fe842b0b7e 0x149468c84f11872 0x20c432d8e0910a6 0x183c30885f110fa))))) (q (q (q (q (w 0x15320adc6f310f6 0x16fc21484f31796 0x1554429852519b2 0x207c32d88f11c12) (w 0x17c40ad887d1062 0x21dc379887b0c1e 0x16fc21484f082b7 0x214c49f85250aaa)) (q (w 0x20c43fc865b1c12 0x21ec30785f110fa 0x56e43b815b0de6 0x37b2214c56d0d75) (w 0x300c3698383167a 0x1b4432d886b10fa 0x56c43b88310cb6 0x8240b9415b8be2))) (q (q (w 0xb412f8e0489e7 0x1ac25284b70d26 0x56400c80cb086a 0x59c5f2456d85f2) (w 0x59e369869d0492 0x15d22b6c5330ad9 0x32c22bac0250f2e 0x9bc5c747978356)) (q (w 0x2e3c242803c971f 0x23c5fe83550296 0x2bbc064880d1aba 0x16ac29e81590032) (w 0x4bc17c852509ba 0x381c14f4b8f8da6 0xd5468c83271a5a 0x306c0074bcb85f2)))) (q (q (q (w 0x357427887a907fa 0x21dc32d8b8f1796 0x1f125c7c2f90a4a 0x9bc01e4bcb8a3a) (w 0x2da40a583af090a 0x9e4149832f17fa 0x20346868055011e 0x6457780cb0192)) (q (w 0x16ac29e830102b2 0x32c63fc852509ba 0x2fdc3a7863f0e31 0x2ff44c2814b02f6) (w 0x4bc16e827913ca 0x380a66cc65b0da6 0x33626c9c4f107fa 0x364c406827900ba))) (q (q (w 0x32c43e282dd069a 0x17c429e8b8f0ff2 0x21f443b85ab038a 0x196c368852509ba) (w 0xda41d7405d90ee 0x10d42b684b703aa 0x135c46b83d507ce 0x140c25f805500e6)) (q (w 0x14cc00c80cb0192 0x15b617c85f102b2 0x33414280590095 0xd5419388d71572) (w 0x357403d89e517fa 0x12e25f865b101a 0x2f8c68c8d2d1bfd 0x307a5c7c2f906aa)))))) (q (q (q (q (q (w 0x2e3c40f87e5166a 0x1f142d285a30096 0x21dc43d887d10a6 0x21dc32d85f10ada) (w 0x21ec0ad805d10a6 0x1a4a025c6110c1e 0x15ec11f85c1094a 0xd342d1806f183e)) (q (w 0x32c064804d0ff2 0xc04299801902b2 0x21f432d88530be2 0x1c4c3c88b6a809b) (w 0x90c11f85710d26 0xd342d18c1f069e 0x12c3fc804d0f8a 0x196c2d584170be2))) (q (q (w 0x174429887d10ee 0x1844307887b02b6 0x12e43b865b0da2 0x2262026c9d9064d) (w 0x18fc64a8103156e 0x1afc5fe89e5114a 0x335c4068beb0a2a 0x196c1cc852d14f2)) (q (w 0x1764358b450516 0x23540ee804d103d 0x1afc320863f065e 0x21ac3788cd717d6) (w 0x17432d887d0da2 0x18442f886d10b32 0x21ac0ad887b0c1e 0x21f443b865b0096)))) (q (q (q (w 0x28d43b189d4809b 0x109c6d6405d806a 0x36041768e0110f2 0x1745fe823f101a) (w 0x281c3688b450b32 0xe640e285f1069a 0x1fe443e88770cb6 0x56c3078611009a)) (q (w 0x1b42026c04b10d6 0x196c026815b99ba 0x12e43f804b10ee 0x3352026c4b71bcd) (w 0x284c63641dd8afa 0x113c45d456d81ca 0x16d407e8a488b47 0x1d8e2c98ab116a6))) (q (q (w 0x235612b81710385 0x3c4eac20117d9 0x80445782710472 0x22a44f8803c915f) (w 0x59a503cdc7153a 0x23a46494a1384f2 0xb341bf89989493 0x29262278a48953b)) (q (w 0x22ac2bf88bd0ad9 0x2ade34d8a968adb 0x3bc02688bb140d 0x267c40f856d0af2) (w 0x31aa503c8770cb6 0x1bb42bc80ef009a 0x357412f89a4809b 0x15b41b7869102ae))))) (q (q (q (q (w 0x1bb402686371156 0x196c2f88a071062 0x284c120404d90ee 0x4bc124814b09be) (w 0x257c41b8ba10922 0x21e435187f90da2 0x14f42d5804d19be 0x21dc32d81c50be2)) (q (w 0x1b2c2d18322809b 0x267c40f856d03ba 0x21dc32d86f71062 0x275453c8d5c8647) (w 0x214c2968dad001e 0x8e428a80ef0ec6 0x23a4107864704e2 0x2842aa857d117e))) (q (q (w 0x29246ae40ef8732 0x33742968a790a96 0x196c36888770cb6 0xc8c077832310ee) (w 0x21dc32d804d10d6 0x1844307804b10f6 0x1b4c54c8a5c81df 0x136c40f8b29168a)) (q (w 0x83c3238061115e 0x15542be88bf11d2 0xdbe3e287f905ba 0x2d5a2b6ca491319) (w 0x2d1402e85a38672 0x9ec3f28b591296 0xb740e2856d103e 0xc8c1b783990f8a)))) (q (q (q (w 0x3bc3d686a30ff2 0x196c307804d10d6 0x1844025887b10ee 0x8644d6456d8be2) (w 0x1f945ac805d0672 0x306407988b7103e 0x18dc45586470d22 0xc8c1cc836f0ada)) (q (w 0x1f1435187f905ba 0x7142f880ef0f5a 0x13443588770cb6 0x1844307804b10f6) (w 0x1a74151816680bb 0x9243848783078e 0x27845d08b450b32 0x337c43c895f106e))) (q (q (w 0x196c026886b00ba 0x18440e285f110ee 0x12e025860f082e 0x2262026c11f0291) (w 0x17632f86891656 0x3a025c04b10fd 0x22c00740ef80d2 0x59e66b8d2681e7)) (q (w 0x207a10cca39001d 0x214a151c83117f2 0x313443e43239282 0x15b66df888686df) (w 0x216a1b7cd4f06dd 0xa043ce47638a06 0x154a3cec2cf0336 0x4c401e48af88e6)))))))) (q (q (q (q (q (q (q (w 0x18b24a0c54d0b8a 0x257e22a804b0cee 0x257c3c584810a95 0x257e025867708aa) (w 0x34724c6c5551a35 0x257c68149a58aaa 0x1af451589b693c3 0x20cc19b8820936f)) (q (w 0x152c21f89b70d7a 0x337c43e89b79a82 0x2784375895f19ea 0x9c41d7495f8096) (w 0x5cc0ea823893c3 0x1b7c025417f82fe 0x281e2aa86ba8473 0x284e17c8181053d))) (q (q (w 0x45c40f898f0ff2 0x3c2a9844f0b0e 0x36b401e8095026a 0xcbc33c842b084e) (w 0x176a04ac5550d7e 0x1dd41ee83c3077a 0x1aec66d863f0e2a 0x207c213c341067e)) (q (w 0x105c2f886bf012a 0x10aa04ac5550ca2 0x1afa3bac54d026a 0x335c20b85f1084e) (w 0x25401e881f0eea 0x194437c861110ee 0x257c02582390cf2 0x339a04ac87d0c1e)))) (q (q (q (w 0x21f404a842799ea 0xf404c8164812b 0x2ec42d447758856 0x2fbc03982c31493) (w 0x943cf803d023a 0x12fc60585710a06 0x214c4188d27166a 0x14f43ba8165103e)) (q (w 0x8e433c85ab0d9a 0x1bac4af860f0c22 0x26da3bac04b012a 0xcdc418479f99be) (w 0x1e7a4dbc81f12bf 0x254375877519ea 0xa0463b40958096 0x1b6c04a887c8eeb))) (q (q (w 0x11543b840958096 0x28ae2e58a2a8f3f 0x25842a984730a99 0x1284641496180a2) (w 0xe401b86829533 0x128424f8dce9657 0x2e3e1ba880c96d7 0x1fe45f7c2d71061)) (q (w 0x307e37286d89833 0x25402586c30db5 0xb40bf800e98d7 0x1b6a0bfc0df01d2) (w 0x18ac01e817f0d8a 0x2fd42a5844f0c4a 0x19dc04a8c6b0a9a 0x184402582390cf2))))) (q (q (q (q (w 0x214c6b38c3c82ff 0x2042636c81f19be 0x116a63bc835059a 0x1440148c8507fa) (w 0x20c2641c42b18a2 0x21ac3fc87c505aa 0x116c1fe84f109fa 0x2440398c510052)) (q (w 0x342c2a5854d0856 0x152c24f8683193e 0x18443078c6b0a9a 0x10ae0bf82391656) (w 0x152c24f8c8318d9 0x183c2158c6b0a9a 0x26540bf82391656 0x116a0bfc0950096))) (q (q (w 0xb543dc4239893e 0x10ae40e87ed102e 0x12c04a8c0f02fd 0xdd441d409590f6) (w 0x152c63f855282ff 0x31b6332887e98d7 0x13d42788c1118d5 0x252641c52718ff)) (q (w 0x24843ec4cb18d42 0x21ac613885299ab 0xc8a66dc87919b3 0xc8e531884319ba) (w 0x339e22785770a95 0x346640f899f1061 0x11bc25c4d1b8cb6 0x196c43f4d1d892e)))) (q (q (q (w 0xc8e191887e9a83 0x20ea6a7c4810c9d 0x1f3441c87ff1a86 0x350e412888d10e6) (w 0x36426b3c65b1119 0xdc6854cb19962 0x22a425c89411a17 0x21fa4a0cce70a9a)) (q (w 0x304455d4d1b9a36 0x35726c8c54d0a96 0x21fa6c9c87f1a82 0x31fa6e7c7df00ae) (w 0x32c430683230d5e 0x2b344294323812a 0x263a566c8791086 0x22a425c4de78aaa))) (q (q (w 0x379c40f4dfd98c6 0x37f443e8de798b2 0xc8c6418acd19ce 0xc8e04a8cb10c1a) (w 0xc8e1918d850129 0x21da49ec93d0f89 0x138c43f43238646 0x1f141bd883a9907)) (q (w 0x207c3fc887f10d6 0x20ec3e24cb19062 0x25434f832299cf 0x13c086806c812b) (w 0x1a9c62a8a82809f 0x335c541406d98b2 0x10f2036c6a700da 0x14dc00c8c41188e)))))) (q (q (q (q (q (w 0xc8e57587b8821b 0x210c25f83f10a1d 0xb2c4aa450f8f8a 0x30cc03642cb8502) (w 0x1ad24aac8771a36 0x2bae3778535060a 0x21fc17e83031b19 0x1bbc2988c330d6a)) (q (w 0x31565608d9285fb 0x2b346f389411b9d 0x31543508c591582 0x1bbc43b881f05fa) (w 0xbf6036809512aa 0x1ad417883030ff5 0x30cc4aa86ef0d42 0x1b404a82fd0a4e))) (q (q (w 0x9ec1f4406d90fa 0xc1c35a42fd8662 0x250625886928ff7 0x1bea4aac5350ff5) (w 0x25c2784acd80b2 0x193204bc52b09ea 0x337c34e4c5588ea 0x1b634f806c9b0b)) (q (w 0x17726e7c65d1131 0x17726f3c65f1716 0x16d20cfc65f033e 0x37fe2ca8dfd827a) (w 0x3816031856b16a5 0x30ba703cb2907b9 0x67c37d4c2f8602 0x382638989451132)))) (q (q (q (w 0x2f325e7c237179d 0xec2294bcd8262 0x28be1868a2e88a7 0x2bb2705c1bd038d) (w 0x141c5d44aed85b6 0x2ea613d8d4a8a0f 0x2dfa6a5c6790431 0x155c4b54b7f898a)) (q (w 0xb5628b82d492d7 0x15a0cfc5cf033d 0x13fc5df40578516 0x38361048bd6977f) (w 0x1ba2646c19b1919 0x18a45eb46e99866 0x383e35187f897af 0x3302147c501051d))) (q (q (w 0x17ec3ce450184de 0x124e28484928f3b 0x1b62345cbf10d15 0x1fea373c6710dce) (w 0x2f8a3fdc60d0a6e 0x9fc5bf435f86be 0x1516260854496ff 0x266a5f1c5f71a09)) (q (w 0x2cd45e9499b8bf2 0x2afe2e78abe97a7 0x13525f8c06309a9 0x21ea660c0630ad6) (w 0x2b1c43e406d80da 0xfa43e24d05903e 0x183435a4e119062 0x94c0e14e138606))))) (q (q (q (q (w 0x2cfa70ac1eb03ce 0x26aa70bc07d0df6 0x341064e198a6a 0xcac69688cf08b6) (w 0x154c2398a230862 0x233e01b80eb0a9a 0x386e36886511471 0x18d270ec4311a9d)) (q (w 0x19e41038d4b08ae 0x387e22b82ba9a97 0x3ac6cd80371bf6 0x352c0768b749c43) (w 0x388e710803d1a97 0x388401e4e259726 0x38a613186909c4f 0x16da1b7c69f06dd))) (q (q (w 0x5042da4e2b827a 0x332c06341418ad6 0x37761f98ddc9c5b 0x38be2578bbb0d25) (w 0x38c61be82630749 0x389a719c2290419 0x1a841b74e279726 0x21fc332895c86df)) (q (w 0x30c44214e3590d6 0x30c643b886b10fa 0x34c271bcd3b001d 0x20c43ef88790bee) (w 0x2ac443f4d3190ee 0x21dc32d895c9563 0x38944aec86b10fe 0x38d4353806d0d3e)))) (q (q (q (w 0x38d6429836f1582 0xdca23fc47f07c9 0x9540f44373846e 0x38745eb854a9c73) (w 0x27c4119818e97af 0x26bc2a94e3b8d0e 0x38f627884f507a2 0x313e2a98c4f0a99)) (q (w 0x1e9c3214e3f935e 0x133e26782928f4f 0x1f0c3fb833107d1 0x35e21f4c81d105e) (w 0x12ea6bcc2ad14be 0x390621d843908ee 0x144e28985170f79 0x13d471e84011c7d))) (q (q (w 0x2aec2a94e3d89e2 0x390e0d881e89c7f 0x11f425187870cfd 0x39434f858708f2) (w 0x114420385530a96 0x2e7460d803d001e 0xbc415c80990f52 0x2dda23cce3506de)) (q (w 0x113c45b848117b6 0x2bda3d4cdf30056 0x25e29580971872 0x25c15b87a91861) (w 0xbc471a82b90132 0x25e23c836f0d3e 0x364470e8dc71bf5 0x11e671a8c41012e))))))) (q (q (q (q (q (q (w 0xdbc23c8bd71be9 0x26bc53744798d3e 0x14ac30684f5021a 0x43671a869f012e) (w 0x4343d4c4791861 0x63c514410d8d3e 0xf471d88b91baa 0x37ec1048ccd0d42)) (q (w 0x13c427a840107fa 0x1a7c086836f0a56 0x1ea2086ce3508f2 0x1af4541436f8d3e) (w 0x3c1018325065e 0xff44b0803d19ea 0x13c427a808f0802 0x43404b86a71c7a))) (q (q (w 0x38d41b7852b0d3e 0xa4013864e812f 0xdbe16282aa821b 0x341223cc061052d) (w 0x25e62c869f012e 0x25c37486ab0db5 0x33d4698452b9c6a 0x8a4534854c8dd3)) (q (w 0xe470f422981d6 0x366c00747a9806e 0x1ea63d480eb1a5a 0x1e2c3c38b6b0825) (w 0x115c5fa857707ca 0x2f3c69c4413801e 0x1e1e22b8bf514d2 0x38344f882330d0d)))) (q (q (q (w 0x22a445b8413007a 0x104a454c8c70a96 0x104e53489d513ba 0x214a4eac4bf100d) (w 0x143e40688770a1e 0x2bde18281591c31 0x2f3e30981df076d 0xc140ac85351356)) (q (w 0x38da5ebc6ef15d6 0x2f6e463820303f2 0xc940f280e507c1 0xec12c8c2d065a) (w 0x29a469d4c31806e 0x341611a818c999b 0x12d41fd86b30945 0x36462fb896e9a77))) (q (q (w 0x1f126e3c5cb0c3d 0xf26fac8531596 0x348c6b9800f1a76 0xc92691c471005a) (w 0x8bc6e84dfb84a2 0x8be12e8325065a 0x115420983730c65 0x97653482010af6)) (q (w 0xdcc1f087871a51 0x80412e84131a5a 0x8a4454857b14d2 0x976295869f0d42) (w 0x97467a88a31061 0x97634f887d18b2 0x104e0158577116d 0xdcc1f08687001d))))) (q (q (q (q (w 0x34b40728c930f0e 0x14ac1b9c41314de 0x3a343c6a10d3e 0x35546858c1b1a76) (w 0x1a7c374478785ea 0x9745378d2d0f0e 0x1a7c11486870cfe 0x8a63438d990a56)) (q (w 0xae212ec2f51739 0xf2343ca6f175a 0x2f3c065425d84ba 0x27bc57581590a6a) (w 0x1bbc3508a6f0d0e 0xeca3c3c2f10a56 0x5642998d6d1932 0x14ac37786870f0e))) (q (q (w 0x2f5c287468785e2 0x8a43438a6f01d6 0x104c6f9450f8a56 0x19fc3248d228d0f) (w 0x1a1c19280eb01ca 0x35b464c8a6f1a5a 0x1a7c28785310d0f 0x8a429586ef0d42)) (q (w 0x9742038e008453 0x1a841b986e905ea 0x316c608855301d6 0x97629582290d3e) (w 0x1a7c12e83731b31 0x29ba12ec52b0d42 0x6ac374450f81d6 0x3c33f8203045e)))) (q (q (q (w 0x143c01e8d2d06e6 0x316c1fe86a10d3e 0x14ac293825d1872 0x7f419241ab8452) (w 0x30442bb8a691932 0x6ac37786871bde 0x14ac114852718b6 0x1a9c03686a10d3e)) (q (w 0x135403087c48357 0x6ac619852a83fb 0x17a425085ea8357 0x127c24e85e68453) (w 0x103c468800e845f 0x17ac61685e684bb 0x21fc66e8b1886e7 0x195443f452b90a6))) (q (q (w 0x5c4679467f90f2 0x28e2343c5e90372 0x1ea45fa800f1606 0x17aa374cd2d0356) (w 0x1a123c3c6090366 0x22a62f585e704b6 0x6ac45bc7a91b29 0x2f3e66d887e9607)) (q (w 0x2f3a581ce1d1606 0x1a7c581869f0dd2 0x19cc5fa82188dd3 0x367c3fc4b03918e) (w 0xe4359854a97af 0x2c0c5e746b38076 0x3872581c1ab0dd2 0x2c0c5e78a1b03ba)))))) (q (q (q (q (q (w 0x319a374c6e90356 0x3c6498b0387c2 0x152c4638bf5089e 0x324e2a680e501d6) (w 0x2c3c27886af1151 0xc941f08c6719b7 0x3ac649803d17b6 0x1534350869f01ca)) (q (w 0x25940074c93918e 0x1034359849f1576 0x231c2a5854d1926 0x161c6da8bb88d67) (w 0x3c58783d308e6 0x288c62449658862 0x22dc4b286a1119e 0x34b462086b31c3a))) (q (q (w 0x233e0d586e90d3e 0x14bc04d86af12c5 0x286c27884fb12ca 0x31044678039081a) (w 0x1acc34f8d2d1c3a 0x1f32359c1ab0dd2 0x338c42d88131596 0x21046138846919f)) (q (w 0x102444f4847907a 0x2fd43128218913f 0x6ac45b8e1d0a96 0x1ba46968cdb1a5a) (w 0x21f210cc1ab0d3e 0x80c192832f1b4e 0x86453780eb007a 0x2dac2f342198d3e)))) (q (q (q (w 0xadc35781bb1882 0x13ec297809b05e2 0x86401c840d09e2 0x1acc34f8d2d0dd2) (w 0x2ba41b942198356 0x1ace2a5854d01d6 0x234a374c8af1321 0x2fb2457c4550ce6)) (q (w 0x10c42c3820d0232 0x258e0148a2091a7 0x1ba607686e9118d 0x1e2a4b2c69f0f51) (w 0x3c22b803d0cea 0x6ac20989651a5a 0x319a209c2190d3e 0x37e43d488b7046a))) (q (q (w 0x104c10c869f0356 0x180c67a8d688827 0x62c6b9867f0f53 0x22de35081b30c92) (w 0x30c40f183070039 0x1a841f087a904aa 0xc940d585e90ca2 0x1a7c53481f90af6)) (q (w 0x4540c541f98432 0x7e43778d731932 0x29a415d88b70c92 0x1acc1e883ff0aee) (w 0x22a435086e9001e 0x104c10c869f0356 0x29bc6c588ca822b 0x27bc716810a83f3))))) (q (q (q (q (w 0x1ac464581f914de 0x7c10c86a90d5e 0x6ac35086070c12 0x2c3c62d41f9822a) (w 0xf40758dd88577 0x7e4666802b1ae6 0x1ba40c5800f0576 0x45432486090d42)) (q (w 0x86434f84130356 0x15ec0758b02822b 0x258c22d854b0aa6 0x10b400e418b801a) (w 0x63c18181e90d6a 0x62c11986ef15d6 0x22a43438255064a 0x80c63386a10d3e))) (q (q (w 0x313c075803d0372 0x2634631418b801a 0x181c0c7802b0972 0x3ac633818b0c12) (w 0x6ac3508cf5189e 0x3410c869f0826 0x29a42a54115822a 0x1154339879f0317)) (q (w 0x155468f8a82831f 0x1a9c117854b03f3 0x1a7c0d58115031e 0x103462d42338432) (w 0x63c35381f88577 0x4540d582190d3e 0x152c24b8c62831f 0x45410c8233031e)))) (q (q (q (w 0x95412985e8822b 0x7e6719832c831f 0x30cc08a4219806e 0x19ec20485e68467) (w 0xf84638803c87c3 0xf8608a81ab001e 0x8bc67a898d0a95 0x45433d86e1115e)) (q (w 0xf861f0803d0356 0x115422386e111a5 0x231c01e85530cf6 0x454638800901da) (w 0x1aa448040ed8356 0x31c407683e1007a 0x3b611981150356 0x3b210cc0eb0431))) (q (q (w 0x2b243dc40ed8a1e 0x8ce40c8ce91006 0xdca1f0c2f513a1 0x1ee2209c22f07a2) (w 0x1fb440b880317fe 0x103e20783728d0f 0x154a354c6751791 0x30b471c46af845e)) (q (w 0x2eb415e46b1807a 0x1b861e885e68d67 0x31423cfc1450f89 0x31ac22d8c4f0052) (w 0x22be1a382928f53 0x268245bc6f90db5 0x227c01e48c7829a 0x20945788838913f)))))))))) (q (q (q (q (q (w 0x234e167880c9197 0x2406421895910d5 0xa8e67a82a310f9 0x258e3f3896f1071) (w 0x313a4b2c5ff1085 0xea4192498d81d2 0x26460c885dc8753 0x1aea465c8cb0ffd)) (q (w 0xdfc44e49a18c6e 0x288659586de9437 0x21dc421891510a5 0x288e17582b8922b) (w 0x35da537c71d167d 0x2aee5fa854d0822 0xf4a564c61117a1 0x118c2d94ae987fe))) (q (q (w 0x354c43e4b0388d2 0xeba30eccf50c3a 0x2f6c1924b2b844a 0x287e1808a1e967f) (w 0x127624e83d1189d 0x154a0dbc1b70579 0x17fc422449d893a 0x195c54848458be6)) (q (w 0x64415e880c96d7 0xfd41f980731192 0x21dc58c82c3106e 0x224c5dcc87910a6) (w 0x381c5524bc9911e 0x6845b887731572 0xfd425f82c1150e 0x286c4cc4aa587e6)))) (q (q (q (w 0x2666265869b059a 0x286e6c4899310b5 0x22ca5b8c1b318e9 0x28c56d4bd18692) (w 0x44c1b84bdb823e 0xedc64c8369046e 0x12245ed41138762 0x2c6416185b30b6a)) (q (w 0xdc62b489c312ce 0x29525edc6090d51 0xfd407e8adb033e 0x25c456985b500fe) (w 0x2c0c4b382c31632 0x17cc4c384d31642 0x294207ec4ff097e 0xccc389497187a2))) (q (q (w 0x1c4c19983a097db 0x57c4a44bff9776 0x159c26a83d900ca 0x8e38b872d0046) (w 0xccc1d082110631 0xb2c011894482bf 0x207c1408a3b02be 0x1c5c38e873f01ae)) (q (w 0x165425f82cd169e 0x2d3c5ff40238b22 0x266446484e88423 0x22fa165c3f307ea) (w 0x32d218ccb3f1b4a 0x7cc6f843339886 0x377426f894d0d3a 0x1dd21ecc6531312))))) (q (q (q (q (w 0x13745dc44df9bba 0x2e2455287f88e5b 0x1c8440684e51bba 0x176c471886b0b2a) (w 0x12fc43b85dd1226 0x390448a48bf99be 0x355405d80b70c22 0xadc15e832d013a)) (q (w 0x21dc2ed83e7117e 0x9645ef89090e5a 0x337c36f8651185a 0x8ec01b803b1126) (w 0x352c26e8c71111e 0x2a4431e8a34816f 0x2a32396c96f0c23 0x381c69085ad043a))) (q (q (w 0x165438488990ef2 0xd861b08318917f 0x207a05bc0b710f5 0x1654384878d07b2) (w 0x337c471823b1792 0x13744478893097e 0x1b429e887710d6 0x1b643c8c71016e)) (q (w 0xdd43ba80030045 0x2f5403640238b22 0x69c2548b6a80db 0x174c37f87531132) (w 0x1a7403e807f0ba2 0xdd414089b3055a 0x265441840b7859a 0xa046c2406d80da)))) (q (q (w 0x16562ca8b6287b3 0xa9e27582a70bbd 0x21b44418be91101 0x1b45ea8d028bbf) (w 0x2034166883080db 0x21b61fe8c848eeb 0x214a464cc7110ed 0x1ac46d1490980da)) (q (w 0x26c30780b90176 0xf9c27d84f1190a 0xdc66f88930bb6 0xec6a586e918e2) (w 0x232448486df0ca2 0xdd3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,224854557343762),(17,2074134017244715761077295690516320646169288750),(18,224855228514332),(26,222656339492894),(37,1144050660432199899),(38,10625756950164750401559),(39,10403119253),(41,873787398487720084),(43,69822948220969),(46,970578542513086573643301584974),(54,9408956493459459792983),(60,4685725226541284319257),(74,128108541468858),(75,1144051209986638043),(83,653658939767295677173799763988),(84,14315105791298295660616),(91,20106743906643530981851474712529920046),(103,3579091738697908314141),(105,117661368910023),(113,986394981894955163),(115,873801142920011931),(118,16711901371),(119,873797844385079445),(121,968380583385440407),(122,1270046982970499095),(126,299612622926008842474836459575),(133,105563922063512),(134,16913375389),(137,77380550681814691621568688),(138,139654688628923),(145,8523096095),(146,1270064574820999191),(148,698225990808482368784529850389),(157,3579091739248066551833),(160,436900846807261209),(165,29017724957496355705962526),(173,123159664648302),(175,19647332230746031769624602),(177,1315105519970877477),(178,864793395251355769),(179,123158188736637),(187,6612318097158036910111605876342806),(188,1144037462735388731),(191,3578961116714716536857),(195,98967523492005),(197,123709756620972),(199,127558852419759),(203,2287648496959042740265),(204,31435871623017108714364936),(207,57181517242403),(212,5963285945831437142467741565132808),(213,16711991515),(219,100617059328150),(227,1040449724778659998),(229,77379554481073518311645337),(235,9150657044278268182713),(238,1139539913173852347),(250,1342104577746755623),(251,737844302162181460226912567322),(252,1053945128820162714),(253,1071986469458272429),(254,684597726801444917),(258,1058459173606678686),(264,65300110360404257296733349564190752798),(265,1342130966160039973),(267,1342132618984276011),(268,1053962721878622367),(270,60480119504941),(275,11476992165),(276,127558852665510),(279,127558852665547),(281,7896044233144138448954),(284,1076488967493869762),(287,8523227183),(288,58830784970802),(289,50583373783065),(291,9371810782839703584831),(302,616563962926336436769712840850),(304,572014332649791529),(314,70124781916130796891324552),(315,584365733918800485121892090020),(327,468422195170320454),(337,138554170147002),(339,2109625644049796111800783270764595),(349,1121523315909517519),(353,66526762426390),(356,864791195288395835),(357,2454426606102948689387209718423591),(362,436884901539815446),(364,737844302235972945069583220773),(382,35738087759897),(396,1139531114865975471),(401,56220658985264355769491506),(409,8560298168131683664008),(413,418867204697006109),(422,8389042221),(423,8389042205),(424,22971952030670855738851356),(431,869297544702107805),(432,1139531114798817455),(433,9335115480016407191725),(436,112163139592373),(438,1139534415615500477),(439,2287643992259903668249),(440,309521583406480148306292375598),(441,1044962120969011358),(458,23576414949485369715179550),(462,4686036011202611175489),(468,9482495751431411548326),(476,77379554359467530467483801),(483,1468225710895726663),(484,29017208394613598349262876),(485,2231332483792255828720729324863516),(487,128656686538949),(492,1053968762145300535),(496,136904701305001),(500,67706930285912035190112306),(519,70126220897294129324114078),(521,1044962120767660190),(529,69827377717307),(530,31435318297265438351237145),(531,138554170409085),(532,68726725288013),(533,554655172902191392276863205398),(535,123158725075033),(536,138553499295917),(553,932356736383549611),(556,119860459299015),(568,12080996517),(572,270245118056103961),(575,15906439365),(585,6612380004134192660827195694448706),(590,128657558921370),(614,53882177216562),(615,3283894276878479302706),(623,2454443940286366636073690820206647),(625,92367500042293),(633,1058448727910678691),(635,139652339056723),(640,77380587516749996168175785),(642,136353804386393),(643,463924094040727625),(647,14698373279),(649,109961364119641),(661,1144037465016434758),(671,9445746381770938843289),(674,68725584248858),(685,9408852906269245710489),(694,1135035763991068765),(698,37480242601799905119141916),(705,139103322218668),(714,3579064714901120802847),(721,4464377807356140298265),(723,51683221266458),(746,77378373727308368559005856),(751,1135035764394688614),(758,9408884439712907468966),(766,3800470672084522426409),(769,13423149161),(776,20106804771206525170265416809765388316),(780,869295345141883030),(781,90069069184355891866329122),(782,76170960549716628196835402),(804,16913375466),(805,130857655681133),(818,128658296529007),(819,1751970081485447198),(823,38085258972482823352860702),(830,9408915964910835785879),(831,17047568495),(832,4685864843627626643481),(835,475425196851623680152498266170),(837,27223746353212977211244390040472902512457197994018),(852,1058473471284469929),(855,1044962121841500314),(856,72241877939066984071413896),(857,963870936712568984),(867,9482765995450090348746),(880,1071984270166810819),(883,1148554809949610209),(884,77078171594419895430201519),(893,213859441066002),(894,414379549733068825),(895,216058464321554),(896,22971951976621062603735068),(897,218257487577106),(898,220456510832658),(899,220457182003228),(900,224855362748446),(903,3252489),(904,27203708975719462916685852),(905,216059135492124),(906,217708402933788),(907,220457316237342),(908,222656205258780),(909,968384434159239314),(910,213860246470686),(911,117656267776091),(912,217708537167902),(913,3186967),(914,3186983),(915,8523571279),(917,3252501),(918,20106804766253858318759184738287861788),(919,3186987),(921,3252503),(922,409875950105894985),(923,3350807),(924,3186971),(925,3219739),(930,8523333679),(931,3318049),(933,3219749),(934,3252517),(936,3187007),(938,3252519),(940,3219755),(941,3219787),(944,38084041293694983679098910),(945,1135024762164027481),(948,3219773),(949,174277693636636),(950,213310087823369),(951,9445746381770938777757),(952,130857655943341),(954,105565331071033),(955,10441334570166161858626),(957,3187015),(959,3252551),(960,3318087),(962,3187019),(963,1121523314097250473),(965,1135037963753324746),(970,8523702334),(971,58337459986447837324140680),(972,3187039),(973,69825901322319),(974,36573806514022312900485161),(975,83569393803297),(976,9150657044279408787622),(977,1071985915810136232),(979,4575283480918569091100),(980,8634062628077182599319),(981,252231819259592726),(982,123155503849561),(983,15704498285),(984,16643858473),(1001,819747501359702073),(1010,8523309103),(1015,864790092890742843),(1017,7896017203848115044411),(1021,1153058407294771353),(1024,1144042960293060660),(1031,8486367065098930667583),(1044,75263934175139728844816520),(1051,58830852251686),(1053,3578961118364252413977),(1058,126457259958377),(1059,8634085150473768132680),(1068,5719862355572906663225815044677650),(1071,123159933067357),(1073,1135033564565127261),(1078,7933005282434807480466),(1080,136354475475033),(1095,136354475982937),(1096,123159664599129),(1097,16644882537),(1098,1117015867253129305),(1099,864791195288543289),(1100,215509513912350),(1101,2877989338365145890834),(1102,31132717844420014532444178),(1103,8523382158137434161310),(1104,127008090284233),(1105,68726725025845),(1106,69826370822199),(1107,106115422920858),(1108,9371999959316109574342),(1109,139104127639708),(1110,2804202360970796040210),(1111,4611978783193049743380),(1112,9187518980837935972488),(1113,2878034374362090684444),(1114,140203773485214),(1115,1148556460089409728),(1116,130857655820463),(1117,139101912670395),(1118,1139541013624758459),(1119,20106804758824102389174697979068039214),(1120,23576857711881583510011934),(1121,3800308533151081578537),(1122,3652869706144157327413),(1123,7121289985950198522009),(1124,17114194022),(1125,76169411023214437533728794),(1126,1053968771675185248),(1127,76776087713466078698078332),(1128,1121523314097201315),(1129,100063678767145),(1130,126456052408487),(1131,66526292525078),(1132,562982392772861988),(1133,77077323003654061770154144),(1134,463920795304517711),(1135,179775386009630),(1136,1040449724912836774),(1137,31435871780660690543067215),(1138,68725987041340),(1139,8523669566),(1140,139101912703165),(1141,129207314702490),(1142,106115154485398),(1143,69825498669118),(1144,68725651284027),(1145,8523538511),(1146,572005537026818127),(1147,139101174456474),(1148,8523472958),(1149,8523489359),(1150,572010484896227360),(1151,1071984270166909129),(1152,1008916275076628584),(1153,69825498636350),(1154,1071984270166646953),(1155,69825901346895),(1156,9408956493459460112559),(1157,436899747497435162),(1158,436900846807621664),(1159,562984042241630234),(1160,7121289990348647768224),(1161,4058752127208774099017),(1162,8486466154185934880866),(1163,544994385696841801),(1164,100064081723457),(1165,572010484829003831),(1166,130857454854183),(1167,69826370871351),(1168,572010484828954679),(1169,8523287544602980450359),(1170,972895730905194646),(1171,70124486727690471777525896),(1172,1148549312122568862),(1173,8781695141206379839646),(1174,68010047216050380687458440),(1175,9445602263833278406807),(1176,26599061508380724706877460),(1177,3246879187690749870088),(1178,968387181864665239),(1179,1139534415279956125),(1180,106115154387110),(1181,1663173),(1182,684580132467679282),(1183,68725651284021),(1184,831928955697170102816384548912),(1185,574473699433001613256558190728),(1186,213310356422684),(1187,127005875314838),(1188,544971292999589924),(1189,265743167897444377),(1190,817073675336435017756311044138),(1191,29319329160039565072105505),(1192,27808540820404402531958818),(1193,3837386691973973729321),(1194,9445854489604955381913),(1195,572015983528304678),(1196,495455339618771017),(1197,292766415130648598),(1198,139653413601367),(1199,105561505374267),(1200,1053962723153600659),(1201,76169410942118856976334952),(1202,13422764137),(1203,50583441170452),(1204,8523702366),(1205,53332421566544),(1206,50583441170500),(1207,495455339618508841),(1208,8080570227825497587858),(1209,3837215532096443170824),(1210,31435871632024308505976840),(1211,12684599388),(1212,252231819058339862),(1213,544986137950068761),(1214,1765463286167887918),(1215,436900847076171849),(1216,53332622934089),(1217,4058752127208773836841),(1218,252230719546621977),(1219,544988887534764105),(1220,58830852251718),(1221,9150634517484105425064),(1222,8634062628077182378131),(1223,68725651234869),(1224,752161617890566242),(1225,8389484636),(1226,17114833089),(1227,544992185599729686),(1229,36574064790957343910649911),(1230,8523669598),(1231,69826370871355),(1232,15905824860),(1233,8523364143188296319128),(1234,16913350877),(1235,140754603040999),(1236,486445939729899561),(1237,534854781291855223646099546248),(1238,270248416993779748),(1239,100065961246871),(1240,102266796671027),(1242,292766415130648614),(1243,105565599539261),(1244,101167351980185),(1245,53332488675396),(1246,4381532844222882775892002931400840),(1247,69824827342879),(1248,69824827285535),(1249,563003286044213277),(1250,4464575988282216226838),(1251,127005875265686),(1252,17114603713),(1253,864791192536989755),(1254,571990141984759834),(1255,127006546518185),(1256,127005942538409),(1257,167680758104094),(1258,117659958665270),(1259,1058459725174702275),(1260,123156108107928),(1261,67706967188409582498308248),(1262,129205234262179),(1263,69826371133531),(1264,7121289990348513550496),(1265,8302025743848334500000),(1266,495453140528062499),(1267,68726725288027),(1268,103366643736739),(1269,60755311598650549368701076),(1270,106115154305177),(1271,12080865429),(1272,129205234262191),(1273,33249297322488394097770543),(1274,8389484604),(1275,423388398658183238),(1276,572007186361409606),(1277,873801694353571999),(1278,963883583579685063),(1279,396361851749179417),(1280,69825498431519),(1281,69825498374175),(1282,499930348655099951),(1283,14832083052),(1284,9335119983616437264545),(1285,129205234262189),(1286,1058458075168858268),(1287,1153027619828244635),(1288,120409141239967),(1289,7121289988698977624212),(1290,65289410679062857581273236),(1291,123709488177350),(1292,391847256133115929),(1293,1135030265761849430),(1294,77378373745326615895974041),(1295,65289410719595254227607702),(1296,140203437899935),(1297,100617461899414),(1298,27203266064684668397215762),(1299,69825297080375),(1300,131403384914083),(1301,59380809392202),(1302,1053944579600932958),(1303,1144019870682701883),(1304,9371954915616207380573),(1305,4464440855001540362265),(1306,3579033167161190498332),(1307,29319439705384472763662361),(1308,130857655820451),(1309,279255616248537126),(1310,1144037465285902431),(1311,105565599555647),(1312,102266125508775),(1313,26374463522),(1314,1906771832616264286537480967405586),(1315,17114652879),(1316,58156280636913332401834134333645111318),(1317,22971951954095916701679640),(1318,153387106943006),(1319,118761685704863),(1320,986399381552087186),(1321,53881573171253),(1322,2804229396314603143186),(1323,15034138713),(1324,119861129519199),(1325,562982392772861977),(1326,38386272807148185243189276),(1327,571989592027619350),(1328,292768064599400489),(1329,123159665246297),(1330,181974275031068),(1331,70730425489581234461687912),(1332,123709890977964),(1333,2679109),(1334,292763116193030185),(1335,4612122910476156125214),(1336,118209849516185),(1337,544971293200973865),(1338,37782916792067182656290881),(1339,58829979541554),(1340,118761685704857),(1341,97314161885264),(1342,69825297129531),(1343,436899746893176857),(1344,1751954135546552354),(1345,1015928),(1346,53332421287961),(1347,117570913942362951726284822),(1348,69825901060151),(1349,4611978783192714027033),(1350,216060545179692),(1351,69826169495607),(1352,544996033420599337),(1353,31434764786843090300485657),(1354,2804103279580172009500),(1355,292764765661839389),(1356,1076480721894891706),(1357,51682952798230),(1358,2454426603986959475601243090862111),(1359,1053947874444697664),(1360,15704514671),(1361,13422567505),(1363,572010485164736591),(1364,47833319645209),(1365,50583440891923),(1366,18444782921879008325203193786251018258),(1367,2454411745985482529617804351750172),(1368,139644487000086),(1369,1071983719337238694),(1370,45084607799346),(1371,373834506958184477),(1372,31133049908326391303356434),(1373,581901339816310369342056890527),(1374,68725986779189),(1375,982955524685294185523242745897),(1376,17114800321),(1377,69825901289551),(1378,499947942988890191),(1379,123153691402293),(1380,614087780394927324580592025752),(1381,51682885427225),(1382,1751936541212745749),(1383,423386749323141139),(1384,172884213550882510722986643721084022784024),(1385,423386749323091987),(1386,5638809479717638263097731842293784),(1387,572016533284118576),(1388,3246910714537811582984),(1389,23576414872910430543773720),(1390,981853444753547317),(1391,1062978720179380399),(1392,314474552489441286234153902108),(1393,986394981894971547),(1394,571987942693027887),(1395,562984042241605677),(1396,1040442578087477443),(1397,1121523865665151129),(1398,544964694721716244),(1399,123709488029849),(1400,292768064599400474),(1401,130857454583910),(1402,3579087227949039321118),(1403,616562149537548458132774264968),(1404,68726724976693),(1405,5571313057815496654856),(1406,436900846807654432),(1407,21103462059577629620796900757192540184),(1408,6693457640906494178224127781388314),(1409,436900846807654469),(1410,131407411994782),(1411,495454789862793289),(1412,38386604771976469790736409),(1413,436900846740512797),(1414,436900847076180045),(1415,1040449724778561682),(1416,1053954476615459010),(1417,136904701567177),(1418,12027736557651680100423),(1419,436899747497435209),(1420,51682952798278),(1421,15436079215),(1422,270245118056144921),(1423,563010433540530217),(1424,423386749323485251),(1425,562984042241630250),(1426,10256777031044749778965),(1427,50583642505284),(1428,495453140125589573),(1429,7121289990348513566880),(1430,495453140527947811),(1431,118210990366873),(1432,968380584794800279),(1433,8389140525),(1434,8389091373),(1435,563007133395034153),(1436,68725651234845),(1437,68725986779165),(1438,8389402701),(1440,8781708618463646974000),(1441,33249297426092078463115334),(1442,8523620431),(1443,272378244293176370685601652799),(1444,127008694264009),(1445,118210990121110),(1446,48384350593053),(1447,3247018805878751428637),(1448,48384350756941),(1449,66526628208660),(1450,50583642505236),(1451,544968543817842713),(1452,69825498406943),(1453,131403519197352),(1454,106115422920874),(1455,139101174456490),(1456,1076489518256185503),(1458,8389492813),(1459,562985691710423085),(1460,571987942693027871),(1462,4464607518428148195369),(1463,38386936952997878155296798),(1464,1121527164602540201),(1465,572007186294120503),(1466,129205167055002),(1467,8707921675158453280930),(1468,4058752127208774164559),(1469,3578961118364319547421),(1470,3578961118364051087389),(1471,29138803146771),(1472,2398355983549021437997),(1473,4058752123908561313833),(1474,68725584363540),(1475,8389353532),(1476,218257487749171),(1477,292766964886396967),(1478,270246767524896803),(1479,100059920719931),(1480,118210453495961),(1481,17114685647),(1482,218259971137554),(1483,436899197540294678),(1484,69825095983166),(1485,38388006810105460424171564),(1486,101167352111273),(1487,572007186361409558),(1488,69826169856062),(1489,628949711434202874278720241824),(1490,118209782268063),(1491,68725584175133),(1492,562982392571445274),(1493,69826169757783),(1494,117658147291287),(1495,118209849516191),(1496,396364601467985942),(1497,4685909894469522219088),(1498,572017631654584351),(1499,69826371084375),(1501,2878034384807786692636),(1502,436900846807556125),(1503,69825498636365),(1504,571992890495377446),(1505,1040442028197167250),(1506,623979815102181679475158564902),(1507,1044962120633442470),(1509,10201538649),(1510,119857573224594),(1511,139653682036950),(1512,309508586679025420711510655004),(1513,213313645150267),(1514,17114685615),(1515,12215287859),(1516,112162871140533),(1517,1121525515335098537),(1518,107212853936277),(1520,58337607600932823848231072),(1521,58830784749609),(1522,23576045938032805247467550),(1523,6936818044912346136743),(1524,8389484641),(1525,8389492833),(1526,14499483151245609754652),(1527,105561236906037),(1528,414379549733068829),(1529,64684615655758985739829280),(1530,129207382008003),(1531,59380608000079),(1532,68726725025851),(1533,38084705520614419095470110),(1534,8523276335),(1535,7971180115853223924597306828242972),(1536,71939756799786716026855506),(1537,563010433540694061),(1538,562998337436491849),(1539,562985691307679776),(1540,68725651382341),(1541,8389140509),(1542,4685896381471549702175),(1543,17114833121),(1544,126457461932231),(1545,572010485097439287),(1546,490945691603542048),(1547,69825498636358),(1548,105565196853305),(1549,101167352062115),(1550,1071986469458370723),(1551,140204713033921),(1552,544988887333396502),(1553,3837197517698202148902),(1554,54432000311316),(1555,69826169806935),(1556,68725987008580),(1557,571989592027619366),(1558,131405465313438),(1559,70125113998057619821199513),(1561,17114800353),(1562,8560262138234951712904),(1563,574473699433001612156710961288),(1564,118761685901513),(1565,9445854468161995538585),(1566,6577381426),(1567,118761685508249),(1568,138553499279557),(1569,15034097867),(1570,1135030266232447132),(1571,138553499279569),(1573,105561505628213),(1574,105565196886108),(1575,1053962723153952922),(1576,102265051635863),(1577,8080547703229284343963),(1578,130307833028780),(1579,138550948823132),(1580,2039860),(1582,986406526565646483),(1583,70126220762172394527023240),(1584,106115154436265),(1586,873787398823288983),(1588,968380583385489559),(1589,120410080755863),(1590,139653682085999),(1591,8389492827),(1592,17114652847),(1593,118209782268051),(1594,1121527164602491046),(1595,8633941017688204460089),(1596,8707921669112951423148),(1597,17114194091),(1598,140200350539951),(1599,8486488680986473726138),(1600,986406529451737274),(1601,139649251500085),(1602,7933005284084074922130),(1603,1139541563380416668),(1604,1067454278904684692),(1605,9445746394416530653344),(1606,31132533394994226776055830),(1607,118209782292633),(1608,103915929772194),(1610,32946032777861764011687964),(1611,126455112474729),(1612,112163139592379),(1613,139103993028781),(1614,465521072037501322492722258073),(1615,100617462079657),(1616,12175729348854992699467),(1617,127005875413161),(1618,8818584116956870533279),(1619,161083554103324),(1620,140203236450487),(1621,8781690628808310538386),(1622,109961364316249),(1623,824251651682721945),(1624,9371954901326583201944),(1625,968380035039019161),(1627,968387181260513431),(1628,1040450275608215705),(1629,6936804533563641110676),(1630,118210788843667),(1631,17114685671),(1632,436897547869921309),(1633,544988887333396550),(1634,941365035351441603),(1635,8560212598639050645640),(1636,1765453939111059511),(1637,117659959255191),(1639,71335294313368899676373162),(1640,32946106618881253572853788),(1641,32946217245302501107204124),(1642,64683730027401910205997096),(1643,15033409629),(1644,123159664648299),(1646,123159664648287),(1647,15705358435),(1648,1035951073959862334),(1649,9372081019710214209631),(1650,128658296528958),(1651,5608247083309847765045),(1652,117660227100730),(1653,76171477274750966801170556),(1654,495454789863006246),(1655,102265185853589),(1656,1144053408606929064),(1658,16913350765),(1659,12886278193),(1660,71335294173754012357468323),(1661,105565196886077),(1662,15033376857),(1663,15704498236),(1664,15705309309),(1665,16913350880),(1666,130304208838818),(1667,986394983572717723),(1668,16912228445),(1669,963870937316663451),(1670,100067638714425),(1671,106663500767381),(1672,9371765743541136859193),(1673,100065759666233),(1674,1058466873409388702),(1675,76775977100566077822804142),(1676,105565599555694),(1677,139650863153255),(1678,14027415752),(1679,138554169598044),(1680,66526628208708),(1682,16913350716),(1683,105565599539292),(1685,8265105217605241397306),(1686,138553163473043),(1687,4464575970687882510377),(1688,1053968769528168556),(1689,71335294173757310892351652),(1690,76170222661939284124074046),(1691,7969961822626277187736),(1692,1062978718233223341),(1694,105565600006207),(1695,120410282213573),(1696,17046560871),(1697,628949710548615039703758078076),(1698,102263104725047),(1699,9297996782744386895935),(1700,8781713157804248031390),(1701,1148547112294113455),(1702,7084387493899240202298),(1703,138554371711148),(1704,864793395117137981),(1706,7896134305687583047835),(1707,788223404620939427),(1708,1035930181091450974),(1709,102263104979009),(1710,102266796236910),(1711,139650460467310),(1712,139654017269942),(1713,9372008968164564648138),(1714,128658296528990),(1715,1144052852139614311),(1716,864783494814728296),(1717,48384015106077),(1719,1008923972664533078),(1720,8670897547437199876254),(1722,990912328102043799),(1724,58035302102285563032125462),(1725,1135030263882686522),(1726,106663500800151),(1727,8633913994994082898026),(1728,563010433742340144),(1729,3431387164674863005725),(1730,128658296160306),(1731,7896071221202771279936),(1732,1135030265761734742),(1733,127005942538415),(1734,98967321829435),(1735,102266662355071),(1736,495455339551399977),(1737,139650460467303),(1738,8707921675710759395486),(1739,105565331120191),(1741,129205166956698),(1742,128655746826365),(1744,8302025743848535761049),(1745,6715371508047794724962),(1746,103366643802285),(1747,15033409596),(1748,13422764121),(1749,103366643818669),(1750,8670956121172873871555),(1751,105565331120222),(1752,12684599404),(1753,579423645315816843693966163990),(1755,56631157776457),(1756,17046552670),(1757,13423018073),(1758,9445602263834016809135),(1759,1053965466496483421),(1760,1008906380478488630),(1761,918840439406411930),(1762,1135017065582436433),(1763,495455339820146730),(1764,1157548814125162694),(1765,1148541614870421702),(1766,1135030264822210632),(1767,1765472083737165854),(1769,5152356036068989946091276221153440),(1770,130305081434285),(1771,8744815148463807750298),(1773,255045571884759093871313739806),(1774,495453140528324675),(1775,873798943896707223),(1776,213313645158444),(1777,756688308402659385),(1778,68725383028765),(1779,31435871780648044347195439),(1780,1139539913039372460),(1781,8670888555082895777973),(1782,314474552489445781036144640044),(1783,8486493186235435770056),(1786,117657945489463),(1787,1058459174680486046),(1789,103366643818671),(1790,3579091739248066830367),(1791,3579082729849721724959),(1793,968380585466060969),(1794,544988887064682525),(1795,97927050140908871645438018),(1796,17282053276052907027422538470189662226),(1797,8523364145387386757278),(1799,2072628),(1800,864774695365812274),(1801,9445854480807251943593),(1802,574473698252265855907775398024),(1803,309514329482501462322420400151),(1805,1058448727709048926),(1806,138554371735773),(1808,9298217479472395280543),(1809,9408974513905283481787),(1810,1148556459216953531),(1811,9408974513905283326126),(1812,495455339618508847),(1813,3579091737048506703903),(1815,2231322577249184265775341052870684),(1816,292764765796032544),(1823,9187464955236808442038),(1824,70125962651884296712274056),(1825,70124486763723117825433736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x50c09e86111b21 0x20ac6aa8bf30fb2 0x8ec01b803b10ae 0x1fe416a87c48c23) (w 0x21ac30880911062 0xaf419782bf00e6 0x96418c832d056e 0x1ba436f8651185a)) (q (w 0xec1b089951192 0xc666a5806d006e 0x215a1b0c5710e01 0x373468f46119436) (w 0xf9c2578c8510fa 0x337c67a85db0d1e 0x34b463886e98be6 0x184436f80370ca2))) (q (q (w 0xc640368d4b1192 0x96437c83a910d6 0xec36f86db185a 0x1ea218cc319006e) (w 0x10bc27884f507fa 0x1ac416443a989fa 0x258404d80b90176 0x26241f384fb09e2)) (q (w 0x207c04a803710ee 0x1b7c36d86e50076 0x2ee00589708173 0x242463888930171) (w 0x1a8c3fe40b98632 0x104429687c91076 0x1cc27d84f50176 0x20441408375055a)))) (q (q (q (w 0x21bc411883518ee 0x1b9401b803b0172 0xc644848c710db6 0x1fdc54685b28173) (w 0x1244349826b1292 0x1d7c0bd83f70912 0x1d5c392874b0f02 0x18f40f981a50ea6)) (q (w 0x327c2158a2b0c46 0x105c21b801b038a 0x1ea404883bb0a76 0xf9c27d84f100e6) (w 0x172c2f985dd0bb6 0x254036823b10ee 0xea463886db0dca 0x310c21f86510542))) (q (q (w 0x30b46398a51079e 0xc6448480b90dbe 0x2b2200dc03b006e 0x2446d9853b193e) (w 0xf9c27d84f100e6 0x1b7c3288cdf0bb6 0x6c44085f31102 0xea463886db0dca)) (q (w 0x31cc52883cf1886 0x242405c86df185a 0x2f5401d80370632 0x20945f488228037) (w 0xd041b04095903a 0x27d44c98d8117c6 0x21cc405886f166a 0x25841f384fa8173))))) (q (q (q (q (w 0x2e466f86e90bb6 0xec01b88770be6 0x31c445b8399012a 0xc6430886df0ca2) (w 0x25611d801b00da 0xec3d481b7001d 0x2b2464f861c8173 0x337c67a88931202)) (q (w 0x10fc1e780b912e2 0x2546598c7314a2 0x1b7c45b8651185a 0x184401b8c71188e) (w 0xec18c806d0036 0x21b200dc87b17aa 0x31c40d5406d8016 0x259443d401b8036))) (q (q (w 0x6c2878928812b 0x1ec43ef40b98dbe 0x6de361854a8177 0x8a20f9c3db1165) (w 0xdd440f42c9835e 0x174451283208633 0x30f403e81f1033a 0xa0415682ab016e)) (q (w 0x21ac69e84bf169e 0x14f4429881f101a 0x203205bc5d7111e 0x21e441880b7059a) (w 0x164458c40b78172 0x2de05b887a833b 0xe9c32881430e59 0x18041bb830f0dbe)))) (q (q (q (w 0x1f45d8430f84d2 0x1a421b0c71d0df6 0x2ec21d4c63d04ca 0x1bfc39087310102) (w 0x17442e9805b0e06 0xcc417e8a530526 0xddc25f87f904f6 0x174445f42fd90a6)) (q (w 0x12a451a8c3d177a 0x2a441d48b83061e 0x2ec42983770fbe 0xa8443582fd1946) (w 0x32ba17ec6df0ca2 0xbf443c430f836a 0xc3c3ef42fd823a 0x9ec1988a611c22))) (q (q (w 0x234511430f9c1e 0x207c17e830e86ef 0x223c00d8a47007a 0x383a05bc0b70172) (w 0x21ec41880b705ae 0x1a0c36f40b7932a 0xbf613c8c3c8173 0x1a443478b511775)) (q (w 0xeee00d80b8861f 0x26240d188bf0595 0x203432988371bba 0x12144358877122e) (w 0x2dc44788310776 0x1a42165c0b71126 0x214a1ddc2670c7a 0xfd40ce42cb8596)))))) (q (q (q (q (q (w 0xb2e1658878833b 0x36670280d916fd 0x152a165c2cb10f5 0x3621e7cdff0aaa) (w 0x18ec70489450e72 0xeec6ee8e05061e 0xf3c3fc85f30b96 0x20dc0c882bd00e6)) (q (w 0x121424f830d0a7a 0x21dc32885f30d06 0x6c36f86a310d6 0x21e444780b70596) (w 0x69206cc8531062 0x7c4189831714e6 0x1c3a9878d129a 0x20dc6ee81a58dfe))) (q (q (w 0x172c34e8289050e 0x21bc466882f097e 0x6920f8c5f3103a 0x207c34e8289050e) (w 0x172c32988371bba 0xa8424285f3097e 0x6c05c88790a7a 0xb2c05b80d910ee)) (q (w 0x35ac2b38944834b 0x253470381ef1b0e 0x1c37d87890ef2 0x1a7414482870e06) (w 0x172c32989171bba 0x12fc0d28835102e 0x17cc05c848503e2 0x223c00d853d10ee)))) (q (q (q (w 0x2dc06c82cb0542 0x2de4ca887b10a6 0xb7c3ef40b990fa 0x35c18f40d99062) (w 0xd8403e8978834b 0x7be38a89450e06 0x2de05c80b7084d 0x177a05ccbd70d39)) (q (w 0x7c666f88930bba 0xa2644385f319d9 0x1b7c33b8b610079 0xf2165c0b70036) (w 0x35c0af43138036 0x1f438281ef0e7e 0x2c620afc281055a 0x137c0d185d90046))) (q (q (w 0xb340ce83191476 0x8e43b886b103e 0xb2c05b8cbf1126 0x307c418853d111e) (w 0x8c4184317901a 0x223c165853d101a 0x2dc18b86711126 0x22ac3194023932a)) (q (w 0x2fd218bc0df18a6 0xc5c2a943198d86 0xb41798276862f 0x37c70881750572) (w 0x9ec1988949026a 0x1b0c36287f90a9a 0x265441886db0d46 0xc5c227862b0c4a))))) (q (q (q (q (w 0x1b6c18c8313103e 0x6c01182cb0dbe 0x1b62011c853016e 0x8c33b84550d8e) (w 0x5c40df4023816e 0x9de65f80b6837f 0xaca189c02310f9 0x33240d18ddd1c2e)) (q (w 0x203402e819f0502 0xcfc23587131132 0x1afc59d811d0d76 0xc4c01e85691852) (w 0x21dc435819d103e 0x6c165888f1126 0x22da02ec85304ee 0x1cc4cb419d8046))) (q (q (w 0x1de43fc83dd11da 0x1aec19f846b004a 0x30a459d898f0d7e 0x207c435887d0ad2) (w 0x214c44988771bba 0x32fc0ce86df0ca2 0x8c16580b700ba 0x2cd46f08bd28047)) (q (w 0x2dc5c9802280bb 0x34627402390f6 0x6c01e80eb0432 0x37a43238362816f) (w 0x4d4361854c833b 0x1b6c01e840b09f6 0x6c01186df0d06 0x1fe45c78af08433)))) (q (q (q (w 0x3343518831103e 0x1b9405b8219189e 0x31cc58740b78db6 0x19f465284fb138e) (w 0xf436f8683016e 0x371205bc01b0046 0x21ac533868f17d2 0x153210cccf5012a)) (q (w 0x101427d8135134a 0x2dc36f86510432 0x1a0c011801b007a 0x32fc05bc01b0dbe) (w 0xf43618aba84ef 0x2dc01186db0036 0x34f467342b384ee 0x207c1f487f91062))) (q (q (w 0x23c5a542cb9362 0xc4c35182ca8627 0x6c0ce803d0566 0x67605b8023132a) (w 0xaf40c885e110ed 0x67404c84fb07ce 0x9dc00d803d1126 0x67601186df0ca2)) (q (w 0x353c63c42b3916e 0x13ec55d84110862 0xb2e710808f0626 0x135218bc53b18fd) (w 0x335c3e2805d159a 0x207c34b85cd0b9e 0xc6643b85db10fa 0x46408b8a1318ad))))))) (q (q (q (q (q (q (w 0x4d42a685550b0e 0x13ec564800f089e 0xc641f38cbd1902 0x1b7c3288893188e) (w 0xacc16583171b5a 0x6c01e8e2104ee 0x8c05b819d1882 0x8c01e82cb0f5a)) (q (w 0x9dc0ce80b70036 0x4662968c38816f 0x6da0ceca990dbd 0x2dc36f86db093e) (w 0x2dc25086de836f 0x1944642821884ef 0x8c13b86df1a5a 0x2e4c0db80b70072))) (q (q (w 0x64449c4219816e 0x1b7c3288ac903e2 0x2442c3853b08fa 0x154c27d84f101ca) (w 0x128424d86f90a96 0x1b7c36d8a47093e 0x8c00d82191c4e 0x232a00dc1b7016e)) (q (w 0x67405b416782ce 0x6e43d801b0046 0x2be443e40238d3e 0x33d4011801b18b2) (w 0x6c0768023103e 0x2de4f780c48047 0x6c0d58cbf0045 0x8e19187ec8037)))) (q (q (q (w 0x21f20cec50310a5 0x2a720dbc01b0dc6 0x17342e781ef0062 0x7be25f8503187a) (w 0x34920f8c9b713e9 0x1b7c12c8325065e 0x1bac151801b0dc6 0x372210cc01b0dc6)) (q (w 0x9de00d854d093a 0xaaa10cc2190db5 0x372c2a542b3923a 0xb2e36f849f0942) (w 0x284218bc1b70db5 0xf443c89f5065e 0x26a218cc3170432 0x291c18c431f94ea))) (q (q (w 0xd8635b8d1e8647 0x194419281ed0795 0xd2c4c985710dbe 0x14f459986bd065e) (w 0xc5c31c8319090a 0x4b609685a883db 0x15c4221821514c9 0x27d45158dc70ae6)) (q (w 0x194c2ed83f31326 0x20cc31c85cb0be6 0x6c375853d03da 0xc5c1918319090a) (w 0xfcc15341ed90a6 0x1c540f78b890d32 0x7be6058503097e 0x265a153c63f16c9))))) (q (q (q (q (w 0x21e2096cdb7025a 0xddc40141ed83da 0xc6601e87ed0f72 0x7c600d86eb03e1) (w 0xc8e3eb82e30f75 0x21e418b81ed03e1 0xf4165801a83db 0x7b410c827701d6)) (q (w 0x7c635b82a283db 0xc5c0f6801b0dd6 0xa9c0f741ed8db6 0x21ea0f7c5f3059a) (w 0x2ccc0f741ed83da 0x86665f81ec83df 0x57c235846d1a41 0x2fec5628bf71bba))) (q (q (w 0x1fc03e8ab91632 0x2f1415681a30342 0xdd41668281169e 0x20e441285f3097e) (w 0x204c441885b0ec6 0x2b3c0688a4882bf 0x173c37d81f7024a 0x1cbc39c869d0b9a)) (q (w 0x5940af40d18f32 0x10420afc5ab0d9a 0x13ec29285bb17ea 0x20920d0c01b09ea) (w 0x1cc0b282cd12b6 0x388c29e815f0342 0x20c400d86eb0dc6 0x23c20fbc01b0dd6)))) (q (q (q (w 0x9de09a854d0aaa 0x18dc2a68d491af9 0x19e44788bf90aaa 0x20144018277007a) (w 0x31ac22b81f71026 0x388c29e815f0342 0x86400d86eb0dc6 0x4b44a0415f83da)) (q (w 0x1e441cb803304c6 0x251438987510f32 0x17cc60182a71816 0x194433c803d023a) (w 0xc62019c6cd0dbe 0x1de03b803f115e 0x1dc5d885a91535 0x25142e787990df6))) (q (q (w 0x47436682a70d3a 0x300c5a78503007a 0x1de2f985031bba 0x4b616b82e10631) (w 0x1c4c5dd87911281 0x1a6415388e31226 0x300c0968b4f00ee 0xcc08e86df0ca2)) (q (w 0x208401e85030be6 0x16ac412881919d2 0xce5ea8cbf0542 0x17203bccbf10ed) (w 0x2cd425f850301a2 0x1b3429e8c0b10a6 0xcdc00d86170b56 0x1c741bc868a81a3)))))) (q (q (q (q (q (w 0x1c644a287550eba 0x379c28188e30e2a 0xa9c60588530be6 0xa8430b8bf9166a) (w 0x264415b412d866e 0x4b415f86df0ca2 0x34434c869b050e 0xcc0db80770be6)) (q (w 0x57c3718e250a7a 0x682019c01b03da 0x1de5ea8cbf126a 0x6c37580331061) (w 0x2e4c0f6815f00ee 0xce43d86db03da 0x1de076869f0545 0x6c01981ab0dce))) (q (q (w 0x6c56080328037 0x13d2019c87f0037 0x22c65540d1996e 0x10c08188ac825b) (w 0x68624d85c682bf 0x6de043814d13d5 0x27a0f6c85f10f9 0x79a0fbc4150016)) (q (w 0x3c04f8181035a 0xec01b81f68433 0x32ec01641f78386 0x54c23b826386d2) (w 0x6450a843b0872 0x155c43342778602 0x2ac443542a390be 0x14cc03982cb90a6)))) (q (q (q (w 0x217c35f43178a5a 0x21cc5cb88668633 0xcbc1b5831910b6 0x14b429984fd00e6) (w 0x347a19bc3170036 0x162407e43639726 0x2034430886b10a6 0xd8c01e89ed10ee)) (q (w 0x9bc43e885f10f6 0x1b9400d8399075e 0x14b405a83370766 0xc5c18085370a66) (w 0x21c5e3800e81fb 0x24445f085ed007a 0xc0400c8c5f016a 0x214a18bc0fd0c16))) (q (q (w 0xcde430886b172e 0x6c18cc31910f9 0x14cc18b832f06d6 0xcbc1b58318862f) (w 0xc0400d8317053e 0xc6218bc0b10a66 0xd8e49d832f0aa2 0xf411481d11ba5)) (q (w 0x1a8c1b1829f1222 0x11f400781b700a2 0x2d4299853707be 0x182c180801918be) (w 0xd8e05880fd062e 0xdae20184b3086d 0xffc1bac1d10bd5 0xf4043800f075e))))) (q (q (q (q (w 0x317c05a829f1222 0x3f430583010032 0xffc66343978162 0x7a21e5c087001e) (w 0xdaa1e7c1b304de 0x3f4305801906c6 0xda43518dd286c7 0xdac1ba829e86d7)) (q (w 0xf4201836306d2 0x2c405a85330a6e 0x3f430583cf062e 0xda2058c0190602) (w 0x2c401c83970796 0x6407e860b18be 0x278401640b18602 0x10e423b80b586d2))) (q (q (w 0x28541ff806b0876 0x2c4043814d001e 0x182c180801918be 0x241447f809e810f) (w 0x9dc21d80690936 0xf3c043803d0806 0x2c418080190c16 0x343c1ef80b4810f)) (q (w 0x8642008c3481fb 0x340c08927007a 0x27c1378e42862f 0x10e41fd83fd007a) (w 0x2b418b8d0f01fa 0xc0400c806900d6 0x22c38d409f8162 0x7a40c081b103ee)))) (q (q (q (w 0xc0400c826f185e 0x3f60588277010e 0x7a41d686dd0595 0x86400480890386) (w 0xf420083fb0942 0x285413b815901fa 0x1cc1808019013e 0x3852044c0870162)) (q (w 0x23400c809f853a 0x2240a68a15010e 0x30da046c0b10602 0xe4047808d001a) (w 0x21c05880190112 0x130425f884e8113 0xc6207ec4d7011b 0xa8c26a41b1865e))) (q (q (w 0x70e447886b011a 0x7de43d88d710a5 0x6c025421987ce 0x56444783368097) (w 0x2c40398301142a 0x21c044860d0096 0x183402581c284ef 0x9dc02a80870112)) (q (w 0x1cc10c84348547 0x6405880890c1a 0xb2e25b80b48433 0x21ec429850301f9) (w 0xa8c165821907aa 0x15403580ad0d46 0x1834025830104ee 0xf2043c0870112)))))))) (q (q (q (q (q (q (q (w 0x2260c087971872 0x1ac05a83df1a1e 0x2c41808019142a 0x1e5a07ec087011e) (w 0x98c1ef800f0302 0x2b40a98c39007a 0x2c4180801901fa 0x3f6043808f0116)) (q (w 0x2d2044c089001d 0x2d6180806b015a 0x2d450a815304c5 0x10d466280b10602) (w 0x6407e808907fa 0x23c04580b10602 0x54c50a4087810e 0xf2044c30100d6))) (q (q (w 0x2182045c1810f2e 0x24b40e140b18982 0x6418080c700aa 0xa2c62c86a3010e) (w 0x6141388c2e816b 0x10ec259802d01fb 0x22400c860b0806 0xfec663802c8433)) (q (w 0x30bc0b6800f030a 0x12c034808903d2 0xc04063801b012e 0x8640438019125a) (w 0x111c69f843c82db 0x5b4138802d0966 0x2d400d80970096 0x640438089125a)))) (q (q (q (w 0x2d604389250432 0x250a0b6c71b09f1 0x25c025854b188a 0x186404f42198036) (w 0x22c00783ff007a 0x31c03480b5029a 0x21c50f80190602 0x70e30681c2813f)) (q (w 0xffc1e88219013e 0x154044892d001e 0x2d4045816d0d46 0x31c0348a1f029a) (w 0x22604380190602 0xf204fc1c31c81 0x64180860b079e 0x2d40438a1f029a))) (q (q (w 0x25c0258e408387 0x2240e1809f0036 0x1a8c05a808b02da 0x287c02a8069029a) (w 0xc0400c80c7125a 0xf7c007404b810e 0x1ac0a989ea8113 0x1352045c0870602)) (q (w 0x214c43584bf1a12 0x12c296853309fa 0x207c490887e812f 0x27e429886b101a) (w 0x21aa05ac25b0dbd 0x217c35d40c78b6a 0x29642da416d90fa 0x27ac09b886b10be))))) (q (q (q (q (w 0x14cc04384fd0a5a 0xc0404b80550096 0x6c4ae8852810f 0x12c299852d010e) (w 0x3f2043c6a310fa 0x2ba204bc0870c16 0x21c30585330666 0x317c007804b0032)) (q (w 0x21c18080190c16 0x182c62f80891786 0xb404383010032 0x340a044c08b012e) (w 0x100c35185e70ce6 0x6dc01e804b0a66 0xc041e7808900d2 0x12e00c80870c16))) (q (q (w 0x357a043c22f08b5 0x2fe441540898cfe 0x174c34e408b9032 0x210428d87c2812f) (w 0xef41fb40fd8a26 0xfac1f7889a836f 0x8660da88e08387 0x96e03d850b172d)) (q (w 0x1b4a13bc3811019 0x1782151c9cb1a9a 0xb2e0cd83ef0cba 0x216a18bc52709e9) (w 0x157c41c408b8116 0x20241c0882c8633 0xcde36986d10e3e 0x91e1238a2f1a99)))) (q (q (q (w 0xd8e27b801b0119 0x219a1b5c4bf10a1 0x20e4409888d1826 0xe5e518888c86eb) (w 0x218219ac33517d9 0xf2e43f83ad8036 0x162440a801b1011 0x123c22243cf8b26)) (q (w 0x1042a285a707ab 0x14c470943df8006 0x173c34e43e98dde 0xdd443943eb8e06) (w 0x13242e8869c86eb 0x9c1008c8687df 0x139c1e2844487eb 0xfee263859d148a))) (q (q (w 0x2ae437d876d0331 0x2cb44cd807b00fa 0xaac09585cd0bc2 0x17ec2ee8699055e) (w 0x1c820ccc19b059e 0xa0446e879d157e 0x66c51d83870712 0x1b3c6974387859e)) (q (w 0x1a6c34b85fb1306 0x19ac24885e08713 0x2c0c2694415920e 0x20545db8806884f) (w 0x10d628485b48857 0x10e6368824d0da9 0x1bfc52183bd09ad 0x289c2708a5e877b)))))) (q (q (q (q (q (w 0x10fe1758a708877 0x110e40c8281100d 0x26a2223c22504e5 0x23a41d9446588ca) (w 0x157c43444778dda 0x2064211884e8943 0x25fc42e44b390b6 0x28f44268875072e)) (q (w 0x13d4202853a872f 0x8a434244c989f6 0xec413781d10bd2 0x754463803c89bf) (w 0x2f40f041d58366 0xbe41d740bd875e 0x21ec46b84b283c3 0x28f436844b390fe))) (q (q (w 0x12cc414839709c3 0x35d427781350652 0x189c1f3803d00e6 0x30c06586510ce2) (w 0x7642f485eb0452 0x78413781db03a2 0xa7c6448d4f0096 0x1a8c086826308ea)) (q (w 0x32fc37840c385f2 0xf41378bdb0762 0x34540b641d185f2 0x353c31b81d10076) (w 0x56417c86a31912 0x5ca01dc0c3029a 0xa741e9800f035e 0x11fc312862700d2)))) (q (q (q (w 0x2182061c03b0096 0x7542f741d18abe 0x3a061c0c30bce 0x19cc2f781af13ae) (w 0x1a4025847f0186 0x2e1443040c38076 0x76627e81d590fa 0x74c0edcccb0192)) (q (w 0x29042a583af064e 0x1e2c31a87710902 0xec02a86a305f2 0x53465183d10816) (w 0x30c20481b3007a 0x152c0ed832683c3 0x77c01e820b029a 0x1dc424080bd04de))) (q (q (w 0x7842f4878b0c6a 0x3401d80550d46 0x102465183d10816 0x28f205ec2f90186) (w 0x11ec2a58db90b82 0x2fc138864f1a9e 0xf40f381e3029a 0x19c433a85e30bca)) (q (w 0x1a8c17c80bd0ca2 0x10241e8840b0076 0x2f601d829d0186 0x75427e8da11129) (w 0x8140ec8c3e817f 0x152c23d80bf081a 0x8ac314864f1a9e 0x1a840d7818102e6))))) (q (q (q (q (w 0x1a406180bd001e 0x1a8c025803b00aa 0x1f2c28d88488077 0x1a62828405195a) (w 0x13c205ec2350311 0x1a6282806909fa 0x17a205fc40b09e1 0x1332061c1b91452)) (q (w 0x289c40e41738b9a 0xe3436941b99016 0x82419541d98cda 0x77e2cc8a6e83b7) (w 0x1f0a0f0c58d10d5 0x78e3fb88510486 0x16cc06a84870eed 0x196c5db41e79bfe))) (q (q (w 0x8ae4c088428417 0xae211ac55710d1 0x1bb4365429d85da 0x16d451b85b2872f) (w 0x56429985c888ff 0x12ce6fd8272890f 0x13be1d784cd9b56 0x214a049c093001d)) (q (w 0x1f6a27bc86b1206 0x26e401e44f98982 0x1a1401c89a28a17 0x144e0d788e08a1f) (w 0x1ffc439817f1049 0x5fe41c87cd1026 0x2b5a07ec0fd03f9 0x29fc3e241fd8c82)))) (q (q (q (w 0x14de331821c8a37 0x1a1411c80370825 0x102c2f34239893e 0x8e43708086893f) (w 0x28b435e8ce2810f 0x21a11cc87f19ea 0x32c2043c01b0896 0x112e00e81e90606)) (q (w 0x21fc2a8c2470da5 0x2741f489c70b23 0xb2400d811504ba 0x3c0d785e90ca2) (w 0x7a212ec1ab0c12 0x13d400e809b05ea 0x182412e852711c2 0x9760d5800f035e))) (q (q (w 0x95435081150895 0xb240d785e90d0a 0xbd600d81ab0c12 0x20c46a187ef0045) (w 0x276462740239362 0xcbc0118303075e 0x101404e89c70472 0x95401b825d05ea)) (q (w 0x6bc46885e90d0a 0x6c08a800f0592 0x6ac34f86a10c12 0x27600d8bce8047) (w 0x1e1c2f581b50a1d 0x343048b0f093e 0x9561f081aa8473 0x454342803914a1))))))) (q (q (q (q (q (q (w 0x6ac30480870036 0x7a418182a284bb 0x63c1ff801d10fe 0x194412e87870366) (w 0x8c12a81150c12 0x20020f4c01b0356 0x22c34386d315f2 0x45434f8303048e)) (q (w 0x1bbc26f408b8036 0x182464888a3153e 0x9c40c5425d9002 0x62c4518a9e8317) (w 0x74400825d03d6 0x179c1ff887f0116 0x274006825503d2 0x8c043801b0472))) (q (q (w 0x1a7c67a81ab0c12 0x62c1db425d8d42 0x9742a886ef02a2 0x1a7c67a86a10116) (w 0x21fc1e6889f010e 0x27412a86090bce 0x7a463a81b30472 0x6c08a80230356)) (q (w 0x351c1b787fe8047 0x1a7c01187cd1026 0x31d40c886a11362 0x6ac12a81e910fe) (w 0x137a011c01b022a 0x3a420740879922 0x18240c5854d045e 0x9c453483e90016)))) (q (q (q (w 0xc0c30486b50a4e 0x2c01c898c8117 0x71c1178e3e81d3 0x10da0c5c0e9007a) (w 0xf4201822903a6 0x14e46208c4701d2 0x1ad41f0808b0316 0x8c0d586090d3e)) (q (w 0x1b4a045c26f0606 0x10342f386511a8a 0x21fc40681ab022a 0x62c5e740e98036) (w 0x6ac304801b07c2 0x9bc04586ef0046 0x7404381ea8117 0xc0c30486ef07d2))) (q (q (w 0x31740ae83ae810f 0x32440c6802700e2 0x57618180090d42 0x5740f58b130039) (w 0xc0c0458087013a 0x1a840d586090036 0x207a011c0230012 0x21fc418867f133e)) (q (w 0x8e0118076810f 0x6ac3048aeb0139 0x102c3d440778046 0xf8427884f501d2) (w 0x6c08a80770a5e 0x1de01181ab0c12 0x1dc00d81150b21 0x30fa045c1ab07c2))))) (q (q (q (q (w 0x1944045409d8a5e 0x3a612381668117 0x6c43f824709ed 0x8c04e8077022a) (w 0x4d405b409d8036 0x53c35088a9093a 0x6c01c809d0a6a 0x8c18381ab0c12)) (q (w 0x33bc2de80c48073 0x8bc357854b18d6 0x1824183853512aa 0x1abc06680e8813b) (w 0x274350869f0036 0x8c03b8039007a 0x6c08a81ab0c12 0x18240458b71120a))) (q (q (w 0xf3c40340238356 0x281439040399016 0x1a6455f8ac500ef 0x32342fe807f0d2e) (w 0xdc2045c2cf0332 0xfe204ec5090872 0x51c24487410ef6 0x26ec21a85b31642)) (q (w 0x1b5a05bc5091632 0x2fd2074c391140a 0x3c1068bcd03ba 0x89415c8c1b00a2) (w 0x36f41d883b3088e 0x1465af88f706b6 0x1a6c08ac51509a9 0xf4339892a829f)))) (q (q (q (w 0x56429985c082bb 0x12fc28188f482cf 0x12fc28184e68317 0x13ec29284108367) (w 0x1f940ef41d389ea 0x5720eec99d0b2e 0x1545c241df8d52 0x21cc2c4885a83d3)) (q (w 0x31bc427422590ce 0x8e603f82c28453 0x13042ae846309a5 0x976260873484ab) (w 0x27fa164c5571bf9 0xc6441642f58a3a 0xdc62af87da86df 0x3c204dc0090135))) (q (q (w 0x2c07840098012 0x2e005806e81e3 0x3a033c067001d 0x145c0a0400f81c2) (w 0x38628f890c80df 0x9720a0c2811611 0x1a6455f425d8a32 0x106420d84d2879b)) (q (w 0x9fc02d8294879f 0x4ee2cc813a852b 0x103e2cc81230b69 0x198c208c3830da5) (w 0x106e1c289be8833 0x3482208c66d0821 0x135221bc5711812 0x111202fc57300be)))))) (q (q (q (q (q (w 0x15041ef80d50062 0x247a225c4c10a86 0xbbc1db449d8cb6 0x1a644c144df82b2) (w 0x38aa27bc5f71186 0xe1436a450f8b32 0x9e45b445178b42 0x19ac5bc42c7858e)) (q (w 0xc580451f920e 0x14e626383fb159e 0x3c22a8c40d09e1 0x222aecd7d026a) (w 0x229c2aec55d026a 0x16461af82e70572 0x21aa2d4c5a51819 0xa0c04b45bb8ab2))) (q (q (w 0x141e2838876812f 0x296a2dec40509f5 0x365c5cc42c5858a 0x177e6f788608bb3) (w 0x23c22f1c3851401 0x157c40445e58abe 0x17b632f8dce8bd7 0x16245cb80a30869)) (q (w 0x182c48240a38a42 0x17ee6b388828a43 0x17f643b865310f1 0x183615c8bad064d) (w 0x207a308cbd10d79 0x23c18b46199906 0x188e2af88648c3b 0x2ae07f81030155)))) (q (q (q (w 0x142a314c529149d 0x18a401e450b9b16 0x6f604882bd037a 0x1cfc38183bf0251) (w 0x1a72314c7070e2a 0x163c164462b850e 0x18ce1df84448593 0x16ca323c193055d)) (q (w 0x53a254c4a90b16 0xb3c3f4428d851a 0x377c15c4653902a 0xfe2005c0710016) (w 0x161232fc3dd14d6 0x2ad22c2c02b004e 0x58454a43c18782 0xb4e149829705a6))) (q (q (w 0x35c01782170d39 0x1d7439c85e509a2 0xb4c0208719128a 0x2c8c13d8ae7067a) (w 0x243c07d88a308da 0x2e1a07dc93f06f6 0x7b44c742d3867a 0x19f616988608bcb)) (q (w 0x24f207dc0fb1061 0xcf413d82bf060a 0x5d445887de8d07 0x11e458e801d101a) (w 0x1ad43e28531058a 0x1bbc19e827b15d6 0x5d43048d8c82eb 0x19f40d586830516))))) (q (q (q (q (w 0x35a07dcac701f6 0x3ec0194175805e 0x1adc61985e48067 0x2e1c43442c58066) (w 0xcc07d833d058a 0x88465381628067 0x6c56e886a81f7 0xcc43d41639392)) (q (w 0x11e637589a6858b 0xc745d482450425 0x2c8a122c33d04f6 0xbe01783790426) (w 0x1040178b8701ad 0x1d741b789f5048a 0x88438387190e7e 0x2fbc46c82930676))) (q (q (w 0x2be435f846d058a 0x1adc13d801b02c6 0x5d410b402f867a 0x6920b1cb23121e) (w 0x5d61c6838f042e 0x34444e88b951109 0x16c34e816302ea 0x1c5439f875d09a2)) (q (w 0x4143ef87070e32 0x26b414b82bf05b6 0x11b41a6827b0516 0xcf401786bf15f2) (w 0x35c0938162834b 0x9ec268805b0d3a 0xd3c19e86bf15f2 0x49e0b0885881af)))) (q (q (q (w 0xa4c16d817b0002 0x1cbc3a7824501ae 0xd3c02e87190e72 0x11b41a689f504f6) (w 0x69457c833d0d7e 0x914024812682c3 0x1d3c3ae869d02f6 0x1c1c38c80fb0e7e)) (q (w 0x11b41a689f504f6 0x12657c833d0d7e 0xc7207dc2d302c1 0x16c06b869d02ea) (w 0x15c024829709a2 0xcf435f8af904f6 0x1ce41a7888b05a6 0x3ec017805d0e5e))) (q (q (w 0x148c212402f8066 0x35e138802c8093 0x157207dc23f04d5 0xc0429f4127941e) (w 0x58e007802c82c3 0x5d62388d050c5d 0x23c35a83170de9 0xa8a0d2c69f0a5e)) (q (w 0x3132109c33701da 0x6940e3421783a2 0x204c5b9885a834b 0x91610b88671072) (w 0x3b440f80331505 0x1a8462c86a7048a 0xc1c43f81a50d3e 0xf8465f8bdb0c12))))))))) (q (q (q (q (q (q (q (q (w 0x5fc6a88da6834b 0x31341ba417f81da 0x1a7c350817f03da 0x9d20bfc3e1197e) (w 0x4cc0d78c8b0d5a 0x5fc293831718d2 0x1034589803d003a 0x6945ed86090816)) (q (w 0x1f3450c885a8267 0x207c12380331026 0x91c0768244848f 0x31640d2813310fe) (w 0x1a7c65f83e10d42 0x32fc109887e8267 0x4cc2f3865107c2 0x14bc0bf41a58c12))) (q (q (w 0x4cc0d284f10a4e 0x26bc4758c688267 0x146c435417f89f6 0x149c0bf81ed0162) (w 0x179c339803d09e2 0xf8462c8bdb11a2 0x3f20bfc6090d3e 0x1a7c62c81ed0162)) (q (w 0x149c3778c8a81fb 0x316207ec0fd02a2 0x1a9c541881f0066 0x103401e80fd01da) (w 0x2c4c0998bdb02fe 0x3f42978cb881fb 0xe436840fd97b6 0x3b440f8039914a)))) (q (q (q (w 0x214a0bfc4e102a3 0x298c076808d09ce 0x207c0198d46834b 0xf9c36a8c59034a) (w 0x18240bf86510bce 0x32fc43f83e101fa 0x32fc43f8cdd0d3e 0x90c3e241a581fa)) (q (w 0x84e42988610abe 0x1a7c62c80ed10fa 0x3f430481a515d6 0x351c69a42438266) (w 0x21fc121881f005e 0x3f434f86a118b2 0x6945758cbf07c2 0x233a017c6090266))) (q (q (w 0x7b4193832f0d7e 0x18bc52080ed01ce 0x32fc5ed815d07c2 0x3f409983e90d3e) (w 0x17a40d7802f07fe 0x305c0f141a58c12 0x7b40f1c8cf0452 0x353c32784750a96)) (q (w 0x7ac13881a50c6e 0x21fc2f481af02ea 0x18241f083030d42 0x4cc1f4869f197e) (w 0x5d601783e701fa 0x5d40bfc65102fd 0xf8407e887f085a 0xbc3fd83e9197e))))) (q (q (q (q (w 0x182409983030d6a 0x5d40bf85e682eb 0xf8407e887f0c12 0x4cc01783e9197e) (w 0xfa4270887e82eb 0x5461f4887f02a2 0x5fe0a68c65143d 0xa4013864f0349)) (q (w 0xffc2f481af02fe 0x3f40a886510bce 0x1aac65f869f07c2 0x18245ed815d02ea) (w 0x161a114c133005e 0x14c635854d089e 0x1e2a121c0ed15c6 0x18dc0f1424588b2))) (q (q (w 0x7b4122802b034a 0x5fc11480710486 0x17a41f383ff035e 0x1aac0a886510bce) (w 0xbc1f4815d02ea 0x1a841f0813301fa 0x21fc5ed86090d3e 0x1134016402f997e)) (q (w 0x82410080e701ba 0x140c28c883c80e3 0x20945c3881a81fb 0x54629684f08267) (w 0x17fc4ac415d880a 0x234c02587de82eb 0x12dc2bb85c082ff 0x13042ab8114834b)))) (q (q (q (w 0x78e59b8712822b 0xeba114cb4d1929 0x732121c32504a2 0x97c16186010552) (w 0x90c1d788190faa 0xeba0e6ca270daa 0x2d02122c6cf14f6 0x208c1d7825f04a2)) (q (w 0x91436987950ca2 0x180438487930962 0x1f544e0818b086e 0x91e11d88251032) (w 0xc6c19080f90249 0xb40b4820f0c36 0x1ac39f875d0d3a 0x31438b80350876))) (q (q (w 0x49603988f916de 0x30ac1c588a516d2 0x734123828114be 0xda4121823b0a7a) (w 0x12c20b887f05f6 0x56429981a50b56 0xbec01b89ab0022 0x564351880d02fe)) (q (w 0x49445240378a66 0x297c572838b1856 0x14f417d828110fe 0x12c46f281e2824b) (w 0x180438488990f26 0x2ff40c58503086e 0x209441388190faa 0x4745088125824a)))))) (q (q (q (q (q (w 0x332c19541cd86d2 0x78e14f80c5044e 0x78c02a8b5310a5 0x12d42e0855505f6) (w 0xda435181cd007a 0x5fc40685ab034a 0x14cc01b84170096 0x110c5b4403782b2)) (q (w 0x49443f89c1039b 0x5fc0258417006e 0x69435185ab101a 0x31201bc53302b2) (w 0x2e7c039887d03d2 0x21fc42988610a06 0x14cc01b815905f6 0x140c11440378d46))) (q (q (w 0xcbc1aa8132824b 0x1bc443f8a270762 0x1e3429c41e38d4e 0x198432a8709177e) (w 0x6e440d88190726 0x289c36a86d10872 0x2da0f4c6a7111e 0x2de0678595070e)) (q (w 0x21a411a885d104e 0x28f40f487e910ea 0x33e353888f011a 0x28f417d86a303c5) (w 0x78c1aa84b283c7 0x2841cc8417019e 0x33e01b880d0096 0x1a8c02a81ed09a9)))) (q (q (q (w 0x223c0f1822d053e 0xd9c17d86a7011a 0x33e01b880d019e 0x78e21c89c315fd) (w 0xf720f4c78307f1 0x2ecc4b683c316a2 0x2a9c38e8773187a 0xf72107cae516d2)) (q (w 0x8a626983c108d6 0x131452180830c8d 0x1f6442d8beb0452 0x22643b98733041e) (w 0x2da4553871d0e42 0x3794668420f95ca 0x62c21b86bf0d76 0x2b94107885110e6))) (q (q (w 0x3874667420f96d2 0x207c02a829f044e 0x83c34d828109aa 0x1a9c44785550862) (w 0x8d61138324845b 0x135440f8055053e 0x90e107869b0502 0x91e14083251af5)) (q (w 0x1ca40328cdd15a5 0x89c1238ae50e3a 0xa2c02a8105053e 0x1a9c447818b1382) (w 0x1f40bb42479b12 0x2b941e088c082ef 0x14aa12fc18b1382 0xa141418899077a))))) (q (q (q (q (w 0x9ac11d8d1484d7 0x97c1408d7b1422 0x12fc12384d708d2 0x90c6c4818b1382) (w 0x105c353888f045a 0xc74066854e845b 0x15546bd82810716 0x83c14088248487)) (q (w 0xd5422782430d7e 0x105c116832f06d2 0x2092116c6a7111e 0x90e19783550d7e) (w 0x90c14f8235103d 0x1a6c14084d500aa 0x83e353888f041e 0x199c394806504d5))) (q (q (w 0x28414586d30cd2 0x8d614286a7111e 0x13ac39480650779 0xe44152871d1132) (w 0x2841458573046a 0x1a6c4e086a7111e 0x13a211ac2850506 0x1a6c2c98903054a)) (q (w 0x90c11a88728487 0x1a9c447869b11ea 0x1c0a11ac56d1b12 0x1c24390878302ee) (w 0x62c25f85d30b96 0xfbc57289c1187a 0x83c6c4856d046a 0x223c43f86a3045a)))) (q (q (q (w 0xbec05084170d4e 0xdc406817f0096 0x12dc2ad4037819e 0x14cc37583b306d2) (w 0x21ca067c2fb02b2 0x219c3f3885b016e 0x7b4353888f011a 0x4cc35f8225016f)) (q (w 0x1de4114413383da 0x2cd41a0863f004a 0x23405b81778d76 0xa040f686a7111e) (w 0x89205bc30d0266 0xa0409980b702ee 0x1a9c447808d061a 0xa9c09240b783da))) (q (q (w 0xa2c1cc86bf0d76 0x3252099c01b03da 0x2e1c5f58103054e 0x4cc427885109aa) (w 0x2341458399044a 0x1a9c447801b03da 0x4ce1288446811b 0x4cc1d78137018d)) (q (w 0x23440f8355064a 0x6c0f68399016e 0x105c06786a7111e 0xdc02582fb0142) (w 0x36f201bc6a3101a 0x2b9c568408d86aa 0x17ec5f58c151676 0x14542cc82810716))))))) (q (q (q (q (q (q (w 0x3564435881f1abe 0x100401e823b10fe 0x4dc0508399080a 0x1a8c0a6801b101a) (w 0x23401e40b7806e 0x1bc40a88401016e 0x6c35182fb0d4e 0x341a046c14d006e)) (q (w 0xf419383250406 0x2de1aa83fd0802 0x273419082150c35 0x11c022875d0d3a) (w 0x2da424a8aad006a 0x289c1c58a5f15ca 0x2ab2022c281114a 0x2da424a80478002))) (q (q (w 0x2294513838b008a 0x31e43f881f0502 0x3cc06240cf8142 0xd5406340c581de) (w 0xbec05086f10766 0xdc26e880d02fe 0x23435186a70036 0x31c50880b6811b)) (q (w 0x1374406817f0142 0xb205bc01b006e 0x54401b4177993a 0x1a9c4c581508407) (w 0x1b7a0a8c0370096 0x2cc1d7826d16b6 0xf41f184bb087a 0xc4c03684f50802)))) (q (q (q (w 0x14b402582fb09e2 0x1a9c17d8ba280db 0x3cc0c1829e8167 0x54c01684f5015a) (w 0x14b417d83fd0166 0xdc0a8806d0d46 0x347c675406d8406 0x207c33c83d8815b)) (q (w 0xcac06380b10dbe 0x30e44508009007a 0x20340bf80a10626 0x23401b852d09ba) (w 0x2c60b7806d0052 0x2ce34b895309f1 0xac02580b10311 0x11d46a4402b80da))) (q (q (w 0x2cc6c282050c6a 0x28a440f88770502 0xa4004803d064e 0x53404780c88053) (w 0xa664b83e70052 0xa4057c0af09e9 0x10141fe840101de 0x1b4015829f0406)) (q (w 0x14b4406804b05f6 0x2340d8808d006e 0x137406740298d46 0xa40ac84b711b6) (w 0xae0bf880d006e 0x1b60ac82fb0765 0xda403686eb018d 0x20340bf80a10056))))) (q (q (q (q (w 0xae01b802909ba 0x386c0bb8b2b0649 0x2361aa82fb1aca 0x21da058cc970489) (w 0x23405880b391ce 0x12c43f8167094a 0xd5403686eb02b2 0x278c01482fb0056)) (q (w 0xa401b81590a5a 0x23635380ac80db 0x2344f88273075d 0xd5403685550b0a) (w 0x1a8c0ac804b0056 0x285a015c2fb0052 0xac0d28369016e 0xdc01481590a5a))) (q (q (w 0x77a014c03702ba 0xfc4045402b8c16 0x4cc19640378a1a 0xf3403b406d876e) (w 0x1de34c82cf0332 0x322a045c2ed1221 0x1a42046c4f1081a 0x255a056c65b047e)) (q (w 0x2c632d8691047a 0x41c10a845f0e25 0x28ac6e386bd0d76 0x239c09788990cb6) (w 0x2c64b485f30162 0x2c432d8bf70da1 0x29cc3ef40b18be6 0x2a638e80a8816f)))) (q (q (q (w 0x32ea063c2b500a5 0x293c01e40cf85fe 0x5be474839682a3 0x30ea0bbc6611131) (w 0xc9a0bfc6ef02b2 0x49e17882b9024e 0x3220c1c65b09ed 0x275a098c131026a)) (q (w 0x43c2ae4135880e 0x6962d783a68313 0x13ca0d8c257037d 0x138c40f41ad835a) (w 0x77e1a08a5c837f 0x352019c033103d 0x169a020c04101ee 0x1afc1978327019a))) (q (q (w 0x3b4430858d0ad2 0x21fc62c8abd103e 0x33ec5c340d590d6 0x2b0400d88610d42) (w 0x23144b540d581aa 0x20c207bc4ff1632 0x157c1b042038f3e 0x83e0768861040b)) (q (w 0x15746cd8b750381 0x49c15c82b706b2 0x1e8c497412785e2 0xc5c6de8d17007a) (w 0x1bbc2988c330d6a 0x13d44d78326844b 0x49c4bb8225060a 0x21842af86ef041e)))))) (q (q (q (q (q (w 0x3542988c3901da 0x3b4430855f1896 0x35429888a118b2 0x49c1f48c4c824f) (w 0x1a8407688610abe 0x3b410b412781aa 0x21da112c6a1041f 0x181c42982298416)) (q (w 0x3b4430887f15d6 0x3541128c33024e 0x89410987f8844b 0xcc07681270d42) (w 0x8a019c6a10ff2 0x6fa011c1ab005e 0x354619887f01da 0x36ec35b81d518b2))) (q (q (w 0x31643e280610066 0x1f146dd86fc805f 0x8c43084c10abe 0xbe62c8033005e) (w 0x1afc626832f02fd 0x21842af802f01aa 0x2bac10b40238046 0xcc06a81ab0c26)) (q (w 0x2a076c02f0046 0x5fc41481bb06b2 0xbdc6c7820f056e 0x7c06a8c3310fe) (w 0x3b401780330046 0xc14098806c8017 0x83c57b86ef02b2 0x14d462c8c330c32)))) (q (q (q (w 0xcc011801f01aa 0x232005c00b005e 0x1b629a86ef02b2 0x194433a87af1ad1) (w 0x2a846b4408d8c06 0x8c301887f024f 0x4c606a8c330066 0x23409888b9037d)) (q (w 0x8c076800b00da 0x21fc0198c59005e 0x1eba0bfc0d51866 0x2340bf86370c5e) (w 0x8c076800b00da 0x23606a8033005e 0x1b46b887af0261 0x95c01181870066))) (q (q (w 0x3b415d803d011a 0x354017800b0c3a 0x8c09684f48047 0x14d4046825704b2) (w 0x187407682bb007a 0x2e06a802f0016 0x7f2011c03f0559 0x1a84005402f84ce)) (q (w 0xce11789fc8017 0xfe3e281411019 0x1b628b879b0e39 0x23661581930089) (w 0x25e206ac3011439 0x162421a40ed84f2 0x4c62af87c0825b 0x564175835509dd))))) (q (q (q (q (w 0x61e1718a9282ff 0x6ae344848d0c21 0x5240d5824b030d 0x188a0d5c2690c02) (w 0x195c43184a1197e 0x75635b865d0cc2 0x75438e8b331289 0x18fc23241d5849a)) (q (w 0x6a40ca817c83fb 0x9a43008973039e 0x10fc427419585be 0x4c4276855f0fea) (w 0x654009841d083e 0x251438a87250e9a 0xd241a389a9063e 0xdfc1d385eb0d72))) (q (q (w 0xc40958121025e 0x7f4134856903aa 0xc6126860105be 0x12c2098c34b1b05) (w 0x122c0cac249030e 0x1c720d4c79112fa 0x14942e04195832a 0x129c58c883f109e)) (q (w 0x157c28e81950912 0x4dc09081490352 0x1ae43a18791074e 0x25bc4a28713094a) (w 0x15540188b1f1522 0x7f42b486b703da 0xb7c13481310c02 0x48c36f84a08063)))) (q (q (q (w 0x194424684b10356 0x25bc4d487430f22 0x2d9c1d286b90e26 0x7f409880310742) (w 0xb7c2b4860104d2 0x68c1be82aa8063 0x4c66f183228243 0x1aec35f8ae119a5)) (q (w 0x261a09bc9c30b66 0x103c0f141498ab2 0x23d421b88b2832b 0x88423387128347) (w 0xc920d4c6930d22 0x40c1a841ab8312 0x1f9438e805c839f 0x1b2c50485c480bb))) (q (q (w 0x55c06b41d58dda 0x1bb447484770762 0x117c247871081af 0x78e30f86210ba2) (w 0xf4224845302c5 0x1c6103820100e2 0x297c03c80751139 0x1e6265869c80eb)) (q (w 0xc940b1c1890659 0x7b629189308313 0xfc44898ddb0bc1 0x160a0fec65b11e6) (w 0x70c2ed420f87ea 0x1a6413e827f0832 0x9a40bd41c38cb6 0x40437d83a70e92)))))))) (q (q (q (q (q (q (w 0x9fc26b84d507ae 0x18c14c869b04fa 0xb5c0108345152e 0x43c00440218a32) (w 0x84e17382b6821f 0x17742f085cd07ed 0x89613f8702842f 0x8861108a970f4d)) (q (w 0x23e414080470089 0x53c2628aac808b 0xac2023c51509aa 0x1c8c38e8b250496) (w 0x8e0218022829f 0x8c032810316f5 0x10a2011c14f0e52 0x2bf44a24043982a))) (q (q (w 0x1cc264414f9386 0x382a116c0a105aa 0x271c06080c701ce 0x13ec2058a71057a) (w 0x1e2060c09114f2 0x38a203ccab904fe 0xd0c45940c78cb2 0x2eec16083a71c62)) (q (w 0x4f41c283a281cf 0x1a7c005887c846b 0x5c40b189e88017 0x1204239863082c7) (w 0x90e24d85c0847b 0x2602122c1b10651 0x2e5a123c58d0aae 0x2c444885b1122)))) (q (q (q (w 0x14e03380528497 0x19e192810f0659 0x30b433d82891105 0x194444482bd0322) (w 0x9c2ae410f8016 0xdba013c1f9041a 0x21ea018c3710062 0x2884033424d8016)) (q (w 0x7e401381aa80cf 0x2d605a82bc804f 0x288436f8d9d021d 0xaf40e0829d05d2) (w 0x19a05ac0b50572 0xaf400d80b502e2 0x33d400d816c80cf 0x258c0e886ba816b))) (q (q (w 0x1b6c32880b50dd6 0x6c67a80bb0dbe 0x2c03382bd036a 0x19c63d818880cf) (w 0xc435d40b58036 0x1644174887d10f6 0x9c0b182b719ea 0x2c00d8067016a)) (q (w 0x27242dd86ba8037 0x2c00d86a4804f 0xc612588728037 0x16d2019c0330bcd) (w 0x10e438e40678286 0x6046ab40b58bc6 0x58e0058892821f 0x183a0b6c00b0c29))))) (q (q (q (q (w 0x2c29d41718016 0x6ae00586f88313 0x1bc20e8c00b0d49 0x2c18441f98016) (w 0x94600586f68497 0xc2a12bc00b0de5 0x2c3d0425f8016 0x75e00581d684d7)) (q (w 0x22da136c00b0a09 0x2c04a42738016 0x7de00581f6812b 0x1a213ac00b10e1) (w 0x2c26440698016 0x2ee00580ba84ff 0x14a005c00b0459 0x2674441405381e6))) (q (q (w 0x19ac3368a4c81e7 0x17e41f88b4315aa 0xa162a98860845b 0x932144c54f10c1) (w 0x82403842979a1a 0xa8e2928c3880e3 0xb2a131c2f904c5 0x181402442a58bee)) (q (w 0x7b617181ec8093 0x9320c3c605030d 0x2454126416582ca 0x17e28e805e8553) (w 0x14aa0efc33f03bd 0x157c1ef42ab94ae 0x65e1c88196855b 0x3da158c55f0895)))) (q (q (q (w 0x113c43040f78aae 0xaee22b8860856b 0x2182160c45510c1 0x15e443042c38aee) (w 0xb2e2bd8860858b 0x2182169c57d10c1 0x39443040eb81d6 0x37e06f886081cb)) (q (w 0x218216bc54910c1 0x114443042db8afe 0x38e071886085bf 0x2182178cd0710c1) (w 0x153443042f795c6 0xc162a588608607 0x22078c53d01e1 0x18e405840098a7a))) (q (q (w 0x2762c9809c8163 0x70a033c56f00cd 0x162407b41c38bea 0xc1e151803c81ef) (w 0xc2634884670d25 0x122c5a882550295 0xc2e0dd82b684ab 0x23d42d4843915e9)) (q (w 0x145425f859316a6 0x1de03f80768627 0x1fe2af84c11801 0x1e0c37f819f0e11) (w 0x18ca0cfc3f70efa 0x16bc44c85410eb6 0x4f6231813d0b62 0x1cdc0408acf0a85)))))) (q (q (q (q (q (w 0x122426383f90f06 0x20c405b824c8103 0x1a8c65f8cf4862f 0x26445a431b8ff2) (w 0x1b6c0d586df11da 0x70400681d28357 0x2e9404c82b905d2 0x33d40d58677116a)) (q (w 0xc6c3fc86df0d46 0x1a8c5ea8cf4801b 0xb52006c7f9001a 0xc9a0d5c27f00e6) (w 0x2407742d581d6 0x163409b400981e2 0xc7e5cd8ba0863b 0xc0a190c3d11621))) (q (q (w 0xb2c016432381d6 0x102c1e943298586 0xcb63158a808657 0xae219bc2f10605) (w 0xb1215ccd8b126a 0xc1219dc55516aa 0x14dc56d433d858a 0x23cc54d811f1496)) (q (w 0x17fc2578b0b01c2 0x47e5df85930a12 0x1722144c0e50511 0x67a1a0c6ed0b06) (w 0x12fc26284910b32 0x176c34e899d0986 0xc120cfc65b0be6 0x15640ca4347856a)))) (q (q (q (w 0x274c07d41958b1a 0x1b3c349821d047e 0x2fa07dc5990b2e 0x90c31840bf8a52) (w 0xd362e084b9092e 0xc0a1a7c2c10609 0xd9e016835981ca 0xee21b7c2c10c59)) (q (w 0x287a11bc271046e 0x11ec1a043718a5a 0x192437682370c9a 0x24dc455423782b2) (w 0x62c4e0889886eb 0x1bb416286ca86f3 0xe1e15a802c86ff 0xee436582710b05))) (q (q (w 0xe1c316438d8dda 0xdbe339836e870f 0x2ff450181770da1 0x5de3318176872f) (w 0xad401e8c9913f5 0x307431682c10576 0x25f436943b395be 0x3421dbcbfd0da2)) (q (w 0x2ca426d43b98a52 0x1dac1a943bd8ace 0xf21e0c56b0ace 0xecc56f867305aa) (w 0x370a1d9c35b05ab 0xb5e1008d3905ae 0xdb424384b711d1 0xdc21e6c6ed071a))))) (q (q (q (q (w 0x662968019137a 0xb521b8c2bb0c59 0x9645ae42d586aa 0x163c44c42598d0a) (w 0x4fe09f8bba87a3 0x22ec1d083a308ba 0xb843e243d3865e 0x23540f243d99062)) (q (w 0x2e6442841e582e2 0xe043ca43df91de 0xb7e16f830487c3 0x21ac421850710a5) (w 0x1b442c6885087c7 0x96c40c43e9976e 0x166c4fb425b8f72 0x1c9c426885d07da))) (q (q (w 0xe8c09c813e87db 0x28fc43f41398742 0xe863ad83fa827f 0x97a179c2f313a1) (w 0x29121d1c2bd036a 0x892001c003078a 0xf84406422584fa 0xf16418887910fe)) (q (w 0x106401083bb1165 0x2c1c20d818b07c3 0x21e442188530cfe 0x2543fc887f1062) (w 0xf821f7c6a3049a 0x25a43ca812f0caa 0x1841cf80a487c3 0x2aac3e28693010a)))) (q (w 0x4bc57788fb0e46 0x247c1f089450aea 0x1e5460c8021078a 0x20c458383bb12d2) (w 0x13742d585190ff2 0x1adc4218655012a 0x52c6a307de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1906771832616264273028881444192302),(3,224854557343762),(4,54709723211336026663592027),(5,69823731192417107279519769),(6,1148536114761277492),(7,873801142919995547),(12,4361215775018361872985003666931865),(13,1148556459149582519),(16,544975691448754205),(17,1237823402367598052066932141075186686647009301),(18,224855228514332),(19,1148524016241049691),(20,7416460412427028340857),(21,1058472919515340958),(23,4686036001857164812333),(24,9298167937122211422230),(25,8781695141207252492488),(26,222656339492894),(27,4464575984432985858089),(28,8265105215406218264635),(29,586854611536437669914335322265),(31,6715299459798464421944),(32,1270046982769172501),(33,563003285641469984),(34,2576140868346676281985163791155224),(35,1349346186000771240265592704674978838471704596),(36,4464472393944639283225),(37,905329640121639065),(38,10625756950164750401559),(39,10403119253),(40,9445872482560438108343),(41,7932973739093796274329),(43,69822948220969),(46,572025877387763742),(47,563016479377956889),(51,4612122919274195460125),(52,15503392857),(54,14352138903129663479854),(55,53332622417945),(56,1058457525413044379),(58,21103583714413311185912600431264325657),(59,299612622999764285873554006039),(60,255045269985422148583150600222),(63,1071985912319819867),(64,76334048856046549592154293301153027468536356370841623),(67,139653681774778),(68,139653681725622),(69,7121289989798891954336),(70,38386567878488322371559448),(73,873798943896756375),(74,1638505),(75,58829375463459),(77,819744752983539863),(78,4686036011202611175488),(79,1144037465017237686),(81,36573585126074031523700757),(82,42208120895224750679786814801728856154),(83,653658939767295677173799763988),(84,29017208394613598349279262),(85,3246901707338422624264),(86,572016533284118575),(87,972895727280889993),(88,572025880273838183),(89,15436079166),(90,14352138899831330029633),(91,756671262214307900),(92,100067638526034),(93,1376361),(94,130303403532450),(95,1040455223410712729),(96,1040449723973427353),(97,1044962118888358051),(98,534855083892254027521979580569),(99,486447590607953967),(103,6936791018366443921556),(104,972895730837864601),(105,117661368910023),(106,77378373745322217379700889),(107,9335065923376331030697),(108,105564391546937),(111,87421711769690),(112,544988887534608416),(113,873787398689087578),(114,102814874558554),(115,193141618117416457539535749148),(116,4685896363877215911983),(117,102815008776282),(118,252231819259666454),(119,873797844385079445),(120,878288799226093659),(121,1135033558458400862),(122,1270046982970499095),(123,445909695531245621),(125,314468205628892806431933718568),(126,117661166936153),(133,105563922063512),(134,16913375389),(135,815247751231381667),(137,77380550681814691621568688),(138,66526963785748),(140,118211393167513),(143,38387859321727311518629912),(144,3800322043949963690031),(145,8523096095),(146,299614435945722302756207149108),(147,8633941009992025735272),(148,698225990808482368784529850389),(150,4464548965585208926240),(152,864783497633407033),(153,11879669928),(154,1058464123825193155),(155,314474552489441286234153943092),(156,23576857680352537425149977),(157,4685909894469521760281),(158,17614238563211562645971735011207266337),(159,139650863153215),(160,4685864840329158909977),(164,4612231007314922659913),(165,29017724957496355705962526),(167,117270416625538304141787168),(168,972895730837938350),(173,123159664648302),(174,127008023060633),(175,22972025817643301749407765),(176,9445746381770938720409),(177,1884265),(178,105565600006269),(179,8302025739450019487897),(182,15638003880),(183,9335115474518916300993),(184,15638249672),(185,56630956286002),(186,544996035299909705),(187,215512802779166),(188,1144037462735388731),(191,68009198638809090744451225),(193,4685936899572464279593),(195,4464440855001540378649),(196,123159866572952),(197,69827109249103),(199,127558852419759),(202,38388006895682101224931352),(203,4685725226541284450345),(204,4464607518427409997865),(206,14362288217),(207,38387859348754958207483954),(208,9445809449759787311264),(209,21104030033894085026347268142419656732),(210,29319956371856070273335344),(212,14499636295072544497692),(213,571996005928528658406322905113),(214,8670811988390464225443),(216,100067035119783),(217,66526762426438),(219,12027664488512367419461),(220,8264979114616651776094),(222,8523409190181297119385),(223,102265856712757),(225,38387195130842170947690526),(227,1040449724778659998),(229,77379554481073518311645337),(230,529894558579941685179160387615),(231,22971952030670855738851349),(232,2064564),(233,8486515702033878106262),(234,76473229073770815187067068),(235,1071983718330581177),(236,69825901060143),(237,1058449279075770522),(238,572025879065796667),(239,38388006810105460289937467),(240,123153825914971),(241,2231332483792440363723157412331548),(242,569512871077663228296613363848),(243,79327478263159344640930897546357798205902065340997650),(244,15053002574194771812418),(246,4464440851152645595156),(247,4612231010612987568183),(248,128655746875517),(249,23576747017893696510345244),(250,1342104577746755623),(251,14361870358),(252,141304291885280),(253,1071986469458272429),(254,2576123542324983420276469341159454),(257,105563317608481),(258,15704498267),(261,69825901322327),(263,9335124487216064864443),(264,65300110360404257296733349564190752798),(265,106115154485414),(267,807170154911494026913974386726),(268,1040449724912951465),(270,60480119504941),(272,2515288693820709763121029811945509),(274,218257487732787),(275,11476992165),(276,126452360765527),(277,109957673107548),(278,21103948859691642431037325390442119192),(279,127558852665547),(281,7896044233144138448954),(282,4685909879624235941919),(283,71637488901821951039053977),(284,544987237797257247),(286,1071985918763180202),(287,8523227183),(288,58830784970802),(289,8818557098110100299936),(290,6936818044911943475354),(291,69825498669129),(293,833265998702641304),(294,120),(296,141304291655872),(298,29017724948486407605043230),(299,141304291885248),(300,76775608143151761215414453),(301,64684394222778556581625911),(302,66526561017929),(303,864792845361676440),(304,572014332649791529),(305,7527140876318724554900),(309,1071983719471186086),(310,14362542169),(313,140204645810368),(314,15033630809),(315,100064081485887),(319,1040454673654546582),(322,13557252186),(324,990902981246558298),(326,4464548965583195381811),(327,468422195170320454),(330,30789882642451),(331,12215287865),(334,106115154387094),(337,123709488226505),(338,463914197227855913),(339,1024077),(340,1035945575462060130),(341,139653010866246),(342,99740992281656927681945619),(344,449219582158053862214076055295554146762773),(345,71939646596686239668559922),(346,129206375243866),(348,1040449725248503991),(349,129206240960602),(352,129206509461594),(353,123709890863194),(354,139103322218586),(355,572023676820955167),(356,436899197540114463),(357,123709890469978),(361,139103053652058),(362,71335294367415394142429274),(363,584378731088981570235428872282),(364,737844302235972945069583220773),(365,139103053258842),(367,120960172187738),(376,873801142919979098),(377,127005875314841),(378,544980639452405785),(379,873787398823305306),(382,53881908682805),(385,14765211738),(386,14765604954),(387,1013428127148654750),(388,60480119480368),(389,127005942538403),(391,2231332482885487717566960172777500),(393,4686017983609290719252),(395,105564391063612),(396,1135012665455501376),(397,140203235582004),(398,314474552489432278485143388212),(399,314474552858416692407604617260),(400,128656552321223),(401,120958829715546),(404,123709890592858),(405,1040449724980166851),(406,1751954136620351547),(409,8560298168131683664008),(410,1769956439361036347),(411,990898583200088154),(413,1139534415614640148),(414,139103322062938),(416,76472860098350346273128608),(419,129207381893210),(422,4787230566290453242385760293044384),(423,129207381909594),(424,22971952030670855738851356),(428,120958829699162),(431,869297544702107805),(432,15704498268),(433,14362329171),(435,990904080758308954),(436,112163139592373),(437,123159664394323),(438,1139534415615500477),(439,1062978720179544154),(440,1071986469458436186),(441,1044962120969011358),(442,9335119983616437452993),(443,100617461948569),(444,14462819377467256922158),(447,9335115474517104230490),(451,8781713157801966272602),(452,38387859348753308000378921),(454,76473265967244117856821401),(458,23576414949485369715179550),(459,1765480879427928119),(462,4686036011202611175489),(464,4382269312567780145379019581697931398433062930),(465,69822550465735687765426326),(468,495454789862531113),(470,2089050),(473,76473266012301005187145818),(475,1765480880300236855),(476,1013428127484199065),(477,495454789862694957),(478,4058752123909568045076),(480,37480279495273757880565804),(482,139653681774774),(483,1468225710895726663),(484,29017208394613598349262876),(485,1032282),(486,76473265967248516238876825),(487,414376251131240519),(488,14462684255185053270062),(489,5131917627578882542830043449770009),(490,12175328522440708546626),(492,105563317805113),(495,1008923972798734398),(496,2576165633495872154649045787746357),(497,1035951073960460379),(500,1008923972798890075),(501,14647178710371409477650),(502,9371909869721979912271),(506,1139541563380555949),(519,572010485164736543),(520,69825901109295),(521,1044962120767660190),(522,572014334193557542),(524,8523358255),(525,69824827367455),(529,69827377717307),(531,3579091739248066969677),(533,9371909859827650355254),(535,123158725075033),(540,8523595823),(543,118209782390937),(571,9335065923376331030688),(572,1148547113099731137),(575,240188780772721968737522253849),(585,6612380004134192660827195694448706),(590,69825901109303),(591,1071984270166909123),(596,436899747497443407),(614,103366643818664),(615,3283894276878479302706),(623,9445746381770603233433),(625,92367500042293),(633,1058448727910678691),(640,77380587516749996168175785),(645,1040444775969775769),(647,4685909892269961912351),(649,1040449724912836771),(651,69825095802911),(655,572014334193713231),(656,1071983718397567145),(674,68725584248858),(680,127008090284239),(705,139103322218668),(721,4464377807356140298265),(723,51683221266458),(724,572005537026818079),(733,123153691680859),(734,127008023060630),(746,77378373727308368559005856),(748,864791192536834135),(751,8486493184586101096538),(753,69825498456095),(758,215511728971806),(766,15705358447),(774,7896053243094320472216),(788,125239032658703183214094897747641415933970),(804,16913375466),(805,130857655681133),(809,9371765736944067092537),(815,30830486434561701509111874),(818,128658296529007),(823,38085258972482823352860702),(831,17047568495),(832,4685864843627626643481),(857,963870936712568984),(895,216058464321554),(896,22971951976621062603735068),(897,218257487577106),(899,220457182003228),(900,224855362748446),(903,3252489),(905,216059135492124),(906,217708402933788),(907,220457316237342),(908,222656205258780),(910,213860246470686),(912,217708537167902),(915,8523571279),(917,3252501),(921,3252503),(925,3219739),(930,8523333679),(931,3318049),(933,3219749),(938,3252519),(940,3219755),(941,3219787),(944,38084041293694983679098910),(948,3219773),(951,9445746381770938777757),(954,105565331071033),(959,3252551),(962,3187019),(970,8523702334),(973,69825901322319),(981,252231819259592726),(983,15704498285),(1001,819747501359702073),(1010,8523309103),(1017,7896017203848115044411),(1031,8486367065098930667583),(1051,58830852251686),(1058,126457259958377),(1059,8634085150473768132680),(1096,123159664599129),(1099,864791195288543289),(1100,215509513912350),(1104,127008090284233),(1106,69826370822199),(1107,106115422920858),(1109,139104127639708),(1113,2878034374362090684444),(1114,140203773485214),(1116,130857655820463),(1117,139101912670395),(1118,1139541013624758459),(1135,179775386009630),(1136,1040449724912836774),(1138,68725987041340),(1139,8523669566),(1140,139101912703165),(1142,106115154485398),(1145,8523538511),(1146,572005537026818127),(1147,139101174456474),(1148,8523472958),(1149,8523489359),(1150,572010484896227360),(1151,1071984270166909129),(1157,436899747497435162),(1164,100064081723457),(1165,572010484829003831),(1166,130857454854183),(1167,69826370871351),(1168,572010484828954679),(1169,8523287544602980450359),(1177,3246879187690749870088),(1178,968387181864665239),(1179,1139534415279956125),(1186,213310356422684),(1187,127005875314838),(1188,544971292999589924),(1189,265743167897444377),(1191,29319329160039565072105505),(1192,27808540820404402531958818),(1199,105561505374267),(1203,50583441170452),(1204,8523702366),(1205,53332421566544),(1206,50583441170500),(1207,495455339618508841),(1210,31435871632024308505976840),(1213,544986137950068761),(1214,1765463286167887918),(1216,53332622934089),(1217,4058752127208773836841),(1218,252230719546621977),(1220,58830852251718),(1226,17114833089),(1227,544992185599729686),(1230,8523669598),(1231,69826370871355),(1232,15905824860),(1236,486445939729899561),(1239,100065961246871),(1240,102266796671027),(1242,292766415130648614),(1250,4464575988282216226838),(1252,17114603713),(1255,127006546518185),(1256,127005942538409),(1258,117659958665270),(1260,123156108107928),(1261,67706967188409582498308248),(1262,129205234262179),(1263,69826371133531),(1264,7121289990348513550496),(1266,495453140528062499),(1267,68726725288027),(1268,103366643736739),(1270,106115154305177),(1272,129205234262191),(1273,33249297322488394097770543),(1276,572007186361409606),(1277,873801694353571999),(1281,69825498374175),(1282,499930348655099951),(1283,14832083052),(1285,129205234262189),(1286,1058458075168858268),(1289,7121289988698977624212),(1299,69825297080375),(1305,4464440855001540362265),(1308,130857655820451),(1311,105565599555647),(1313,26374463522),(1317,22971951954095916701679640),(1319,118761685704863),(1321,53881573171253),(1322,2804229396314603143186),(1323,15034138713),(1326,38386272807148185243189276),(1327,571989592027619350),(1334,292763116193030185),(1336,118209849516185),(1337,544971293200973865),(1339,58829979541554),(1341,97314161885264),(1342,69825297129531),(1343,436899746893176857),(1346,53332421287961),(1347,117570913942362951726284822),(1348,69825901060151),(1349,4611978783192714027033),(1350,216060545179692),(1351,69826169495607),(1352,544996033420599337),(1355,292764765661839389),(1360,15704514671),(1361,13422567505),(1363,572010485164736591),(1364,47833319645209),(1365,50583440891923),(1367,2454411745985482529617804351750172),(1369,1071983719337238694),(1371,373834506958184477),(1377,69825901289551),(1381,51682885427225),(1388,3246910714537811582984),(1391,1062978720179380399),(1394,571987942693027887),(1398,544964694721716244),(1399,123709488029849),(1400,292768064599400474),(1401,130857454583910),(1405,5571313057815496654856),(1410,131407411994782),(1414,436900847076180045),(1418,12027736557651680100423),(1419,436899747497435209),(1421,15436079215),(1422,270245118056144921),(1423,563010433540530217),(1424,423386749323485251),(1426,10256777031044749778965),(1427,50583642505284),(1428,495453140125589573),(1431,118210990366873),(1432,968380584794800279),(1433,8389140525),(1434,8389091373),(1436,68725651234845),(1437,68725986779165),(1438,8389402701),(1442,8523620431),(1443,272378244293176370685601652799),(1444,127008694264009),(1446,48384350593053),(1447,3247018805878751428637),(1448,48384350756941),(1451,544968543817842713),(1452,69825498406943),(1454,106115422920874),(1455,139101174456490),(1460,571987942693027871),(1462,4464607518428148195369),(1466,129205167055002),(1467,8707921675158453280930),(1470,3578961118364051087389),(1472,2398355983549021437997),(1474,68725584363540),(1475,8389353532),(1476,218257487749171),(1477,292766964886396967),(1478,270246767524896803),(1480,118210453495961),(1481,17114685647),(1483,436899197540294678),(1484,69825095983166),(1485,38388006810105460424171564),(1486,101167352111273),(1487,572007186361409558),(1491,68725584175133),(1493,69826169757783),(1494,117658147291287),(1495,118209849516191),(1496,396364601467985942),(1498,572017631654584351),(1499,69826371084375),(1501,2878034384807786692636),(1502,436900846807556125),(1504,571992890495377446),(1509,10201538649),(1511,139653682036950),(1512,309508586679025420711510655004),(1515,12215287859),(1516,112162871140533),(1518,107212853936277),(1522,23576045938032805247467550),(1523,6936818044912346136743),(1525,8389492833),(1528,414379549733068829),(1534,8523276335),(1535,7971180115853223924597306828242972),(1538,562998337436491849),(1539,562985691307679776),(1541,8389140509),(1543,17114833121),(1544,126457461932231),(1548,105565196853305),(1549,101167352062115),(1550,1071986469458370723),(1552,544988887333396502),(1553,3837197517698202148902),(1554,54432000311316),(1555,69826169806935),(1557,571989592027619366),(1566,6577381426),(1576,102265051635863),(1578,130307833028780),(1584,106115154436265),(1588,968380583385489559),(1590,139653682085999),(1591,8389492827),(1598,140200350539951),(1607,118209782292633),(1610,32946032777861764011687964),(1611,126455112474729),(1613,139103993028781),(1616,12175729348854992699467),(1617,127005875413161),(1620,140203236450487),(1625,968380035039019161),(1631,17114685671),(1632,436897547869921309),(1633,544988887333396550),(1642,64683730027401910205997096),(1643,15033409629),(1644,123159664648299),(1646,123159664648287),(1647,15705358435),(1648,1035951073959862334),(1649,9372081019710214209631),(1650,128658296528958),(1656,1144053408606929064),(1658,16913350765),(1659,12886278193),(1660,71335294173754012357468323),(1662,15033376857),(1663,15704498236),(1664,15705309309),(1669,963870937316663451),(1671,106663500767381),(1673,100065759666233),(1676,105565599555694),(1677,139650863153255),(1678,14027415752),(1683,105565599539292),(1685,8265105217605241397306),(1688,1053968769528168556),(1689,71335294173757310892351652),(1691,7969961822626277187736),(1696,17046560871),(1700,8781713157804248031390),(1708,1035930181091450974),(1709,102263104979009),(1710,102266796236910),(1711,139650460467310),(1712,139654017269942),(1713,9372008968164564648138),(1716,864783494814728296),(1719,1008923972664533078),(1724,58035302102285563032125462),(1727,8633913994994082898026),(1730,128658296160306),(1733,127005942538415),(1735,102266662355071),(1737,139650460467303),(1738,8707921675710759395486),(1745,6715371508047794724962),(1746,103366643802285),(1748,13422764121),(1751,105565331120222),(1752,12684599404),(1757,13423018073),(1759,1053965466496483421),(1760,1008906380478488630),(1763,495455339820146730),(1770,130305081434285),(1771,8744815148463807750298),(1774,495453140528324675),(1778,68725383028765),(1779,31435871780648044347195439),(1781,8670888555082895777973),(1782,314474552489445781036144640044),(1786,117657945489463),(1787,1058459174680486046),(1793,968380585466060969),(1799,2072628),(1800,864774695365812274),(1802,574473698252265855907775398024),(1806,138554371735773),(1815,2231322577249184265775341052870684)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20c44b4859f07c1 0x210c04a825d0ff2 0x21e443f86a3014a 0xa3c5ff40a5849a) (w 0x4e21cfcb4f09ca 0x7ec01643e1866a 0xad4072803d1156 0xb1419e8303069e)) (q (w 0x76a1f7c11d0a2e 0x22ec016833701ca 0xb1419e82b50576 0xe1a1fbc3f503b7) (w 0x169411c43879156 0x214c5cc83f68473 0x8e40e643f98ca2 0xfee20d8806839b))) (q (q (w 0x7361fd82cd0399 0x29f4166839f1af1 0x210c429880d0502 0xfe40e68177103e) (w 0x356a0e6c0fd0cc2 0x6d40b6439f8b4a 0x21dc57983f98bde 0xfec069833c87f7)) (q (w 0x2540e688531732 0x736052865b0ca2 0xff62d5814b1ab5 0x2f5c0108b810e25) (w 0x76c12e86a30ff2 0x9741f0440187ea 0x100440f83fd008a 0x198c3308651101a)))) (q (q (q (w 0xf21f0c17709ba 0xc94103820913f6 0x82606087c507a6 0xcd409c8aef0f89) (w 0x82440f83fd04ba 0xf841fd840b081a 0x137433186610ca2 0x734421865b10ee)) (q (w 0x2032104c177014a 0xb8416687c515de 0x3345788e0e85c3 0xfbc162881f0606) (w 0x73417082090a2e 0xf20e6c0a50ca2 0x19d433982098646 0xf8616283f707a7))) (q (q (w 0x1b4a1f7c3c90d25 0x32842a341cd839a 0x22f419380cd001e 0xfea1fec6171156) (w 0x9741fe862d01a6 0xfdc42184c11472 0x5dc3ad880d103e 0x194432d86610d9e)) (q (w 0x214c5db83f687fb 0x1a8c53687f887ef 0x1a644b7828f0c86 0x21dc15481fd07e2) (w 0x2edc01a87a507a6 0x326c2c1885311e6 0x210c1fb86170d6e 0xdec1c283fd103e))))) (q (q (q (q (w 0x7f604a83810706 0x2cc415c81bd0745 0xfec205840d0d46 0xa3e51c880d10ee) (w 0xe040fe86510cb6 0xdec40f80a5039a 0x2644a342a9839a 0xae401e81bd04be)) (q (w 0x38420dec6750ce6 0x844598aef0686 0xa3c3fc87270386 0x326c35181db04ba) (w 0xd0c0d48290851f 0x1b44a28bbb1132 0x840e1825d0e4e 0x6f443b82e10ff2))) (q (q (w 0x76c3518095051e 0x7f413b88431936 0x207c1c283830702 0x7341bd80a50552) (w 0xb344da40219062 0x86010887e814b 0xf420483f90bcd 0x3740078627040e)) (q (w 0x22f44ee8327064a 0x326c0ed400f9156 0x86010824c8353 0x251c00b806115f5) (w 0x105c0e282f30f8a 0x6f405d8d68837b 0xf1420c87210e1e 0x140c60c818b176a)))) (q (q (q (w 0x214c418867f0ff2 0x2e320dec24d10fe 0x177460c80790736 0x31c5da87950bb6) (w 0x20c443c88770ff2 0x19940b18cdf0d22 0x6f4126887f10a6 0x12c4548817a80f3)) (q (w 0x1d2c3c7829904fa 0x1c745a68a9700c6 0x62c20c88b31132 0x19fc31e863b176a) (w 0x105c126850310f2 0x9343fc8c191062 0x1a8c2d5802100f2 0x49a03cc85310fe))) (q (q (w 0x23ec05440c78176 0x106467b83850d26 0x2a632a863b0f2a 0x187c1dd81f50bb9) (w 0x239c056897d0eb2 0x20c443b868f0da2 0x21e4332816319be 0x8403c8b49061a)) (q (w 0x9040028224815b 0x52c3908be50982 0xe140e285dd0a3e 0x1b4c054841910ee) (w 0x1fe443c891f0da2 0x58c33280ad1062 0x16ac3518b4919be 0x8403c84dd082e)))))) (q (q (q (q (q (w 0x7a203cc08710fe 0x2e64001c7090006 0xf842ce81b30a2e 0x198c4298877097e) (w 0x8420b865b0cc2 0x120a054c30d00f2 0x11b411040ad856a 0xc3c37f82951556)) (q (w 0x89434e8a970b9e 0x62c20c88990e42 0x140c6ee8bb5097e 0x11ac236896c824f) (w 0x58c0938876837b 0x1fe460c8bb707c2 0x1adc05486a310a6 0x2a641880790c2e))) (q (q (w 0x932093c30907dd 0x5a40d340a98152 0xa04052869d034f 0x26a467b8521101a) (w 0x20c40de82550d2a 0x29643b84bf0a06 0x148440682cd0421 0x29419a8a730fbe)) (q (w 0x1d5c43b85031062 0x1341d24035806a 0x2c542758b4f0d02 0x20341668281187a) (w 0xd405d868d0a42 0x1c7438487410f06 0x16ac1cf8a7d02ee 0x28fc4188651082e)))) (q (q (q (w 0x140c3318661103e 0x214c6a08877097e 0x2a468c80a90042 0x58a01ac87f049a) (w 0x58a026c5f111fe 0x82052c5251142 0x21da054c0351692 0x29a0e1c80d093a)) (q (w 0x97c28e8061038a 0x1fe403980910f8a 0x64435182b7057a 0x70c43b8d41042e) (w 0x1c84387877f0152 0x105c39385170832 0x6a401080a509ba 0x1e643f8079006a))) (q (q (w 0x28fc4738b4910ed 0x21fc03c8021006a 0xb8401a40219062 0x8612688310042) (w 0x106c36a84190005 0x16744ce81b30316 0x2d441e440038982 0x1e62ce8a26806b)) (q (w 0x2a6260856117e1 0x6ce4298c6d176d 0x25120e1c4cf0d39 0x7361ed83d7065a) (w 0x9ec19882d91291 0x7a60108bce83b7 0x7d65578a431981 0x238442141fd9132))))) (q (q (q (q (w 0x2a841e28175036a 0x21fc063887f10d6 0x7a40108637018f 0x18c066810882eb) (w 0x253c45983030ad6 0x25a420c8b450b1a 0x8d422e88790c7a 0x1fe4365832f1176)) (q (w 0x20c443f8c1910d6 0x9440ba86a3018e 0x422066c02103d2 0x1cfc1a2806301b6) (w 0x163438b894f1166 0x18ec20c85e3168a 0x2aac43c863d12d2 0x1fe428a80cd0aaa))) (q (q (w 0x1a8c063886b1062 0x7a4186802110fe 0x6dc2694063810e 0x12bc43b8989078e) (w 0x1c245468783168e 0x178c20c8b451132 0x145436989690776 0x7a426e886b10f2)) (q (w 0x21fc031866502c6 0x18e12688310042 0x2ef44a285671619 0x31e010886a810f) (w 0x31c406891b10a5 0x143c0f940cd90fe 0x210c1f384af0842 0x64455985ef012a)))) (q (q (q (w 0x2f5c5e08b8116fa 0xe0416686a30ff2 0x31c28a80cd101a 0x21fc33186610ca2) (w 0xa246eb86ca819b 0xe1c16d836501ca 0xfec1fa84170006 0xaac53e83e7103e)) (q (w 0x19442eb885319ba 0x76c060881e8007 0x5dc00587590f8a 0x2e33185990d9e) (w 0x80a05ac6610169 0x99c1a183a70182 0x29f440f80b5010e 0x306400187f90016))) (q (q (w 0x94443f80cd0d46 0x145403186170042 0x21fc0ad8003818e 0x247c406400b8042) (w 0x3040d587c480c7 0x1fe44cf881f00c6 0x21fc001800b0d46 0xd62001c0c70042)) (q (w 0x2e1fa838705b6 0x2c6c001c0031061 0xd0c0d2406390fe 0x21e4598bbb043a) (w 0x2d62b384ad168d 0x21a060cab71981 0x3043698411016a 0x1b442cc85970a2a))))))) (q (q (q (q (q (q (w 0x21ac03188770ff2 0x8443f86a31832 0xe418800302c6 0x932010cdd70511) (w 0xb4c1a340038006 0x1cc050827e80c7 0x169a05aca5f008a 0x10626084d50082)) (q (w 0x89439e40c18e76 0x13042a080410882 0x3362b38426818f 0x36ba06dc5151015) (w 0xf3c040410983c2 0x30844b580a31642 0x134c26a85891986 0x28e16480818aae))) (q (q (w 0xa0adc58b07a1 0x337c05c4175981e 0x28c40340b986c6 0x1a7413c88051016) (w 0x214c07b886a8147 0xd8c051c0a301ef 0xc3fc83ad0d9a 0x6962eb86a302ea)) (q (w 0x1c843988b2501d9 0x12a455587030dfe 0x2a141648a77012e 0x21e44068557022a) (w 0x2f5c41884c110d6 0x5d43fc80ed9832 0xeb40d284dd0d46 0x6960ba8cfd0006)))) (q (q (q (w 0x69405c84dd01d9 0x1b3435187f902ea 0x361205cc003075a 0x2e406d8279034a) (w 0x130435187f902ea 0x19ba05cc003075a 0xdf412740db940a 0x295409e816902d6)) (q (w 0x2eec71780e70d26 0x252073c3c31652 0x12a406d80e7009a 0xb2434e8aab09a6) (w 0x21ac5eb880d0aae 0x28c41880a90c2e 0x197a026cc190bae 0x330c58b8b21019a))) (q (q (w 0x155c25484d30b12 0xeb4366804c8147 0xeb426086710ff2 0x36e0b983ea809b) (w 0x12a40908aab0e42 0x203443b85570592 0x1304418886b17ae 0x30643fc83ad009a)) (q (w 0x5d400180b919fa 0x32a41b1404d8d46 0x32a442940b98d9a 0x20c443582c90102) (w 0xc1d685d70172 0x20602682a102ea 0x2ca41468b8b010d 0x294c1208837018e))))) (q (q (q (q (w 0x2a443c85fd19be 0x13042ab84d310ee 0x79c2a0408782c6 0x242c5908a53019a) (w 0x2a442980f70b12 0x1304435855709a6 0x1d8464780b68173 0x1a74529828d1bce)) (q (w 0x155c26082a10d9a 0x31e1d68a850f8a 0x1de45948e2f07b9 0x173c37f80070bda) (w 0x185c05c40078b9a 0x12a40038087018e 0x2aac26084d302c6 0x21ac43b82c90aae))) (q (q (w 0x1343fc83ad0152 0x5d43518c190102 0x5d467e88310006 0x375462a4003849a) (w 0xd6c3658007860a 0x22400186ed009b 0x214c5d588788103 0x20643f8081010f)) (q (w 0x203449180d30609 0x2e614b83e1103e 0xff203ec07d173d 0x201c2158b990b52) (w 0x9741d040c793aa 0x210c1bc8b9900fa 0xc340638bfd10a6 0x214a03ec3ed0c2e)))) (q (q (q (w 0x1f440f880d00f2 0x21fc04086a30172 0x5bc06f88aa80f3 0x22aa031c0630606) (w 0xd6c365832701ba 0x182c159407d8006 0x357c1c584e30ca2 0x2c5205cc80d103e)) (q (w 0x62c17e8bfd11be 0x8e405c83e113f2 0x203442987f917ae 0x105c35182970bae) (w 0xa03cc08100f2 0x1e443f406380c6 0x289c64d881e80f3 0x203404388530b3a))) (q (q (w 0x21fc03c82c50b06 0x136026800280f3 0x134040c9cf037d 0x1fe416280030dda) (w 0x2e64e784e2810f 0x1fe404383e10101 0x31e03c86a30006 0xe52066c76f1155)) (q (w 0x16a45cc84390172 0x23d415083990b3a 0x1a8c00188530ff2 0x21fc06384c100f2) (w 0x2e611b83cc80f3 0x294c162804d103d 0x1bb442981b3097e 0x1a8c3fc8cdf0006)))))) (q (q (q (q (q (w 0x82026c87f00f2 0xd6c1bf88ab01ca 0x196c1058d5d058a 0x86001885310ee) (w 0xbb410381c10d65 0x1445af89dd05de 0x31e001835b11ee 0xf2069c2c5069d)) (q (w 0x34c06ec4e318c2 0x1fe410582c500c6 0x31c40f885310ee 0x1a8c03c86ed0042) (w 0x8643f8003009a 0xd6c162800706fd 0x87c1a940078006 0x1adc02d82950526))) (q (q (w 0x1bfa026c0030732 0x1342608a77012e 0x167c05488990ed2 0x25a41c88393000e) (w 0x21e404488a50da6 0x20343fc8bd70cfe 0x1e43f86a3052e 0x9241d48187024d)) (q (w 0xe543ef87c5047e 0xe6418689cf1722 0x25a43ca812f0542 0x21c2cf80a90102) (w 0x8400185ab12d2 0x1fe443c867f000e 0x86404a405b8d46 0x1c010805b0176)))) (q (q (q (w 0x52c2608a5280b7 0x1e54124812f072a 0x176c4ce8491106e 0x16c0b18cdf10ee) (w 0x19fc43c86a30ff2 0x13742d580030732 0x21fc00382a10042 0x12e447481d4800f)) (q (w 0xcf406982b51692 0x25202dc003058a 0x71c0eb4079814a 0x2c1400188b908ee) (w 0xd6c00786ca8103 0x19140ab8080801f 0xd6c03e86cb1156 0x30aa040c0030dda))) (q (q (w 0x202043c057034e 0x207c64d85831692 0xb1c3908755010e 0x2034393869d17fa) (w 0x16c2eb829717ae 0x3a040c6a30ff2 0x138c030881f0676 0x2bbc4e78b490f8a)) (q (w 0x16c3fc84c10102 0x1c00186a30dda 0x26bc0e9400f8042 0xc0c15a82bb0396) (w 0x1bb4162833d01a6 0x1f46fb405b8006 0x34c06e881e8103 0xc16281a900c6))))) (q (q (q (q (w 0xbb409980cc80c7 0xd6c0288b5f0d96 0x1bfa043c0030dda 0x2a444c8769009a) (w 0x5cc5fe8a8913ca 0x2f5c406805b0e4e 0x4bc35187f9052e 0x267432d80790da6)) (q (w 0x168c52e404d90ee 0x11a4043881f04f6 0x1844bd82f50676 0x1f1426080a90f36) (w 0x1b4c0268aef00c6 0x3c3fc88770cb6 0x21fc01080070d46 0x3e1248186800f))) (q (q (w 0xc07e80b904d9 0x8dc1c6402189fa 0x14743e2804d8006 0x16e27e800306b6) (w 0x13c42df846f0641 0xc37682c5067a 0x1f140ae884280c7 0x25e28e8519010f)) (q (w 0xf32052c0070042 0x13f407e826d06ea 0x160c04040a98006 0xc3768c9b16be) (w 0x29404b80a88103 0x129453d4097800e 0x29632a85c7076a 0x14743e2815910f2)))) (q (q (q (w 0x13f400186ed06b6 0x138c54787ea8153 0x1a8c054881f1afe 0x2a604b80bb000e) (w 0x19cc25a83f50681 0x1fca05cc0030102 0x2e4063c81f0a06 0x13f407e826d02b2)) (q (w 0x2e600186a3000e 0x14743f5808d0fa1 0x1544040881f09c6 0x1a8c14b80b909ba) (w 0x1c27e80970152 0x25e0ce8006811b 0x1ee43e48a8f0f6d 0x16e003805b0a3a))) (q (q (w 0xd6c3fc89b10385 0xa5c02d804d065e 0x1c27e80030d46 0x1eda026c08d19be) (w 0x14743e387b316da 0x260c440405b99be 0x170a054c8110fc6 0x56405480a506da)) (q (w 0x337c332804d00b6 0x1c27e80030dda 0x358a026c08d02c6 0x22ac00c8c110932) (w 0xc0449b84f10b8e 0x1bb428e87c502b2 0x25c046800709fa 0x66001804d0d46)))))))) (q (q (q (q (q (q (q (w 0x2040d0820f0b85 0x5646c780030dda 0x1a8c00c851d0f8a 0x1c27e8003009a) (w 0xc37685c28033 0xbb425b80d6809b 0x160406b405b8006 0xbb4376805b0b7e)) (q (w 0x2bbc6dd405b8006 0x1c27e802100b6 0x1a8c02880c68043 0xc376826d05de) (w 0x138c3da4051800e 0x14202dc81f0a3a 0x13f400c80211142 0x542046c0071b76))) (q (q (w 0x4bc1ca82a30476 0x339439386d1061a 0x23433286a300b6 0x18c15080030732) (w 0x13f400c802100a2 0xc1a031c0071b76 0x1754659408d949e 0x18c0ac82ef09be)) (q (w 0xc376802100a2 0x2346dd40218032 0x132031c4fd04da 0x2bbc07e83cd0d92) (w 0x13f4630806302b2 0x20402d404d8006 0x1445778dbb0546 0x1c01086a3009a)))) (q (q (q (w 0x96a003c87f0032 0x1b3c0dc880d144e 0x21aa00cc3e907be 0x91c3f84021950a) (w 0x91c3de404d8fee 0x8602680210f86 0x1b0403e8b050015 0xb2005c0030766)) (q (w 0xb6c16986c905ae 0x2e001800b009b 0x177a026c04d0005 0xb0401e40518016) (w 0x22ac280807d0512 0x16e02680030d82 0x63470a83ab03c9 0xd6c4ee8c9b16be))) (q (q (w 0x1b2c1d981710006 0xc1ad804d00b6 0xc0c6088d3680b7 0x2d2031c189060a) (w 0x1f626e88a50716 0x21ac5ac8081901a 0x16c14b8063103e 0x18e0038021003a)) (q (w 0x13d460889af0509 0x840c4808d89e2 0x103c0404097800e 0x155404b881f10d6) (w 0x16c13a829700c6 0x18e003801d0042 0x3374040ca270465 0x74010805b101a))))) (q (q (q (q (w 0x8ca00ec00700c6 0x1a8c00e405b9a56 0xc0c4d7827e803b 0x26bc190828480c7) (w 0x18c169827f09e2 0x47a031c0070312 0x214c40685931596 0x23204bc86b108e)) (q (w 0x6241cc809700c6 0xc0038021003a 0x182c47f401d8d46 0x1b4439d81768043) (w 0x155c2c6840f0082 0x822020c27510d6 0x2364f88063869e 0xd6c020804d809a))) (q (q (w 0x25e0038003061a 0x356436886510041 0x66435858d0032 0x31a4010c2bb0509) (w 0x144c2de802b135e 0xac58d8d5e8057 0x1c04b801d0032 0x2aa459084928033)) (q (w 0x1fac3db880713aa 0x1c843bf8cdd0102 0xe45ac8b450cb6 0x21ac00c805b0fca) (w 0x9d400e8417012e 0xf0423f4019800e 0x2d5c4c2806f043e 0x1f243fe827901d2)))) (q (q (q (w 0xe6435b89691022 0x1f1201cc2970006 0xa1419980111266 0x101413f8073135e) (w 0x4614b82750c16 0x2f5c02dc19f10ed 0x105c020801119be 0x64186886b003a)) (q (w 0xe466e87f9000e 0x1c13a830d10d6 0x1a8c00c80890032 0x1c18680408023) (w 0x1442aa822a8033 0x91200ec86b0312 0x1065f3825313b6 0x19440208ab310ed))) (q (q (w 0x10612586d1133a 0x368a028c3c114fd 0x72037c8770cb6 0x64001835b0082) (w 0x20346fa80070022 0xe2402840198d46 0x2c744c28877043e 0x1f143fc87df0016)) (q (w 0xc1cc86b717ae 0x21ac2c687d3061a 0x203400c80070022 0x2bb40fe400b8d46) (w 0x1b4c03083a90722 0x21e43e287f90fbe 0xe42cc85970cfe 0x2c435830d04ea)))))) (q (q (q (q (q (w 0x203400880070176 0x3041cb400b8d46 0x33c200cc5571406 0x2e0058011000e) (w 0x132008c58d0031 0x4200cc00306b6 0x64435830d0a2a 0x16a008c80d000e)) (q (w 0x3ea00ec08719be 0x742ff8039895e 0x714369896919ba 0x19fc05080030732) (w 0x7643c800710d6 0x20c3d5819303e9 0x1ccc28a8a8d1556 0x165c44c87210752))) (q (q (w 0x1b440cb85930b32 0x1fe400e80bb0fbe 0x2c050829717ae 0x2034003886b0cfe) (w 0x2e351801110f2 0x1f2008ccdd144d 0x21dc0088a270b32 0x1c435829711ce)) (q (w 0x2034005881f0716 0x306c106400b8d46 0x27645af808b13c2 0xc176835b11ee) (w 0x2141ed80a6803b 0x2a34189800109b6 0x1ccc19c817b1166 0x2d5c4c2874b0e16)))) (q (q (q (w 0x2d1444c871d0e42 0x1f945ac894b04f6 0x616e806100ae 0x295200ec0190039) (w 0x2aac53f89510986 0xea457681870b5a 0x2ec3ef83bd0d26 0xe5411f8249003a)) (q (w 0x25a43ca8b450b32 0x207c00c867f10f2 0x1fe403081150002 0xe6413a886b0f8a) (w 0x2c15080070006 0x215420184a28003 0x16dc610883d094a 0x48c095803d01c2))) (q (q (w 0x196c36a8395023a 0x1c432886630cc2 0x22444ef858d040e 0x23dc5c8801916be) (w 0xa840018399061a 0x1c43580010016 0x3ec2968aa28033 0x337404886d309ea)) (q (w 0x58c43b865b133a 0x207c0bc805713a2 0xe6443587f90032 0x2c00082ef000e) (w 0x2e4466c40198006 0xc000801910f2 0x21fc351800b000e 0x1e05188528003))))) (q (q (q (q (w 0x93400089950005 0x9d4014842e8003 0x2e000887c8007 0xcaa00cc00103a1) (w 0xaec19b401d8576 0x16a40d14041860a 0x1b5409589c4809b 0x98402640518b4a)) (q (w 0xd625f818b006a 0x325202bc4c101b5 0xdbc6ca405b81fe 0x18fc2b186ba80c3) (w 0x1f61db869280e3 0x1b60368ba71289 0xa12040cd0b16e9 0x441240838582))) (q (q (w 0x21e00087e6810b 0x193a045c0010c91 0x42c340978002 0x296000885a8147) (w 0x220a053c0011095 0x43e640a98002 0x2e60008812816b 0x95a060c00103f1)) (q (w 0x467a40c78002 0x34e0008ce2819b 0x9ca06bc0011c39 0x408940db8002) (w 0x386000831881bb 0xc2073c0010219 0x400d40318002 0x600080f28037)))) (q (q (q (w 0x3a614e8c611269 0xc944ec81330769 0x1b52076cb91064e 0x27440c40f38b42) (w 0x2744154085810a 0x1cec09484d881ef 0x1b444c846b08c2 0x29c028822c80db)) (q (w 0x224406980a50152 0x29645a86de80a3 0x1f6389870100f9 0x242c5cb80f50259) (w 0x16941c786d4814f 0x196c5fe807c8153 0x86c35e407d8be6 0x18a069c6410d22))) (q (q (w 0x1dc15740f5973a 0x66c0cc869d0cba 0x1c9c03888b280ef 0x226459e871280e3) (w 0x27440340fb968a 0x43650289f281ff 0xac2089cad90da9 0x11a4024411587aa)) (q (w 0x12631f84ab0d76 0x99435e821f1465 0x3794026411d8c82 0x44e2d28112823f) (w 0x2264369823f001d 0x124089871302ee 0x7b2007c8f30026 0x2ac35f8101020a))))))) (q (q (q (q (q (q (w 0x144408e8013001e 0x4e1c780f2801f 0xd9a024c4b502cd 0x282a079c329068e) (w 0x2a2c093410186ae 0x4640684105801e 0x44e145801881a3 0x53a08cc5590639)) (q (w 0x1d208ecded0e3a 0xe2c615804502e6 0x1e6c4068d5f0502 0x77440f40138026) (w 0x11643b887f10d6 0x64420a40758016 0x1b441c782130296 0x7646a0842311ce))) (q (q (w 0x58c43b887f103e 0x6403a85ab09ba 0x1d468d887680eb 0x2da40a540758016) (w 0x2e1c0e78b848243 0x23e409041238226 0xe2c1408a2715ca 0x207c40680130243)) (q (w 0x1142d5887710fe 0x4e005807509ba 0x214452b836b023d 0x1d62b98b38808b) (w 0x2b0c08fc0a900b9 0x21dc43f881f10a6 0x48440340138026 0x4ae6c98876824f)))) (q (q (q (w 0x2682009c0130015 0x196c069412d8aaa 0x4660898118825f 0x14a4064413d9016) (w 0x32600c815905f6 0xeb20a5c10b0b89 0x349a0a7c7af18de 0xeb402581518abe)) (q (w 0x1eba0abc0190026 0x318401e8c6f1726 0x56a0b3c3ad13da 0x1c4c4068699021a) (w 0x134c0e68981095e 0x2cec19f84c1180a 0x4c1d6855911ca 0x10bc421815b90d6))) (q (q (w 0x21140098167103e 0x16ec693415782ae 0x4c1d6815702cf 0x31bc05287ae82af) (w 0x641d6802913da 0xf8c006815a814b 0x294421842f18de 0xeb464b881f02ce)) (q (w 0x55e08981570026 0x56e2dc858f1495 0x214a0abc1570015 0xeb44f38c21001a) (w 0x23b4039886b0226 0xefc2a2400d8032 0x15c143815f062a 0x251438a8785055a))))) (q (q (q (q (w 0x13045c284d308d6 0x156459d88e50446 0x31bc3d7861710d6 0x15e40f827510ee) (w 0x2c0ab8013075a 0x57e2aa836082af 0x54400989c902ad 0x4e0058013075a)) (q (w 0x1f0c3db89210f7d 0x2eb418141578f9e 0x3fc405416791da 0x214c43f814101ff) (w 0x3fe07f88148283 0x620a0c14102ad 0x108c43f41579946 0xdbc0b5c81f02d3))) (q (q (w 0x309c022416f8026 0x21fc6b78dbf0fca 0x207c19f804902e7 0x1ebc67f86bb0aaa) (w 0x4c17d850b165e 0x142c0b780190052 0x64009802905f6 0xf401080928093)) (q (w 0x362c15c8bad0376 0xb9c1b788ed0426 0x46443540218032 0x5ac010409390fe) (w 0x207a0b7c0130092 0x2a9c02e41418282 0x248c6e0880b081e 0x21fc40f809f080a)))) (q (q (q (w 0x1720bac01300d2 0x49c0bbc0a911e6 0x2d240bcc81f10fe 0x4c0b781750b56) (w 0x108c40e416f8092 0x5ba08cc87f0232 0x2d24680416f82d6 0x215c01a87e282f7)) (q (w 0x1e5418881e2830f 0x41c0c3865512d2 0x5cc2d5887f067e 0x273c05d881f067e) (w 0x105c3d7836119fe 0x5bc024806902f6 0x8140b780890026 0xd3c285404982de))) (q (q (w 0x23b20b7c01905ce 0x2f414f8bdd1a1e 0x1af4197816f0616 0xb9c4e786bb0aaa) (w 0x12407380130c6e 0x2d240ba40bd8032 0xfc09341738026 0x5042d5881f10fe)) (q (w 0xe6405e802902e6 0xfe024808b0032 0x12401f863718dd 0xeb418d8026807f) (w 0x6c432540278226 0x9c01f404998de 0x4fc18b40278026 0x55c013881f12be)))))) (q (q (q (q (q (w 0xfe01381650026 0x542015c15d0055 0x9e01f83ad004e 0xb9c010836f0a15) (w 0x352407140218032 0xf201fc37101be 0xb40fd81ff05ee 0x3ba01fc371007e)) (q (w 0xb4131827119f2 0xf2045c01906d2 0x1ac137811b01be 0xda404580d502a6) (w 0xeb406084bd015a 0xfc1a640ad8032 0x56418183470cea 0xdbc05683b90a52))) (q (q (w 0x2d645a2805c807f 0x21fa056c87f10d6 0xeb405ec80d0242 0x2f206ac5ab09ba) (w 0x8440f80ad0b56 0x2f600984dd075a 0x207a06fc04f04c5 0x23b2056c3ad015a)) (q (w 0x2b418180d518a2 0x39c35d8555103e 0x2b600c80bd0c6e 0x27e04f85ab02f1) (w 0x2b41d680130042 0x4c4e7809e817b 0xca04fc3ad015a 0x27c0b683050c4a)))) (q (q (q (w 0x2f431b86bb0aaa 0xce0138013015a 0xcc009815702c9 0x28fc05b8830813f) (w 0x27c40f887f12be 0x5ac019c3ad0066 0x2b60b48032813f 0x163c257810d1165)) (q (w 0x1fc12e82230952 0x1afc435828100ea 0x10bc2af8c6f101a 0x2b433884791086) (w 0x25401989cf103e 0x127a056c013004e 0x23b415c8b310ce6 0x2de00c82e70616))) (q (q (w 0x27c33880490bd1 0xcc056816d016e 0x21aa024c0270026 0x207c0b48479000e) (w 0xcc2eb80fd0982 0x54402480270026 0x23b400c40078066 0x2cc420983048067)) (q (w 0x5b418580330132 0x4c04482e702ae 0x328c04440338032 0x8bc18240498032) (w 0x26600c82e70a16 0x22404c81670031 0x4c019804902da 0x9c3d786bb0aaa))))) (q (q (q (q (w 0x1ebc35d855f000e 0x4e00381f1000e 0x4c1d680070409 0x4e25f804c800f) (w 0x23b2003c0070015 0xd1a013c019126a 0x10fc00c4033847a 0x1f74167880a8093)) (q (w 0x1c740ec8876809b 0x2d6459d814711fa 0x1d943b38747010a 0xe6400380a105ca) (w 0x44c0e282a11122 0x1f1417187de810b 0x2e416880b48133 0x21c16780b8813f))) (q (q (w 0x3fc1678cd4810f 0x2b60268653010e 0x2d600382bf14e1 0x21fc435808500a1) (w 0x2d4150804b0142 0x172028c12b0032 0x9c242800b16b2 0x21fc435881f18c2)) (q (w 0x164c04e8000810b 0x21ac042800190a6 0x144689887f0732 0x646518051800e) (w 0x4640158d00810b 0x1c014809f0006 0x6404280510732 0x4445098052813b)))) (q (q (q (w 0x7401f808b022e 0x641b483e50076 0xad46b0862c803b 0x18dc6d8803a807f) (w 0x464680801d007e 0x14404280030732 0xe0058019013a 0xfe0ca82d10279)) (q (w 0x21400380031a25 0x207c00880fe8007 0x214001800b10fe 0x62c08f40038732) (w 0x214c008c87f0016 0xa12029caef00a3 0xb0416582c301be 0x77a042c019069e))) (q (q (w 0xd846728cff0ae2 0x21fc2428423010a 0x14463080270016 0x146001881f00a6) (w 0x21dc43f8d411149 0x1440954085901a 0x22e054885280a3 0x27600c8ca300a1)) (q (w 0x12c00e82c3068d 0x12c6d4401d8032 0x74044409f8032 0x144001881f0846) (w 0x214a001c87f013a 0x1c4c3b382e506f2 0x1f9415380750e32 0x21fc00ec113166a))))))))) (q (q (q (q (q (q (q (w 0x2a028c007103e 0x14400540038006 0x7141cc80a10006 0xe003809d1a26) (w 0x14600c843f0051 0x18bc04b823101b9 0x21dc2f481b10066 0x34046af86511a82)) (q (w 0x2d4043804d007e 0xafc028816d085e 0x21fc0018399000e 0x443540338182) (w 0x35c0b7400190fe 0x408c8d010042 0x207c0018891015a 0x2c00380330732))) (q (q (w 0x8600180070132 0x444298aef0109 0x172008c021103e 0x142c242881f0116) (w 0x2bbc0088007057e 0xce43f800b0042 0x179c582815f0485 0xeba01fc16d081a)) (q (w 0xf40c780c30536 0x314047803f0032 0x14a405f80c90196 0xafc008802102b2) (w 0x5b400f8007010e 0x6400180330052 0xb3c0bb88068023 0x194c0438011003a)))) (q (q (q (w 0x1c0508033103e 0x1c04c80030732 0x2d467040038006 0xc43f883106f6) (w 0x55c40f8053103e 0xf6400380030eea 0xc06c80070006 0x340184003800e)) (q (w 0x2444e48073075a 0x36001801911da 0x31840138b93029d 0x15a008c00b0006) (w 0xc4e783ad1392 0x2724018400d801a 0x644768073075a 0x360018011001a))) (q (q (w 0x12bc0a4807502b5 0x18fc320886b1086 0x10bc40f855f18de 0x2724008c003075a) (w 0x12c05083990006 0x34689800b0032 0x294008400d800e 0x272400180a10732)) (q (w 0x3404c800b0006 0x5441d64007800e 0xe00580070006 0x641aa803b05a9) (w 0x4dc01c80b2800f 0x714421886b0ad2 0x12c04a842f10fe 0x3600c81130732))))) (q (q (q (q (w 0x34040068093000d 0x12c0018399085e 0x2bc0f5400d8032 0x3cc0c28271019e) (w 0x6417d83550a52 0x2034097807c8023 0x21dc4cb8073053a 0x12fc43f8de5180a)) (q (w 0x5c4421801110a6 0x2540e28399000e 0x12c001800d013e 0x2a8406940078032) (w 0x15cc2b8800d86a2 0x1c43f836119fe 0x2540018399061a 0x1e00c81130096))) (q (q (w 0xf6c091864118dd 0xc18684d31086 0x466d4855f0982 0x640258399000e) (w 0x18fc3208122800f 0xc34217801d98de 0x1bac0b0401f8006 0xe6400383ad003e)) (q (w 0x64001804b06aa 0x13341d840078016 0x7e00c82fb06aa 0x1afc153805b0b71) (w 0x21ac66b8beb095e 0x860898003061a 0x1c00180c1003d 0x5fc0148da8803f)))) (q (q (q (w 0x9e00c8003000e 0x60c15283931165 0x18dc32082d510ee 0x247443b40318032) (w 0x2c7c0978c230ca2 0xc3401886bd06a2 0xb3c42180bb02da 0x21fc5fe82a70fbe)) (q (w 0x5fc2b9880d0052 0xe640018007003e 0x33fa018c1130032 0xc342b98031001a) (w 0xe64153887f0176 0x3608980070006 0xb540818c2500dd 0x1aec1b08637192a))) (q (q (w 0x21fc153800d0d7e 0x2ec1cc830d004e 0x1c001801f02fe 0xa400881130032) (w 0xc1cc801f02fe 0x22006c019000e 0xa7c1d7806b029a 0x229c5ae82270266)) (q (w 0x6417d8355075a 0x24006800a8013 0xf2003c003000e 0x6040d640098106) (w 0x3dc417400d8032 0xd2428f831e8023 0x337c418887710f2 0x203c3cd806c803f)))))) (q (q (q (q (q (w 0x157c001830d0706 0x31bc5c382230982 0x62013cc0b0a2e 0xbac00c402985fe) (w 0xce17480188063 0x6201cc2f90031 0x61400c403b8302 0x12e1aa8018807f)) (q (w 0x192026c35d0031 0xa7c00c40518226 0x15e089817c80a7 0x6202dc2e70031) (w 0x2f6400c405d86be 0x1ae0898c9480cb 0xd42036cdeb0031 0x284c00c406f8226))) (q (q (w 0x1d61bb801880e7 0x6203ec1130249 0x33c00c408396ba 0x21e0898136810b) (w 0x62011c1130045 0x44c18d4089821e 0x23e16a80188117 0x11a00cc2590031)) (q (w 0xb341c086d30046 0x12440640238142 0x14542078aa70046 0x21fc43588310ad2) (w 0x8e26e8007075a 0x31bc1c1864100e1 0x145436a8067081e 0x21fc43588310b1a)))) (q (q (q (w 0x8c06d855f000e 0x11843834023800e 0x3e439f82230a82 0x29c35f8589098e) (w 0x156442989e71216 0x20c2023c003061a 0x8c4358853073a 0x1261d6800710fe)) (q (w 0x8c448804710d5 0xab402840238092 0x9438a878d0e56 0x11e05084d50206) (w 0x12631b80610199 0x3cc100804d0649 0xf2028c0cd009b 0x125c032802d1b4a))) (q (q (w 0x170c2df815508de 0x14a42aa83050646 0xeb400380c70006 0x8c02886bb0046) (w 0x2bbc011402d8006 0x19e5fe807080c3 0x19046d480470d7d 0x130406686170c7e)) (q (w 0xd2c03340478abe 0x19e00388310a2e 0x19c43f8c7d01a1 0x203435f832f0446) (w 0x14a4001855f008e 0x31bc030802d0046 0x154042402d805a 0xb0c194896700ca))))) (q (q (q (q (w 0x214c28180f50aaa 0xa401680230006 0x214c114887e8047 0x1d401e4029805a) (w 0x8c01480811726 0x8e00180cd005a 0x214c40681ef10ed 0xb400380231062)) (q (w 0x190420c81a28047 0x12fc4188c0b0836 0xeb4429887f0a06 0xa4023c02d000e) (w 0x1c343a580568053 0x1dc00a81c90506 0x131c01b89750336 0x214c40688770fbe))) (q (q (w 0x225c3208cf71062 0x8c01680070142 0x30745bb4015808e 0xc415b8075116a) (w 0x3340118029002a 0x2f4200ac6370006 0x62c2d480238832 0x1af45a684bf1062)) (q (w 0x58c15380150a06 0xb442983cb000e 0x58c00a8c6e8053 0xb442940158052) (w 0x8c00388308053 0x62c5a682a70b52 0xa428184bf0d7a 0x1afa011c0470796)))) (q (q (q (w 0xc34070882b00fa 0x8c01680070006 0x167403f40078c7e 0xb40668853160a) (w 0x21fc00a80750046 0x214a016c0150116 0xb448c40318bb2 0x8c014859d000e)) (q (w 0x33465f887e800f 0x8c6378015000e 0x2c443c40078016 0x18a00ac87710fe) (w 0x2e7409a80f108fa 0x3a402e8e03064e 0xe40258baf00da 0xfc1388d328047))) (q (q (w 0x5c05540298096 0x1c84010806b0e1e 0x2d1435f863f17fa 0x3cc4358cd70276) (w 0x1f144068d130a3a 0x714003830d10fe 0x18dc01480230732 0x11ac09140178006)) (q (w 0xc3435f84d30446 0x86260855f0006 0xe6400380171796 0x8e1038082802f) (w 0xc0118a0700c5 0x371a00bc01718de 0x21dc43f88790cca 0x15c435e806f042a))))))) (q (q (q (q (q (q (w 0xc18686bb0ae6 0xe6400b80298f5e 0x157c01086ba802f 0x18c08083288043) (w 0x9b41cc80210002 0xc0118007002e 0x22000c3990052 0x260198baf16ea)) (q (w 0x28a00bc0071795 0x4d435d847d00a2 0x18c07282f10aaa 0x2ebc01e800d0012) (w 0x1c72004c033173a 0x11ac28b89450832 0x2c9c02f822310fe 0x13040108b870d76))) (q (q (w 0xf424280090abe 0xc0198baf173a 0x2600387c50a3a 0x1b4c0a286890b71) (w 0x20c41c0886b19ae 0x1474001887f00a2 0xa640680070f8a 0x18c10380890081)) (q (w 0xc01486bb0aaa 0x4a2014c0090002 0x1cfc47c8005088a 0x1c1c01386290f1a) (w 0xd2443f846b004a 0x1aec593805f00b2 0x13045c28021170e 0x147400480290abe)))) (q (q (q (w 0x1c001830d0f8a 0x102002c6170002 0xc00680098aaa 0x2e6c3a28012801b) (w 0x6f4035822311ea 0xc3435d86bf10fe 0x4e6f284bf0006 0x21fc35c83810271)) (q (w 0x21da013c0070f8a 0x25145438b8907e6 0x9c35e83490e2a 0x1ec0fb8bb11062) (w 0x157c2b8800d101a 0xf6425f8de50026 0x1413687c510a6 0x21fa002c001000e))) (q (q (w 0x1af41b08571003e 0x600287af0002 0x1cfc09483bf0229 0x11ac01287070f1a) (w 0xd2c1a48b850d76 0xc3401086bf09a6 0x16260855f0006 0xeb430b800d802e)) (q (w 0x40a78001002f 0x7e021811c8003 0x178c60388fd0832 0x1f14435887f028a) (w 0x17a012c831000e 0x1f7c07d88770712 0x4ec043880d17fa 0x1474060886b01da))))) (q (q (q (q (w 0xc02583990f8a 0x1c35d887f0446 0x9c08080f2804f 0x8c03185550d7e) (w 0x92013c0010006 0x14740138131009a 0x1c3e280030002 0x9a40178104804f)) (q (w 0xa656187df1a82 0x4c016c55500c5 0x214c28880030046 0x4e00387c5004e) (w 0x1f84599800f0069 0x14440008de50052 0x16ac43f80070f8a 0x4c0988831004a))) (q (q (w 0x401388530a22 0x12007c0070f8a 0x185c3e2800f0a3a 0x308a007c015000e) (w 0x1f7c43b880d0336 0x15942b1830d00de 0x1f4c35e83ad0d76 0x1c001800f0036)) (q (w 0x3a009c7af0002 0xe64009400f802e 0x3c3d78d31001e 0x4b403140018002) (w 0x84007c023011e 0x1c00080690732 0x2a8434840138006 0x15c4037821b10fe)))) (q (q (q (w 0x1ebc67f8361020e 0xc18683990026 0x1afc19783268027 0x3e0078002802b) (w 0x5e01d81af09e5 0x2b7c075802d0029 0xc00086370092 0x5400486ba802b)) (q (w 0x340018001002e 0x55c1e240098c2e 0x40048013001b 0x1c02d860c8013) (w 0x23200dc0030096 0x1af435d832f0aaa 0x185c0028003002a 0x16003800100d2))) (q (q (w 0x16c027822700a5 0x1c0018327064a 0x86063814a802b 0x13d400c89e904d5) (w 0xbc400a809b045e 0x347418184130042 0x2d24182832302da 0xc2aa800719ae)) (q (w 0x10cc209845a802b 0x170c68e846f092e 0x42c06383050042 0x1c66b83230606) (w 0x54001801b0aaa 0x5400983c4802b 0xd8467f832f0012 0xd842af8001000a)))))) (q (q (q (w 0x141024001800a 0x60058001075a 0xc9c19280e51419 0x50c07d400580ca) (w 0x1145a285e3003e 0x2600884191666 0x3c008c1630001 0xc1868399003a)) (q (w 0x3e003801100d2 0x2402082c30009 0x55c00180170056 0x16003801100d2) (w 0x1401880790211 0x440ab800f10fe 0xdca002c001012a 0x1cc17883ff05be))) (q (w 0x157c1918303009e 0xc02583610aaa 0x4400280950be2 0x140068001000e) (w 0x32fc00840038022 0xc1d6855f06c2 0xc05d80008007 0x24d0016))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h58 h59 h61 h64 h95 h106 h111 h114 h120 h122 h123 h125 h188
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u56 := (R (R (R Z4149 u50 50) u114 114) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4062,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1039,Z1777,(R u56 Z2665 56)⟩,⟨⟨(R Z495 u3 3),Z4153,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1229 57),(R u70 Z1951 70),(R Z2854 u120 120)⟩,⟨(R u6 Z648 6),Z1418,(R u42 Z2225 42),Z3320⟩,⟨Z873,Z1541,Z2369,Z3649⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4084,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),(R Z1820 u164 164),(R (R Z2724 u61 61) u181 181)⟩,⟨Z527,Z1322,(R u71 Z2003 71),(R u122 (R u121 Z2976 121) 122)⟩,⟨(R u7 Z694 7),(R (R Z1454 u61 61) u157 157),Z2242,Z3385⟩,⟨Z913,(R (R Z1609 u64 64) u160 160),Z2398,Z3767⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4105,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1120 7),Z1869,(R u56 Z2768 56)⟩,⟨Z569,Z1376,(R u57 (R u42 Z2070 42) 57),(R u122 Z3195 122)⟩,⟨Z752,Z1491,(R (R Z2297 u61 61) u173 173),Z3469⟩,⟨(R Z947 u67 67),(R u1 Z1649 1),(R Z2483 u111 111),Z4023⟩⟩,⟨⟨⟨(R u42 Z437 42),(R (R Z4133 u50 50) u114 114),(R u42 Z437 42),(R u42 Z437 42)⟩,(R u56 Z1170 56),(R u6 Z1915 6),(R u56 Z2814 56)⟩,⟨Z612,Z1394,Z2183,Z3291⟩,⟨(R u1 Z798 1),Z1514,(R u42 Z2336 42),Z3546⟩,⟨Z998,(R (R Z1742 u66 66) u114 114),(R (R Z2619 u59 59) u179 179),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4068,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,Z1784,Z2682⟩,⟨⟨Z503,Z4165,Z503,Z503⟩,(R u57 Z1235 57),(R u7 Z1965 7),(R u56 Z2862 56)⟩,⟨(R Z656 u142 142),Z1425,Z2229,Z3328⟩,⟨(R (R Z894 u66 66) u114 114),Z1546,Z2383,Z3665⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4090,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),Z1831,Z2736⟩,⟨(R Z552 u140 140),Z1339,(R u56 Z2019 56),(R u122 Z3089 122)⟩,⟨(R u7 Z701 7),(R (R Z1478 u95 95) u125 125),Z2256,Z3412⟩,⟨(R Z924 u3 3),Z1626,Z2406,Z3823⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4110,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1127 7),Z1881,(R (R Z2800 u114 114) u120 120)⟩,⟨Z578,Z1380,(R u57 Z2078 57),(R u122 Z3201 122)⟩,⟨(R Z761 u8 8),Z1496,Z2311,Z3488⟩,⟨(R Z973 u148 148),(R u1 Z1656 1),Z2487,Z4027⟩⟩,⟨⟨⟨Z450,Z4139,Z450,Z450⟩,(R u56 Z1181 56),(R u6 Z1923 6),Z2821⟩,⟨Z619,Z1403,(R (R Z2193 u59 59) u171 171),Z3297⟩,⟨(R u1 Z808 1),Z1519,(R u42 Z2341 42),Z3599⟩,⟨Z1002,Z1748,(R (R Z2642 u113 113) u123 123),Z4047⟩⟩⟩,⟨⟨⟨⟨Z141,Z4072,Z141,Z141⟩,(R u6 Z1060 6),(R Z1795 u67 67),(R (R Z2695 u114 114) u120 120)⟩,⟨Z510,(R (R Z1291 u58 58) u154 154),(R u7 Z1976 7),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u70 Z668 70),Z1430,Z2233,Z3372⟩,⟨Z898,Z1552,Z2387,Z3690⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z4095 u50 50) u114 114),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1099 70),Z1839,(R Z2750 u125 125)⟩,⟨Z557,(R (R Z1347 u59 59) u155 155),(R Z2033 u8 8),(R u122 Z3093 122)⟩,⟨(R u71 Z714 71),Z1482,Z2266,Z3424⟩,⟨Z929,(R Z1635 u95 95),Z2450,Z3868⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4124,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),Z1889,Z2806⟩,⟨Z592,Z1385,(R u42 Z2124 42),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z775,Z1502,(R (R Z2327 u105 105) u125 125),Z3498⟩,⟨Z978,(R u65 Z1679 65),(R u57 Z2505 57),Z4032⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),Z4144,(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,Z1200,(R u70 Z1938 70),Z2843⟩,⟨(R Z628 u69 69),Z1408,(R (R (R Z2217 u105 105) u111 111) u123 123),(R Z3311 u120 120)⟩,⟨(R u65 Z830 65),Z1532,(R u42 Z2346 42),Z3613⟩,⟨Z1019,Z1754,Z2647,Z4051⟩⟩⟩,⟨⟨⟨⟨Z187,Z4080,Z187,Z187⟩,(R u6 Z1069 6),Z1800,Z2707⟩,⟨Z519,(R (R Z1295 u58 58) u154 154),(R u71 Z1991 71),(R u57 Z2927 57)⟩,⟨(R u70 Z679 70),(R Z1449 u157 157),(R u42 Z2237 42),Z3378⟩,⟨Z905,Z1587,Z2392,Z3750⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4100,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,Z1849,(R u56 Z2755 56)⟩,⟨Z562,(R (R (R Z1371 u89 89) u95 95) u123 123),(R (R Z2060 u72 72) u120 120),Z3178⟩,⟨Z745,Z1486,(R Z2271 u106 106),Z3441⟩,⟨Z937,Z1639,(R (R Z2461 u64 64) u176 176),Z4018⟩⟩,⟨⟨⟨(R u42 Z425 42),Z4129,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u71 Z1152 71),(R Z1900 u69 69),(R u56 Z2810 56)⟩,⟨(R Z604 u5 5),Z1389,(R (R (R u42 Z2142 42) u58 58) u170 170),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨Z784,Z1510,Z2332,Z3517⟩,⟨Z989,(R u42 Z1698 42),Z2613,Z4038⟩⟩,⟨⟨⟨Z480,(R (R Z4148 u50 50) u114 114),Z480,Z480⟩,(R u57 Z1220 57),(R u70 Z1946 70),Z2847⟩,⟨(R u6 Z641 6),Z1412,(R (R Z2221 u111 111) u123 123),(R Z3316 u120 120)⟩,⟨Z856,Z1537,Z2358,Z3641⟩,⟨Z1032,(R Z1769 u3 3),Z2655,(R (R Z4056 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4063,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1041,Z1778,(R u56 Z2666 56)⟩,⟨⟨(R Z496 u3 3),Z4156,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1231 57),Z1952,(R Z2855 u120 120)⟩,⟨(R u6 Z650 6),Z1419,(R u42 Z2226 42),Z3321⟩,⟨Z876,Z1543,Z2371,Z3651⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4085,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R Z1824 u164 164),(R (R Z2726 u61 61) u181 181)⟩,⟨Z528,Z1333,(R Z2005 u111 111),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u7 Z695 7),Z1462,Z2243,Z3386⟩,⟨Z916,(R (R Z1610 u64 64) u160 160),Z2399,Z3773⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4106 u50 50) u114 114),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1122 7),(R Z1874 u5 5),(R Z2778 u50 50)⟩,⟨Z574,Z1377,(R u57 (R u42 Z2072 42) 57),(R u122 Z3196 122)⟩,⟨Z755,Z1492,(R (R Z2299 u61 61) u173 173),Z3470⟩,⟨(R Z950 u67 67),(R u1 Z1650 1),(R Z2484 u111 111),Z4024⟩⟩,⟨⟨⟨(R u42 Z440 42),Z4134,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u56 Z1172 56),(R u6 Z1918 6),(R u56 Z2815 56)⟩,⟨Z613,Z1395,Z2185,Z3293⟩,⟨(R u1 Z802 1),Z1516,Z2337,Z3550⟩,⟨Z999,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2626,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4069,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1051 u69 69),Z1786,Z2683⟩,⟨⟨Z504,Z4166,Z504,Z504⟩,Z1269,(R u7 Z1967 7),(R u56 Z2863 56)⟩,⟨(R u70 Z661 70),Z1427,Z2230,Z3351⟩,⟨(R (R Z895 u66 66) u114 114),Z1547,Z2384,Z3666⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4092,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),Z1833,Z2742⟩,⟨(R Z553 u140 140),(R (R Z1344 u59 59) u155 155),(R u56 Z2023 56),(R u122 Z3090 122)⟩,⟨(R u7 Z703 7),(R (R Z1479 u89 89) u125 125),Z2257,Z3415⟩,⟨Z925,Z1631,Z2435,Z3825⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4111,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1129 7),Z1883,(R (R Z2801 u114 114) u120 120)⟩,⟨Z579,Z1381,(R u57 Z2080 57),(R Z3208 u125 125)⟩,⟨(R Z763 u8 8),Z1497,(R (R (R Z2323 u105 105) u111 111) u125 125),Z3489⟩,⟨(R Z975 u148 148),(R u1 Z1659 1),(R u57 Z2499 57),Z4029⟩⟩,⟨⟨⟨Z459,(R (R Z4140 u50 50) u114 114),Z459,Z459⟩,(R Z1184 u8 8),(R u6 Z1924 6),Z2823⟩,⟨Z622,Z1404,(R (R Z2194 u59 59) u171 171),Z3300⟩,⟨(R u1 Z811 1),Z1520,(R u42 Z2342 42),Z3602⟩,⟨Z1003,Z1749,(R (R Z2644 u113 113) u123 123),Z4048⟩⟩⟩,⟨⟨⟨⟨Z161,Z4075,Z161,Z161⟩,(R u6 Z1063 6),(R Z1797 u67 67),(R (R Z2696 u114 114) u120 120)⟩,⟨Z512,(R (R Z1292 u58 58) u154 154),(R u7 Z1977 7),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u70 Z673 70),Z1433,(R u42 Z2234 42),Z3373⟩,⟨Z900,Z1553,Z2388,Z3696⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4096,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1100 70),Z1842,(R (R Z2751 u113 113) u125 125)⟩,⟨Z558,(R (R Z1348 u59 59) u155 155),Z2038,Z3096⟩,⟨(R u71 Z717 71),Z1483,Z2267,Z3425⟩,⟨Z931,(R Z1636 u95 95),(R (R Z2456 u64 64) u176 176),Z4015⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z4125 u50 50) u114 114),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1142 71),Z1890,(R u56 Z2807 56)⟩,⟨Z599,Z1386,(R (R (R u42 Z2138 42) u58 58) u170 170),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z777,Z1505,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3500⟩,⟨Z983,(R (R Z1687 u105 105) u113 113),(R u57 Z2506 57),Z4033⟩⟩,⟨⟨⟨Z474,Z4145,Z474,Z474⟩,(R (R Z1212 u72 72) u120 120),(R u70 Z1940 70),Z2844⟩,⟨Z633,Z1409,(R (R Z2218 u105 105) u111 111),(R Z3312 u120 120)⟩,⟨(R (R Z840 u89 89) u113 113),Z1533,(R u42 Z2348 42),Z3632⟩,⟨Z1022,Z1760,(R u56 Z2652 56),Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4081,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),Z1804,Z2713⟩,⟨(R Z521 u67 67),Z1312,(R u71 Z1994 71),(R u57 Z2928 57)⟩,⟨Z682,(R (R Z1450 u61 61) u157 157),(R u42 Z2238 42),Z3380⟩,⟨Z907,Z1589,Z2393,Z3754⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4101,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,Z1850,(R u56 Z2756 56)⟩,⟨Z563,(R (R Z1373 u95 95) u123 123),(R (R Z2061 u72 72) u120 120),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z746,Z1487,(R Z2275 u106 106),Z3443⟩,⟨Z939,Z1640,Z2473,Z4019⟩⟩,⟨⟨⟨(R u42 Z431 42),Z4130,(R u42 Z431 42),(R u42 Z431 42)⟩,(R u71 Z1155 71),(R Z1901 u69 69),(R u56 Z2811 56)⟩,⟨(R Z606 u5 5),Z1390,(R (R (R u42 Z2143 42) u58 58) u170 170),(R (R (R (R Z3260 u95 95) u111 111) u123 123) u125 125)⟩,⟨(R Z786 u72 72),Z1511,Z2333,Z3519⟩,⟨Z990,(R u42 Z1704 42),(R (R Z2615 u59 59) u179 179),Z4039⟩⟩,⟨⟨⟨Z484,(R (R Z4150 u50 50) u114 114),Z484,Z484⟩,(R u57 Z1223 57),(R u70 Z1947 70),Z2849⟩,⟨(R u6 Z642 6),Z1413,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3317⟩,⟨(R (R Z868 u2 2) u50 50),Z1538,Z2359,Z3642⟩,⟨Z1034,Z1773,Z2656,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4064,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1043,Z1780,Z2667⟩,⟨⟨(R Z500 u3 3),Z4157,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u57 Z1232 57),Z1958,(R Z2856 u120 120)⟩,⟨(R u6 Z651 6),Z1420,(R u42 Z2227 42),Z3323⟩,⟨Z882,Z1544,(R Z2380 u106 106),Z3661⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4088,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1086 70),(R Z1825 u164 164),Z2729⟩,⟨(R Z550 u140 140),Z1334,Z2011,(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨(R u7 Z697 7),(R (R (R Z1476 u89 89) u95 95) u125 125),Z2254,Z3388⟩,⟨(R Z919 u3 3),(R (R Z1612 u64 64) u160 160),Z2401,Z3816⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4107,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1124 7),(R Z1875 u5 5),Z2787⟩,⟨Z576,Z1378,(R u57 (R u42 Z2074 42) 57),(R u122 Z3197 122)⟩,⟨Z758,Z1493,(R (R Z2301 u61 61) u173 173),Z3472⟩,⟨Z951,(R u1 Z1653 1),(R Z2485 u111 111),(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4135,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u56 Z1176 56),(R u6 Z1920 6),Z2817⟩,⟨Z616,Z1396,Z2188,Z3294⟩,⟨(R u1 Z804 1),Z1517,Z2339,Z3581⟩,⟨Z1000,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2639,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4070 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1053 u69 69),Z1789,Z2693⟩,⟨⟨Z506,Z4167,Z506,Z506⟩,Z1275,(R u7 Z1968 7),(R u56 Z2866 56)⟩,⟨(R u70 Z664 70),Z1428,Z2231,Z3352⟩,⟨(R (R Z896 u66 66) u114 114),Z1549,Z2385,Z3670⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4093,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1095 70),Z1834,(R (R Z2747 u113 113) u125 125)⟩,⟨Z554,(R (R Z1345 u59 59) u155 155),(R u56 Z2025 56),(R u122 Z3091 122)⟩,⟨(R u7 Z704 7),(R (R (R Z1480 u89 89) u95 95) u125 125),Z2258,Z3417⟩,⟨Z926,Z1633,Z2437,Z3854⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4112,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),Z1884,(R (R Z2802 u114 114) u120 120)⟩,⟨Z580,Z1382,(R u57 Z2081 57),Z3211⟩,⟨Z771,Z1499,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3491⟩,⟨(R Z976 u148 148),(R u65 Z1670 65),(R u57 Z2502 57),Z4030⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z4141,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,Z1191,(R u6 Z1925 6),Z2824⟩,⟨Z625,Z1406,(R (R Z2195 u59 59) u171 171),Z3306⟩,⟨(R u65 Z821 65),Z1522,Z2343,Z3606⟩,⟨Z1004,Z1751,(R Z2645 u123 123),Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4076,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1065 6),(R Z1798 u67 67),(R (R Z2699 u114 114) u120 120)⟩,⟨Z513,(R (R Z1293 u58 58) u154 154),(R u7 Z1978 7),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R u70 Z674 70),Z1434,(R u42 Z2235 42),Z3375⟩,⟨Z902,Z1555,Z2389,Z3746⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4097,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1102 70),Z1847,(R (R Z2752 u113 113) u125 125)⟩,⟨Z560,Z1356,Z2042,(R Z3103 u123 123)⟩,⟨(R u71 Z723 71),Z1484,Z2268,Z3427⟩,⟨Z933,(R Z1637 u95 95),(R (R Z2458 u64 64) u176 176),Z4016⟩⟩,⟨⟨⟨Z421,Z4126,Z421,Z421⟩,(R u71 Z1146 71),Z1892,(R u56 Z2808 56)⟩,⟨(R Z601 u5 5),Z1387,(R (R (R u42 Z2140 42) u58 58) u170 170),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z778,Z1508,Z2329,Z3501⟩,⟨Z984,Z1693,(R Z2511 u50 50),Z4034⟩⟩,⟨⟨⟨Z477,Z4146,Z477,Z477⟩,(R (R Z1213 u72 72) u120 120),(R u70 Z1941 70),Z2845⟩,⟨(R u6 Z635 6),Z1410,(R (R (R Z2219 u105 105) u111 111) u123 123),(R Z3314 u120 120)⟩,⟨Z845,Z1535,Z2353,Z3635⟩,⟨(R Z1025 u5 5),Z1763,(R u56 Z2653 56),Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4082,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1073 6),Z1806,(R (R Z2721 u61 61) u181 181)⟩,⟨(R Z522 u67 67),(R u122 Z1315 122),(R u71 Z1997 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z686,(R (R Z1451 u61 61) u157 157),(R u42 Z2239 42),Z3382⟩,⟨Z909,Z1590,Z2394,Z3756⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4103,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1116 7),Z1851,(R u56 Z2757 56)⟩,⟨Z564,(R (R (R Z1374 u89 89) u95 95) u123 123),(R (R Z2062 u72 72) u120 120),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z749,Z1488,Z2276,Z3445⟩,⟨Z942,(R u1 Z1644 1),Z2477,Z4020⟩⟩,⟨⟨⟨Z433,Z4131,Z433,Z433⟩,(R Z1158 u95 95),Z1905,(R u56 Z2812 56)⟩,⟨Z609,Z1391,Z2170,(R (R (R Z3261 u95 95) u111 111) u125 125)⟩,⟨(R Z787 u72 72),Z1512,(R u42 Z2334 42),Z3524⟩,⟨Z995,(R (R Z1716 u2 2) u50 50),(R (R Z2616 u59 59) u179 179),Z4040⟩⟩,⟨⟨⟨Z490,(R (R Z4151 u50 50) u114 114),Z490,Z490⟩,(R u57 Z1225 57),(R u70 Z1949 70),Z2850⟩,⟨(R u6 Z644 6),Z1414,Z2223,Z3318⟩,⟨(R (R Z870 u2 2) u50 50),Z1539,Z2363,Z3644⟩,⟨Z1035,Z1774,Z2657,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4067,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1045,Z1783,Z2681⟩,⟨⟨Z501,Z4160,Z501,Z501⟩,(R u57 Z1234 57),(R u7 Z1962 7),(R Z2857 u120 120)⟩,⟨(R u6 Z653 6),Z1421,Z2228,Z3327⟩,⟨(R Z892 u66 66),Z1545,(R Z2381 u106 106),Z3663⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4089,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),Z1828,Z2730⟩,⟨(R Z551 u140 140),Z1336,(R u56 Z2017 56),Z3052⟩,⟨(R u7 Z700 7),(R (R (R Z1477 u89 89) u95 95) u125 125),Z2255,Z3390⟩,⟨(R Z921 u3 3),(R (R Z1613 u64 64) u160 160),Z2404,Z3817⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4108,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1126 7),Z1880,Z2788⟩,⟨Z577,Z1379,(R u57 Z2076 57),Z3198⟩,⟨(R Z760 u8 8),Z1494,(R (R Z2302 u61 61) u173 173),Z3473⟩,⟨(R Z972 u148 148),(R u1 Z1655 1),(R Z2486 u111 111),Z4026⟩⟩,⟨⟨⟨Z448,Z4138,Z448,Z448⟩,(R u56 Z1178 56),(R u6 Z1921 6),Z2820⟩,⟨Z618,Z1402,(R (R Z2191 u59 59) u171 171),Z3296⟩,⟨(R u1 Z806 1),Z1518,(R u42 Z2340 42),Z3586⟩,⟨Z1001,Z1746,(R (R Z2641 u113 113) u123 123),Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4071,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1057,(R Z1794 u67 67),(R (R Z2694 u114 114) u120 120)⟩,⟨Z507,Z1286,(R u7 Z1973 7),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u70 Z667 70),Z1429,Z2232,Z3353⟩,⟨(R (R Z897 u66 66) u114 114),Z1550,Z2386,Z3689⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4094,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),Z1837,(R (R Z2748 u113 113) u125 125)⟩,⟨Z555,(R (R Z1346 u59 59) u155 155),(R u56 Z2028 56),(R u122 Z3092 122)⟩,⟨(R u7 Z706 7),Z1481,Z2259,Z3422⟩,⟨Z928,(R Z1634 u95 95),Z2444,Z3866⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4123,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1132 u151 151),Z1886,(R (R Z2805 u114 114) u120 120)⟩,⟨Z590,Z1384,(R u42 Z2121 42),Z3231⟩,⟨Z772,Z1500,(R (R Z2326 u111 111) u125 125),Z3495⟩,⟨(R Z977 u148 148),(R u65 Z1673 65),(R u57 Z2503 57),Z4031⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z4142,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,Z1194,(R u70 Z1935 70),Z2832⟩,⟨(R Z627 u69 69),Z1407,Z2205,Z3309⟩,⟨(R u65 Z824 65),Z1523,Z2345,Z3610⟩,⟨Z1013,Z1752,(R (R Z2646 u113 113) u123 123),Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4077,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1067 6),Z1799,Z2700⟩,⟨Z516,(R (R Z1294 u58 58) u154 154),(R u71 Z1988 71),(R u57 Z2926 57)⟩,⟨(R u70 Z677 70),Z1439,(R u42 Z2236 42),Z3376⟩,⟨Z903,Z1560,Z2390,Z3749⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4099,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),Z1848,Z2753⟩,⟨Z561,(R (R (R Z1370 u89 89) u95 95) u123 123),Z2048,Z3158⟩,⟨Z739,Z1485,Z2269,Z3430⟩,⟨Z935,(R Z1638 u95 95),(R (R Z2460 u64 64) u176 176),Z4017⟩⟩,⟨⟨⟨Z424,Z4127,Z424,Z424⟩,(R u71 Z1148 71),Z1895,(R u56 Z2809 56)⟩,⟨(R Z602 u5 5),Z1388,(R (R (R u42 Z2141 42) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z781,Z1509,(R u42 Z2330 42),Z3505⟩,⟨Z986,(R u42 Z1695 42),Z2594,Z4035⟩⟩,⟨⟨⟨Z478,(R (R Z4147 u50 50) u114 114),Z478,Z478⟩,(R (R Z1214 u72 72) u120 120),(R u70 Z1944 70),Z2846⟩,⟨(R u6 Z638 6),Z1411,(R (R Z2220 u105 105) u123 123),(R Z3315 u120 120)⟩,⟨Z847,Z1536,Z2357,Z3637⟩,⟨(R Z1027 u5 5),(R Z1768 u3 3),(R u56 Z2654 56),Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4083 u50 50) u114 114),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),Z1817,(R (R Z2722 u61 61) u181 181)⟩,⟨(R Z526 u67 67),(R Z1316 u89 89),(R u71 Z2000 71),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R u7 Z691 7),(R (R Z1453 u61 61) u157 157),Z2240,Z3384⟩,⟨Z911,Z1595,Z2396,Z3757⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4104,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1118 7),Z1852,(R u56 Z2767 56)⟩,⟨Z568,Z1375,(R u57 (R u42 Z2067 42) 57),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z751,Z1490,Z2280,Z3446⟩,⟨(R Z945 u67 67),(R u1 Z1647 1),(R Z2482 u111 111),Z4022⟩⟩,⟨⟨⟨(R u42 Z434 42),Z4132,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1163,(R u6 Z1914 6),(R u56 Z2813 56)⟩,⟨Z610,Z1393,Z2181,(R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125)⟩,⟨(R u1 Z795 1),Z1513,(R u42 Z2335 42),Z3545⟩,⟨Z996,Z1720,(R (R Z2618 u59 59) u179 179),(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨⟨Z493,(R (R Z4152 u50 50) u114 114),Z493,Z493⟩,(R u57 Z1226 57),(R u70 Z1950 70),(R Z2853 u120 120)⟩,⟨(R u6 Z647 6),Z1415,(R u42 Z2224 42),Z3319⟩,⟨Z872,Z1540,Z2365,Z3645⟩,⟨Z1037,Z1775,(R u56 Z2664 56),Z4061⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
