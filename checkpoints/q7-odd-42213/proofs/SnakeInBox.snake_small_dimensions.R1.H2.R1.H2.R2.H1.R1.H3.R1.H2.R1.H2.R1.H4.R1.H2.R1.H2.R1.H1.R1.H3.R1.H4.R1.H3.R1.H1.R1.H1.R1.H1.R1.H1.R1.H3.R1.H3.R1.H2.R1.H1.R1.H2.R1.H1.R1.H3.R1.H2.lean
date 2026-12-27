import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2732746 : Store4 := (node (node (node (node (node (lf 155653) (lf 1450033) (lf 139103322218701) (lf 3293467)) (node (lf 112711552966797) (lf 16845856923) (lf 1603340847750348836) (lf 3277139)) (node (lf 121508719730843) (lf 1695949) (lf 16040911055) (lf 92368640737296)) (node (lf 1035920284480454790) (lf 1728659) (lf 17114816699) (lf 136351522422836))) (node (node (lf 4630585349) (lf 3557187603) (lf 12913288357932669026382) (lf 3195179)) (node (lf 7674638256168252833928) (lf 8523341871) (lf 131407277777095) (lf 3539297)) (node (lf 999903581619568782) (lf 7315628109) (lf 17248919729) (lf 117658213859356)) (node (lf 128105521160357) (lf 1761367) (lf 1153060608667254972) (lf 136353804124246))) (node (node (lf 2617434119) (lf 103916265447589) (lf 17114587351) (lf 3424567)) (node (lf 1237015) (lf 6778626117) (lf 15638241449) (lf 3211631)) (node (lf 1351717) (lf 7449731143) (lf 2056419) (lf 15033720928)) (node (lf 1925307) (lf 136904298930391) (lf 141304359002337) (lf 15435915366))) (node (node (lf 2751537157) (lf 170428463366166) (lf 9445746397716005191888) (lf 3211591)) (node (lf 1270064574820999186) (lf 127008023109831) (lf 13429788191944845393964) (lf 3187075)) (node (lf 6641602578041397330052) (lf 12396644407632502292496) (lf 136904835801273) (lf 117659019165736)) (node (lf 8707709976289488437388) (lf 68725718605853) (lf 3326211) (lf 8707709976289488437388)))) (node (node (node (lf 1204357) (lf 3288702993) (lf 14832738461) (lf 3522845)) (node (lf 13892722831) (lf 139100906021021) (lf 1062977070778040516) (lf 3490135)) (node (lf 8117288054694580748428) (lf 1695939) (lf 16040714415) (lf 123154966773776)) (node (lf 26940786647049) (lf 14832836819) (lf 68727732019293) (lf 15033983072))) (node (node (lf 11074084997) (lf 12148170899) (lf 15101321435) (lf 3178801)) (node (lf 10134659219) (lf 17114325167) (lf 1071984270166999238) (lf 3457381)) (node (lf 15100813469) (lf 14832738501) (lf 1153052362330144944) (lf 10469859356)) (node (lf 8560118005452542083208) (lf 1540282755446259734) (lf 1720444884832075838) (lf 126458870415456))) (node (node (lf 13355786375) (lf 846777897163571364) (lf 1585320401457348688) (lf 3359035)) (node (lf 5838659591) (lf 15369609413) (lf 893035) (lf 3342703)) (node (lf 55528088969221) (lf 16040730831) (lf 1859763) (lf 15436374118)) (node (lf 3288702989) (lf 6376104027) (lf 17249050873) (lf 139653412798566))) (node (node (lf 335881) (lf 16644513960) (lf 9445746397715736690848) (lf 3424585)) (node (lf 14698127515) (lf 963883583311200390) (lf 16980484301) (lf 3416479)) (node (lf 1368103) (lf 15101206733) (lf 136904768684216) (lf 11275165736)) (node (lf 7449485359) (lf 68725718491165) (lf 3457285) (lf 7449485359)))) (node (node (node (lf 1335431) (lf 11879702673) (lf 53332690034775) (lf 3227943)) (node (lf 13892968591) (lf 139100905906333) (lf 1062977070777794724) (lf 3211615)) (node (lf 8117414157133615890572) (lf 1053962173398220994) (lf 9372022478413690945710) (lf 136349106503696)) (node (lf 101716168335525) (lf 14832836805) (lf 1711436586065690716) (lf 16644595832))) (node (node (lf 11074183301) (lf 169328347856932) (lf 140202833862863) (lf 3375413)) (node (lf 99516339626131) (lf 2621502) (lf 1071983720075411622) (lf 3408231)) (node (lf 303139) (lf 14832738445) (lf 1153051262549885104) (lf 11274616867)) (node (lf 1433773) (lf 122609976533143) (lf 140204578824415) (lf 138553498501216))) (node (node (lf 13356032135) (lf 846777897163456660) (lf 141302345490653) (lf 3408193)) (node (lf 14429642899) (lf 1630279) (lf 1941739) (lf 3252619)) (node (lf 99517413531813) (lf 13893165199) (lf 3080313) (lf 16643981347)) (node (lf 11879686309) (lf 14967087323) (lf 1157564759124410592) (lf 16913358972))) (node (node (lf 1155085) (lf 12819341499) (lf 15504023779) (lf 3162443)) (node (lf 981886983818403986) (lf 5436399625) (lf 130307497500845) (lf 3539325)) (node (lf 56627600613383) (lf 1008921229322190992) (lf 8389615707) (lf 139649252048936)) (node (lf 11879702695) (lf 139103322218715) (lf 3383707) (lf 11879702695)))) (node (node (node (lf 873787397950718084) (lf 797232803100295312) (lf 69825498701903) (lf 3424553)) (node (lf 7674566190327676371080) (lf 516155) (lf 1612349146651181094) (lf 3440993)) (node (lf 14966595727) (lf 7315529805) (lf 16040927441) (lf 10940022812)) (node (lf 101716168335497) (lf 120960776290452) (lf 1153060609606910172) (lf 125358687682646))) (node (node (lf 1105927) (lf 103916265447603) (lf 14967070935) (lf 3506485)) (node (lf 10537312389) (lf 1630403) (lf 16712016103) (lf 3539303)) (node (lf 1351843) (lf 5436465223) (lf 811091) (lf 1597603)) (node (lf 1433763) (lf 999917878962077846) (lf 1153061708313116862) (lf 15772450916))) (node (node (lf 73735) (lf 4228177943) (lf 141302345490593) (lf 3522881)) (node (lf 18790662152) (lf 5839052807) (lf 1941613) (lf 3449251)) (node (lf 125905424130181) (lf 1712209) (lf 3080313) (lf 17046683683)) (node (lf 11611185293) (lf 9224371956933029675162) (lf 3227907) (lf 139654620758136))) (node (node (lf 95118293082253) (lf 12819325107) (lf 1603340847750594628) (lf 3293515)) (node (lf 156136825397260) (lf 180324605132808) (lf 69826438291503) (lf 3441023)) (node (lf 96218610196615) (lf 6107586579) (lf 17114833147) (lf 125356405981236)) (node (lf 16040452263) (lf 139103053766813) (lf 3473689) (lf 16040452263))))) (node (node (node (node (lf 155655) (lf 3288719401) (lf 123709890863261) (lf 3326235)) (node (lf 918828892453707908) (lf 9224227824150620029082) (lf 125909316706469) (lf 3359063)) (node (lf 103914654638229) (lf 1679555) (lf 16040911023) (lf 98965710602256)) (node (lf 1035923583015338118) (lf 14698602707) (lf 16846119099) (lf 138550545711156))) (node (node (lf 4630814725) (lf 483379) (lf 12913288357382577635406) (lf 3244331)) (node (lf 1204243) (lf 8523341883) (lf 128108608413863) (lf 3375461)) (node (lf 999903581619536014) (lf 14027432133) (lf 17248886961) (lf 123155772080156)) (node (lf 128104447385737) (lf 1540282755446358086) (lf 2089087) (lf 138552827412566))) (node (node (lf 4764917767) (lf 103916265447573) (lf 17114587343) (lf 3473719)) (node (lf 188435) (lf 5167947781) (lf 136904835899561) (lf 3244399)) (node (lf 29140078370853) (lf 7449862223) (lf 2056403) (lf 15301640227)) (node (lf 1053944579064430754) (lf 16711950553) (lf 17249067257) (lf 15772467302))) (node (node (lf 2751602697) (lf 136901614280873) (lf 8302034753247350751392) (lf 3227975)) (node (lf 1270064576834265106) (lf 118211393151111) (lf 16980484325) (lf 3219847)) (node (lf 8412490009117514285188) (lf 15101206735) (lf 140754200363224) (lf 123156577386536)) (node (lf 1433647) (lf 68725987057741) (lf 3350935) (lf 1433647)))) (node (node (node (lf 1335429) (lf 3288670225) (lf 16980353181) (lf 3227941)) (node (lf 11745222791) (lf 103915996946589) (lf 1062977070778040484) (lf 3539287)) (node (lf 8117414157133615939732) (lf 1794255) (lf 140203773452495) (lf 125353990062096)) (node (lf 1333088032240467976) (lf 14564352197) (lf 1711436586065690716) (lf 15302418532))) (node (node (lf 13221568645) (lf 12550824083) (lf 123710025162959) (lf 3211569)) (node (lf 10403094675) (lf 139650796044462) (lf 1071984270166999206) (lf 3506533)) (node (lf 15100813457) (lf 15906480325) (lf 1071986469257216176) (lf 15771861020)) (node (lf 8560118009301034123400) (lf 122610110881991) (lf 1720444884831944766) (lf 15033262176))) (node (node (lf 13355835527) (lf 846777897163571348) (lf 193520556818524) (lf 3391803)) (node (lf 712727) (lf 13758931077) (lf 909419) (lf 3482023)) (node (lf 55528894341157) (lf 14027448463) (lf 1728691) (lf 1925155)) (node (lf 7315267629) (lf 8255152219) (lf 141304224751841) (lf 16643981419))) (node (node (lf 92918464454791) (lf 1531963) (lf 9445746396616225063072) (lf 3457353)) (node (lf 12550627475) (lf 1035941177349128326) (lf 16980484269) (lf 3441021)) (node (lf 3154452519) (lf 123709085556881) (lf 1153058409375531192) (lf 15771959336)) (node (lf 4228243495) (lf 12839366271999406604316) (lf 3482023) (lf 4228243495)))) (node (node (node (lf 1597575) (lf 11879686313) (lf 69825498701915) (lf 3309863)) (node (lf 927837190414786694) (lf 851282596235411612) (lf 1892455) (lf 3318163)) (node (lf 10805797007) (lf 1679437) (lf 16040960233) (lf 138548129792016)) (node (lf 92919941079177) (lf 14564237461) (lf 208915598770268) (lf 16913031292))) (node (node (lf 13221666949) (lf 20669964338) (lf 15101321423) (lf 3391797)) (node (lf 10537312403) (lf 21475344432) (lf 15638257893) (lf 3424615)) (node (lf 319523) (lf 15906480269) (lf 1007715) (lf 11275624488)) (node (lf 1417379) (lf 999917878962176198) (lf 1153061709118554334) (lf 139653010145376))) (node (node (lf 7305658333200028598407) (lf 4228276263) (lf 123710025212065) (lf 3440961)) (node (lf 14429642887) (lf 5839118407) (lf 1958123) (lf 3375481)) (node (lf 125905692598437) (lf 16040845519) (lf 3080313) (lf 16644333688)) (node (lf 12685025453) (lf 14832853203) (lf 3162371) (lf 17046683755))) (node (node (lf 42334217805837) (lf 12685107379) (lf 8634112179769926238370) (lf 3195211)) (node (lf 1286173) (lf 5436383241) (lf 9298226494919463764140) (lf 3359103)) (node (lf 6912598055) (lf 1728595) (lf 8389615675) (lf 13087703092)) (node (lf 12819243183) (lf 123709890977949) (lf 3375385) (lf 12819243183)))) (node (node (node (lf 1089541) (lf 1466419) (lf 69825364451415) (lf 3457321)) (node (lf 7674638247921714299016) (lf 8523341883) (lf 1612345298024710182) (lf 3473761)) (node (lf 12819062935) (lf 5436448781) (lf 17248936113) (lf 92369446043676)) (node (lf 128105521160359) (lf 118761350267028) (lf 1153060609606910140) (lf 126458199326806))) (node (node (lf 1543577607) (lf 101716973740197) (lf 17114587355) (lf 3522869)) (node (lf 12147990677) (lf 1728707) (lf 15638257833) (lf 3178861)) (node (lf 1368227) (lf 6376005711) (lf 811059) (lf 14362001443)) (node (lf 1532079) (lf 999917328870719638) (lf 1148555359906676926) (lf 136354743648356))) (node (node (lf 2751537159) (lf 170428463464486) (lf 141302345474209) (lf 3547567)) (node (lf 18790662152) (lf 56630687948871) (lf 68726792429645) (lf 3473785)) (node (lf 99517413499013) (lf 6510223439) (lf 141303956185305) (lf 17046986878)) (node (lf 15906218149) (lf 1810525) (lf 3252619) (lf 139654889193596))) (node (node (lf 112710479126669) (lf 12819325083) (lf 1603340847750594596) (lf 3342667)) (node (lf 88521223397525) (lf 180325276237832) (lf 13503516619794991923246) (lf 3539327)) (node (lf 127005338443943) (lf 1522266157846519826) (lf 16980599003) (lf 126455917625396)) (node (lf 16040583343) (lf 15101305037) (lf 3490073) (lf 16040583343))))) (node (node (node (node (lf 1161947396767268868) (lf 3288719377) (lf 139103322218653) (lf 3391773)) (node (lf 9731956871) (lf 103916399665309) (lf 128108474179749) (lf 3424599)) (node (lf 121508719763613) (lf 1794253) (lf 17114718415) (lf 13087408144)) (node (lf 1384489) (lf 14430134419) (lf 9372081034554964132026) (lf 139650057355316))) (node (node (lf 9592613182895642705925) (lf 417811) (lf 123710025195735) (lf 3309867)) (node (lf 1812127763) (lf 8523341871) (lf 127008828350631) (lf 3391845)) (node (lf 999903581216882830) (lf 14832771277) (lf 17248690353) (lf 125354795368476)) (node (lf 8560118009301034123428) (lf 1540282755446358038) (lf 69826438225983) (lf 139652339056726))) (node (node (lf 10134560903) (lf 101716973625493) (lf 1843297) (lf 3506487)) (node (lf 5838659603) (lf 6778560517) (lf 16712016041) (lf 3285391)) (node (lf 55528357437477) (lf 14027448519) (lf 2056371) (lf 15302156388)) (node (lf 1417261) (lf 136354476007638) (lf 141304358969569) (lf 136354877866086))) (node (node (lf 139273) (lf 12416614568) (lf 9445746397716005191840) (lf 3375433)) (node (lf 10537361555) (lf 127007486173319) (lf 15906676941) (lf 3375485)) (node (lf 8412526037914533249156) (lf 123709085573265) (lf 140754200363192) (lf 125355600674856)) (node (lf 3288719399) (lf 53332555702301) (lf 3416479) (lf 3288719399)))) (node (node (node (lf 1597573) (lf 11215841098488869093392) (lf 9298167940976811278492) (lf 3309861)) (node (lf 13892706439) (lf 139100905971885) (lf 1044961022799544484) (lf 3178845)) (node (lf 8117414157133615939724) (lf 1925327) (lf 140203773452463) (lf 126453501706256)) (node (lf 1333091880732508168) (lf 14832787653) (lf 208915598884972) (lf 15436636262))) (node (node (lf 11074117765) (lf 837768498751226002) (lf 140202833862871) (lf 3244337)) (node (lf 12013707411) (lf 21475344432) (lf 1044962122311188646) (lf 3539301)) (node (lf 123705863938193) (lf 13758931085) (lf 1153052362329948336) (lf 136349911810076)) (node (lf 8560118009301034107016) (lf 119311441649815) (lf 1720444884026638398) (lf 15772418144))) (node (node (lf 11208417415) (lf 828761849185206420) (lf 193520556818512) (lf 3350935)) (node (lf 5838659603) (lf 15369543813) (lf 876643) (lf 3359091)) (node (lf 55528894275589) (lf 14966972615) (lf 137454121795762) (lf 1335403)) (node (lf 7315234853) (lf 6376087635) (lf 17249050849) (lf 16644923512))) (node (node (lf 92918464454789) (lf 4228341787) (lf 1859683) (lf 3490121)) (node (lf 14698111123) (lf 5436399685) (lf 15906480301) (lf 3473789)) (node (lf 2751782919) (lf 14027432081) (lf 2056315) (lf 136350717116456)) (node (lf 7449468967) (lf 12839492372788972978204) (lf 3514795) (lf 7449468967)))) (node (node (node (lf 1335443) (lf 11879686289) (lf 53332690001999) (lf 3375401)) (node (lf 1187857) (lf 1135011022429847708) (lf 61029808136231) (lf 3375457)) (node (lf 12819112091) (lf 5436448837) (lf 17248936173) (lf 139647641436176)) (node (lf 101716705222823) (lf 14832672917) (lf 141304224768221) (lf 17047249022))) (node (node (lf 13221798021) (lf 169328347856932) (lf 17114603743) (lf 3424565)) (node (lf 12147925139) (lf 2621488) (lf 136904835916005) (lf 3457383)) (node (lf 417827) (lf 8707854109071898083468) (lf 1007699) (lf 12080021539)) (node (lf 1532077) (lf 999917878962176150) (lf 1153061709118554302) (lf 126459138850916))) (node (node (lf 1122313) (lf 4228276247) (lf 141302345490649) (lf 3473729)) (node (lf 117657878806662) (lf 6912860231) (lf 1925347) (lf 3408249)) (node (lf 99517145063557) (lf 16040714383) (lf 3080313) (lf 16912449571)) (node (lf 15906250925) (lf 16846135515) (lf 3187075) (lf 17047576702))) (node (node (lf 86321394720901) (lf 12685107355) (lf 1876069) (lf 3244363)) (node (lf 156136825397274) (lf 180325276237892) (lf 1957999) (lf 3383707)) (node (lf 6912532487) (lf 6107619411) (lf 8523833435) (lf 117659824472116)) (node (lf 12819226791) (lf 16980353243) (lf 3408153) (lf 12819226791)))) (node (node (node (lf 872488965) (lf 434227) (lf 69825364418639) (lf 3522857)) (node (lf 7674638256168252850316) (lf 516143) (lf 1612349146650951718) (lf 3490145)) (node (lf 14966841499) (lf 6241755205) (lf 15906709681) (lf 98966515908636)) (node (lf 128104447402121) (lf 120960373522580) (lf 1153060609606779068) (lf 14362173526))) (node (node (lf 2617319431) (lf 101716973740181) (lf 140202699579599) (lf 3359031)) (node (lf 12147925125) (lf 1859779) (lf 136904835915945) (lf 3309933)) (node (lf 1466531) (lf 7449747535) (lf 679987) (lf 14362632278)) (node (lf 1925295) (lf 15101272279) (lf 141304359002361) (lf 138553766936676))) (node (node (lf 2751537157) (lf 170428463464470) (lf 141302345441489) (lf 3178821)) (node (lf 2293768) (lf 56630687883271) (lf 68726792429613) (lf 3506553)) (node (lf 125906229502117) (lf 6510223437) (lf 141303956185273) (lf 98967321215016)) (node (lf 15906349229) (lf 68725987057755) (lf 3260675) (lf 15906349229))) (node (node (lf 112711552868493) (lf 16845889723) (lf 1603336999258325028) (lf 3178833)) (node (lf 103914386186381) (lf 180325276221448) (lf 13503584176538449985582) (lf 85771570872336)) (node (lf 127004935774343) (lf 1761491) (lf 16980598971) (lf 12080472116)) (node (lf 16040452239) (lf 16980386013) (lf 3522841) (lf 16040452239))))) (node (node (node (node (lf 1106053) (lf 3288703017) (lf 16980353229) (lf 3490077)) (node (lf 11745239183) (lf 139100906021045) (lf 130307497435301) (lf 3473751)) (node (lf 6936696433977169445004) (lf 1925325) (lf 17114718383) (lf 117657408552976)) (node (lf 26940786663461) (lf 14698569875) (lf 2072701) (lf 14362894422))) (node (node (lf 9463472261) (lf 12550840499) (lf 140202833862875) (lf 3326251)) (node (lf 5570224147) (lf 17114325179) (lf 131407143297191) (lf 3424613)) (node (lf 10805813393) (lf 15906513101) (lf 1153052362330144976) (lf 126454307012636)) (node (lf 8560081976655523119240) (lf 1540278906820018198) (lf 1720444884832075870) (lf 125359358771296))) (node (node (lf 11208302727) (lf 103915996881045) (lf 53332690051153) (lf 3522871)) (node (lf 188423) (lf 1459221259950268420) (lf 1925227) (lf 3309935)) (node (lf 55528894308389) (lf 14966989007) (lf 1859795) (lf 15435874339)) (node (lf 3288703013) (lf 1794139) (lf 17249067233) (lf 138553901154406))) (node (node (lf 2751602697) (lf 16644513972) (lf 9445746397716005126304) (lf 3408201)) (node (lf 12550643867) (lf 127008023044231) (lf 15906676909) (lf 3391869)) (node (lf 8412526040113556504708) (lf 14027448465) (lf 140754200232120) (lf 126455112319016)) (node (lf 4228259887) (lf 68725987057693) (lf 3449251) (lf 4228259887)))) (node (node (node (lf 1204359) (lf 11879702697) (lf 1826911) (lf 3326245)) (node (lf 113811198697607) (lf 139100905971869) (lf 1062975421309026468) (lf 3277149)) (node (lf 8117414155484147122316) (lf 1794243) (lf 140203773255855) (lf 15771762704)) (node (lf 1333091880732491784) (lf 14161584277) (lf 208915598884956) (lf 1597547))) (node (node (lf 13221601413) (lf 1482805) (lf 15101321431) (lf 3326257)) (node (lf 7748434236364146507923) (lf 21475344432) (lf 1071984270166769830) (lf 3359079)) (node (lf 1335331) (lf 15906611405) (lf 1153052362061512880) (lf 139648446742556)) (node (lf 10994736881380318609442) (lf 118211661586583) (lf 141304358985919) (lf 136354475212896))) (node (node (lf 13355901063) (lf 846776247694688404) (lf 193520556802128) (lf 3375425)) (node (lf 5838659591) (lf 1026932878448541828) (lf 1007723) (lf 3391859)) (node (lf 88253503491431971867082756) (lf 16040714439) (lf 2039929) (lf 1925283)) (node (lf 7315234829) (lf 6376087579) (lf 17249018081) (lf 16912449643))) (node (node (lf 92368171745412) (lf 11585104751532957909018) (lf 6913040483) (lf 3539273)) (node (lf 14698373275) (lf 4765294601) (lf 139104127590573) (lf 3506557)) (node (lf 6912548903) (lf 15101206673) (lf 8523849851) (lf 138549740404776)) (node (lf 7449600047) (lf 15101305051) (lf 3547567) (lf 7449600047)))) (node (node (node (lf 1597587) (lf 11879653521) (lf 69825498701911) (lf 3408169)) (node (lf 6493974569610265067656) (lf 1564735) (lf 1612349146651181126) (lf 3408225)) (node (lf 12819112087) (lf 6241787981) (lf 17248936169) (lf 10469269532)) (node (lf 128104984289447) (lf 120960776290500) (lf 139105067180253) (lf 123159664394326))) (node (node (lf 7231862348606289805445) (lf 20669964324) (lf 140202699612375) (lf 3473717)) (node (lf 99516339626117) (lf 1614019) (lf 128108608659625) (lf 3506535)) (node (lf 811043) (lf 1695823) (lf 1007667) (lf 12080930868)) (node (lf 1925293) (lf 972895731106496662) (lf 1153061709118423230) (lf 15301697636))) (node (node (lf 2751537159) (lf 3422871575) (lf 141302345490641) (lf 3506497)) (node (lf 2293782) (lf 6912925767) (lf 2056427) (lf 3424633)) (node (lf 125906229469349) (lf 8781650092566125265038) (lf 3080313) (lf 16912769148)) (node (lf 12684992677) (lf 16846151899) (lf 3195139) (lf 138555109113976))) (node (node (lf 112709673787525) (lf 16845873339) (lf 55531981545509) (lf 3260747)) (node (lf 1279072873654468620) (lf 1477224662940811272) (lf 69826438291535) (lf 3408255)) (node (lf 88859811084653856798556166) (lf 5839151123) (lf 8523833403) (lf 123157382692916)) (node (lf 11745419407) (lf 14832853149) (lf 3424537) (lf 11745419407)))) (node (node (node (lf 2483101701) (lf 3959857203) (lf 12913153249393756520526) (lf 3162411)) (node (lf 7674638256168252850312) (lf 1040447) (lf 128108608643271) (lf 3514795)) (node (lf 999887088542466190) (lf 7315497029) (lf 17248919761) (lf 13087506460)) (node (lf 101716705222821) (lf 120960776175764) (lf 1139548160517701820) (lf 15772336214))) (node (node (lf 4764803079) (lf 103915996995749) (lf 14967038159) (lf 3408183)) (node (lf 810733704834072708) (lf 1613893) (lf 16712016101) (lf 3342701)) (node (lf 1859747) (lf 6375989319) (lf 1666398938913718322) (lf 15033172003)) (node (lf 1532067) (lf 16711885015) (lf 17249067261) (lf 139653278580836))) (node (node (lf 73733) (lf 170427658059798) (lf 141302345375905) (lf 3227973)) (node (lf 1269787) (lf 12027736550504854511622) (lf 13429720636300764741676) (lf 3539321)) (node (lf 125906229436549) (lf 6510223377) (lf 141303956054201) (lf 13087604776)) (node (lf 15906218125) (lf 53332555816989) (lf 3293443) (lf 15906218125))) (node (node (lf 95118293049477) (lf 12550824091) (lf 13134568224772871192612) (lf 3227987)) (node (lf 121506572230797) (lf 1486246157188972620) (lf 17114718439) (lf 10939924496)) (node (lf 783718705347707014) (lf 1794259) (lf 17114816731) (lf 15772057652)) (node (lf 8781505959783715618958) (lf 15101304989) (lf 3244315) (lf 8781505959783715618958))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8a3eec2d70745 0x1a623efc2db082a 0x1f8e2fb87e18db2 0xa2c12847e58896) (w 0x9423f3c0b702b6 0x16aa3f4c0b702aa 0x14d42d547eb8ade 0x1a9637486a48fdb)) (q (w 0x17cc2f886830751 0x8ca3f8c0db0fdf 0x10f41d947f3843a 0x1fde37a86828feb) (w 0x14ec12f47f98cca 0x17b435a86450936 0xea434386890bd6 0x18f23fdc2d702de))) (q (q (w 0x1ffe2f987fd8dea 0x874400c0d704ba 0x201637486e69007 0x20262c588078d2e) (w 0x202e26d83e30896 0x35a406c5490955 0x150c2d9480f8196 0x138c01982ce9023)) (q (w 0x15ec2cc83970732 0x1fdc2f9481386fe 0x16ac29b825c902b 0x17b437c8645102f) (w 0x206634286890bce 0x206e21984290621 0x6240ec53d0749 0xe5c1cc80330166)))) (q (q (q (w 0x20862a18398903f 0x15e42cc48238b32 0x209e37a86f2904b 0x2092414c53d0465) (w 0x11bc24b482b8b7a 0x18163748604905b 0x155437986f50da5 0x20c63748650905f)) (q (w 0x1672419c6e30ce5 0x1bd434a48358af2 0x113441cc6f3106f 0x17c4366853e9077) (w 0x20f615481c28d9b 0x1a1a31ac6d90c69 0x122241fc6b50d96 0x20dc341484189c6))) (q (q (w 0x210e2f88630906f 0x195c422c69f0d39 0x21264188632908f 0x169a425c42f0769) (w 0x15e42cd484d8a6a 0x214614f85aa909f 0x193a429c17d00a5 0x170441a48558dea)) (q (w 0x21663fe864e90af 0x96a42dc1510385 0x87411a485d8c7a 0x218627185a090bf) (w 0x1b72303c5ed0c0d 0x218e34e85550bda 0xbfc31286930cf1 0x141c0e14865835e))))) (q (q (q (q (w 0x8a4125486789a6 0x2d400c4869816a 0x6bc2f1862690d7 0x18cc37486d48c4f) (w 0x21be42f855510db 0xe8a438c37d0731 0x14ec23e48738fda 0x21de147859c90eb)) (q (w 0xc4243cc2970565 0xaca43dc3f70812 0x18ca43ec44d108e 0x1e4400c487f8dd2) (w 0x13a42d047918ea6 0x220e07280189103 0x159242ac8550de5 0x1b6436b488584c6))) (q (q (w 0x154c444c653110f 0x1aba446c2b31117 0x15d42d5488f8dea 0x224e27185269123) (w 0x6ba44ac40108c1 0xff442b46258c4a 0x225e0be81aa90af 0x22661e883290621)) (q (w 0x3e244dc7ed0749 0x2164158489d87ce 0x17c431e825e913f 0x18d631a86ea9143) (w 0x228e1f3858f0466 0x1baa40fc87b103d 0x18d42c7487b8db2 0x21ae05e886a8c6b)))) (q (q (q (w 0xad2452c4f30a55 0x22641cc48a78402 0xb2c45248998736 0x6405e839b059a) (w 0x22a61be82b901a2 0xac2455c29f04b5 0x227c12d48ad8c9e 0x20c437348af853e)) (q (w 0x194a458c2b11063 0xe62459c6190db2 0x15322cac54d0b2a 0x20cc36048b58b06) (w 0xa8445bc4fb05fe 0xba41be881e9173 0x22ee028813b0572 0x17b437c868910e5))) (q (q (w 0x96c32086450bce 0x1a122f6c29f082e 0xe8c37c88738db2 0x17b429b853d10a2) (w 0x1b6433445ed882e 0xbec45fc699117b 0x16ca461c44d1183 0x1b6432048c58af2)) (q (w 0x16ac12d86418df2 0x188c36885d8918f 0xa340e148c9800a 0x233636c86189197) (w 0x232a467c3db0739 0x201c2c748cb850e 0x216e42d824c900f 0xe8a468c53308f5)))))) (q (q (q (q (q (w 0x17c442e48d3882e 0x3a41fc83d890bb 0x235611381c287f3 0x96a46bc29f0565) (w 0x87412d48d98a76 0xa2414881c291b7 0xa460a3847c8513 0xaaa46ec8390b55)) (q (w 0x237e091811f04f6 0x2ba2f0c5e30bc1 0x1a5c22545e38452 0x1a2634f868891c3) (w 0x1a5422548e38c8a 0x239e34185f111cb 0x15bc2c548e98746 0x23b642382b091d7))) (q (q (w 0x22c42c748ef8896 0x212642482b09163 0x13b418848f18466 0xae42978529068a) (w 0x112a47ac19511e7 0x7542934807900e 0xefc2b141d58a5e 0x23e6093809e91ef)) (q (w 0x23ee29381d509e5 0x15fc0e188f50ac9 0x14409d817f09ae 0x23f61a682e891eb) (w 0x7d415388f50b66 0x23d61d080510572 0x23fe0f8819502fd 0xae447a88fd0b71)))) (q (q (q (w 0x129c25183a100a2 0x23f62c081c291eb 0x14bc0ea85b303e2 0x1e7c1748345069a) (w 0x4ec15c88f511ee 0x23d625384a300a2 0x22ba480c8310b19 0x238c12f4903843a)) (q (w 0xba41a2852e91c7 0x5fc0f889058572 0x128c25380510276 0x242634f866c920f) (w 0x14448381951209 0x372483c4a3094e 0x17bc2fe490b8bea 0x372486c0dd0bfb))) (q (q (w 0x194c487c5e70bee 0x241a489c2b51223 0xed2483c4a311ee 0x1a417d49158872) (w 0x246606080da922f 0x241e25189070ac9 0x17662ed85d90009 0x13ca2edc7e501b9)) (q (w 0x1f96294852f064e 0x22d248dc06901b9 0x1a417c491d8706 0x248631386c8923f) (w 0x35a491c4d90a55 0x19a417a49258182 0x19a622786990bce 0x187230cc7e10c31))))) (q (q (q (q (w 0x17bc323461d8bde 0x1f8611480188c8f 0x70a493c24b0fd2 0xa2c142892982f6) (w 0x17be2f7863a9257 0x113a31dc8c9035d 0x170c3c248c9917e 0x188e31181ae925b)) (q (w 0xbfa497c53308f1 0xa140e146758cea 0x98c49389318516 0x92c0aa87e0924f) (w 0x20c42c947e184a2 0x24d62e1872e9267 0x135c2a2827710b5 0x216e1af871484ef))) (q (q (w 0x24de2e185c90fb5 0x17ae2f585f901b9 0x3a41ec49398cd6 0x24f62bf843b1277) (w 0x122a49fc05501b9 0x1ba42fa494189c6 0x1a9433349438c66 0x251e09380a0928b)) (q (w 0x1ba4a4c6a50c2d 0x75c12540298052 0x19ae365866a9297 0x14dc428494d8bf2) (w 0x17c431e86f31156 0xaca4a7c44d0d2a 0x39c14149518ca6 0x1a4032870092a7)))) (q (q (q (w 0x255e3f1844e92ab 0x15924acc4ef0915 0x17242b1495b8b92 0x257e29b85aa92bb) (w 0x1ffc06d49619156 0x174c002496384c2 0x1a40c545d38baa 0x259649c891e8bab)) (q (w 0x186a4b3c5f301b5 0x25ae2fc89698d96 0x874471c8e3074d 0x17bc11a496d8196) (w 0x23f626b88fc92df 0x25c609881350469 0x15fc4b9c43b0b75 0x179420788e092eb))) (q (q (w 0x4ec493817e91c3 0x25de06380da924f 0x194c4bcc6d90bed 0x25f62bc85b492f7) (w 0xba247fc13b11fd 0x260647b897f8572 0x7bc27d829b1241 0x8d2490c5a70b56)) (q (w 0x3724c1c0dd1286 0xf6c1cc498580be 0x26262e48906930f 0x8a41ce802b0031) (w 0x74c12681ad0a96 0x262e43587e102a2 0x15340aa83810031 0x262c46a886b049a))))))) (q (q (q (q (q (q (w 0xc2c1868927081a 0x9dc1df82e90602 0x5ec13187e10ad2 0x14443584a50946) (w 0x5fa13bc2b90276 0x235602887e18276 0x1a142f386f910a1 0x19447c87008d0b)) (q (w 0x23e62f885f301b6 0x18f2493c0cb0d06 0xe9c29e825f11f2 0x9340148295124e) (w 0x32c15c886b05a2 0x105c34283a88053 0x15142dd87710ade 0xd443b782d10052))) (q (q (w 0xae4174834d068a 0x239a014c7610196 0x105c1ce83a907b6 0x16ec00c8771006a) (w 0x9442a2854b0452 0x7c406580290496 0x23540d881bb03ea 0xefc3b082e9069a)) (q (w 0x128c0b482d10ad2 0x4ec028886b094e 0x262422282770572 0xe9c29e825e8053) (w 0x17b42e187708d0b 0x1dc2473c2d10ec2 0x15342dd821b115e 0xe6c194831107aa)))) (q (q (q (w 0xb841be88990732 0x129425381690572 0x40409048f98ed6 0x239a082c399020a) (w 0x157c0bf81f511f2 0x21ac0b489070052 0x9dc15c813b00a2 0x412014c4451312)) (q (w 0x150c2c285b90abe 0xd341858989094e 0x41602882b905d2 0x2294473c2cd0919) (w 0x15341c088f98032 0x8e41208295020a 0x21ac25284a70946 0x6ec0d889890276))) (q (q (w 0xc040f881f503ee 0x6f415c82e9068a 0x8a447c410580a2 0xc04435824d03ef) (w 0x23e615c82e9068a 0x64452c15f1149 0xc042a68381124f 0x8fc15c82e9068a)) (q (w 0x6f40f8810511f2 0x129c25289890362 0x23e609d80510946 0x1a0e31e86830d09) (w 0x17cc342c06901b5 0x23e42e185849317 0x262425181050aca 0xae4174830b0376))))) (q (q (q (q (w 0xa52082c051037a 0xb841df837d103e 0x14409d82b9020a 0x6f40dd81b11312) (w 0x113c1ac88a8820b 0x36c2fb85e70d32 0xed403483db0182 0xefc1be88990732)) (q (w 0x262425384a305c2 0xae409d805110d6 0x6f40f881b10052 0x128c2af89048053) (w 0x249a2f3c051094e 0x17de12582510452 0x14aa0fbc23b03ed 0xe041cd881f890e))) (q (q (w 0x93c452801902c6 0x128c2fb85e703ee 0x4ec43584a5094e 0x6c4222898904ee) (w 0xd14180810503e2 0x6f415c802905d2 0x25ec06d402980a2 0xa40bf4105856a)) (q (w 0x14409d844504ee 0xa7c45840299312 0x227c46d41f78ade 0x30420783b484ef) (w 0x5a448145e78896 0x21ae29b88ae8bef 0x25fa44cc0e50215 0x1e404e489f80a2)))) (q (q (q (w 0x8cc29b858e914b 0x179431986e71153 0xac247cc6970dcf 0x16ec2f282970ca2) (w 0x228c119856d0c66 0x240c47086329207 0x22ea470c3e70466 0xe6a45dc89f077e)) (q (w 0x122c00480b3059e 0x15a42a68191045a 0xae417483bf06fa 0x135c0bf80510276) (w 0x6f40e0830709a2 0x128c028813b1176 0x804491417f894a 0x193c37282b50b1a))) (q (q (w 0x32c29a86830be2 0xb842e187a512da 0x5a4168817f068a 0x17dc01484a70946) (w 0x5fc2fb893482ff 0xdf42f3825e82ff 0x1e9431e8697077e 0x18cc4b685f10bca)) (q (w 0x228c11985350c62 0xb440bf83e711c2 0x8742fb84a702d2 0x220a0bfc5f7126e) (w 0xe44088810b00ea 0x20dc22642e98726 0x253406d44a58752 0x179e09387148bcb)))))) (q (q (q (q (q (w 0x17c63b084170ee1 0x201a2fbc2910f7d 0x18f620b86338ade 0x1dd42e185ed0f09) (w 0xa4168816902fe 0xa9c2dd45ed85c2 0x220e47e81c30d07 0x1a822f6c5ed120d)) (q (w 0x7dc49648e1921a 0x22ec38e878307ce 0xa44c4817f0efe 0x14425185ed1302) (w 0x1bbc31c88a88053 0x17b637a861482ff 0x42a454c5c90a5d 0x212411848bb81d2))) (q (q (w 0x24161be83b49207 0x9fe140827f0a99 0x1a7c1af869d089d 0xa0610582b50cae) (w 0x20ce17f88330d21 0x160434149078846 0x1a7c32b82b48d07 0xad234ec44f0d3a)) (q (w 0x15bc42849278416 0xacc42c8260925b 0x24d621a85b290b3 0x1ecc4a6c3c30ac5) (w 0x128e251802911ea 0x1eca2f5c5eb0c35 0x128c014861b8b9e 0xe6a251c4a30b86)))) (q (q (q (w 0xc9c29448f586fa 0xefc2b4496d8a5e 0x2606034818c92f7 0x26261d38539092d) (w 0x159a4c6c3c30acd 0x21c04f498f8782 0x264e36c86f89323 0x12b24cac5cf0ac9)) (q (w 0x1a9a4cbc4b508e2 0x10ac1d9499990f6 0xe0c21283b29337 0x267e21a85b6933b) (w 0x6d411381630491 0x26864a282f8836b 0x268e27b84f910c9 0x1a9a4d2c5390935))) (q (q (w 0x266423d46a78db2 0x164626e81450b22 0x1aca379c8430de5 0x1dfc40d48439326) (w 0x1b2c35a481b8ee6 0x264e1b184688d6b 0x11a24d3c42f08d1 0x1aba4d4c3630856)) (q (w 0xb4425845ed8bda 0x1aa636586a88963 0x1b5a357c4b50ad1 0x15442c786d790f6) (w 0xe9a4d5c56f10f7 0xb4424d49ad934a 0x26c61de8904935f 0x12b24d9c4e30b35))))) (q (q (q (q (w 0x19b417d49b58092 0x15042da466d8d3e 0x26e62a48248936f 0x20a4ddc5490499) (w 0x178400243338666 0x26f621683b88bc3 0x12624dfc1bb0529 0x252c12649c188de)) (q (w 0x270e21683b49297 0x126a32cc65b0cb1 0x271e16b89c588de 0x1aca4e4c56f0b1d) (w 0xff41cc46b38db2 0x272e23884a88db3 0x23f24e6c56f0b51 0x273e2dc85b70a0e))) (q (q (w 0x273a4e8c2970b6d 0x20f627f8683107a 0x16644e9c541091d 0x70c15385b693ab) (w 0x7640b149d791fa 0x602016c139005a 0x4f411641818276 0x161626b8584845b)) (q (w 0xbaa288c4d30a21 0xaf423942eb8572 0xb3e15b82ce88e7 0x13ca0c1c13b0305) (w 0x4e40b144f389a2 0x58609c816082c7 0x59a0b2c13902c9 0x132427041678272)))) (q (q (q (w 0x137e26484de89c3 0x53a0bbc13302ed 0x132c27e414f8262 0x13ee26584fa89fb) (w 0x23ca4ecc5cb1319 0x6fc0da48f3836e 0x204e1878812836b 0xba24d1c4cb1345)) (q (w 0x177c00242e9856e 0x175e2eb80048bbf 0x92002c5dd0009 0x187c0d740258bd2) (w 0x6be31081ae8bbb 0x9ba2f4c64904dd 0x19c417f426f8c96 0x188633982fe8c3f))) (q (q (w 0xbfa324c67705fd 0x19ec17f464b8cf2 0x19c633f837a85ff 0x14fa1bdc68106f5) (w 0x1bd42f4453f8d9e 0x9be374826e8bd3 0x9229fc6e90a7d 0x1a7c2fd40258d96)) (q (w 0x182632d86088bf7 0x187a2eec6e10bb9 0x1b8c2eb461f8dc2 0x6be37181ae8baf) (w 0x182a310c6e30c41 0x1b44308460b8da2 0x196e368865e8c23 0x19c232fc6d10cc5)))))))) (q (q (q (q (q (q (q (w 0x1b1400246638da2 0x19263628648800b 0x177a300c6930c01 0x1a4c32545df8d26) (w 0x183e326860e8c97 0x18ba301c64d0c05 0xc2400c462f8c9a 0xaee15d80188613)) (q (w 0x6215bc2b70031 0xae400c464d8f1e 0xaf615e80188573 0x62181c3030031) (w 0x1d7c00c430f861e 0x19ce3c580188ce3 0x6233bc7930031 0x1e1c00c46798f2a))) (q (q (w 0x19fe3c680188cf7 0x62340c7890031 0x1c1400c46938ee6 0x6638f80188d3f) (w 0xc4200bc0170621 0x3418846c58e72 0x4e0098310801b 0x11ca188c74f0d89)) (q (w 0x1d343264473827e 0xaf609f82bc8c9b 0x19ca338c7330ce1 0x1d5c33b46738e8a) (w 0x19e63ad86788cef 0x19fa33dc73d0cf5 0x1d04340467f8e92 0x1a4e39b86928d03)))) (q (q (q (w 0x6234fc6ff0d3d 0xc1440940198e32 0xba609382e88d8b 0x1414009800d0575) (w 0xad2365c3811022 0x21d411846cf9116 0x87c31d46d1828e 0x1a9436846e18442)) (q (w 0x4c00b87908dc7 0x972374c7cd001a 0x92a37ac6fb0c8e 0x15142c0894b052a) (w 0x154c43682328e0b 0x22241584719843a 0xc7c432471f8aaa 0x11ec23e84c90396))) (q (q (w 0x1ce616b877a863f 0xea41bb82d90bb1 0x554126474d874a 0x1d7e1b184608e9f) (w 0x12ec40647738862 0xf6c225478789fe 0x1e2e15f839c8f13 0x9223c6c4411189)) (q (w 0x6d60da82270062 0x1e3e23d85330b15 0xbf23c9c6a5100a 0xefc2b347959192) (w 0x204e2bc85b6901b 0x6d611381b50495 0x2242436c0c30bb1 0x29407048898826))))) (q (q (q (q (w 0x3860b789c0814b 0x632445c22712a5 0x18ea448c0db04b2 0x62c12d81490446) (w 0x10e41c183f88c77 0x34405743f98af6 0x39411480af870a 0x17f444848c98162)) (q (w 0x30c06b48918c3a 0x17402b85e092a7 0x20e641c844a93b7 0x178411180c304b9) (w 0x5140b6816b0c4e 0x27760c7818d0292 0x30c4efc22504b9 0x27844ed89dc93c3))) (q (q (w 0x2776209844a93b7 0x14fa4f1c4411025 0x63c0c6825708ee 0x10dc374447781b6) (w 0x279e29e825c93cb 0x22424f4c4410b75 0x15f42ce49eb80d2 0x27761ef89dc93db)) (q (w 0xb3a041c32d0105 0x11041d949ef806a 0x27ce32c82b493e3 0x126a4fac32b13dd) (w 0x18744ed49f782de 0x2ec1cc49f98c8e 0x16724fec40b13f7 0x2f41cc49ff865e)))) (q (q (q (w 0x10fc21c86e89403 0x281603a80a09407 0x1f5400680130cf1 0x282623d8742940f) (w 0x205a436c0c710d9 0x1a543238817904e 0x16343e74a0b8d42 0xb3a506c4c9099e)) (q (w 0x4441ce832d005e 0x133c2c54a0f8176 0x163c2b889069423 0x163a50ac9ab1427) (w 0x34c3c84a178ae6 0x7a42d44a1981a2 0x9a41284a1b83ce 0x187c35d84e0943b))) (q (q (w 0x13240e58319143f 0x287e2648a1e9443 0x231233ec61f0cf9 0x17f448d4a238b7e) (w 0x289e2ac86df144b 0x28a60f381e504c1 0x2842515c1490315 0x4c40c54a118992)) (q (w 0x13742c94a2d8266 0x28c60348a2c945f 0x136c18a892f0b15 0x28d60a08a1c9467) (w 0x2702021c0430935 0x37251bc1e903ca 0x1aa436d4a3980ba 0x11bc2ab847b1477)))))) (q (q (q (q (q (w 0xcfc1a18496947b 0x6260c480dc947f 0x1b7a020c0410085 0x155c06d80438bfa) (w 0x18b62ec862c9483 0x14ba521c29704b5 0x11bc23c4a4589fe 0x29261ad8674948f)) (q (w 0x292e12785450b39 0x133e26784cb0b4d 0x293614d85770b55 0x1562527c32108f1) (w 0x17f434240438086 0x106237804094a3 0x1b7a529c37d0739 0x169a528c55914a2))) (q (q (w 0x295620c844d067a 0xac252bc4dd0b19 0x2ec3c54a598536 0x1c5c23e878b86fa) (w 0x163238bc131026e 0xd6c17d492f925e 0x297601a82b694b7 0x295a52fc35f05f9)) (q (w 0x283a468c4dd11a2 0x15c4bb4a61824e 0x5c009867292ef 0x72c2c94a63801a) (w 0x299e27f85ba94cb 0x19da534c5fb01ad 0x25a40c64a6b817a 0x25ac0c74a6d8bf2)))) (q (q (q (w 0x242436e4a6f81ba 0x29ce27f84ae94e3 0xe7253ac53314a9 0x297253bc37d0176) (w 0x243436f4a5d8272 0x13743134a798ab2 0x15b42dd4a7b85fe 0x133423c4a7d8552)) (q (w 0x15dc2d444cd8992 0xe6c194840c94ff 0x155c35a86da9503 0xa34275884e8db7) (w 0x6d60da81c29507 0xd9c08f80ff0139 0x34c0428013087e 0x2241b3809c81ff))) (q (q (w 0x14041708356950b 0x2a1e21f808906ce 0x137a41ac5bf1069 0x13ea544c64b0d7a) (w 0xc644324a8b8d92 0x2a3e3f180da951b 0x16fc46285071195 0x81c3124a91906a)) (q (w 0x16fc5414a938406 0x34009867a952b 0x1c4254bc79f002e 0x24e417e835f024e) (w 0x113445f82fc9533 0x193c41385aa917f 0x289651286a09537 0x1a44894a9d889e))))) (q (q (q (q (w 0x2896512844a953f 0x20c650b883114b1 0x2a8615988b30319 0x1a4551c93905f9) (w 0x111c3968a77057e 0x3d2552c3db07ce 0x2a4c2b8860101c6 0x20144a98a170b1e)) (q (w 0x1a8434b85fd0c12 0x188c51585d88c03 0x36c14c80c304b2 0x17f430e82b112ee) (w 0x254e2c786f10cb2 0xcec1ae89070ae2 0x80c1038069153a 0x1e8455287cb0ea2))) (q (q (w 0x284a515ca270f76 0x194435288051466 0x2a82553c33b056a 0x2a72554c16b053a) (w 0x1f2c5528a2b154e 0x28ae51387bb0f42 0x17a44bc80a501b5 0x88c158864f0ca6)) (q (w 0x244a2f4c5730532 0xbfc30185e91526 0x1a445f835b0c96 0x1cb405d8a53057e) (w 0xf6c1f383e307ba 0x1762489c7cb0ea2 0x1a406d80c31472 0x1d4410182070c46)))) (q (q (q (w 0x1a842fe89770f96 0x112c34b8805142e 0x27ac1594aa59226 0x112c3508659154a) (w 0x289c3d08a2b1226 0x17a454989f89227 0xbfc17e86030cde 0xa7c20c84470c96)) (q (w 0x1a41ee83e307ce 0x243648686fa93d7 0xafc03489eb10a2 0xf9c39680bb14a6) (w 0x15bc3e5875107b6 0x52402e802493d7 0x113c2ec83150636 0x17f442289e112ee))) (q (q (w 0x1bc437686ef0c8e 0x188c43284db0b16 0xbfa02ec203040e 0x23342c589db09b6) (w 0x194432987fd100a 0x104c02e82b30c9e 0x20c414f856f0832 0x17441c885080bb)) (q (w 0x1d44489856f13d6 0x289c3d087bb0f96 0x1bb62a085ba80bb 0xeea418c6590561) (w 0x2304227483986fa 0x244648882b09183 0x15dc489ca9b0561 0x11324bbc8650536))))))) (q (q (q (q (q (q (w 0x293443249db91c2 0x6d646581b493d7 0x13a429683250b31 0x10dc21e81f30dd2) (w 0x6d428388c50b6a 0x1d4c2bc85bf1506 0xac20dac7d70f9a 0x2442515c9790ca6)) (q (w 0x1f6454dc29f00d2 0x1e840c28269036a 0x167a02eca2700ba 0x1ff440b41b58afa) (w 0x63240bc2b30c9e 0x19ac17e45ed8bda 0x36c1af8aa58bf2 0x72c0e3878e954f))) (q (q (w 0xbe23c7c8050d4a 0x17641688aab858a 0x30406180c70776 0x11f44a4818a955b) (w 0x62a4a4c46f02de 0xca41674aaf82de 0x2d4558c3990736 0x49c04c4ab38012)) (q (w 0xc2c0448367081a 0x2ade19d844a956b 0x204c46281fb13ad 0x1ffc4f04a839506) (w 0x2ae628184ae8fff 0x70c46584eb0b35 0xe6c15f82f89577 0xae42fc80bd0cd6)))) (q (q (q (w 0x30406982d101b6 0xefc55983b50766 0xf6c2ed4abd86fa 0xf9c40345db872e) (w 0x2b0600682ce957f 0x93c4f7c32913dd 0xca45604ac38732 0x2af2562c3990736)) (q (w 0xa5c130816f0e92 0x12e417585050b72 0x34c1d985c311ee 0x30406d85f30ffa) (w 0x2b1e1be83bf076a 0xc7a564c75b1579 0x88c0b5818714aa 0xacc09a85370a76))) (q (q (w 0xa7c12e82611112 0x1ff42fa86a51592 0x1a6432985f3104e 0xed406080db12f2) (w 0x2af2564c37d077e 0x2af65638ac90e8a 0x13fc2d985410955 0x36a563c4b90b86)) (q (w 0x15042544aad955a 0x13fc0148ac98b66 0x2b1e2e184b9158e 0x96c565c6470d71) (w 0x153427a821b1382 0xaa44e74acd8b66 0x2b461458931159f 0xeea458c3e71161))))) (q (q (q (q (w 0x240415849af935e 0x1064209864a9203 0x27e40c4818a95a7 0x2aa20c4c5fd0c3a) (w 0x104c33a4aa98406 0x2a4c23b4ad58832 0x14f411185fd0c3a 0x222446386fb0dee)) (q (w 0x253c1ad86750aea 0xb0443685df15aa 0x258c06380c3058a 0xd745514477853e) (w 0xb7a551c477129f 0x52433782f91292 0xbfc32f886d0312 0x10642098aa315aa))) (q (q (w 0x11dc14f8963018e 0x11f40a2863a8313 0x14ec323861d0d4a 0x16ac46386fb0dee) (w 0x31c23b818910d6 0x2aa414f89630186 0x17643ff80da8313 0xd6c461447790da)) (q (w 0x22242d686750682 0xb0423b8ad5121a 0x2a4a23bc29f058a 0x19944fc882714fe) (w 0x13ec16f891f0cde 0x2b5417f86c70cbe 0x104c20c829f15a6 0x11dc0b78aa9129e)))) (q (q (q (w 0x17231dc18902da 0x108a363c069157a 0x5c50344238792 0xefc2ed47ff8faa) (w 0xafc20785db86fa 0x19ac16882f890d7 0x37406985f9076e 0x2b1456080bd0606)) (q (w 0x1d6c3ea8439087e 0xefc2ed8ab30882 0x2436207829f06fa 0xefc1db82d112c9) (w 0x209c4b0494f86fa 0xdf41df839892c3 0x258c060894e92cb 0x21ae02e886b121a))) (q (q (w 0x103c2ed82bf1219 0x19e405e8ac4921b 0x253c0698439087e 0xafc1be83bf1566) (w 0x11043ea840f0bb6 0x27e62e188f6929f 0x2224267820712ed 0x199432c88270566)) (q (w 0x1bec2d649778cde 0x1b0c06d85fd09f6 0xb7c1db865f0182 0x25dc48f465f85a2) (w 0x22fc1ad835d0cbe 0xdf41df85db057e 0x5b44a7840f00ba 0x5bc486813302d6)))))) (q (q (q (q (q (w 0x1b1c034805d10d6 0x197e423844a8bb7 0x11bc0b785ed0935 0x1b1e2de884e8bdb) (w 0x211e0c6896b01b5 0x112a435c34f0b75 0x16cc3ea490d87ce 0x4e4124494f89ae)) (q (w 0x134c4a74249827a 0x25ae2a2824c929f 0x25de06082d10775 0x281e05d80bd0031) (w 0x1ff412e4aa381a6 0xac429b8abd8c9e 0xae256cc8b115af 0x24cc15a4adb816a))) (q (q (w 0x281e05a8a069267 0x12b425481f90fc1 0x25464bc895095bb 0x205a239c4d508e5) (w 0x2d41cd4817853e 0x2b860b78aa095bf 0xaea571c3d50b09 0xa9c2da4ae5870a)) (q (w 0x85410888fd0386 0x2ba603489da95cf 0x25b4573870706be 0x103c221843b152e) (w 0x1cf43cf8ac709fe 0x141447d4ae78b86 0xfdc54b836711f7 0x1f92575c79f0812)))) (q (q (q (w 0xa2c2a685b10422 0x283c11c8ad11262 0x1ec08845b1824e 0x49c56886cb15db) (w 0x16d2577c37f0176 0x424498811d0a0e 0x110c54b807b0222 0x16c42a1837f15de)) (q (w 0x1e7c09380bb15d6 0x2744566411d8e7a 0x2aa42c889528b63 0x1a8430089f28b23) (w 0xd6c1ae89068c03 0x15c4300844b089e 0x164603483e70b22 0xf8c300c3dd120d))) (q (q (w 0x17b45748a9d05aa 0x474383835f0416 0x1cec3d185910e42 0x15942d180690f3a) (w 0x1e64237805d0b86 0xe24548411d8bb6 0x20921c4c5790b62 0x2a5c412c4e9080e)) (q (w 0x4741c484430876 0x2b9c3cd847302de 0x1e6439e879f0b86 0x158a08ec5db00ba) (w 0x17408e83898b86 0x15142a585b0823b 0x2724a9cad10496 0x49c4e8c211010e))))) (q (q (q (q (w 0x9444f9c7071262 0x252445f814106be 0x1e7c15f832d0646 0xaa42da4a918e7a) (w 0x92c4988a9d8a0e 0x2a441ce85430a96 0x110c21d8a970812 0x158405d8953081e)) (q (w 0x1e6c0b7873d0f3e 0x151456149538972 0x25222d8c5b10736 0x10240a0839f057e) (w 0x152c1bf86cb049e 0x2ec0b78ad10b62 0xd7c4f9824e8b63 0xc8c4a488bf0282))) (q (q (w 0x152c1cf82bf065a 0x10ec54b8ac50812 0x2ec2d8840f0886 0x254c3cc873d0f3e) (w 0x1cec3d185910e42 0x170c2d180690f3a 0x12e43cd846f08e6 0x176c3cc811d00ba)) (q (w 0x1b1c28985b48b23 0x2a7455d88cb054e 0x1cf43cf85910af2 0x1742ed811d0b86) (w 0x2ec498824a80bb 0x27ac1038a9e823b 0xac432788271112 0x11dc45f835b06ba)))) (q (q (q (w 0x1cec31d818902da 0x1e640348aa90f3a 0x176c02e87a5053e 0x626042809680bb) (w 0x11de016854b049d 0x1132289c06514bd 0x164a2c8c2f5067e 0xd6c2c845b1900a)) (q (w 0xac40f3820c8b23 0x1b7c32c84dd0d9e 0x18bc49785db8ab2 0xafc289859105fe) (w 0xf8c1ee871b14ee 0x1a943b483db07ce 0x211448486d5100a 0x18ee3b685590dba))) (q (q (w 0x2852365c2f301b9 0x113c225835b06ba 0xa5c158463b8c76 0xcec48349538b76) (w 0x297e431844a93e7 0x19fa431c863089d 0x27c050808500ea 0x2852548c1271192)) (q (w 0x2844225844f0676 0x28cc2ac86d5100a 0x2856352844f100a 0x163a554c5590daa) (w 0x20144f98ac38ae2 0xbc406d49f38f96 0x1b3412982550936 0xf34158858f0dca))))))))) (q (q (q (q (q (q (q (q (w 0x17d435889070ae2 0xd7423789f30ca2 0xcec55487cb0f8a 0x17442d1844f0896) (w 0x28dc1594255888a 0x15c44034a37853a 0x27cc2d884dd10ca 0x28443528a3306b6)) (q (w 0x28ce4028a170ea2 0x2aa616084db08f1 0x20145088a7b0b61 0x2b3643680d694f7) (w 0x201450b8a110c46 0x1e3e3c782b495a3 0x2b463c7805f15a1 0xbf406d82c510d9))) (q (q (w 0x1e3c573c62315a2 0x1f1450b8a371466 0x221c50885590ea2 0x17f4402888f117a) (w 0x1a5c34a86990cb2 0x17442d182550d42 0x95613484bb088a 0x83c38786ff1105)) (q (w 0x1bfe2958213042e 0x1b5436e88451429 0x83c0e148838ab2 0x221e29586830426) (w 0x1c442d882171245 0x16c2491c35906be 0x14cc55445b189b2 0xb9c3c84a158b16)))) (q (q (q (w 0x6460c8815514e6 0x21b416f805f1181 0x19841598a29018e 0x29ec3108675053a) (w 0x191c32c8805142e 0x1d44561844f0d42 0x13fc49188050f96 0x15fc4a94a338f8a)) (q (w 0x1c4453dc36d0dd2 0x103c19f88c100ca 0xcdc22786a10cb2 0x15b414b89e89587) (w 0x14ac56188070562 0x113c3508659114e 0x136c50a4ac389fe 0x248c2d88ac31466))) (q (q (w 0x1f1427f86a5100a 0xaa40bd81fe8b63 0x1ba427681c3010e 0x1c441e38683150e) (w 0xd6c20789070a56 0x112c1ac835d06be 0x194434b88a7089e 0x168c3e284ff0b62)) (q (w 0x16c63e687cb0ea6 0x22f43c78a3715cd 0x1a6432c85fd111e 0x285c22786a10d2a) (w 0x2aa44f9478f900a 0x37250ac46f0d4a 0x223c32c8a3715a2 0x1a8434a85fd1467))))) (q (q (q (q (w 0x1d443c78a150896 0x95c06d4a158f96 0x11e417682f30936 0x1b9437586cd0d4e) (w 0x20e212bc46f0b16 0xb4417880db0182 0x1bfc27a849705db 0x15c41e6825709b2)) (q (w 0xd7c1ad840f120e 0x113c225835906ba 0x28542fa86970d62 0x220c3e585b108de) (w 0x9a422285d10b46 0x5f43c8425584aa 0xb441d942578f0e 0xd741ad8a128b63))) (q (q (w 0x2014422844f0896 0x1edc2aa86d50dba 0x168c12a87bb0d4f 0x1ca212ac4450ba2) (w 0x24ba3c3c4cd0f16 0x188431585db0d96 0x201435283dd07c6 0xd7c2ac86df0bfa)) (q (w 0x1b2e19582ce8bb7 0xf9c35287870bb5 0x241c2264a1387b6 0xf8c2d1805d1426) (w 0xf9c352878707ba 0x156436e884507b6 0x285653b87269427 0x914503817d034d)))) (q (q (q (w 0x1bfa561c4bb14a6 0x13fc56185250a42 0x11bc51f45218976 0x1942908a150a4b) (w 0x103c19f82fb00aa 0xd6c2c8844d057e 0x223c48488451426 0xf9c2ac86d30dba)) (q (w 0x1364497452187b6 0xd7c38882170a56 0xafc40286a506b2 0xbd402c82de8dff) (w 0x22f416f82f4925f 0x11344ed869900b2 0x188433086910846 0x1a943c383dd07c6))) (q (q (w 0xf9c3968a77057e 0x29ec1b84a1387b6 0x1f343a988870646 0x24ee2bf893a942b) (w 0x196450a832b0dd2 0x103c19f82f50cde 0x13fc25d82bf088a 0x24ac539433f866e)) (q (w 0xbd409382d1141e 0x1a6403288bd0e22 0x284c19f844d13b6 0x1f1425d84ff0dfe) (w 0xdf43e687530b46 0xf9c3968a77057e 0x24c4127433f87b6 0x14fc432821b03c6)))))) (q (q (q (q (q (w 0x402f86630bd2 0xbfc3058603029e 0x60a0822f0cea 0x1a6c2f4ca3f0899) (w 0xbd4332866b111e 0x41ad866385aa 0x11e423e858909ba 0x2ec15f833f08de)) (q (w 0x1d4c3e6872d14ee 0x17438b87870a42 0xf741f183e707b6 0x168c48340018d4a) (w 0xba2290c7cb067f 0x1c440bd817d1262 0x1d4c02a8065034e 0x31c16f42e98f9a))) (q (q (w 0x64417480db05ee 0x17f445e88a71192 0x113435086990cb2 0x9a431086610a42) (w 0xafc39687c50f96 0x13cc0ee8a608323 0x6441ac852b0656 0x17443e284bb09fe)) (q (w 0x1cb405d839914ee 0x85c1be83db07ce 0xf741f18269088a 0x1104556419184aa) (w 0x13f4226849705e2 0x6442378a37120e 0x1c4431086750d82 0x29dc15f85130b22)))) (q (q (q (w 0x1d443e5872d06fa 0x1a5c35886d50ab2 0x432885f50cce 0x9a422285d10b46) (w 0xf741f183e707b6 0x24bc17e400184aa 0x7fc0cc809e8323 0x24c428380870552)) (q (w 0x1c2c10b8127141e 0x1ee43a2835906be 0xb7e27f88868333 0x6642268591120d) (w 0xafc36e8909108a 0x1c941be8a770aaa 0xf7400087bb0f6e 0x9541ed83e707c6))) (q (q (w 0x9a422285d10b46 0x28bc26d88648003 0x20141588593053a 0x1a5c2b885730cb2) (w 0x66622588070d42 0x1b744228ab7089d 0x5cc12d42558aaa 0xce424b42e9853a)) (q (w 0x16262f48521867a 0x18ea16fc4bb05bd 0x211436a88050ed2 0x1db43b285550dba) (w 0x1b0427e45e980ba 0x168c44186a68c77 0x15642ed86d48d4f 0x1e1c19f45db86b6))))) (q (q (q (q (w 0x156436a86a501e6 0xcfc3c58590867f 0x21143c385db089a 0x1b5436e86a51212) (w 0xf6c079805d0ab2 0x163219fc3dd07c6 0xcfc35346ff8a66 0x48407e809c867f)) (q (w 0x283c49882a9010e 0x1104093835901fb 0x1c2c10b8907089a 0x242442285130b22) (w 0x1d142d185590dba 0xafc1be87b70f72 0xf8c1ee833f14ee 0x29da19fc6a707b6))) (q (q (w 0xf1c374832f0656 0x1a5c2258907150e 0x12ec27f89230a56 0xd741ac87cb0b46) (w 0xd7c388821706b6 0x27c013809c8d4f 0x3fc0448791004f 0x49c3e684090dd2)) (q (w 0x232409383c701fa 0x1d4c2d1840f120e 0xd741ac87cd0f96 0xdf41af871106b6) (w 0x1a5c519869481fb 0x1d4407e844b0d42 0x27cc22540fd8f76 0x3f42fa89790d32)))) (q (q (q (w 0xd742d186a70f8a 0x3f61af8711042e 0x3fe3f482570495 0x3fc4988a7d0b1d) (w 0x2ec27f84411192 0x1a5c402878f0f8a 0x1d443a980fd089e 0x3f63dd87cd0f96)) (q (w 0xcac16787e709e5 0x12ec27f852a81ff 0x27c0ce81fe84af 0x141c15480870a56) (w 0x85c0938a0f1262 0x1d4c1ac835f0e22 0x6420cec3db0f9a 0x188450986610cce))) (q (q (w 0x6461ee83e30f96 0xb7c49d83230dd1 0xcdc3e68753081e 0x19642208a1485bf) (w 0xcdc16f844d0d42 0x124c25d84ff0322 0xafc1be85a3088a 0x108a0c8c3db14ee)) (q (w 0x2b3216fc6210d22 0x22fc350805f0bfa 0xf8c33a82df089a 0x1f14237866307ba) (w 0x1d442d1819d0322 0xafc1be87bb0f96 0x29dc07f83db14ee 0x3f619f80fd07b6))))))) (q (q (q (q (q (q (w 0x2a3207fc2090569 0x113c53281e70ae2 0xac450b858f0b26 0x19644028845056a) (w 0x155436f86d50dba 0x220c3db874304aa 0xf9c39485da8323 0xb9c2928726833b)) (q (w 0x2d45518a070776 0x241c2c882bf073a 0x21140ce844d081e 0x1b4c36e888f1212) (w 0x1ca4392837d0ab2 0xf6c1f383e307ba 0x6462d1805d0322 0x163c378860901e9))) (q (q (w 0x168c4838571079e 0x66439683e70f96 0x1f2c3a8835d06b6 0x64439683e70f76) (w 0x174400085e901fa 0x19406e4199888a 0x18ac12ac20d033b 0x285c51781e7035e)) (q (w 0x17f440282b50562 0x1d4435086970cb2 0x66422742df8f96 0x1eec39683e705be) (w 0x17a407e805d0322 0x622285d10002 0x53a07ec4370765 0x1b542aa414f839a)))) (q (q (q (w 0x66627a84988323 0x12a416fc4a30955 0xd3c175433f8b46 0x9f42c244238942) (w 0x1aec26f44a18b5e 0x14961af844c8947 0x159a2d7c29f0561 0x17342cc45db8b96)) (q (w 0x19861fe839e8bd3 0x16ca331c4e30b31 0x11c4da46a78846 0x1d0e16b88c28e2f) (w 0xe923a2c5350749 0x15a23c3c44b106e 0x17242b3478f8972 0xed41a682ea8fd3))) (q (q (w 0xe161c28837876e 0x220e01a848502c5 0x221e40385350f0d 0xe72491c0790141) (w 0x26943ee492b86fe 0x139c0ae848a925f 0x269625c85649277 0x26d625480290955)) (q (w 0x15924f9c4710915 0x28562e18a13897e 0x28ce25a84710911 0x19c2530c37d076d) (w 0x284a53dc0bd016a 0x23742254a138b92 0x12d423889b491bb 0x31406485e094fb))))) (q (q (q (q (w 0x1d3633a82ff0e9a 0x2a361d4883f092d 0xe5a41fc83f0935 0xef44384aa3857e) (w 0x1fdc4478988955b 0x2ade1fe85a09313 0x1e1a421c8430b51 0xf742088ac386ea)) (q (w 0x299653282b4959b 0x20be2b7882f0b51 0x2b46099813504b5 0x1542573c0cb074d) (w 0x1ff43694aeb9476 0x2bc612e8aef8aaa 0x18e2579c4710a99 0xcc1cc4a6994d2))) (q (q (w 0x8a452e4af5872e 0x2bde1ce82510496 0x2be620b829f1031 0x118a57dc5070b71) (w 0xdbc2334afd8256 0x16ca580c5cd15ff 0x29c417c4b0389fe 0x10c42dc4b058aaa)) (q (w 0x11f2584c505160f 0xe7251dc5571476 0x10d42dc4b0b890e 0x141422185b8961b) (w 0x2c46205859e961f 0x267a589c5791539 0x2c562e585790552 0x35a58bc5ef0d59)))) (q (q (q (w 0xd341db4b19902a 0xefc1da4b1b876a 0x2c7e1e0884a963b 0xe6a590c5bd1025) (w 0xe62591c3990652 0x84c4b64a819502 0x2c9627a849692db 0x158a593c66b05f1)) (q (w 0xa7c2d44b298972 0x2cb625a85629657 0xacc32988cd1301 0x2cc62e28562965f) (w 0x11a24d0c0691341 0x13c1da4b338256 0xb8c1dc4b358766 0xdf41df8b34966f))) (q (q (w 0x2cee02483b69673 0x2cf602a8217034d 0x158a59fc0d30775 0xeda5a0c3c10b9e) (w 0x1fe45734b43809a 0x11923fcc06905f2 0xa7c12e4b458252 0x122a5a4c21d168f)) (q (w 0x10cc2304b4b8482 0x2d3e065825e969b 0xb3a5a8c6b90c8e 0x36a5a9c4e309d2) (w 0x191c4554b5580ca 0x14dc5784b578d72 0x2d6617183ba95e3 0x2cd25adc08d0245)))))) (q (q (q (q (q (w 0x1b742aa4b5d8a86 0x2d86216846096bf 0x12325b1c1f30a59 0x150c2cc4b6588e2) (w 0xc9e1918327072e 0x2cca5b3c0cb1691 0xe0c59a4b33886a 0x2dae25e856896d3)) (q (w 0x9325b6c83b0b59 0x1ec0504b6f8726 0x16fc5894b7186da 0x2a0e2df8a829627) (w 0xeca5b9c5090a51 0xe0c48a4b7585d6 0x138c2df8598922b 0x7b427e4b778af2))) (q (q (w 0x2dee2e1856496f3 0xbaa5bec3db14bd 0x82c0c74b7f80a2 0x2e0e1fe83969703) (w 0x25f25c2c4b912b5 0x10b42d94b8789ea 0x2e2e1c9848c9713 0x171c180836311f5)) (q (w 0x2e3640e825e91f7 0x24c4445c2a71115 0x85410881c311fa 0xed41738ae4971f) (w 0x2144294ae58772 0x83c0d5485385ce 0xf2417f4b9182f6 0xd40b04b938642)))) (q (q (q (w 0x122c24481d7172b 0x138c43085990a82 0xa240da41d78b92 0x2d42f141b58386) (w 0x207412e45e38702 0x2e5e3fb87fd0196 0x16640ee82710385 0x8f41164b998b3a)) (q (w 0x1b84119423d815a 0x3f61c180fc8dc3 0x226a278c4f1091d 0x25c25cdc29f082e) (w 0x35a424c7351092 0x173c4c740438086 0x28b25cec73f131f 0x3742fc8a2d92d2))) (q (q (w 0x2c641d24b9f80d2 0x20c641886fa9633 0x28ac06b47eb8fd6 0x4cc16b849a9743) (w 0x2f43a74ba3826e 0x1b7c30e8a308e9f 0x2232518c7310aa6 0x15453c4ba5852e)) (q (w 0x2ea60608042974f 0xe925d5cba30e8d 0x18c06e484d909a 0x1d6457788aa975b) (w 0xa5c2168812975f 0x4cc4558ad10eb2 0x152c1264bb1826a 0x17045d787509767))))) (q (q (q (q (w 0x2ebe09a81330b96 0x2ec412f80cb0e75 0x2ebc57781350266 0x13642778a089763) (w 0x2c5446589d70d8e 0x4d44558759086a 0x2ebc09b874b025e 0x185c3528bb10ea2)) (q (w 0x1a40c586150ffa 0x276230bc1310266 0x1d4430b873104c6 0x13142b246179762) (w 0x32c1d446c784c6 0x1d6414b8b869413 0x223c4558ad10932 0x1a40c586150ffa))) (q (q (w 0x4c409a81330e8e 0x2c563638731026e 0x28b60348a2d0c85 0x14344eb815d12b1) (w 0x28b445587590882 0x1cec02e847114fa 0x1d2c09781350266 0x185c39f86c70e62)) (q (w 0x17ec342474b962a 0x1d2c065825f0c8a 0x1b1c39881350266 0x190c4b485d48e97) (w 0x4cc065825f162b 0x1b1c3988131026a 0x1cfc25f805c970f 0x1d2c36387310c2e)))) (q (q (q (w 0x6141344617970e 0x2b4414b89e28d8f 0x278e27f897c8e97 0x2e1e09a81331155) (w 0x1d64065874b0e75 0x4d409988ab04be 0x185e30b875115de 0x185a3a5c06b10a5)) (q (w 0x17243a848538b7e 0x185c3fe86d30ab2 0x1d6409a81331156 0x12e45a0461790a6) (w 0x1d6416889bc90a7 0x97c455849b0182 0x4d409987fd111e 0x18542ea49bd826e))) (q (q (w 0xf044298747137a 0x98c39881310266 0x1d6458a88aa8bab 0x4d409985630b86) (w 0xe8402e84bf0262 0x98c39885d50e7e 0x19042d44131877e 0x150c1dd45d5853e)) (q (w 0x17439848538b76 0xe842b484c5097e 0x4c45ce83bf0262 0x4d40998b4e8263) (w 0x26f6098873b1157 0x1ad44ca84b91755 0x4c439d89bd0c86 0x32c516825e932b)))))))) (q (q (q (q (q (q (q (w 0x4cc4ca82630e62 0x2656098873b026a 0x12e43a38b511745 0x4c439d81350266) (w 0x15bc20b85a6937b 0x1cc42e18884945b 0x36c5cd80690eb2 0x191c2fd86890df6)) (q (w 0x26f406588ab0c8a 0x4c439d89950e7e 0x1d4457788aa8263 0x12643a349958262) (w 0x171c2dc84f509fe 0x1cec22081370266 0x139c47e49bd932a 0x15040ab817b0916))) (q (q (w 0x12cc2558a310966 0x16ec2dc85410002 0x185c3aa812f09fe 0x1cfc4ca873b0882) (w 0x1d645688297137a 0x4c43a88647170e 0x636f86d3111e 0x4be09b81330331)) (q (w 0x4bc2dd8543135d 0x265439d8441026e 0x97c0608ad1052e 0x2e1c3ac81350266) (w 0x1b7c369888f0c8e 0x4bc0008746825f 0x609887510aaa 0x2ae2097c35f089d)))) (q (q (q (w 0x3041dd413182f6 0x4d61a7897e8267 0x21fc4b841378956 0x22aa0ccc0010e6a) (w 0x64230bc1990c7e 0x13fc19f41998332 0x6660cc87508e6b 0x28ca39fc5cb1299)) (q (w 0x150c1ce47478722 0x1d5618b83ec8ea3 0x295419c853511a5 0x25c61ac844c9157) (w 0x170c4d24995881e 0x1cd625c8734935f 0x163a000c0011091 0x2424c56f0de2))) (q (q (w 0x13141c48759053e 0x1cec1df8b9f0e62 0xafc23f40018c2e 0xdf41de86d888ff) (w 0x600081988c2f 0x278a0ccc37d1639 0x171c3b947318b7e 0xc9e19283268e77)) (q (w 0x2e423a5c0d30e95 0x13245c947598976 0x4c625d81308ee7 0x1c12362c3f50d89) (w 0x3c1c247058af2 0x23ee18688fa870b 0x2ad2468c1c711a1 0xe0455949bd8602))))) (q (q (q (q (w 0x75e25f81d693c7 0x436194832d0219 0x2c2a148c46f0521 0x16742d08a4b0a86) (w 0x28c605d828f0816 0x16842a189f50739 0x2ec14788771496 0x8744b748778816)) (q (w 0x1ab4177847c92df 0x5bc24d818b12de 0x53411a418b88de 0x292e2e088c493eb) (w 0x256a559c5c715fd 0x11cc2a64ab5898a 0x2b4619585a09573 0x2bbe3fe87f71719))) (q (q (w 0xe9a40ac81515cd 0x2bfe16b8377018a 0x18b6000862d0419 0x79c46cc8d90931) (w 0x12141674b0b83d2 0xb5c24b4485806a 0x36258ec46f162b 0x1ee45314b4f8196)) (q (w 0x13ac14685a094c7 0x2d4606283a4851b 0x2e1e31086910841 0x2b6a5c6c2d7074d) (w 0x89412f4adb817a 0xd7c4314b91819a 0x2e7628685ba9727 0x119a5cfc5bd1189)))) (q (q (q (w 0x2e0a5d1c3690806 0x2af41574bab877a 0x169a55ec29f043a 0x16a25d7c5750836) (w 0x10744324af195e2 0x8ca5d8c0010836 0x151c1ce4bb5843e 0x113418b844a976f)) (q (w 0x248600089209773 0xc7a4d1c0011345 0x42e9431f8002 0x1600080048ba7) (w 0x17822ebc0010bad 0x42ec45e18002 0x177e00085de8bb3 0x189a312c0010c49))) (q (q (w 0x431146278002 0x177600085dc8c47 0x27aa0d7c001035d 0x443249eb8002) (w 0x2a4e0008a9290cb 0x1d32436c00110d9 0x4370474d8002 0x1b861ac85308003)) (q (w 0xd6c4324bbb8402 0x2efe0598670977b 0x1d54324c6490d1d 0x1d562ef86248d1f) (w 0xb6427d85d90d85 0x2f063ee88d30682 0x2f0e3cc81470ec1 0x14aa5e2c35f0e25)))))) (q (q (q (q (q (w 0xf042ed4bc78a22 0x3400986808bb7 0x2a4a5e4c7ad002e 0x2f2e15882b50532) (w 0x2192194c32915a1 0x164c2b9857109b6 0x4ec4944ad190f6 0xfaa5e6c4af1253)) (q (w 0xee21f5c61f0d1a 0x12b230fcae505d6 0x19d2346c17d05ce 0x12c25e7c4150822) (w 0x32c12e44b182d2 0x1244bf4bd1843a 0x2f5625984aa97a7 0x2f5e25580510951))) (q (q (w 0x2cfa5ecc4d509a6 0xdf45ba4bdb85ce 0x14ec58a4bdd9672 0x6360b7818c97bf) (w 0x12225f0c2d1095d 0x13440db848b172a 0xdbc2934b9589aa 0x1f825f1c7ad0b9e)) (q (w 0x135425581bd17b2 0xa7c4464be589a6 0x105c065881697cf 0x105c57c83a8902f) (w 0x1f5443c85b497d3 0x80426984d711ae 0x154c36f86590a46 0x2f945f5c4b90f9a)))) (q (q (q (w 0x1f345f387d497cb 0x13542698beb136a 0x25825f3c7ad0402 0x155436f86d30c8e) (w 0x2f9c5d285ba92c3 0x1eb45f589b50f9a 0x80426a84d309ae 0x2f9e4f38ae6974b)) (q (w 0x1fdc36f86470196 0x16ec3ea4bed8da6 0x134c26b8297053e 0x2fbc100888c97df) (w 0x15a41e0897e97df 0x12ac5ec84a9032a 0x134c5f787cd097a 0x2e945f284d5061a))) (q (q (w 0x2eae1be8baa974b 0x2fbe1fe837d15e9 0x154436987f71411 0x103c5f284bd0f9a) (w 0xb9c3cf8ba505a2 0x135426980510956 0x2fce2208ba497e3 0x2fcc3ea829f12c1)) (q (w 0x12ac0b48ba5081e 0x1f324b0c4d309aa 0x12ac0ca89610ad2 0x2f9426a84d317d6) (w 0x2fc44bf8ba50756 0x2fac2574195861a 0x65c254496189a6 0x2f9426a84d312c2))))) (q (q (q (q (w 0x80446b4195832a 0xa7c4f487d4832f 0x1b7c32c88a692c3 0x17f440748a78aaa) (w 0x2e962a886df13d3 0x134c26b829712c1 0x134c26b8b8892c3 0x2f9606588029713)) (q (w 0x1ff447b8bd10f3d 0x1dfc14b82af0c9e 0x134c26b88850b6a 0x229c3e685c30402) (w 0x135c2e2893497d7 0xf0c3e6493589a6 0x205c3cf4bf1914e 0x2fc43d68bf3877e))) (q (q (w 0x1f5445387cd0402 0x173c3d64bf197d6 0x2fde10e88f097eb 0xa7c2b482630efe) (w 0x1f345f587d517e2 0x205c02e4beb914e 0x9942b185cf0f5a 0x2fc62b4876b0402)) (q (w 0x205c5fcc37d0f3d 0x158c2a685cf0f5a 0x122c5ca85690476 0x135426884d717e2) (w 0x2cba40bcbeb0402 0x1f0c100816f053e 0x1d0a5cac76b032a 0x8045f94743882e)))) (q (q (q (w 0x13442698be3102e 0x6f40db8beb0432 0x2f8e513876a902f 0x205c3e68bf197d6) (w 0xdbc2e38526902f 0x24ba5f9c4d109a6 0x11043cf492f85ae 0x33c4d6492f925e)) (q (w 0x5bc49740cf85ba 0x1fdc0ca87c3081e 0xd6443e4195911e 0x16cc2938297081e) (w 0x2fc43e685c30b6a 0x205c3ea8bf30f5a 0x135c0db8beb0432 0x80426881bd09a6))) (q (q (w 0xacc0ca864e836f 0x16d42d982970402 0x16d20cac4d309ae 0x196443c84d309ae) (w 0x86610085590dbe 0x1dac10c84c50f99 0xe7a0cac1b7032a 0x148c0ca42198176)) (q (w 0xa5c5864195836e 0x6545ca87d485bb 0x63a0cac1b7098a 0x229c3e641b780d2) (w 0x1445a14195832a 0x205e31386c88a47 0x122a43cc2d70f3d 0x14a243ec4d509a2))))))) (q (q (q (q (q (q (w 0x24be26884d3032a 0x16b24d6c56f0b19 0xa7c57c881d0dea 0x24ba5a1c4170196) (w 0x170c4974b958b92 0xb5c06584a497d7 0x14ac20b87c306b2 0x25ec3d6879f136a)) (q (w 0x135426884d30786 0x2fac2b487d5032a 0x207424a88c697e3 0x2d0c20b8af917d2) (w 0x28b2463c0cb053e 0x296415a88d11346 0x19643528805104e 0x1a8434b869507ba))) (q (q (w 0x105c226880b100e 0x13544da87c30ade 0x2fac29583590faa 0x1f4426884d3032a) (w 0x261c0fb49a3972a 0xdf42a681c1047a 0x157c26b89a30f3e 0x1f5426a87d117e2)) (q (w 0x7064978beb172a 0x8ec2a688c717f1 0x1f442b78bf109ae 0x134c4da87c3172a) (w 0x21f426a8beb0faa 0x240a11ec1c10f72 0x8f43bf829f043a 0x7043dc887d0282)))) (q (q (q (w 0x24bc5fa8beb0faa 0x8f60a082368383 0x1acc3ee85391629 0x105c51686f910e6) (w 0x11e44a282f490fb 0x704262876a925f 0x96c29e87dc928b 0x1ae435b86470d12)) (q (w 0xa5c207816f138e 0x134c26b85b50b66 0x1e7c25f87b9128a 0x261e0e084b90f86) (w 0x251434c88bd122d 0x261c3ea8417089a 0x1344269852d06b2 0x1f0c3cf82d7032a))) (q (q (w 0x1eb24c3c1c10972 0x261e4068987131a 0x52416289a108f9 0x201c1ee86750bb2) (w 0x1fc440580c9018a 0x21f427b84c700d2 0x11bc4a282d7082e 0x173c3d684b90f86)) (q (w 0x1f442e187d50ade 0x12fc3dc89870b92 0x86c481480b8382 0x51c1be854d053e) (w 0x135426b805d0efe 0x1eb42e187d5128a 0x12fc3dc89870b9e 0x202e405879f0382))))) (q (q (q (q (w 0x1bd232fc65f0569 0x1bd64968819103a 0x21f614f88198196 0x113249ac9350f59) (w 0x253c207894591da 0x13442968359052e 0x15743ea85b5032a 0x70426984d71016)) (q (w 0x99249ac7d5126a 0x14b41ac874300ba 0x1344405855d09a6 0x1f0c25f8069032a) (w 0x704262876b0972 0xa7c5704743926a 0x1eb41b7870f0416 0x1dac3e180690e86))) (q (q (w 0x134c26284b90a5a 0x202c2ae819509a2 0xbaa0e0c9350382 0x21e417d47438096) (w 0x1c3c1b880651712 0xc1e1ac830d060e 0x1e7c21783bd0771 0x1e7a1b8c0c10196)) (q (w 0x105c504480b8772 0x19d41ee844890f3 0x36249ac4c715aa 0x261e17e82c510da) (w 0x88406c80a70a7d 0x29e17e82c50bb2 0x11e24c6c2971111 0xbbc0a7c47d029e)))) (q (q (q (w 0x24d4305898700be 0x242436f85fd05aa 0x11bc55486dd108a 0x1f342a886d50d4a) (w 0x13dc2d3460b8382 0x135c4a949358832 0x103c4a9c65909a6 0x1b7c36e8845089a)) (q (w 0x11142c385d10aaa 0x1daa4c3c1c10f9a 0xd644c3491b9236 0x65426884d30a56) (w 0x18ac292820c930f 0xf744a98621081e 0x2344554858915a2 0x61426087b908de))) (q (q (w 0x1b5440286a5098e 0x1b7442286d3111e 0x196415a82b103ce 0x7043e685550dbe) (w 0x155436f85fd1236 0x17444c381c10f9a 0x246e0e08587088a 0x2f644bf89610e3d)) (q (w 0xc3426984bb0952 0x254e0e087cd09aa 0x2f8a48bc2d1122d 0x1f3448d87c312a6) (w 0xb5c405491b8382 0x237a405c2fb05a2 0x32c3cf868d0126 0x36c060880b0f86)))))) (q (q (q (q (q (w 0x11741b7870f00ca 0x14ac1ac845708be 0x134418681bd09a6 0x24e2e3819509aa) (w 0x19406d8041014d 0x188c0d7862b041a 0x131c52c82b51436 0x223c36f85fd0cb2)) (q (w 0x1b7448486d3104e 0x20142c684dd08de 0x7043e685550daa 0xef423140a78ade) (w 0xb441b841bd885e 0x1d52186c0db05f6 0x22344f084f911a2 0x191c263829f105e))) (q (q (w 0x296436a88050d4a 0x1f342aa86df0cb2 0xdc602f80590382 0x242436f85fd061a) (w 0x7043e685550dba 0x6f61ff81bc861b 0x1b7c2fe837101b9 0x1ee40e087cd0aaa)) (q (w 0x24c25d84c10f86 0x1b7448486df0bfa 0x1eb42e387d50aaa 0x1f32049c1c10f9a) (w 0xdc603481c114f2 0x1daa22bc5dd0d75 0x81c0c7445d86e2 0x19f41b04145828a)))) (q (q (q (w 0x246c049845c86c3 0xc1c18687d48127 0x1b74484835906de 0x1f0c0e087cd0ab2) (w 0x1dac26087b90976 0x654294852d06e2 0xbd2183c4d109a6 0x1e7c53b82bf0c16)) (q (w 0x242405384170efe 0xf9c39583db089a 0x156436e8845089e 0x103c4a781c10f9a) (w 0x1ee418387ad089a 0x211425d84c10f86 0x15641b886dd0ed6 0x24c294852d06b2))) (q (q (w 0x1f340ca84d109a6 0xc7422740938382 0x113a053c35d05fa 0xc1e1ae82c1149e) (w 0x37402f886d01ad 0x1642eb862a861b 0x16ba1b8c20d00be 0x117e2ac86df0cb2)) (q (w 0x1f343e885bf0faa 0x2eac3cf44638382 0xbf417d82bf05ae 0xd641b7870f00ca) (w 0x113c1ed8598898f 0x242442284c70f5a 0xd643e185570dba 0x118c294852d0976))))) (q (q (w 0x135c04987d108ba 0x1f340ca84d109a6 0xa6c53f40938382 0x7060f68626832b) (w 0x176222ec06905f9 0xeea231c62302da 0x3242f044c7922e 0xa6c31244d1818a)) (w 0x5a413044d38542 0x135e0e3823089ab 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,93091199058786144848232452),(2,220453289377796),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(18,15680038727219794739205),(19,7674638256168252850309),(20,1121523314164293729),(22,125355601207437),(32,1612345298225651719),(33,991254),(46,1026920227353051177),(65,887303695062114436),(73,235),(82,1270064574820999191),(83,1585447395251560456),(87,968371786755506323),(103,13209409044479287279623),(112,1612349146651205673),(126,1148538315999994054),(127,21475205137),(130,3221405704),(134,7564052382712339865754),(142,70728949664524332602507421),(151,193520556802065),(152,127006881996969),(153,999917328870719511),(154,131406002446470),(155,70126220951341722831732870),(162,1333121018059104264),(167,881501563282706316697627066372),(176,810742502202318980),(177,1026915284316102788),(178,1026919682362613892),(179,1026919682631049348),(187,10847144907794660253702),(191,235303877705781),(192,126455112851590),(193,126455515504774),(196,6493974569610130817159),(197,108209781791927237704228900),(198,1333122117772058632),(200,3407993),(202,210015244632123),(203,21476286591),(204,136904097587350),(206,2293777),(215,1769972931565568044),(218,626468995135826796303411855517),(219,162730942472228),(222,1013428127618302109),(224,15089936610131060293671),(234,1153052362061512877),(235,9335174023513095176360),(251,8523849820),(268,990910678432129181),(278,102266662445202),(286,20670881845),(292,103366442524835),(298,11216881431652193370152),(299,9408902454111483855017),(311,15385134030717125541914),(315,4161183782),(319,124258908332187),(320,53332488298513),(324,9335106447525364908189),(326,1153060607593193645),(328,13134545706772720951337),(347,887298196832829572),(348,896305396087570564),(349,950348591616016516),(350,124804368744580),(359,125358017388676),(366,1153061708313141311),(367,75264413966151874183225470),(372,170431214927919),(373,126457663250566),(374,1261129955883491399),(383,1837526928123871308),(385,923326993851793540),(387,13135667103081949831245),(388,932334193106534532),(390,3252504),(391,986377388634980484),(392,119860593524899),(399,7220787912409933663545093641322532),(403,1153060607324987597),(404,1153060606586691772),(409,1067447680156934276),(415,9408961004756541432034),(432,32040076400018327283007504),(440,14811038588914363713847305),(445,1801489334743490578),(450,1035946675980648595),(452,140204444549336),(501,32040076413534073967443996),(508,139102919516317),(529,131407277514886),(555,1643872141999194156),(558,180325276221481),(559,1040505),(561,262460819450183666109136388100),(569,15436906723),(571,68916557090809215412502669),(575,13134969048988199436324),(578,128106796458149),(592,1157563659545428159),(593,1747456585514975276),(594,3579091736498750930966),(600,1071983720074371111),(611,99140108531157698039382057),(614,195720251220036),(615,210015244607582),(616,224855966539780),(617,1819524075560099884),(618,170435509993494),(619,1387137825644093485),(623,1639370194458083372),(624,1639378441399271468),(632,8449626711987856973988),(633,1135037413527748780),(637,1648378493358686254),(638,1648386740299874350),(648,1144045712428351662),(649,180326417072145),(656,1612345298024800335),(657,972895731106242695),(658,193520556818449),(671,1878068121400131634),(706,1144052860663316666),(708,13209454080476299665487),(712,1585447395251576900),(714,77682818980673498643841172),(727,2621567),(728,999917878962176071),(745,213856219611140),(746,170982581944430),(747,216055242866692),(748,218254266122244),(749,1139547610023649464),(750,1751958533056086060),(751,222652312633348),(752,224851335888900),(753,99516138307731),(754,22078996488),(755,1144002826575265808),(756,1139548160517742812),(757,2433032),(758,3800484181232660586504),(759,3547445),(760,9371909852130196578344),(763,881490083173019089726008107049),(765,3514649),(766,3547417),(768,2555893127110045134517148888711244),(769,3350811),(770,3416349),(771,3514653),(772,3547421),(775,3350821),(776,3252519),(779,139103322169492),(780,2892073),(781,1157564758922084448),(782,3547433),(783,549710667369995814319500083332),(784,1769972933713313868),(785,1783483730447679532),(786,1819512527466643500),(787,1842030525603495980),(790,121332028120386467543837097988),(791,3350833),(793,572025878663118940),(794,169882936098908),(797,1765480330611507246),(798,572025878663102551),(800,3137847),(803,3547447),(804,1571814550109012044),(805,1824016129241759820),(806,80273342496875),(812,3547457),(813,3252549),(815,53332622934064),(816,1139534415279980692),(817,1153060609606852828),(820,436899746759098436),(821,3481929),(822,235850613440520),(824,756685010740740136),(825,1026900988382969956),(826,1783483732595425356),(827,1134987379439861884),(828,1143994578694602878),(829,963850593599782998),(831,1035908187637710950),(832,1008886589873487968),(833,140203706269883),(834,18790817814),(836,3514711),(839,307041169708493862060008505372),(841,810728206269186100),(846,53332488618032),(847,657604719426961424),(850,3416421),(851,77380661420841873899577478),(852,3481957),(855,1121523316177961144),(857,3449191),(858,3481959),(866,140754468692184),(867,16644513833),(869,130307430326404),(870,1860053722890649650),(871,991280),(872,13135468944696331903017),(875,3121529),(876,1139534415280095380),(877,2941049),(880,1153051262549622865),(881,15385971721688897200169),(883,229256563753013),(884,1117012568181407864),(886,1148548762098712766),(889,3137845),(890,4686035996358532907030),(895,208915598770275),(898,9408969982265559056532),(907,1044962122310688903),(908,991285),(911,991294),(920,140204712976574),(922,140204444541154),(924,1035926876180766772),(925,1148541614803321039),(927,139104932921569),(929,126457663250575),(930,1540298698834763798),(931,9187541525228378890457),(933,1040449722765156487),(934,846783026873813153361980653572),(935,828761849185247365),(936,138003474841748),(940,1040432680737775752),(943,9445746397716005191887),(953,1837528577726980174),(963,3579091739247999860758),(964,193528878342238),(965,990910127669485637),(966,1153061709319880919),(967,136904701575352),(968,1116972980930379896),(969,15385147566807594008612),(970,436899746759081992),(1006,1540287703718486098),(1007,12618036870511105556559),(1008,95668787273862),(1009,2892057),(1010,633901471222454571343560442028),(1011,828761848849604741),(1012,139104932790456),(1013,69827377741886),(1014,1720444882952806462),(1015,1265563178176659478),(1016,423386198426435592),(1017,2523189),(1018,9408812373322977894598),(1019,3383639),(1020,391858252256149545),(1021,463922444504473622),(1022,3383607),(1023,1144034165945630846),(1024,4161159190),(1025,4161183766),(1026,3416445),(1027,563017030140936284),(1028,1589839396126687324),(1030,140754200223928),(1031,2293847),(1032,1153061708313116883),(1033,1153061709319749822),(1034,154487222845510),(1035,1652879341253935148),(1036,572025878461734974),(1037,1013432525396541492),(1038,1540282755446104086),(1039,71939646587759314225987749),(1040,138003475005588),(1041,9445872506202152960148),(1042,140754603188429),(1043,3383679),(1044,20670210101),(1045,1148557009912430812),(1046,1612349146651205702),(1048,3137598),(1049,1580821749363753036),(1050,140204712886460),(1051,8486475169637499846790),(1052,122060220711062),(1053,210562987049040),(1054,77380661348783180349800610),(1055,1544791303614152742),(1056,1139538264443338948),(1057,1616862093402554430),(1058,3514721),(1059,216195324652470280),(1060,237503035449436),(1061,1013428677844287638),(1062,115465033918161135642271766),(1063,1153061709319864508),(1064,210015244730462),(1065,77077802650529023699435670),(1066,3137857),(1067,140204712927420),(1068,34088081997846),(1069,1143993478645817425),(1070,227053312294950),(1071,20669964324),(1072,1153060608197492924),(1073,66526963794000),(1074,32039854985043497118449708),(1075,1148549309102653602),(1076,103366442524819),(1077,9408965499558397796542),(1078,26642407428),(1079,8120606756),(1080,120960776331412),(1081,3449175),(1082,1603336997244919844),(1083,1153060608130064541),(1084,1540300898059345990),(1085,68727665008732),(1086,69827377741911),(1087,3416373),(1088,1153060607593390268),(1089,1049447026616762533),(1090,1153058409375244457),(1091,4612122919274464075798),(1092,1720444883154198590),(1093,9408965480865357799581),(1094,8120680496),(1095,3383655),(1096,1950093276489261064),(1097,9445872507302470000848),(1098,77380587521269540660576461),(1099,70126220762169645747732615),(1100,8117414157133615890579),(1101,115465033918152339079282710),(1102,1279091020159754252),(1103,117661570228391),(1104,227052506890262),(1105,4612235510911798231069),(1106,62870636653085369849487502),(1107,1450105),(1108,9335174028461703037104),(1109,945892588104301574292467490895),(1110,3375166),(1111,8523235366),(1112,563017030140674077),(1113,2629929),(1114,1017933926403367090),(1115,33551602663466231273193518),(1116,314470321581150056055650746431),(1117,8117553784115428565140),(1118,3449161),(1119,436900846270709768),(1120,436899746759098376),(1121,436900846270726152),(1122,1153061709319880926),(1123,572024229798355031),(1124,118209647976595),(1125,9335106447525834768546),(1126,3449129),(1127,115461875466333),(1128,14021128846212858257453),(1129,12618144956902162448454),(1130,109413085282471),(1131,21475876912),(1132,13209264933140576059430),(1133,170428463489062),(1134,4686022487209388245054),(1136,2891784),(1137,3210102802481169088534),(1138,226505905651804),(1139,1044961022799282309),(1140,3579091739247999860806),(1141,1711437685778645084),(1142,2891838),(1143,53332622934078),(1144,4161183794),(1145,77380034150470326601253037),(1146,118761685811348),(1147,140754200363223),(1148,194072191664181),(1149,9408974512256620175567),(1150,1148555905367113890),(1151,101716705206406),(1152,68727664902206),(1153,34088417640484),(1154,122060287959190),(1155,38085074455495893823635532),(1156,3514697),(1157,3407880),(1158,1585335794821480477),(1159,3448840),(1160,507912),(1161,69827176415294),(1162,120411020517526),(1164,18791718920),(1166,1017933926738911410),(1167,180324605132841),(1168,945824577910286286126261583916),(1169,62870636653085369849487496),(1170,2293911),(1171,21475172369),(1172,8634116660276118233255),(1173,120960977502356),(1174,210015244755038),(1175,3984951637365066612804),(1176,8633927506343123763357),(1177,68726725247024),(1178,14093884496543895789647),(1179,141303955308668),(1180,2695176),(1181,1044961022799421613),(1182,1148538865957093533),(1183,2293897),(1184,1139538264443338916),(1185,2531609),(1186,53332622835774),(1187,7674638254518985392264),(1188,3800484180132679155720),(1189,828761849185280148),(1190,140754200363233),(1192,18858098736),(1194,11275468809),(1195,154487894016080),(1196,9335097462319832473764),(1197,139104932921528),(1198,139104932921560),(1199,1720444882952634419),(1201,34087410778120),(1202,136903963369620),(1203,27649032200),(1204,3481897),(1205,1130504673687797908),(1206,9445804950007712161961),(1207,29058572324),(1208,193528073035870),(1209,1148555359906652350),(1210,140203706245310),(1211,999917328869679127),(1212,3449113),(1213,136904768676024),(1214,1153061709319880894),(1215,117661570228358),(1216,162730942472230),(1217,29140413874184),(1218,2293765),(1220,15237506057473788264470),(1221,27649187862),(1222,1720480069539602523),(1223,136904298913976),(1224,7674638264415596716168),(1225,9445746397715736682656),(1226,193529013477473),(1227,1121523316177813670),(1228,3121509),(1229,8302007728900404797638),(1230,1013430327178879174),(1231,1153061709118447806),(1234,140754200355000),(1235,9445746394417134698656),(1236,9445746394417134690464),(1237,69827377963100),(1238,208915733127276),(1239,140204444541112),(1240,123709958054038),(1241,1153060609606852796),(1242,9187550532977523703905),(1243,1153061708313157822),(1244,1022420481855627428),(1245,1022418282630906004),(1246,76170591772475986719899784),(1247,1135011021691650204),(1248,1612349146651205670),(1249,9408852906269715611798),(1250,1612345298226036774),(1251,1612345298226176038),(1252,208915733127260),(1253,1071984270167023814),(1254,1720444885033402430),(1255,9445881505702812680354),(1256,936844940499099788),(1257,1130533264211607716),(1258,77380587570812985120686244),(1259,77380661348778229326250146),(1260,139104932864184),(1261,53332622835720),(1262,1585336894333083677),(1263,170428463235091),(1264,20804255763),(1265,125358822563987),(1266,77078171589914098054824056),(1267,170429872848918),(1268,3547223),(1269,7748194937404919201578057411706924),(1270,1153060607593251003),(1271,125359158239397),(1272,1148536666665402566),(1273,1062977070912282788),(1274,1387164214124494853),(1275,1612345298024710185),(1276,140204444549335),(1277,990910679371653277),(1278,1139529467074879645),(1279,9445872513899875115196),(1280,990910679371653253),(1281,1117015317564457080),(1282,62870636594536924620849285),(1283,99515802632220),(1285,1589840493758890006),(1286,25503432811),(1287,68916889231285583149793437),(1288,208915598762076),(1289,139104932896952),(1290,140204444524728),(1291,208915598639163),(1292,1117010915222388856),(1293,1720444884831576111),(1294,9150431836806961201300),(1295,4575283472122610548780),(1296,4575283472122811891761),(1297,140204713033950),(1298,53332622934057),(1299,991273),(1300,170427591024662),(1301,2302014),(1303,1711436584656273453),(1304,1153060608197173405),(1305,1121526065091354820),(1306,9150431836806961070117),(1307,1612464595372122159),(1308,18790817797),(1309,544991086826258468),(1310,544994935452770340),(1311,1612345298024915023),(1312,8120352776),(1313,170437120507942),(1314,9445881511203122577584),(1315,1603340847884836932),(1316,14610298741270820560972),(1317,1148557009174143198),(1318,210015244501051),(1320,8120508438),(1321,120960709066900),(1322,14094897809210108289103),(1323,1711436586065633325),(1324,21475876923),(1325,1477234009393643528),(1326,108312969494662),(1327,66526963810396),(1328,118761685827734),(1329,1026940575633997924),(1330,1711543788650594349),(1331,1148555359436914878),(1332,2531350),(1333,9297974246605583335548),(1334,1265537886321950728),(1335,26391030824968),(1336,3088713),(1337,1148545463832068262),(1338,14094897809208564785231),(1339,990910128676315293),(1340,991240),(1341,815243901531111464),(1342,1121527164602982497),(1344,76170591758970140002320532),(1345,9408979016955356160162),(1346,932341890627543180),(1347,127008023109777),(1348,32947139744651717431099436),(1349,1837529677708247086),(1350,33249260510085932839911446),(1351,23689609224),(1352,4665486585927598045061330173493350),(1353,1819512527466668073),(1354,140204712566957),(1355,981902380337037398),(1356,74959341374829862012354568),(1357,1040425),(1358,140754603163823),(1359,393257),(1360,279249567927812104),(1361,120960776290373),(1362,154486752968712),(1363,436886548726816776),(1364,1603350193599430733),(1365,1477236207812411397),(1366,123709823836308),(1367,1333122117302255624),(1368,1026939476390346884),(1369,9408852909568585629841),(1370,139104932528297),(1371,1153060608667295932),(1372,1126026365982359730),(1373,633901773896631307477961785506),(1374,69822545526806),(1375,563017030140936221),(1376,8634103167071704154309),(1377,3579091739248268337174),(1378,70730573144656898392965268),(1379,1148554809681100897),(1380,77380661366798129219485894),(1381,2941239),(1382,563003285842878486),(1383,9445881505701806047394),(1385,14942434715138039472204),(1386,14610393321811267543116),(1387,8254898198),(1388,563003283896246294),(1389,896315842521899142),(1390,8560329705973257404550),(1391,972892981387763859),(1393,1144052860663341242),(1394,69823657410009289765077124),(1395,188022327492678),(1396,53332622835753),(1397,2924665),(1398,66498484090639526938181777),(1399,1860038328989302806),(1400,14093884495994609451030),(1401,1126026915805282482),(1402,120960776290437),(1403,66498668558093459783843974),(1404,1544804497686716438),(1405,1153061707239112879),(1406,8302034753247350751377),(1407,188023401275411),(1408,9335065933273747423377),(1409,1153061709118496990),(1410,66525151657992),(1411,9445881514501254799550),(1412,1153061707440578750),(1413,13209264929288661360678),(1414,1153061708313141438),(1415,140754602811582),(1416,1139548160517439645),(1417,17114833071),(1418,1612349146651181143),(1419,2924853),(1420,51682885648406),(1421,972895731106570390),(1422,1612349146651205719),(1423,1121520016703504534),(1424,1148557009912316094),(1425,118761350340756),(1426,1612420065151172678),(1427,233650919079944),(1428,140754200355032),(1429,210015244730478),(1430,1153058409308528856),(1431,34088082022438),(1432,1148554809748234456),(1433,9445881507353825247377),(1434,999917878962176135),(1435,8191327264457945694343),(1436,136904097587335),(1437,7969961829221199323271),(1438,8560050449808729710601),(1439,999917328870719623),(1440,136904768757975),(1442,9445746397716005191837),(1443,170432825540630),(1444,170432825565206),(1445,71335183677961894706487477),(1446,9445746396616225063119),(1447,18791194632),(1448,1540282755446358035),(1449,139104127328388),(1450,18790662161),(1451,197370860421158),(1452,8191322758109539254407),(1453,8191286718314249896071),(1454,1130525566757953671),(1455,3506297),(1456,77380661308244735987212496),(1457,9445804952206936891567),(1458,1044962122512498852),(1459,170432825843765),(1460,999919528296767623),(1461,1121523315305283753),(1462,4685968444013859700798),(1463,8006774238283755307172),(1464,7563957791726800871560),(1465,9445795942808591663279),(1466,69521425955105635693084806),(1467,140204712960220),(1468,1648386740299874343),(1469,140204444549304),(1470,121504155836510),(1471,126457663250599),(1472,1333088032106094600),(1473,1139534415280095428),(1474,139104932913336),(1475,38085074460002242498510924),(1477,8560320698775277699221),(1478,1540287703248683030),(1479,77077654891907956163715217),(1480,170430141087763),(1481,66526963793937),(1483,227055460081726),(1484,633901773896631326170330546338),(1485,14094852773212156780566),(1486,9408965504507206680751),(1487,1148557009912447198),(1488,507926),(1489,9445746397714998100125),(1490,991319),(1491,1122425),(1492,1237113),(1493,139103322169540),(1494,18790817809),(1495,1720444884026613847),(1496,314468810017979606455237853228),(1497,950360688592978068),(1498,20670013493),(1499,124809335308436),(1500,193520556818509),(1501,1153051262548844593),(1502,262472608100405039658971807788),(1503,6198813155830516449320),(1504,56827072960676825969641413021031088132),(1505,8412679160296561352741),(1506,1134986279256858705),(1507,628944875140655635248625090734),(1508,1008926177124515936),(1509,222122824515625),(1510,589330189420618157237992784041),(1511,14610298741271156154444),(1512,170430141284405),(1513,117661570228361),(1514,1071983720276967590),(1515,1071984270166999175),(1517,1040453574143393927),(1518,9187514498681939878094),(1519,1612349146651090995),(1520,1071984270166507591),(1522,5838979125),(1523,12618969110135272095766),(1524,572010484829044758),(1526,207263780880446),(1527,1139534415280136325),(1531,507957)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732746,get4 s2732746 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732746 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ef224cc5330931 0xd74227460b87ba 0x2194346c3e30cfb 0xabc0c388da8e1f) (w 0x33e0ba80ce8e57 0x15e02b80c901b1 0x267a3aac4351565 0x52c11b476b8b8e)) (q (w 0x1434154897c8eff 0x14e04280528f3f 0x1eb625984ff1395 0x2f523dccb770f05) (w 0xbe23e1c47109fe 0x127202dc2d900b6 0x150424447cd82de 0x1f5625984888fa3))) (q (q (w 0x1f52405c0cd13bd 0x24c0e147d588e2 0x1f9604987e48387 0x24c2144c0930511) (w 0x24c41e482f8126 0x232e04988ca907b 0x3246dc09313ad 0x24c009400d8126)) (q (w 0x5e04980168027 0x2aea46fc0931505 0x24c56249178126 0x24c60498ac09237) (w 0x2e6208ec0930239 0x24c5c7494f8126 0x6d604981b492a7 0x24a24b0c0931799)))) (q (q (q (w 0x28443e740938126 0x261e00686929253 0x19da312c29d0c49 0x4c33f499f802e) (w 0x29ca4d0c00d002e 0x4c4c349a38976 0x9324ebc017130f 0x12424efc13d0272)) (q (w 0x2826260815309ce 0x28b600680170ce1 0x2bea527ca9d11b5 0x29fe4658a738552) (w 0x16ea541c2a90385 0x219e2a2822710ce 0x8c201bc075006d 0x12dc5b24ab38a6e))) (q (q (w 0x34009899e9577 0x2b06237847c933f 0x16e2562c2a91739 0x29fc41a4ad189ea) (w 0x55c55d48358b7e 0x1b6e36d89c094ff 0x2aee10782130385 0x1e4570c0e70385)) (q (w 0x42e14481110216 0x28b2118c14b0461 0x5042464a2d8026 0x5de0f581769687) (w 0x1ea2405cb911016 0x71c3674b6585ae 0x2e3e18b82f49713 0x1734233c36308cd))))) (q (q (q (q (w 0x130427187d09723 0x4dc25647d18cc6 0x15a25cac4bd026f 0x13142b44b998986) (w 0x2ef603f8106973b 0x25622b2c4bd0ac9 0x194388495982a6 0x2f5628184aa979b)) (q (w 0x222e0e188fd1115 0x219241fc83f15cd 0x10cc5c84bd982e6 0x2f8e21d86e89723) (w 0x122a5f5c5cd0cc5 0x222a5f8c4e30982 0x1af4270488b905e 0x16f44424bf38bbe))) (q (q (w 0x89c0a881c297eb 0x2fe6417824b04a2 0x5a5d8c4dd1761 0x36a201c3f30806) (w 0x143c2dd495192a2 0x2a9655280da8a1f 0x236a5a2c4051689 0x110c5f14acf959e)) (q (w 0xfcc201898697c7 0x70c0498bd487e7 0x1ad45ef825c8807 0x2e3434586870c8e) (w 0x293e2078a4e930f 0x2e7c14b84f5130d 0x13d425749879642 0x107416d8a8c97bf)))) (q (q (q (w 0x210e42189c097f7 0x11aa22bc45709bd 0x3a408449c186d2 0x2f7e1688bde8213) (w 0x1ba25fec089013d 0xa643124bff8692 0x242e032890a8c4b 0xbea600c943101d)) (q (w 0x4e45f84c0386be 0x186630c818e97e3 0x12a40b482d111c5 0xd4c4094c058956) (w 0x2b72409c5790b6a 0x5a44cb4135826a 0x250c06c499785a2 0x143628684aa81b3))) (q (q (w 0x190c4b486b50315 0x25bc36f418b828e 0x301e4a182368c87 0x14360e180930a19) (w 0x302627f85010ffd 0x70a605c4eb0385 0x74c2944c0d854e 0x8444c84c0f89d6)) (q (w 0xac442a895e9323 0x2f7a42ac29f115e 0xa9c54148af82d2 0x27ce25989f292bf) (w 0x2682541c12908d5 0x21925efc8130876 0x9c41494c11843e 0x20e01780828527)))))) (q (q (q (q (q (w 0x1d525f7c3bd17dd 0x4a40de47558256 0x2fc609f8bf0837b 0x2f7246fc44111bd) (w 0x277c5fc4bdd877e 0x2c2e0b98b0a93bf 0x2482001c0031015 0x1c365480b899e)) (q (w 0x152c1ce848715ee 0x102c12585450b3e 0x121e14780bb04a2 0x219a43bca3110ed) (w 0x1a45a74867827a 0xa5c2078b969243 0x16f42bc87311606 0x2bde1a284a89463))) (q (q (w 0x16742d0857d1815 0x2e143bd4b4f8512 0x302e565849a97f3 0x213a609c4351069) (w 0x22842f9484f93fe 0x20fc29d88e29143 0x18c4a8483f8196 0x141c18888da92a3)) (q (w 0x103c2de88c50a0a 0x110c154850e93ff 0x1cc40fa87c28a1f 0x12d4285833e982b) (w 0x2e5c327433f88e2 0x17245944c178566 0x2aec479850c9833 0x232c4f681c28a1b)))) (q (q (q (w 0x1d6c27f84aa93db 0x258260dc13b027e 0x6ec281875917a6 0x5c00682bc92c3) (w 0x21fc11b4bd38026 0x301e60380dc983b 0x30860348c1f828e 0x1fb42d38a551171)) (q (w 0x1a8437d8bb9099e 0x1cfc3ec47ed8a6a 0x51c60e48b98f66 0x260e0a3898294ab) (w 0x2c6211aca690469 0x35a58cc377018a 0x53400047ef8fde 0xac2000c77f046e))) (q (q (w 0x80c4324c1d89a6 0xfd42038a2c9847 0x1e263508788984b 0xe7a613c7e301ad) (w 0x2e40884c298062 0x2240914c2b80ea 0xe941ba87ec985b 0x101c3744c2f882e)) (q (w 0x7cc0e14c3187ea 0x18b602f862c83e7 0x17cc2fe87f7185d 0x27d41628874985f) (w 0xc8c1674875829a 0x81610282b29867 0x155427a8be117d9 0x1354065882715e2))))) (q (q (q (q (w 0x1fca26ac0cb0ffa 0x22bc4264be18bde 0x1a4a426c87915de 0x2cc44c48798166) (w 0x8dc0e382b49133 0x30d643f87f295df 0x30e64078c378bea 0x32c3fb88271099)) (q (w 0x2b84090484d882e 0x2b861a4834703fe 0x1cc261dc0cb1741 0x21343c28c3b052e) (w 0x1cfc3bb80d70be6 0x32c61c8781097a 0x9945fc4c3d974a 0x30e45d287810926))) (q (q (w 0x4ac5804bf9987a 0x4c00b82b6987b 0x30fe16682c90622 0x24c400b82bb0739) (w 0x24c61888013001a 0xb6602c82d90fe1 0x2ebc44482a11781 0x105c1ad874d06ea)) (q (w 0x2ebe18a82f88e9b 0x2e6a16cc0c905b1 0x105c4724bc18196 0x29c3a6844c91cb) (w 0x105c2678909108a 0x2be4320889a899f 0x190620b829f1692 0x2a4a3a6c3c31831)))) (q (q (q (w 0x226e15a82b10536 0x275a620c443173d 0xe92621c3f5080e 0x49c08543a586ea) (w 0x11344ee8a488217 0x21404c4a499772 0x2a2e3138a8a8133 0xe5a622c2cf1705)) (q (w 0x35a623c3f506fe 0xa9c5874c37986e 0x20d45398c310386 0x1d4c4128a9517c6) (w 0xc441bf854c854f 0x310241ac13d027e 0x2b41164be38a0a 0x253a056c54d073a))) (q (q (w 0xe5a620c5790552 0x31262cc8af50d96 0x1fbe16b80cb0fdd 0x30fa2f2c5e505f5) (w 0x1f4633187d10af6 0xe4461f857b0cc5 0x138c53e8a330a02 0x14e46054c4b9832)) (q (w 0x1c52471c8e304be 0x14f44c34c0b80ca 0x5bc3fd88e3081e 0x1ccc52747fb85ae) (w 0x2a542bc87fb0fde 0x17cc06b47fb8196 0x32c3b38a31130f 0x2c843988bde9463))))))) (q (q (q (q (q (q (w 0x2b1c1bf8ab8949f 0x97420789ff0436 0x1ff45278297172e 0x28c403480db0be6) (w 0x32c54a88250af2 0x28c61c8849093ff 0x12fc4d983890482 0x28542bc8b7709c6)) (q (w 0x9043fd89fe8483 0x20fc29e88e28483 0x20fe2a183968ff7 0x2c0a471cb17046d) (w 0x110c5394a4f884e 0x88c0c3831e94e7 0x107420d82ad0a76 0x1ff45cb865704ba))) (q (q (w 0x17d42f985fb0d4a 0x32c03480db12c6 0xb1423e431f853e 0x101c5e44ab98292) (w 0x2dcc0e14b1787ea 0x15042be89591576 0x24c24acc4c109c6 0x2dce362882309d2)) (q (w 0x2f7e1fe8af51889 0x1fea622c9590fa1 0x31360b787fb8196 0x313e0b782d70ff5) (w 0x2fb44c4829715a1 0x2fa568c0cb0da6 0x15045a54c518152 0x198c509886103ae)))) (q (q (q (w 0x2f7a0ebc4bf09c6 0x150c5c148618a86 0x2f455b859d0d96 0x9944ec4b4b8486) (w 0x2d361b18b4c9707 0x2d2a5b9c3fd16e6 0x12fc39f4b4b87fa 0x314e18882ba97bf)) (q (w 0x1ff43fb82d117cd 0x36c0b485f3095e 0x27b262ac0cb12c6 0x85c0d5428d851a) (w 0x1fdc20783a893db 0x2b4606586d315a2 0x29ce5878a731819 0xf7c606c64b1795))) (q (q (w 0x11342258bb906b6 0xd741f2844e98af 0x316e10182b298b3 0x31646064c5d853a) (w 0x1cbc62b84150822 0x19c5c04c5f8fa6 0xbf4510818e9703 0x177c0a480610902)) (q (w 0x18632582c100b6 0x247a17ec2a118b5 0x91c1ce4a2185ae 0x8440e149d593aa) (w 0x3186044812098b7 0x1cda41fc83f0b39 0x11dc08842498492 0x19241f64477941e))))) (q (q (q (q (w 0x1fdc455844c87db 0xd6c2264649904e 0x318e10382b49157 0x13ea632c321089d) (w 0x197227dc5a703de 0x2a8c17c45d38ba6 0x19763ee82d706e6 0x135e106821d09ad)) (q (w 0x2a8e2658b1d0f81 0x271c31081ed0c75 0x14c231dcaa3163a 0x8416349c78402) (w 0xea2010c2fb05ea 0x31645e7844d05e2 0x113c5dd82b49547 0x16fc2718b7707b6))) (q (q (w 0x1b7442286df0cb2 0x25c64b8852e963b 0x2eee065884d130d 0x24f216ec4f505b9) (w 0x17c555493d86fe 0x2d461bb8b509557 0x2fc41fe8c4517d5 0x14146078292988b)) (q (w 0x262412c849c8527 0x17346224259911e 0x26242d283a8981f 0x15643698bed0fee) (w 0x17c17c4c458196 0x2e1c34885d70586 0xdd426583430842 0x33c57389890752)))) (q (q (q (w 0x2bfc16b888f0196 0x227c25540cf8fee 0x12ec26a42c38952 0xa7c26a4421853e) (w 0x175e4c285de89ab 0x1a462ac84d50da5 0x227e3bd8c4f0eb9 0x227a4c2c5f10fdd)) (q (w 0x1774314489f9872 0x1eea5c3c20d1313 0x2e941534c67983e 0x2e94626876c98d3) (w 0x9043b84c6b85ae 0x2fa60658be898db 0x313416b876318da 0x31ae16b889f18d6))) (q (q (w 0x17e43fb866b0cb9 0x3742fe87890be6 0x1f6420b83c500d2 0x17242df87af0eda) (w 0x19765d28c6b0742 0x17cc57c88271735 0x32c4ff80db0f92 0x27aa3c4cba50f8a)) (q (w 0x1e243d449ff86b6 0x197444f876700d2 0x2e9432e87c50b92 0x231c57c87448cbb) (w 0x21923a2c4170196 0x313c3b6429b8536 0x2dca3c4cba50f8a 0x1e241e189d91696)))))) (q (q (q (q (q (w 0x19742e6865d113e 0x19c30c844c8cbb 0x18665fc865c80cf 0x5123c4c29f11d9) (w 0x233446989eb05e2 0x1fb41ad87f7104e 0x2ee432786530cb2 0x1e2462b89dd089a)) (q (w 0xbc620b828d03c6 0x3345e5888900c1 0x18743528827117a 0x1a5434c8a0b0cb2) (w 0x112c19b86a10d2e 0xa7c17883db1862 0x1cb43a987cb0b0e 0x18620b8ba510ee))) (q (q (w 0x1f62066cc2f01b5 0x1eec2498c6900c2 0x197430c8ba50eda 0x19a030cba50f5e) (w 0x27aa033c20b06be 0x2fe2178c80b0aea 0x186632e8575845e 0x49c3888a3500cd)) (q (w 0x102c05d828f08ee 0x19e20b8ba50eda 0x196441382fd05e1 0x1a5416082d305e3) (w 0x113445f88c30d42 0xbc434a4477882e 0x80c4ff42f18d42 0x51462c844d13ba)))) (q (q (q (w 0x209c4668845031e 0x1e2632786530cae 0xbc44ee864b1839 0x105c23b835b06ba) (w 0x52426742f198c6 0x195c3c487f7104e 0xbc403484170c9e 0x1cb403480cd018a)) (q (w 0x1f2c32e849300ce 0x2e943ec876d0f76 0x1842df86190f02 0x2eea030cba50f5e) (w 0xa32033c65d0972 0x31542808503162e 0x1d043b18069053e 0x197425c8bf900ce))) (q (q (w 0x3152033c0610b92 0x13fc3988069052e 0x33625c87631172 0x17f432b86a118bd) (w 0x1a406580db0bf6 0x3341208c6d0293 0x17245fc887700ce 0x18632e8061174a)) (q (w 0x1972033c29f0ee1 0x1eea066c0610e9a 0xa340f1876d063e 0xa9c3ec83fd0ea6) (w 0x33432e8bf9174a 0x33603085cd00c2 0x1bbc1588a650c49 0x90630286070ca2))))) (q (q (q (q (w 0xe22153c78b0999 0xc7e1df82f18972 0x154a23bc3c11661 0x20142c644cd8dae) (w 0xdf41de83b2899f 0x197628089ca8c33 0x118a36bc5c91895 0x173c3d8446382d6)) (q (w 0xcec29c83a28e63 0x5cc42143a38a42 0x235425442a5854a 0x19453c45398956) (w 0x2bac523474d8e0e 0x36c4bb82fa8f13 0x1b7c36e85fd1212 0xfc461e874c8f17))) (q (q (w 0xfc636283bd174a 0x1532155c1fb0555 0x1cf23a6c13d027e 0x2fc36c47ed974a) (w 0x202e1be83bd17de 0xecc2a6849f08e5 0x210e1a7852c893f 0x227e1a2801305d5)) (q (w 0x24f245cc069151d 0xb8425448bf87ee 0x81c53748d38a16 0x299450b862291ab) (w 0x11c425a84a8927b 0x1eb402887c29397 0x30fc1fd839693ff 0x57c4dd88e69417)))) (q (q (q (w 0x9d613a8294946b 0x126a537c3dd05fd 0x10406d803d007e 0xfe05d8aac807b) (w 0x10615c82bb0765 0x62547c5cf1651 0x2ab61ed83e714ee 0x95c575c5d10a61)) (q (w 0x10a41f842578976 0x2d2e25a848c87e3 0x2aa45c683cd0c75 0xcec35287f7111e) (w 0x36c2f285f50be6 0xb5c23784930fe2 0xc041918bc6879b 0x1fdc4148b8c96e7))) (q (q (w 0x35c2fa85f310fe 0x2e6e279852a9053 0x275a5e3c05d0ec1 0x1dd260ec43d086e) (w 0x138c4f94c2f974a 0x30f61be874c9863 0x4fc09d8011026d 0x2e3e18e8b8e826f)) (q (w 0x30f21f5c32107d5 0x20cc20f4c4b8af2 0x20ce2168a4a883f 0x122a41ac57f1069) (w 0xbd2525c13f0272 0x26ca290c52105aa 0x123a62bc5790b7e 0x317e09f813909c6)))))))) (q (q (q (q (q (q (q (w 0x214a634c4f7083d 0xd56091835106aa 0x1862336c66d0d6d 0x103c2d8485385d6) (w 0x31ae1a282ea8b63 0x161418583d717b9 0xc2c182883487af 0x1d341858584906b)) (q (w 0x31b61be81bf17ba 0x1612637c42d1361 0x1d340df8c6d084a 0x2ec14a4c6d86fa) (w 0x4f40d98249049a 0x4f639b81bf0272 0x10940d9c3ef08c9 0xc2c21288528493))) (q (q (w 0xfe1ff803e852b 0x27c2429c3c10765 0xe6a4f8c2bb0572 0xef41cb4c71877e) (w 0x214e216885298e7 0x2192083c079020d 0x31d61f183dd082a 0xf6c1f38a070739)) (q (w 0x1a40658a4098ef 0x31ee2128b3498f3 0x15fc2c0850d0951 0x2c0c27f84bb0a82) (w 0x14d41d3450d8b8e 0x17ec32b8bca98fb 0x1a463fc0cb01b6 0x1e12640c8850ee2)))) (q (q (q (w 0x12141cd42198432 0xa6463a44859646 0xac4227844d03ce 0x1fdc5734c75856a) (w 0x2e72641c2d70d46 0x223c31d4b9d84c6 0xd6c1ae85f30822 0x124c2f280db0fe2)) (q (w 0x13144f64c8585ae 0x154032871513db 0x32c3fd8169190a 0xf0c3d9878504c6) (w 0xefc3d282d70f7e 0x27b613189ec990b 0x31da643c3e70e5d 0x31d422784dd08fe))) (q (q (w 0x17f435286570d42 0x24dc06d85f50bf6 0x32c3d987d90fa6 0x28a4468820c88ff) (w 0x17cc35288050ffa 0x41431780db0bea 0xd7449b8acd05fe 0x1f643e9847f06b6)) (q (w 0x2e5223fc0cb0f66 0x14ec236825f02d2 0x17cc3fe818508fe 0x1f64131856501b6) (w 0x225a23fc7a50196 0x2f3c403489780d6 0x97c312853700e6 0x2a8a039c3e704c2))))) (q (q (q (q (w 0x1cc3228689108a 0xf9c12080e301ee 0x4742ff826b0e5e 0x17642ef81690126) (w 0x16402f81ab0eb2 0x28c1c0847f00aa 0x85c56688970cf2 0x12f43e9875b126e)) (q (w 0x159438a87a50196 0x8fc3d987d904c6 0x1efc0a881550282 0x2e741df83c302ae) (w 0x5f44f640738fb2 0x1cc434867900d6 0x1f6413181550e2a 0x195c3508c7480e7))) (q (q (w 0x36c49b85fb0bfa 0xd7c03281050412 0x1f242b280cb00e6 0xefc3d987a5190a) (w 0x98c0ab8b9d0786 0x1ce3ec87850fa6 0x8261e185cf0acd 0x8fe1df8c4f0f49)) (q (w 0x22c2120cc4f0f91 0x8fc3b8426b8ada 0x1ecc0798148847f 0x1dc41df87a50786) (w 0x105416987f08293 0x11fc346864a88ff 0x15962fe8acd0d42 0x32c3ed80db1902)))) (q (q (q (w 0x1ecc3e9855f10ee 0x17fe1df87a50786 0x159663f856501b5 0x17fc5c287db0196) (w 0x1f4c0a4872f0972 0xefc3d283c30f66 0x8fc3e4877100d2 0x8fe170865c8293)) (q (w 0x232421f8b390cf1 0x16541ea8a81187e 0x220c24185630a9a 0xdf40ae815f0736) (w 0x1dc43d2805d12ca 0x49c6304595888a 0x112c1af840f0e2a 0x17f407386a1089e))) (q (q (w 0x161454084a1187e 0x153403483d501b6 0x11143b88483071a 0xb4462640e787b6) (w 0x4c3e4808d06ae 0x147c28a84e5136a 0x1e1c2448679081e 0xdcc2a3838106fe)) (q (w 0x1dc41ed80e70736 0x302453e408d8196 0x17cc3fb8b8d0f92 0xdfc164806901b6) (w 0x2341cc839f06e6 0x1654065877102be 0x1c54042809a811b 0xc8c5b9835f0e2e)))))) (q (q (q (q (q (w 0xafc03482cf154a 0x58c0d881d103b6 0x151c1c080350cf2 0xb43b88399073e) (w 0x136c611818e805b 0x20143c98969142e 0x36c46a85f50bf2 0xdcc3c3841500d2)) (q (w 0xb41ed89ef0736 0x1f4c2ae808d0f7e 0x32c56687710282 0x8ec12285950fb6) (w 0x2365948240805b 0x9142ca8771005a 0x24dc596402d8476 0x1dc462780610f92))) (q (q (w 0x16540168587088a 0x1e140a4823b048a 0x313c3c787c8805b 0xf9c10c872e80c3) (w 0x1843ec40e787b6 0x12fc4bd40618ee2 0x1dc403087a500ba 0x1e14039802d0292)) (q (w 0x2343d2402d8fb2 0x9142ae848506fa 0x2532030c7710412 0xb43d980610b9e) (w 0x1f643c280730292 0x18625f894c805b 0x1a460340738b9e 0x5263b88141011b)))) (q (q (q (w 0x217a0e8c0351851 0x1222104c0cb01b2 0x8d210cc4bf09ca 0x23dc11ac7a50196) (w 0x203411a4483843a 0x8740a084830342 0x10541ad84a48343 0x120e45080da846b)) (q (w 0x682250c05902ea 0xdf463841a18c36 0x161640787a48a3f 0x165606880d30cf1) (w 0x16540cc840f0a49 0x7140d7862b041a 0x31c20b3c7d302ce 0x59c1be80350062))) (q (q (w 0x61411785850532 0x194415882b503ce 0x18e443f85fb108a 0x1f6401681490342) (w 0x217a0b3c02d047a 0x1ffa0d0c0c114d2 0x66459183d1087e 0x6be1df837d12ca)) (q (w 0xe1211ecc0110bd 0x102419780bf1466 0x10e43ff8c3f072e 0xdf40cc81af087e) (w 0x68411e87a5077e 0x59c0ac822f0282 0xb63ec802d0292 0x289c01641498aaa))))) (q (q (q (q (w 0x5220b3c1570ee2 0x5040b387850c86 0xfbc1fd889e8293 0x2aba0b3c46508d2) (w 0x6dc3b841a180d2 0x320d7c201042e 0x266a0dbc40907ee 0xe8402e423d85c2)) (q (w 0x1dc40608a508b0b 0x1f242378a3a8bff 0x161404687848c37 0x16160a487710282) (w 0x1ecc1de837d1095 0x161601685ff0b0a 0x17fe01a837d1561 0x44c0d585e304cd))) (q (q (w 0x14ac04d80a1094e 0xbe402a84bb035e 0x44e289871505a2 0x28604d81190141) (w 0x2840d181930959 0x19e408983bb042e 0x11bc38a87c90e96 0x242423e851308da)) (q (w 0x1b5436e861d0d4a 0x153c0a085570dbe 0x1ecc01a82bf06fa 0xcb419185950227) (w 0x17fc1de82cf0d96 0x1efa08cc0350f7e 0xa5c38f41938c36 0xcb419181128347)))) (q (q (q (w 0x2b9416786cb085e 0x1efc0a0875b0326 0x4641c98035057e 0x165401681490b0a) (w 0xa743164113806a 0x67406e86cf0186 0xe426e80d70e3e 0x2d41ed86790f26)) (q (w 0xc411b8785072e 0x17f40c2837d0282 0x154c36a86df0bde 0x5243df85850226) (w 0x44c1be839b005a 0x6ae1fd89c08233 0x103c33c80c1166d 0x1e1422589e30086))) (q (q (w 0x155c36e884510de 0xc41ed84070ffe 0x311c1cd83970f66 0x50408c87db1756) (w 0xb40a4811306fa 0x46642f87848063 0x1ffc203832f04ad 0x1c540d783c7150e)) (q (w 0xd6c1af835d120e 0xf6c431844b06b2 0x18741d0854f0fa6 0x155c36e88450dbe) (w 0x1d2c38a41af8f66 0x294c05a819d0cf2 0x155c36f85fd035e 0x95e0e586ce835f))))))) (q (q (q (q (q (q (w 0x14fc17983cb10c5 0x89406183791482 0x155c36a864b0bbe 0xcbc312871e865f) (w 0xf416082c504ae 0x64c2378a3d0b12 0x4640aa81af0f92 0xef43d981410fa6)) (q (w 0x223c36f85ef0bfa 0x155c36e88450da6 0x161408987bf0062 0x2902018c02d0292) (w 0x2b7a089c059018e 0xa644c441198702 0x2e943d24149841a 0xb1a016c02d0062))) (q (q (w 0x173c2304031862a 0x11c45a5419386c6 0xb1e21c8c3e835f 0x257218ac3f70731) (w 0x2d41cc432f897e 0xb7c4e543798702 0xa7c5fb42df88e2 0x11f6217861e8797)) (q (w 0x1e02253c5c71489 0xc2c206453f8aaa 0xc944eb45858602 0x11322f1c3d1068e) (w 0xd944eb45ff9172 0x2b5c480436586d6 0x16f425f88f68c37 0x344116462d8f06)))) (q (q (q (w 0x15344eb82791636 0x3124239840707ea 0x23dc2bc8265097a 0xefc3c185bd101a) (w 0x312213cc62d06fa 0x204c21b89d7080e 0xdf431682791642 0x1e0c2de8579077e)) (q (w 0x11bc0658a8c84f3 0x13d45fc877b0e72 0x16f4590897d081e 0x1de413c87750f06) (w 0x18b639b8c4084f3 0x16f43168be31885 0x1ee413cc2790f06 0x12fc14989b28c5b))) (q (q (w 0x18b42058c431026 0x9e43c185bd0af2 0xa4e0fd81c284f3 0x992316c11708d1) (w 0x191623b8643898a 0x1dea344c8450d55 0x9e43c28bf90e8a 0x13144ae42798f06)) (q (w 0x9e43ba874b877e 0x17f40ce47598f06 0x2a1428847878cde 0xd7c4ab819c8f27) (w 0x34c06880408f73 0x1c05f404195ca 0x191c35988d89027 0x212e1df87748d67))))) (q (q (q (q (w 0x1d64132427984f2 0x9e63c182790fd2 0x1d661b1836913ad 0x9e43bb81851705) (w 0x131439f48698f06 0x1e0c434875d0e7f 0x119213cc2790eee 0x4a44d48ba307e6)) (q (w 0x31441c243f3885e 0x259457a8a8f017e 0xfcc0fb83db06fa 0xe1613c86450f0a) (w 0x150c5ae842310a5 0x191625f8b3087e7 0x14c429781dd0525 0x26dc4da429384e2))) (q (q (w 0x1bec35986f88a5f 0x105c40c46b38b52 0x12ac02888fe9033 0x13943ea48698952) (w 0x2da417547d5987e 0x24641dc40fd81fa 0x17f448482f905a2 0xafc2ac86df0dba)) (q (w 0x117c3c2488380d2 0x303c3bb8559163a 0x1642ec48978982 0xd6443148a180be) (w 0x25fa45cc77707b6 0x47a46cc7ad13fe 0x20443fa48ff810a 0x22e41f7875892af)))) (q (q (q (w 0xe161c285669173 0x1ddc3ac83ef0eed 0xd241a289569313 0xf6c476844e92af) (w 0x178c1ea85b7052e 0x7da1eac98906b2 0xf543c288ed87b6 0xf5645c878104f2)) (q (w 0x266e1df837d0765 0x113c4d9c9e90d41 0x266c3ba835907b6 0xf542f189d7068a) (w 0x22e43c083251312 0x178e3ef886487ab 0x1e143efc8ed04f1 0x22e43c083d50b86))) (q (q (w 0x8632d802087ab 0x196e185842517b9 0x275a45ccc1d1605 0x1e124c4c439087e) (w 0x10f451149c18882 0x12cc11f49e98a0a 0x13ee27d85aa847f 0xd6c2d3834105e9)) (q (w 0x1d6423043418832 0x10641ad84488b4f 0x95c5c484808893 0x12062a886d50d4a) (w 0x11922d5c06d1409 0xeda4f6c46907aa 0x6343ae49ef85ce 0x27402a806b0402)))))) (q (q (q (q (q (w 0x2fc04281270132 0xe64381832d0646 0x103c4c48525072e 0x1c00780d30772) (w 0x1b7430e884506fa 0x230a0c6c5590dbe 0xedc1da82d1081e 0x126c26e8bd89187)) (q (w 0x223c5238aa9142e 0x1a5c34a86a5100a 0x82c2f6449b88de 0x203432188f68bdb) (w 0x49c59d8098940b 0xb3c349832d01a6 0x2bd44b283970166 0x1c0c38e835907b6))) (q (q (w 0x1494486844d0896 0x1ddc207827906fa 0x1a54413892c9447 0x28142e782791446) (w 0x2e443c4a23881e 0x1c0c24d812e90f3 0xbc3198413137a 0x275c19b8ab10056)) (q (w 0x1ddc13c85870efa 0xb443bc8a050b9e 0xf6c1cd82bf1646 0x2f7224dc37d0732) (w 0x266c3bd849b0616 0x16145ee449b9446 0x126c43c8c5115ea 0xdf45118b390332)))) (q (q (q (w 0x28142e782790b0e 0x66405482b88937 0x2142054c99b1672 0x18cc13c4a23904e) (w 0x2f7443c85848c67 0x161c319840f1672 0x28142e7877704f2 0x34415c4a2987b6)) (q (w 0x1cdc4cd8b390332 0x2c8c1cd82cd1312 0x28a624d837d1452 0xe5c05482c91311) (w 0x126c5148af512ca 0x27ba24dc37d0e6e 0x18ca514c37d01a6 0x28a443c871d07ce))) (q (q (w 0x28142e7877704f2 0x2bd224dc40f0936 0x1cdc24d80a911da 0xe6224dc27906fa) (w 0x126e1be849b0fbe 0x103c24d8b7d0f01 0x10ac1fd89d68c67 0x18ce1e886330eee)) (q (w 0x21c2075c0eb015d 0x225c3c146338c66 0x85c2608aea8fbf 0x23ac26c85870b46) (w 0x144c3ae87030fbe 0xafc24d87811106 0xf563bb83d507b6 0x1dec5238481143d))))) (q (q (q (q (w 0x218c4ee835d150e 0x1e0c2058c430e3a 0x144c22487031356 0x1a941ed83d50ef2) (w 0x211448486d5100a 0x18cc3bb85530dba 0xe6415f849b0f02 0xf561be839b06fa)) (q (w 0x1b64224c9ab0f05 0xf6c1be849b0f02 0xf561be839907aa 0x1e041ed84070891) (w 0x12404c44498936 0x27bc3bd818d024e 0x126c3c0837d10f2 0x24fc050409987aa))) (q (q (w 0x289c30f875d042e 0x1c0c04c80bf001e 0x1b742fe89090a26 0xc8c19685510dbe) (w 0x1ddc1cb8af5057e 0x126c3c0837d0e6e 0x266224830107aa 0xcc05f800f08f9)) (q (w 0xe5c07983010e6e 0xdf404c844907aa 0x1c0c1b281bc8067 0x154436f85fd033a) (w 0xcc38e83050132 0x1e02019c49b0f02 0x30424d80998086 0x3c40940338066)))) (q (q (q (w 0x6f64368674831b 0x1e0402180c11209 0xce01989890936 0xefc1b2c45f0f01) (w 0xfdc08440338066 0xf5656a8a488213 0x10a057c0ed015d 0xb3452944498186)) (q (w 0x120601989c088fb 0x231224dc5bf1049 0x15e42db894f03f6 0xcc24d87848c3f) (w 0x2a44b246338f06 0x1b661be83bf15ea 0x1e141de85c70b4d 0x169e24083db0066))) (q (q (w 0xdb403d804b0135 0x15438182170776 0x29e40ce875d0182 0x1c7443c8a270086) (w 0x156436f85fd07ce 0xdf418285a70eee 0x120436c87810c66 0x1d723efc73707b6)) (q (w 0x12c48f809b042e 0xdf459f82d10092 0x12e24085130e06 0x228406d897705f1) (w 0x12c34980a31027 0xcb419185910cea 0x1f7c52982bf0596 0x1b742fe8909108a))))))))) (q (q (q (q (q (q (q (q (w 0x1ddc1ee85590dbe 0xc4c1be877d0b4e 0x120436c8781060a 0x12e319873707b6) (w 0x18ce17188bf13ad 0x2cfc02580330f0a 0x16aa3efc48106fa 0x1d741ac8217024e)) (q (w 0x16ae168891f05ea 0x22fc0938a8513ad 0x304342875d042e 0x144c38185ab0776) (w 0x294c15f82cf005e 0x12c019878506fa 0x1b7448486df0bfa 0x120436c87810ab2))) (q (q (w 0x21e423a873707b6 0x187a2d5c7770fbe 0x204c33a47df8b7e 0x1a4c15f80a30b22) (w 0x1df443c847d14a6 0x242436f85fd06fa 0x1e042ac86dd108a 0x1cdc1ed84810db2)) (q (w 0x34c31983ba8d27 0xf742d587790d26 0x12c1be877707c6 0xf6c24087df0f06) (w 0x16ae39b80330f0a 0x2cd42bf88b90529 0x16ac1de85a70b8e 0x12c019878506fa)))) (q (q (q (w 0x34c5ac404b8902 0xf9c3ef8782852b 0x120401987850eee 0x12c38e873707b6) (w 0x169e45086748097 0x1cdc1ed86d90131 0x1e144e180c10902 0x12c1de837d0066)) (q (w 0xcc1c487848097 0x170c2b34099877e 0x1e041df80990c86 0x16ea04cc0330f0a) (w 0xce41d144818756 0xe8e20b86488673 0x7ce13881d303e5 0x7e06e801f10dd))) (q (q (w 0x2e6a2d5c4930c75 0x4c44b08301068a 0x26d42a4811d041e 0x4c613184c512f6) (w 0x18ce4bf834d10d5 0x1de16580770669 0x93a1c3c3871169 0x1a4582463b816a)) (q (w 0x13c60ae84f08c87 0x28b2324cc3f0911 0x2192349c3ef07f6 0xac42c981e70632) (w 0x1c765328a17056a 0x15e51c80570bb1 0x19ea16fc4b505bd 0x2c00a8ba51896))))) (q (q (q (q (w 0x2de441648138022 0x182c2264825938a 0x97a305cbb90896 0x16ea0bbc25d02ee) (w 0x21ae2b68533164a 0xabe15781cb0b19 0x21be1f783fb0dd1 0x3aa438c3fd162d)) (q (w 0x2f451a40eb8456 0x1976259865c8457 0x255a1c1c38318f5 0x2fc44ac4879887a) (w 0xd5622183549107 0x2a2a149c1f30525 0x13dc5fd48978996 0x22e61958b72916b))) (q (q (w 0x254211ac2d30469 0x27542d048eb8416 0xc5e18b868e920b 0x12821a5c34b15c1) (w 0x284449e44a1818e 0x1c76508871c8d1f 0x247e065821d1809 0x24f62e3857f149d)) (q (w 0x143249fc4d91359 0x7c4255450d886a 0x26fa0f8c54111fa 0xf242c749518362) (w 0xd8c53149578ae2 0x228406e495986d2 0x11ee0e3847a92c3 0x1e5c4bbcc4f0f51)))) (q (q (q (w 0x2f428f81af1313 0x19724dfc15f059a 0x11c410c801305ca 0x270614f86b28cbb) (w 0x2ada4eac42d1669 0x20c459549ef8b9a 0x12fc5a04831853e 0x28461318b6a940b)) (q (w 0x14dc12982af08c5 0x2682112c2250446 0x172c19386c506c6 0x1e6c5d287c50786) (w 0xf0c20285cb1506 0x94e3cd8ba50f8a 0x10162e68b45085e 0x94e20283bd04a5))) (q (q (w 0xa7c12e822504c1 0x7ac0f7849c844b 0xbec01882f883d7 0x6ce21481b28063) (w 0x267c2dc88790c59 0x2ce41fd83ef0846 0x1d5c36c899b0332 0x11dc21685c50782)) (q (w 0x10160608b1e83df 0x131422287311299 0x2e5c4b344298ede 0x118e14f80cb00d2) (w 0x1f1c23bc3c3151d 0x2362316c429189e 0x18b43d1433f867e 0x26a432d899e90f3)))))) (q (q (q (q (q (w 0x1cc41e18b290356 0x1f1a32dc879088a 0x21e61788731989e 0x116622c845b0db1) (w 0x2ca43e3816f12c5 0x1e8c1be840508b2 0xf0c3ab829f0c5a 0x101621480690cb6)) (q (w 0x1f6c0f788790f45 0x7be1e18429080a 0xc20c5c18b04bd 0x196439540318ba6) (w 0x1a841d144058c8e 0x14ba1d1c5f30bfa 0x16da214c5c309fe 0x177a22cc57f0876))) (q (q (w 0x28e432c8bcb0892 0x116e2ac86df0bfa 0x1e02297c40b14ed 0x137449945d3944e) (w 0x70436445df840e 0x22845d782fa8383 0x13f436086c30c42 0x1c0c1058a9e8c5b)) (q (w 0x6ac40d465b8256 0xe161e083848d87 0x1dda169c2d314b5 0x1e1443e841708ee) (w 0x9e4627877b135e 0x21f2364c18504ca 0x88c4004703882e 0x1ff43fb8be68e57)))) (q (q (q (w 0x21e6165839e9037 0x32c499c29f1741 0xf0c1c4878512cf 0x1bec595499f898a) (w 0x28d610a8c5a9467 0x1d742e7865b0d85 0x1d72361c3c3133e 0x1b0c4f6899f0cb6)) (q (w 0xe1232dc5cf0786 0xe1632d87750b9e 0xe222aec55d0d4d 0x2ac232dc785098a) (w 0x262353c37d0152 0x1c0c32d40998a9e 0x1dd41c2877704f2 0x1b243ba465b8132))) (q (q (w 0x196e04c865b0eba 0x1a72361c4bf0711 0x1a544b8469d87ce 0xa5c60b8b970402) (w 0x2b1c27f8429081e 0x1dd438187850b86 0x12e41c2877704f2 0x1dd2364c65b077e)) (q (w 0xe143bb80330e06 0xb54334403384f2 0x223c2d5466986b6 0xddc64146658cca) (w 0xbe455588a1029e 0x1df433a86651442 0xe143bb866908de 0xd7426d892e86ef))))) (q (q (q (q (w 0x10441ba88e8925f 0xbfc307837692e3 0x11bc3be8669125e 0xe143bb827912e2) (w 0x19a6065823486ef 0x1a1e34386b50b55 0x1a1c57f88a10799 0x19a417f867509a2)) (q (w 0x25c41bb82c1058a 0xe143bb82790efa 0xb1622385e48583 0x13442f088a105b2) (w 0xb643438afe85b3 0x1df41f182ff0cea 0xe143bb82c107ba 0x199455542d984f2))) (q (q (w 0xb041f183dd05b2 0x19a41c2877704f2 0x1ddc04c87750e72 0x1b243bd8779070a) (w 0x24e416940338066 0x67c37084a48133 0x13944e78491081e 0x116461f89d71412)) (q (w 0xe143bb8737161e 0x67e2e184bf142a 0xa5c160c81b1159 0x32c50a8265033e) (w 0x1e142b788c6833f 0x1ddc13c8739033e 0xcc364877b070a 0x26b2019c65b1096)))) (q (q (q (w 0xcc29f419f84ae 0x1d7401985d284f3 0xb662d282b085a7 0xf9c1bbc71d089d) (w 0x1f7c4f48c42870b 0x1ce430c87748a7f 0x7a424e45d385a2 0x223c0f5888d03ca)) (q (w 0x17720f2c5590da6 0xcc1b241eb853a 0xcc5d2878086cb 0x196e49181c2893b) (w 0x1e043bb804b14bd 0x199624e87750066 0xd943c287370a7d 0x12743ba8665081e))) (q (q (w 0x241c4ab86648a7f 0xcec1b2877d06ba 0x14fc3c1866510c6 0x156436a88050096) (w 0x1e043bb849d0eea 0x77c199449d8066 0x1e044198c2e8667 0x20b229fc49d0066)) (q (w 0x1dec24e842d0ba6 0x171c39b88da8ba7 0x60a332c49d085a 0x6940d68669808e) (w 0x1a1e10984c102a6 0x199434385d30ef1 0x13d4169803304ce 0x9e4369888f0a0e))))))) (q (q (q (q (q (q (w 0x127422280ce84cf 0x1b7448486d30ef6 0xcc3c087750aaa 0x99e2d1826704f3) (w 0x162a13cc5a304f1 0x201429684d90096 0x15fc36a8abb0eb2 0x16cc2aa856d0b02)) (q (w 0x14fc3c18279085a 0x127439b85c704ce 0xce16980330f02 0xce01983650f09) (w 0xcc1b2850d0f09 0xce24e873705a6 0xa0a025c3510e85 0x173444942678b06))) (q (q (w 0xa0e218846684f3 0x24ea169c0b514d5 0x9221b2c4710966 0xa8c1374249877a) (w 0x942137c5770446 0x2252151c9b91716 0x207440044678b9a 0x22ea24ecaf9082e)) (q (w 0x101442f450d87ee 0x13a419a44058bde 0x1cac071453f86da 0xbfc20f86030196) (w 0x24b41e781f707d2 0x193c3fe882713c2 0x2792071c29f0562 0x1c14019458b887a)))) (q (q (q (w 0x62e0b7818a8ba7 0x62a332c4ff05bd 0x191c4f3418b843a 0x1ad65d2879a8d0f) (w 0x2ba2364cba50f31 0xe1c00b46e186b6 0x172c1e086c4870f 0x1cde29b858c8e0b)) (q (w 0x2bca39cc1ef0f61 0x15a1e9c58307a6 0x8bc132458396a2 0x1cde39b82328e87) (w 0x17923accc270895 0x230c06085ff0b62 0xa41db45b180d2 0x1d7602e80328bff))) (q (q (w 0x1dd639a84ff136d 0x4c23bbc82f0221 0x29c56947798a06 0x30843ae477b8c16) (w 0x1e0638b86788efb 0xe1216fc51505bd 0x774279478392ae 0x13ce114863a83bb)) (q (w 0xcec1e7826d10c9 0x3d41588203089e 0x24dc15a83e7121a 0x1a846318c591652) (w 0x17ec2fe86050cae 0x1cbc03480dd0bea 0x9b63d987d30176 0x9944c186af0f7d))))) (q (q (q (q (w 0xcc10e818500d2 0x17fc0d3426d84da 0x30406582010f4a 0x37406b82b500aa) (w 0x18e443f85fb0ca2 0x2844019802d0fe6 0x9b43b883cf897a 0x9b63d98393071e)) (q (w 0xaec0be8717034d 0x247c28d8c090596 0x151c1c0837f0066 0xe64508856306e6) (w 0x25943d2802d0eb6 0x4121c7c4bd04da 0x146e10082171816 0x69402a81690905))) (q (q (w 0x87428d8483835a 0xac3c045ff8196 0x6b40e980928c77 0x89c114863b0352) (w 0xcc4dd824d04a2 0x12f4016855f0bfe 0x6a6065851a8127 0x31d20e9cc350c7d)) (q (w 0x195c350886506ba 0x8242fd85fd038e 0x69c02a80db020a 0x6a40e9825f02d2) (w 0x2b34400829d0532 0xcc5fc821d0fb6 0x8d41c78093110a 0x1f4c3b884bd0196)))) (q (q (q (w 0x9b44b287a5005a 0x61c12f40938f66 0x17cc10481050ffa 0x87403480cb01b6) (w 0x29c32541878066 0x19ac23f87d31796 0x1a842fd86570bf2 0x32c03480db0bfa)) (q (w 0xe92128c9650f4a 0x1fdc128838f8822 0x1a406580db0be6 0x9b44b287a50126) (w 0x17da049c4770f66 0x163c26c853313e6 0x17bc35486f10b26 0x94610e82330c6e))) (q (q (w 0x21942ec829d13c1 0x10445e78a1700b6 0x2ac402e81450036 0x16e03487d30f7e) (w 0x16c23882df0915 0x1a84227835b06ba 0x20143fe89690cd6 0x17d42f985f90bfa)) (q (w 0xcc0348a2501ba 0x24dc1e7877104a2 0x12e45478b290f66 0xe441ed82bf005a) (w 0x16e0498395071a 0x2002049c5150915 0x19d4325886d0c4a 0x163c26e84db0ae2)))))) (q (q (q (q (q (w 0x522128c21d0b26 0xefc1cb4149853a 0x5ac597426d86fa 0x192c43286251526) (w 0x177c5668a17014e 0x1f6c402866b0d42 0x3342fa85f90bfa 0x1f4c0c280690d0a)) (q (w 0xb7e06582350f7e 0x182c128844718e9 0x52c40286570d42 0x17d42fd85fd029a) (w 0x69c02a80db0412 0x97c14e829902d2 0x1f6c0e981a917a2 0x5360198bf9043a))) (q (q (w 0x1efc3e98771110a 0x8d4016805b035e 0x1e944a687b30196 0x30320d4c4b911ee) (w 0x1f6c32b8acd07c6 0x1a1416f80cd0bf6 0x32c11a81a9030a 0x23dc4a687a50f66)) (q (w 0x16c0d787d30972 0xefc51441a9805a 0x1a842f7823283a7 0x278c019821d0896) (w 0x11443d981d30cf2 0x6bc3ad86a7081e 0x9b41ed81a9005a 0x112a0e9c3bf00b6)))) (q (q (q (w 0x1ecc20387db11f2 0x103c1e884510ffe 0xefc1be8b1b0332 0x30461b420987b6) (w 0x74c05e80330412 0x6a402d826d0a3e 0x12f4508814c83a7 0x16c0d787bf0fa6)) (q (w 0x1ecc0658235005a 0x5360e987a5151e 0xb7c3ed822f01cd 0x5343b880cd030e) (w 0x1ecc016805b035e 0x39e0e987a5151e 0x61c16f80bb190d 0x1ecc06687db0ee2))) (q (q (w 0x74c3d280e70786 0x536016805b035e 0x61c16f8bb3119d 0x16c0d78771029a) (w 0x157c0e987a5005a 0x39c1e187b30352 0x89c55d848280b7 0x5f40d2414d8436)) (q (w 0x1d3c05a86790a36 0xcc3ad814d049a 0x157c2ad802d0bfe 0x1e9407380cb0352) (w 0x21e202dc05b03a6 0x43a073c00d036e 0x10240408111022a 0x201432b8a648103))))) (q (q (q (q (w 0x1caa087c5f50bf6 0x98c4d741158532 0x53602d8c390066 0x2c1a0c3c1570545) (w 0x6c43f241a98a16 0xc520e9c8690a72 0x37c07b420986fe 0x3de21d8ac681bf)) (q (w 0xa7c10dc42900b5 0x16f430f4251852e 0x21c154812084bf 0x222c41781068243) (w 0x2c605880e50242 0x1ce2072c00d18a5 0x2fa460d410783ee 0xb4415c86810cf6))) (q (q (w 0xaa642688e48243 0xe8428a8a4b00b9 0x12e459481370956 0x19c415e82b90052) (w 0x1e5a014ca110d02 0x2f1a16fc7630ff2 0x26d42ae805b17d2 0xb341a6834f05be)) (q (w 0xe7c5d9897f057e 0x150c1b9854706fa 0xa450080bd03a2 0xa61bc8a1105a2) (w 0x151c16fc4b915b9 0xc560148a111402 0xa418a82bd05bd 0x20c2014c3791422)))) (q (q (q (w 0x15bc14f8c5509ea 0x33439c85c300b6 0x28443b1879700d2 0x262a16fc4b90ac6) (w 0x16a18ac0cb109a 0x28445e3831505e2 0x1c0c2e1805a85e3 0x3342b182f10ede)) (q (w 0xb7c178ca11178e 0xb7e0148a290972 0x158c1cc82450125 0x197218ac4710ad2) (w 0x6ba1a6c501187e 0xd320d7c39f048a 0xb7c4e5831506fe 0x6ba1c6c0290972))) (q (q (w 0x24820d7c6af187e 0xbc43b18797102a 0xdcc1bf81af0972 0xb9c17282d11422) (w 0x12aa0d7c029071a 0xb7c23884b5062a 0xa41c68051035e 0x6be2b788308053)) (q (w 0x2eca16fc4f518a9 0x74650080bd03a2 0xa60198a8f0051 0xf4a178cbc70f2d) (w 0x27cc32481c30476 0x12e428185151496 0x41a11dc36508e2 0x16141ed823b14fa)))))))) (q (q (q (q (q (q (q (w 0x1dba18ac5c300b6 0xaa402e838d83ee 0x170c02d8315020e 0x1e3c25c8c191652) (w 0x28440148a8f07b6 0x103c4cd43158066 0x28b42b782e111ba 0xaa4178805d0ede)) (q (w 0x16c25c8a11053e 0xf6c0838b290b86 0x2ca42e1805b151e 0xe045718af280bb) (w 0x14e434081bb0452 0x26fc5e4850117ae 0xaa623884b90ec6 0xaa453e85010475))) (q (q (w 0x2ca42e1856900ba 0x1765478a110972 0x20442a28485049d 0x102402e423b8b66) (w 0xa418a840b07ee 0x265c57340298066 0x1be4323887304c2 0x32c14f8b2b0df6)) (q (w 0x17434386fa80bb 0x15bc065829f1656 0xa7c3ba805a80bb 0x13d451942a9852e) (w 0x1cd40e9864700b6 0x14ec299846d04ba 0x31520e9c2a90972 0xaa403484b909fe)))) (q (q (q (w 0xf0c1df87970ec6 0x12e462a43158052 0x1e5c3b182a900d2 0xe9601483c3077e) (w 0x1a944028ab90449 0x1bec37b86590c8e 0x17459587a703a6 0x16c2b783a509ea)) (q (w 0x32c3d589a5062a 0x1d8c2c383bf0f2e 0x2ae20e9c0290786 0x201412e82250a76) (w 0x1bdc32c86470d4a 0x17459587a70df6 0xa7c2b780cb0f56 0x170c02d829f05be))) (q (q (w 0x1e5c3b1806903a6 0xa41e184b9077e 0x100c1398b6e80bb 0xd940c38a7f02ae) (w 0x259c3cb418788e2 0x16c01483c3077e 0x1740198263135e 0x138c3a381d680bb)) (q (w 0x2e142e48263019a 0x1e5c019805d0e72 0x17601483c3077e 0x86a0e9c3e110c9) (w 0x17cc342876f0e06 0x896065805d0437 0x209c2148bc100b5 0x1584112825d8fee))))) (q (q (q (q (w 0x1740148877134a 0x156c12e42258066 0x86c02e8029044a 0x8942ad855f090e) (w 0x17401480cb0066 0x121c2af88768437 0x6c40c38778844b 0x12f413189df026e)) (q (w 0x1741d082250176 0x4de10d80330052 0xdfc113827f04cd 0x140c1a6882f0386) (w 0x11c41b28a7d026a 0xcc1df873d178e 0x4dc25c805d0052 0x6c40dc8778826b))) (q (q (w 0x4d40198263156a 0x2ec4ef413780ba 0xcc1318137030f 0x24c53e4137826a) (w 0x221402e847102ae 0x4dc049c4bd0066 0x2ec0194135826a 0x4fc4a58130826f)) (q (w 0x1744da81370a92 0xcc1318ab5097a 0x140c0c340938126 0x24e01982630126) (w 0x4c60658b97130d 0xcc098844105e1 0x24c09a8297088a 0x2b1c20785a30cca)))) (q (q (q (w 0x4c072413180ba 0x37209fc38701cb 0x864086812712aa 0x11c4579837f027e) (w 0x9c401982270126 0x43609a827b04fa 0x4340c3c3bf05e1 0xaac59586fb0bfa)) (q (w 0xa401984f50a02 0x17409a8093088a 0x436098805b0ade 0xcc0868a7d030d) (w 0x17404984450052 0xa41df87a2821b 0xa40198225021a 0x17cc342876e821b))) (q (q (w 0x105c40c8b97044a 0x4c402d810d0196 0xcc09a82970126 0x16a049c05d0052) (w 0x31545cb84ff082e 0x944086c4b900ba 0x1a142f980690972 0xaa2098c0cb00ba)) (q (w 0x228402d810d0b86 0x1fdc41380031782 0x184402e84930ffa 0xc2f9880e8007) (w 0x2b0a001c7690cea 0x3162086c41107be 0x8d408680031366 0x24c06581310e36)))))) (q (q (q (q (q (w 0x6bc3d1400380ba 0x13d419f86d700b6 0xcc0018bc714fa 0xe01483bf00ba) (w 0x1c8414f856f1161 0xefc5dd87a30263 0xa44d78ab500b6 0xcc131805d0126)) (q (w 0xf2c001c003097a 0x101c5f18a968053 0x253c214405d87ea 0x1a43b084bd00ba) (w 0x1e7c31c85fb01ba 0x16f439e821d0466 0x1e5c014805b0af2 0xc1178bf90786))) (q (q (w 0x3744a189f48053 0xefc014405d80be 0x103c0cc40299832 0x4d621c8bc88127) (w 0x2d220c3c3e70e41 0x16a0d7c56f0baa 0xc7c02d421b8796 0xc10e88f1053e)) (q (w 0x214437987f2844b 0x15bc14f890084a3 0x9944b68bd284bb 0x170c07b844312be) (w 0x26bc27f8ac70852 0x1cf4001822f0e6a 0x12e411284770f2e 0x99207bc0030436)))) (q (q (q (w 0x8bc2d189af029a 0x86e07b814d8006 0x1ce410d864100b5 0x3dc06580290006) (w 0xa438180f68053 0x89623b87aa8437 0x22dc2c683211391 0x106c20e81e9100a)) (q (w 0x2d9c43e81af0c7e 0x124c2b780cb157a 0x16c10d82250006 0x3dc0a680f70052) (w 0x16dc1f985b88007 0xa621683c10b8a 0x1e6202dc2630065 0xa7c40140f7885e))) (q (q (w 0x1d8c5988770829b 0x7ae14c81ea835f 0x9a10dc5c90edd 0x4bc0ff8701022e) (w 0x16742cd83db0a3a 0x127c1138239122e 0x158c25f85670e66 0x8e651a8026844b)) (q (w 0x98e38089551805 0x45c2cb81ff0519 0x98c51a82390a5a 0x12c21182250afa) (w 0xc168873318d6 0x86c1d68563075e 0x1a8433783b10b0e 0x89602780d10ce2))))) (q (q (q (q (w 0x9963808955154d 0x188a133c4371459 0x1b642f842718aee 0x15bc3998807081e) (w 0x2bd4338427b8ee2 0x606026818084fb 0x266a154cc3f072d 0x59e1e0800302ce)) (q (w 0x10f43fa834f1189 0xb7e26880d68557 0x1a4a178c4431859 0xc56234846b0862) (w 0x1a4c516842708c9 0xc560d5831506c6 0xc363b4830d15a9 0x9e04f802700dd))) (q (q (w 0x229404b804918d5 0x19c218fc04b00f2 0x135a19fcc2b1132 0xcc1ee82ff0c5e) (w 0x21c144882f0ede 0x11341ac835b004e 0x49c04a87330ed2 0x134a1a6c1e70402)) (q (w 0xfb4325819f833e 0x28b21c3c3c9120e 0x10643b888bf16e2 0x111c17d8055070e) (w 0x1b3c38f8201069a 0x1da40798127067e 0x1b5440286df0bde 0x2e3c1ed8263108a)))) (q (q (q (w 0x156436e890905a2 0xb841d080030eda 0x1c64019433f85ce 0x1c640a7434d95b6) (w 0x19c4299847d0eca 0x1b043b880a309f6 0x18843ef860f0bc2 0x17c02c844705fe)) (q (w 0xeac17c82f50b22 0xd345298399057e 0x1a9424987330ed2 0x211436988270daa) (w 0x24241688b8f07b6 0xc3b685590dba 0x1dbc1ef837d05ce 0x16619f871b07ce))) (q (q (w 0x13c04f89950245 0x9a027c0850092 0x13c4bf834506a2 0xac436782970402) (w 0x13e5d28760804f 0x166001876d00b2 0x11f416581091261 0x49c0db807514a6)) (q (w 0x264451a865a8147 0x1ccc338806f01d6 0x255c38e40eb824e 0xb9c05180ea836f) (w 0x2efa075c35905c2 0x9c17380eb0172 0x98c36f8659024e 0x16422782d11212))))))) (q (q (q (q (w 0x1db42ac86dd108a 0x237c03340278006 0x1ccc38f87830ede 0x1b5440286df0cb2) (w 0x1db42ac86dd108a 0x112c38c80330006 0x113c1ad80270e36 0x156436e884500b2)) (q (w 0x1db402780030eda 0x126c13340278006 0x16639989e90fbe 0x3ae62c82d9120d) (w 0x237c133c45f0ee1 0x1dbc39987190066 0xc7a16ccba50ec2 0xa5c4af82b30402))) (q (q (w 0x49c18681230ee2 0x1ccc5c783e70e36 0x17f432c80270096 0x1b7448482630dbe) (w 0x103c16c82d10ab2 0x1a3a186c0430182 0x1964021830d10da 0x156436a88050dbe)) (q (w 0xb6453c805f03ca 0x79616880270ece 0x1c6c09388a7013d 0x794226890d06b2) (w 0x98c16c8a7900aa 0x156436e8909108a 0x9e013804b05a2 0xca0f2cab30b19)))) (q (q (q (w 0x4ac4aa403f807e 0x1d9c3b780cb079a 0xda423342638006 0x141c5b185b485b3) (w 0xcfe2208ace861b 0xc04001844117b9 0xd341e58770869b 0xf9c03388dc86a3)) (q (w 0x2c8c20780bb0e36 0xc180837d17ba 0xcc1a687710ade 0x19e3b78351077e) (w 0xd363298979101d 0x105448643518ec2 0x17f408788650d42 0x32c14c880f021a))) (q (q (w 0xd4415882b503ce 0x1da405d871b07ce 0x251a1a8c0330ec2 0x1dc43f8805512a6) (w 0x1d9c39980cb0e8a 0x1ec38d80330006 0xd6416b85250e02 0x1d9c486844d0e36)) (q (w 0x32c61387610006 0x7144e743878ec2 0xac414b86250b86 0x103c2f884150c96) (w 0x1da40658acd070e 0xc4c03387610e66 0x3878ede 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11363671786494479417350),(1,2040039),(2,220453289377796),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,153939748495365),(16,14648192030184112226374),(18,15680038727219794739205),(19,896308692944429096),(20,9408961002007292469438),(22,17047003262),(24,99135606872476204293734404),(25,1474612),(27,59243416400319521383055493),(30,13209129821303330324487),(31,123709487816756),(32,8523395679932774629508),(33,991254),(37,15436669071),(39,117659019452456),(41,7305658333200229924999),(43,1788082989532782610),(44,9408979009258304897064),(45,136901614182452),(46,55528894382085),(48,140754200338657),(51,76171514082656976464781352),(57,16711983329),(59,8707854109071897665669),(64,7564025361115448058004),(65,108313439338637),(70,3557105700),(73,136903627292767),(76,53332153065480),(80,8228184702363708260488),(81,7933027779539941597317),(82,1270064574820999191),(83,1585447395251560456),(84,9187478466033005797508),(86,75566202645143020033753268),(87,986406527840714899),(88,631416522096983577911708770449),(102,139103523110999),(103,15238487854838012706903),(108,20736819208),(111,1279107512498626572),(112,1612349146651205673),(113,38388006936217245978959899),(114,981900731069595794),(115,8043753306917111496837),(117,58492522460464195776973624221530439709),(123,1026944425064693846),(126,77077507502626044578029774),(127,21475205137),(130,3221405704),(131,1135044003818635356),(132,986376289861664908),(133,76472675441733133644497041),(134,436899197472710678),(135,154489773064237),(137,991239),(138,483350),(140,118760410620051),(142,6789217068525882196125),(144,574474001959604417141375287428),(151,193520556802065),(152,7895909094916935655510),(153,999917328870719511),(154,8265145765950108827744),(155,10537312308),(158,138550814466100),(159,68312352539015470499979442),(162,1333121018059104264),(164,3910993497343937282064),(166,8523259926),(167,881501563282706316697627066372),(176,810742502202318980),(177,1026915284316102788),(178,1026919682362613892),(179,9445854485756463734944),(187,93702598165043754723098630),(191,235303877705781),(192,126455112851607),(193,126455515504774),(195,7895909093815544946774),(196,6493974569610130817159),(197,463926290513469462),(198,98966516703367),(200,3407993),(201,9187491980684071469263),(202,210015244632123),(203,21476286591),(204,136904097587350),(206,2293777),(207,122115527878599446178381887),(208,162734633459748),(209,1564793),(212,9445881510652964102334),(213,1153045214162165920),(215,75264192533130754302672936),(217,1153045214363582624),(218,76473265944715673285705885),(219,114859759342599132108431438),(222,3911115110478942232580),(224,13540410107939457957927),(225,102266259734690),(232,990910677626822789),(233,2535563671855190644032772631789597),(234,1153052362061512877),(235,9445872513349582553256),(238,1135037413527748797),(242,14020912673431214268452),(245,213862125658156),(247,138555177050236),(248,631425288912419899384035377314),(249,105016045478050),(251,8523849820),(258,175926021578769),(260,120411020042388),(268,1121522216464916676),(269,1157562004707180584),(274,588049971925600728506088557499940325826600),(277,1044961019980849285),(278,102266662445202),(280,1387164214124494893),(282,53332153065494),(284,62871005538427247334113413),(285,5192928279894546622197356578644116),(286,8523409190731657134287),(287,127008962699471),(288,1144040757645729833),(292,1153045214363574432),(296,69827176415285),(297,1139537164662710374),(298,11216881431652193370152),(299,8121065517),(300,15237506057473788264511),(302,8523849836),(303,9408979025201693687970),(305,5111783782268061250692080592412712),(306,6198754580443628371990),(307,139649252007976),(309,1130472232456798237),(310,136903963369668),(311,229256697700378),(312,14610393331157719957548),(314,1135011021490192539),(315,4161183782),(316,9335124485567065891024),(317,628948803706568256210468569128),(318,66498890018092737658667048),(319,124258908332187),(320,53332488298513),(321,9445881507354093674656),(324,1139514621251829917),(326,9445872497403442348194),(328,13134545706772720951337),(329,9445777915214869012642),(330,999917328870793351),(333,314468809833471633321831546924),(337,70126147123818736689520804),(338,4686022494356817879087),(339,107602515481467864975499365),(340,8449599697538260811982),(341,77380661434343326463181007),(343,14020966716627682312237),(347,887298196832829572),(348,896305396087570564),(349,950348591616016516),(350,124804368744580),(352,47833453936662),(353,8781695141208057888974),(354,3579096243396241702920),(355,1031446924644434117),(359,125358017388676),(361,1135006621899997308),(364,1139534415682797773),(366,1153061707439792191),(367,224868919074820),(372,170431214927919),(373,126457663250566),(374,1261129955883491399),(376,9408771827179080302737),(382,175930383654953),(383,1837526928123871308),(385,923326993851793540),(387,13135667103081949831245),(388,932334193106534532),(390,9445881521099062771887),(391,986377388634980484),(392,119860593524899),(394,77380661308242533742280744),(395,37480611536681379645997084),(399,69520577224711166858862737),(403,1153060607324987597),(404,1153060606586691772),(407,139104932896984),(409,130302598029444),(412,13209409044479287631951),(415,1153061706769203362),(416,115464517409333669045854276),(421,4239536171769933726358021562695837),(422,2629719),(424,529889117196259309332445167656),(426,9408807865323961450646),(432,32040076400018327283007504),(434,127008962420909),(440,14811038588914363713847305),(443,940940827135494306750731599950),(444,120960776052883),(445,1801489334743490578),(449,1013430327178879111),(450,940940827135494306750597283869),(451,792357796656680976569900367912),(452,140204444549336),(454,1134999473597677608),(455,1540284404982276118),(465,1265581320789745743),(485,1040437),(486,38085775467805539186163720),(490,119696643221691613122756637),(491,76776087835082513312309434),(501,32947139726638968994381852),(502,37480611536681379444654108),(504,1153060607929049209),(508,139102919516317),(514,238048428597289),(527,32040076422541273759072332),(528,15238051029315268583511),(548,991251),(555,32947139744644019507281964),(556,140754602909886),(557,66527567355910),(558,180325276221481),(559,1040505),(561,69825297309737),(569,15436906723),(573,13134568224772871036973),(574,1031445275376517253),(575,436896997912526856),(576,77078245444445487419154622),(579,139100570427549),(588,1612356293946564646),(589,17114833101),(590,572010484828979222),(592,6912622599),(593,1747456585514975276),(594,3579091736498750930966),(595,9408884439714115485872),(600,1071983720074371111),(611,99140108531157698039382057),(614,3121273),(615,229256563998828),(616,224855966539780),(618,15238055566999756415063),(623,1639370194458083372),(624,1639378441399271468),(632,8449626711987857039533),(633,103366241058963),(638,1648386740299874350),(646,986391683225854100),(647,140204511453359),(648,1144045712428351662),(649,180326417072145),(655,136903627669652),(656,13209345994085242626116),(657,972895731106242695),(658,193520556818449),(663,1139528916379541661),(671,9335043405928150999180),(690,37782843009597783496900616),(698,139103723774005),(705,14648255179535881527337),(706,1135030266232430748),(708,13209454080476299665487),(709,9408956492909435781240),(712,1585447395251576900),(714,1144032512986611838),(723,3911115110478942191625),(725,886403153092134329877170602060),(727,2621567),(728,7969961829217642086441),(745,9408969982263881269300),(747,222669895254022),(748,218254266122244),(749,1139547610023649464),(750,1751958533056086060),(752,224851335888900),(753,465523892308116344900996899985041612193836),(754,43985162911752),(755,1144002826575265808),(756,1139548160517742812),(757,2433032),(758,3800484181232190627848),(759,3547445),(760,9371909852130196578344),(765,3514649),(766,3547417),(768,2555893127110045134517148888711244),(769,3350811),(770,3416349),(771,3514653),(772,3547421),(773,871547570499917315161912098860),(779,139103322169492),(780,123709958054086),(781,68726725001238),(782,3547433),(783,9445881522747390787746),(784,1769972933713313868),(785,1783483730447679532),(786,222108462866476),(787,1842030525603495980),(790,6652942344439250424300411138981906),(793,9408965495159814340742),(794,169882936098908),(798,572025878663102551),(801,66525151658025),(802,1148554809546907864),(803,3547447),(804,8707908163813708087502),(805,1824016129241759820),(806,80273342496875),(812,3547457),(815,53332622934064),(816,1139534415279980692),(817,1153060609606852828),(820,126455515504777),(821,3481929),(822,197367706468360),(824,756685010740740136),(825,1026900988382969956),(826,1783483732595425356),(827,1134987379439861884),(828,1143994578694602878),(829,963850593599782998),(830,193520556802125),(831,1035908187637710950),(832,1008886589873487968),(833,140203706269883),(834,18790817814),(836,2924897),(838,193522435891277),(839,14611532850166615474222),(840,1044962115666780247),(841,1013431426019033128),(846,563003285104361501),(847,657604719426961424),(850,3416421),(857,4686022494356817559590),(858,126458199482470),(865,140204444524760),(866,140754468692184),(867,16644513833),(868,125358687854692),(869,130307430326404),(870,1860053722890649650),(871,991280),(872,13135468944696331903017),(876,1121518367771648162),(877,544996034964398118),(880,53332622827561),(881,15385971721688897200169),(883,229256563753013),(884,1117012568181407864),(886,1148548762098712766),(890,4686035996358532907030),(895,208915598770275),(897,69827377766487),(898,1139547610023682263),(903,7139717697535322627802981325979692),(908,991285),(911,991294),(920,1135033558256771113),(923,1711537191580958773),(924,138555176222816),(925,1148541614803321039),(927,139104932864169),(929,12416516149),(930,69825901371479),(933,139104932782249),(934,16778936483),(936,138003474841748),(938,140202833838225),(940,53332622934038),(942,1026874047126208553),(943,9445746397716005191887),(949,140204511600830),(953,1837528577726980174),(955,544748327599101491687795622028),(957,551315927096679671659644026776480551108616),(958,1026876246887940137),(959,169331569106989),(963,2695185),(964,544994935452770372),(965,13909844948905871671304),(966,1153061709319880919),(968,1116972980930379896),(969,628945781760990156851004973196),(970,436899746759081992),(982,140203236565190),(988,6510313489),(993,140203236565158),(998,1612349146650951721),(1000,9445872502353862181033),(1002,1040457422635385037),(1006,1540287703718486098),(1007,1148557008100360354),(1008,95668787273862),(1009,2892057),(1011,828761848849604741),(1012,139104932790456),(1013,69827377741886),(1014,14362632313),(1015,6912983127),(1016,423386198426435592),(1017,2523189),(1018,9408812373322977894598),(1019,3383639),(1021,56630687875110),(1022,3383607),(1024,4161159190),(1026,3416445),(1027,563017030140936284),(1028,1589839396126687324),(1029,9335065929422772338834),(1030,140754200223928),(1031,2293847),(1033,140204712419449),(1035,1652879341253935148),(1037,1860034479557951510),(1039,71939646587759314225987749),(1040,138003475005588),(1041,9445872506202152960148),(1042,110629920931005530200719430),(1043,3383679),(1044,56630687735830),(1045,1148557009912430812),(1046,1612349146651205702),(1047,851279847053607069),(1048,8523825262),(1050,17114554531),(1051,8486475169637499846790),(1052,122060220711062),(1053,210562987049040),(1054,9445881510652762488994),(1055,9445872497405791338684),(1056,1139538264443338948),(1057,9445795929614452318384),(1058,3514721),(1059,216195324652470280),(1060,237503035449436),(1063,9445881522749269713084),(1064,210015244730462),(1065,9408960997608574828742),(1066,8523595814),(1067,140204712927420),(1068,34088081997846),(1069,1143993478645817425),(1070,227053312294950),(1072,9335183030162929942732),(1073,66526963794000),(1074,32039854985043497118449708),(1075,9408839381174900383916),(1077,108208269694890482143649862),(1078,26642407428),(1079,1117016417478754424),(1080,139103053660256),(1081,3449175),(1082,1603450798913003525),(1083,140754468380829),(1085,68727665008732),(1086,69827377741911),(1087,3416373),(1088,1153060607593390268),(1089,9445872514449094074537),(1090,1153058409375244457),(1091,4612122919274464075798),(1092,1720444883154198590),(1093,9408654724793481052317),(1094,8120680496),(1095,3383655),(1096,1950093276489261064),(1099,4095636594410358423596),(1101,1819630179841818665),(1102,1279091020159754252),(1103,1035947775090065607),(1104,26642366473),(1105,4612235510911798231069),(1108,9335174028461703037104),(1109,193520556818511),(1110,3375166),(1111,1044962114592628775),(1112,563017030140674077),(1113,2629929),(1114,4685936919365754150934),(1115,33551602663466231273193518),(1116,76775349870719781284741294),(1118,3449161),(1119,17114554525),(1120,436899746759098376),(1124,118209647976595),(1125,1139514621721690274),(1126,3449129),(1128,14021128846212858257453),(1129,9408884439714182652111),(1130,24741763383304),(1131,21475876912),(1132,1148544913942167758),(1136,2891784),(1137,23958298660),(1139,1044961022799282309),(1140,3579091739247999860806),(1141,34087612104721),(1142,14832099453),(1143,53332622934078),(1144,4161183794),(1145,77380034150470326601253037),(1146,118761685811348),(1147,140754200363223),(1149,9408974512256620175567),(1150,1148555905367113890),(1151,8191075029339883053191),(1152,68727664902206),(1153,34088417640484),(1154,633901773380099974109601497269),(1155,38085074455495893823635532),(1156,3514697),(1157,3407889),(1158,1585335794821480477),(1159,3448840),(1160,507912),(1161,69827176415294),(1162,120411020517526),(1164,18791718920),(1165,8412697201091672653972),(1166,1017933926738911410),(1169,62870636653085369849487496),(1170,2293911),(1171,21475172369),(1172,208924121587804),(1173,120960977502356),(1177,1040406),(1178,14093884496543895789647),(1179,141303955308668),(1180,2695176),(1181,1044961022799421613),(1182,140203236532443),(1183,208923115118717),(1184,1139538264443338916),(1185,2531609),(1186,53332622835774),(1188,3800484180132679155720),(1189,828761849185280148),(1190,140754200363233),(1192,138551150108828),(1193,9408654726442077364369),(1194,11275468809),(1195,208915598663771),(1196,1026944424730042468),(1197,139104932921528),(1198,139104932921560),(1199,140200551743650),(1200,26644512786),(1201,34087410778120),(1202,136903963369620),(1204,3481897),(1205,1130504673687797908),(1207,29058572324),(1208,436899747497435206),(1209,1148555359906652350),(1210,140203706245310),(1211,1035951066040688681),(1212,3449113),(1213,136904768676024),(1214,1153061709319880894),(1215,117661570228358),(1216,162730942472230),(1218,76774685508653869039280168),(1220,1035951073959608361),(1222,1720480069539602523),(1223,136904298913976),(1224,936844940499099784),(1225,9445746397715736682656),(1228,3121509),(1229,136904097587398),(1230,1013430327178879174),(1232,1035947774888738918),(1233,1148544911861424294),(1235,9445746394417134698656),(1236,9445746394417134690464),(1237,69827377963100),(1240,123709958054038),(1246,76170591772475986719899784),(1248,572024230268166182),(1249,9408852906269715611798),(1250,1612345298226036774),(1251,1153051262549884977),(1252,208915733127260),(1254,1720444885033402430),(1255,9445881505702812680354),(1256,936844940499099788),(1257,1130533264211607716),(1258,9408852906269715611783),(1260,139104932864184),(1261,53332622835720),(1262,1585336894333083677),(1264,20804255763),(1265,125358822563987),(1268,140204712845519),(1269,7748194937404919201578057411706924),(1271,139104060448956),(1272,77076990962235442539315332),(1273,129757876101284),(1275,1612345298024710185),(1276,140204444549335),(1277,990910679371653277),(1278,1139529467074879645),(1279,140203236565127),(1280,990910679371653253),(1281,1117015317564457080),(1282,136904567431383),(1283,99515802632220),(1285,69219305189674169667272909),(1286,25503432811),(1287,68916889231285583149793437),(1289,139104932896952),(1290,140204444524728),(1291,208915598639163),(1292,1117010915222388856),(1293,1720444884831576111),(1294,9150431836806961201300),(1295,4575283472122610548780),(1296,1477237308465381417),(1297,227057674960990),(1298,53332622934057),(1299,991273),(1301,2302014),(1302,981897982156013608),(1303,1711436584656273453),(1304,8707908163813372534948),(1307,1612464595372122159),(1311,1612345298024915023),(1312,8120352776),(1313,170437120507942),(1315,1603340847884836932),(1316,119696643221691613122904093),(1317,129757943210147),(1318,210015244501051),(1321,120960709066900),(1322,229254952820777),(1323,1711436586065633325),(1324,21475876923),(1326,108312969494662),(1327,66526963810396),(1328,118761685827734),(1330,1711543788650594349),(1331,1148555359436914878),(1334,1265537886321950728),(1335,123315045764145496264917068),(1336,3088713),(1337,1153061706232332450),(1338,14094897809208564785231),(1339,990910128676315293),(1340,991240),(1341,815243901531111464),(1346,932341890627543180),(1347,127008023109777),(1348,32947139744651717431099436),(1352,4665486585927598045061330173493350),(1354,140204712566957),(1355,981902380337037398),(1356,74959341374829862012354568),(1357,1040425),(1358,140754603163823),(1360,279249567927812104),(1362,43985028694024),(1364,1603350193599430733),(1366,4361203391989789400602839052197981),(1368,1026939476390346884),(1369,169333045501988),(1370,139104932528297),(1375,563017030140936221),(1376,1603338098971279396),(1378,1148555359436914863),(1380,77380661366798129219485894),(1381,2941239),(1382,563003285842878486),(1384,13909998093276254232646),(1385,14942434715138039472204),(1386,14610393321811267543116),(1388,563003283896246294),(1389,896315842521899142),(1395,188022327492678),(1396,53332622835753),(1398,66498484090639526938181777),(1399,175942530408493),(1400,14093884495994609451030),(1402,120960776290437),(1403,8781695141208057848015),(1405,1153061707239112879),(1406,8302034753247350751377),(1407,188023401275411),(1408,9335065933273747423377),(1409,1153061709118496990),(1412,1153061707440578750),(1413,1612459097813557295),(1414,1153061708313141438),(1415,140754602811582),(1416,1139548160517439645),(1417,17114833071),(1418,1612349146651181143),(1420,6308945939),(1421,972895731106570390),(1425,118761350340756),(1427,233650919079944),(1429,210015244730478),(1431,34088082022438),(1432,1148554809748234456),(1433,9445881507353825247377),(1434,999917878962176135),(1436,136904097587335),(1438,8560050449808729710601),(1440,136904768757975),(1441,1044961022799544357),(1443,170432825540630),(1446,1153045214430691535),(1447,9445872497402972487837),(1449,139104127328388),(1450,18790662161),(1451,197370860421158),(1453,8191286718314249896071),(1455,3506297),(1456,77380661308244735987212496),(1458,1035951066040688711),(1462,4685968444013859700798),(1464,7563957791726800871560),(1466,69521425955105635693084806),(1467,140204712960220),(1469,140204444549304),(1471,126457663250599),(1472,162730472669201),(1475,32038674262801896899411984),(1480,1139534415548506272),(1481,66526963793937),(1484,1121522215793655977),(1487,1148557009912447198),(1489,9445746397714998100125),(1490,991319),(1491,1122425),(1492,1237113),(1493,139103322169540),(1494,18790817809),(1496,21104030004188964766253810777286197294),(1497,950360688592978068),(1498,20670013493),(1499,124809335308436),(1500,193520556818509),(1502,56825896815999337094086789),(1505,8412679160296561352741),(1506,1134986279256858705),(1508,1008926177124515936),(1509,222122824515625),(1510,136349106503689),(1511,14610298741271156154444),(1513,124809201172684),(1514,1044962122311000230),(1515,1071984270166999175),(1517,1040453574143393927),(1518,1121522765952377038),(1519,139104932896993),(1520,3547189),(1521,140204713124047),(1522,5838979125),(1525,1139548160047980764),(1526,207263780880446),(1527,139103322169477),(1529,37480722140559335242121220),(1530,9408979025202364457129),(1534,7674777876553801015432),(1535,9150661540731674001528),(1539,3557064712),(1544,262470492037476325645896499244),(1545,9408979012007419617442),(1546,1148557008704413871),(1549,127558852305022),(1551,55528894308360),(1552,6778429481),(1554,1139532215585407016),(1560,139103724937380),(1561,125358352932996),(1563,434198),(1564,712757),(1565,712766),(1566,16778977443),(1567,125908712800453),(1570,572023680042459206),(1573,140204712845475),(1575,6912925737),(1576,810733704968315012),(1578,8781695141198728511496),(1579,140204712960188),(1580,193520556679197),(1582,21475221545),(1583,139103590449315),(1585,21475205161),(1586,1585326998728343629),(1587,9150611947249232846856),(1588,2576140874392818179726982886637644),(1589,126457864577158),(1590,76776087826064868361560227),(1591,140202833797270),(1593,1013430876867543236),(1596,8120885289),(1598,1540298698364862486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732746 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36c11a8aff0b4d 0x1fdc4bc80cb159a 0x1da41c3864f0ca6 0x19c3b083130ede) (w 0xb121c3c0030ece 0x31f433a858f1142 0xc4c3b482350752 0x2c9a162caff05ae)) (q (w 0x37460385f90046 0xbfc33a84d11142 0xb121d2c3130ed2 0xb1600187670196) (w 0x19d21d5c3dd12e1 0x105445543af92c2 0x17f442283af0763 0x2bfc16286f10dde))) (q (q (w 0xb5c1d583130ed2 0xe92162c0030ece 0x1a541d880d7018a 0xb1434587f70bfa) (w 0xc3b382d70756 0x2f3c00e85d8858b 0x243444e80c9018a 0x1a5c30380d701ba)) (q (w 0xf9c373817f0bea 0x87c0f385e2803b 0xf7415882b50a7a 0x1fdc32b823315de) (w 0x17cc2fd887f0dce 0xb141c340c58bea 0x19e03387610ede 0x181c227831b01f1)))) (q (q (q (w 0x326373817f0d2e 0x66458d84391459 0x534019417f86fa 0x5fc06080d314f6) (w 0xa5c358886a829b 0x87440086e71146 0xb4405c80330e36 0x2a406083db14f6)) (q (w 0x66436c8b391336 0xc3b387330882 0x1dbc033814d0ee2 0xf9c064801c829b) (w 0x49407d8122803b 0x113c18d83508193 0x1da41f3801d01f2 0x1a842fa86050ec2))) (q (q (w 0xf8c373401d8bfa 0x1c6a07dc5f5018a 0x3ec01980bb003a 0x1d8400187670ed2) (w 0x53200ec761101e 0x763b7801d077e 0x3ee185843701f9 0xf4407ec43f1459)) (q (w 0xbc4de8264829b 0x30406886710056 0x5340cc8b3917ba 0xafc03384450006) (w 0x7600e89650a3e 0xca0a6c63d0ee1 0x1fbc3b3417f8452 0x37210fc40f0006))))) (q (q (q (q (w 0x30441194229818a 0xac415a81e715de 0x15c41ee8806858b 0x7410f87608637) (w 0x8a402f82de843f 0xbfc0018767018a 0xcdc3b483e307ba 0xf9c38d88bf145a)) (q (w 0x1d840018767130a 0x1dc42f8887c818b 0x254c5fe42298ec2 0x1544aa8359024e) (w 0xb5c39987f1094a 0x1e40c0834a85bf 0x8041788097013e 0x196415882b5052e))) (q (q (w 0x1544508aff0d16 0x22400187670e66 0xc3b382d70bca 0xb5c4aa85e4812f) (w 0x743b080030ece 0xbc4093809685e3 0x22fc51682df088e 0x32c11a86750452)) (q (w 0x1d9c3b480c50066 0x743b080670006 0xf9c38d83e307ba 0xfdc13d40978ede) (w 0x2c3a062ca2d117e 0xa5c61d42298b86 0x17c43ac427b8452 0x19c06280cb04f6)))) (q (q (q (w 0x25c3b7801d0ec2 0x16cc14b826a818b 0x17c428285c30452 0xb02135c761110e) (w 0x170c2db829705ae 0x53400187670afe 0x1d84065826b145a 0x87c04b80c50e36)) (q (w 0x19e3b78067003a 0x23c204bc0bb0eed 0x311205dc8b10a6e 0x71c55940c585ae) (w 0x53612b82b50b1a 0xca0e3c28b0065 0x544019415b82b6 0x87e117822c82a3))) (q (q (w 0xca116c24d0065 0x92c019424d8fce 0x93e12780328497 0xca05fc22f017d) (w 0x2d401940b7816e 0x90e1218032816b 0xca05ec0bd0065 0x5540194245848a)) (q (w 0x89e113803282ab 0xca135c2850065 0x55c019427b850e 0x5760ae803282af) (w 0x5820afc15f0065 0x8bc0b24161845e 0x91e123803282cb 0xca142c28f0065)))))) (q (q (q (q (q (w 0x20bc0194287910a 0xa3e4a580328517 0xca16fc8cb0065 0x232401942f193fa) (w 0xd4654a80328697 0xca1c3ca770065 0x283c01943a5943a 0xebe4f180328757)) (q (w 0xca08ec11d0065 0x2a4401943b1940e 0xf465008032879f 0xca1e9c9530065) (w 0x2b6c01943f390ee 0x108e43380328807 0xca213c88b0065 0x121c019442997ea))) (q (q (w 0x10f660980328863 0xca056c22f0159 0xa340194451920a 0x8ae1158032851b) (w 0xca233caad0065 0x8bc62842a7854e 0x11de117880a88d7 0xca1bcc3790065)) (q (w 0x13c401941198232 0x121649d80328907 0xca0c6c22f0319 0x14bc019422f92d6) (w 0x127e5d98032890f 0xca151c2a30065 0xb4c01944a589e6 0xd961b2803285a7)))) (q (q (q (w 0xca058c0b10065 0x8ec01941d183a2 0x12d64fd80328477 0xca112c2250065) (w 0x89c2a64033812e 0x9ac12740978b02 0xdf415444b9844e 0x25e42c142a9877a)) (q (w 0x12f632786530fee 0x1a844ee8bb913d5 0x17cc2fe83a3104e 0x3321d1c2fd18c6) (w 0x112c1ed818516ee 0x1a843ec890d0fae 0x12f402b85fd0746 0x2afa02bcb190f96))) (q (q (w 0x201439b43a38a6a 0xa5c3b544bd90fe 0x15b425e86510562 0xf9c3d7856f0fb2) (w 0x8cc2f786f10b26 0x12f436a85550a6e 0xfa41e4841e89a3 0x134e1f08c68883f)) (q (w 0x27da26bc1291745 0x96e447825b0a76 0x16ca23dc1cb08f5 0x2a2221bc57f086e) (w 0x163449a83e307ba 0x2eaa278c56f0b1e 0x13ce4f78bef16a6 0x1944413880509e1))))) (q (q (q (q (w 0xc8426f44f18c9e 0x182a27dc58f0b1a 0x21143bd450b95a6 0x13ec37586ef117a) (w 0x226c52c86270d7e 0x2340a184f105fa 0x1262278c56f00d2 0x1266359853716ae)) (q (w 0x14a227dc16f1381 0xa6a0f9c97d03e6 0xa6e15882fd18c6 0x192228dc3e70dcd) (w 0x10362068bd309c6 0x3961c0837f01c9 0x147622c851512e5 0xd5c34180910385))) (q (q (w 0x1242297c5050886 0x26a299c4e702ba 0x20140cf43338666 0x1b7c32c82b10daa) (w 0xd6457e419f8aaa 0xafc17c82f512aa 0x26ac3b74535872e 0xb4429a83db07fa)) (q (w 0x24241de837d0772 0x31bc3b885590dba 0x2c221dcc42f1752 0xee402745358b8e) (w 0x71c0ad824e809f 0x5760ae824e82b7 0xee61e980751509 0x7c106886d16a9)))) (q (q (q (w 0x79c2ee86290c46 0x53415882b50ed2 0x19642fe82b10532 0x64443f85550dbe) (w 0x104c1ee844a803f 0x3f621c80fc829b 0x67a0c8c40915d9 0x21140a683e30c96)) (q (w 0x15bc2c785550dba 0x1c020cfc769029b 0xd641af83570112 0x1d8c282802710c6) (w 0x2e943b080fd009e 0x34c5ad4027945a 0xe1c0ec8a5d12be 0x1dc401383db0222))) (q (q (w 0x153c39983a5033e 0xd2c09b804f0ec6 0x2e943b080fd003e 0x992088ca2d066e) (w 0xeb415f852f06ce 0x48c1cc83870182 0x1ccc013895f07b6 0x4dc027876306fa)) (q (w 0x2445d2876101fa 0x5343b84027945a 0x4440e3828b004e 0x1ccc3b48a2d066e) (w 0x9e0278763003e 0x242404e85130e01 0x1b3c04586dd0402 0xc8c33880330ab2))))))) (q (q (q (q (q (q (w 0xe1c15f82cb065a 0x1d8c39980270812 0x1d8400f834b009e 0x29c42894027974a) (w 0xe1c15f80338ab2 0x2e943b0804f0ec6 0x22c1ed8b928117 0x7c01381270e02)) (q (w 0x1c02013c04f0ec6 0x22e02787630066 0x28c33880d311fd 0x24ac15f808b024e) (w 0xc2c1fb843901d2 0x2e943b0834b004e 0x243200fc01f026e 0x196442283850676))) (q (q (w 0x155443186df0dba 0x1c6c1f3858f0ae2 0x13340278763003e 0x1494207878a803f) (w 0x1644f48c24804f 0x7c3b78ba50ec2 0x309413e401f84ce 0xedc21f80d301a2)) (q (w 0x1db41df837d1336 0x8845f9404f803e 0x8cc3bf887508f2 0x15b451186310d46) (w 0x1fa42d085990486 0xcac3b2846f0b92 0xe5c01c82bf187e 0x309417583131646)))) (q (q (q (w 0x10e421f80fd0ee2 0xdf43b3840f0882 0xc0278587077e 0x26a01cc01f0eda) (w 0x8941328659032e 0x147c15f802f0056 0x1d0c3b18771017a 0xff440682ab0ce2)) (q (w 0x30410d80d10302 0xed45ee86d918d6 0x13c0258039166a 0xefc1be80030e66) (w 0xae2c3801f0eda 0xa6014811702cd 0x6bc21685c518de 0x743b183bf0ee2))) (q (q (w 0xe3400f876d0056 0x1db439986d907b6 0x1d8c217802b003e 0x7c3b6802b003a) (w 0xafc3c382f6803b 0x255407282d7072e 0x4ac1ac83690e02 0x1d9c0c9846508c2)) (q (w 0xf0c00e87610006 0xae00f876d0b9e 0x1da430280e301e9 0x4ac38084451216) (w 0xcdc1b1871b08d2 0xac1ed869307fe 0x7c3b683c30b9e 0x191413187648073))))) (q (q (q (q (w 0xf0c2c3801d0ec2 0xc5400f876d0ee2 0xf0c01c87710b8a 0xaa01cc01f0eda) (w 0x1db401c81ef07fa 0x1414612402b803e 0x1ccc2de8b9f0c3e 0x1db4015876300ce)) (q (w 0x1d143b34039803e 0x7c3b687610006 0x1d8c00e80390ee2 0x12fc066402b8056) (w 0x149a01cc5c90ac6 0x75c612834706a6 0x172401584bf09c6 0x1d84066801f0eda))) (q (q (w 0x21f43b8404f803a 0x743b0802b081e 0xac21a804f0ede 0x1db402780670ec6) (w 0x17240eb401d803e 0x115c1a18194803f 0xcec0db402b9512 0x1b3c0f38000809f)) (q (w 0x100444040598e3e 0x1ba400189a080cf 0x27621286e88117 0xb02071c34915ed) (w 0x16c55a40f58196 0x32c49987d881fb 0x117c3d24111974a 0x3f442b81110f42)))) (q (q (q (w 0x53602d89d88223 0x5343a9843d0fb1 0xd34158829f07fa 0x10d457d4167974a) (w 0xa5c14f87a50b82 0xb7c0a687a10e3e 0x44608881670e7a 0x15d43e280cb1051)) (q (w 0x1cfc3d0414d8e7e 0x4420a6c111029a 0x2182088c14d0e32 0xff441f859d0652) (w 0xcac5a68a96829b 0x90c36286611046 0x27641e1814d0e86 0xff406687a10b96))) (q (q (w 0x5b422d41678222 0x14b20b6c79d1302 0x16b454b84f509d2 0x1e945c8840f053e) (w 0x4ac1b78b0107e2 0x82c38385cd0eaa 0x1874413816d0402 0x154c36f86d307fa)) (q (w 0x31e40888167003a 0x5b6088801d02ce 0x82051c0b90145 0x59a010c67506c2) (w 0xff400f41818a9e 0x720c0c1850302 0x301a088c1810222 0x61425f875d1786)))))) (q (q (q (q (q (w 0x606088879700d2 0x2f0c2718a31003d 0x17242b1808d0282 0x158a046c181030a) (w 0x7c27184910722 0x61408887970eba 0x2360c085c9011a 0x50403485eb0341)) (q (w 0x236001879b011a 0x316402f886d07a9 0x17ec42280dd01ae 0x198c44187d08303) (w 0x2f8c2d787a48327 0x8cc0cac87f0ca2 0xfd42038a97043a 0x7426285c9050e))) (q (q (w 0x9c43664197811a 0x240c436864f0296 0x1e940a5c8010562 0x22a414b834704be) (w 0x5e4047850903fe 0xdcc1c082bb01ca 0x6ec0f1820f015a 0x11bc239873d0f3a)) (q (w 0x1e6402e80030f36 0x13a407e821d098a 0x1664046801d0d96 0x4fa047c1970b92) (w 0x8cc2a6819506fe 0x87439e81c304e6 0x7407e800308e6 0x13ac274859d011a)))) (q (q (q (w 0x2b60cb85c90b32 0x97c3d2829f0295 0x39428488a9068e 0x2410f854d06e6) (w 0x6ec0f1820f011e 0x1e742cc84e9015a 0x1e6c23784730e7a 0x13143cc805d0006)) (q (w 0x65c07e821d0b92 0xdea004c08d003a 0x1441386cd1112 0x200415880c30c9e) (w 0x15b42bc87a5053e 0x1e64237805d0012 0x1e5c001879b0942 0x7407e821d0222))) (q (q (w 0x17240cb8193011a 0x1e92002c08d003a 0x289c00e40099626 0x1b7c32c837680bb) (w 0x1b7442286d5100a 0x23e0d6801c811b 0x27da056c1570039 0x5ac42c40e59596)) (q (w 0xf4c491842681fb 0x2e6400e41119322 0x52e505808a827f 0x1e6a09ac43f0269) (w 0x8540f041578006 0x19e2e680668327 0x21020cac579109d 0x10ac18841978982))))) (q (q (q (q (w 0xbac429419f884a 0xb3c636837d0602 0x1e420d6c003140a 0x1a43a480031482) (w 0x32c15b801d189e 0x24fc52541af8cf6 0x1b544028679056e 0x6de50287910aae)) (q (w 0x20d461f81a30a69 0x68e5028791056e 0xaf44a081b70ced 0x18620d1c1a314ba) (w 0xb240cf864305a2 0x68c260801d057e 0x67e5028791056e 0x1e420d1c5c716c1))) (q (q (w 0xadc2c381ad08be 0xb3c1fd81a30cf2 0x6b60cf8c33077a 0x90c3f4871f0f21) (w 0x6ac0818477053e 0x1d5c2e6814d0c2e 0xfec0d18679035a 0x67c1678c33077a)) (q (w 0x1314293414d856e 0xc2e78511035e 0x67e0a682b70372 0x19ec06284210e91) (w 0x1e442ab86d3035e 0xcac1918301033e 0x3162d182b7029a 0x155c3a984c51299)))) (q (q (q (w 0x268c33f82d715a2 0xc044bf813b035e 0x1d6c2e3814d0cf6 0x31616782b7018a) (w 0x19ec5d280730ea5 0x1ce06282b7029a 0x1d72030c5c700c1 0x29342ee40c58522)) (q (w 0x138450f86bb0826 0x53418c8c64829b 0x2b040e68a370b12 0x193433f846f0f12) (w 0x1a9436f8659057e 0x1b4c413888f0daa 0x19cc2aa86dd108a 0x1a0433d8c4b0cf2))) (q (q (w 0x67e15b875700e6 0x16a44448a1b116d 0xd04189829f111a 0x124c61e82cf0ada) (w 0x209c15f864d033e 0x155436e89090da6 0x1a0433d8c4b0cf2 0x67e15b875700e6)) (q (w 0x242400e8b3d05f1 0xb4436e869f0c86 0xaf425685590066 0xadc09d8a5d057e) (w 0x1b8a019c0730d02 0x1d7436f86d50bde 0xcc25d801d0aae 0x1cc3408673057e)))))))) (q (q (q (q (q (q (q (w 0x6b64ab831a8067 0x1b3c106862b0c42 0x201436f8659146e 0x1544369888f0daa) (w 0x11bc32685210a26 0x1b7448486d3111e 0x291c26d8ac1039a 0x1a042a886d50d4a)) (q (w 0x19cc33f82bf00e6 0x154436a86a5018a 0xafc0cf80330cfe 0xce33980730d02) (w 0xe2402d83cb0cf1 0x3161df84c512f6 0x67e148814711c5 0xafc062801d0eba))) (q (q (w 0x19fc33980730d02 0x19ec01987530006 0x313c33f4033856e 0x4f20d7c0330006) (w 0x1b7c2f786d104d2 0x6142aa86d50d4a 0x61406681af0f22 0xcc33982b7057e)) (q (w 0x6de5d28032835f 0x69c10b80650d3d 0x131409d8a5d00aa 0x6dc3a981af003a) (w 0xf3433b41d7856e 0xe44365882b0196 0xcc339875b0712 0x19fc0d7801d098a)))) (q (q (q (w 0xadc0db87530006 0x1a6c29241d983ae 0xbe410b866b0d3e 0xafc16782d71172) (w 0x6bc00e84c50372 0x6dc3a980030cfe 0x105c2d181d7056e 0x76401980730d02)) (q (w 0x11641148c3e8067 0x2f943ad82970b86 0x19ec24584d904ba 0x250433b82b7018a) (w 0xaf452e8033097e 0x15b42678666818b 0xe2c33d874d1442 0x1d6c2e1838911ee))) (q (q (w 0x1a0415f864d09e2 0xc33f847500e6 0x122c26c89410cee 0xadc52e82bd097e) (w 0x316062801d0066 0x23dc3a685c307ad 0x6be00181bf06fa 0x720dbc7450cf1)) (q (w 0x4f402d87fb02de 0x25040d7867b05ae 0x19fc25f82bd14ba 0x31401982b70006) (w 0x85c5d381a6818b 0x4ec513801d0982 0x297415f85130d3e 0x1cc3408033056e))))) (q (q (q (q (w 0x1b7448480c50f22 0xce06287910aa2 0xe845d5877d0d01 0x1ce0198c5f0ce6) (w 0xcc62f80cd0cf5 0x1ce33b801d00e6 0x532062c0331755 0x1554369882704ae)) (q (w 0x104c07583ec827b 0xbbc227844d092e 0xc1c09e847905e6 0x19fc2378a370b12) (w 0x15410b81a70976 0x4e40ce8a790d3e 0x17f432c83a10276 0x223c36a86a50dbe))) (q (q (w 0x155436e88450da6 0x19e432680c50d02 0x317c33980731026 0x1d4a062c6770066) (w 0x1cc33b80c50e96 0x20d45f1831080e7 0x59c34040c58936 0x19fc06286790e8a)) (q (w 0x19ec3f687530006 0x19dc0198c5f00e6 0x131421481b680e7 0x7c25f840c818b) (w 0xf0c34080c5019a 0x1ba42e483f30116 0xc0c184830f174a 0xe200fc67700e6)))) (q (q (q (w 0x7c1cb8871018a 0x22c37482bb0066 0xc3c1818677174a 0x2fa00fc0730612) (w 0xe61cd83970816 0x7200fcc39003d 0x12fc26280390eba 0xe62e488f7077e)) (q (w 0x22e15d82b90775 0x11341ef835b0379 0x3164045840f0896 0x1b74060805f108a) (w 0x19342ac804314f2 0x1cc15d80390f22 0x121c00c8bab0d02 0x7c33d86770066))) (q (q (w 0xaf40cb805c8033 0xec02c405d8066 0x1b7c2f78a790086 0x193402e86730ab2) (w 0x2eac34080390f22 0xaec00c801f0cf6 0x66019867700e6 0x2f7200fc42f0269)) (q (w 0x171c14140398006 0x10e05c80e68077 0x8e202cc3010fa9 0x132422b405d8016) (w 0x22e2bf851c80e7 0xa92062c03308cd 0xa7c24e40cd89f2 0x2c600a80b081cf)))))) (q (q (q (q (q (w 0x7ca075c00b0771 0x72c54441358b7e 0xf6237803c8277 0x7209ec4c50039) (w 0x54400e414d8426 0x59e261801c82a3 0x720cbc4c10039 0x12ec00e41af896e)) (q (w 0x6fe10b801c8373 0x720ebc20f0039 0x1ac00e406d80da 0x5560aa801c80d7) (w 0x720cdc19b0039 0x5ec00e417982f2 0x5f60be801c82f7 0x720a9c1530039))) (q (q (w 0x16c00e415982b2 0x6960d2801c80b7 0x1f8200ec1a70039 0x6140b141a7830a) (w 0x5860c2816082c7 0x1ba0b2c18502c9 0x6143a1406f830a 0x766265862c830b)) (q (w 0x12fc3c88a27032d 0x7be220883883c7 0xcc15e8b430341 0x78c2ab86df0c3a) (w 0x12a40fc81a68343 0x78c15c82bd095a 0x7cc0d0867e83e7 0x7ce056848c8343)))) (q (q (q (w 0x1b542f7880503c9 0x13640a085590dbe 0xc241878649091a 0xcc0f181f30032) (w 0x1bc20d0c1a1057a 0x19e42b7858d12de 0x7cc47b80190b86 0x12340a0848909b2)) (q (w 0xcc15e81a10f22 0x9144bd41e583c6 0x76c0f281610a3e 0x6843c88489091a) (w 0x6860f18033057a 0x122424681db02c1 0x78e0fa81a683b7 0x76a0f2c19703e5))) (q (q (w 0x4e424641db897e 0x306c15c84a88273 0x7d633c82bd09fe 0x4f44fc81f70cf1) (w 0xcc13683db0032 0x76c610867283f3 0x76e15e803303f2 0x1e420fac1b903e9)) (q (w 0x6da106c1db0e32 0x30e433d41b796f6 0x16c0db420d841a 0xc33f820d027a) (w 0x6de001867f189e 0x313c09e805b0ad5 0x6dc34083c30b9e 0x1e44001867f041a))))) (q (q (q (q (w 0x6dc0fc867a836f 0x12fc09c41f98f22 0x1e4415e80330342 0x270a09cc1b70cf6) (w 0x7dc33c842d0052 0x641be826d07b6 0x2d041e085cf0066 0x4e40fc875d0d02)) (q (w 0x8343c881b70cf6 0xa209cca790053 0x286c5c341a18ab2 0x171c1de8b32836f) (w 0x4e4032869f06de 0x296452b81b683f3 0x7e433c856f11ae 0x19cc03280190c9a))) (q (q (w 0x83409c806903ca 0x1b7c32c8033057a 0x1b4c41386d5100a 0x255c04641398342) (w 0x113c19d86d5100a 0x297c046c6dd108a 0x6410680c50aaa 0x31609c86810052)) (q (w 0xa406286910cf5 0x16aa09cc1f50372 0xea42d28375147e 0x1fdc065881b15ce) (w 0x11bc4478b1505ae 0x11bc36a86a51552 0x155c36981390cfe 0xa4062867b0032)))) (q (q (q (w 0x6451380288033 0x289c0f240198ce6 0xcc15e820d0032 0x1b6c3de40198052) (w 0x5340a9801c8067 0x151405b815a818b 0x46c0e38bbc8273 0x46e05b811712be)) (q (w 0x934117850f084d 0x65c29540b7816e 0x1f2c00187c082b7 0x5340eb81c28343) (w 0x276215809c829b 0x6de27282c90921 0x4920fac37d18e5 0x2ac22a81fd03f6))) (q (q (w 0x11ac29585310a22 0x1ec0df8755017e 0x18e42fd819d0e22 0x2ae1b48301046e) (w 0xbec1f083390041 0x1fdc447866b01f2 0x17cc2fc87d70c0a 0x91c06e80670bea)) (q (w 0xb5c3e584450626 0xcec010406780d2 0x3e43ee82fb07c2 0x17e430287f70cd6) (w 0xb5c06e85f50be6 0x17a41b987d7017f 0x5840338751073a 0x1f2c23a84450626))))))) (q (q (q (q (q (q (w 0x7d43d087c500d2 0x19e1e183fb0592 0x2c5417d833d0041 0x2fc447866b06ea) (w 0x1f5c06e85f30bf2 0x123c4e9846d0bd2 0x1ec03e872d00ce 0xc4c03b833500e2)) (q (w 0xb5c3e58475088a 0xb240fa87a10f8a 0x2541e1806907f6 0x8c018402186d6) (w 0x2bfc4c0818f02e2 0x1a416b8873119a 0x82011c8bd1442 0x194c493402189ca))) (q (q (w 0x84388820b0046 0x7d43d087c508ea 0x861e183fb0592 0x5040ac80ab0159) (w 0xcd43248491176e 0xc041b484e5032e 0xf0c1fd82c9060a 0x8618280590042)) (q (w 0x662018c49f0739 0x2e405440678882 0x62c09e838880e3 0x3444f882cd0f4e) (w 0x110459a807111ea 0xdf400187a90e82 0x8a2038c0670182 0x1d0423a8ab10236)))) (q (q (q (w 0x10245e4813700ce 0x3ec1be8071096a 0x34401440778006 0x19c03b87a7059a) (w 0x1fd4171813711ea 0x1c425a84091792 0xdf43d7800301f6 0x1024164839e8053)) (q (w 0x14ec52185ba80cf 0x223c3e689f709ea 0x72038c16f0ffa 0x56447340778402) (w 0x23d203ec1af08e2 0x61409e40a9859a 0x2fe4ae87e90157 0x298207cc37d106d))) (q (q (w 0xdf441b811b8092 0x11408d41598006 0x5c609e8b7a8237 0x256a0c5c32100e5) (w 0x1ac0c4418f827a 0xa8427c89cc8313 0x7ee1a2884283f3 0x166416f83250619)) (q (w 0x6562bc84e9032a 0x23a0fec2eb1071 0x5e402381c302a2 0x6e40bd8bd4841b) (w 0x84e215875e841f 0x5820fdc1fb0765 0x2b42484035806a 0x27545ba4161832e))))) (q (q (q (q (w 0x13940b04217885a 0x704412421b987e 0x7c20e0c9c5105a 0x75627f84a703aa) (w 0x18642dc834f042d 0x87e216837d077a 0x62106c20d0349 0x3600b8013001a)) (q (w 0xef44d482490356 0x6cc219800c8027 0x13bc0a9848a802f 0x88618f895e82a7) (w 0xcfc4af85150b75 0x7cc0b085330a82 0x18920f9c1970882 0x1b3c158822588f6))) (q (q (w 0x1a9436f86590c96 0x32114c5510daa 0x8be2e3853508b2 0x952119c0890019) (w 0x9160f582398c52 0x91e5da80730979 0x32124c5bf0f19 0x15040ea88d306d2)) (q (w 0x24f42e3842d1606 0x65421b800c83ab 0x2b120cac9e90b7e 0x14a12ac20f0a82) (w 0xb9c0be806b01a6 0x2b240a688f280a7 0x13fc21a8683107a 0x5f62e3893d0372)))) (q (q (q (w 0x3212ec0970385 0x97e2a1857f047a 0x24720aec1c702b9 0x27fc0f141c7844e) (w 0x15fc00641e38f86 0x10b42e385350b6e 0x65428382de844f 0x1bfc2c4419598ae)) (q (w 0xdc2131c86500e6 0x3240c6426580ca 0x99e1fa800c8193 0x9a624d89e90fbe) (w 0x211448683e70119 0x1ec0c4408d8dba 0x9c6051800d0032 0x442139c81304d1))) (q (q (w 0x64389806b024e 0xafc19182cb0a26 0x4461a58409070e 0x11bc27e847b102d) (w 0x66c47387bd0066 0x2440ff86cf02d2 0x16ec3768139084e 0x168c14b829d0532)) (q (w 0x2dc19b86d50d4a 0xac40aa85590f9e 0x1a0c0a682950032 0xd2c088800d0a0a) (w 0x1b74484837d117e 0xce2ac86df0cb2 0x20b40e180c50f79 0x13d4283851701de)))))) (q (q (q (q (q (w 0x15fc2dd812508b2 0x9fc10d8472816f 0x49405b80f1001a 0x124028871f052e) (w 0x34c1dd82d10096 0x1b4c447837d001e 0x9cc3e380330ab2 0x2de16681f2801f)) (q (w 0x17f4007892503f9 0xb3a007c5590dbe 0x20c01781df02b6 0xb4417c80550136) (w 0x1c4c1b3808906ae 0x294c0a682bf0a26 0xa542c2868305a6 0xcc00783010a0a))) (q (q (w 0x1b7448487c706fa 0x3e38c82730ab2 0xbe5bf804d0775 0x7605681970039) (w 0x113c53282ed0381 0x162411483dd142e 0x17f432c85a308de 0x223c36a88050dbe)) (q (w 0x1b74422868d0da6 0x11400e40338aaa 0x11617183bb009a 0x9c2026c12701d5) (w 0x86c38581bf024e 0x26e45f834b001a 0xbc0f780d10031 0x6fc05b801d16fe)))) (q (q (q (w 0xdf404d86fd0e4a 0x1ca41ed82a6805f 0x1a9404680331252 0xce2aa86d5100a) (w 0x6405b804d0e15 0xccc0ad409b8696 0x1c9423e83670112 0x53404d85850dfa)) (q (w 0x141414a86830762 0x1540328033005e 0x234139837d14f2 0xf3c386402f8aaa) (w 0x53453c851300aa 0xe1c04b82bf0646 0x3410d840908e6 0x22fc36e890906fa))) (q (q (w 0xd9c1e740338e4e 0x29e402a80650e1a 0xcc2828683029a 0x1554046802f0e4e) (w 0x7ba007c719001e 0x3b4168801901a6 0x13d41ec846d092e 0x22c4ba83910916)) (q (w 0x2dc61f857f01f6 0xdf4056819703e6 0x23442ee8238805f 0xa5c14c802f0f4e) (w 0x1ea415a871f1616 0x196413987b10f56 0x1a9436f85fd0c8e 0x1b4c44786d5100a))))) (q (q (q (q (w 0x134384402f8ab2 0xd2c53c801900ca 0x74a019c37d052a 0x163443d82570642) (w 0xa5c14c85bb0ada 0x1c8c15a871f1616 0x191c32c87ab0066 0x223c36a88050dbe)) (q (w 0x141419b85590da6 0x3c3d487b1005e 0x62007c2730e32 0x2e00a800b0022) (w 0x83c47e400f801e 0x2c27f8a670dda 0x5622485d68023 0x17f400a86250561))) (q (q (w 0x154c08986df0cb2 0x32019c7cf005f 0x152453388d30102 0xa2c00c824f0272) (w 0xdf45ed834b117e 0x524367404d8016 0x1ca453c80650e3e 0x2f6c04683b1009a)) (q (w 0x5442a881c506fa 0x95427f86830386 0x714019800b0372 0x95427f86830386) (w 0x2c1348719001e 0xcc3d5802e8067 0x95434181c3038a 0x3e005800f09fe)))) (q (q (q (w 0x11c41b2817b04b9 0x87a017c00b0f86 0x171c0098c6f022e 0x2c0dc81d48067) (w 0x3c019c033009b 0x120c12e400f944e 0x21c61f800d08e2 0xeec09183550096)) (q (w 0x28a040c00b06fa 0x202044c12701d6 0x2f6c06983bb0442 0xf4c09380890032) (w 0x2c45f834b06fa 0x22608980148103 0x1104007408b9796 0x26e61f8a52801f))) (q (q (w 0x49c5b88233013d 0x27c1b3800c813f 0xa6a062c1bf16e2 0x312068c41306ba) (w 0x1c4402a80c5824e 0x2db2076c19d01ba 0x3be20c835b09ee 0x1ae437d8a750b11)) (q (w 0x15040a941118d42 0x1eec271859f036a 0x162a091c00b0512 0x4e600587df0936) (w 0x222437d85fd01d9 0x29a0a4c29f078e 0xba44f0823104ca 0x17bc48488450566))))))))) (q (q (q (q (q (q (q (q (w 0x1ab435586590c8e 0x2a920a8c21d148e 0x227c099cbcd0266 0x1ba4284815b06ce) (w 0x48c0eb83f91406 0x5443dd819709c6 0xc5c189831d0642 0x1f14077814907da)) (q (w 0xdf43e580f30b0e 0xf6c09c87d9053e 0x10641ad894481df 0x4ca091c29f07da) (w 0x280c3748a8705c2 0xc4c18e835d07f2 0x161c07781490246 0x1f641be87cb01e6))) (q (q (w 0x276a077c3db0272 0x48e3888bcd06be 0x23da099c1e9112d 0x3bc2e48149827a) (w 0x16bc0c0865681df 0x54e271815a82a3 0x4e43ec87cb02a1 0x56e07783db0e5a)) (q (w 0x3e20bdc13d12b9 0x259457a846b031a 0x3e6001837d077e 0x3be1ed80ef02b6) (w 0x22fc3f9894301d9 0x3bc3eb83e70e5a 0x122a077c3cb0fb2 0x1dc15a415b835e)))) (q (q (q (w 0x76c328811b0a46 0xb43f980b310fe 0x259457a89f90e5e 0xf6c09e837d077e) (w 0x1de1e583e701de 0xf2c09e893711ed 0x1ba203bc0ef00ee 0x235202cc23f00b2)) (q (w 0x1ae437882630286 0x2f8414e82990d42 0x1643e2816f04ee 0x1a445f8c210f76) (w 0x1a448740ef8f96 0xbf4103850a8237 0x1a6452c82b51136 0x3bc3ec811b0ca6))) (q (q (w 0xb12077c72d0f96 0x51c43f86570f6e 0x301c1ad85f50bf6 0x30fc0348ae901ba) (w 0x9b4207843f0872 0xf74077800b0db2 0xf6c03b83e707c6 0x46e21f82c681df)) (q (w 0x3bc3e586e107d9 0x164633418d80ee 0x1f1439683f900d2 0x66e03b80ef0fae) (w 0x64a0d7c00b0fbd 0x46c14481b502ca 0x13a41b6853f13a2 0x280c09380a300f6))))) (q (q (q (q (w 0xf6c2078123087e 0x1dc39680ef0fae 0xf6c09c40a38016 0x1ba0b2c0ef0fae) (w 0x142404f83570092 0x11f4108809106ce 0x2c1fc810b0136 0x324413898c8093)) (q (w 0x286400c85f3010a 0x26e05c80b301ba 0xafc3dd81471291 0x632024ca530092) (w 0x12404d8ae906ba 0x1cb43eb83db0246 0x28c0b287d900d2 0x12603b80ef0336))) (q (q (w 0xfb418e893908b9 0x12420984470832 0x1dc03481650fb2 0x1eea024c0ef0f96) (w 0x301c60f81411862 0x44414d409b80d2 0x17f409c86570fb2 0x1f2c03480dd0bf6)) (q (w 0xf941ef809b0f8a 0x1f5c03b83db0092 0xd4244404981de 0x138c33185411282) (w 0x1de6108076806b 0x1ef436c811b04d9 0x2fa04dc00b07b6 0x12404d809f877e)))) (q (q (q (w 0x3e2024c07701de 0x12fc01a407787b6 0x40c27940358b92 0x26e3d386170026) (w 0x26c13682bf033d 0x17245a781b1006a 0x94c3d440358016 0x172401a81488147)) (q (w 0x1e9a01ac0030146 0xf6c01a40a38236 0x281407b40358092 0x1c32051c3a10146) (w 0x4c4b4812d1702 0x8dc3d486370b9e 0xafc0518147033e 0x2c00186d904da))) (q (q (w 0x1ecc2b782508147 0x1b644fc840f1682 0x1ce4051800b027a 0x1241ed80350147) (w 0x40c009403580ee 0x1de30b84f30b9a 0x85c1b4825f1605 0x2ce39d81a30b8e)) (q (w 0x3205cc06b0031 0x4a401d85c709ae 0x1241de87ae8077 0x84c00640bf806a) (w 0x3262e682d90d8a 0xdf41e580b30fb1 0x1243d7842f017e 0x3ea01ac3db006a)))))) (q (q (q (q (q (w 0x1cec1b4800d127a 0x20ec49a40498346 0x10ac15440b386b6 0x18d43f940bf884a) (w 0x10241fb800c81df 0xad40e5862481ef 0x19442fa84d10bae 0x146c07780c70186)) (q (w 0x9a43eb8c370176 0xd40a887d90882 0x1ebc005872d0f96 0x3be14f8a2a8177) (w 0x195c56a88450cf9 0x200415888ef10da 0xfe40764103853e 0xd407781f70fae))) (q (q (w 0x44620581388217 0x1b9c2fa88bf01d9 0x112c027844e81db 0x17f440286570d42) (w 0x1f5a027c5f50bf6 0x42c3ec811101da 0x1f62076c0bb006a 0x113c088835b01a2)) (q (w 0x13c32b86a10fae 0x289406e85fb0bfa 0x1ebc3e5803500d2 0x3205dc0bb01da) (w 0x3643f940d1922a 0x3b600581c281b3 0xb7a085c00b0515 0x2c4e741118016)))) (q (q (q (w 0x476005811c825b 0x109a09cc00b0805 0x2c14641418016 0x10600580408293) (w 0x257a0b2c00b0525 0x2c30f418d8016 0x66e00586d88327 0x4d20cfc00b03e1)) (q (w 0x2c53941358016 0x536005814c8347 0x7ca0dac00b0419 0x2c0be41c18016) (w 0x656005819482fb 0x322005c00b016d 0x2de1de83fd017e 0x2ec1e580330fb1))) (q (q (w 0xff421780c88067 0x30406c40bf877a 0x2ec1e587d918de 0x112a019c03300d2) (w 0x35c34b80c10126 0x101442440938dce 0x19a404740bb853e 0x17ec48c408f834a)) (q (w 0x40a064c6390332 0x1f3c07780dd00be 0x24a02fc21d0fb6 0x1eca02fc05f009e) (w 0x5ec02f8093820e 0x25ea06bca05077e 0x35e06b84bf030a 0x3661df817b00bd))))) (q (q (q (q (w 0xefc0bd8b410125 0xca049c0d9027a 0xd402f409f813e 0x3e202fc09f0066) (w 0x1e9c04d809f87fa 0x1dc04f409b8b92 0xcc60f809a80ef 0x26c05d87388137)) (q (w 0x35c019803500d2 0x17c01a80330126 0xcc1ff80a28137 0x114c0648236813f) (w 0x1dc0a3809f01f2 0x1efc03485cf0026 0x24c06b809b0f66 0xd602f80350066))) (q (q (w 0x170c4fc80ab1019 0x1ba2019c033006a 0x56a010c14b0042 0x1f8c292403588e2) (w 0xc9c5ff405f96aa 0x1de36285290a62 0x24e02a80c51799 0x26e0198c390f41)) (q (w 0xea04fc3e3009d 0x163201dc3ff117e 0x28e2b789c907d6 0x195c57780010315) (w 0x17ec43f86e7097a 0x23a2000c0dd0bea 0x22c2055c3e70746 0x192c43286250ae6)))) (q (q (q (w 0x32600287a28177 0x35e1f1835d1181 0x2ca011c0230ca5 0x42406240b38832) (w 0x61a03ac06d00ea 0x2284383868f018a 0x1164000819d00aa 0xa742fd86510de2)) (q (w 0x21fc2f782970532 0x1fcc47880c30c72 0x12842e1879d186e 0xc3cd80c9043a) (w 0x25343cb80330136 0x4f41e587a50b86 0x91a000c09b0066 0x21fc32b83e318ba))) (q (q (w 0x50c2fa85fb009e 0x1a46108c0701ba 0xcc04d80c90002 0x11a40d58016809f) (w 0x249c383836f0256 0x12fc3cc8a550ca2 0x173c00083c3129a 0xcc04d804f0f2e)) (q (w 0xce03680b88003 0x2502027c0750031 0x203ac6630a82 0x141413340019872) (w 0x26e24d8b9f0326 0x3206cc13d1299 0x6ac0d980171326 0x30fc10c40178786))))))) (q (q (q (q (q (q (w 0x4a400b40dd801a 0x1e43c9852881df 0x1e60d8821509ce 0x2077c5cf01dd) (w 0xd7c01340018e32 0x3e60df81a4804f 0x40e3e4800f0f35 0x41e3ed800f0f45)) (q (w 0x1b744228065004d 0x1e5c00787b2804f 0x5a407c87148213 0x1e7400787d281f3) (w 0x77421581fa8287 0x101c1334147801a 0x23640f181a88297 0x3c3cc415b8b8e))) (q (q (w 0x3c390417b8f7e 0xf8c53741858e5e 0xee21a803a830f 0x62e28681910019) (w 0x6463df89f30f91 0x64e00082851621 0x71a083c45f020d 0x79461f80ed0002)) (q (w 0x11c41b2823f041e 0x2e9408341a58002 0x2bfc1c781d8820f 0xa743fb82591212) (w 0x15445f686d30dba 0x6a6065823505ae 0x1f401783810241 0x44ff87ad032e)))) (q (q (q (w 0x167c1ca824e805f 0x13d40a9407d8002 0xb4417a849706b2 0x165444789090776) (w 0x154436986dd0236 0x4440eb845f0322 0x11b415f82cd00fa 0x25040b085410a92)) (q (w 0x2b423a84e3032e 0x41c000800f06fa 0x5e4035801c82a7 0x220bcc00103ae) (w 0x1b7c08886590b5e 0x15042a4855100fa 0x138c0cb894102c2 0x41c5d28153015a))) (q (q (w 0x46c59a40098002 0x2f400c837d0726 0x2203ec001016a 0x20840c94009944e) (w 0x16c09f41078816 0xcc4136413f8002 0x2c6c08d80a1001a 0x30448a819902b2)) (q (w 0x258c1ac8bc50402 0xdf403485b1165e 0x1f1c1df813f02de 0x243eb87390006) (w 0x1b0c3ed40a1853e 0x243eb83bf0142 0x46e0a8872c8143 0x65c4a085410326))))) (q (q (q (q (w 0x405687cb09c6 0x54e1df813e82a3 0x54c0ca81510fb1 0x2f405441518002) (w 0x240a880a08153 0x2de05b87ae82a3 0x284004815302a2 0x1b1c218811a82a3)) (q (w 0x2840ca87d90f96 0x2dc00081510012 0xcba05bc0a10012 0x28605080b7077e) (w 0x2b43a28c310f89 0x65c03a40b78002 0xff400080ad0b9a 0x2843d080b70f5e))) (q (q (w 0x53203ac0090fae 0x16fc62b807704f6 0xf1400084e3032e 0x1f643eb80a1088a) (w 0x2dda03bc00900ea 0x1f6403b87af07fa 0x1d600487d700ea 0x1de0008137020d)) (q (w 0x105c02b88e11491 0x1f1202bc0690f96 0x315c0888c4f182a 0x1dc39680570fb2) (w 0x11141e2800109c6 0x243eb80a10f42 0x8c15a405780ea 0x14b425982010f8a)))) (q (q (q (w 0x30fc1b1850904f2 0x5242a1857b08a2 0x11d427185cd17d6 0xff403a80a10f42) (w 0x243eb80570f5e 0x28543ed40098002 0x1ce400187c70e8a 0x284064800100b6)) (q (w 0x1cc406440238012 0x8c00480030142 0x402d8a128047 0x4d41a9814a80af) (w 0x12fc62b8b770136 0x2203ac5bd09c6 0x118a03bc02300ae 0x2f7c0018977082e))) (q (q (w 0x2405080c900ee 0x1d412040778046 0x8c03b800300ae 0x2605080090192) (w 0x982011c17f015d 0x96a02bc81b0962 0x5bc158864f0ffa 0x40af88e680eb)) (q (w 0xb34036803680ef 0x1e407681790032 0x4dc1a584b9024e 0xde0008197015a) (w 0x1b60bf80b50459 0x174404680370309 0x42400485550b0e 0x1c5422f81a5001e)))))) (q (q (q (q (q (w 0x15541be800f004e 0x2e203cc45f0212 0x49c06280eb0162 0x2a5c221819d0e0e) (w 0x1e940468185117e 0x155436f85fd00f2 0x65c0db81090012 0x2e9400080ad08be)) (q (w 0x26e27b841e80f3 0x1e92050c5490909 0x40c2803f0076 0x62058c45f015f) (w 0xf44041812b0312 0xef40fa871506f2 0x20e000837d001e 0x20c3d287550e0d))) (q (q (w 0x71407f8a6507b6 0x8040f3829f048a 0x3cc15a8a0d0562 0x17f432c85870162) (w 0x155436a88050dbe 0x2a203cc0790012 0x2e9403c40838002 0xdc0ce871080f3)) (q (w 0x1e439681a50b46 0x2964157870e806f 0x195c35081f91112 0x17ec2fe8805104e) (w 0x1f2c01b85f50be6 0x1f142b780b3053e 0x22c403c8009034a 0x168c2c3829f0ba2)))) (q (q (q (w 0x1e43d780090ade 0x1e4402286e8806f 0x5341a5800b117e 0xdf439681370972) (w 0x2b40cb81b70b16 0x37a022c00100f2 0xa5c31281250392 0x196430482b1056a)) (q (w 0x9d409240a987ce 0x7142a4818d049e 0x164c26c84df0916 0x2a435086f10d1a) (w 0x12c0e086bd00fa 0x30c06383bb0bae 0x1f2c2c384750182 0x6dc2c581a506fa))) (q (q (w 0xf9c07980ad032e 0x40048079008a 0x60c4a884a480fb 0x28641dd80510f22) (w 0x6941be85870016 0x2b40cb81b70b16 0x400480f300f2 0x2f340df801c8017)) (q (w 0x36a00ec00100aa 0x114005801d00fa 0xa74039400b80f2 0x164c158868d0532) (w 0x43c40286570d42 0x2c2fa85fb0bfa 0x2423a804507ce 0x1e43d780370fb2))))) (q (q (q (q (w 0xde06089b08017 0xafc0e681cf0049 0x7d401585e1003a 0xfa43b9816902ea) (w 0x186c13083db07c2 0x209c4f0803703ee 0x13e432786550ffa 0x20c4158891309ee)) (q (w 0x1f2c23a856f053e 0x2b40cb81b7013a 0x2c01f872d0012 0x1e43d081a50f8a) (w 0x59425240258002 0x275430c879118d6 0x943ec85c7044e 0x65c0db81a5013a))) (q (q (w 0xef4041837d015a 0x403c87a10016 0x1f6450c8c6e8017 0x12d41ed810e804b) (w 0xa74346837310ca 0x1fdc40d86a1074e 0x24c06d85f30bfa 0x1f2c39681370412)) (q (w 0x2b3408a83a1078a 0x43d780cb046a 0x35c08788648057 0x5a40b9801d01b6) (w 0x2b3408a87cb0ff6 0xf9c16b80cb046a 0xbc3e282d70056 0x2438187d90742)))) (q (q (q (w 0x7603c87af0016 0x1f62017c00100d9 0xde14b829f045e 0x2c022c2d701e9) (w 0x65c05681b7006e 0x1460008079003a 0xd426c80cb0c35 0x6dc01b80510f8a)) (q (w 0x2c0568009032e 0x2e000801d00f2 0x2a6c005401d944e 0x30433784c6806b) (w 0x82c4238b2f1122 0x1104040871106be 0xdf4005806902de 0xd43ec803f0f5e))) (q (q (w 0x82201bc001003a 0x13fc0f1857f0902 0xdc3e280590f5a 0x7400580350fb2) (w 0x743968001026e 0x17cc2eb8bca806f 0x14606380c30c9e 0x15fc2e980b501e1)) (q (w 0x49402880710b02 0xb440258075052e 0x124c07980c103de 0x128a025c0010882) (w 0x1a840f585930d1a 0x17d42fe810f100a 0x1f6402580db12c6 0x1a43e581f70d8e)))))))) (q (q (q (q (q (q (w 0x2423a816f07ce 0x12e005801d006e 0xeec09c80230031 0x1dc21c8a1917b6) (w 0x11c41be84b300b2 0x1e8402587c50002 0x4ec4804023803a 0x2a841a183e90792)) (q (w 0xa7c27d81f710aa 0x1f2c025c56f02de 0x2423a802500d2 0xef404180370016) (w 0x743d080230f5e 0xe0c09c899c804b 0x8f443780210732 0x1ebc1de80250f8a))) (q (q (w 0x743d0837d0046 0xb9425740218002 0x207a011c06f008e 0x18cc0178119033e) (w 0x78c36380e30242 0x1c0c3ec89ff0f5a 0xd94259850100ee 0x313c3e284710012)) (q (w 0x19c104800d0016 0x841d08445078a 0x960008137003a 0x8c2558991034d) (w 0x62a011c2c317ae 0x8c28185010216 0x23ac094871106de 0x1dc09b80cb053e)))) (q (q (q (w 0x56c3ec84710966 0x1f1401287af0742 0x740058021189e 0x174c31940238002) (w 0x1eb40f186c70272 0xe8401a87d913fe 0x2c0108c4f0f8a 0x2e0008023003a)) (q (w 0x76000813702b9 0x860058a9b02a5 0x6dc2ca8b1b01a1 0xdf425f86c3005a) (w 0x8400583bf0106 0x8e09f800a8043 0x2c3618a9b0f49 0x2442012c0210046))) (q (q (w 0x27843468ad51142 0x193c32b87fd108a 0xa7c01ac9130562 0x1e740b887a50ade) (w 0x4005805b0012 0x2c01283c30f2e 0x28400e40378042 0x76000800b097e)) (q (w 0x68c54e854101b9 0x170c45f801d0282 0x1e5200ec0010016 0x85415f853106b2) (w 0x11e00084e70a66 0xdb427289c70cbd 0x4b422c8a97081e 0x1c1c023818d0346))))) (q (q (q (q (w 0x7439083e70502 0x2c00484bf0b86 0xdc0348a9b0f4a 0x8401283c30f2e) (w 0x2d94160401d8016 0x86065829f01ce 0x42c13581d70369 0x216c34e40258002)) (q (w 0x25440478201037e 0x5c43d980250e5e 0xa8c00180090b0e 0xbc00c80230786) (w 0x16c0b3822b015a 0xc01080010016 0x2c01183c3003a 0xd0c10381328043))) (q (q (w 0x20c408286f5022a 0x740658c4f00d2 0xa7c004856f0042 0x7462780208047) (w 0x1ea40348564804b 0x90403080250342 0x2c001854f0012 0x7406580230042)) (q (w 0x193c29b885c8013 0x8b2005c8b10562 0x4126401d8002 0x8e000824a8043) (w 0x4da012c001049d 0x405a402f8002 0x11e0008242806f 0xa12028c0010179)))) (q (q (q (w 0x408540558002 0x186000828e80b3 0xbc2033c0010221 0x41a5406d8002) (w 0x1c6000835080df 0xeba039c0010755 0x43ae40758002 0x1e6000811c80ef)) (q (w 0x108a03ec00107e5 0x40a040818002 0xfe000803e8107 0x121a047c001029d) (w 0x4252409d8002 0x2a600084b48143 0x742056c0010475 0x404b40b18002))) (q (q (w 0x16e000805a812f 0xc2059c00102a9 0x45c11340018002 0x2d602d85da8063) (w 0x9bc30180a5168d 0x29643282ff0446 0x1e8205bc7390fad 0x4243d740b982ae)) (q (w 0x18c5368bac817b 0x3a406240638416 0x34c042806b023e 0x1f2c01a406b824e) (w 0x2a6201ac56f053e 0x2740398093057e 0x1f5c1be840b07f2 0x1cb43eb80550012)))))) (q (q (q (q (w 0xd42d786570302 0x2403b845f0f96 0xd422f87a0806b 0x1542058072806b) (w 0x1ac02740558012 0x1eba027c06f005e 0x6201ac03508be 0x31201bc03700a2)) (q (w 0x1a2434640338066 0x202434640519552 0x1ff4052406b89b6 0x2404327865109ba) (w 0x21602880cd0562 0x27609e805b12f5 0x1fac06440a5806a 0x106404240c3853e))) (q (q (w 0x1e7407980c30826 0x2e423780c90ade 0x242a7829f0f32 0x322042c0a5006a) (w 0xd404280a50262 0xd404e8796810b 0x161401c4085810a 0x1dc04240398336)) (q (w 0x394130409d8012 0xed41d980c105a2 0x1bec42840a582de 0x9840528647081e) (w 0x15bc060829f02de 0x1b407b87391636 0x11bc1be83bf0152 0xc04e87a90f4e)))) (q (q (w 0x1b60048085006a 0x126442a84db09a5 0xa7c2b7890103ee 0x11c2d040a582de) (w 0x7c0a5891b09d2 0xefc36281991636 0x203400485c906fa 0x172403489630182)) (w 0xa7c0b780a50f62 0xc3d487ab0f4e 0x2740368723006a 0xfc009010a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,990899682510405780),(1,2040039),(2,139104932773974),(4,229),(5,563003283896320029),(6,14631420108),(7,17114521721),(8,9408879931164336685096),(9,140752589611168),(10,222669896097798),(11,140754200305824),(12,9798992004),(14,101167016476820),(15,123159731757142),(16,101166680875141),(17,103366442500244),(18,103366039732372),(19,1697975271112318993),(20,77077286114673359315730528),(21,614085963943673533799875280924),(22,17047003262),(23,1286293),(24,9408852905719221198999),(25,981871040228630568),(27,1220742),(28,9298280532617031508124),(29,17114603677),(30,1612442605139566599),(31,15101255837),(32,1040453574210543748),(33,981903479848280197),(34,6912925758),(36,1148541614803321047),(37,314474552821523216352464314376),(38,1148544913673740328),(39,8191322730618393075752),(40,563005485335978061),(41,1040449721154461736),(42,139102315085981),(43,1022632172982434875678038409238),(44,12685000861),(45,16711622696),(46,7674683292164526555269),(47,53332622360593),(48,101167016550548),(49,2751774737),(51,16980091054),(53,4612235513113774620749),(55,14429692051),(56,17114833069),(57,8412706204990915739805),(58,15302590611),(59,125350835830825),(60,101167016558749),(62,17181941917),(64,1148539963522310316),(65,140199410892957),(66,123153825841192),(68,27181383801),(69,1441305820507488297),(70,207266331238429),(71,107605171299158485924904964),(73,9150566931598420541449),(75,140202900865211),(76,53332153065480),(77,21104030009140724997186816170535862301),(79,154489773105229),(80,12617810067),(81,940872817863825226170119077916),(82,2576175536713918192893227685978141),(83,1585447395251560456),(85,4612122919274128392221),(86,633902377916814773217450754196),(87,1013379193511788572),(88,120960776077445),(89,11074052136),(90,1139547610023649320),(91,138546787582048),(92,117655798071382),(93,2535563673064559194522265695125533),(94,1117015861346697302),(95,16980386007),(102,572024229798387759),(103,15238487854838012706903),(108,140754200305704),(112,1612349146651205673),(115,69825498636310),(118,12483674284),(119,16711950493),(124,628943664443651306876809043984),(125,1148544363515281623),(126,279249568330489878),(127,21475205137),(129,1035897191648772182),(134,436899197472710678),(137,991239),(138,483350),(145,1116971880478941278),(151,193520556802065),(158,16712015912),(161,69277353599062),(162,1333121018059104264),(163,348491019033854739981178476542722223612080),(165,16980353230),(166,12483698728),(177,1026915284114505769),(182,139103523578070),(184,140204444155944),(187,93702598165043754723098630),(189,1026889992394014806),(190,140203236532264),(194,702630819223224348),(195,15053106172381042024526),(198,17114325164),(199,139104932528168),(205,136904097628375),(206,2293777),(208,8053940326),(209,140754602811564),(212,567520080415170647),(214,208915598680155),(215,140204712902876),(220,15638257704),(222,3911115110478942232580),(223,11879456808),(251,8523849820),(258,175926021578769),(260,120411020042388),(267,77077507516135194125549774),(274,122114642340295120261734449),(279,140202833707198),(282,53332153065494),(286,8523409190731657134287),(288,1144040757645729833),(292,140204713033943),(298,1148544913472086056),(312,4422097670079130550668317504446504),(343,14020966716627682312237),(359,125358017388676),(366,1153061707439792191),(450,940940827135494306750597283869),(486,38085775467805539186163720),(559,1040505),(569,15436906723),(573,1603336999258169389),(575,436896997912526856),(589,17114833101),(618,15238055566999756415063),(658,193520556818449),(666,140202833731774),(708,13209454080476299665487),(712,1585447395251576900),(725,886403153092134329877170602060),(755,1144002826575265808),(758,3800484181232190627848),(765,3514649),(766,3547417),(768,2555893127110045134517148888711244),(780,123709958054086),(787,1842030525603495980),(803,3547447),(812,3547457),(821,3481929),(822,197367706468360),(833,140203706269883),(834,18790817814),(850,3416421),(858,126458199482470),(867,16644513833),(868,125358687854692),(869,130307430326404),(871,991280),(898,1139547610023682263),(911,991294),(920,1135033558256771113),(938,140202833838225),(988,6510313489),(1021,56630687875110),(1022,3383607),(1026,3416445),(1037,1860034479557951510),(1043,3383679),(1048,8523825262),(1058,3514721),(1074,32039854985043497118449708),(1079,1117016417478754424),(1086,69827377741911),(1091,4612122919274464075798),(1095,3383655),(1099,4095636594410358423596),(1110,3375166),(1111,1044962114592628775),(1113,2629929),(1114,4685936919365754150934),(1119,17114554525),(1129,9408884439714182652111),(1141,34087612104721),(1142,14832099453),(1149,9408974512256620175567),(1152,68727664902206),(1155,38085074455495893823635532),(1156,3514697),(1158,1585335794821480477),(1161,69827176415294),(1165,8412697201091672653972),(1196,1026944424730042468),(1204,3481897),(1213,136904768676024),(1216,162730942472230),(1220,1035951073959608361),(1223,136904298913976),(1228,3121509),(1229,136904097587398),(1235,9445746394417134698656),(1254,1720444885033402430),(1256,936844940499099788),(1258,9408852906269715611783),(1260,139104932864184),(1299,991273),(1303,1711436584656273453),(1311,1612345298024915023),(1321,120960709066900),(1331,1148555359436914878),(1347,127008023109777),(1357,1040425),(1368,1026939476390346884),(1382,563003285842878486),(1388,563003283896246294),(1400,14093884495994609451030),(1402,120960776290437),(1409,1153061709118496990),(1414,1153061708313141438),(1429,210015244730478),(1432,1148554809748234456),(1443,170432825540630),(1455,3506297),(1475,32038674262801896899411984),(1490,991319),(1496,21104030004188964766253810777286197294),(1517,1040453574143393927),(1526,207263780880446),(1561,125358352932996),(1575,6912925737),(1578,8781695141198728511496),(1580,193520556679197),(1582,21475221545),(1585,21475205161),(1591,140202833797270)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732746 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x21400f80770f2d 0x32c073401f8012 0x1840b14035803e 0x1862a58ab0808f) (w 0x1b600486c90f75 0xc3d4829f0089 0xd400f8ba50f5e 0xd61f48bb0803f)) (q (w 0x269c09580630e15 0x1c141e0816f12b2 0x173422f87bb016a 0x18e004801f0f32) (w 0x1ed4001845f0f75 0x243de800900c6 0x1ed4627805a80c7 0xe84036800313b2))) (q (q (w 0x2400f87bd00c6 0x12c01f872480c7 0x263c3da805b00d2 0x7c22f87bb0006) (w 0x243cc80630f6e 0x125411188968097 0x9845a3841d03da 0x21f45f68b2b055e)) (q (w 0x19642b7829f0196 0x1b5440286df0c8e 0x12c2aa86d3104e 0x4f42b5406380c6) (w 0x173c1e18c4f00b6 0x2400187b5003e 0x2402580630f76 0x2bd41f7891a8097)))) (q (q (q (w 0x2f6c020823d006e 0x241de837d085e 0x111405f80b68083 0x1e82031c01f08be) (w 0x111405b8063000a 0x7a002c45f003e 0x26c3e2403f807e 0x1040fb88311226)) (q (w 0x7c222803f0e5a 0x1422f87cb0ade 0x23b40cd403f853e 0x1400f803f085e) (w 0x117c07787a0807f 0x362031c01f007e 0x21600f806d8b9e 0x21400f84450149))) (q (q (w 0x12c00280630e42 0x117c3d080b90f3a 0x6e426a4005807e 0x9845f684950d6a) (w 0xe84065829f15e2 0x1b4c41386df0c8e 0x5b201fc0050aaa 0xd448940638012)) (q (w 0x1cb408a81f71202 0x15bc14f87cb000a 0x1b9405140358096 0x22d416b841b1036) (w 0x33401a80f310fa 0x1f2c00f844508de 0x15bc14f80050196 0x22bc4e6404b8096))))) (q (q (q (q (w 0x1ff4413881b04c2 0x12c3e281b9115a 0x18c3eb829f0196 0xfc00f80050742) (w 0x12e2a58072807f 0x3f2039ca27007d 0xd614f80350406 0x2402c804b00f1)) (q (w 0xb3c0b180008097 0x21c4e8805d00f6 0xdbc02581b10376 0xffc01788eb0e22) (w 0x1f5c01a80090252 0x7c14f86c700c6 0x1cc065803f0742 0x11c00e4001800a))) (q (q (w 0x22cc63140058012 0x1b4000401d828a 0x5ea000ca9b003e 0x1eec0008009174a) (w 0x6742f3401f8012 0x1c7a01ac00100aa 0xf400a86cf044a 0x1a9436f85fd08de)) (q (w 0x154c369888f0daa 0x6ba00ac0010286 0x68c0a5800d0876 0xf624d85bf00e2) (w 0x5401fc1a9019d 0x154c36e89090da6 0x1f5a023c001003e 0x402387d9007a)))) (q (q (q (w 0x14942c48600808f 0x9c2025c001025e 0x49c0278439087e 0x3c0378715037e) (w 0x3cc05740558002 0x5400f405d8002 0x18e14c82b0802b 0x28fa036c29d0409)) (q (w 0x61c09182d50cda 0x1b431387b90f96 0x1f2c04a835f01fe 0x49c027406d80c6) (w 0x24c036804f8e22 0x11c23788bf0882 0x5400f87a10fb2 0x110402740718002))) (q (q (w 0x195c44788450096 0x1f643e580710c9e 0x7c23780510f42 0x12e0008015008e) (w 0x28ba027c06500d9 0xa745c3847b1332 0xac415a8063009e 0xf9c00f87cb08de)) (q (w 0x11c00a804b0e5a 0x24342c48906809f 0x223c4028845035a 0x432786510cae) (w 0x144025872d009e 0x543e5804708de 0x51c056404b803e 0xc042e3814d11f6)))))) (q (q (q (q (q (w 0xdc2168619069e 0x241de837d13aa 0xef404b821701f6 0x161c249847306fa) (w 0x1e8402580bd008e 0x2400080150fb2 0x242401f86d2802b 0x5400085530dba)) (q (w 0x105416d80aa807f 0x201442283848097 0x1ae435886b70cb2 0x12c20880510b56) (w 0x416b846f0156 0x403283cc8097 0xb5c222802a809f 0x5401f80f3008e))) (q (q (w 0x14401d87ae80a3 0xee000803f0fb2 0x1f643aa853510dd 0x1cb402587af0002) (w 0x1c4402282970076 0x11c00a80cb009e 0x19a00ac03f003e 0x1b2c050852b0a06)) (q (w 0x7e00480191866 0x14ec1e381bd02ed 0x6c165808f001a 0x294c15f8591003e) (w 0x6e454381bf0296 0x3164044860d0c26 0xd40298185006e 0x2f401381130e2a)))) (q (q (q (w 0x1e94016837d0082 0x17f432380150f92 0x211448486d50d4a 0x1f4c2aa86df0dba) (w 0x6e00480010f7e 0x23401380550309 0x543e48041017a 0x1f6c00087a506fa)) (q (w 0x2e9400085550036 0x67401987068037 0x17445f83c500ea 0x4004800f030a) (w 0x1e8c0468796803f 0x17f400f803d02fa 0x5408185530dbe 0x2e94000801b001e))) (q (q (w 0x13b4469800c801f 0x1fc01281e10a92 0x20c02c814d0166 0x2f6c12a86830032) (w 0xbc22088bf00de 0x543e284ff0372 0x3c3d0837d0fb2 0xf9c3dc400d8002)) (q (w 0xad414e8b868033 0x241a00dc2b100c6 0x243462c844f06b6 0x195c4028845035a) (w 0x71400c801b0ca2 0x110412a868301da 0x1f2c006872d07ce 0x2f427f82490fae))))) (q (q (q (q (w 0x1f143ec87a1009a 0x360008015001e 0xa5c02f840f14cd 0x12a462a87110a82) (w 0x22fc16880930066 0x1f5c065872d0056 0x1f140dc84ff007a 0x1d400787d9002a)) (q (w 0x111400683a1078a 0x219200cc0010012 0x442b681c500d6 0xa5c14e840f14ce) (w 0x641f38ad9110e 0x1f5c08a8acd046a 0x1f143dd87cb007a 0x3c06587d9002a))) (q (q (w 0x360048001001a 0x1f6400a817d0f89 0x4007800d0f5e 0x1f6c02d818e801b) (w 0x3e2007c001001a 0x32c16b87fb009e 0x16c09e897b0f4a 0x1efc00680030f92)) (q (w 0x24000802d001e 0x462208038801f 0x3402d8171001d 0xa740b5800a801b) (w 0x3174006400b801a 0x17ec5af87d8801f 0x32c12086850006 0x3400087b300ee)))) (q (q (q (w 0x289c00640158012 0x6e2df807c8033 0x3400480610009 0x2440808124800b) (w 0x63404080830046 0x10c01080d50886 0x82400280070162 0x1b1c0048075005e)) (q (w 0x2192002c00d078a 0x1a840a280a7001e 0x17f44b4866b0cae 0x6843da85f90bf6) (w 0x1a1423f8115159a 0x1dc03480cb189e 0xc3988009001a 0x1dc1d08005000f))) (q (q (w 0x24006801b0032 0x1e5c1df8028800b 0x1ebc00187a9189e 0x3400a8019000a) (w 0x1a1404f80ba800b 0x74005810d0132 0x1eec3eb872d0196 0x3403b80690f96)) (q (w 0x2403b80070012 0x444c44007801a 0xf400387af0006 0x3400a8019000a) (w 0x4c1fd8030800b 0x1f4c04540078092 0x19642fe8001001a 0x17b2005c5530dbe))))))) (q (q (q (w 0x4ac4cd871505a2 0x9043d28013085e 0x1f6400185cf0f92 0x343df80690016) (w 0x600280090002 0x171c63783bd000d 0x38416e82ac800f 0x18544b4888f0caa)) (q (w 0x4ac383820b1302 0x2e43cc816f002e 0x3400385c70f42 0x1ff402b40078012) (w 0x2c342a085f3052e 0x1f1427f8b0301b6 0x2621a80cb0b8e 0x8bc28c83fb08c1))) (q (w 0x195c15682970b72 0x36c38685fb0416 0xf0c59880170256 0x313c21a80090006) (w 0x342e380690196 0x140008019000e 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h16 h27 h28 h30 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h100 h106 h120 h122 h123
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2732746 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1182,Z2369,Z3447⟩,⟨Z293,(R u85 Z1493 85),(R (R Z2567 u52 52) u58 58),Z3703⟩,⟨Z707,(R u101 Z1889 101),(R u120 Z2838 120),Z3900⟩,⟨(R Z986 u91 91),(R u121 (R u106 Z2100 106) 121),(R u121 Z3144 121),Z4047⟩⟩,⟨⟨(R u1 Z39 1),(R u57 Z1245 57),(R Z2406 u15 15),Z3519⟩,⟨Z405,(R u32 Z1562 32),Z2626,Z3764⟩,⟨(R u79 Z774 79),(R u37 Z1913 37),(R u120 Z2900 120),Z3951⟩,⟨Z1030,Z2170,(R Z3210 u122 122),Z4130⟩⟩,⟨⟨(R u1 Z102 1),Z1325,(R u79 Z2427 79),Z3575⟩,⟨Z512,(R u36 Z1724 36),(R u120 Z2686 120),Z3820⟩,⟨Z883,(R u37 Z1970 37),(R u121 Z2939 121),Z4000⟩,⟨(R u85 Z1073 85),Z2255,Z3293,Z4148⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2482,Z3644⟩,⟨(R (R Z640 u5 5) u15 15),Z1808,(R Z2777 u56 56),Z3866⟩,⟨Z930,(R Z2035 u56 56),Z3098,Z4024⟩,⟨Z1128,Z2339,Z3327,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 Z1196 32),(R u106 Z2373 106),Z3458⟩,⟨(R u79 Z335 79),Z1536,(R Z2588 u122 122),Z3722⟩,⟨Z719,(R u101 Z1894 101),(R u120 Z2842 120),Z3909⟩,⟨Z1001,(R u106 Z2144 106),Z3166,Z4086⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1271 121),(R u79 Z2412 79),Z3545⟩,⟨(R u65 Z434 65),(R u79 Z1599 79),(R Z2641 u123 123),Z3780⟩,⟨(R u79 Z807 79),(R u101 Z1936 101),(R u120 Z2907 120),Z3955⟩,⟨Z1039,(R (R Z2195 u44 44) u59 59),(R (R Z3233 u59 59) u64 64),Z4134⟩⟩,⟨⟨(R u65 Z118 65),(R Z1336 u122 122),(R (R Z2456 u44 44) u64 64),Z3589⟩,⟨(R u12 Z521 12),(R u106 Z1755 106),(R u37 (R u21 Z2710 21) 37),Z3825⟩,⟨Z899,(R u101 Z1987 101),(R u121 Z2943 121),Z4004⟩,⟨(R u21 Z1079 21),(R u37 Z2278 37),(R u120 Z3301 120),Z4153⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R (R Z1445 u76 76) u91 91) u96 96),Z2486,Z3654⟩,⟨(R u79 Z648 79),(R Z1813 u100 100),(R u120 Z2793 120),Z3875⟩,⟨Z936,(R u120 Z2051 120),(R (R Z3102 u122 122) u123 123),Z4028⟩,⟨(R u21 Z1133 21),Z2349,Z3334,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z1218 120),Z2383,Z3501⟩,⟨(R u79 Z346 79),Z1546,(R Z2593 u122 122),Z3752⟩,⟨Z723,(R u101 (R Z1904 u69 69) 101),Z2858,Z3915⟩,⟨Z1017,(R u106 Z2154 106),(R (R Z3183 u30 30) u58 58),Z4098⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2416,Z3563⟩,⟨Z491,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R Z2646 u123 123),Z3786⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1940 101),(R u120 Z2911 120),Z3981⟩,⟨(R u85 Z1060 85),Z2214,Z3251,Z4139⟩⟩,⟨⟨(R u65 Z130 65),(R Z1340 u122 122),Z2464,Z3615⟩,⟨(R u79 Z551 79),Z1765,(R u101 (R u85 Z2736 85) 101),Z3854⟩,⟨Z920,(R u101 Z1997 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4011⟩,⟨(R u85 Z1103 85),(R u101 Z2304 101),(R Z3313 u96 96),Z4159⟩⟩,⟨⟨Z247,(R u85 Z1475 85),(R u121 Z2516 121),Z3661⟩,⟨(R Z669 u69 69),(R u36 Z1825 36),Z2798,Z3879⟩,⟨Z946,(R Z2059 u100 100),(R u57 Z3111 57),Z4033⟩,⟨(R u85 Z1156 85),Z2358,Z3341,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1229 u96 96),Z2390,Z3510⟩,⟨Z401,(R u32 (R u27 Z1554 27) 32),(R (R Z2616 u52 52) u59 59),Z3760⟩,⟨(R u79 Z759 79),(R u37 Z1908 37),(R u120 Z2891 120),Z3942⟩,⟨Z1023,(R (R u106 Z2166 106) u122 122),(R Z3205 u122 122),Z4125⟩⟩,⟨⟨Z88,Z1315,(R u79 Z2421 79),Z3569⟩,⟨(R u106 Z503 106),(R u101 (R u65 Z1698 65) 101),(R u120 Z2678 120),Z3792⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1959 37),(R u57 Z2926 57),Z3992⟩,⟨(R u85 Z1065 85),(R Z2221 u123 123),(R Z3262 u123 123),Z4143⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u27 Z1358 27),Z2471,Z3619⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R u36 Z1774 36),Z2753,Z3861⟩,⟨Z925,Z2011,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4015⟩,⟨(R u85 Z1108 85),Z2325,Z3321,Z4166⟩⟩,⟨⟨Z287,(R u85 Z1484 85),(R (R Z2562 u52 52) u58 58),Z3668⟩,⟨(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R u36 Z1842 36) u44 44) u52 52),Z2824,Z3883⟩,⟨Z968,(R u57 Z2083 57),(R u121 Z3132 121),Z4042⟩,⟨(R u85 Z1168 85),Z2365,Z3436,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1187 32),Z2370,Z3449⟩,⟨(R Z298 u69 69),Z1496,Z2577,Z3716⟩,⟨Z709,(R u101 Z1890 101),(R u120 Z2839 120),Z3901⟩,⟨(R Z988 u91 91),(R u121 Z2102 121),(R u121 Z3150 121),Z4048⟩⟩,⟨⟨(R u1 Z45 1),(R u57 (R u27 Z1248 27) 57),(R Z2408 u15 15),Z3521⟩,⟨Z406,(R u27 Z1566 27),Z2630,Z3775⟩,⟨(R u79 Z775 79),(R u101 Z1932 101),(R u120 Z2903 120),Z3952⟩,⟨Z1031,(R (R Z2191 u44 44) u59 59),Z3211,Z4131⟩⟩,⟨⟨(R u1 Z103 1),Z1326,(R u79 Z2428 79),Z3577⟩,⟨(R u27 (R u12 Z515 12) 27),(R u36 Z1725 36),Z2688,Z3821⟩,⟨Z894,(R u37 Z1972 37),(R u121 Z2940 121),Z4001⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u106 Z2261 106),(R u120 Z3295 120),Z4149⟩⟩,⟨⟨(R u12 Z158 12),Z1435,Z2483,Z3645⟩,⟨(R (R Z644 u5 5) u15 15),Z1809,(R u120 Z2790 120),Z3868⟩,⟨Z932,(R u120 Z2045 120),(R (R Z3099 u122 122) u123 123),Z4025⟩,⟨Z1129,Z2343,Z3328,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1199 32),(R u106 Z2374 106),Z3491⟩,⟨(R u79 Z343 79),Z1543,(R Z2589 u122 122),Z3724⟩,⟨Z720,(R u101 Z1895 101),Z2849,Z3910⟩,⟨(R (R Z1013 u28 28) u52 52),(R u106 Z2145 106),(R (R Z3179 u58 58) u64 64),Z4088⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1280 121),Z2413,Z3546⟩,⟨(R u65 Z437 65),(R (R Z1601 u91 91) u96 96),(R Z2642 u123 123),Z3782⟩,⟨(R u79 Z812 79),(R u101 Z1937 101),(R u120 Z2908 120),Z3956⟩,⟨Z1040,Z2201,(R (R Z3234 u59 59) u64 64),Z4135⟩⟩,⟨⟨(R u65 Z127 65),(R Z1337 u122 122),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3591⟩,⟨(R u27 (R u12 Z522 12) 27),(R u106 Z1756 106),(R u37 (R u21 Z2716 21) 37),Z3830⟩,⟨Z901,(R u101 Z1988 101),(R u121 Z2944 121),Z4006⟩,⟨(R u21 Z1080 21),(R u37 Z2284 37),Z3302,Z4156⟩⟩,⟨⟨Z173,Z1447,Z2487,Z3656⟩,⟨(R u79 Z656 79),(R Z1814 u100 100),(R u120 Z2794 120),Z3876⟩,⟨(R u27 Z941 27),Z2052,(R Z3104 u122 122),Z4029⟩,⟨(R u21 Z1140 21),(R Z2351 u42 42),Z3335,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 Z1221 120),Z2385,Z3505⟩,⟨(R Z349 u69 69),(R Z1547 u96 96),Z2594,Z3756⟩,⟨(R u79 Z752 79),Z1905,(R u120 Z2886 120),Z3916⟩,⟨Z1018,(R u106 Z2158 106),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4100⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R u79 Z2417 79),Z3564⟩,⟨(R u106 Z492 106),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u120 Z2674 120),Z3787⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1941 101),(R u57 Z2923 57),Z3982⟩,⟨(R u85 Z1061 85),(R Z2217 u123 123),(R Z3258 u123 123),Z4140⟩⟩,⟨⟨Z139,(R u27 Z1352 27),Z2465,Z3616⟩,⟨(R u79 Z556 79),(R u36 Z1770 36),(R u101 (R u85 Z2742 85) 101),Z3858⟩,⟨Z922,(R u101 Z1998 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4012⟩,⟨(R u85 Z1104 85),(R u101 Z2307 101),Z3317,Z4160⟩⟩,⟨⟨Z267,(R u85 Z1478 85),Z2537,Z3663⟩,⟨Z671,(R u36 Z1831 36),Z2804,Z3880⟩,⟨(R u27 Z954 27),Z2064,(R u57 Z3112 57),Z4037⟩,⟨(R u85 Z1157 85),Z2359,Z3432,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨Z35,Z1235,Z2394,Z3512⟩,⟨Z402,(R u32 Z1557 32),(R (R Z2618 u52 52) u59 59),Z3761⟩,⟨(R u79 Z762 79),(R u37 Z1909 37),(R u120 Z2894 120),Z3943⟩,⟨Z1024,(R (R u106 Z2167 106) u122 122),(R Z3206 u122 122),Z4126⟩⟩,⟨⟨(R u1 Z90 1),Z1316,(R u79 Z2424 79),Z3570⟩,⟨(R u106 Z504 106),(R u101 (R u65 Z1703 65) 101),(R u120 Z2680 120),Z3810⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1960 37),(R u57 Z2927 57),Z3997⟩,⟨(R u85 Z1066 85),(R Z2222 u123 123),(R Z3263 u123 123),Z4145⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2477,Z3620⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1782,Z2770,Z3862⟩,⟨Z926,(R u36 Z2016 36),Z3095,Z4016⟩,⟨(R u85 Z1109 85),Z2329,Z3322,Z4167⟩⟩,⟨⟨Z288,(R u85 Z1487 85),(R (R Z2563 u52 52) u58 58),Z3670⟩,⟨Z698,(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z2829 u56 56),Z3886⟩,⟨Z969,(R (R Z2086 u33 33) u42 42),(R u121 Z3137 121),Z4043⟩,⟨(R u85 Z1170 85),(R u106 Z2366 106),Z3437,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u32 Z1190 32),Z2371,Z3452⟩,⟨(R u79 Z331 79),Z1532,Z2583,Z3719⟩,⟨Z713,(R u101 Z1891 101),(R u120 Z2840 120),Z3905⟩,⟨Z989,(R u121 Z2106 121),Z3155,Z4049⟩⟩,⟨⟨(R Z61 u10 10),(R u57 (R u27 Z1251 27) 57),Z2409,Z3524⟩,⟨(R u1 Z417 1),(R u27 Z1571 27),Z2636,Z3776⟩,⟨(R u79 Z776 79),(R u101 Z1933 101),(R u120 Z2905 120),Z3953⟩,⟨Z1037,(R (R Z2193 u44 44) u59 59),Z3231,Z4132⟩⟩,⟨⟨(R u65 Z116 65),Z1328,Z2435,Z3578⟩,⟨(R u12 Z516 12),(R u36 Z1728 36),(R u120 Z2691 120),Z3823⟩,⟨Z896,(R u101 Z1985 101),(R u121 Z2941 121),Z4002⟩,⟨Z1076,(R (R Z2274 u76 76) u100 100),Z3296,Z4151⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R (R Z1441 u76 76) u91 91) u96 96),Z2484,Z3652⟩,⟨(R u79 Z645 79),Z1810,(R u120 Z2791 120),Z3873⟩,⟨Z933,Z2046,(R (R Z3100 u122 122) u123 123),Z4026⟩,⟨(R u21 Z1130 21),Z2344,Z3331,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1205 u56 56),Z2379,Z3495⟩,⟨(R u79 Z344 79),Z1544,(R Z2591 u122 122),Z3742⟩,⟨Z721,(R u101 Z1896 101),Z2850,Z3911⟩,⟨(R (R Z1014 u28 28) u52 52),(R u106 Z2148 106),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4090⟩⟩,⟨⟨(R u65 Z67 65),(R Z1282 u91 91),Z2414,Z3547⟩,⟨(R u65 Z440 65),(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R Z2644 u123 123),Z3783⟩,⟨Z818,(R u101 Z1938 101),(R u120 Z2909 120),Z3958⟩,⟨Z1041,Z2205,(R (R Z3236 u59 59) u64 64),Z4136⟩⟩,⟨⟨(R u65 Z128 65),(R Z1338 u122 122),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3613⟩,⟨(R u27 Z528 27),(R u106 Z1758 106),(R u37 (R u21 Z2719 21) 37),Z3833⟩,⟨Z903,(R u101 Z1995 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4007⟩,⟨(R u21 Z1083 21),(R u37 Z2287 37),(R u120 Z3304 120),Z4157⟩⟩,⟨⟨Z179,(R u21 Z1461 21),Z2488,Z3658⟩,⟨(R u79 Z657 79),(R u36 Z1819 36),(R u120 Z2795 120),Z3877⟩,⟨(R u27 Z944 27),(R u120 Z2053 120),Z3105,Z4031⟩,⟨(R u21 Z1142 21),(R Z2354 u42 42),Z3337,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 Z1224 120),Z2387,Z3508⟩,⟨Z353,(R Z1550 u96 96),Z2613,Z3758⟩,⟨(R u79 Z753 79),(R u37 Z1906 37),(R u120 Z2887 120),Z3917⟩,⟨Z1020,(R u106 Z2161 106),Z3187,Z4102⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1312 u10 10) u28 28) u58 58),(R u79 Z2418 79),Z3566⟩,⟨(R u106 Z495 106),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2675,Z3789⟩,⟨(R u21 (R u1 Z847 1) 21),Z1957,(R u57 Z2924 57),Z3983⟩,⟨(R u85 Z1062 85),(R Z2219 u123 123),(R Z3259 u123 123),Z4141⟩⟩,⟨⟨Z141,(R u27 Z1353 27),Z2467,Z3617⟩,⟨(R (R Z562 u76 76) u91 91),(R u36 Z1771 36),(R u101 (R u85 Z2745 85) 101),Z3859⟩,⟨Z923,(R u101 Z2000 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4013⟩,⟨(R u85 Z1106 85),(R u101 Z2310 101),Z3318,Z4161⟩⟩,⟨⟨Z284,(R u85 Z1481 85),Z2541,Z3665⟩,⟨(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2806,Z3881⟩,⟨(R u27 Z956 27),(R u57 Z2076 57),(R u57 Z3117 57),Z4040⟩,⟨(R u85 Z1166 85),(R u106 Z2361 106),Z3433,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 (R u27 Z1239 27) 57),Z2399,Z3515⟩,⟨Z403,(R u32 (R u27 Z1558 27) 32),(R (R Z2619 u52 52) u59 59),Z3762⟩,⟨(R u79 Z766 79),(R u37 Z1910 37),(R u120 Z2898 120),Z3944⟩,⟨Z1025,(R (R u106 Z2168 106) u122 122),(R Z3207 u122 122),Z4127⟩⟩,⟨⟨(R u1 Z91 1),Z1317,Z2425,Z3572⟩,⟨(R u106 Z505 106),(R u101 (R u65 Z1704 65) 101),Z2682,Z3816⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1961 37),(R u57 Z2928 57),Z3998⟩,⟨(R u85 Z1068 85),(R u106 Z2250 106),Z3291,Z4146⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R u27 Z1364 27) u28 28) u59 59),Z2478,Z3632⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),Z1785,Z2771,Z3863⟩,⟨Z927,(R u36 Z2022 36),Z3096,Z4017⟩,⟨(R u85 Z1111 85),Z2332,Z3323,(R u85 Z1111 85)⟩⟩,⟨⟨Z289,(R u85 Z1488 85),(R (R Z2565 u52 52) u58 58),Z3689⟩,⟨Z705,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2830 u56 56),Z3896⟩,⟨Z972,(R u121 (R u106 Z2093 106) 121),(R u121 Z3138 121),Z4044⟩,⟨(R u85 Z1171 85),(R u106 Z2367 106),Z3439,(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1193 32),(R u106 Z2372 106),Z3456⟩,⟨(R u79 Z334 79),Z1533,Z2586,Z3721⟩,⟨Z718,(R u101 Z1892 101),(R u120 Z2841 120),Z3908⟩,⟨Z990,(R u121 Z2109 121),Z3158,Z4084⟩⟩,⟨⟨(R u65 Z62 65),(R u121 Z1268 121),Z2411,Z3525⟩,⟨(R u1 Z421 1),(R u79 Z1595 79),Z2639,Z3778⟩,⟨(R u79 Z805 79),(R u101 Z1934 101),(R u120 Z2906 120),Z3954⟩,⟨Z1038,(R (R Z2194 u44 44) u59 59),(R (R Z3232 u59 59) u64 64),Z4133⟩⟩,⟨⟨(R u65 Z117 65),Z1331,Z2437,Z3579⟩,⟨(R u27 (R u12 Z520 12) 27),(R (R Z1737 u33 33) u42 42),Z2700,Z3824⟩,⟨Z898,(R u101 Z1986 101),(R u121 Z2942 121),Z4003⟩,⟨(R u21 Z1077 21),Z2276,(R u120 Z3298 120),Z4152⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1443 u76 76) u91 91) u96 96),Z2485,Z3653⟩,⟨(R u79 Z647 79),Z1811,(R u120 Z2792 120),Z3874⟩,⟨Z934,(R u120 Z2047 120),(R (R Z3101 u122 122) u123 123),Z4027⟩,⟨(R u21 Z1131 21),Z2345,Z3333,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 Z1215 120),Z2382,Z3496⟩,⟨Z345,Z1545,(R Z2592 u122 122),Z3746⟩,⟨Z722,(R u101 Z1898 101),Z2852,Z3913⟩,⟨(R (R Z1015 u28 28) u52 52),(R u106 Z2152 106),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4093⟩⟩,⟨⟨(R u65 Z68 65),Z1288,(R u79 Z2415 79),Z3551⟩,⟨Z455,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2645 u123 123),Z3784⟩,⟨Z830,(R u101 Z1939 101),(R u120 Z2910 120),Z3960⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2211,Z3241,Z4138⟩⟩,⟨⟨(R u65 Z129 65),(R Z1339 u122 122),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3614⟩,⟨(R u27 Z532 27),(R Z1761 u100 100),(R u37 (R u21 Z2720 21) 37),Z3835⟩,⟨Z904,(R u101 Z1996 101),Z3052,Z4008⟩,⟨(R u21 Z1086 21),(R u37 Z2291 37),(R u120 Z3307 120),Z4158⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z1470 u30 30),(R u57 Z2490 57),Z3660⟩,⟨(R u79 Z660 79),(R u36 Z1822 36),Z2797,Z3878⟩,⟨(R u27 Z945 27),(R u120 Z2057 120),(R u57 Z3106 57),Z4032⟩,⟨(R u21 Z1144 21),(R u106 Z2356 106),Z3339,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z1227 120),Z2388,Z3509⟩,⟨Z400,Z1553,(R (R Z2615 u52 52) u59 59),Z3759⟩,⟨(R u79 Z756 79),(R u37 Z1907 37),(R u120 Z2890 120),Z3941⟩,⟨Z1022,(R (R u106 Z2164 106) u122 122),Z3192,Z4124⟩⟩,⟨⟨Z87,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z2420,Z3568⟩,⟨Z502,(R u101 (R u65 Z1692 65) 101),Z2677,Z3791⟩,⟨(R u21 (R u1 Z849 1) 21),Z1958,(R u57 Z2925 57),Z3984⟩,⟨(R u85 Z1064 85),(R Z2220 u123 123),(R Z3260 u123 123),Z4142⟩⟩,⟨⟨(R u12 Z149 12),(R u27 Z1355 27),Z2469,Z3618⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R u36 Z1773 36),(R u101 (R u85 Z2746 85) 101),Z3860⟩,⟨Z924,Z2009,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4014⟩,⟨(R u85 Z1107 85),(R u101 Z2316 101),Z3319,Z4165⟩⟩,⟨⟨Z286,(R u85 Z1482 85),Z2551,Z3666⟩,⟨(R (R Z695 u16 16) u30 30),(R (R u36 Z1840 36) u44 44),Z2823,Z3882⟩,⟨Z959,(R u57 Z2080 57),(R u57 Z3118 57),Z4041⟩,⟨(R u85 Z1167 85),(R u106 Z2362 106),Z3434,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1242 57),(R Z2404 u15 15),Z3517⟩,⟨Z404,(R u32 (R u27 Z1560 27) 32),Z2623,Z3763⟩,⟨(R u79 Z772 79),(R u37 Z1911 37),(R u120 Z2899 120),Z3948⟩,⟨Z1026,(R (R u106 Z2169 106) u122 122),(R Z3209 u122 122),Z4128⟩⟩,⟨⟨(R u1 Z92 1),Z1319,(R u79 Z2426 79),Z3574⟩,⟨(R Z506 u76 76),Z1712,(R u120 Z2684 120),Z3817⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1969 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3999⟩,⟨(R u85 Z1069 85),(R u106 Z2252 106),(R u120 Z3292 120),Z4147⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R u27 Z1365 27) u28 28) u59 59),Z2481,Z3635⟩,⟨Z618,(R Z1791 u33 33),(R Z2776 u56 56),Z3864⟩,⟨Z929,(R u36 Z2029 36),Z3097,Z4021⟩,⟨(R u85 Z1112 85),Z2333,Z3325,(R u85 Z1112 85)⟩⟩,⟨⟨Z290,(R u85 Z1490 85),(R Z2566 u58 58),Z3701⟩,⟨Z706,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2837 120),Z3899⟩,⟨(R Z983 u91 91),(R u121 (R u106 Z2096 106) 121),(R u121 Z3143 121),Z4045⟩,⟨Z1180,(R u106 Z2368 106),Z3445,Z1180⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
