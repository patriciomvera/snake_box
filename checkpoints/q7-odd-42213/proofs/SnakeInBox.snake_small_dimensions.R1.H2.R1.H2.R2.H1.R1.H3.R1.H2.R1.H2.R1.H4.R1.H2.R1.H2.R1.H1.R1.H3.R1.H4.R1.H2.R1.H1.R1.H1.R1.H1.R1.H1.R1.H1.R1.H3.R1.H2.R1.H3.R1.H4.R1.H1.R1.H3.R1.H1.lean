import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s2632563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136351522422836) (lf 57349) (lf 57349)) (lf 127005338427527) (lf 7315628109) (lf 9445818463007429755056)) (node (lf 84122371432583) (lf 7449600047) (lf 14161584277) (lf 17249050865)) (node (lf 12147957909) (lf 34638307680279) (lf 123710025179345) (lf 3178821)) (node (lf 12617728148) (lf 860289795624386718) (lf 1925347) (lf 117657945423896))) (node (node (node (lf 873787397950718084) (lf 16107724912) (lf 873787397950718084) (lf 873787397950718084)) (lf 15637749927) (lf 14966989007) (lf 1859763)) (node (lf 1171471) (lf 62125695672337) (lf 135804250415255) (lf 3211535)) (node (lf 118207768879251) (lf 1482905) (lf 55531981545509) (lf 3162451)) (node (lf 158336117121040) (lf 1459221259950268420) (lf 132507057823917) (lf 15302115428))) (node (node (node (lf 7231862348606289805445) (lf 126459138850916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433763) (lf 5436448785) (lf 1024123)) (node (lf 2951695242168969035784) (lf 16174686377) (lf 1117015867454570648) (lf 3195173)) (node (lf 18143619768341) (lf 12685107355) (lf 1892455) (lf 3309933)) (node (lf 55528088969221) (lf 127007486173319) (lf 7449927759) (lf 15033172003))) (node (node (lf 13356032135) (lf 15906250925) (lf 1080978823360118928) (lf 68726725247036)) (node (lf 12013707411) (lf 6863008549520194945170) (lf 123710025195735) (lf 3178801)) (node (lf 10671579283) (lf 16980091053) (lf 9076870067985174806694) (lf 13087408144)) (node (lf 30239724216359) (lf 1695949) (lf 62129789599792) (lf 117659019165736)))) (node (node (node (node (lf 286727) (lf 123157516910646) (lf 286727) (lf 286727)) (lf 1384489) (lf 15906480325) (lf 811091)) (node (lf 684626317392527492) (lf 11879702671) (lf 118761350267028) (lf 17249018081)) (node (lf 1237015) (lf 30239925518358) (lf 123709958062288) (lf 3162439)) (node (lf 122606218076311) (lf 1548465) (lf 62129722662989) (lf 15771828248))) (node (node (node (lf 4630585349) (lf 125358687682646) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 16040714439) (lf 16712130775)) (node (lf 113809185431687) (lf 11879702697) (lf 9076798002144061571222) (lf 3293461)) (node (lf 118207768879239) (lf 2039977) (lf 55531914428452) (lf 3178845)) (node (lf 417827) (lf 1026932878448541828) (lf 139104127590573) (lf 16644292728))) (node (node (node (lf 4764803079) (lf 138553766936676) (lf 4764803079) (lf 4764803079)) (lf 1925307) (lf 7583965201) (lf 1007675)) (node (lf 936845489248256140) (lf 3691421747) (lf 6241869851) (lf 3162407)) (node (lf 17593863946260) (lf 9224227824150620029082) (lf 61029808136231) (lf 3285391)) (node (lf 88255274414894044026257412) (lf 5436399685) (lf 132507192058031) (lf 15435874339))) (node (node (lf 1140924423) (lf 12684992653) (lf 6107619411) (lf 1153060609606910140)) (node (lf 29138736029715) (lf 29140480991253) (lf 123710025097375) (lf 3309873)) (node (lf 14698111123) (lf 16980091053) (lf 136905372803303) (lf 126453501706256)) (node (lf 56627600613383) (lf 1695939) (lf 141303419363561) (lf 15771959336)))) (node (node (node (node (lf 1204357) (lf 131953610063926) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 1695823) (lf 2056439)) (node (lf 1155085) (lf 16040452263) (lf 47834326425623) (lf 3187075)) (node (lf 47830433718279) (lf 1499317) (lf 140752589619408) (lf 3342663)) (node (lf 855771350710796430) (lf 1614019) (lf 62129722466349) (lf 1294371))) (node (node (node (lf 9463472261) (lf 136353804124246) (lf 9463472261) (lf 9463472261)) (lf 385059) (lf 16040714383) (lf 1117028512710705334)) (node (lf 113810124955783) (lf 132503030849681) (lf 15101272279) (lf 3244315)) (node (lf 118209782145171) (lf 4228358203) (lf 130307766132901) (lf 3342685)) (node (lf 1466531) (lf 6912925767) (lf 9298240007368015970476) (lf 12080021539))) (node (node (node (lf 9597689991) (lf 138553901154406) (lf 9597689991) (lf 9597689991)) (lf 4094042157) (lf 123709085573265) (lf 1135045110511911098)) (node (lf 1543675923) (lf 3691405331) (lf 16846119067) (lf 3309863)) (node (lf 10268893333) (lf 1423171021246464044) (lf 60480052314150) (lf 3187075)) (node (lf 125906229502117) (lf 43985163288584) (lf 1076488969238724782) (lf 16107044899))) (node (node (lf 1140924421) (lf 1433647) (lf 1761491) (lf 999534)) (node (lf 10268876947) (lf 29140413874196) (lf 1008928926708908190) (lf 3244349)) (node (lf 120409073901723) (lf 1432179320012849198) (lf 132506789388457) (lf 138548129792016)) (node (lf 88859811084653856798556166) (lf 1925339) (lf 132507057660081) (lf 100067638165556)))) (node (node (node (node (lf 1335431) (lf 15033983072) (lf 1335431) (lf 1335431)) (lf 26391030824968) (lf 5302181903) (lf 2056419)) (node (lf 11610988677) (lf 1450033) (lf 5839044630) (lf 3260675)) (node (lf 10256632912558071889926) (lf 2039991) (lf 15504023779) (lf 3260747)) (node (lf 999903581552427150) (lf 1613893) (lf 13429788193594314162220) (lf 12215107638))) (node (node (node (lf 13221601413) (lf 15772418144) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 7583965263) (lf 17249018089)) (node (lf 26940249612297) (lf 11879686289) (lf 123709622509721) (lf 3277089)) (node (lf 118209782145159) (lf 4228341811) (lf 1062977070778040484) (lf 3228003)) (node (lf 24741763391493) (lf 56630687883271) (lf 62129856897103) (lf 1597475))) (node (node (node (lf 11208351879) (lf 136355548954736) (lf 11208351879) (lf 11208351879)) (lf 7315234853) (lf 132505178579089) (lf 68726792364093)) (node (lf 5570224147) (lf 12148170899) (lf 1567305453124927564) (lf 3244331)) (node (lf 14563877001) (lf 16980091067) (lf 9076870068535266394278) (lf 10939924496)) (node (lf 8412526040113757855906) (lf 647245) (lf 62129856716849) (lf 16912769148))) (node (node (lf 22541666230281) (lf 4228243495) (lf 14430134419) (lf 141304224751857)) (node (lf 12147925139) (lf 12685058197) (lf 6510313552) (lf 3277119)) (node (lf 12684845197) (lf 12819292319) (lf 1117024664621465768) (lf 92369177608216)) (node (lf 127005875314855) (lf 6241787981) (lf 9445818464107210014896) (lf 125356405981236))))) (node (node (node (node (node (lf 155653) (lf 138550545711156) (lf 155653) (lf 155653)) (lf 127005875298439) (lf 14027432133) (lf 1007715)) (node (lf 92918464454791) (lf 4058562945784431820814) (lf 14564237461) (lf 17249050849)) (node (lf 1220741) (lf 34638307581975) (lf 141302345490649) (lf 3227973)) (node (lf 12617728140) (lf 1564861) (lf 2056427) (lf 123155503644696))) (node (node (node (lf 1089541) (lf 16644595832) (lf 1089541) (lf 1089541)) (lf 11342749833) (lf 16040730831) (lf 1728691)) (node (lf 1216014783430647814) (lf 62125695639569) (lf 135804653068487) (lf 3178773)) (node (lf 87421443301511) (lf 2039989) (lf 59930162274341) (lf 3227987)) (node (lf 1335331) (lf 15369609413) (lf 139104396091597) (lf 15436333158))) (node (node (node (lf 1105927) (lf 15772450916) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 62128917192781) (lf 8389615707)) (node (lf 97316511015053) (lf 132503030800529) (lf 1794139) (lf 3227941)) (node (lf 13745439023113) (lf 16845873339) (lf 61029808365639) (lf 3342701)) (node (lf 55528894341157) (lf 127008023044231) (lf 7449927727) (lf 15033720928))) (node (node (lf 7305658333200028598407) (lf 12684992677) (lf 1080987069898670224) (lf 141304224768237)) (node (lf 12013756563) (lf 1482805) (lf 123710025195679) (lf 3211569)) (node (lf 12550660251) (lf 2072765) (lf 132506789404901) (lf 117657408552976)) (node (lf 56628003282983) (lf 1679555) (lf 62129655382064) (lf 123156577386536)))) (node (node (node (node (lf 286739) (lf 125356540198966) (lf 286739) (lf 286739)) (lf 26940786663461) (lf 13758931085) (lf 811059)) (node (lf 756688309476966532) (lf 16040468655) (lf 14094467220) (lf 17248952545)) (node (lf 30238247673875) (lf 34088551759894) (lf 140752589668568) (lf 3211591)) (node (lf 105014032031887) (lf 2105533) (lf 62129722662957) (lf 131951596797976))) (node (node (node (lf 2483200005) (lf 126458199326806) (lf 2483200005) (lf 2483200005)) (lf 385069) (lf 13893165199) (lf 16577781975)) (node (lf 96217938927759) (lf 132503030849705) (lf 9076770979996205891734) (lf 3211543)) (node (lf 118209782161559) (lf 2039961) (lf 486444291670442020) (lf 3244381)) (node (lf 811043) (lf 1630279) (lf 130307497500845) (lf 16912728188))) (node (node (node (lf 2617434119) (lf 15772467302) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 62128917192721) (lf 16980599003)) (node (lf 936845489248256136) (lf 3959857203) (lf 549489738181656602) (lf 3211559)) (node (lf 13745371906056) (lf 1548349) (lf 60480052543558) (lf 3309935)) (node (lf 125905692598437) (lf 5436399625) (lf 132507191861423) (lf 15436374118))) (node (node (lf 22541666164743) (lf 15906349229) (lf 5839151123) (lf 140754468946108)) (node (lf 29138736029701) (lf 33538661720085) (lf 122610245099679) (lf 3326257)) (node (lf 14698373275) (lf 1564735) (lf 132506789404841) (lf 15771762704)) (node (lf 56628540203047) (lf 1794255) (lf 141303419347177) (lf 131952670539816)))) (node (node (node (node (lf 1335429) (lf 136351656640566) (lf 1335429) (lf 1335429)) (lf 26391030841380) (lf 5436465223) (lf 2023651)) (node (lf 9731940485) (lf 16040583343) (lf 5839142982) (lf 3195139)) (node (lf 47832447000599) (lf 12282405033) (lf 1859683) (lf 3162443)) (node (lf 999886538786652302) (lf 1630403) (lf 68726792429645) (lf 1335454))) (node (node (node (lf 10000343173) (lf 138552827412566) (lf 10000343173) (lf 10000343173)) (lf 483375) (lf 8781650092566125265038) (lf 2039929)) (node (lf 113811198828687) (lf 11879686313) (lf 16711885015) (lf 3178785)) (node (lf 100615985488007) (lf 4094124083) (lf 128108474179749) (lf 3318163)) (node (lf 1859747) (lf 5839052807) (lf 9298226494919463764140) (lf 12080930868))) (node (node (node (lf 10134560903) (lf 16108052592) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 132505178595473) (lf 2072701)) (node (lf 1812111379) (lf 92484965266054652776169490) (lf 1126021967331868826) (lf 3326247)) (node (lf 14563877015) (lf 1423205656064114732) (lf 128108608413863) (lf 3219847)) (node (lf 125905692565637) (lf 4698177544) (lf 1974385) (lf 16107462768))) (node (node (lf 22541666164741) (lf 3288719399) (lf 1794259) (lf 8188182590)) (node (lf 10268876947) (lf 32988905898004) (lf 1004422578034032798) (lf 3309885)) (node (lf 981886983952621714) (lf 12819325111) (lf 136905372803241) (lf 10604445720)) (node (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 141303419314385) (lf 13087703092)))) (node (node (node (node (lf 1597575) (lf 15302418532) (lf 1597575) (lf 1597575)) (lf 11342766245) (lf 7449731087) (lf 2056403)) (node (lf 13758472325) (lf 26941189333009) (lf 122610110881991) (lf 3293443)) (node (lf 10256777027746147745798) (lf 12282306713) (lf 8634112179769926238370) (lf 3293515)) (node (lf 8191210140077751713934) (lf 6778626117) (lf 13429788191944442740780) (lf 1597598))) (node (node (node (lf 11074183301) (lf 131956428636256) (lf 11074183301) (lf 11074183301)) (lf 1417379) (lf 62128917192783) (lf 16712016089)) (node (lf 44533509529617) (lf 16174686381) (lf 16711950553) (lf 3293473)) (node (lf 6715326495144419672198) (lf 8254906427) (lf 1044961022799544484) (lf 3309923)) (node (lf 55528357437477) (lf 12027736550504854511622) (lf 62129856897071) (lf 1597603))) (node (node (node (lf 13355835527) (lf 138554572243056) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 132506252353681) (lf 68727664902236)) (node (lf 3025491222364862709779) (lf 12550856883) (lf 1567320846489067610) (lf 3260715)) (node (lf 972861642219094152) (lf 1548469) (lf 8781695141208057757862) (lf 92368640737296)) (node (lf 8412490009117514285188) (lf 745549) (lf 62129722499121) (lf 98967321215016))) (node (node (lf 1677860873) (lf 3154436111) (lf 14698569875) (lf 141304224751841)) (node (lf 10268876933) (lf 12148056213) (lf 6510313504) (lf 3309887)) (node (lf 12684796045) (lf 12819226783) (lf 1117024664621449384) (lf 98966247473176)) (node (lf 127004935774343) (lf 7315529805) (lf 8892402629997261095088) (lf 126455917625396))))) (node (node (node (node (node (lf 286725) (lf 13087719478) (lf 286725) (lf 286725)) (lf 6715398561535624495238) (lf 15906513101) (lf 1007699)) (node (lf 84122371432581) (lf 11879702695) (lf 14497235140) (lf 141303956250849)) (node (lf 1482901) (lf 34088551858214) (lf 141302345441489) (lf 3293509)) (node (lf 12617678988) (lf 1564849) (lf 1941613) (lf 125354526933016))) (node (node (node (lf 1409359877) (lf 16913031292) (lf 1409359877) (lf 1409359877)) (lf 15637815465) (lf 14027448463) (lf 1126035161941164210)) (node (lf 87420906365063) (lf 11215841098488869093392) (lf 9076798002144061571270) (lf 3227925)) (node (lf 100615985504407) (lf 16711590057) (lf 59380406698052) (lf 3277139)) (node (lf 303139) (lf 13758931077) (lf 139104396091565) (lf 1925278))) (node (node (node (lf 1543577607) (lf 131956697071716) (lf 1543577607) (lf 1543577607)) (lf 1925295) (lf 7584096337) (lf 8389615675)) (node (lf 792713258540826760) (lf 16174686353) (lf 6241869907) (lf 3309861)) (node (lf 18143619768329) (lf 12550824091) (lf 61029808365607) (lf 3211631)) (node (lf 55528894275589) (lf 963883583311200390) (lf 13503521126143398363182) (lf 15301640227))) (node (node (lf 1122313) (lf 11611185293) (lf 1080987069898653840) (lf 139105067180221)) (node (lf 7748434236364146507923) (lf 33538661834789) (lf 123710025162959) (lf 3244337)) (node (lf 14698143899) (lf 139100905971885) (lf 136904835916005) (lf 123154966773776)) (node (lf 30239321546759) (lf 1794253) (lf 141303419363565) (lf 125355600674856)))) (node (node (node (node (lf 1161947396767268868) (lf 126456051843126) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 22542605918217) (lf 15906480269) (lf 679987)) (node (lf 756688309946753158) (lf 12819226791) (lf 14497120404) (lf 1157563659344281824)) (node (lf 47830433718291) (lf 12282388647) (lf 140752589668560) (lf 3227975)) (node (lf 122606218076303) (lf 2105521) (lf 68727060930637) (lf 136349643374616))) (node (node (node (lf 4630683653) (lf 15772336214) (lf 4630683653) (lf 4630683653)) (lf 368675) (lf 16040845519) (lf 16577781943)) (node (lf 113810124972175) (lf 11879702673) (lf 9076798002144061472918) (lf 3277079)) (node (lf 100615985488019) (lf 1116992775226982552) (lf 59380406452260) (lf 3277149)) (node (lf 1351843) (lf 5839118407) (lf 139104127393965) (lf 11274616867))) (node (node (node (lf 4764917767) (lf 131956831289446) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 101553901350691461298487312) (lf 16980598971)) (node (lf 936845489248239752) (lf 3557187603) (lf 16846151899) (lf 3227943)) (node (lf 17593863946248) (lf 68723570860085) (lf 60480052543526) (lf 3342703)) (node (lf 125906229469349) (lf 5436383241) (lf 131407143362735) (lf 1925155))) (node (node (lf 1677795335) (lf 15906218125) (lf 6107586579) (lf 139105000063164)) (node (lf 1243006692703223812) (lf 32988906012708) (lf 122609976598687) (lf 3309875)) (node (lf 102815008776339) (lf 4228341815) (lf 136904835915945) (lf 131951059927056)) (node (lf 56628540137479) (lf 1925327) (lf 132507057856721) (lf 136350717116456)))) (node (node (node (node (lf 1597573) (lf 138550679928886) (lf 1597573) (lf 1597573)) (lf 22542538801160) (lf 7449747535) (lf 2023635)) (node (lf 11611021453) (lf 16040452239) (lf 5839142934) (lf 3227907)) (node (lf 47832446984211) (lf 1499305) (lf 6913040483) (lf 3195211)) (node (lf 999903581552459926) (lf 1728707) (lf 68726792429613) (lf 11275583528))) (node (node (node (lf 13221568645) (lf 125359358771296) (lf 13221568645) (lf 13221568645)) (lf 483363) (lf 1712209) (lf 16712130793)) (node (lf 927837190414786694) (lf 97318390276241) (lf 14564384921) (lf 3211553)) (node (lf 118208171532423) (lf 4094124059) (lf 130307497435301) (lf 3162467)) (node (lf 1351717) (lf 6912794631) (lf 1957999) (lf 12214255651))) (node (node (node (lf 11208302727) (lf 16644923512) (lf 11208302727) (lf 11208302727)) (lf 4094009381) (lf 132506252353741) (lf 68727732019293)) (node (lf 5570207763) (lf 12282405043) (lf 68725987057755) (lf 3162411)) (node (lf 10268876937) (lf 1548475) (lf 131407143297191) (lf 83572547584016)) (node (lf 125906229436549) (lf 5369282568) (lf 62129856946257) (lf 16644333688))) (node (node (lf 1677795333) (lf 4228259887) (lf 1728659) (lf 999486)) (node (lf 12147925139) (lf 12148170901) (lf 1843297) (lf 3162431)) (node (lf 10403094669) (lf 12819325087) (lf 1080992019110461608) (lf 10200834072)) (node (lf 96218610196615) (lf 1679437) (lf 132506789224625) (lf 117659824472116)))) (node (node (node (node (lf 1335443) (lf 15436636262) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 495439944778039310) (lf 2056371)) (node (lf 13758734477) (lf 62125695688745) (lf 122610110881943) (lf 3326211)) (node (lf 10256777044238822162438) (lf 16711606441) (lf 1876069) (lf 3342667)) (node (lf 53328528744465) (lf 5167947781) (lf 139104396091621) (lf 14362591318))) (node (node (node (lf 13221666949) (lf 136354475212896) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 6510223437) (lf 1153058410315186392)) (node (lf 2951695233922430500872) (lf 132503030833297) (lf 15101272217) (lf 3326241)) (node (lf 7896026202252887867526) (lf 4501284810151336230938) (lf 1062975421309026468) (lf 3342691)) (node (lf 29139809902597) (lf 127008023109831) (lf 7584211023) (lf 14362001443))) (node (node (node (lf 11208417415) (lf 138555109113976) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 1080987069898670284) (lf 68727664902204)) (node (lf 10134659219) (lf 12282388627) (lf 1567320846287716428) (lf 3309867)) (node (lf 1269787) (lf 16980091061) (lf 9076843046387410583718) (lf 98965710602256)) (node (lf 8412526037914533249156) (lf 745551) (lf 62129789829200) (lf 100066832859176))) (node (node (lf 2751602697) (lf 7449468967) (lf 14564352197) (lf 17249050873)) (node (lf 1253525) (lf 846776247694688404) (lf 6510215200) (lf 3326271)) (node (lf 103364428988556) (lf 105015911309471) (lf 1941739) (lf 100065759117336)) (node (lf 100617059360903) (lf 6241755205) (lf 9445818464107209818288) (lf 15772057652))))) (node (node (node (node (node (lf 155655) (lf 117659958689846) (lf 155655) (lf 155655)) (lf 8486285992611741450374) (lf 14027432077) (lf 1007667)) (node (lf 92918464454789) (lf 12819243183) (lf 14497235092) (lf 17249018097)) (node (lf 12147925125) (lf 34088551858198) (lf 1153045214564909264) (lf 3342661)) (node (lf 87421577519247) (lf 2105535) (lf 68727060930661) (lf 126454038577176))) (node (node (node (lf 2483101701) (lf 123159664394326) (lf 2483101701) (lf 2483101701)) (lf 15637749897) (lf 14966972615) (lf 16712130791)) (node (lf 96216999387271) (lf 11216124826914795126800) (lf 8191327264458147414166) (lf 3277077)) (node (lf 118208171548823) (lf 1384601) (lf 59380406698020) (lf 3342675)) (node (lf 319523) (lf 15369543813) (lf 139104127590605) (lf 16107421808))) (node (node (node (lf 2617319431) (lf 136354743648356) (lf 2617319431) (lf 2617319431)) (lf 1532067) (lf 6510223377) (lf 1007707)) (node (lf 936828446616682632) (lf 1466419) (lf 8255152219) (lf 3326245)) (node (lf 18143619751945) (lf 16845856923) (lf 56631493189671) (lf 3244399)) (node (lf 88255274378863047984037892) (lf 1035941177349128326) (lf 132507192058063) (lf 15302156388))) (node (node (lf 13745036271623) (lf 15906218149) (lf 1728595) (lf 140754468946156)) (node (lf 1220629) (lf 33538661834773) (lf 123710025162911) (lf 3260721)) (node (lf 12550627475) (lf 16980091061) (lf 128108608659625) (lf 125353990062096)) (node (lf 56628540153895) (lf 1925325) (lf 132507192107217) (lf 126455112319016)))) (node (node (node (node (lf 1106053) (lf 15772074038) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 1062963875027648652) (lf 67076786634802)) (node (lf 756688309946753156) (lf 11745419407) (lf 1761367) (lf 3162371)) (node (lf 30238247673863) (lf 9076653868811560468630) (lf 1153045214564909264) (lf 3293511)) (node (lf 122608365592731) (lf 140750240579760) (lf 68727060930605) (lf 138548666662936))) (node (node (node (lf 4630814725) (lf 131955757547606) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 14966972559) (lf 16577650871)) (node (lf 96217938911367) (lf 16174686383) (lf 9076798001593970114710) (lf 3326231)) (node (lf 118208171532435) (lf 1531963) (lf 130307766132933) (lf 3293533)) (node (lf 1368227) (lf 6912860231) (lf 8855504637150434525356) (lf 11275624488))) (node (node (node (lf 4765048839) (lf 136354877866086) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 132506252353743) (lf 16846119099)) (node (lf 1204243) (lf 3959873587) (lf 14967070875) (lf 3260711)) (node (lf 17593863929864) (lf 68723570810925) (lf 56631426072614) (lf 3252619)) (node (lf 125905424130181) (lf 5369282628) (lf 1080995317913600174) (lf 1925283))) (node (node (lf 2751537159) (lf 8707709976289488437388) (lf 1522266157846519826) (lf 140754468831420)) (node (lf 1243022085866012676) (lf 32988906012692) (lf 1008928926708973774) (lf 3178813)) (node (lf 120407194820755) (lf 4228309039) (lf 136905372803301) (lf 136349106503696)) (node (lf 88858040197222780681601030) (lf 1794243) (lf 132507057856689) (lf 138549740404776)))) (node (node (node (node (lf 1204359) (lf 14362894422) (lf 1204359) (lf 1204359)) (lf 26391030841352) (lf 7449731143) (lf 2023603)) (node (lf 13758505101) (lf 8781505959783715618958) (lf 47834259308566) (lf 3252619)) (node (lf 47832446984199) (lf 1499289) (lf 1594330349893869602) (lf 3244363)) (node (lf 999903581552459918) (lf 1859779) (lf 13429734148748914294828) (lf 12080889908))) (node (node (node (lf 11074117765) (lf 126458870415456) (lf 11074117765) (lf 11074117765)) (lf 1342104577880981538) (lf 6510223439) (lf 16712130777)) (node (lf 1187857) (lf 132503030833321) (lf 136904298930391) (lf 3244321)) (node (lf 118209782210711) (lf 8254890043) (lf 1062977070778040516) (lf 3195235)) (node (lf 29140078370853) (lf 56630687948871) (lf 7584211047) (lf 12215148598))) (node (node (node (lf 13355786375) (lf 16913358972) (lf 13355786375) (lf 13355786375)) (lf 3020201997) (lf 123709085556881) (lf 68727731888189)) (node (lf 3422740499) (lf 12550840499) (lf 68725987057741) (lf 3195179)) (node (lf 14563877013) (lf 16980091067) (lf 9076870068535266394310) (lf 10604380176)) (node (lf 6641602578041397330052) (lf 5369266184) (lf 62129856946225) (lf 16912449571))) (node (node (lf 2751537157) (lf 7449485359) (lf 14698602707) (lf 901182)) (node (lf 1220755) (lf 12685058213) (lf 53332555735073) (lf 3211583)) (node (lf 12684845205) (lf 12819292335) (lf 1117020816129425576) (lf 10939990040)) (node (lf 127005338443943) (lf 5436448837) (lf 9445818464107210014928) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 1925315) (lf 1597587) (lf 1597587)) (lf 128104984289447) (lf 14027448519) (lf 1859795)) (node (lf 918828891648401540) (lf 62125695672361) (lf 119311441649815) (lf 3350935)) (node (lf 87421443301523) (lf 1482921) (lf 59930162520101) (lf 3178833)) (node (lf 158331889188880) (lf 6778560517) (lf 132507057823949) (lf 15033679968))) (node (node (node (lf 13221798021) (lf 138553498501216) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 7583965261) (lf 2056315)) (node (lf 2951695242168969052168) (lf 11879653521) (lf 16711884953) (lf 3178789)) (node (lf 1253401) (lf 12819341499) (lf 1062977070777794724) (lf 3178861)) (node (lf 55528894308389) (lf 118211393151111) (lf 7584210991) (lf 14362632278))) (node (node (lf 13355901063) (lf 12685025453) (lf 1008921229322190992) (lf 68727664771132)) (node (lf 10403094675) (lf 12550824083) (lf 1567320846489067596) (lf 3326251)) (node (lf 155035032051730) (lf 1548461) (lf 9076870068535266164902) (lf 100065222246416)) (node (lf 1368103) (lf 181425459019852) (lf 62129789829168) (lf 13087604776))) (node (node (lf 2751668233) (lf 4228243471) (lf 14564352149) (lf 141304224686305)) (node (lf 10268876933) (lf 1499191) (lf 53332488618016) (lf 3350935)) (node (lf 10335977612) (lf 105015642808479) (lf 1958123) (lf 13087473688)) (node (lf 127005875364007) (lf 7315497029) (lf 9445818464106941382832) (lf 131953475846196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19d242fc3b10925 0x9940be48618c82 0x181433a486384c6 0x219e205809e90cb) (w 0x13ea434c3b10931 0x784182486b89ae 0x1b640e3823706de 0x1a5434886970d7e)) (q (w 0x1562436c00d0d1e 0x19ca437c6170c42 0xf41d448718b6e 0x199c24284870b3a) (w 0x5ca439c4730c96 0xd060bf81850682 0xfca43ac607060d 0x125243bc4e909c6))) (q (q (w 0x3dc01048798c1a 0x21ee2428487007a 0x199c43ec61b090d 0x2206164830690ff) (w 0x220e08f81230041 0x129e25386150959 0x20fa256c7490d9d 0x92a367c67d0d12)) (q (w 0x152a442c37506f6 0x40424348878a2a 0x22263a987148203 0x222e19583270fd9) (w 0x223618b83270fb9 0x223e3be83150ef1 0xca43c64891911a 0x19c2449c88b0ef2)))) (q (q (q (w 0x9417848958c82 0x226627384a8912f 0x124c44dc6050ce1 0xc8418f8778913b) (w 0x22863208672913f 0x92a08cc6ab0231 0xb2417842b38566 0x229601380251147)) (q (w 0x9ee13f827b0609 0x1f6a13fc59d0cdd 0x22a619088a7864e 0x1c6a455c5b70bc1) (w 0x8dc1ef86dd0e66 0x106420d889c915b 0x106e1ae866a8833 0x1b7e11b869f0dbd))) (q (q (w 0x121a44ec0fd02b5 0x182c29448af88e2 0x22ce326824a9163 0x1aba45ac5b70ced) (w 0x208c01046af8d3e 0x168c33748238faa 0x22e60b08020916f 0x129a45dc5850cdd)) (q (w 0x191c33a48bd89ce 0x23063038674917f 0x8da461c4e70f29 0x5940c946dd8dba) (w 0x11ec0b484d2918b 0x231e432849488f7 0x1e6e3c9879b0041 0x232609381290242))))) (q (q (q (q (w 0x1efc40b88830f39 0x190432e48839192 0x232e238887a9193 0x109c466c4cf09dd) (w 0x1892467c1990322 0x6643b948d18c9e 0xf7c444874491a7 0x60246ac5c51113)) (q (w 0x4f4081819902e6 0x109c43d84750042 0x4f61c983eb077a 0x6bc1c988cb0789) (w 0x90c09e48cb80c2 0x6bc102838b070e 0x154c313863d00c2 0xc6410488cb0856))) (q (q (w 0x234a09ec6331126 0xa3416483090212 0xc64102877b0efa 0x18cc44982090646) (w 0x1d52465c1df035e 0x1d3c34a48d780fa 0x16c246cc00d0db2 0x236e29b853b04ce)) (q (w 0x232a46ec02f0429 0xe4c1e2842b084e 0x4f6030813d0966 0x149a465c2c905d9) (w 0xd2c32e48df8c06 0x238e0b284d291c3 0xc12472c60b0609 0xda412548e78592)))) (q (q (q (w 0x192c23d435986b2 0x23a60df852888f7 0x189234ec69f0d39 0xde43b9469f85b6) (w 0x23b60df821291d7 0x13e2477c6410cb5 0x6fc29648f1888a 0x23d618c877c91e7)) (q (w 0x17da47bc44509fd 0x18f247cc5ff04c2 0x23e42d948fb8966 0x87410248f98bee) (w 0xca4102421d850a 0xf5247ec319035e 0x240603f88ff888a 0x7dc2ff87e1105e))) (q (q (w 0xf1420f88fd050a 0x155403083ab0726 0x1fc1ea48fd8aa6 0x24161d589009207) (w 0x1f72483c1130931 0x24261d58907120a 0x107c2ff89071021 0x8141428909078a)) (q (w 0x6bc1d583930632 0x163c32e490980c2 0x155448488fc9217 0x189c47d83290aa6) (w 0xd2c17645538aa6 0x154e2a9813c8aab 0x3247ec44b09f9 0xe3a34ac6970d2a)))))) (q (q (q (q (q (w 0x16ca142c28d050a 0xa362fc85ff080a 0x17fa2d9c07f07a5 0x58c0ca4697886a) (w 0x243603c814c9213 0x196a468c47711a1 0x10d42fd490f87fe 0x244e0fb824a9223)) (q (w 0x60a48ac36b0ce5 0x236411b491782c6 0x246622283ce91b3 0x149236cc6d9046d) (w 0x1c5c1ef491b8c06 0x247630e82fc8e2f 0x38c170491f8836 0x248604a826e81c7))) (q (q (w 0x1d6a491c0930309 0x249e03f892580f6 0x18f2494c5a90a71 0x1a3c006492b8cfa) (w 0x1fc10a468f8d22 0x24b619487ee8d23 0x2052497c07f029d 0x241c40a49318632)) (q (w 0x24d608984969267 0x53249bc1090931 0x1bdc1b84939821e 0x24f616d83489277) (w 0x204210ec1af0439 0xc64403493f8226 0x250e1c983c49283 0xc224a2c9010fc1)))) (q (q (q (w 0x6fc10a49478592 0x252e07384869293 0xc224a6c67d0aa5 0x14ea4a7c4970c1a) (w 0x1fc0a64951874e 0x25562c3865a92a7 0x21ea4abc0eb029d 0x12cc03081af0726)) (q (w 0x24cc419487b88e2 0x256603089429267 0x25124adc1610301 0x241c343882f0652) (w 0x25161d5813d10f6 0xf124aec3991231 0x4241b588cf0856 0xe4c24c88610f32))) (q (q (w 0x18440384f50756 0xeac09e894d1266 0x32209ec87b128a 0x181c32f487b812a) (w 0x24c45c493385de 0x22e624181850302 0x251624c814507a9 0x4f24a6c0990309)) (q (w 0xaf4064413d8632 0x25861d3848c92bf 0x122a4b1c1090331 0x259e177896581ce) (w 0x18924b4c07f1291 0x13ea4b5c47505ba 0x584072496d89aa 0xb744b8c0f712df))))) (q (q (q (q (w 0x4f42a9497388ea 0xe4c47d83c4827b 0x4f6195813c878b 0x314065809708b9) (w 0x25d633c85fe8aa7 0x12a24bbc1650301 0xd14312497988e2 0xd3c32e497b868e)) (q (w 0xa3c05a497d8b1e 0xd541af824a92ff 0x260e2df86709303 0x14ec4c2c4090a71) (w 0x26261cc848c930f 0x149a4c5c4710911 0x263e178898d8c16 0x152a4c8c07f042d))) (q (q (w 0xf524c9c4970c12 0x16dc33849958892 0x159428c855c932f 0x2540c249998c4e) (w 0x267627284a49337 0x267e23b84e10949 0x4c44d0c4790955 0x180c32d49a38c5e)) (q (w 0x14f24d3c525134b 0x10a42e749a98732 0x17042e188ac9357 0x26be304854e935b) (w 0x152a4d8c5b70a99 0x16dc2ef49b38b6e 0x26de301854a936b 0x1fcc3fe88770f2d)))) (q (q (q (w 0x26e6273850e90ef 0x26ee22784e50a1d 0x19724dec4e10a15 0xeac2b049bf8b0e) (w 0x270e2c3852c9383 0x1f44e2c44907ad 0x27260558296938f 0x125a4e5c6410cbd)) (q (w 0x58c1a449cd935e 0x27462588978939f 0x19a24e9c1630301 0xec441749d58b3a) (w 0x276602b855c93af 0xf5a4edc5b71129 0x101428849dd8732 0x1a7634e800c93bf))) (q (q (w 0x14642b1862b0ab9 0x278e130853c93c3 0x1e624f2c07d07ad 0xec42a849e7910a) (w 0x27ae055819893d3 0x17f2455c4491155 0x14542a649ed8b0a 0x27c628a854e93df)) (q (w 0x18fc33649f38762 0xa8c3c549f58b0a 0x2b421949f78eaa 0x27a62db89e893f3) (w 0x27ee42682a30ed1 0x27f602a80590189 0x76a4ffc5190aad 0x219a0edc03704ca))))))) (q (q (q (q (q (q (w 0x1644bf48678072 0x76e0d681da92ff 0x1942170c1b105c1 0x15fc2e846518b06) (w 0xf1e1c983c68ba3 0xea228dc3970a35 0x6bc10243a98722 0x81e0d78206840b)) (q (w 0x16ba2e7c57f0b9d 0x15f42d845af8afa 0x75e0d681d68b63 0x7620eec1ad03b9) (w 0x18a447d41d9835a 0x38e1a280e291f7 0x7ba1a2c57f1355 0x69c0f941ef834e))) (q (q (w 0x7c60d381f083e7 0x71a169c1a905a5 0x6940e441c7834a 0x21ce1f788728393) (w 0x279a45cc3911171 0x69443649ab901e 0x1a6e34d800c90db 0x32349c6930019)) (q (w 0x1b5411b400d8d32 0x1b5636b82368d33 0xb4a11bc6db046d 0x1c4c1ef42d38dda) (w 0x1b6e38a83de8daf 0xf7a376c71907bd 0x1c741ef47138e36 0x1c56391846e87bf)))) (q (q (q (w 0x11ba38cc72508dd 0x1c84237471b8e4e 0x1c7639c851688df 0x145a390c73d0a2d) (w 0x1cec28b47238e6e 0x145e39a85168e4b 0x1b2237ac7510de9 0x1d4438446c98ea2)) (q (w 0x1a663a886988e13 0x11ba36bc7510dad 0x1d4428b446f8ea2 0x1b063a986c08a2f) (w 0x1b52349c7530d25 0x1d4c36d46d58ea6 0x1c8e3a987228db7 0x1b0a352c74f0d49))) (q (q (w 0x1d3c36646c38e9e 0x1c0e3a787028d9b 0x1c52386c74f0e19 0x1d3c38e47158e9e) (w 0x1b9e3a486e68e3b 0x8da006c7490019 0x1d2437642378e92 0x1aa639986a88ddb)) (q (w 0x1c1235dc7330d75 0x1ccc38747058e66 0x1c9e399872e8e1f 0x1c4a34dc7330d35) (w 0x1bfc37e47138e66 0x1b1e37f86c68dfb 0x1af2369c6ff0da5 0x1bfc37546bd8dfe))))) (q (q (q (q (w 0x1bfe40f80208dd7 0x821f4c3e90041 0xe440104395872a 0x1cbe3dc80208723) (w 0x821c9c3930041 0xf8c0104397872e 0xfbe1f7802087c7 0x82399c7df0041)) (q (w 0x209401047359036 0x1ce641080208e6f 0x8239dc8170041 0x2074010473d900a) (w 0x1d3e3bf80208e93 0x823a8c8190041 0x1d8401047538fe6 0x7e00f83f28043))) (q (q (w 0xfca3b0c7bb07e5 0x6c1f94015802a 0xfce3e787608037 0x146a37fc7cf0dfd) (w 0x6c4071451b8366 0x1cbe0d1872e81c7 0x1c821cbc1b3072d 0x6ac39247218356)) (q (w 0x145e0d585168e4b 0x1c72391c1ab0e45 0x1ebc399471d8356 0x1cd63e387348e67) (w 0x1ce239bc7d90e6d 0x1efc39d47398fa6 0x1cf63db873c8e77 0x1d3a3a4c7cb0e91)))) (q (q (q (w 0x1f0c3a8474f8eee 0x1d4e3d987528ea3 0x21ca010c7590041 0x6fc4c7475987ca) (w 0x1dfe2c2853c8ec3 0x1ee60df88b105d9 0x1eee16682cb11b1 0x1f7e17982ef037a)) (q (w 0x5400d801f1045 0x263417647f390aa 0x205e316855c900b 0x9ac335481983f2) (w 0x102430d881b8b5e 0x207643f8487091a 0x1fea40fc2c905dd 0xecc34a48218762))) (q (q (w 0x209624a849908d6 0x21ce3ff85b70ff5 0x178a40dc81b0ccd 0x7e42ac498f8892) (w 0xa8c03c821893cf 0x280e0df82ec9403 0x280a502c3990915 0x19ca503c9bf0c0e)) (q (w 0x186431f85610b6a 0x282e16383069413 0xf5a4d2c9a50a4d 0x9844594a0d888a) (w 0x2362459c66f0cd6 0x92a507c1e303d2 0x1a52508c2b9055a 0x10d40644a138216)))))) (q (q (q (q (q (w 0x10ec22183de942b 0x132e32384ca942f 0x16bc50cc61d0cd9 0x76c04a809705fa) (w 0x16242ee4a1b830a 0x287e30d84aa943b 0x28860d381a50425 0x192c275847711c5)) (q (w 0x11e409780e49447 0x3d40b082d9144b 0x2154508876e81eb 0x3435648558faa) (w 0x282c17e46ad823a 0x166a505c0e70282 0xf7a2cdc7130e82 0xb441834a278b7a))) (q (q (w 0x183a515c10b1453 0x18341834a2d8a42 0x28c6326866a945f 0x662519c0ad0191) (w 0x343534a35814a 0x1b5c39484dc946f 0x28ee03f82189473 0x1fca51ec105090d)) (q (w 0x26ca51fc4ed09d6 0x148c2f149b38a2a 0x27d64fa86709483 0x181c1824a438bba) (w 0x291e2de85dc948b 0x1772524c1e50611 0x19241b84a4b8b0a 0x293e04a80c4949b)))) (q (q (q (w 0x149c3e24a51814a 0x284a529c1a50356 0xe644b24a13821e 0x295e2db85dc94ab) (w 0x26fa52cc5870a49 0x1bbc1a84a5b8c82 0x297e1b5838e94bb 0x122c20580390751)) (q (w 0x298e082818514c3 0xb3c3074a6586b6 0x29a6322865e94cf 0x76c17e862314c5) (w 0x4141ad8a63830a 0x161c4774a6b8412 0x208a537c84714db 0x19ca538c12f026a))) (q (q (w 0x19da539c27504ee 0x166253ac27504ee 0xf5253bc6d70e7e 0x94c53b4a798756) (w 0x9cc5228a7294f7 0x1a643704a4584ea 0xb42964a7d854e 0x1c7e36b871e94ff)) (q (w 0x1662540c36d0609 0xb3c540459984a6 0x2a0e1bf89c89503 0xc12542c6eb07bd) (w 0x69410a4a8784ea 0xfdc4d34a89834e 0x1c1437449a78b26 0x28de51b80ee9517))))) (q (q (q (q (w 0x149a546c04d0a9d 0x12c5464a8f8a2a 0x2a460168528951b 0x29fa549c5150a49) (w 0x1a044084a7f8382 0xdc43394a95902a 0x2a661ae891e952f 0x16662cc86df0e85)) (q (w 0x19d254dc07f1511 0x10042924a9d8c92 0x2a8628a8a8c953f 0x19c2551c4710915) (w 0x1972552c4fd082a 0x183a553c59504a2 0x197228fc6550a3e 0x10dc1ea46559236))) (q (q (w 0x2aa60688a369237 0xf5a555c03f0721 0x237c5534aad888e 0xac10a48df8b2a) (w 0x2ac621e83de955f 0x5400f801b0e69 0x2ad61cc8aa29567 0x2ade0e080730431)) (q (w 0x86255cc20d0611 0x10dc27e4abb836a 0x122a55fc717157b 0x2b0e2388ac1820a) (w 0x2aaa562c36b0ce9 0x4dc1874aab835a 0x2044162875e958f 0x2b2e3a385c49593)))) (q (q (q (w 0x322566c6490ce5 0x2452567c0ad08a6 0xef42194ad18b6a 0x13b405684530b8e) (w 0x2b560ef830e95a7 0x2b5e38987410b2d 0x156256cc74d0b89 0x1cea56dc5c903fe)) (q (w 0x20b400f80150036 0x298e0828a6295bb 0x19b256fc3fd1471 0x28fc2534ae18c9a) (w 0xabc1c74ae394e2 0x2b9e162838e95cb 0x92a574c5b50ce1 0x19342ae85570522))) (q (q (w 0x19bc33585a50c32 0x2bb604980c895d7 0x19d2577c5c90abd 0x541d44af18c7e) (w 0x11c4259848695e7 0x2bde2c385e295eb 0x2be615d82af0495 0xeea57dc44709f9)) (q (w 0xeac2574afd8e16 0x2c06180860e95ff 0x1ce2581c3c30955 0x2c16429801f0036) (w 0x812583c6430cb5 0x2c262ae85570522 0x177a28dc5810a35 0x2c2e29389ef0416)))))))) (q (q (q (q (q (q (q (w 0x612586c4790729 0x2ac0644b0f812e 0x2940624b118562 0x14542db8b0a9627) (w 0x2c5621185ce9617 0xbf2556c07b1559 0x164c2924b17820a 0x10241d44b198736)) (q (w 0x2c760f683089637 0x1b7436c869b1426 0x1054209854a963f 0xf3a591c4fd1643) (w 0x100c3f94b258756 0x2ca60ce8afa964f 0x199a595c67f0ccd 0x14bc40d4b2d8b3a))) (q (q (w 0x12e40938898965f 0x276602a89d89133 0x13f2598c5850a49 0x2ac0c84b33888a) (w 0x2cde22585e2966b 0x152a59cc427078d 0x16e62dc8b3b875e 0x14e24d7c9af10bd)) (q (w 0x156259ec5a103a2 0x14e209ec557027a 0x146429b4b3f8a32 0x4cc3994b418aca) (w 0x11c42554b43825a 0x159428c813c968b 0x44c24a4b478c4e 0x2d2e2de86709693)))) (q (q (q (w 0x209408681110d39 0x10725a6c71707be 0x16f41d684198832 0x2d3e1cc8484883b) (w 0x22ba5a8c3790f29 0x1ec4e24b538962 0x2d5e09c8b4496ab 0xc120c4c18902fd)) (q (w 0x18925acc1a70352 0x19043074b5b8a32 0x2d7e344850a96bb 0xf6242803d090d) (w 0x4025b0c3630cd5 0x116c2864101897a 0x2d9621a850896c7 0x12aa5b3c4250331))) (q (q (w 0x99c0eb4b698c56 0x2db61b1866e96d7 0x56a5b7c5350915 0xc607d81850062) (w 0x2dc625484270955 0x2dce31484b30951 0xe3a5bac6270c79 0x15a431e4b779422)) (q (w 0x15945ba4b798c4e 0x129402f84a896eb 0x18a423884b316f7 0x194161822896fb) (w 0x2e0621685ce96ff 0x2e0e2ae85570402 0x18f25c2c135095d 0x2e1e31484b70d0a))))) (q (q (q (q (w 0x12aa5c4c59d0a71 0xbdc29c4b8b80ba 0x16742d183a885ef 0x2e3e03d814c971b) (w 0x12ba47ec19d11f9 0x3f42434b91877e 0x2e5623884b51727 0x19aa5cbc1fb0ab1)) (q (w 0x2c40cc4b998c36 0x184430d8b7a9737 0x2e7e4ef866e973b 0x22825d0c6830a15) (w 0xd6c0c04ba38b6e 0x2e9e1608600974b 0x121a5d4c68b0a21 0x9b42d84bab88ea))) (q (q (w 0x2ebe28c853a975b 0xe4a5d8c6830835 0x186c3334bb396f6 0x2ed62018405090a) (w 0x11645dbc0970199 0x2eee34388fa9773 0x1bc25dec4230bf1 0x172c2fc46f18d4a)) (q (w 0x2f061048576977f 0x15625e1c3c70949 0x11dc2544bc5840a 0x2f2607e8488978f) (w 0x2dae29d8b6b0a6d 0x19fc13f4bcb8c3e 0x2f3e317830e979b 0x25e2278c3e509e1)))) (q (q (q (w 0x9940eb49798c5e 0x2f4e0b6834897a3 0x2c325eac8790611 0x18ac25384a90786) (w 0x2f5e04b817e961b 0xaca5ecc28b0b9d 0xaac2fc42b38552 0x2f6e33783590b92)) (q (w 0x15642ad862b1285 0x1a7e316869e97bb 0x2f7e1b6836f1159 0x75a5f0c4bb0c79) (w 0x14dc1318be3807e 0x199c30c853917cb 0x2f9e33c859d04fe 0x152c2a7827d03dd))) (q (q (w 0x2fae28c881897d3 0x10fc32d83fd079d 0x51427e4bed8b1a 0x1a043374bef87aa) (w 0xd645704bf186c6 0x7c3a74ae18496 0x2fce3c480150036 0x2fd60898879060d)) (q (w 0x2c1642980151609 0xbd607082f505c1 0x56a3ddc7bb05dd 0x1b7c56c4bf78246) (w 0x19c41b7836d082a 0xd3c32f4bf98cea 0xef421784ae97f7 0xf2427c40b5816a)))))) (q (q (q (q (q (w 0x2fae2b38bea97fb 0x1b0c08b8a49038d 0x2ffe36e86d90d36 0xd3c17682590cc1) (w 0xc2402784968cc3 0x16145294c01822e 0x30162c285269807 0x53a44dc89b0929)) (q (w 0x69c1844c0780f2 0x7c3974c098352 0x302e00a872f8036 0x6a40d381130611) (w 0x303e14c838e981b 0x1eb2608c34b0cd9 0x1dd418f8c139536 0xffc1e74c158642))) (q (q (w 0x30663768718982f 0x26c60d581a71361 0x294a577c1f715dd 0x2f7260dc7c50b0e) (w 0x306260ec55b083e 0x10a44a14c1f898a 0x1a32611c5591843 0xa9c1c784bd0ba6)) (q (w 0x19403e829902b6 0x2d645448a2106d6 0xc9c3d68c090212 0x194c118822d0656) (w 0x302418b87b49813 0xd2c07686a70dce 0x4fc07e82f105da 0x1ec40d2800b000a)))) (q (q (q (w 0x1f42373c1a9182a 0x30263e28a530b0e 0x2062612c5b51129 0x159c60448199846) (w 0xc546094c098ad6 0x1ed2609c6e70eea 0x1b9c3ba8c13181a 0x304e18487b48dcf)) (q (w 0x16ba45dc34b1175 0xbc2613c40d04da 0x30543d881a50352 0x30ae1a5866a9853) (w 0x1ec40d281a905da 0x186c2454c2d982a 0x30c60738988985f 0x2e6625e8b99090d))) (q (q (w 0x141a986f101d9 0x1b9c11a822d0016 0x6940d482ed05e2 0x1442002cc150f62) (w 0x191c30746f18842 0x30ce0d581a908d2 0x219a61ac3f909b9 0x9b41bc848b16ee)) (q (w 0x19bc0b187b50c36 0x6140c08c0d0cd6 0x68c61480e706c6 0x1f5c34180050f9a) (w 0x21925bbc7910dce 0x1bbc24a86f506e2 0xbb427d83530282 0x2ddc3e08c29181a))))) (q (q (q (q (w 0x8c411681a50352 0x30543d886e7046a 0xdc44634c37800a 0x1c9c61a84fd0282) (w 0xd4c37786f30dea 0x1b9c11a8231045a 0x104c30284928463 0x8c417646e7954a)) (q (w 0x6a46148c33181a 0x1460a87b1034a 0x2ddc3e04005986e 0xb6c4e74005800a) (w 0xcac54d87748463 0x2e02379c3290f5a 0x2e4a463c55703ee 0xc43974b7788e2))) (q (q (w 0x143de87cd09c2 0x2e063e68c0a8e5f 0x302e084812b1825 0x302a606c9b10f91) (w 0x143de81a9034e 0x13945cf872e9817 0x30b4308861b0952 0xbb41a580050f7a)) (q (w 0x6a460a87b1034a 0x16f41fe8c1e8e5f 0x19c427c83cf0c1e 0x186c31f84ab0756) (w 0x6ac00581a90c22 0x19ac22280050f7a 0xbb41a5872f0f82 0x1ec40d281a91816)))) (q (q (q (w 0x108c2e8472f982a 0x303a609c5f90c02 0x2e0260fc36b0696 0x17e430085cb0806) (w 0x14dc01f81d70556 0x192c1b483590a72 0x1674596827f0c32 0x30ce60a87cd0346)) (q (w 0x1ec40d281a90aa9 0x17342ab4555982a 0x92c5c08c37877a 0x155433785a90b4e) (w 0x193432589b10f92 0x1f340d186110c32 0x30cc3e880050f7a 0xe642954b81985a))) (q (q (w 0x30a407384710916 0x143de81ab034a 0x1f142aa866f0b0a 0x1154300452b9702) (w 0x12d439745558b46 0x1cbe3e880050f7a 0x1eb429485670f89 0x1dd455183991536)) (q (w 0x69461480e70e5e 0x14ac00287bd0356 0x1f244d887d08a57 0x9fc601452b8a56) (w 0x6a4176834b0cde 0x30543d8852b034a 0xd8c45b452b8fae 0x2e0620583a88e5f))))))) (q (q (q (q (q (q (w 0xdac18a8b590f69 0x1eb4601c2c1071e 0x694176834b1536 0x30b60d48c150f62) (w 0x1ed45ac8c1f1441 0x1dd460187ad062e 0x6a4176834b185a 0x288660a87b1034a)) (q (w 0x2fac1d5895d1545 0x1eb460680050f7a 0x306c61480e71536 0x14ae2958a210fa2) (w 0xdac1c789d30565 0x14ac3da8b590f22 0x2a6c3d682ed0696 0x68c0d48c2901ce))) (q (q (w 0x30543d881a50f9a 0x56c03283d68347 0x3f422284890732 0x11c451087d11816) (w 0x1ef40d18775096a 0x39c45741a3800a 0x143de8c290a57 0x1ef40d187c10962)) (q (w 0x1f3634081a3800a 0x38c0b286510c49 0x1e440c0895d92f6 0x11c460a83150a32) (w 0x1e4600287bd0c56 0x19c427c85b51221 0x1e4452985850cb2 0x39c176834b1812)))) (q (q (q (w 0xb043e081a505e2 0x190400287bd0962 0x2a6c3d681a90fae 0x2ff23c8cc150f62) (w 0x69454785290cb2 0x10d427c49118356 0x190432d85850bf6 0x135c26a8c189443)) (q (w 0x24443e285711442 0x153c2a684170b6a 0xb0430787910f92 0x2c0d387d70c82) (w 0x6940d482ed0356 0x2a6c3d684b10f82 0x143de8c150f62 0x2af41dd400b8f9a))) (q (q (w 0xf3c1eb8709028e 0x2a8c1a983990dde 0x111434689b10ca6 0x12c43e0800b0fa2) (w 0x6a417682f101ce 0x8d411681a50012 0x1ec437980050f7a 0x1dd2004c1a3182a)) (q (w 0x143de8009096a 0x1ed40d288a28013 0x2e60a87b1062a 0x2400288af0f79) (w 0x56a002c00b01ce 0x2454d87751816 0xbc40738a8900ca 0x1ec40d480050f5a))))) (q (q (q (q (w 0x2eb2002c1a5182a 0x11c45b94009881a 0x68e340872e8017 0x2d5a09ec6270279) (w 0x15ac57741a58c5e 0x2d631580b4834f 0x237a0d4c6111411 0x15ac5ed41ab849e)) (q (w 0x234007808e845b 0x11941f08462811b 0x156c309855e811f 0x118e2b78be6846b) (w 0x1072232c3f9134d 0x3744d0441d8872 0x157e0df88a28ab7 0x29f2379c51511d1))) (q (q (w 0x1cbe002834d069e 0x19bc48f861b16dd 0x4141b387758cd6 0x122c01f8b1a8f23) (w 0x106c48f866f0c36 0x235a3d6c10506ce 0x309c0c247b180fe 0x23623dec66f0f6b)) (q (w 0x9d419880d1151a 0xc2410982f105da 0x140f382c911ce 0x84c12882ec8f83) (w 0x225c0f382c90f82 0x14540f382150592 0x1a74390860e8f83 0xecc1d881150602)))) (q (q (q (w 0x14249849510c2 0x1f260e282f08f8b 0x1f360f4806b0429 0x21a23e8c1e70611) (w 0x102433747d78226 0x1a5e2da8696912f 0xec4235810d092d 0x7ac1988b1e91af)) (q (w 0x23660028309060e 0x11ac338869d144d 0x237e002860508d2 0x244619883330609) (w 0x9dc13a88e50a99 0x247e29983a891cb 0x14544d0c3b10a95 0xf3c2338a04934f))) (q (q (w 0x44c0a549b18926 0x28264218ab2940b 0x28862d283650cdd 0x1492513c10d0929) (w 0x294e304839b0b12 0x2a2608a82d10611 0x1db20e4c24f0391 0xb41eb4a9b888e)) (q (w 0xeb45a680750296 0x2ace00281130932 0x6c00a801f0041 0x1bc42854aef8ed6) (w 0x2d5e22a850c8de3 0x17825acc4c509f1 0x2d2a5b7c27304fa 0x12c42424b738c0a)))))) (q (q (q (q (q (w 0x1784129859a975b 0x15c253459b8bba 0x4bc5864bdb80a6 0x2f9e00e801109ce) (w 0x19ca5fec6470ce1 0x114400a4c0390ea 0x187c2454c0988ae 0x13f41fc84fa9817)) (q (w 0x26b600289ac981b 0x283a3efc0050fbd 0x143474a0f800a 0x36002800c8d1f) (w 0x1a72349c0050d25 0x1434a469d800a 0x1a6e002869a8d2b 0x1b7a36ec0050db9))) (q (q (w 0x1436c46df800a 0x1a6600286988db3 0x8da36ac0050da9 0x144124237800a) (w 0x1ab600286ac904b 0x29f2456c0051159 0x1451b4a7d800a 0x2aa60028aa8946f)) (q (w 0x284a2ccc0050b31 0x1458f4a13800a 0x2d360028b4c963f 0x2f7a5fcc00517f1) (w 0x143dd4bdf800a 0x160028bfe8f77 0x1cca5ffc4371159 0x12d44184c1581ee)))) (q (q (q (w 0x12fc3c04c1b8f1a 0x306e60d8c1f8966 0x30a62de85c11099 0x30b634d86d103e1) (w 0x1cb661a86ed0e59 0x1562619c69b0db9 0x30d628c81f90ace 0x30e641481bf0fc1)) (q (w 0x1b1261dc5d10bf5 0x30fe0e38c3d8d36 0x1d42620c4450bc1 0x20e400f80150036) (w 0x311634e83de9887 0x311e21b83ad079d 0x3126184860b0a99 0x312e0f5836f11cd))) (q (q (w 0x11e431781310951 0x31360df82f08263 0x612627c4b90a21 0x244a628c26d04d6) (w 0x2f6c0ad4913835e 0x4ac4bc4bdb8252 0x1b5c39484d892f3 0x129a264c4c918a7)) (q (w 0x30fa62acb0d078e 0x30fe17682ef0056 0x9861358261071d 0x46262bc3ad0925) (w 0x70c17641198d26 0x7ec1e1855c98b3 0x18841a44c5b8c56 0x77c4e043498c32))))) (q (q (q (q (w 0xb2408983069383 0x317e1bc87a498bb 0x31862be85830cd1 0x214a631c1df0ac1) (w 0x111c222876b058a 0x319e02b894298cb 0x8624f3c62d13cd 0x6fc10c4c6980fa)) (q (w 0x1564030855698d7 0x31be2c0857f18db 0x15825c2c3c31709 0x79c1824c719286) (w 0x318442b4c738592 0x31de2db8c4098eb 0xf5c4d4c1b51351 0x31e62c0857d0432))) (q (q (w 0x31a263dc07d088e 0x15f414c853d036a 0xfb41628aef0b02 0x1bfa634c3e707e2) (w 0x2b7425881a51346 0x79c1d583b1101e 0xfb41f3821707a6 0xe9c41c807d07e2)) (q (w 0xa64634839918f6 0xfb41628aef0fd2 0x2f0a4d1c3e707e2 0x31a63148b7d08e2) (w 0x215a63dc36318c1 0x16dc63d8c7d912a 0xe3442189a310a6 0x31fe2c788ac9347)))) (q (q (q (w 0x44c640c1e7128d 0x321609387a49907 0x1fa2643c1e7042d 0xc443fe4c8980fe) (w 0x203c646c1bf1917 0xa646448c870432 0x23b2644c9a30fd2 0x203c3fe8c8f83ce)) (q (w 0x32243c483170642 0x268e3f489a30532 0x27ca644c67d18c1 0xd8c64449f383ce) (w 0x22ae14c88aa9913 0xfc41f682bf15de 0x268c160885307ce 0x32461a6881e9347))) (q (q (w 0x1892649c3b1079d 0x16042c184710c5e 0x325e18c821c992b 0xa641918c6b0ff9) (w 0xf9c1f885651412 0x15b43f4807f07da 0x325a64cc9a31096 0x15fc64c855918de)) (q (w 0x268c42586270b02 0x32661d58234992f 0x20b464dc11317a9 0x155c0ef862b193b) (w 0x327e2c0857f046a 0x1fa403d82bf0ed5 0x1fa2650c90307aa 0x77c0fc8ca39322))))))))) (q (q (q (q (q (q (q (q (w 0x16042bf862d0ab2 0x28142358a36994b 0x20b40df8ca7926a 0x2f7429f83c31412) (w 0x7940da802f0732 0x264410c83d303be 0x1dac15f87e900fe 0x10d42fb88530892)) (q (w 0xa64652880f1942 0x15f41f883ed07ce 0x15fc4d1884b0b02 0x32744074ca98756) (w 0x155c0ef862d0c56 0x212c2c08ca9046a 0xfc45f9857f1346 0x2f5264ec3e707da))) (q (q (w 0x203c654c11303be 0x185c1c482fc9957 0x32be1b68004995b 0x7c4658c07f13b9) (w 0xf7c368848b0882 0x3ac1b7869d0d36 0x32ce0738c5d01d2 0x32ce659807b1409)) (q (w 0x122c6568023123d 0x39c65987fd146e 0x268c1f3807b140a 0x11a45ea804f0c2a) (w 0x12641d6849508d6 0xac46f491f8226 0x31e45028219087e 0x1fa42bd885300fe)))) (q (q (q (w 0x247c3b582bf058a 0x2f5424c8495009e 0x15840898c970532 0x212c40785811956) (w 0x2fcc64e857f1346 0x237e1f383ed07e2 0x87e0ef821f1945 0x237c56e862b0ac2)) (q (w 0x268c42585810532 0xfc45f98c9d0afe 0x87a46fc3e707da 0x329c416421f8532) (w 0x8640f281bf0962 0x282403d8ab7042e 0xb042b18aef0fd2 0xfb41f38299058a))) (q (q (w 0x247e4d1884b07e2 0x1fc10c89a907a5 0xafc3f489a98af6 0x247c42984490ed6) (w 0xeac6508c651072 0x16042be829911be 0x2fcc64b8c9d101e 0x237e1f383ed07e2)) (q (w 0x2b6248fc4e70f49 0x31e2651c6df0b1a 0x1fa42bd8ca780fe 0x10d42fa8461057e) (w 0xfb41f382990a22 0xfc45f98c9d192e 0x17d646f83e707da 0x15841d58c651941))))) (q (q (q (q (w 0x212c2c0857f0c56 0x199c42b48df9346 0x319427c8ab309ae 0x44c24a84690afa) (w 0x87c46f882d0b06 0x2fcc40785f51886 0x32741f383ed07e2 0xc3c1d589368beb)) (q (w 0x24de316856111bf 0xeac2be82991351 0x18b42c0821f0ac2 0x325c2bf89a31096) (w 0x323410c49a98fd2 0xb142b18a090f62 0x212c14c87e91352 0xfb41f88bf31346))) (q (q (w 0x1ec62fa8c9d07ce 0x2bbc42984491941 0xeac3d882bf0582 0x2fcc64e821f0ac2) (w 0x15fc1f383ed07e2 0x212c2fa862d0b02 0x177a10fc38d1346 0x6fc3fe45f58b0e)) (q (w 0xc2430689348f63 0x282403e8c6a9353 0xfc41f683e70ac6 0x319629c88429567) (w 0x323610c81b5037e 0x2bbc2be829900fa 0x160416087e9058a 0x325e1f383ed07e2)))) (q (q (q (w 0x32362c0857d1919 0x2f8e29c8be30a6d 0x32762c0857d047e 0x3192650c327043d) (w 0x77c10988ed036a 0x31962c087e90afa 0x161c2f183cd11e5 0xd2c1c6866910ae)) (q (w 0x282416481bf05da 0x15643168c9d101e 0x32843f48c8d18ca 0x160c14c8c9710a6) (w 0xfc41f683e70afe 0x268c42585810afa 0x14742bd4c6585c6 0x183a64bc5d3191b))) (q (q (w 0x1c8434d8ca188d6 0xd3c1a686df0dba 0x32ae106807705da 0x32b6320846b0f89) (w 0x32b4002836d10c1 0x1c743074cad8592 0x6dc0de8cac9967 0x215c3208cab0432)) (q (w 0x7840f28c9718c2 0x32ba64bc2c90fd2 0x2a240db81bd06de 0x325c10988ed060a) (w 0x32ca64bc2c90fd2 0xdb443686d901b2 0x6dc0de806f06de 0x84c10b8309060a)))))) (q (q (q (q (q (w 0x247c2874cab8592 0x23fc21a88390972 0x35430748ff87aa 0x1b7436c869b0e3a) (w 0x228c176834f069a 0x79447f820d00ee 0x215c3208cab03c2 0xeac2bd851d18c2)) (q (w 0x325c56e862b0ac2 0xf9c2bf82990ba6 0x212c2c083f107da 0x2bba47fc2c90fd2) (w 0x23fc42982c51566 0xe2418b832b101e 0xfb41f38299071a 0x87c4d1884b07e2))) (q (q (w 0x207a47fc7e918ca 0xc5c10f4ab381ce 0x215c3208caa95df 0x6fc1c6838918c2) (w 0x77c577880f0426 0x268c14c87e911fe 0x23fe08a8494871b 0xe3663282250719)) (q (w 0x6624d1c07d042d 0x318602f8aef80b6 0x1ff210fc321043d 0x1e9210fc21f071a) (w 0xf0c5e2438d98c2 0x16042bf89e6978b 0x3186460830493cf 0x28be0898a2f1269)))) (q (q (q (w 0xf2632c4711759 0x180c4d04c9788e2 0x32b623484929957 0x32be12a825b0a4d) (w 0x283a659c86510bd 0x26ba65ac2cb059a 0x45c4e649af8762 0x1b0c36c49cd8772)) (q (w 0x2e2e0308b8a996f 0x81265cc6df0e99 0x31be313855918de 0x2a3a65dcc7b10ad) (w 0x15fc6374cbd837e 0x32f2637c581048a 0x32744218cbf8b0e 0x1ff43f48c6f1096))) (q (q (w 0x32ec637c3230652 0x87c2fc88530632 0x126265dc57d0afe 0x330622283b117de) (w 0x1a1c429831918dd 0x31be65d867d10ae 0x2fa465dc69b0da1 0x33161d889b29987)) (q (w 0x26824f4c1e713d1 0x178a663c85f0c12 0x30c44794cc9887e 0x332e0df858705e2) (w 0x1ff440781e71291 0x210c03f83230632 0x15a42b787e91096 0x1e2463788530ae6))))) (q (q (q (q (w 0x32246658856999b 0x1fa46668c6f0c76 0xc6440782c90652 0x31f2665c3230ffa) (w 0x212c66685b71912 0x31bc66588430aca 0x31f602d83c698df 0x31d2637c32b18dd)) (q (w 0x8640f0834b0e5e 0x6fc164894905da 0x1fa403f8a6b0ffa 0x2dc2b188430ad6) (w 0xf9c2fe83ed08be 0x15f42bf821f0bf2 0x25246454c7590a6 0x203c316856103be))) (q (q (w 0x210c2c08c751913 0x240c1d5807f0ac6 0x15ac3f485fd086a 0x15f42bf821f0bf2) (w 0x12c42534c7590a6 0x44c41687a509ce 0x76c5054c8b8212 0xd6c1c7818506d6)) (q (w 0x52c0a6832d01ce 0x240c1d582ff1916 0x1e2403f843518de 0x15f42bf85fd0fd2) (w 0xeac63a8c89043e 0x210c3f4807f1206 0x1e242c085630ad6 0x15fc2fe84350bf2)))) (q (q (q (w 0x282e10f857d10a6 0x31d607580e9163d 0xe3c1a582ef18b2 0x183c432836b06da) (w 0x31ec42b86411896 0x145418f87fd0592 0x17e442585711086 0x322610f857d0afe)) (q (w 0x1b8c1b68a2b0d25 0x2394153802f14fa 0x8541eb83b5049e 0x79c03f8903042e) (w 0x117c05b8c890fd2 0x17f421a83ed07ce 0x15f42bf821f1096 0xc544074c8990a6))) (q (q (w 0x31e412985969917 0x13541fe86d70e7e 0xe3c1a589cb0cba 0x31ec42b864118be) (w 0x240c28e83d7075e 0x322c3f4857700fe 0x31bc41c8c89101e 0x15fc2fe84350bf2)) (q (w 0x212c10f857d10a6 0x31e61cc8c6498bf 0xf541eb83b1105a 0x1dac03d884b086a) (w 0x15f42bf85fd08b6 0xec0eb4c89843e 0x282c6448c5e9997 0x14da505c78910a6))))))) (q (q (q (q (q (q (w 0x1b6262fc5810afa 0x284c45182ef04aa 0x322616480750286 0xc241b7836d07aa) (w 0x316c5ee81df11ce 0x15fc18f87fd0592 0xeac21a858107da 0x241c416862b178a)) (q (w 0x16041228c9f0756 0x15f42bf821f0bf6 0x135427c424585fe 0x31625eec717178b) (w 0x26b459d4c59869e 0x21941b68c59115a 0x14543078b1916b2 0x2cee3208c4b0592))) (q (q (w 0x32260a18c911911 0xbb4074834f11b1 0x77c11481b51146 0x19403a8c890612) (w 0x210c62f839907ae 0x1ff41648c4b1676 0x87c2fd8435063e 0x914425857d0afe)) (q (w 0x210c53587b091b3 0x8541cc81b50a7e 0x1fa40f3807f07ae 0x10d4122884b11b2) (w 0x15f42bf821f0bf6 0x155c03f8a78848b 0x15fc4f3862d0fd2 0x3a417947b18b02)))) (q (q (q (w 0x1cbc1cf85230d2a 0x2a3c10c81e317ba 0xf5c0df89490736 0x240c1d783b500fe) (w 0x279e1c5818491b3 0x1ff446c8c9d1085 0x117c18a87e9016e 0x1ec442583e707da)) (q (w 0x15fc10f85fb086a 0x215c122880f0afa 0x214c34588390d02 0x20e4122880f0622) (w 0x214c34088570d16 0xf9e34e871a848b 0xdb458f80eb0f91 0x29437f80cf10c2))) (q (q (w 0x89c06680cb0126 0x1e942238c590ed6 0x322c59d82c91896 0x1ff222fc84b043e) (w 0x15c4421845f063e 0x1a0442b85f30ad6 0x283a22fc68b1072 0x8c074834d069e)) (q (w 0x75c10a82f105da 0x1ff43f4823f036a 0x17ee0748c448be7 0x14f238dc2c71929) (w 0xe64416871b0be6 0x15f448183d70762 0x17ce3f4807f0b02 0x190426a89ad0ce1))))) (q (q (q (q (w 0x1a642e186708e37 0x1c6c32d85970e7e 0x1c6e320834d069e 0x25ac02188b902e5) (w 0x2a8c0c084870c5e 0x39c41684710d3a 0x53c5a683df01a2 0x13dc26a8957029a)) (q (w 0x111c3b5871b1396 0xe2c2f9843d086e 0xfc412487cf0b06 0x1ff43f4807f0b02) (w 0x1a2c41c868110ae 0x21b2124c51d10a6 0x6dc0de810f0216 0x79c1b682150612))) (q (q (w 0x92440782c918e6 0x31bc2a085770a3a 0x214c22f87e900fe 0xb2c17642498ffa) (w 0x2ca43978a7d07e3 0x6fc10c8a730356 0x92442585631086 0x1a0442b86410ffa)) (q (w 0x1fa403f868b1072 0x926429824508be 0x29f22f9c2cf0609 0xe64556871b9502) (w 0x8540da824f0a7a 0x203c0f38c8711ca 0x15f42a085770622 0x1fa403f8c6f0b02)))) (q (q (q (w 0x171458c88888e5f 0x12541d6860908d2 0x212c2b18a6a8ed7 0x117c3f482490e5e) (w 0x214c3458839048a 0x9262e08670848b 0x9163c482451415 0xe8222fc02d1551)) (q (w 0x1422397c69d0e0e 0x30ca3d8c4e70962 0xec465648898356 0x282e34c873e91b3) (w 0x1132540cc531395 0x4b44b8444d8e3e 0x27c238fc47505ba 0x13fa4b8c1e90772))) (q (q (w 0x2cee21e83d707fa 0x10f41cd8a9f09fd 0x2f763418c7a953f 0xb8c6468ca50659) (w 0x31bc12285d30f12 0x1ec45a4882c98b3 0x1ff4188880f0f4a 0x2d2c62984c518b2)) (q (w 0x119421a86410cb6 0x2f7442b85870bc6 0x316612287891072 0x1b7462fc6bb0341) (w 0x2184644c33118f7 0x2f7442b8641137e 0xa7c14e82a31072 0x316612287e918b2)))))) (q (q (q (q (q (w 0x1af61ef86bd0341 0x161c62c8b0b1095 0x91441c8bdd10ae 0x329c3c44c598fd2) (w 0x86412a8c7a9917 0x1974198807f131e 0x19c42df8c8b0baa 0x2f7442b864110c2)) (q (w 0x1e243f482451072 0x2812645cc591086 0x203c4168c8d92ca 0x158430a862d0c56) (w 0x14f40da821503be 0x240c1eb83ab0732 0x15f42bf884b00fe 0x324642187890b02))) (q (q (w 0x3242348c1e70d21 0x2f7442b8641132e 0x9143f48c591072 0x2284644865c98b3) (w 0xa7c62c85d90bb6 0x190464582a3053a 0x91441c8bdd10ae 0x329c4214c598fd2)) (q (w 0x9143c485870baa 0xac1758aa89913 0x5340a782190096 0x322432e899100fe) (w 0x2f7442b86410ce2 0x316441c87890fd2 0xcb4171835098b3 0x1bdc377837105fe)))) (q (q (q (w 0xd4619886d50d32 0x215c32085d70ce1 0x3164122883917ba 0x19041a8865c9917) (w 0xd466378bdd10ae 0x2182648c07f07ad 0x215c14f829d06a2 0xd463f4824517ba)) (q (w 0x32561fe83f91921 0x20e462c8c8b06a1 0x316613c821686a3 0x1a52645c3630cd9) (w 0x322a64ec6d903ca 0x327e42b857d0b06 0x91433885d71911 0x297c43045d78c82))) (q (q (w 0x194c346821f1913 0x19741a585d309ea 0x31bc32082450bae 0xd463f48351193e) (w 0x175e08681110d39 0x3296322834d0cb9 0xc541a84ca7915a 0x333e2df86d8999b)) (q (w 0x334642b8bdd1071 0x159c36d8a531085 0x212c0f882350d96 0x9142bf899716e6) (w 0x18140ef83510412 0x9e402783ab08d2 0x44c5ea8499092a 0xd463c48ccd101e))))) (q (q (q (q (w 0xd461a8886119a1 0x2f9c5bd803d0dfd 0x18ac27384710962 0x19044cb87a51096) (w 0x9141a8882d1072 0x94c2ee435199a2 0xd2c485457f8bc2 0x135426b838f17be)) (q (w 0x19c42de844509f2 0x174c10f86410d1a 0xd4464f865309ea 0x203c1b58c6f048a) (w 0x91664f8861199a 0x1b2a1a8c3b30d29 0xfe42ee47898daa 0x7c2485c58d0cb6))) (q (q (w 0x182424947898f12 0x32166428244999b 0x2dba668c3210489 0x1a0c5b64cd38892) (w 0x335e081896099ab 0x91266cc3170489 0x119c3e24cdb897a 0x39c32081bf090e)) (q (w 0xc9c3f447c58056 0xbb466d87c519bb 0x215c1648245103e 0x203c66887fd17ba) (w 0x2045fb47c599b2 0xe443386ff17bb 0x12340c0818502c2 0x336c122823f01fa)))) (q (q (q (w 0x8fe3d287c50696 0x212c639836b0719 0x3ec0788b0d0dfe 0x321425382450f9e) (w 0x315401a853c81e3 0x1f3c0da81bf1086 0xd62c0857d07da 0x79c425862b13a1)) (q (w 0x56c0328035042a 0x91425c80f117b6 0x337466887fd190a 0x203c11f882d123e) (w 0xd641c824519b2 0x612078c1df0615 0x180c2a6423f8072 0xfb62db8997071b))) (q (q (w 0x160634c86ef06a5 0xd2c2be85830cd9 0x87c1a5838f0d1a 0xdac637803509ea) (w 0x454412457d8ba6 0x6fc0db80050db2 0xb2440f82ed0056 0xf522c1c36f06da)) (q (w 0xeb40cf86ff80fa 0x4fc5fc85c509fa 0x26ba01ac035048a 0x1d3401a87a583ce) (w 0xd3c36e86df0d76 0x1a0442b8641112a 0xd2c2be838f10a6 0xdac1b6836f0b06)))))))) (q (q (q (q (q (q (q (w 0xd666887fd043e 0x203c01a8861193d 0x91419387e919b2 0x87e08b8694806b) (w 0x15322bec1ed1399 0x2b522c1c2790502 0x96c2f147c5858e 0x121c07e82448f9f)) (q (w 0xd441684b508e2 0x4440a54035848a 0x95436e424580d6 0x1a741dc84968fd3) (w 0x131c30747fd8bae 0x203e20b8894898f 0xce4169482d8926 0x86413981f285a7))) (q (q (w 0xdac4504839842a 0x212e02782149087 0x214e336863f0ce1 0x52a42bc6450cb9) (w 0x9442f1491f80fe 0x8540e48216939b 0x2b560b181908393 0x2f6e1ef83b30d39)) (q (w 0xdc25fbc2510b01 0x225443083310502 0x31561b1838e97f3 0xa141874c6f8d06) (w 0x19ac1c786111166 0x183a142c0350d06 0x945574337866e 0x940158218955f)))) (q (q (q (w 0x2940408062990b 0x33463658838993f 0x336620984170bb9 0x105c66dc64707bd) (w 0x86266ec6770cea 0xc5c3f84cdf84a6 0x338e17f832c99c3 0x21b254ec36d1539)) (q (w 0x33960df82c9036e 0x339e3c783171029 0x19d2674c0a500c5 0x33b63248ceb8662) (w 0xec4677c7130e49 0x33ce3078cf1875a 0x33d614f829d0db1 0x7ca1f8c34d07e1))) (q (q (w 0xeb41d883df0da6 0x33e621a89e499ef 0x852425c0491095 0x212c24b804b008a) (w 0x33ee1ff85e29097 0x2f4629e803717a1 0x33ee50b8cfb07bd 0xf4a67ec04507a9)) (q (w 0x154267fc3b300de 0x1c143624d0183ce 0x340e30c85368d8b 0x28a2682c5630a6d) (w 0x16a40eb4a29822a 0x341628c8d049a0f 0x2212125c0350495 0xd41464885806a))))) (q (q (q (q (w 0xd6601a8358851b 0x260246dc03511b5 0xd447c4981806a 0x5601a801491f3) (w 0x2842459c0351165 0xd400d4a11806a 0x7e01a801e8037 0x2bca575c03515d5)) (q (w 0xd457c4af3806a 0xace01a82b295f3 0x2b82116c0350459 0xd46044ae1806a) (w 0xd601a89129813 0xcda489c3f9079d 0x34408c4337859e 0x45c1d984968233))) (q (q (w 0x299e3228a669a13 0x1d4a685c3111011 0x9e44504d0d802a 0x1a6452e4d0f84fa) (w 0x34461b187bc94bb 0x344e00a801f0e79 0x1d2268ac01f0e6d 0x345e00a801f0036)) (q (w 0x300268cc5b50bfd 0x6c6864c018592 0x1a41ea4d0d803e 0x5400f87329a37) (w 0x2fa65468be89a3b 0x2eba68fc6df0e41 0x6c68a4baf8ace 0x4c39e4d15802a)))) (q (q (q (w 0x26439e4d21803a 0x6040b181610496 0x312690cd21030a 0x19c0a64d238156) (w 0xaac15b824a80cf 0x34960b1824a856f 0xd640c28181012a 0xdfc1be824a9a4f)) (q (w 0x7d405780629a53 0x34ae628866c83eb 0x3452696c2630cdd 0x347268ac45108ae) (w 0x6c6894d1d8036 0x34be1b9824a9a27 0x34c61ac89d30495 0x28a4699c27903e1))) (q (q (w 0x227c3bd4d359512 0x34e601a85589a6f 0x1a72697c3771a5d 0x4cc3a84d3b8046) (w 0x16fc3394d3d825a 0xfe61fc83d69a7f 0x18b45f583451869 0x138c2748d0c97d7)) (q (w 0x350612c82ec986b 0x19fc6a1c44f0a19 0x34a4484824a9a8b 0x351e2df85de9213) (w 0xdfc69483591a55 0x34ae30c8621061e 0x340a6a4c04d0231 0x340e59685710b3a)))))) (q (q (q (q (q (w 0x352e37e82cb06e1 0xe3a6a6c36d0db1 0x4b44114d4f95f2 0x308c2ae412d8266) (w 0x15626a8c56d1847 0xb45064d53868a 0x96c52e4d55804a 0x24a26acc2811aaf)) (q (w 0x1ec3b74d5b8396 0x47c09188229abb 0x35862e485589abf 0x358e22884570fe5) (w 0x35126b2c4e90fe5 0xfec1e74d6789d2 0x29460418a509ad3 0x26da6b5c67f1659))) (q (q (w 0x15c429c4d6d8b6e 0x16a41254d6f8b3a 0x206c4ef86669ae3 0x277e5398d469037) (w 0x19cc03a85bf1859 0x294615a8a509ae7 0x15362dd81eb0a99 0x1d4a2ddc58d18fd)) (q (w 0x27646a8411f823e 0x35d65b78c2c98ff 0x32a6bbc1650fe5 0x20026bcc227044a) (w 0x1b40a54d7b8652 0x35fe2da82349afb 0x264a6c0c1df0611 0x165a6c1c5b70762)))) (q (q (q (w 0x112c27f4a0b9416 0xdfc1874d85833a 0x362622a85109b0f 0x35426c5c16502fd) (w 0x7b46194d518c4e 0x35fe1d58d7e9b1b 0x71a225c44b0bc1 0x35dc0ca4cb7996e)) (q (w 0x363e1a581849aef 0x92a6c8c2a91165 0xc3c31082db1ac2 0x16026c9c62d1a52) (w 0x365e1988d9584aa 0x2d1a6ccc44707a9 0xd645754d9b868a 0x35bc3e941a7834e))) (q (q (w 0x2ba409e4d6f835a 0x33960de8ce49b3b 0xf5a6cfc5650f79 0x107c2864da1887a) (w 0x16c4a14da3884e 0x369e22389e49b4b 0x36a6405856f1021 0x149a6d5c32b11e9)) (q (w 0x30845844dad837e 0x24360ce890c9843 0x36be1c782ad1165 0xe3a603c19d180d) (w 0x44c48f4db1910a 0x8643668cf49b67 0xc643f84db59072 0x1d826dcc3231b6f))))) (q (q (q (q (w 0x92a45dc2f31176 0x16944424dbb939e 0x36fe4e78af89b7b 0x37061c788850f51) (w 0x233a6e1c0af0495 0x341c29d4dc5852a 0x1742ae4d078a6e 0x354e6a9855c9b8f)) (q (w 0x18b418781ff1b75 0x92c6e2855c9b77 0x371616d830d10de 0x18b45f186631b76) (w 0x22146a74dbb8a32 0x36466c8838e9b93 0x18020cdc1090335 0xfcc1254dcb8b46))) (q (q (w 0x193409e85c90b8e 0x168c2d286190c96 0x373e2d2824a9b9b 0x6140b2809d0fe5) (w 0x8c41254dd18302 0x374e00781d68463 0x37565f1825d0a71 0x35fa6ebc64b0cd9)) (q (w 0x34a40cc4d7f83be 0x2cfe2b18b3e9bb3 0x36720bec26d02f9 0x3712136c6190c7e) (w 0x35c26cecd290c42 0x34a41184d718c9a 0x199a118c66d0b52 0x18645f14dc58b4e)))) (q (q (q (w 0x1ac0a64ddb8cce 0x32ee65d81f280d7 0xd643358d710cdd 0x92c2d6866e9ae3) (w 0x7fc6c34ddd86b2 0x155c10189429b0f 0x24a26efc5cf0ab2 0x2bb2696c5a91a5a)) (q (w 0x98c29e4de19812 0x496092879e84c7 0xbb26f1c097081d 0x3ec4914de5836e) (w 0x361e3168d869247 0x361a267c4cf02e5 0x1bc10b4de78c3a 0x2bc14a8c709bd3))) (q (q (w 0x12d44bc4c718166 0x325e2588c9692f3 0x35ba2aac67f0aa9 0x18b456d4d6f8366) (w 0x1666129859895b7 0x3732634c4b318d1 0xa3c6384dcd8ad2 0x23960f588e498e3)) (q (w 0x1f02003c0071a69 0xecc67b47c1837e 0x184e3098d2a99ef 0x1eb20d3c56b034d) (w 0xd6411847918f22 0x184e0d986128463 0x31123d6c41f0aad 0x373a695c43f00ee))))))) (q (q (q (q (q (q (w 0xd64335866f0c9a 0x22dc3258d129a6b 0x192c40d48b78cd6 0x184430e830e9b9f) (w 0x35962718d649bd7 0x24222efc25b0bbd 0xe524f5cd2913d6 0x34ac1e94ded8406)) (q (w 0x1a6c3f44d2b879e 0x37be0b281948fd3 0x6426f8c1bd05e1 0xd9c50d417782ee) (w 0x37ce042815a9437 0x2de26facd650a19 0x138c2854df78cf2 0x14645f28b3e9bf3))) (q (q (w 0x37ee0b884d297cb 0x16d4187836b0ced 0x4242ae82350c42 0x18b424984950756) (w 0x35bc2ce822c9bfb 0x92a6ffc67f0ba6 0x19aa518c3671462 0x48c08f4e018c32)) (q (w 0x16661658598823f 0xbc245dc1bf1175 0x11d44b74e03859a 0xc3c101873301ee) (w 0x12524b7cb430c5a 0x19ec5f04e058222 0x2ed46fc8a089c0f 0x382628886f10f42)))) (q (q (q (w 0x1422705c61b169d 0x3dc5d54e0d88a2 0xc6445d880a9c1f 0x20426dbcdb70cfa) (w 0x382c4744e118632 0x2022705c60b0cda 0x189c5f08e138632 0x1f7270ac6530d9e)) (q (w 0x37545194e178632 0x16a404a8ddf162a 0x344a519c5190472 0x19bc2e6864b0b4e) (w 0x1edc1b18d710cd6 0x38545a3867d0632 0x36de70b8db70aca 0x1fb26efc5c90bfd))) (q (q (w 0x215270bc78d125e 0xd8c335838f0c9a 0x385c0ce87a906f2 0x16147054e178f1a) (w 0x6fc260876105e2 0xd8c27a848f108e 0x254401d848c9c17 0x28cc2ac4e19874e)) (q (w 0x4b44118dbb0406 0x146431687d51c32 0x14bc2424a339c1e 0xc3c33686231b77) (w 0x4b441182031bd6 0x13047078a3319ae 0x1ea41bc83631c16 0x1a0442c88fd0ede))))) (q (q (q (q (w 0x200424784f51c2e 0x204c31687ed0f1a 0x22ec4234a339b6e 0x385e1b18dae9c17) (w 0x37d42b0841f0fe5 0x169c0ff828b0c96 0x33546b8838f0cd6 0x1f543d4837906c6)) (q (w 0x146441e86830c5a 0x20f434188131c16 0x36dc40087ed1466 0xf2c6568b4c9467) (w 0x13f403a84371b6f 0x34d2705c14f181a 0x24da70dc36315ca 0x19ac14581ff0c3a))) (q (q (w 0xd8c700838f1166 0xc3c084891e9c3b 0xde470e81b1035e 0xdac5784e1d8c5a) (w 0x1d5c1b18daf0cd6 0x2bc60ce8e1d0f26 0x1e543ad83791c2d 0xcb40ce8af10f5e)) (q (w 0x2bc651986331c16 0x38763ff87611089 0x36d2373c6e709f9 0xe826dac2f319da) (w 0x23c45068e1f87fa 0x19b46dd855c9c43 0xc3c6f588cf0c46 0x335c39c8203014a)))) (q (q (q (w 0x36ee4b9862d0a32 0xbc2711c2c7061d 0x21140df89490f8a 0x18b43ff876d1b76) (w 0xc3c0d78dec8f8b 0x123424281030c46 0x13043e28a0d0732 0x123c084814512e6)) (q (w 0x1a04316819d09ea 0x382c1b183790c66 0x1f1648f8a3315e2 0x6fc2eb87071c41) (w 0x247c0a28db5037a 0x1f143cb87a71bdb 0x2bc42a08681048a 0x188c4b747c59c16))) (q (q (w 0xe6424684850206 0x51422284c107ae 0x1e541bc848f09ea 0x1fa24b7c6330fd6) (w 0x16fc3f4c331004e 0x11ac43282f105de 0x126443c889b0092 0x1fac4b7814b092a)) (q (w 0x28cc3e287db0d02 0x37b23e2ce0b15e2 0x1f743f88a95048a 0x194c5788e0b0f8a) (w 0x7fc71147c58a82 0xd841ac82ef1a5e 0x92a4b7c62d0696 0xc3c2d48af183fe)))))) (q (q (q (q (q (w 0x19d43b0836b0f0a 0x187431f864d0b0a 0x1ddc3bc866b0cde 0x37b63bb896f0c5a) (w 0x214c37782810d31 0x162c67683531182 0x1d8417982f10b0a 0x3672710c653037e)) (q (w 0x19b424285a90a5e 0x80c1878deb0c46 0x1ddc1bc89730e9e 0x13043b98cd70c5a) (w 0x13d42478e210f0a 0x1ddc084896f0ef2 0x37b4340878b0ef6 0x28cc319877b0212))) (q (q (w 0x1b626cec7c50efa 0x33b41408ded904a 0x6dc0de889b10ca 0x125443c82f105de) (w 0x1f143bd87791b3a 0x36760de88388f8b 0x1ad435986930d92 0x24c08181848d93)) (q (w 0x389605681989c47 0x24bc3f14e2789d2 0x66421080ca9c53 0x1b240d04421815a) (w 0x1fdc3f185410d93 0x22cc0ff8dea9c57 0x8c2459c38f0cd6 0x1b2c6f581f304e2)))) (q (q (q (w 0x85c349883503be 0x36d415181bd037e 0x38ac45986811076 0x1e7c1bc8e29028a) (w 0x1f0c084810d12de 0x1fdc2a087e3048a 0x1f143f1891f0f8a 0x22cc0d78dea8463)) (q (w 0x6bc18748b38cd6 0x18b4459896f0362 0x16a43b087a092df 0xd64125866f0b0a) (w 0xde41bb83730f26 0x247c341810912de 0xde41b188b29c53 0x247c34181090f2e))) (q (q (w 0x2d444b748b39c52 0x36bc492496f8212 0x178a492c7af0d06 0x24925a8c259049e) (w 0x52c3ca837906c6 0x1a0c45987db12de 0x28cc319832d0462 0x17346d185608463)) (q (w 0x169c1258bf303fe 0x192c3b087850b52 0x380433585850c9a 0x18b43bc877b0cde) (w 0xd8c3c187770d06 0x8c63e282310efa 0x226a143c2870495 0x373433547c58b6a))))) (q (q (q (q (w 0x2c5420f85609167 0x7e43168818924b 0xe94081848a9033 0x28ce08187bc92df) (w 0x3126d1c43f0bb9 0xe46174dcd810e 0x40c3da81850cda 0xc5419488129c53)) (q (w 0x2b442ac4e2b8462 0x19b430c863f1bd6 0x2b463168d930b4a 0x364e28c81cf12a1) (w 0x16d411a886f11bd 0x1814432867106d6 0x6a46fc62d1bfa 0x377432581a90782))) (q (q (w 0x132a0d4c3590cd6 0x16246d144cb88d2 0x22c22c4cbfd07be 0x22c60e287c9073e) (w 0x1a743dd85bf0b11 0xbbc17982cd0386 0x11a452987169b47 0x377620e8495104a)) (q (w 0x8c26fec4030751 0x6a439e4e2d862a 0xdac1bd837501ee 0xd8c714838f0f7a) (w 0x88411287b70d06 0x6a62b3856b0f32 0x28341b8839b19b9 0x368c2df814519da)))) (q (q (q (w 0x10742c48b3317de 0x1a4c37b85d7088a 0x89608888b1021a 0x22c40d488091bba) (w 0x15ac2b388111016 0x2e5e5cb873c8353 0x40c33980f70b6a 0xdac308863f0f6a)) (q (w 0x36bc700866b0cde 0x1a0c4058da30696 0xbba66ec8110f6e 0xe3a714c34b10f2) (w 0x14646ad8e291356 0x1d43af82bf19ba 0x6a4036841d00f6 0x20440a587b70d06))) (q (q (w 0x116c3e285fe9357 0x1ec4d5875f0582 0x26ae34181a90296 0x16d430880f7172d) (w 0x38043358a330f7a 0x368c2eb834b0b12 0x2044088880b1162 0x35c4154838e8b13)) (q (w 0x356c44287b706c6 0x6a420e85890a32 0x26ac3cc87b70d06 0x192c5b045899022) (w 0x359c2aa8d131357 0x1a0c3cc85890582 0xa043f445898352 0x219402482ef05e2)))))))))) (q (q (q (q (w 0x126443c889b08d6 0x33a23f4c14b092a 0x18540fd89d993b2 0x202c242873d0a32) (w 0x8941cc8e0f0756 0x111450684c107aa 0x20240d48633091e 0xd8c71187990212)) (q (w 0x1fa40ce81450ebe 0x6a640885891012 0x8965b68dbd1c35 0x1edc0d487e98d02) (w 0x16244048e0b0f32 0x8c47158e2d0fe2 0x16260418ce88353 0x1df2519c2cb05dd))) (q (q (w 0x6a611881a9062a 0xc2c5148d731409 0x44c43a8a2f0766 0x16d464c8a2e8463) (w 0x44c07881131806 0xc2e235849481e3 0x1b403a8875985a 0x31741848a0504f2)) (q (w 0x1ffa517c1130592 0x28bc11880f10ad6 0x2f52078c5410412 0x3c4118c36f10ea) (w 0x44c502806d00ea 0x3c62a081a90412 0x2f5443acd7f1135 0x3dc3a94b97920e)))) (q (q (q (w 0x228c55c8a2e9807 0x1f6a55cc1130592 0x3c45028ab91b66 0x256a078c1a90a82) (w 0x8c45fa495b81ee 0x44c5cb42318226 0x1e143e48c2c9573 0x19cc2d4804b04fa)) (q (w 0x221447383071452 0x18fc1048d9106d6 0xd2c335866f065a 0x1ddc17f881f0ee6) (w 0x1504341877b0592 0x34e2514c0f10352 0x2c6c29785b51ab6 0x193401e84850ce2))) (q (w 0x3804308861b0c7e 0x123c260866b0cde 0x207c1a582ff065a 0x6a4078877b1452) (w 0x16fc5b78282972f 0x1a641b7827b148a 0x33b422283530dde 0x1933)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16617114660564635238629881849370001412),(3,10847144930335655264275),(4,138554573168781),(5,136904097587350),(6,220453289377796),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(24,972880883873923205),(26,1040433780048076967),(30,14497235077),(51,144128933447737351),(53,184665178586136583),(70,92369178460297),(71,131956429430928),(90,571993285661066193087746924678),(113,100067639189659),(120,76473081297118850762088468),(122,118209647992979),(128,123709152469145),(140,1992356458997481521156),(143,6641544022998964535348),(146,1008906932113825888),(150,9150409306713055330424),(152,999917878961954963),(158,9187550532977523703905),(187,7010614015760444596366),(190,1067456477390913684),(196,1004390138212679820),(205,8191210140077751648279),(209,16980517069),(210,972895730301067399),(211,633901773749088904825829400738),(212,76473081297118850762326036),(213,68726255132717),(227,10773348923201055662084),(228,88255274414892394825711620),(235,810742502202318980),(236,1026919682631073957),(237,125355601207437),(238,1026919682362613892),(247,10846928735012546469894),(248,10847144907794660253702),(249,10847144912193109417990),(250,59848285192545700758487175),(258,819750800968704134),(259,1035923583082487942),(270,100067437764742),(271,14647106637931078631428),(274,1153060609002324127),(278,77380587593334832286212258),(280,30830818381361840832692228),(282,1071984270166769830),(283,220455974060076),(287,108314513014917),(290,391835709247488007),(292,8188125263),(293,102266259734690),(304,140753394712749),(305,8707894651363545030829),(310,1130540411238801505),(317,30239925592079),(319,1153060609002873020),(322,626465668966365267346869993622),(323,860289795288826018),(326,633901471333153050184327233708),(345,102266461036706),(347,1085469776657326242),(361,14905252968024146075666),(368,837769598330101906),(378,102266796662933),(379,8707908163813707849909),(389,5838651411),(411,441397847553171511),(416,981871590118670476),(418,131957435981998),(420,1022421581635739802),(424,1787976885586771972),(428,139100905914530),(454,67627347927078),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,124804368744580),(468,125358017388676),(482,77380440041898040045920390),(483,126457663250566),(495,224306412503116),(497,923326993851793540),(499,3320801288466613714948),(500,932334193106534532),(502,7584145446),(503,986377388634980484),(504,68723436593188),(505,119860593524899),(508,51132458631176),(524,495443793135919174),(525,140754468946101),(526,7584014415),(528,62568921720526025079791752),(549,508967237542346769),(550,33853465129440271045066768),(559,310776963134562310),(561,9335174030110768922792),(562,68726255394893),(567,1751949738842415122),(573,139103120875667),(595,999917878962077846),(598,3285287),(611,441403896880578610),(612,432396696753373211),(613,50583642497050),(615,1004404982089474194),(632,1008928925903593630),(651,213861857525859),(653,15436906723),(655,37782953708079925550268453),(661,14497275925),(678,508963389318815791),(681,72543814246061062355009672),(682,9335137996365679403184),(685,9076770979995400183955),(687,454893802491289620),(702,56630687752199),(703,62129789599789),(704,558479892791279660),(705,56631426015279),(708,59848063818106017361830023),(716,307042983687456028572718080046),(717,307043285955912527111399260236),(727,1080994217999302828),(728,1135039063399170220),(729,38487470710809),(732,62129319985231),(733,37783101318059662709833774),(743,131957436039342),(744,131407076245678),(747,1842020078028251140),(751,508967235126427693),(761,34088820334630),(762,563012083211083824),(765,222852783928994738480156295172),(777,76472933736684761382043796),(808,138555311210682),(810,563009333827764284),(816,563000534513369133),(839,213856219611140),(840,463901000940683289),(841,216055242866692),(842,218254266122244),(843,9445818460804647608401),(844,213858904293420),(845,222652312633348),(846,224851335888900),(847,9224412492627606724791),(850,3252501),(852,3318037),(854,3173083187703512612868),(855,3350807),(861,3318049),(862,3542180229004751282192),(864,3219749),(865,3252517),(866,2662693),(867,3350821),(868,16949604191293171962596845208933040134),(870,3252519),(871,141303955292256),(873,3350823),(874,216057927548972),(875,213861052039244),(876,217707194990636),(877,216060075294796),(878,222105241501740),(879,224854020571180),(883,53332153065504),(885,3350833),(886,220458121805900),(888,140752589619407),(889,463926291520200745),(890,3187007),(894,3350847),(895,43985163067409),(897,3252549),(898,3318085),(900,3187015),(902,3252551),(903,3318087),(905,222657145061452),(906,1787978535861379090),(907,217709342736460),(908,1801489334743490578),(909,33851952311759398404145168),(910,218259904036963),(911,12282224787),(912,224307217989731),(913,216060880781411),(914,222108194734179),(915,3318109),(918,4575211414528773963852),(919,3689691126247949647876),(921,756685010740740136),(922,1026900988382969956),(923,1134987379439861884),(924,1080944183911415920),(925,963850593599782998),(926,819735405523927094),(932,1035908187637710950),(935,684627416702812184),(936,1008886589873487968),(937,810728206269186100),(940,1153060609002791128),(944,486444288650321940),(949,2535578532576713813183376046538774),(954,9445872502351714492564),(959,1031448572636463213),(964,30829748429675369062522886),(968,17181941941),(973,86871217586308),(978,56630687752233),(982,74357719601440902302277839),(984,123709488234655),(986,1080994217999171732),(988,454900949786730537),(989,18135842856281024290144260),(990,9445872508401712857236),(992,463926290647785513),(994,16039731222),(996,454892702778163205),(998,463893304023654407),(999,508950742452011053),(1000,463901001544704022),(1003,56630687752217),(1007,18135842856281025699545094),(1012,139104395477151),(1017,1117012568181407864),(1022,123616465476733266517180420),(1026,486444289120182308),(1031,8389255239),(1035,8560329705973257527462),(1036,70126220951341721758015622),(1037,77380587633869427754934488),(1038,9445872508401713086612),(1039,32989040254996),(1040,1035926876180766772),(1041,1116972980930379896),(1042,218258896764932),(1046,68725315878991),(1052,88859811120683203371794438),(1057,12818817134),(1061,391858250309730311),(1065,139104060145774),(1066,1116994974048518160),(1067,68726724984891),(1071,6912925778),(1072,1024062),(1073,95118830026900),(1074,679998),(1075,108313439240333),(1076,6912925718),(1077,68725986926624),(1078,2028384578034299038793861311807492),(1079,1071984270166614182),(1080,67077793439806),(1081,1080990366486618164),(1082,8560329629548675391510),(1083,1013432525396541492),(1084,5838888982),(1085,936845491127328910),(1086,16846094484),(1087,1153060608667222164),(1088,34088551882774),(1089,84122774044758),(1090,105014904504479),(1091,60480052568134),(1092,309515537338333352333466976260),(1093,10268639272),(1094,10268098600),(1095,83566507917336),(1096,3624206360),(1097,8053391384),(1098,1024110),(1099,1153060606586691772),(1100,9076811512392851906713),(1101,7382687766),(1102,118757524684936),(1103,12147032088),(1104,8389509182),(1105,30240126828564),(1106,30240126607365),(1107,98966314582056),(1108,10268082216),(1109,97314363203601),(1110,3320765255823988736044),(1111,14497276052),(1112,55528894136325),(1113,633901773859769372568836341857),(1114,7584145470),(1115,77380587593318336726220854),(1116,65591494578024475350147206),(1117,9445872431973909471252),(1118,8302007728899599098006),(1119,745534),(1120,507955),(1121,1013432526134640680),(1122,999919524471029902),(1123,4990067043843388858169645962961063),(1124,8389492796),(1125,32989040255012),(1126,1008928926440472731),(1127,67707742001203571594543246),(1128,9076816018191838306482),(1129,8191210136229192515608),(1130,33854018585810625662386222),(1131,56630687506451),(1132,6912958551),(1133,76171182117838041390874820),(1134,310770916827136005),(1135,1044962119425245271),(1136,103912238432364),(1137,1126021967331868831),(1138,56628540219439),(1139,34088551882790),(1140,454917442998018089),(1141,105015642619928),(1142,454892702644117542),(1143,8389492828),(1144,7584096348),(1145,486444289657053225),(1146,136899398647832),(1147,62128917282848),(1148,633901471333153050184327495884),(1149,140754200363223),(1150,62128916733969),(1151,47834259185683),(1152,508960088904769561),(1153,43985163067417),(1154,896278454763593753),(1155,47833453879321),(1156,67102135280663800927477910),(1157,563017031214809165),(1158,436871705521209361),(1159,563017029805252677),(1160,33539064520742),(1161,51132458647620),(1162,12818792558),(1163,103366643671180),(1164,62128917102660),(1165,53331616120840),(1166,1130506872711053460),(1167,22541666271252),(1168,8707709976289488437393),(1169,103364361855109),(1170,609139043400997663483308130470),(1171,92368640614409),(1172,9335097462319832473764),(1173,1139547611433074904),(1174,138555176222760),(1175,22542136057876),(1176,138555176222774),(1177,563000534983155732),(1178,391858252256043033),(1179,589329282504707861550000816215),(1180,247715573369208839),(1181,1765445692438265902),(1182,9224227824150620070042),(1183,8855256872091256037399),(1184,136903559659574),(1185,117661570228358),(1186,391857152744235033),(1187,30240126844950),(1188,454892702174330888),(1189,14497234965),(1190,103365704056965),(1191,391851654179504150),(1192,1044961022799282309),(1193,22542136057878),(1194,563017031214735452),(1195,238708374114467845),(1196,117661570228391),(1197,12617769107),(1198,623996137076612135549507199131),(1199,8892267487367984693388),(1200,125908578107525),(1201,999903581552361495),(1202,14094467093),(1203,945863677914292274),(1204,454892702174330905),(1205,1126035161940942995),(1206,68725987041312),(1207,14094540933),(1208,463926292795170823),(1209,100615985479827),(1210,76473745654672370307825840),(1211,120409141010580),(1212,122060220588185),(1213,1108009767241474203),(1214,563017031214342189),(1215,113260906021007),(1216,12685000866),(1217,8188207151),(1218,8560320698774472663204),(1219,1044961022799618212),(1220,14496727109),(1221,118761685811348),(1222,59380406312996),(1223,62129655119889),(1224,26391030841369),(1225,495452589698629654),(1226,62127104729096),(1227,8188207207),(1228,1121523316177813670),(1229,103365704056977),(1230,74357239914028594649227462),(1231,9076811514592278274246),(1232,60480052543575),(1233,26391030841361),(1234,563009333827960868),(1235,60480052568151),(1236,3210048751038498021398),(1237,17181941979),(1238,4095641104608263618604),(1239,6912925734),(1240,81369699582022),(1241,62129320009798),(1242,62129655570480),(1243,67627347927110),(1244,9445746394417134698655),(1245,9445818456959042117839),(1246,1153045214363582679),(1247,563017031214735420),(1248,9076870067985173766183),(1249,563012082606833700),(1250,62126970511368),(1251,62126970707985),(1252,71938096822548198350643345),(1253,8389361724),(1254,508966136889974829),(1255,9224227824150620029087),(1256,1108009218291196054),(1257,103366643671188),(1258,9445872513900143747260),(1259,1080981565830127687),(1260,40878466961410820043642674566053109895),(1261,8389533799),(1262,13221101576),(1263,67077793480751),(1264,8892371100950437871782),(1265,8449626707038779580580),(1266,43985028849681),(1267,17248190604),(1268,508963388580618281),(1269,67102135271651103913197713),(1270,9445818464105330507885),(1271,60480052568102),(1272,56631627399206),(1273,463926292795285545),(1274,139100838281325),(1275,8855121781692070961176),(1276,71939277558301698171330705),(1277,8855473062466562695209),(1278,792725353370058887),(1279,9076870068535266418886),(1280,508929300297359377),(1281,454896551270432809),(1282,391843405828882440),(1283,4612194980714644938793),(1284,1026940575633997924),(1285,33853944789819433645621292),(1286,62128917086216),(1287,31131979875570177766735876),(1288,102266460979345),(1289,1787959290313760772),(1290,792713258540826705),(1291,1837530776884428881),(1292,139104060145843),(1293,76473413554700908003229841),(1294,508967237811044429),(1295,9261373529272213880982),(1296,1153060609002479789),(1297,139102919516319),(1298,7932901679850289528979),(1299,47834258939923),(1300,626472621802627697044007608340),(1301,34088551653395),(1302,4501460462632102674469),(1303,30830818381368988665061396),(1304,9445872475962495828130),(1305,32989308690452),(1306,8191210140077483237511),(1307,234198726703366148),(1308,558497487125069900),(1309,26391030824985),(1310,14497235125),(1311,9150589481488032718968),(1312,4169419068205819101221),(1313,1139514067401949264),(1314,3691388975),(1315,62129655382095),(1316,247725470047715335),(1317,130299712094288),(1318,1432212305697226798),(1319,792728651904958600),(1320,779215654939140231),(1321,62129185644621),(1322,14093426709),(1323,62129655570512),(1324,563012082607079492),(1325,68727060865084),(1326,274751466596843564),(1327,140750106263615),(1328,125358419640461),(1329,125356943515816),(1330,15302541493),(1331,563003834994483255),(1332,68725651243067),(1333,15302303785),(1334,68727060865116),(1335,9150611950002508800092),(1336,9150553421901131186296),(1337,8187682863),(1338,401455),(1339,37480832969667857997201452),(1340,13355319304),(1341,37480832969667857997201457),(1342,4132331908230449299472),(1343,486444287844851717),(1344,4612118413474873835580),(1345,71937838568131166416920721),(1346,167681563672652),(1347,247725470584791078),(1348,47832447107091),(1349,2662705),(1350,56631425687559),(1351,59380540940324),(1352,454917440850272261),(1353,59380540940356),(1354,1157525168114761782),(1355,11732678730510846312494),(1356,1153060604975808660),(1357,1080943082923106385),(1358,483383),(1359,454917444944371744),(1360,56631627014151),(1361,14430011540),(1362,67076719501344),(1363,563017030409003053),(1364,234199826416320516),(1365,108312969494662),(1366,53330877554705),(1367,22542538678277),(1368,1837521980321570894),(1369,81917643251765),(1370,14429618245),(1371,454889953395154949),(1372,1044962112981884953),(1373,90712930852872),(1374,6510207008),(1375,1783478784793083936),(1376,14094467253),(1377,14430011573),(1378,1564794),(1379,74356870862035935812698271),(1380,819752446477123600),(1381,14610325770565971460142),(1382,7382483003),(1383,8892262985418564313228),(1384,42041724001886445164454283673897001110),(1385,8892371093253319286929),(1386,855786744209129614),(1387,33853944789827131569438764),(1388,15053047628335000698926),(1389,8892375605650314944687),(1390,981902380337037398),(1391,558497487125069893),(1392,1139540459775164578),(1393,614083549412826601206813065336),(1394,1153054008510218415),(1395,1153054008510218385),(1396,1958010),(1397,5192923330552536312854937966444706),(1398,936845489248256133),(1399,8191250689517163823239),(1400,8523233532201361793186),(1401,1026940575633998021),(1402,16711868564),(1403,563012082606932016),(1404,132503634845858),(1405,6509821969),(1406,14462706768234515324934),(1407,9076798001593969721415),(1408,4501446951832817950743),(1409,74357461274957479163379847),(1410,1080983771162443888),(1411,68726725247067),(1412,609136625549358428175966994566),(1413,508966138433806377),(1414,69823657410009289765077124),(1415,112712559526033),(1416,8892267488468435869836),(1417,6493970066010503446663),(1418,131957436063918),(1419,103366241173668),(1420,68726255534157),(1421,130307430326404),(1422,463901001544548359),(1423,2089231806845254059076751080964100),(1424,56631426162767),(1425,463924644199129120),(1426,13355319364),(1427,9150566960191495512184),(1428,6509764625),(1429,1139548160853377249),(1430,1153060609606951141),(1431,633901773896658357116762423493),(1432,130298906689604),(1433,7584096288),(1434,7010550965365929853073),(1435,508966138030718993),(1436,126458804101254),(1437,53331481591816),(1438,8892375604550803300525),(1439,1085497268072390820),(1440,1121526065091354820),(1441,6752265023136403062824),(1442,1108004270018969750),(1443,1121527164602982497),(1444,47834259185689),(1445,8188207183),(1446,3320805789321354485764),(1447,14497235013),(1448,62127776047141),(1449,15101255828),(1450,62126970576913),(1451,1153054010859307213),(1452,53332421533776),(1453,9224480049372071608498),(1454,68726054076466),(1455,136904298971352),(1456,17181942010),(1457,1153054010859307153),(1458,123709958062161),(1459,8191295734861366812822),(1460,8523368657784919343254),(1461,70126147164355531113824388),(1462,17181941996),(1463,62127776063527),(1464,9076770979996205965462),(1465,7583981647),(1466,1153058409308528856),(1467,14497276057),(1468,1153058409979633880),(1469,9076798002144061571207),(1470,136904097587335),(1471,72846340682231216505757705),(1472,125357547167876),(1473,609139043437913678975786860679),(1474,74357461301979076927676551),(1475,1121528813937500375),(1476,9335137996365948010660),(1477,9076770979996205637767),(1478,1139543212782297220),(1479,17593863946257),(1480,74357129229057803783684231),(1481,14497235097),(1482,1761433),(1483,633901773822830817083759714324),(1484,9445872500152691007636),(1485,8191286718314182787207),(1486,1130525566757953671),(1487,9445872500154570481852),(1488,139103322226904),(1489,68727060881470),(1490,12147966100),(1491,9445818463007429755049),(1492,132506252411088),(1493,14496727187),(1494,123709488251076),(1495,1040457421158686884),(1496,139104999973045),(1497,4990022473165680938140083596443780),(1498,1153060607324987597),(1499,936861434247258248),(1500,1085480221950484616),(1501,136905372795095),(1502,77380144848956864620781744),(1503,77380144848956864486310063),(1504,1117020816129425449),(1505,609136020754362200886062203014),(1506,68725987041360),(1507,9076798003793396162710),(1508,118761350267033),(1509,70126147096801536703266948),(1510,1139543212245655740),(1511,7932955736241568268438),(1512,71335072983970160288530573),(1513,75564874335441879278280851),(1514,47832447107094),(1515,112710277824657),(1516,131957436039345),(1517,27204041026120539034501124),(1518,7969709596305851031687),(1519,3320765255824324354092),(1520,1153058410315186401),(1521,71335183677961894102401192),(1522,596758434119240263244606505128),(1523,8523409190731656716435),(1524,88859848212345678522023959),(1525,8855477612800871088297),(1526,563017031214538822),(1527,436893149017874455),(1528,16980517100),(1529,981897982155882520),(1530,47832917008409),(1531,558479892791304238),(1532,174830737924150),(1533,563017029805056045),(1534,901211),(1535,29319771904421380357472300),(1536,391858251249393671),(1537,810729855536627764),(1538,130298906689572),(1539,436871705521192977),(1540,1013429776952729733),(1541,15235317908),(1542,6510190624),(1543,140750240579633),(1544,139105000063037),(1545,77380144848956866029813934),(1546,756686660008181800),(1547,59928753053766),(1548,3320801288470640820242),(1549,119305065381912),(1550,71939646596776409890603142),(1551,136903760986136),(1552,4990064567963310287404147288637574),(1553,74357498236005668575559814),(1554,1958013),(1555,131957302001805),(1556,131956831281231),(1557,140754468945981),(1558,30829305680793252013326340),(1559,16845930644),(1560,14496079893),(1561,2140029502323630850052),(1562,8302039248048468779060),(1563,74357498236005668643004591),(1564,8412679160296561352741),(1565,596758434119235748101247860910),(1566,161079661477892),(1567,247606143699950350403966746630),(1568,62129789739056),(1569,1008926177124515936),(1570,3320765255821304053764),(1571,53332153065540),(1572,495452587550883862),(1573,56628540252207),(1574,454892702778335252),(1575,1153045214095081625),(1576,15906218132),(1577,432396697558696012),(1578,140754468454576),(1579,5839142991),(1580,283753167957860360),(1581,8560329705974398263431),(1582,391847256133115929),(1583,222657547345936),(1584,4161200166),(1585,9076870067985174806567),(1586,15101255876),(1587,117661570228361),(1588,1121522765952377038),(1589,454892702644117512),(1590,9076870068535266394247),(1591,139103321964720),(1592,74357461319992923332534415),(1593,463904850171043881),(1594,2089231806845364757556692634509333),(1595,62129319977008),(1596,15101255749),(1597,3542036096222341898256),(1598,126457663250575),(1599,5050929127934815293999836757803145),(1600,463901001746030614),(1601,3800421122591875735577),(1602,26391030702085),(1603,463901001410486280),(1604,140750106263677),(1605,16980590828),(1606,7748515264317423296520),(1607,3800484172986658979881),(1608,43985028849689),(1609,56630687957060),(1610,51132458410009),(1611,15101255813),(1612,37480869809096865425539116),(1613,47832447107097),(1614,143617668984422448746939432964),(1615,59847953106113079178043527),(1616,549493036447842323),(1617,2535576056092172229027221800861740),(1618,68726724976693),(1619,309517654139239919536151314476),(1620,91815059841049),(1621,67627347927127),(1622,6107619398),(1623,55531914371117),(1624,108307264380953),(1625,6912925758),(1626,31131795439656287464644612),(1627,30225285519868054475153412),(1628,201764276387884),(1629,30829600855720029130375172),(1630,486445391383273513),(1631,4612194981816908029993),(1632,508963389251969049),(1633,255045269358156281734655688708),(1634,62129320009815),(1635,7382818903),(1636,62129655357488),(1637,810742502202318997),(1638,6644490310),(1639,1783487582295244844),(1640,118478493701241618152095750),(1641,62125561405457),(1642,16980476129),(1643,15369699461),(1644,62129655373895),(1645,224308627095628),(1647,490917101146767368),(1648,98966314598452),(1649,1116991674909917239),(1650,17531453764973553806098438),(1651,138546787041304),(1652,59847953106111429574983815),(1653,8187781179),(1654,499771),(1655,3763586205431351590988),(1656,3689794720588882346055),(1657,302087596051928944325132083250),(1658,1783487578738401321),(1659,27204041017110589860069415),(1660,114903528841233),(1661,123314603001751481291939888),(1662,43985162919943),(1663,47833319546887),(1664,495452588557656105),(1665,9445872508951535845545),(1666,1085497268072390852),(1667,626467786025566774630070681732),(1668,47834259185671),(1669,123157449801782),(1670,981897982156111924),(1671,8388993063),(1672,1153060608935755924),(1673,981897982156128310),(1674,9298172442926566744188),(1675,1035947774888738918),(1676,9445818460806795624559),(1677,43985162870791),(1678,981897982156013608),(1679,3763586205429203845164),(1680,56826228920444157758062646),(1681,6494042131301458346120),(1682,783720904035393691),(1683,9334836216703308955793),(1684,860288145685758111),(1685,279801652587444636142385905670),(1686,9445872504003733766317),(1687,105015642783906),(1688,9334836222201068511380),(1689,10847144917140509089798),(1690,1153060609002422434),(1691,83566373699608),(1693,224859053506566),(1694,8264965591174996852832),(1695,67077793103919),(1696,490925348289396781),(1697,1153054010859307215),(1698,1139543211977195727),(1699,62129655119919),(1700,2619680866042317545476),(1701,15089720408761308700718),(1702,1783460090746355756),(1703,9445818437715709345954),(1704,75264155684703894810968198),(1705,74357793388417197140197542),(1706,62128916701189),(1707,490925898380771374),(1708,4095668111361614233652),(1709,9335097462319832473769),(1710,1116971880478351369),(1711,9150301217023463555192),(1712,74357830281905344559308966),(1713,9150598490336890331256),(1714,9150598493085333971064),(1715,1139543211977072799),(1716,59928551669828),(1717,1139548160853319905),(1718,67627549253702),(1719,1139536611148849264),(1720,1153060608197116066),(1722,279805279438555332391464910852),(1723,614085362469514625425756831864),(1724,1049453073729200270),(1725,98967388880948),(1726,13745371906055),(1727,1044962114592628775),(1728,91812912316438),(1729,62129319895062),(1730,508960090381033489),(1731,8523220018653901873302),(1732,1153054010859258061),(1733,120407194763404),(1734,255033179546521786635035754500),(1735,9933258813),(1736,9445872480911237652642),(1737,1044962122512277637),(1738,558479892791279653),(1739,558480992504234021),(1740,53331011706888),(1741,75264487748623468070289505),(1742,727939572700690847966047551493),(1743,633901773859764866770185715860),(1744,53331481886728),(1746,117661570228367),(1747,53330877685777),(1748,9187527987483609169974),(1749,16710549528),(1750,486444291670319145),(1751,9445872480911237595281),(1752,9445579739237803376799),(1753,391843406902665236),(1754,2292164841303107079818803161399302),(1755,26297125300480679551770628),(1756,16710549556),(1757,189339001193903610257357538590936022603379675090788464),(1759,619042864433931441465327894687),(1760,77380402887170325631746168),(1761,6862963503626974257287),(1762,1153060609606852813),(1763,74357498236005667501695111),(1764,77380144632758791256162463),(1765,77380587593332631719747760),(1766,6494015102006911402117),(1767,77380587588826834210087128),(1768,74961001721437225540026488),(1769,810742502202318983),(1770,71335183677961894102442152),(1771,139104060399804),(1772,67102135271651103913197710),(1773,633901773380113489854272471208),(1774,508962289068720132),(1775,77380144830941916288123055),(1776,8302016714654820188293),(1777,1062963875027648657),(1778,270245118056177705),(1779,9261305957133176791190),(1780,26391030841351),(1781,1130507972356915350),(1782,3209994702895569879044),(1783,999919526551478422),(1784,238718270792957957),(1785,7969682573058819367045),(1786,77380403053821106177958008),(1787,1139547611097522392),(1788,1153045214363582623),(1789,9224371956382669693087),(1790,125358352932996),(1791,9335137995816192188585),(1792,140754468757692),(1793,29139474219027),(1794,47834258939911),(1795,1139547611433074913),(1796,9445872501804441993316),(1798,1013431976446255249),(1799,1769619),(1800,136905304703030),(1801,136904230830134),(1802,9335174025163100127286),(1803,1153060605579772049),(1804,1044961022799708293),(1805,1153060609002553506),(1806,72543961702884874863845396),(1807,1459221261091119108),(1808,76471494575359296878747668),(1809,12617654405),(1810,8191286718314182787217),(1811,8301967182756440096913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2632563,get4 s2632563 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2632563 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2466ec04f0931 0x32643c54d39822e 0x207c12a8b970d02 0x194c51487831146) (w 0x6a4078877b0592 0x14445da8bf29453 0x2e5e3b98df90de2 0xbba64cc67b0976)) (q (w 0x1e142b2826d1856 0x32643c182c9189a 0x1dec0d483290ef2 0x3c60788a290cfa) (w 0x15820d4cd2d1bb5 0x7dc69a4c2b8b9a 0x319c11a4c99835e 0x35142f885e70452))) (q (q (w 0x1552633c56b0a1a 0x250c5798019056e 0x15642ae848b0b8e 0x186430d864d0c96) (w 0x250a6b9c56b0c22 0x15742ac84290036 0x192c24580350746 0x1464308861b0c9a)) (q (w 0x2ba449b4da38ace 0x2b1430c861d0c7e 0x324468e49378c7e 0x61421a809f08a2) (w 0x2b1633785a90a1a 0x186c3258af30915 0x20160df880495d3 0xfcc00d801f0721)))) (q (q (q (w 0x382e1d383a31b7b 0x7c714c3950915 0xfcc00d801515e6 0x38ae0ff8d3495e7) (w 0x38aa716c1f911bd 0x15ac7164e2b835e 0xf541cd8bda9c5b 0x105c5654bdb87ae)) (q (w 0x2b2e24c889b104a 0x20e2717c06d0299 0x13042434e31837e 0x1ef42d48da29c67) (w 0xd8c6d1ccd50cd6 0x38d624783151012 0x1c5c245843f1961 0x1254412846708d2))) (q (q (w 0x109c21685569c6f 0x382c1d3852f158a 0xe6444b84c10f7a 0x186c325848b090e) (w 0xd8c5b6866b1c02 0xcb43168e35091e 0x109e07880e71c6a 0x37fc3358c991ae5)) (q (w 0x123c18a880906c6 0x32663498cd0958b 0xd8c71589370cd5 0x2b141968427126f) (w 0x109e07880e7084e 0x2b16335861b1c65 0x2ccc20e81411c6d 0xd8c5624cd181ce))))) (q (q (q (q (w 0x109c27a80e7091e 0x34bc6d7442781e2 0xd8c0c28c5110ce 0x2b16335861b0916) (w 0xeac297820313b1 0xea41ca8d3d0eca 0xe433689c707a6 0x186c30f83990816)) (q (w 0x130403f8487091a 0x256c0c2862d0f86 0x1f8c1b1883b0f3e 0x39c2478809062a) (w 0x109c340868301e2 0x34f60a383d693b3 0x123459984450732 0x123c3f580e70982))) (q (q (w 0x33460758cd09ae7 0x1ed46978dbb0f4d 0x19b424a8c510212 0x2ca430d84670eda) (w 0xd8c24784c1090e 0xc546b98cd10fa6 0x35ce340868301ce 0x121c0a084670929)) (q (w 0x39c24784c11666 0x1a043418d731022 0x36ee38083a09ae7 0x109c0788d7313b1) (w 0x28342608988884f 0x188c6c349d980fe 0x1ae088806a9ae7 0x33526ffc1111c5d)))) (q (q (q (w 0x2b161b18683158a 0x1f6c56289d90fed 0x39c24787ff062a 0x109c3f887b301e2) (w 0x125414088649c57 0x2b12717cacb1136 0x1a0449b4e3381ce 0x109e21387f11c56)) (q (w 0x192c49bc47311c5 0x337666e8c2c9c57 0xb2408983090412 0x1271acc5d06de) (w 0xcb2002c1bf036e 0x3a407582ff1c6a 0xd8c3418da29c73 0x8c402789069b47))) (q (q (w 0x38e2118c11317aa 0x38ee07884270a82 0x38f6073848f1b45 0x8242a08d550461) (w 0x38f63ff8e3d0fee 0xcb471e856b1571 0x3c421382ff1c76 0xea400783c4884f)) (q (w 0x16744ba8c0b083e 0xaae1558d610b46 0x20721e2c329084d 0x25d633d84bb16ea) (w 0x384a71dc3f30725 0x38dc3ee4e3d92ea 0x226c24c84170632 0x226c43282811596)))))) (q (q (q (q (q (w 0x3842565c541092a 0x3ac56581411666 0x2fc2565c0e71c7a 0x3854459c3631166) (w 0x109c33e8acb0ad2 0x2ae21e2c3c501e2 0x39c1b1867d1b3e 0xf161e280f1084e)) (q (w 0x8b40d381f70555 0x34d42e485690c4e 0x107c57441a78cf2 0xabc3358aeb0bfe) (w 0x69c23181a306c6 0x189c3e18d350b92 0x37dc25d85690cf2 0x8b633c88b2834f))) (q (q (w 0x109c07383c5034e 0x37dc4ba41a781e2 0xdec6d742ab8976 0x19f41b18d27078b) (w 0x2ccc0ce87970eba 0x39c15587f70f66 0xaac11687f69167 0x3c445987ff01ce)) (q (w 0x120d3c1a7084e 0x368c19640058592 0x22ce2248d1a884f 0x38ca4bac4690929) (w 0x39c24784270eee 0x109e0d3878301e2 0x11a47178d490925 0x1a3c35180ec9597)))) (q (q (q (w 0x1ddc71980f08d47 0xdec70d4ae9834e 0xcb401a8c6695d7 0x5c41b08b1b007e) (w 0x19ac3338d6b0916 0x2fcc325847309a6 0x359c33f850d08aa 0x2be42e485fc807f)) (q (w 0x2cac337864d06b2 0x138c2808bf30b46 0x2e5c6b38ae9007e 0x1ddc07880e7091e) (w 0x1e0c213867f034e 0x1644667403f834e 0x33d421f85e30bc2 0xac17641718e2e))) (q (q (w 0xfc3b944278d46 0x94351403f834e 0xe6424a8a0d01a2 0x121c24683b308ce) (w 0x123c22284c11362 0x23fa2c8c4f501ce 0x16443c548ff88d6 0x16460d380f1007e)) (q (w 0x4243aa8d871a4d 0x119c1cc84951b4e 0x1ddc243848d0c46 0x123c260877301ce) (w 0x3c4716877909ea 0x2e343364ae9834e 0x123430d82ed0696 0x1a8c24380230056))))) (q (q (q (q (w 0x13d424784c101ce 0x1df41648d3911fe 0x3c401f859115d2 0xc2a01fc1a70ef6) (w 0x1a8a185c6a30232 0x1594136459181a2 0x19f41b1866b0f7a 0x3c407382ab0f06)) (q (w 0x239a5cbc03f034e 0x2e5a5f9c36f03c2 0xfc1558783045a 0xfe0d380f101ce) (w 0xc5c01f40f181fa 0x268e15189a28557 0x1254234882502e1 0x319e05280c6972f))) (q (q (w 0x1a0c40e86f11c15 0x12f42438473091a 0x3392078c03f01e2 0x2922667c8a311fe) (w 0xb246678a49822e 0x1a8a68dcced199f 0x1d440118d4991fe 0x1e7c1a58d1b12b6)) (q (w 0x33926cfc2c91492 0x368e1648a49153a 0x367c70ac2ed11fe 0xb2409f83270fc6) (w 0x23fc5cb8cdc9b3f 0xdb41b78309083a 0x1a8a5cbc2c9060e 0x2e5e09f8b97022a)))) (q (q (q (w 0x77c1d58c9f0ec9 0x9455783d3138a 0x10c68d8b97005a 0xb2470a879f0246) (w 0x20246cf83270fc6 0x150407887f71076 0x1212078c2ab007e 0xaae1ca81238722)) (q (w 0x6c00a801f07e6 0x1444378875908aa 0x3c45cbc67f097a 0x379c69a4c9f807e) (w 0x35cc1254cdd8cd6 0x26601c80990916 0x186c621840b0915 0x17a42b0866d0782))) (q (q (w 0x80c56886130bd6 0x59466e80990ea2 0x25cc0c2818102c6 0x18b43e1834b01fa) (w 0x20d42c288048133 0x1ee22f4cb2d0cce 0x3112309c8bb14aa 0xe6c5658c571096)) (q (w 0xbcc30682cd005a 0x20160df8a030f72 0x2f8c1328be50309 0x14642ce8b3f0ac6) (w 0x2640ab8805106a 0xbfc2e9813f0a82 0xfc092831b0fc6 0x8f404f48058f3e))))))) (q (q (q (q (q (q (w 0x1d440b9840b0102 0x604246815b08e6 0x2e4c7078031030a 0xc61a5809901fa) (w 0x6fc3dc8c3105e5 0x25ce3f188350133 0x19b4179861b1295 0x158c59f8be5036a)) (q (w 0x201401889730b3a 0xc601f81250636 0x207a092c6df15b1 0x16946e4431b884e) (w 0x109e335866f0c9a 0x1e7c3e188058696 0x2b2e2ce8b3e92e7 0x280c0da8ad1906a))) (q (q (w 0xc9c3f1897305da 0xc440482c90d02 0xc60788c9f007e 0xc43fb8b97007d) (w 0xea4242403181e2 0x2b6607e87bc92e7 0x23ca5f2c2c91405 0x23340cc4a5594aa)) (q (w 0x233605584210322 0x327e3d487d50449 0x2c6a66ec3210f65 0xbd4170848b0022) (w 0x122c07082e085eb 0x2c6c2424d1b8c4a 0x1e826b9c667007a 0x16143ca87a3197a)))) (q (q (q (w 0x27526cfc22d17e2 0x118c6cf49d58c32 0x1f1c65e87ca9b3f 0x2fc421385850f5e) (w 0x29f2116c22d06c6 0x8b46cf4dc984e6 0x18dc6b9422d88c6 0x382a31bc6110c2a)) (q (w 0x340e5968d030c96 0x171c705864b1659 0x2d062ce8b471682 0x17a6309861b0bd1) (w 0x122c6b9c39911e5 0x19ac337861b0b0a 0x39c2f48d9f8696 0xddc70d45e99176))) (q (q (w 0x12f419683779a6a 0x115468e4de78f5e 0x144437887591c5b 0x301459547599bce) (w 0x184c501861b0c16 0x22ec0738d9f037e 0x184c3e383768c27 0x269c34b890286ef)) (q (w 0x1f6c2bb87fb1042 0x186c24246978ff2 0x379e2ce8b6c9b3f 0x113c6a2842d0bf9) (w 0x332e665848a9c6f 0x359c3b94e3d8a7a 0xfcc213879a9c7f 0x390600d8015003e))))) (q (q (q (q (w 0x14a60e0839f0a51 0x1f0c1b184270f3d 0xadc5df824a884f 0x167430c864d1ab6) (w 0x7dc11a42b78ae2 0x250c31286310ad6 0x44007851305c2 0x122c1cc83a90a4a)) (q (w 0x16141a582ef01ce 0x192c2398b2b0cd6 0x3902292c24307ca 0x11542fe4bbf86c6) (w 0xb042928bbf0b46 0x2cac17a86248a4b 0x1e1a17ac64b08e6 0x2c7c71a4b2b934e))) (q (q (w 0x2cac62e80e906da 0xbbc17681c50386 0x2efc2d1866f0696 0x172428d863105ea) (w 0x123c16485250b6a 0x34d41388243172e 0x2bac3cb42f585fe 0x2bac3d045259a6a)) (q (w 0xbd669a852505ea 0xc5417a8363116d 0x18c66b3879885eb 0x22de62e836b18a9) (w 0x340a4b9c03d12e5 0x44c4d442b7856e 0x26a2575c1e71353 0x48a5dfc1e70762)))) (q (q (q (w 0x3cc5da83f30036 0x14446e7861b01fe 0x48e25e881b103a 0x22ec40ec0e71a21) (w 0x186c71e4c55908a 0x199c1b0835d0c32 0x2c1470585a70cde 0x12f43784b059356)) (q (w 0x52c08482849ab7 0x338c4088d2f1c66 0x187433785a90fa6 0x1e2c3f5866b00fe) (w 0x79c4eb89a8850b 0xf042b049a9891e 0x2042671c5cd0402 0x338c42689a90622))) (q (q (w 0x1dd408380f907d2 0x1844326824b050a 0x19bc3358e010b52 0x1fac3e9878b06c6) (w 0x185424541079ab6 0x48e6ad8122850b 0x9fc231861905ed 0xbde2b7859d165a)) (q (w 0x19ac2d1861b12e5 0x14424d4c3630cde 0x186c4b98d67976a 0x25ce4d4881b9036) (w 0x381a4d4c4bb1c11 0x14bc6cf4dcf8c22 0xe52703c66f0cd6 0x371400d8e0987e6)))))) (q (q (q (q (q (w 0x12147078cd70c36 0x381c6e74dc59c16 0x29da6e7c4bb0cd6 0x280c547839b195e) (w 0x29de28a81bf0de6 0x381e22784e90a1d 0x1b72510ca211461 0x212c34d4a3186da)) (q (w 0x217c18188649c87 0x29fa722c9af10d2 0x157c3518b6d0b0a 0x1e8c01f813f0f2a) (w 0xb2417188ff1a72 0x1f2c4028a029c8f 0x201672382c90fce 0x3212724c7af0449))) (q (q (w 0x23fc725c6a317ee 0xb245248bf319da 0x39242af8a031c9b 0x391c402803f027e) (w 0x391416482e30ca6 0x11a42e08a76900b 0x29de42f89a70c1a 0x1b2c5f7843d0db5)) (q (w 0x2fa423485c10ef2 0x21a442f89a7062e 0x391628a87dd0762 0x39142e9865314ed) (w 0xfc18b879894ef 0x89453b82e30f46 0x1f2c18b8ae89c8b 0x18cc53b8e450f6e)))) (q (q (q (w 0x17a43f14a7785c6 0x1e822f4c80514ee 0x17a62f487c7044a 0x892402c7910f2d) (w 0x17a440287910f66 0x17a6082877a844b 0x3852112cde70449 0xac412548058592)) (q (w 0x2b643c8803e8563 0x19ac31f89970fce 0x295445d4a778fd6 0x38744cb884094ab) (w 0x55c514887314aa 0x225c245848501ce 0x19c41b582610b5e 0x19bc2c286330cea))) (q (q (w 0x1e44335863f0c36 0x55e112836314ee 0x265a130c44513b9 0x217a514c8b5149a) (w 0x1faa526c9970c0a 0x36bc54d4a779666 0x19ac31f867506d6 0x53254dc7d309fa)) (q (w 0x24fe03f8311127e 0x2ccc11283631535 0x33b47268cce9537 0x1fac3298805900a) (w 0x2ba619087fe95b3 0x4fc18b881115b2 0x1db41e28d7095b3 0x2b643c5819d0f4e))))) (q (q (q (q (w 0x367c33543c58fa6 0x297e14c8a5e95b3 0x161431f85e30cea 0x367e222866f0cd6) (w 0x385650b86fd1451 0xf1270ec1e707d9 0xd8c0ab82251b3e 0x79c62441579536)) (q (w 0x16142bc8dda878b 0x2a6e3198541136a 0x16dc54d8a5f0ce5 0x16a431f8031106e) (w 0x55c41d866f0cd6 0xf1252fc363044a 0x297c41a43c58b6e 0x16143fb861b14aa))) (q (q (w 0x1f8c5b6879116c2 0x186c530415782ae 0x3f43da81850cda 0x12b437c4a5586c6) (w 0x9e40898a2903de 0x27bc45a889b0772 0x19b2256c5b71366 0x6143da81db123a)) (q (w 0x1f9c01f81db820a 0xd8c52a8779095a 0x13d40ab86810fd6 0x1a040ab44ad8fca) (w 0x28324d9c4f5123b 0x19b2514c077073e 0x26cc52a47b58f6a 0x175e03985d694bf)))) (q (q (q (w 0x221a039c07312ad 0x41450d4887876e 0x2adc53d852c9437 0x7065a6839f0382) (w 0xfc4268c29110d 0x1b9c0ce876d1436 0xffc54748878f16 0x1ffc42681bf0de6)) (q (w 0x6743b68a1b007e 0x297c3c584ad181a 0x16644764a1b9366 0x145454785490c1e) (w 0xfc3ff884d037e 0xa0408988110622 0x22fc5fe8493092a 0x286c0e084690c8e))) (q (q (w 0x297c329878b110e 0x76a0e0c9b3095a 0x27d458541db86c6 0x76c01f87870b6e) (w 0x28e4478459986c6 0x1ca2443c1c10ca6 0xa7414f86490d32 0x13e42f0867109ba)) (q (w 0x194c443843b0b7a 0x388221dc1c1095a 0xfc439836319a2 0x7042cc81db17fa) (w 0x221e25689b314be 0x110c27c83fd1921 0x7042cc88870876 0x7064d984ad14be)))))))) (q (q (q (q (q (q (q (w 0x2ff452181e31c29 0x21042db8c8307da 0xd8c0ed803f0ff2 0x297c0e088450f0a) (w 0x280a0e0c4ad1366 0x1a0453b443b8c1a 0x226a256c4f502ae 0xa042e245998606)) (q (w 0x181443288878ce2 0x4fc4028ae89437 0x298618b8a9494bf 0x24fc01f4a5f94be) (w 0x217c4268a5f0f16 0x1b9c3968469088a 0x12b44d984fd09f6 0x12b632984f502ae))) (q (q (w 0x12b2373c0fd0919 0x80414b44ad981a 0x349c50887330156 0x6040b187af1246) (w 0x1c405e472d86c6 0x1b6434d80a30542 0x1c8c38e87250d42 0x23fc164836d0c1e)) (q (w 0x256c396875b111a 0x191c45f836b0f2a 0x111420e851d08d2 0x6140488a4d0fce) (w 0x13d40ab86810fd6 0xc843ed836301fa 0x1e544668d268123 0x2e4c1b581530147)))) (q (q (q (w 0x1ebc247846710ca 0xe1c05140bd81fa 0x1d6c05e84950212 0x283414c80650172) (w 0x28e420083fd0bc6 0x16d42df83b30122 0xd8c07e8a431362 0x1fac478841d088a)) (q (w 0x123c32987af0d02 0x12b40e084f502ae 0x1ffc4028a608123 0x1a0409f86530642) (w 0x20e414f8bde8147 0x1dc506802f0432 0x293423588650d3a 0x2f638986d107be))) (q (q (w 0x67a150c32119c1 0x271c03b86950d6e 0x28e41fe8cff141a 0x85a350c46908d6) (w 0x1a4c36a8077053e 0x1ad44d1819e8e5b 0x23fc181836d0e5a 0xdc419c860e8e5b)) (q (w 0x1ad435987230dea 0x15e2391c13f033e 0x6d429e853f0a32 0x178c10c83990b0a) (w 0x2016151807d13ca 0xa82432c72d18c1 0x1ad436a8ced05e6 0x1dc432819f0232))))) (q (q (q (q (w 0x16fc14f8211041e 0xff42ee85e3141a 0x124c1d98a390802 0x13e420e86a1092a) (w 0x83e329813f088a 0x2ff4140872d0e45 0x20141078647117e 0x1a8424984950766)) (q (w 0x111427c841d149a 0x147431986530146 0x24409f84ad0382 0x24627a81570d02) (w 0x28e36b86b3033d 0x1c02107c0770429 0x2d3c1e942118d1e 0xa8642f83b108ce))) (q (q (w 0x2044391c4671691 0x213401f8311147a 0x1fac3c5807f0542 0x123c31980910982) (w 0xa8627a81570d02 0xc4451e87230fb9 0x1de466087e7007e 0x1a8465884848e47)) (q (w 0x19b2350c44508ce 0x186c24685570a5e 0x28f408285b50c2a 0xd8c28c803f1486) (w 0x4145e5472d8f0e 0xfa432c57919ae 0xe642428865020a 0xeac3968c9113b2)))) (q (q (q (w 0x107452686a10926 0x1114340865309f2 0x18cc26081570e46 0x70415084f5091e) (w 0x1262048c091095a 0x217c1d8860917d2 0x74e0e9853c8383 0x1c5a150c3270121)) (q (w 0x181423486cd0492 0x1a8a256c85f0382 0x1a045d346a19aaa 0x87e08a821e8e47) (w 0xf541e780290741 0x3ac074869c8e5b 0x1b6c0168da090cb 0x7c403a86cb140a))) (q (q (w 0x13c1d883ad185a 0xc6e164831a927f 0x22d24d1c7770fd1 0x1e2c1f685b70b32) (w 0xb8c01f87871346 0x82469b82a10ee6 0x24fa2ccc2a10122 0x126424a827908d2)) (q (w 0x8245fa8bd511fe 0x16662cc81130122 0x166404882091121 0x24410484ac927f) (w 0x242256cc0d0b32 0x166440689a3862a 0x12b625682a1007e 0xa601380290a59)))))) (q (q (q (q (q (w 0x12b6256831f0121 0xfc40685b71485 0x364421a831f152a 0x20c05288850196) (w 0x256c15f873d14a2 0xd8c3cc875f1c46 0xa8404886530f6e 0x24fc256819d0b32)) (q (w 0xfc3c340919346 0x3ac0748e348543 0x10142018536895b 0x1e14309877a8b33) (w 0x24fe3408b970ef2 0x268e34082250f22 0x268c09f86330659 0x17fc2278e409347))) (q (q (w 0x192c2aa838f0526 0x28841ae841b055e 0x89634082251346 0x1f2a2aac67f0f21) (w 0x1ebc3e387b713e6 0x8963198577044a 0x15de2ce867f16d9 0x16ca112c91d044a)) (q (w 0x379c49f49a38762 0x18cc3ac493f8cfe 0x2be434b47598cfe 0x19ac32683770f66) (w 0x1d6433f863306c6 0x15dc112891d127e 0x89648e8555123a 0x341a131c2631c79)))) (q (q (q (w 0x13044d183991c32 0x20d428983170f06 0x1e944048cc51342 0x16dc3f18633091e) (w 0x331441a43778122 0xddc6808d0a8d2f 0x2441d887e30b6e 0x15e404888371076)) (q (w 0x1faa1bbc633044a 0x8943acc7e7149a 0x293462a87fe923b 0x38e4562880c927f) (w 0x48c45d82a101ce 0x24fc3e587fb1082 0x24741bb82250c66 0xe642338484927f))) (q (q (w 0x144421a83cf10be 0x1e2a4d9c3b1097a 0x2c124ecc9b3149a 0x341a083c633020e) (w 0x144c0f483df1a76 0xfdc20e89a10aa2 0x268c46b89030732 0x41c2db8bfd0762)) (q (w 0x37e43d1410793b2 0x14445da89d99a2e 0x36ca4f2cd5b097a 0x27ce15086331c72) (w 0x103c33782691bb5 0x382c68b85010b4e 0x9a627484e31b8a 0x10d44028e170ed1))))) (q (q (q (q (w 0x9a442687cb0a1a 0x27cc40687a306f2 0x24fc08387fb13ca 0xddc31982250af2) (w 0x1e441bb8683123a 0x2f2a083c3770d06 0x1a0c091422581fe 0x9a6099830e8247)) (q (w 0x2441bbc681084d 0x24434b883a884f 0x38fc17a4501884e 0x1a0418f87770c66) (w 0x1a5e2808107172e 0x2caa091c5010246 0x48c3c2878b0b6e 0xb0445b41238d2e))) (q (q (w 0xbd418a86308a03 0xbd628082e30c66 0x140417a83150f6d 0x140618f852485eb) (w 0xbd4280831f0f65 0x1a042138123020e 0xc54662881085eb 0x44c4c945018fae)) (q (w 0x16dc1d883151016 0x48c0838501108a 0x93c4da412385ea 0x4441dc849885eb) (w 0x14962358a268a03 0x18c61d888d71985 0xee608883b91325 0x174c6b782b71ad5)))) (q (q (q (w 0x264c1818550856f 0x22de65586728d2f 0x41c04883270f05 0xade34082b6923b) (w 0x1a5a49fc327020d 0x24fc3c585b70762 0x41c091891d056e 0x24fe34189b28d2f)) (q (w 0x41c10486971121 0x1e2c2db88b68d2f 0x247415b8697127e 0x340a34bc123020e) (w 0x1a041608723177a 0x360a391c5710b3a 0xc5440448b78226 0x244391883b116e))) (q (q (w 0x22de18a88108e47 0x1a4c21f807507a9 0x9e40f786cb0db6 0x26842a886030ce6) (w 0x16dc20e83b917fa 0xec446b87d7116e 0x1a5c39182b70412 0x2792091c1070246)) (q (w 0x1e1c04888370d06 0x12b451741ef8246 0xc5440642b78412 0xc7c3fd42b7856e) (w 0x7bc0918107056e 0x24452a8782820f 0x69a091c1570d02 0x1a04091813f03b6))))))) (q (q (q (q (q (q (w 0x24f2091c10702ae 0xc84078415786e6 0x2440838783084e 0x4fc18f81a681e3) (w 0x3c6083812301e2 0x48e2ab89590ab1 0xc60488031020d 0x246018855501e1)) (q (w 0x186c2d788970915 0x2a645d8866f04ce 0x3c4018868306ba 0x24601881050122) (w 0x9a2078c27d03e5 0x14d417e41078406 0x186c311866d03df 0xc842608487091a))) (q (q (w 0x244319848f06ba 0x7ce01881050062 0xc41b386830ee9 0xc4082809103e6) (w 0x24614582288063 0x213c0f9ca4d10b1 0x2db2134c67d0d02 0xc464f42b78b0a)) (q (w 0x213c0f9c1f306e7 0x109e01882690656 0x1f8c3f6822d0eb1 0x1e2a256c03104d2) (w 0x1e343c18a4d045a 0x20722aac031177e 0x20dc3c38db3045a 0x12b40188555109e)))) (q (q (q (w 0x12b60188269084e 0x1fec3bd8bbf0fb5 0x7ca213c427095a 0x293440841f38062) (w 0x9a40f9822d0632 0x20f20f9c4270062 0x109c01881f31c26 0x8b618c880c83e7)) (q (w 0x109c01881f3109e 0x7cc6dc880083e7 0x1b820f9c031084e 0x18dc31e44278d32) (w 0x12ec4b944ad8976 0x19fc01887ed0aab 0xc430988468b5f 0x184c4d446378cfe))) (q (q (w 0x7cc2d786370cfe 0x211c66288588b5f 0x15d413484ad0062 0x12b60f980310b5e) (w 0x213c2aac67b0aa9 0x12b60f98031095a 0x7cc25685551001 0xc413487910062)) (q (w 0x9a652a803e83e7 0xdce0f983730f22 0x1a040f981db04d1 0xcac01f41db86e6) (w 0x7cc0ed832304d3 0x11c425884a483b7 0x12b6215819886e7 0x14322d7c5c713fd))))) (q (q (q (q (w 0x8fc24646138d16 0x1a5e33c8b408c6f 0x3272391c0eb0d29 0x138c284475983c2) (w 0x123411284848eeb 0x20762748e0c844b 0x22de2748b670a11 0x2c8248ec3ff0b2d)) (q (w 0xaf4125493d999a 0x12ac27683c6927f 0x284c18449598952 0x3a407589a98eb2) (w 0x7ac4f749b38592 0x155c030820493cb 0x185c4e749ef8ab2 0x1ec0a749cf8c22))) (q (q (w 0x12c4715879c93e7 0x18924ffc50b0062 0xc3a502c1b10366 0xd843374a2180c2) (w 0x1efa2d2c5a5144f 0x39c3b04a3d8062 0x297e34189aa94ab 0x7ce188803f03e5)) (q (w 0x15e2530c68316c1 0xc641c48e0b1c6e 0xd843328e3d0352 0xc4430c831514be) (w 0x1dba0d4c61b0d06 0x34bc6d7838f1156 0x2f342d4884f10b2 0xc40d4866f1b9e)))) (q (q (q (w 0x29843418311007e 0x1f520d4c31503e6 0x6a60d480310632 0xd8c44b86f107e5) (w 0x1a0c3df84b118ca 0x1a0c258897283e7 0x20a471988ba86c3 0x1a0c1b087f50fc2)) (q (w 0x2524139821886c3 0xd82332c1bf00fe 0x297c0d4831103e6 0xdcc0988bb286c3) (w 0x12c464b8dc509ca 0x1d8a098c62f08e2 0x20bc21a8451100a 0x22ae3f08d450a1a))) (q (q (w 0x297c09884e90f39 0x4c418c88ab0d06 0x98a455c68314be 0x199c33786190c36) (w 0x22ac7058add0b4e 0xc440f983610262 0xc540d48a5f0d06 0x60c06f81728263)) (q (w 0x6a627387a882e7 0x14642b081af15e1 0x199e273879a86c3 0xf1a098c3170261) (w 0x3192455c41f0036 0x6c00f83f30722 0x118245dc4571812 0x138445d8b97176a)))))) (q (q (q (q (q (w 0x1a0c627850b0de2 0x22643cd4a5f8972 0x29de273850a94c3 0x287a53dc4e70275) (w 0x16f433b4a1f8c22 0x163c2c38c3e952b 0x2a6e19588009533 0x2b16326835717a5)) (q (w 0x3792574ce0b0909 0x35241854af1869e 0x1c7458084948617 0xa042dd86d9098a) (w 0x21844cb8a9d0b7a 0x2c062c78641112a 0x153a582c4d507bd 0x2a840a680470092))) (q (q (w 0x2a860828b528a9f 0x2c861c983950949 0x27fa595c4491009 0x110c50e49ff89c6) (w 0x28762b2853a8887 0x1fd25a0c9810309 0x1a145bc4b498062 0x2d9e2b78b6a969f)) (q (w 0x9040d78d9b1331 0x6bc00c8c2296d7 0xff44894ba78366 0x6cc0d685389227) (w 0x2ece18188689763 0x4ac4bc8b390955 0x4ae25a84710c5e 0x6cc0d6859d0a79)))) (q (q (q (w 0x2ce619387ae92f3 0x2ef60f683b50aa1 0x12b25e5c3270eed 0x644ac83c70946) (w 0x2ba2251c4710a82 0x128c25384eb09da 0xc9c3998c7306d6 0x4c3bb84b508e2)) (q (w 0x2ce2251c019003a 0x1ddc25187350f82 0x220c00c801d0026 0x64009801d0e76) (w 0x1cca251c7930eee 0x4c00e8bcb0f4a 0xf1a251c4a30032 0xde43cd44ad883e))) (q (q (w 0x64009801d12b3 0x2f4e18b873c9673 0x64009801d0946 0x128e3bb8cdd0eee) (w 0x261e0d981ad130d 0x1dfa604c5390b62 0x1e6a611c1b3035a 0x6c400e8bcf026e)) (q (w 0x30a60d780190026 0x15ec2da8a4b0a79 0x1f2c3168ba70ac2 0x32441d583b10732) (w 0xc543a787331202 0x6bc0d685d3062e 0x4c3df84450366 0x30a418c8019003a))))) (q (q (q (q (w 0x2e9e1d684989497 0x7439e89591495 0x1eba4acc0190026 0x35443ea4a4b8652) (w 0x6bc00c803103b6 0x1f62614c48f0366 0xe7c3e58c2914b2 0x12646ee86090762)) (q (w 0x292a52cc51d092a 0x1d2425183b115d6 0x4c00e85d316d6 0x29643e389590032) (w 0x6b411d8c089497 0x2f43994c098366 0xecc26b8c090ace 0x11a424c84f9075a))) (q (q (w 0x194c43484950f96 0x7400984450ba6 0x2f652c87c70032 0x208c05e80310fb1) (w 0x64009801d1496 0xca45b581da817b 0x1d4a525c0310faa 0x1cd439983210abe)) (q (w 0xc9c00c8013003a 0xb2432b860e94b3 0x1d4c2488cf1103e 0x296428e83211362) (w 0x135c26a86a101fa 0x1f2c52587d909f2 0x45c08a87770946 0x742e980bd0226)))) (q (q (q (w 0x256422280190026 0x2f45ca873a817b 0x195e00c801d0026 0x1afc13c836d0d31) (w 0x5140e38309060e 0x11146488a0d00ea 0x82c0e346a184aa 0x9dc34c86c71222)) (q (w 0x178c2ee87010e0e 0xff40178c230742 0x228c12a86a10732 0xb2428e8445103e) (w 0x2774551420b92b2 0x2c5a350c0e7028e 0x82c3d989dd86b6 0x1d3c59984f90d42))) (q (q (w 0x11140d681b10cae 0x7400980bd0e76 0x109c152420b8032 0x178c2ee8277084f) (w 0x1602525c587069a 0x1f6454e8a430b7e 0x228c1a581c31496 0x1eca521c55f103e)) (q (w 0x6743508a4314ca 0x2ccc23886570e9e 0x2564222820b0e6a 0x7400980bd0e76) (w 0xd8c44b40bd8032 0x28141f586508417 0x11c4123862918d2 0x25661b68acc8caf))))))))) (q (q (q (q (q (q (q (q (w 0x295a521c4450bb9 0x13545834a598b0a 0x7144c687c894cb 0x2c1e0748c32931b) (w 0x2bc40f2834d01d6 0x19944a488cb189a 0x2c5e164807f037e 0x1a2431d89730fb2)) (q (w 0xc6439e80bd0f86 0xcac3a783290e66 0x4c39a83230ea6 0x1a245f08019003a) (w 0x1d225b5c0bd0f86 0x25cc31387d9197e 0x1d4c39984bb16d6 0x7439a83230652))) (q (q (w 0x1f0c34480190026 0x13843284b6b817a 0x11c450282470cae 0x26f40f946578c52) (w 0x1ccc5df873b0cae 0x1d2439e84a30652 0x1a2425d8b750632 0x4c5b580bd0f86)) (q (w 0x27720f9c01d0032 0x381232bc1ad0362 0x3a426c869b08d2 0x33da4eec72701d6) (w 0xf4c4508bfd04f2 0x1fc2ed85d5042e 0x1ccc18b874f1922 0x163412085d317d6)))) (q (q (q (w 0x6cc0d6853d0732 0xc43ec873d0b0a 0x7400981f31046 0xc542bc4a058032) (w 0x2ec4580873d140a 0x197c32e87c70b0a 0x1f6432085d3137e 0x4c0f988230062)) (q (w 0x31ea502c019003a 0xbac10c8a01053a 0x1d4c05e814d0296 0x7400980190cae) (w 0x4243a7873300fe 0x18b41878317062a 0xd3c0d781b11672 0x195c3a98a05069a))) (q (q (w 0x7cc41180310fb2 0x2ce600c801d0026 0x102c433881d07e5 0x1ddc0b284bd091a) (w 0x39c4d981850302 0x8ec5f98ccf0db2 0x3ac118423b8f26 0xc9c3a78b6b945e)) (q (w 0x2ce439e823b0f5e 0x28141a6834f0696 0xc43ec86570ea6 0x7400c81f31046) (w 0x1f2c05e87c30026 0x208c01887d913b6 0x6400e801303e6 0x18ac2388a6083e7))))) (q (q (q (q (w 0x1f0c3bb84a30f96 0x4c0f9873b017a 0x238a11dc019003a 0x11441b98e0b0c22) (w 0x2d541e780210756 0x12c427384850732 0x1cec3d8843508e2 0x6400e801303e6)) (q (w 0x26fa502c0bd0f86 0x2c5c1ea807b1496 0x1f2c31585610756 0x1cd42c385dd0b6e) (w 0x25f40d981af140a 0x1ec458a84350c82 0x8ec3c980bd0f86 0x7cc39d86570ea6))) (q (q (w 0x90400c801d0026 0x12c440d41b38ba6 0x28143e346578a3a 0x6cc3ec86830cae) (w 0x8ec05e87c30f26 0x4c0f9873b0ba6 0x197205ec019003a 0x6ce2c280091b1e)) (q (w 0x18bc09b8379061d 0x2f439e879b0477 0x7cc39d81af0362 0x2f600c801d0026) (w 0x22f20f9c13713d5 0x196a32bc4b9024e 0x16e445647c78b1a 0x9e4301833b04a6)))) (q (q (q (w 0xfb42f089970bba 0x2f4155433b8b6e 0x319462142ab896a 0xf8c1f4839107de) (w 0xcec20084f8917b 0x191c45e84450bba 0x1d2419dc5b7132e 0x284a45ec0bd0c56)) (q (w 0x79c03f8c9111ba 0x1b8c59482a5078a 0x177412986d90daa 0xf162db84451882) (w 0xe4c62184e706e5 0x2f41f183ef07d2 0x53246ec79b117a 0x11144f5c14b0d42))) (q (q (w 0x21b2502c2ab0e9e 0x264410a829f005e 0xc04181810f0216 0x283428e836d140a) (w 0x21b6155874f00fe 0x1c0466c87090775 0xbc29e83a10b0a 0x5041fe8db5036a)) (q (w 0xc443a98b3309f2 0x123c1c88397009a 0x1d3c03f851d017a 0x21b44f5873d088a) (w 0x1fc2228901141a 0x1222436c2ab0e9e 0x12ba4f5c0e70962 0x27ac0a581090cce)))))) (q (q (q (q (q (w 0x1ccc03f886d1886 0xe541c983910ace 0x2f41f183ef07d2 0x150445e82ab0e9e) (w 0x155c14885ce90db 0x26cc67a42918aba 0x6fc2af8213053e 0x1ccc1b68a6b0ea6)) (q (w 0x1d3c0ff81f70e7a 0xa4443687350556 0x2f41c983e9117a 0x27ae0ef85d3072e) (w 0x22f414882210409 0xe5c05e839307d2 0x15ea4f5c9eb0ba6 0xfa445e829110da))) (q (q (w 0x174c1cb80bd0726 0x27ac18c89eb03f2 0x21b418c857a93d7 0xe4c1f488bd0522) (w 0xc542e98397017a 0x1b8c59482a4940b 0x292e2ee82530daa 0x82446e84451882)) (q (w 0x15842e782710b6a 0xaac3a7836d13d6 0x2f41c983e9117a 0x281439e85d3072e) (w 0x281415582e3065a 0x29862598484940b 0x2f41ca8391140a 0x31041b68a4a940b)))) (q (q (q (w 0x1ccc189873d088a 0x173c13885b514d6 0x27ac50287530ac2 0xe5c1c9829110da) (w 0xaac3a788bd0ba6 0xaae46e80bd07d2 0xaac3a480bd0675 0xc4e3bf8a088557)) (q (w 0x1cf219dc2ab0ce9 0x18940ef82d518c2 0x1d242da862b0ac2 0xcec31f88b50cee) (w 0xaac1ca8393072e 0x22d43a4433b817a 0x1cf23bfc2ab0c56 0x15840ef88e7061a))) (q (q (w 0x18fc3a485b50c4a 0x19d445a86770ea6 0xe541c983970676 0xaae05e82ab0efe) (w 0x1d82186c0e70919 0x16c429e433b8b0e 0x9744f1467783ae 0x1dfe25d848484bb)) (q (w 0x189c148863b0909 0xe5c2e98a4d0e92 0x2b741ca83930722 0xfbc1f183e90556) (w 0x1304242486d817a 0x2f415583950722 0x6d418948bd90da 0xc4e17989bf0cba))))) (q (q (q (q (w 0x1cf246ec5b71341 0x2b743998a2f062a 0xfbc1f183e90556 0x122c07389db017a) (w 0xc439b83950722 0xf8c1f482ab15ba 0x21b441180bd07de 0xe4456049e38e9e)) (q (w 0x278c3a980bd072a 0x25428280cc93c7 0x2cac12e8021071e 0x28241a583790cee) (w 0x1d4c19d83130f36 0x121424580e7020a 0xe541c883970ba6 0xaac56e80310e6e))) (q (q (w 0x2f41f783e307d2 0x22f443688230412 0x19044f182090116 0x21b441180310e6e) (w 0xf8c1f482ab15ba 0x36ca12ec0bd07de 0x278c12e873d12ca 0xaac56e83950722)) (q (w 0x2f41f783e307d2 0x12f4373425d8e9e 0xe4407e848a8557 0x97612e80bd072a) (w 0x2dea189c4e516f5 0x181424b433b89c2 0x53422f814e8cef 0x1a2c22d851088bf)))) (q (q (q (w 0x214040873a8dcf 0x22f6074869290db 0x186c2048b2f0c79 0x121c246887f0c2a) (w 0x1d4036863090ff 0x278e1d687128c63 0x3124f5c3bd0b5d 0x14da212c0cd084a)) (q (w 0x2f1a502c56f0b3e 0x3a46164a0989d6 0x2b0611c85ce9497 0x18ac2ab842d0949) (w 0x10a421684a6965f 0x2fae30e80e49673 0x3026036804b0299 0x2c22391c0e90e45))) (q (q (w 0xef44ce4c239b8e 0x1b449c499d8c56 0x205e28c88169273 0xe82614c34d0eb1) (w 0x1a0c4b94c3387ee 0x2f1e2708bc692e7 0x312622786850a0d 0x382a50ec5191439)) (q (w 0x93c1794c4f89d6 0x18cc54d4c5584a2 0x31861d1848c9537 0x31a622b84511a19) (w 0x1d4a64ec4e70f2d 0xbda090c1290242 0x76c52687ff0cf2 0x9a43fd41299006))))))) (q (q (q (q (q (q (w 0x4a619488030252 0x372a134c4591621 0x4bc590467988b2 0x2db2586cb0d026a) (w 0x11c4242803d1636 0x200c64fc67d0966 0x2db2655c1290fea 0x11c424288fb0a5e)) (q (w 0x1fd4401867d0966 0x3432094ccab0252 0x1384655c44f08aa 0x2d7a658c50b0a22) (w 0x36e265fc4b7193a 0x2a6c3bd87db177e 0xca43fd8cbf0fea 0x1fec41089f09537))) (q (q (w 0x1bfc3ae4cbf8ff2 0x23e421a845b0dff 0x32fc4d085b50a92 0x123c5a487db1b12) (w 0x23e63fd87f90a2a 0x170434a8cad0e2d 0x235c58c89a70a52 0x145425e877b1042)) (q (w 0x1fe44b888f90ff6 0x2d2440187fb0fb6 0x161c5854529891e 0x1fe429487ff11f3) (w 0x2d2440187fb0fb6 0x276c3ff4529891e 0x2d2440189718ff6 0x208437f49a7891e)))) (q (q (q (w 0x268237fc43508b6 0x17dc6ea85130b6a 0x21dc28648218c02 0x269c37f88210b3e) (w 0x20043fd87db0a52 0x23841c745299536 0x1dec3eb87f08dff 0x1fec10488a9062a)) (q (w 0x1a2c4d345298a52 0x14a654d88010a52 0x20862dd84d90cb5 0x2386317813713a1) (w 0xcb24d0c42b18f9 0x25c4401813114be 0x269e29487f51536 0x2c2e34584b11961))) (q (q (w 0x174263ec3b507a5 0x269a658c5f7055e 0x14a629487f51616 0x162c4da824f151d) (w 0x26040ff8a828b17 0x2a0e1e181a4934f 0x12641d68a291699 0x26041c74b0b8226)) (q (w 0x33063218b4c997f 0x2efc3fd86391571 0x1f6c195877b1b72 0x2c2a31cc8010652) (w 0x1fe447884d709aa 0x18e45bc8b750ffe 0x36e40948bbf0ff6 0xcac3bd83290fb6))))) (q (q (q (q (w 0x15bc31e46399002 0x32c43004b0b8d0e 0xeac4f887f89963 0x4d427584ab1c16) (w 0x11c40f3879709da 0x330e09a879693e3 0x27c43fd83c30956 0xf407b875316fa)) (q (w 0x18a42388af5090a 0xca43ed86390fea 0xa3231cc8011b72 0x27c64c0835f0b92) (w 0x18ec5df8ab90ff5 0x12fc3fa877b1b72 0x1f6c40086390966 0x5940cb46399af6))) (q (q (w 0x33460b28d0c999b 0x178a66ec2af1301 0x18410e4ce1853e 0x178a030c5570ab2) (w 0x1ffc2c38511086a 0x12ec5ba87f916f2 0x200454d86890252 0x1bfa10ec6390fee)) (q (w 0x21841b5821d0532 0x2de43fc87ff0b0e 0x4a432084bb16ea 0x18e43fb8a9b0d12) (w 0xd441e9421d9002 0x1894268865086a3 0x12ec5af463992f6 0x89625a82248dff)))) (q (q (q (w 0x38425484cd0c49 0x18ac238848701ba 0x18ac4f540e18a32 0x382c2cf8d0493d7) (w 0x5bc5f584d29537 0x11c42418e0b09d6 0x2fae07b848a82df 0x18942e7824305c1)) (q (w 0xf0c2668561034a 0x18ac2388b8b16f6 0x69401e8752834b 0x2ba428c847101c2) (w 0x13b43cb41a588e2 0x11c40d283bd094a 0x4dc19641a58c56 0x133625a86330f2e))) (q (q (w 0x10142b08ac11c79 0x2b0628c80c913fa 0xa645ec8c631321 0x40c3a980a51582) (w 0x343404b848b01ee 0x133425784eb09da 0x1d741d583990f2e 0x1fc4028901141a)) (q (w 0x18ac23886330fb6 0x111425a877b0a32 0x1ffc0d284b10fee 0x126c463855c899b) (w 0x231e2b385190c56 0xb7c1fa88d11a19 0x156438080350e5a 0x1d403685b50d1e)))))) (q (q (q (q (q (w 0x111428e83d50bba 0x72c1d580cf0ffe 0x5bc29b8585175e 0x11c431584af077a) (w 0x1fdc4638797025e 0x1d4c25a877b0962 0x14640d28c5b1b26 0x5ba0d2c4cd0ace)) (q (w 0x2fac0b7c797025e 0x364c3a9847113d6 0x14640d2856318b6 0x3847058bea899b) (w 0x1d4c23889eb099a 0x6942b18c5b1b26 0x382c24444cd8a32 0x11c425a80f301c2))) (q (q (w 0x3860b780e08913 0x75c2cf853b1a1a 0x158c4f5851917c6 0x5be00884cd034a) (w 0x168429b80e11c15 0x158c4f5851902de 0x168466540e1834a 0x158c28c8d050a76)) (q (w 0x93c52286d882df 0x8543f889590e1a 0x80c2da83bb042e 0x27842ab841303be) (w 0xf0c03f83d31922 0xe641d387530086 0x1504238848f02de 0x3842b185190c56)))) (q (q (q (w 0x3860d284cd0fb6 0x4842448b0307dd 0x11c43d983a71c16 0x158c11241218c56) (w 0x5bc25a812082df 0x27ac26680e10ef6 0x12ba070c1a50ac6 0x1a52090c1370c5e)) (q (w 0x6520b7c07500da 0x1b2c69941a5826e 0x1fe2112c309060e 0x27142f185231656) (w 0x1f6c151807d0432 0x1292244c7ff0c66 0x133631484b308e2 0x2c72463c7030e59))) (q (q (w 0x13b46864ac1951a 0x4bc3a94b0389d6 0x13c61f084f0963b 0x19d24f5c56313d5) (w 0x105c1e74887910e 0xeea5c5c4370ce2 0x2ebe1e783d70092 0x22525f5c43709f1)) (q (w 0x272c198865b1ab2 0x22b262dc64110c2 0x162c2a6844312b2 0x2da2221c5b70a2a) (w 0x291453e454d8786 0x1a446438e1d049e 0x2ca4238854d0ff6 0x1fc3cb8135153a))))) (q (q (q (q (w 0xafc22c80ca8b17 0x16240ef83ed0ffe 0x2ca43ae80a50106 0x129c2a68b030ff6) (w 0x1f6c2388797026a 0x2c0c46243ed8b16 0x1d7406584591a1a 0xefc16087971652)) (q (w 0x162602f805700b6 0x15444ac8b6f0789 0x21cc22283150fe2 0x1fec1d585890ffe) (w 0xb1406543c58786 0x10d422387ff0eba 0x1f6c03f83d51202 0x15c02d83ab078a))) (q (q (w 0x162616280cc878b 0x300a2c5c6330439 0x3741c948c58206 0x2e2668b7d0016) (w 0x289206ec1351639 0x954296416d82da 0x160e2c18672899b 0xfb2512cb65079d)) (q (w 0x1dec45788c5078a 0x1bec5fc43ed972a 0xf144624b1d8e26 0xfb43f8862f0956) (w 0x2e543bd88af08e2 0x1ec43cb43c58fee 0xf161e28c650806 0x23121f6c68b1b11)))) (q (q (q (w 0xf1645783c51986 0xefc255c8e31a19 0x2c0c09a84a7173a 0x22bc23888c50f2e) (w 0x2c9425343c5878a 0x7d46928192915f 0x7d609a80a514a2 0x2604055837b0331)) (q (w 0xf143d98aa31172 0x61c06248b9918a 0x374049817f057e 0x1ecc0fa88c51172) (w 0x2ab43ae8797030f 0xf3c1d583d700ca 0x12c43fb8c910fb6 0x7d61e28b950ef6))) (q (q (w 0x33440c94b25956a 0x61c09a80a5077e 0x1ec3ae8b25118a 0x2e543bd879700ca) (w 0x2546e68752964b 0x6640b0888514a2 0x238c68680ad0326 0x1d7425782bf0c22)) (q (w 0xf540ce81090756 0x1ecc592814f0296 0x2e543bd879708e2 0x29461e284b10fee) (w 0x284c1b585f30db1 0xbc12788e50332 0x79c3488c87015a 0x18ac47187fb1a1a)))))))) (q (q (q (q (q (q (w 0x48425787f10c22 0x52c1d5875d0212 0x1f6c03f8903180e 0x11c43cb81f514a2) (w 0x12c43fb8b950ef6 0x25456741f5878a 0x6640b18af9110a 0x17ce05684a10326)) (q (w 0x52c0498065018d 0x24fa063c10901ba 0x24c576893f9622 0x5840b183bf0ea6) (w 0x17cc0638193095e 0x1dec23887b3015a 0x64a528c3c5172a 0x2546c540c7818e))) (q (q (w 0x29405588c50496 0x594471864f018e 0x11c43d98a511a1a 0x1ffc21a8b950ef6) (w 0x7d4223875d088a 0x1e5c1e284b10fee 0x362c2128d0c818f 0x21c07382bf0126)) (q (w 0x376063879701ba 0xcb20fac19d171d 0x4840fa875d01ba 0x11c4084849f0f2e) (w 0x12c43fb8b950ef6 0x334206ec3c50966 0x29460cc8195015a 0x221404a835f0309)))) (q (q (q (w 0x1d743d9879714a2 0x1fdc07380dd03ea 0x2e543bd83c50962 0x13422f4b25818e) (w 0x2d962238aad07aa 0x10dc1b588bf0e2d 0x1e5c1ea86a514a2 0x50c000804d01de)) (q (w 0x17cc25540ef81a2 0x1ffc25786110f2e 0x117c1e98a0d0756 0x2cec5b2875d01de) (w 0x37459281430282 0x1dec23887b3018e 0xf1425887f7172a 0x1ffc20b85ba818f))) (q (q (w 0x116454e889507aa 0x3243f884f709aa 0x7cc32089cb0cba 0x284440182710156) (w 0xd2c1b1898106be 0x5fc0c2879702c6 0x37604b87b3029a 0x3be5ca814f0ef5)) (q (w 0x5843a983a51545 0x117e462809702fe 0x12ae06383c30f2e 0x3140c981631421) (w 0xf1c02d80570f2e 0xf143d9849f0956 0x16e063809707c2 0x2e8c54a84430b35))))) (q (q (q (q (w 0x1fec3ff8873088a 0x24fc0644443917e 0x58c1b5844308b2 0x4d405281930332) (w 0x64e04b83f50f66 0x19403f81870fb5 0x231445c810901ba 0x11c409087f10326)) (q (w 0x12c43fb8b950ef6 0x37602d80c7078a 0x18ac257813508bd 0x11c402d879701ba) (w 0x2ad4556405b818e 0x67403d80ef01ce 0x2e543bd805b0eba 0x16e1e284b10fee))) (q (q (w 0x25c0c28b111301 0x322063c7b3118a 0xb1406380dd814a 0x602063c09708b2) (w 0x2ac0c688c51302 0x245a077c7b3014a 0x61e1568a111302 0xcb43468deb0cd9)) (q (w 0x23141c7808313fa 0x3140c18185031e 0x6363d9818701de 0x276c3fc80e10ff5) (w 0xd8c4018641137e 0x324202818d0696 0x31c3ff80ef030e 0x1d743cb8b03012e)))) (q (q (q (w 0x1fdc02d849d1652 0xf1425984b11002 0x16e5ca877b0f66 0x2bd2063c3a71545) (w 0x11c4259803d0016 0x38603e819e8017 0x22f2077c2930b9d 0x104c49e418d81d6)) (q (w 0xcfc12f8286831f 0x11a42358d2a8327 0x3ac01388a284bf 0xdd456a428792ae) (w 0x14642bd42ad9422 0x85c0ef82350ac2 0x32441e985d90756 0x64219fc07f0412))) (q (q (w 0xb6c0b1830f12fe 0x110e5e8840e878b 0x32e222fc9270295 0x21844438ced0502) (w 0x2fa224ec64117fa 0x12ae24c84930c12 0x136e26f83db09b5 0x137e2f285e70a0d)) (q (w 0x1f4a2cdc25d0e71 0xbc41c40bd817a 0x1b2c38083a10002 0xbf22ecc6db0dae) (w 0x41a1b2c1d106ca 0x90c2e741078c5a 0x17ce2da88428bcb 0x110a39cce0b0a6d)))))) (q (q (q (q (q (w 0x110e206840b080e 0x355a3e9c4730909 0x11c4a748398662 0x16b451348438092) (w 0xe7c01483d68b5b 0x22e63068d088053 0x13ec27e84d517fd 0x34cc18448bd981a)) (q (w 0xe746b448c5860e 0x1b74489869b11de 0x11a41cec5c3135a 0x21841b688ff10be) (w 0xf3a48bc3b10afa 0x107420a8597073e 0xf64651493d8e26 0x1b7c3a186dd127a))) (q (q (w 0x1054014872c87b3 0xf6447789130e26 0xdbc36e87050d36 0x11ac08b839d10c2) (w 0x23bc1fd8c168053 0x33f434a439d9226 0x11ac456893d082a 0x225424c849308d2)) (q (w 0x1b7436f86d90e86 0x24f6140889487b3 0x58c0cb493f90c2 0x255e4bc80bc929f) (w 0x23824bcc5671b25 0xb7c0b648e189ce 0x25fe33d8dce82db 0x16ba1bac3751589)))) (q (q (q (w 0x11dc19d45af8ac6 0x26fe3178ac68677 0x34d244ec4bd1139 0x114445d4a278d02) (w 0xd8631683609177 0x2c32528c3bd165d 0xde40d24ab58c56 0x2b163408e1a834b)) (q (w 0x2caa318c07f0c61 0x5ac0ab4ac78412 0x166a0abc64f1302 0x5940b0816b802a) (w 0x57e0af84ca95ab 0x165a581ccef0c1d 0x221a586c8ef17f6 0x232a592ccdb0e9a))) (q (q (w 0x2cae1a788c904b2 0x1b5c39486411041 0x2a1e54382129043 0x2cbe1998331060d) (w 0x281400d83c10b5d 0x60a2d7c6270a32 0x22144c08a05812a 0x19fc3374b6586f6)) (q (w 0x14444de88ba8cff 0x2da6317880c9177 0x14225c7c4e70f45 0x27625e8c45109ca) (w 0x213c33d84bb0de2 0x19ec5da882b0062 0x20ac018884f0976 0x213c25d867b0a22))))) (q (q (w 0x2f0a4ecc82b0062 0x186c30883e1173a 0x142c5c789d8976b 0x27664ec84b10d06) (w 0x22525c7c3fd0f8d 0x4e45e74bc3882a 0x2fe61ac866c97d3 0x15425fec0310fdd)) (q (w 0xf4a2a8c2790502 0x2e1a5ffc3d51866 0x29dc3d54b878ae6 0x1e3c5df8833096e) (w 0x24b427a86cf0656 0x305e19181289807 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1764713253186938012756388855562244),(3,10847144930335655264275),(4,138554573168781),(5,136904097587362),(6,220453289377796),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(20,20771439004460820119958911227395407895),(24,16979533911),(26,1040433780048076967),(30,14497235077),(31,1139537711398584407),(45,14429880372),(48,74357719601440902302056625),(51,144128933447737351),(53,391835709717291015),(57,238713322386694149),(70,92369178460297),(71,131956429430928),(72,72241877799447149084442760),(76,972833048876195881),(81,3320765255822310834192),(90,571993285661066193087746924678),(94,1966243),(99,125908510998661),(110,7674638255618497020039),(112,1297059234885861385),(113,100067639189659),(119,131957436039359),(120,10847185470978571689990),(122,118209647992979),(128,123709152469145),(131,8523251546600273862791),(140,1992356458997481521156),(143,6641544022998964535348),(144,8191322758108935544991),(145,74357719601440902302318798),(146,33854018585804027250196524),(148,136901278269492),(149,1035946124077375622),(150,9150409306713055330424),(152,16980385975),(158,9187550532977523703905),(171,986391135013683362),(175,10404378038771523207186),(181,8855419053362740609158),(182,968376734893375635),(183,218254735982601),(184,14610330262619115962409),(185,8043627195132495962252),(187,7010614015760444596366),(190,1067456477390913684),(195,797226205157925004),(196,1004390138212679820),(198,1769943792292634630),(199,56630687965263),(201,105016045478050),(205,8191210140077751648279),(209,16980517069),(210,999917327058460826),(211,9335092931777203462169),(212,1117016417613045880),(213,68726255132717),(217,9298240007362243960954),(224,1324114921134669864),(227,10773348923201055662084),(228,88255274414892394825711620),(233,8707894651363544899717),(235,810742502202318980),(236,1026919682631073957),(237,139103523110999),(238,1026919682362613892),(247,71637304308265030409142420),(248,10847144907794660253702),(249,67103315912816914985115793),(250,53327991848977),(258,819750800968704134),(259,1035923583082487942),(261,140754468577477),(263,22542538801157),(264,178671847522308),(270,12080578612),(271,1787976884513071108),(274,118478493705750165850341382),(278,136904633532470),(280,3763527634443584086020),(282,1071984270166769830),(283,220455974060076),(285,968374537145335967),(287,108314513014917),(290,391835709247488007),(292,8188125263),(293,102266259734690),(302,80273342496881),(303,279800746077583395805943111686),(304,108309479432200),(305,584376917884746612275928268968),(308,8892253977669553758348),(310,1130540411238801505),(317,30239925592079),(319,1153060609002873020),(322,16577495188),(323,247727118711201797),(326,633901471333153050184327233708),(328,74357793388417197140459718),(336,9334863232799689334808),(341,15101100185),(342,6530877072654057218190),(344,8892168410377017901201),(345,102266461036706),(347,17181941869),(361,14905252968024146075666),(368,837769598330101906),(378,508966138433347621),(379,9445872513350387933352),(389,391826363130101764),(390,14497120277),(393,74357239914028594649227399),(397,2213857015963320467462),(411,441397847553171511),(413,9076811514592278274183),(415,41211057936378048837096642119146479641),(416,981871590118670476),(418,131957435981998),(420,1022421581635739802),(424,14647106645077568585732),(428,139100905914530),(432,71939609694265668510605484),(434,9335083925129450070164),(441,1108009218291196102),(442,1139513522008613011),(443,139104395984992),(454,67627347927078),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,124804368744580),(462,8389238854),(468,125358017388676),(476,495452589698260999),(482,609128766018722270408799862928),(483,126457663250566),(492,309517956260005348253733601324),(495,224306412503116),(497,923326993851793540),(499,3320801288466613714948),(500,932334193106534532),(502,132506252411085),(503,986377388634980484),(504,68723436593188),(505,119860593524899),(508,51132458631176),(524,495443793135919174),(525,140754468946101),(526,7584014415),(528,62568921720526025079791752),(530,932341889620869256),(531,2140043014223769698320),(541,454909196123938857),(545,8449626711986783191181),(549,508967237542346769),(550,33853465129440271045066768),(559,756683903913345044),(561,9335174030110768922792),(562,68726255394893),(567,1751949738842415122),(573,139103120875667),(580,72542190761415549141811217),(590,37783064393046867654975532),(593,10939588632),(595,999917878962077846),(597,10847149433936289382440),(598,126457864577158),(611,441403896880578610),(612,432396696753373211),(613,50583642497050),(614,486444289657118765),(615,1004404982089474194),(621,191323345518685),(623,8892407134146174632152),(632,123160269267102),(640,56630687506439),(651,213861857525859),(653,15436906723),(655,37782953708079925550268453),(658,5838675987),(660,8560325201822666260532),(661,14497275925),(678,8523368657784918950023),(679,3800484196624749502471),(680,56629546967087),(681,72543814246061062355009672),(682,139104932888801),(685,9076770979995400183955),(687,454893802491289620),(699,139104396026081),(702,56630687752199),(703,62129789599789),(704,558479892791279660),(705,549499634591744047),(708,1085481869137510536),(709,16711581748),(712,108099036849946628),(716,1044961022799651021),(717,131951194325124),(722,140754468872365),(726,140754468577453),(727,75264524642111616764641415),(728,1135039063399170220),(729,38487470710809),(732,62129319985231),(733,37783101318059662709833774),(743,131957436039342),(744,131407076245678),(747,15089828488003660734473),(748,2069053394784036435013763032489992),(751,508967235126427693),(754,131957436039355),(756,83572883357720),(761,16040583293),(762,563012083211083824),(765,222852783928994738480156295172),(777,132506252460240),(792,3800470679780029833225),(795,118759873478789),(796,9298267022916855414939),(808,138555311210682),(810,563009333827764284),(811,1013428126947205273),(816,563000534513369133),(818,454892702577008665),(819,8302039254093500825732),(827,67625804152854),(828,77380587593332631518183569),(831,1139543212715417788),(839,213856219611140),(840,463901000940683289),(841,216055242866692),(842,218254266122244),(843,9335174030110903541857),(844,213858904293420),(845,222652312633348),(846,224851335888900),(847,9224412492627606724791),(848,968317902564565013),(849,108097937136992260),(850,3252501),(852,3318037),(854,3173083187703512612868),(855,3350807),(861,3318049),(862,3542180229004751282192),(864,3219749),(865,3252517),(866,2662693),(867,3350821),(868,16949604191293171962596845208933040134),(870,3252519),(871,141303955292256),(873,3350823),(874,216057927548972),(875,213861052039244),(876,217707194990636),(877,216060075294796),(878,222105241501740),(879,224854020571180),(883,132506252411025),(885,3350833),(886,220458121805900),(888,140752589619407),(889,463926291520200745),(890,3187007),(894,3350847),(895,16711950558),(897,3252549),(898,3318085),(900,3187015),(902,3252551),(903,3318087),(905,222657145061452),(906,1787978535861379090),(907,217709342736460),(908,1801489334743490578),(909,33851952311759398404145168),(910,218259904036963),(911,12282224787),(912,224307217989731),(913,1787958190802116614),(914,222108194734179),(915,3318109),(918,1459221260218761286),(919,3689691126247949647876),(921,756685010740740136),(922,1026900988382969956),(923,1134987379439861884),(924,8707908163813708087502),(925,963850593599782998),(926,819735405523927094),(932,1035908187637710950),(935,684627416702812184),(936,1008886589873487968),(937,810728206269186100),(940,17531453724441157293981700),(944,486444288650321940),(949,2535578532576713813183376046538774),(954,1013430327178821791),(959,136904298873028),(964,30829748429675369062522886),(968,17181941941),(973,86871217586308),(978,56630687752233),(982,74357719601440902302277839),(984,123709488234655),(986,9335178533160573436052),(988,454900949786730537),(989,18135842856281024290144260),(990,9445872508401712857236),(992,463926290647785513),(994,16039731222),(995,563017031214661709),(996,454892702778163205),(998,463893304023654407),(999,508950742452011053),(1000,463901001544704022),(1001,14698610884),(1003,56630687752217),(1007,18135842856281025699545094),(1012,139104395477151),(1017,1117012568181407864),(1022,123616465476733266517180420),(1026,614090803484090946724596883473),(1031,8389255239),(1035,8560329707622524969126),(1036,70126220951341721758015622),(1037,9445872508401713160408),(1038,1013428677306998929),(1039,32989040254996),(1040,309519165517929411003717992494),(1041,1116972980930379896),(1042,218258896764932),(1046,68725315878991),(1052,490926998093725742),(1057,391843405627465735),(1061,391858250309730311),(1065,139104060145774),(1066,1116994974048518160),(1067,68726724984891),(1071,6912925778),(1072,1024062),(1073,95118830026900),(1074,1842001386330562566),(1075,108313439240333),(1076,6912925718),(1077,68725986926624),(1078,7895895594564756512854),(1079,1071984270166614182),(1080,67077793439806),(1081,1080990366486618164),(1082,8560329629548675391510),(1083,1013432525396541492),(1084,5838888982),(1085,936845491127328910),(1086,16846094484),(1087,9445872513350320717972),(1088,34088551882774),(1089,84122774044758),(1090,105014904504479),(1091,1648384541343924302),(1092,309515537338333352333466976260),(1093,10268639272),(1094,10268098600),(1095,83566507917336),(1096,3624206360),(1097,8053391384),(1098,1024110),(1099,1153060606586691772),(1100,9076811512392851906713),(1101,7382687766),(1102,123705327009928),(1103,12147032088),(1104,8389509182),(1105,30240126828564),(1106,30240126607365),(1107,98966314582056),(1108,10268082216),(1109,1035947775090065607),(1110,3320765255823988736044),(1111,8191327264454119915588),(1112,55528894136325),(1113,62127104729095),(1114,7584145470),(1115,8302007724501015715990),(1116,47832447213575),(1117,1153045214162247825),(1118,4612122899480167415840),(1119,745534),(1120,507955),(1121,1013432526134640680),(1122,88859811125191751070040070),(1123,1787984033016807494),(1124,8389492796),(1125,32989040255012),(1126,4543789646985258791548028705710216),(1127,67707742001203571594543246),(1128,9076816018191838306482),(1129,8191210136229192515608),(1130,33854018585810625662386222),(1131,56630687506451),(1132,6912958551),(1133,76171182117838041390874820),(1134,62129319985239),(1135,1044962119425245271),(1136,123709488029855),(1137,1126021967331868831),(1138,56628540219439),(1139,34088551882790),(1140,454917442998018089),(1141,105015642619928),(1142,454892702644117542),(1143,8389492828),(1144,7584096348),(1145,486444289657053225),(1146,136899398647832),(1147,62128917282848),(1148,563012082741321769),(1149,140754200363223),(1150,62128916733969),(1151,5838921747),(1152,508960088904769561),(1153,43985163067417),(1154,896278454763593753),(1155,47833453879321),(1156,67102135280663800927477910),(1157,563017031214809165),(1158,436871705521209361),(1159,563017029805252677),(1160,33539064520742),(1161,6241755206),(1162,12818792558),(1163,4612185974616713781292),(1164,62128917102660),(1165,53331616120840),(1166,13429734148748914237484),(1167,22541666271252),(1168,8707709976289488437393),(1169,103364361855109),(1170,609139043400997663483308130470),(1171,92368640614409),(1172,9335097462319832473764),(1173,1139547611433074904),(1174,138555176222760),(1175,22542136057876),(1176,138555176222774),(1177,563000534983155732),(1178,391858252256043033),(1179,137453853434015),(1180,30238717452295),(1181,1765445692438265902),(1182,8389124143),(1183,1024047),(1184,136903559659574),(1185,117661570228358),(1186,391857152744235033),(1187,30240126844950),(1188,454892702174330888),(1189,14497234965),(1190,103365704056965),(1191,999903583431549070),(1192,1044961022799282309),(1193,22542136057878),(1194,563017031214735452),(1195,139103590449315),(1196,7382458423),(1197,12617769107),(1198,623996137076612135549507199131),(1199,8892267487367984693388),(1200,125908578107525),(1201,999903581552361495),(1202,14094467093),(1203,945863677914292274),(1204,454892702174330905),(1205,1126035161940942995),(1206,68725987041312),(1207,14094540933),(1208,1080990366486732852),(1209,139103523578072),(1210,6107619350),(1211,120409141010580),(1212,127008962322565),(1213,1108009767241474203),(1214,563017031214342189),(1215,1139547610292166844),(1216,12685000866),(1217,8188207151),(1218,8560320698774472663204),(1219,127558718431395),(1220,14496727109),(1221,118761685811348),(1222,486444288650149893),(1223,62129655119889),(1224,26391030841369),(1225,495452589698629654),(1226,62127104729096),(1227,8188207207),(1228,1121523316177813670),(1229,103365704056977),(1230,8523409190731657134287),(1231,9076811514592278274246),(1232,15436669071),(1233,463918594938707993),(1234,563009333827960868),(1235,589329281139617271048737906833),(1236,8052260230318845154708394436870148),(1237,17181941979),(1238,4095641104608263618604),(1239,6912925734),(1240,81369699582022),(1241,982941922646356913473246666773),(1242,62129655570480),(1243,67627347927110),(1244,9445746394417134698655),(1245,9445818456959042117839),(1246,1153045214363582679),(1247,7932955736241568268447),(1248,9076870067985173766183),(1249,563012082606833700),(1250,62126970511368),(1251,62126970707985),(1252,71938096822548198350643345),(1253,8389361724),(1254,508966136889974829),(1255,1112493574183149727),(1256,1108009218291196054),(1257,103366643671188),(1258,9445872508951536099516),(1259,1080981565830127687),(1260,139103657795686),(1261,8389533799),(1262,1002760449472315026431040233493),(1263,67077793480751),(1264,8892371100950437871782),(1265,1824007332947394631),(1266,495452590638030895),(1267,17248190604),(1268,508963388580618281),(1269,1085494519158989007),(1270,9445818464105330507885),(1271,609138438975003871658447847592),(1272,5192920853160968421677525428994210),(1273,17593863929873),(1274,139100838281325),(1275,8855121781692070961176),(1276,71939277558301698171330705),(1277,8855473062466562695209),(1278,792725353370058887),(1279,9445872500154771431545),(1280,508929300297359377),(1281,454896551270432809),(1282,103365704106129),(1283,4612194980714644938793),(1284,9076784491345179041942),(1285,33853944789819433645621292),(1286,62128917086216),(1287,31131979875570177766735876),(1288,102266460979345),(1289,1787959290313760772),(1290,792713258540826705),(1291,1837530776884428881),(1292,139104060145843),(1293,1648379043114541134),(1294,1121523316177797284),(1295,1130522268155822230),(1296,74356280566225577106915463),(1297,139102919516319),(1298,1013431976445132868),(1299,139104395575458),(1300,508962289739964421),(1301,34088551653395),(1302,4501460462632102674469),(1303,30830818381368988665061396),(1304,1819488887765319724),(1305,32989308690452),(1306,8191210140077483237511),(1307,234198726703366148),(1308,558497487125069900),(1309,26391030824985),(1310,139102583545977),(1311,9150589481488032718968),(1312,4169419068205819101221),(1313,62129789829217),(1314,3691388975),(1315,62129655382095),(1316,391843407506776071),(1317,2068937015120757474300021983723524),(1318,7584145495),(1319,792728651904958600),(1320,70126220951342823417462991),(1321,62129185644621),(1322,671095724884533289),(1323,62129655570512),(1324,130299712036944),(1325,68727060865084),(1326,274751466596843564),(1327,139103322169497),(1328,136903627784388),(1329,125356943515816),(1330,68726725288027),(1331,563003834994483255),(1332,68725651243067),(1333,15302303785),(1334,68727060865116),(1335,9150611950002508800092),(1336,9150553421901131186296),(1337,8187682863),(1338,401455),(1339,1153045214162247839),(1340,13355319304),(1341,557140423225784329681402740870),(1342,4132331908230449299472),(1343,486444287844851717),(1344,4612118413474873835580),(1345,1040450275608289415),(1346,167681563672652),(1347,2029367053930694230052),(1348,47832447107091),(1349,2662705),(1350,56631425687559),(1351,59380540940324),(1352,454917440850272261),(1353,59380540940356),(1354,7583948862),(1355,11732678730510846312494),(1356,2535581007850779731441294495596550),(1357,8892371100950639263949),(1358,483383),(1359,454917444944371744),(1360,15101255861),(1361,14430011540),(1362,67076719501344),(1363,563017030409003053),(1364,234199826416320516),(1365,108312969494662),(1366,53330877554705),(1367,22542538678277),(1368,1837521980321570894),(1369,81917643251765),(1370,69823657410009289765150852),(1371,454889953395154949),(1372,1044962112981884953),(1373,90712930852872),(1374,6510207008),(1375,1783478784793083936),(1376,463924641380319239),(1377,14430011573),(1378,139104395706530),(1379,9150666050372171538449),(1380,819752446477123600),(1381,1139543212379906212),(1382,7382483003),(1383,8892262985418564313228),(1384,76473450461723493535613024),(1385,8892371093253319286929),(1386,8855365009064680710278),(1387,33853944789827131569438764),(1388,1153060607324881084),(1389,8892375605650314944687),(1390,981902380337037398),(1391,558497487125069893),(1392,1139540459775164578),(1393,614083549412826601206813065336),(1394,1153054008510218415),(1395,1153054008510218385),(1396,1031444175932506318),(1397,3800421130838347161625),(1398,936845489248256133),(1399,8191250689517163823239),(1400,562979093835259945),(1401,1026940575633997972),(1402,16711868564),(1403,563012082606932016),(1404,132503634845858),(1405,6509821969),(1406,14462706768234515324934),(1407,9076798001593969721415),(1408,37783101318065161274843191),(1409,302088200883787143912926838834),(1410,15053106167432971141196),(1411,143617064521512632635050999812),(1412,609136625549358428175966994566),(1413,1121531563320582360),(1414,901258132033129809413424119861),(1415,112712559526033),(1416,8892267488468435869836),(1417,6493970066010503446663),(1418,131957436063918),(1419,4612140912229879193625),(1420,68726255534157),(1421,130307430326404),(1422,4612091385279905505334),(1423,2089231806845254059076751080964100),(1424,609133602681357510002217107588),(1425,463924644199129120),(1426,1837530227464061004),(1427,9150566960191495512184),(1428,6509764625),(1429,68723168157741),(1430,1153060609606951141),(1431,33539064520726),(1432,130298906689604),(1433,7584096288),(1434,7010550965365929853073),(1435,508966138030718993),(1436,1076479072627450006),(1437,53331481591816),(1438,8892375604550803300525),(1439,1085497268072390820),(1440,95668384465036),(1441,6752265023136403062824),(1442,1108004270018969750),(1443,1121527164602982497),(1444,1139528365549494324),(1445,8188207183),(1446,3320805789321354485764),(1447,1121528813870391512),(1448,62127776047141),(1449,15101255828),(1450,62126970576913),(1451,1153054010859307213),(1452,53332421533776),(1453,9224480049372071608498),(1454,68726054076466),(1455,136904298971352),(1456,17181942010),(1457,1153054010859307153),(1458,860276599941185681),(1459,616566985794377865346520776836),(1460,1112515566226948150),(1461,3763527634444456624153),(1462,17181941996),(1463,62127776063527),(1464,9076770979996205965462),(1465,7583981647),(1466,1153058409308528856),(1467,14497276057),(1468,1153058409979633880),(1469,9076798002144061571207),(1470,136904097587335),(1471,72846340682231216505757705),(1472,125357547167876),(1473,609139043437913678975786860679),(1474,74357461301979076927676551),(1475,1121528813467656361),(1476,9335137996365948010660),(1477,67076719501380),(1478,1139543212782297220),(1479,563017031214538821),(1480,74357129229057803783684231),(1481,14497235097),(1482,1761433),(1483,139104395993241),(1484,9445872500152691007636),(1485,8191286718314182787207),(1486,1130525566757953671),(1487,9445872500154570481852),(1488,139103322226904),(1489,68727060881470),(1490,12147966100),(1491,5839118358),(1492,132506252411088),(1493,14496727187),(1494,123709488251076),(1495,12027736550504988786756),(1496,129757943210147),(1497,463918594603278375),(1498,9261301474976778084557),(1499,936861434247258248),(1500,1085480221950484616),(1501,136905372795095),(1502,60480052191239),(1503,463918594066292761),(1504,1117020816129425449),(1505,8389271631),(1506,68725987041360),(1507,9076811514592278274198),(1508,118761350267033),(1509,11342733336),(1510,1139543212245655740),(1511,7932955736241568268438),(1512,1013428677844263057),(1513,689131016330182710),(1514,47832447107094),(1515,112710277824657),(1516,131957436039345),(1517,250091091976681944363867111428),(1518,7969709596305851031687),(1519,3320765255824324354092),(1520,1153058410315186401),(1521,71335183677961894102401192),(1522,454896551404675113),(1523,8523409190731656716435),(1524,7932955736241568268423),(1525,6510313551),(1526,563017031214538822),(1527,436893149017874455),(1528,16980517100),(1529,30240126918697),(1530,47832917008409),(1531,558479892791304238),(1532,1139548160517324962),(1533,563017029805056045),(1534,756672915240050728),(1535,1459221259547115524),(1536,391858251249393671),(1537,9298280533160209735735),(1538,130298906689572),(1539,436871705521192977),(1540,21442624430087),(1541,15235317908),(1542,6510190624),(1543,140750240579633),(1544,139105000063037),(1545,77380144848956866029813934),(1546,756686660008181800),(1547,16711122996),(1548,3320801288470640820242),(1549,119305065381912),(1550,71939646596776409890603142),(1551,136903760986136),(1552,4990064567963310287404147288637574),(1553,609136625549358428175966994583),(1554,1958013),(1555,131957302001805),(1556,2535452245765937192140834678652932),(1557,74357461319989076585472166),(1558,30829305680793252013326340),(1559,16845930644),(1560,14496079893),(1561,1459221260285812740),(1562,8302039248048468779060),(1563,74357498236005668643004591),(1564,8412679160296561352741),(1565,596758434119235748101247860910),(1566,161079661477892),(1567,247606143699950350403966746630),(1568,62129789739056),(1569,1008926177124515936),(1570,3320765255821304053764),(1571,53332153065540),(1572,9187564039927511056591),(1573,56628540252207),(1574,454892702778335252),(1575,8449613206687204286623),(1576,15906218132),(1577,432396697558696012),(1578,29140346839060),(1579,5839142991),(1580,283753167957860360),(1581,8389361716),(1582,391847256133115929),(1583,222657547345936),(1584,125908578574484),(1586,15101255876),(1587,7674561686727914750087),(1588,8302016732799110881332),(1589,454892702644117512),(1590,9076870068535266394247),(1591,139103321964720),(1592,74357461319992923332534415),(1593,463904850171043881),(1594,2089231806845364757556692634509333),(1595,62129319977008),(1596,15101255749),(1597,3542036096222341898256),(1598,56629412298759),(1599,5050929127934815293999836757803145),(1600,463901001746030614),(1601,3800421122591875735577),(1602,26391030702085),(1603,463901001410486280),(1604,140750106263677),(1605,16980590828),(1606,7748515264317423296520),(1607,3800484172986658979881),(1608,43985028849689),(1609,56630687957060),(1610,51132458410009),(1611,15101255813),(1612,252556090025577527100190015492),(1613,47832447107097),(1614,1013432526134738996),(1615,139104932888791),(1616,549493036447842323),(1618,68726724976693),(1619,309517654139239919536151314476),(1620,91815059841049),(1621,8892344073304956895284),(1622,6107619398),(1623,55531914371117),(1624,77380144848956866030076110),(1625,6912925758),(1626,31131795439656287464644612),(1627,30225285519868054475153412),(1629,30829600855720029130375172),(1630,486445391383273513),(1631,1153025970024071330),(1632,37783470153855347894460420),(1634,62129320009815),(1635,7382818903),(1636,62129655357488),(1638,999919526551478414),(1639,3209994707843976339476),(1641,62125561405457),(1642,16980476129),(1643,15369699461),(1644,62129655373895),(1646,132503836172450),(1647,490917101146767368),(1648,508966136889843753),(1649,9076838540037728886919),(1650,17531453764973553806098438),(1651,138546787041304),(1652,59847953106111429574983815),(1653,8187781179),(1654,499771),(1657,302087596051928944325132083250),(1658,1783487578738401321),(1659,27204041017110589860069415),(1660,114903528841233),(1661,123314603001751481291939888),(1663,47833319546887),(1671,8388993063),(1672,1153060608935755924),(1673,981897982156128310),(1674,9298172442926566744188),(1676,9445818460806795624559),(1677,619044376919470622146894938292),(1678,981897982156013608),(1679,3763586205429203845164),(1680,56826228920444157758062646),(1681,6494042131301458346120),(1683,9334836216703308955793),(1684,860288145685758111),(1685,279801652587444636142385905670),(1686,9445872504003733766317),(1687,105015642783906),(1688,9334836222201068511380),(1689,10847144917140509089798),(1690,1153060609002422434),(1692,47832447205383),(1694,360325355799781397),(1695,67077793103919),(1696,490925348289396781),(1697,1153054010859307215),(1699,62129655119919),(1701,15089720408761308700718),(1702,1783460090746355756),(1703,9445818437715709345954),(1704,75264155684703894810968198),(1705,74357793388417197140197542),(1709,140752589545625),(1710,1116971880478351369),(1711,9150301217023463555192),(1712,74357830281905344559308966),(1713,9150598490336890331256),(1714,9150598493085333971064),(1715,1153060607929024717),(1717,1139548160853319905),(1718,67627549253702),(1720,1153060608197116066),(1721,887268506998317097),(1722,279805279438555332391464910852),(1723,614085362469514625425756831864),(1724,1049453073729200270),(1726,13745371906055),(1727,1044962114592628775),(1728,91812912316438),(1729,62129319895062),(1730,508960090381033489),(1731,8523220018653901873302),(1732,1153054010859258061),(1733,120407194763404),(1734,255033179546521786635035754500),(1735,9933258813),(1738,558479892791279653),(1739,558480992504234021),(1740,53331011706888),(1742,727939572700690847966047551493),(1745,3209981195944777261074),(1746,117661570228367),(1747,53330877685777),(1748,9187527987483609169974),(1749,16710549528),(1750,486444291670319145),(1751,9445872480911237595281),(1752,9445579739237803376799),(1753,391843406902665236),(1755,26297125300480679551770628),(1757,1747451636101980164),(1758,981897982156251268),(1759,619042864433931441465327894687),(1760,77380402887170325631746168),(1761,6862963503626974257287),(1762,9445872502353728045262),(1764,4132331908230315040784),(1768,74961001721437225540026488),(1769,810742502202318983),(1771,139104060399804),(1772,67102135271651103913197710),(1774,508962289068720132),(1775,77380144830941916288123055),(1776,8302016714654820188293),(1777,1062963875027648657),(1780,26391030841351),(1781,1130507972356915350),(1782,3209994702895569879044),(1783,999919526551478422),(1784,238718270792957957),(1785,7969682573058819367045),(1786,77380403053821106177958008),(1787,1139547611097522392),(1788,1153045214363582623),(1789,9224371956382669693087),(1790,125358352932996),(1791,47830903496711),(1792,140754468757692),(1793,29139474219027),(1795,9445818456959042052255),(1796,65894242622850078675615876),(1797,125908712800453),(1799,1769619),(1800,136905304703030),(1801,136904230830134),(1804,1044961022799708293),(1806,62129319632937),(1807,1459221261091119108),(1809,12617654405),(1810,8191286718314182787217),(1811,8301967182756440096913),(1812,7231853341407437701252),(1814,72846082648514208631947304),(1815,504459239197163524),(1816,727939574434689301093657149446),(1821,65894058146399393546289284),(1825,122406949338767741249798148),(1829,2515169837068721618490681435766790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2632563 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1234201847315e5 0x39c28886f1090e 0x305c42482c9189a 0x214427a86cf16ea) (w 0x24c425d892d1806 0x300e0ce87709263 0x38ba60bc5491135 0x17c4674c6390d2)) (q (w 0x10a463882931286 0x250c5844293868a 0x210e0228842868b 0x53a080c4730201) (w 0x1fd22ebc1490bae 0x32bc4644b0980b6 0x135462d4ca38b2a 0x330e47e875c9973))) (q (q (w 0x1a72665c2991881 0x285c03585d7190a 0x316c29285e309ee 0x16fc2de8cb90b76) (w 0x330c15f87db1996 0x2d2440187f5065e 0x8763bd8299043a 0x4440868c85146d)) (q (w 0x1f6c3ae890d180e 0x1dec10e82b31422 0x87614c87f50f66 0x1ffc2f184450ffd) (w 0x24bc27b8c5a942f 0xf4c366802d0956 0x10f43188717169a 0x11a45f78113031e)))) (q (q (q (w 0x1dec42f84990c12 0x123c5a488030762 0x170458e8a808957 0x2d24401839d0fae) (w 0xec42a58469091e 0xc5c3bd454b8c12 0x200402d8b488c63 0x4a64018129146f)) (q (w 0x161c53f806b1551 0x4a4497807f029a 0x14945ed4a819612 0x11144808a29075a) (w 0x4a42c38a6500fe 0x2552514c05b0fea 0x1b4407849559982 0x514089869b042e))) (q (q (w 0x13146568495009a 0x119420a895518a6 0x161c55b85f50bc6 0x1fd409485251452) (w 0x2972078ca8100b6 0xa7414f8a5b19da 0x1dec09480f1082b 0x6ec1cc89c281e3)) (q (w 0x351c6768a5d0556 0x174c50b87f714b6 0x105407881290b0e 0x23e409441bb8252) (w 0xeb448d41bb8376 0x11961d2848c882b 0x1a72158c2bd0561 0x175446442bd9bfe))))) (q (q (q (q (w 0x190444a8b1d110e 0x1c4c3a584d709aa 0x150417f84fd154a 0x200c26b84d50c82) (w 0x23e627d813f007e 0x190447788390cbd 0x13dc40789449073 0x23e449f88611072)) (q (w 0x246e09f803f1006 0x87434689a7071d 0x123c2c587b30ba6 0x22542da837909ea) (w 0x235210ec03f1006 0x135426b821d1236 0x225449f88611072 0x23e40ce875d0f2e))) (q (q (w 0x4fc01f88030a82 0x23e648187da843b 0x15ac0fc886f061d 0x16d424c810911f2) (w 0x22544078bc306d6 0xfc401862d10c2 0x130c655486f827e 0x161420085fd11aa)) (q (w 0xcc442b8af91396 0x16d437e8371065e 0x221c49f88950e9a 0x1ffc34586410f66) (w 0x200c3fb854110c2 0x257a3d9c13f007e 0x21bc3d948f9812a 0x15823d9c2ff0ffe)))) (q (q (q (w 0xfc40183ab184a 0x21be3fc8519027e 0x16cc1ce8cad0bb1 0x30f40e445d980fe) (w 0x22542da833f005e 0x150407885d30a4a 0xfc401807f042a 0x21bc0ef858b027e)) (q (w 0x1f6c07885d90766 0x150417f841d062a 0x4fc01f88030c5a 0x3c6584821d0f66) (w 0x49210ec45b0a11 0xcfe5f589cb19da 0x37ca078c0f10c61 0xfec32d40fb81f6))) (q (q (w 0x353a2ecc4d709f2 0xc5c25546318d02 0x200407887fb0fea 0x217a255c05b0b16) (w 0x1fec18b877b0a96 0x162c40080f10956 0x11dc26888e28a97 0x4dc0ca850d1956)) (q (w 0x1a2c3cb837909ce 0x12ac2a587f50fee 0xc542bc852889a3 0x3c426884ab0fee) (w 0x163c67040f18b16 0x1dc47f82108957 0xeb420a872d1086 0x134640788d48423)))))) (q (q (q (q (q (w 0x16f4294c4ab17bd 0x328c108454b888a 0x10dc30484990052 0x1e9446a8c57075a) (w 0x218454e85d90a96 0x1fd449f88951972 0x1fdc3f8805b0c82 0x28da014c0f10fb6)) (q (w 0xa440142118b16 0x2ae43bd40298422 0x2322108c0f10fe2 0x17642dd8bdf139a) (w 0x32e41b6836f083a 0x19043ff844510c2 0x26ba2a5c0f10fe2 0x22a410847b39766))) (q (q (w 0xa410487fb0ad6 0x1fc4430854b0f66 0x1fd45a4880301e2 0x162c40087f700b6) (w 0x846248860e8053 0xa22a5c4bd0051 0x1fde0148c9d0c26 0x24fc1fa846909a1)) (q (w 0x125424c889510d2 0x200c3cb850d186a 0x1fdc3fa8b490226 0x1fc4014868b0ba6) (w 0x13462c5880101e2 0x16c2398c8d0fe9 0x1d7403d83d70732 0x134421a845b1956)))) (q (q (q (w 0x134607887f10052 0x21da3fbc10f1af9 0x1a2c2a5850b07da 0x1346268877b0052) (w 0x18ac2ab82210ac1 0x1d742da88730912 0x143421a8c690bba 0x16143cb84e71446)) (q (w 0xd8c3418cd51c02 0x200401488031692 0x88626887ff0b16 0x13443ff81bb114d) (w 0x1fe407e8c608377 0x44c3bd854b0376 0xfd44108469092a 0x16fc27a8c35153a))) (q (q (w 0x1fc43cb80290b7a 0x1ffc02d87f501e2 0x662244c22109a2 0x1d74052854b870e) (w 0x142c19387db158e 0x13443ff858b0f2e 0x3cc5d547fb8052 0x1f6a079c0fb0ea6)) (q (w 0x3cc3ae8327158e 0x13443ff858b0ff6 0x47c07f896081e7 0x3ce244879701e6) (w 0x159c3ed894b1b65 0x16d42b082350c2a 0x1fc402d87f50a32 0x3cc3bd8ca901e2))))) (q (q (q (q (w 0x3c43f8805b0fea 0x31a44fc8e0a81e7 0x39c3ae89370916 0x159c3ed8db3158e) (w 0x158411a86110c2a 0x12f43bd8c9b03be 0xa42da851901e6 0x122402d87f50f2e)) (q (w 0x13443ff80f10fe2 0xf2449a40f38b16 0x95430485e30a5a 0x2cbc52e8ca30356) (w 0xa425e877b0226 0x13443ff858714b6 0x1dea08fc0f10fe2 0x297459781130376))) (q (q (w 0x142421a85e3154e 0x1fe452d8587023e 0x3c43f8848901e6 0x1ffc2df82210c82) (w 0xa402d87f509a2 0x25c2079c221112a 0x3ce11080f309a2 0x208402d8cad0fe9)) (q (w 0xeac01484f5073a 0x1ffc2de85bf01e6 0x1fc4430836d09a2 0xa6094889501e2) (w 0x2d8202dc1e1150d 0x3ce1cc80f1985e 0x39c66a858511e6 0x1f842bb8829189a)))) (q (q (q (w 0x47e09888070592 0xe3c513837b0f39 0x1efc1b1811f0582 0x4a61fe890e823f) (w 0x6a0ddc7bf1301 0x5c2110c33b0626 0x191c44343138d2a 0x14642b18b3c8793)) (q (w 0x134625889bc8913 0xcf22bbc5c91391 0xb3e32482cf06da 0x348a19ec8b91491) (w 0x26022c5c981030e 0x26020bcc179166a 0x22144a7475386f6 0x265a3aeca110572))) (q (q (w 0xd6c014477b9ada 0x1e5e2a4890686b7 0x166a03cc07914f9 0x1e23edc10301ee) (w 0x8541298bf31222 0x6fc65e8c8f17ca 0x1684609407983ce 0x1fc61c2888506f6)) (q (w 0x1f823fac38913e1 0x50c10a47f991f6 0x42c0878ce51146 0x79c4738c8106da) (w 0x1ffe27188e28ff7 0x2cac43085d917bd 0x239414148018c82 0xdbc13d85c303d6))))))) (q (q (q (q (q (q (w 0x200e1438a1283d7 0x29a2141ca450505 0x9e46ca4843869a 0x21be1848307165e) (w 0x21ce32c8d730919 0x220418482791b19 0x13b409048778592 0x6542178190914f)) (q (w 0x22a61888028885f 0xf1245cc2cd1941 0x161446448e3939e 0x29c14b490f8696) (w 0x96417940a783fa 0x274a48dc34f1192 0x24de1578af91302 0x209a4a2c0311055))) (q (q (w 0xc4414494f8062 0x24ee36a893a92ab 0x1a1c2e7495f90c2 0x16c61d185b092c3) (w 0x159428c8a1d0a72 0x10c443d497183ae 0x269e11c8b150b9e 0x4f42da88951029)) (q (w 0x5f24d7c5650a32 0x5f6431853904d6 0x2022135c32b0ef9 0x218e5ba8689135e) (w 0x27261e18c230a99 0x218e5ba867d10c5 0x201c4e6c323007d 0x273e43184bf0966)))) (q (q (q (w 0x218e43184bb1011 0x17ea4e9c05f0331 0x309409e45fb81d6 0x26ba09ec5650a32) (w 0x201a431c863139e 0x146470c49af8966 0x3a461f49cf8aca 0xc6443149f185de)) (q (w 0x19ec25b89bc90c7 0x27e6498883e8cf7 0x285e711895b04b9 0xaf607580e90579) (w 0xa24c6c0eb1319 0xc8c3ee85871b5a 0xea43e94a299016 0x115c7118d130fa7))) (q (q (w 0x281c1a58a010ebe 0x12ec34486f10a22 0x28de4058029037e 0x26943b080e710e5) (w 0x260c4564761837e 0x12cc403841d10e7 0x26943b08a6509ae 0x2024503834d069e)) (q (w 0xc8c01481bf146e 0xca43ee8a290c06 0x218c40588110b0e 0x76c64f88069453) (w 0x28a440a88630652 0x4d42a64a2984d6 0xaf615e85d6946f 0x303426a843707be))))) (q (q (q (q (w 0xa22ebc4fb09fa 0x19f46884a4594d6 0x1c4a532c0e71066 0x1b7426b84d5083a) (w 0x1114320898309f2 0x29a620e8b4c9307 0x622514c3191451 0x1ffc00a8b570136)) (q (w 0x15a43428be08313 0x29ae3138e131452 0xeac11a81df1291 0x28a42b4849300fe) (w 0x22542da88631016 0x2eec403494984d6 0x28a42b489491503 0x2a1e19180289293))) (q (q (w 0x3ac62249499292 0x53c4358dff157a 0xdac4304aa780fe 0x6743af8ae71553) (w 0xbb41a58687154e 0x29ac514846b08d2 0x202c0df89490c1a 0x15a45408a8710c6)) (q (w 0x1f72135c26b1452 0xe4a135c26b0652 0xc9401f494981ee 0x37dc43181db097e) (w 0x26bc13588151452 0x28a413588151bee 0x302464c426b8632 0x12fe1d683d8864b)))) (q (q (q (w 0x218e2e383bd0469 0x26be3ca871f0e65 0x3e616c80f905f9 0x56c07d80810729) (w 0x56e3438b7881f7 0x2d3216cc47114c1 0x26362c3898d174e 0x612514c4650029)) (q (w 0xecc24c4a61813a 0x25f46534a6b822e 0x22542df85bd1503 0x111427c84d509ae) (w 0x1e02553c5870c82 0x1a4c57e4ab78656 0x92c048855895fb 0xcac3c14091806a))) (q (q (w 0x2cd63448be09613 0xcac3c54b3d9612 0x2de63b08a069693 0xca43bc8ba78b0e) (w 0x1e1419180290976 0x2d2458485650656 0x2c263138b3d0ad2 0x1e0c59e85650aa9)) (q (w 0x189c58489f90656 0x27bc11c828c8aab 0xd3c614406180c2 0x260a584c2ed13df) (w 0x281c4c1c34f069a 0xa401f878f167b 0x1e2c19487790646 0x2eae195855502b6)))))) (q (q (q (q (q (w 0x10b4218805d11a5 0xe1c11c85cf1aa6 0x273c5ba89711842 0x1e1428c8565168e) (w 0x56c191803f1756 0xca413582ff0c4e 0x1762aa848f0656 0x27343c7813d0aa9)) (q (w 0x18846df413d8656 0x16d41b58061071e 0x189c44a826d10c2 0x1e3c135832905fe) (w 0x1ddc34387f50aaa 0x4f40ed87730656 0x1e2a030c32b0652 0x1e3c2aa8061154e))) (q (q (w 0x4f43c2802903b6 0x17431d83290656 0x2de4014405d8646 0x1742c38c1f0646) (w 0xca419587790f16 0x17464f878080c3 0x184195878f0a3a 0x4f611c897080c3)) (q (w 0x8e42388a510b9d 0x1e042ee858517c6 0x1464194844500ba 0x1e145a385b50aca) (w 0xcac2aa878b00c2 0xcac02e87810966 0x15a45dd40618646 0xcac02e878100c2)))) (q (q (q (w 0x186239848680bb 0x9b62c389890ca9 0x3222aac9851439 0x19565ec85cf052a) (w 0x16ba469c0151c11 0x7ba2d7c5c71c16 0x5aa0f7c6230902 0x11820b5c01f0036)) (q (w 0x3c56a817f0126 0xef46118b3888c3 0x159428c85548903 0x261622083de8aab) (w 0x15624c4c39f0a59 0x234a4e6c55d0526 0x16f42dd48d38036 0x1e741b5819a95ab))) (q (q (w 0x66e16488e70612 0x194c1648a651899 0xca43f0826b1052 0x4fc54382e3034e) (w 0x69c3df87e900ba 0x17409f8a8705c6 0x2a1c17181a70f3a 0x812532c05d027e)) (q (w 0x17344cc821b1ba6 0xb8c13582ff0852 0x25e41a24b39950e 0x2d6a4bcc519001e) (w 0x2b725adc4730c96 0xb845ad87390b4e 0x354400b85cf0486 0x2ce44bc81d70436))))) (q (q (q (q (w 0x9ac17f86271a5a 0x4fc54382e3034e 0x19f42b2851900ba 0x12ec4138697168e) (w 0x2a1c17181a714ca 0x66a10dc05d027e 0x266412581df12f6 0x10b421484310b9a)) (q (w 0x2d1c3df826b0c4e 0xb8c0d384bb104e 0x24a402e813f150e 0x287423e85190aca) (w 0x19aa0cdca650436 0x5c170867d06ae 0x9ac17f8627068a 0x159428c8a8705c6))) (q (q (w 0xd463f8090802f 0x192c5ad80170bca 0x1554494819b15ba 0x209c5a386970436) (w 0x299428c85650976 0xb8c0d386270f7e 0x12cc02e813f150e 0xd60ce814e802f)) (q (w 0x2db456c81031635 0x37dc33e836310fe 0x28dc3cf4091802e 0x19f45ba80908337) (w 0x26a436c4017802e 0x37c1c840918592 0x37e242803d09a6 0xc2210dc0eb1899)))) (q (q (q (w 0xf2170c2c91612 0x1e521a2c4710966 0x4f44b04357989a 0x2d1c5ba89cf0902) (w 0xbfc31385190aca 0x5c54382e304d6 0x4f6259832902b6 0x166c51b83570f41)) (q (w 0xd5e07384710ab6 0x121c1ab83c31291 0x9ac54382c90c4e 0x56c05e832908e2) (w 0x4f61a2813d0966 0x2460858bf30121 0x56e25b868916e9 0xca44e48e0f0ea1))) (q (q (w 0x56c2598471068a 0xbfc31385190aca 0x66c3a8415b84d6 0x11c41a2848701ee) (w 0x37f4288419b8966 0x12dc238877f068a 0x4f40ad819b0d12 0x37f452a848c827b)) (q (w 0x11cc514415b9052 0x161c0ad803d0206 0x1bc43f0882f1052 0xca45a78b750a22) (w 0x5c4198a870976 0x1e720adc689027a 0x254c3f0419b827a 0x6621a2c13d00ba)))))))) (q (q (q (q (q (q (q (w 0x19042da842d122a 0xd1408480171066 0x66c1948c2100b2 0x56c4138b470aca) (w 0x9ac17f8519027a 0x25dc2d743458c4e 0x2c2c5b383578906 0x8044c083450b9e)) (q (w 0x3c3df8a8705c6 0x15940cd83291842 0x4f40ad8827168e 0x189c13582ff0a32) (w 0x2d9c4c08356868b 0x27341abcb0b0b92 0xca4610800f068a 0x9ac17f86270336))) (q (q (w 0x14643df8a8705c6 0x56c4138b470aca 0xb8c1ab419b827a 0x308400787bf150e) (w 0x2d1c2b2879d0652 0x146409e815b104e 0xd16313826b05fe 0x2e0c4b8875d134d)) (q (w 0x3c05283450526 0x1e743b183291842 0x9ac17f8627033a 0x5c54382e300ba) (w 0x2d1c2b285190f7e 0x66c09e815b104e 0xca458b87e082b7 0x5c419826b150e)))) (q (q (q (w 0x4f40ad882900ba 0x56e0c68224827b 0x3c4b882391aa5 0x308454382e3002e) (w 0x146409e848f0aca 0x360413582ff0c4e 0x1b644d98db28337 0xb24089830903c2)) (q (w 0x8961b68c5c83c3 0x782149c6d71b75 0x9ac1648af1044a 0x896543813d00ba) (w 0x4f413585651571 0xca43f2434580ba 0x2632112c225068a 0x2a9c543434589ae))) (q (q (w 0x2cd43f14357844a 0xd5e194862706ae 0x1bc4246840302d5 0x10a60738df90a22) (w 0x1bc40b5845708bd 0x174c0898df90a22 0x1a2431d87950852 0x17409e85d304d6)) (q (w 0x13e2214c3570ada 0x1f8c2228bc5068a 0x44c1ab856d0852 0x17409e8a8704d6) (w 0x3a43ac4345844a 0x2bc410d8c4d069a 0x8941a28a0712d2 0x2a1c135805d0592))))) (q (q (q (q (w 0x6fc07482e0844b 0x44c1648c4d0436 0xb24104819a868b 0x174c1358113150e) (w 0x27e45a3813d00ba 0x8944968017044a 0x2a740b8419b802e 0x25a40f2869512ea)) (q (w 0x3a403f84150436 0x44c19487ef189a 0x27e40cd8849027a 0x9ac1648017044a) (w 0x38ba00bc05d150e 0x15a42b288450436 0x44c16485411572 0x174543813d002e))) (q (q (w 0x15b43f5419b84d6 0x197200bc0170ad2 0x2ae210dc34f1a82 0x174135819b002e) (w 0x2bc40f04017827a 0x139c414405d8592 0x4bc254413d8f42 0x18a44cf419b88f2)) (q (w 0x8962278d1c83c3 0x9ae2738a4d0fc1 0x36621abc2b115d9 0x37ea214c75b124e) (w 0x290a216c47709d6 0x10c63f387eb0b6e 0x33721a1c3430ca1 0x327c3f044798f5e)))) (q (q (q (w 0x120628e87ef03b6 0x1fbc24082f70fc9 0x241c3bc44818d0e 0x1f743fc832b0762) (w 0x1f9c3f2856f0632 0xa32254c687002e 0x1cca146c653184a 0x134e09a812f007a)) (q (w 0x6422aacb290eb5 0x25742aa80ab09a6 0x18d43eb87e108e2 0xd7c4c0828d0c76) (w 0x1a1c3d784790706 0x147428d87e70ca6 0xc8c3ca80170952 0x18cc44983190fba))) (q (q (w 0x1d6a146c4810fc6 0x4245548ae703ea 0x1f8c31988930d0e 0x2fa191c28d0902) (w 0x644223819d0142 0xe140b1875b124e 0x1ebc14c8af9058a 0x1e5414683231912)) (q (w 0x1f8c34386331126 0xbdc4b940a18902 0x347205fc6870976 0x1e546fc83ed1c0e) (w 0x28434384bb051b 0x12ec135850a8143 0x2843f580170fce 0x1f9a135c7950d12)))))) (q (q (q (q (q (w 0x2843f5801713b6 0xd8c665838e85ef 0x1fac33e826b0fc6 0x19cc1b587ef0142) (w 0x1fac00b87e70b6e 0x1614334863f0142 0x1f8c00b843106c6 0x1fbc33e80a104d6)) (q (w 0xb145db40a185ee 0xbde0b0842e84d7 0xc8e04b89fd142d 0xe1603a80eb0295) (w 0xa2218c12f0e65 0x33b44564479913e 0x197c12d893f0bb2 0x2c72240c6410cb6))) (q (q (w 0x27a254c86117be 0xf944bb8d8b06be 0x146e6298a6c89a7 0x156e2df8a750bc1) (w 0x1f9a2b2c6831035 0x18642da85b718da 0x285c33688530c22 0x23f43ad879506c6)) (q (w 0x1ccc11e83568ad3 0x10a43d7871f03e6 0xeac1df841f0856 0xd5e23884ed0242) (w 0x15b60658aed0115 0x21ec06280570959 0x15b2062c9a1012a 0x642256c9a1095a)))) (q (q (q (w 0x1e54442856d82ca 0x17c06584591156 0xb1406284ad00ae 0x4fc3d789a10852) (w 0xeac3bd44ad8756 0x12b63f384ad0fd6 0x22fc44a8281067d 0x12b45f585410902)) (q (w 0x23c447789cb04b6 0x1e541b18a16867f 0xd740ff832c8903 0xd760558631052e) (w 0x289c121837b0b92 0xf0c24087eb058a 0xcfc3f78bfd0fc2 0x10a409f87af0f2a))) (q (q (w 0x2843f683ab095a 0xb141bd835c867f 0x289c3ca85c90486 0x10a409f87af0fd6) (w 0xf0c24087ef0142 0x10a43f78bfd0fc2 0x2843f683ab095a 0x162c09b81788487)) (q (w 0x2b0c50b832d0706 0x29a43f0435d8786 0xe64032807506ba 0x11143ca83cf07aa) (w 0x244c214813f0f5e 0x135405084ad0756 0x2fba1aec33f0486 0x24fc24c88d51786))))) (q (q (q (q (w 0x221a240c7e1112a 0x16be21b86db0e8a 0x1796711895b0e65 0x1d4c049843102f1) (w 0x1e543d785e50b16 0xf0c2d783d500ca 0x190426a835d0902 0x10a419f89130486)) (q (w 0x90e1d584ad0a82 0x31c1d28d8b15e5 0x305219fc0931546 0x1d46db435d8206) (w 0x235436581c08853 0x41401441c18db6 0x10c607e8778820b 0x3122240caa10051))) (q (q (w 0x13b468e44ad89ca 0x18c6306821a8c4f 0x18d604b87af1681 0x58c0c181930321) (w 0x319c06480530562 0x40c07b8733014a 0x25c3d78b110c6a 0x12f407f84648327)) (q (w 0xde42718dee8563 0x89231ac1090f2a 0x896345861316ae 0x2e3c1d98ddd0e5d) (w 0x19042248b5507aa 0x68441286b68c27 0x3ac0748c630c26 0x682309c4f50296)))) (q (q (q (w 0xb2c54c463b8d6a 0x24fc4af834d10ae 0x434089864112fa 0x1f7418880290222) (w 0x29cc2f043118226 0x296c4f846698b7e 0x19044be834d0596 0xf2c3348ded0d2f)) (q (w 0x1b4320897d0932 0x169634085a48daf 0x26d2190c3210051 0x62c5b2472f84b2) (w 0x62e44282b910f6 0x22b441084450955 0x4a421f83d68eb3 0x2c0c06b84968ef7))) (q (q (w 0xf3434a855104be 0x5c448585f50796 0x16fc5398d3f0cd2 0x1dc037841d0c82) (w 0x23cc39088b881af 0x16dc6708a5d0dbe 0x1a54094890b087e 0x16ec46481710eb2)) (q (w 0x1bc20e864101ae 0x1be41b840d780ee 0x12ac36c8237043e 0x218449f84950796) (w 0x1dc06b84690926 0x97e17e802881af 0xa217cc2f90051 0xc7c01442fb85f6))))))) (q (q (q (q (q (q (w 0xb5616a802885fb 0xa216bc2d70051 0x74401441cd839a 0x7560ea802883a3) (w 0x75a18fc2e30659 0xb8c0ee41d785c6 0x76617181d883bb 0xa2196c3670051)) (q (w 0xb8c07143678836 0x3d607a802881c7 0xa21e6cac30051 0xb8c231441b974a) (w 0x1d663c8802888c7 0x346a0d3c2e3034d 0xb8c150477f85c6 0x98e17182628543))) (q (q (w 0xfa3c8ca630051 0xb8c221403f85c6 0xd961b2802885c7 0xa2080c1010051) (w 0x122401440f981f2 0xa60f780288887 0xf520f7c2a30431 0x52a244cbc3101e)) (q (w 0x18cc56347f99426 0x27041ea48578ba6 0x6dc179487b842e 0xe244f688c890ff) (w 0xb8c61c43898696 0x58c51d81830692 0xe241c7829915f2 0x13cc44a83790b6a)))) (q (q (q (w 0xf841f28b5708aa 0xc5c3c081311066 0x1a2c3df83150fc2 0x17142a48bfe85c7) (w 0x1b7c20887070e9a 0x55c0de81b715ba 0x28ec10b8c6b065e 0xe3c14c8af9055e)) (q (w 0xdac14085b50712 0x4c44198861112a 0x1f8418b878100fe 0x1efc171868b062a) (w 0x199445642af905e 0x197c5fd834d15ae 0x4a42618c5311de 0x240c6488add101e))) (q (q (w 0xb8c1578435089e 0xc543c087e10c82 0x20cc41784f5062e 0x20ca157c8a90262) (w 0xdac08f82e390c2 0x47e17e882f0d16 0x47c1c7836305c5 0x20bc3f082c10d16)) (q (w 0x15ac59f87f485c7 0xdb42c28b1f1056 0x9c41718b2b1192 0x6d401580e90376) (w 0xd8c465881f1066 0x1efc08f838f0696 0xb2441782c10d16 0x1f84193878105fa))))) (q (q (q (q (w 0xc7a08fc2af100e 0x47c10482af0c66 0xc22157c13f0377 0x1d8a048c2c90122) (w 0x43c6728daf1402 0xc241b5836d0216 0xd8c16487bf11ce 0x32f44148463105e)) (q (w 0x79c5438b6d0b0a 0x20ac19487e11282 0x3392171c67d002e 0x9d46a6438986da) (w 0x20cc19487e115e2 0x250454382c905c6 0x20ac0de8a1318e6 0x2a1c19487e1002e))) (q (q (w 0xca43f086911282 0x85c4a080171056 0x1fc00b882b03ce 0xb8e4a083290fc2) (w 0xdb417880eb163d 0xb244738bf30712 0x118e087810b03ce 0x20ac0f382e30611)) (q (w 0x1f844a082c9002e 0x37c2171ca870652 0xdb404844f381d6 0x2460de81b711ce) (w 0x11cc0808ab3090d 0xe2c3784101897a 0x12f4630816b097a 0x201c40f80e70ba6)))) (q (q (q (w 0x159441945c5862e 0x174c25e882904da 0xc5c403881f01ce 0x224e3418b988acb) (w 0x15e416785411a3d 0x1a8c29c8bf301a6 0xc9c30785850fc2 0x10c3208b2b1192)) (q (w 0x119c30f84750e76 0x20cc24683a7090e 0x159428e85c51126 0x39c17681b50056) (w 0x12f431982c9103e 0x174c3c08317100e 0x201c08087810642 0x5aa080c781062e))) (q (q (w 0x15963418b9f0de2 0x15e6258847115d1 0x12622e2c68b1371 0x228243acbd510ea) (w 0x135456b489397be 0x197c32e824909ae 0x94c464489f8c82 0x84e0db834f0426)) (q (w 0x19fc64b8b8d18c9 0x1a54606871684a7 0x339a33fc0eb0282 0x238440a48f38062) (w 0x20fc485c7ab1066 0x1bc444b8dbc922b 0x325c1ac8683137a 0x201c3db84b118ca)))))) (q (q (q (q (q (w 0x102442949298262 0x2dc45048c43090a 0x4dc238862f06b2 0xc543f143598f86) (w 0xd6425a87831322 0x24a4413879f1012 0x26445fe4359922a 0xc440a831511e6)) (q (w 0x3044177435986b2 0xd62204c2c70c3a 0xdbc13a82790502 0x2154527427584e2) (w 0x337a11ec23d0ede 0x2b1c4174359836e 0xb8c55b47c38c66 0x24a6200859691e7))) (q (q (w 0x239a496c8f31061 0x17844a4c27d0502 0x6fc494495d853a 0x24a611783f1194a) (w 0x1e3a4b0c8a31029 0x11cc46949719806 0x17c51048d388ea 0x26361008d6080bf)) (q (w 0x226c407854911a9 0x135c26a8c9b120e 0x44c43088ef06de 0x241c60b82309333) (w 0x3ac4d3c1131936 0x26d6082848c9353 0x1a524dccced0b01 0x158c43a49c181d2)))) (q (q (q (w 0x1f5c58087e70fd6 0x197c45487dd0226 0x1f945fe88c90c82 0x26842a5850a9393) (w 0x139c09386570c56 0x1e5425884711132 0x87610e845e824f 0x1154258868b0a0d)) (q (w 0x113c3d887948a97 0x195c2a58d1c8caf 0x252c10e454b9186 0x11c4084854b09c2) (w 0x87609387790962 0xeac24283991449 0x12c4238854b894e 0x22ba10ec8c3043a))) (q (q (w 0x121406f8399026a 0xd7206fc4710c22 0x115c0b580df16f6 0x1ebc22f87b1086a) (w 0x139c07384b108e2 0x37c084854a81bf 0x1e54258847109ce 0x121c10e81270ef2)) (q (w 0x1d6a06fc4b108e2 0x31941cc8b5517a2 0x1de410e87eb01be 0x142206fc4b1024e) (w 0x49e228879509d2 0x25f4440836d0f11 0xc84084888d128e 0x27140328069113a))))) (q (q (q (q (w 0x190415583991926 0x30c40a5421d8892 0x1de4493831116aa 0x1fac2248669043a) (w 0x2ff432086f10d16 0x49c3ad80df0fc2 0x876345828c824f 0xec445482310fb9)) (q (w 0x52c03a86d70932 0x2ff410e87eb0622 0x10c407380df0fc2 0xd764698486851b) (w 0x49c146848d0806 0x1f946c7826c851b 0x11cc4698e0b0816 0x1fac093848d090e))) (q (q (w 0x37c3f08bfd043a 0x3f4188877884db 0x146c2348431892a 0x8743f5841d09ea) (w 0x9b406f87e117fa 0x2ba4233843088bf 0xfd41f2845f0fca 0x2ff410e87eb024e)) (q (w 0x9b613680df0fc2 0x9b40b587750f29 0x49e146821d024e 0x68421f84290299) (w 0x163c35d898f0bc6 0x7c43c486d104a2 0x107444a85bf1936 0x8760898b2f0fae)))) (q (q (q (w 0x1e4449b84431b61 0x1fac18f868b020a 0x13d431987af043a 0x1f5c3f38bfd0696) (w 0x1de406f87e10fba 0x1f745358127097a 0x53210ec0df0fc2 0xe1463186d70c26)) (q (w 0x2d0c0ca426d97fa 0x138c4bb81650206 0x13a44718af8851b 0x1a2c1128ae7071e) (w 0x9b408483110fd6 0x2ff43d788a9051a 0x12f43bc80df0fc2 0xd2c10e8379024e))) (q (q (w 0x44c1b8421d8f2a 0x2c9423486fd092a 0x25d4410422591aa 0x2ff444a82250622) (w 0x197c20083b1075a 0x1de410e88c90c82 0x49c27a8bfd097a 0xbba136c0df0fc2)) (q (w 0x221c454874b13ba 0x296c4e4428d89ea 0xce43ee828d0d2e 0x190432f840106da) (w 0x12f43bc821d1192 0xecc1d883ad17fa 0xa3609380df0fc2 0x2ff4146893f04d9))))))))) (q (q (q (q (q (q (q (q (w 0x1ca2136c0df0fc2 0x44c26c83710dea 0x2324200893f0932 0x32b427a84bd0ef2) (w 0x190410e865f04da 0x37c3f08bfd024e 0x13d420e8c52824f 0x197c65688c90802)) (q (w 0x1f845fe8641043a 0x38b42fe428d81be 0x314c57c86350822 0x126419785b50fba) (w 0x1a2c0938895153a 0x9b4656828d0fd6 0x197c20085850f5e 0x2ff410e88c90c82))) (q (q (w 0x218427a80df0fc2 0x37e06f87e117fa 0x1f741b883f11151 0x34cc5068c9b005e) (w 0x2d34366816f0dee 0x23c426a87170db6 0x17644308525127e 0x2ff406f87e30c82)) (q (w 0x20e41a6865e824f 0x49c46a84d5044a 0x24fc44a83b10766 0x203c32085d910c2) (w 0x49e06f87e317fa 0x87658e867f05dd 0x22a410e843717dd 0x1f7430684690222)))) (q (q (q (w 0x49c48384930932 0x2ff432085250bb2 0x1a72093c0df0fc6 0x74412f421d8092) (w 0xa36093847884db 0x22420c9c4590325 0x2ff43f1841d1002 0x23543d981c08623)) (q (w 0x1a6c54e86dc8383 0x10540228071111a 0x183423584990436 0xc440e08c57075a) (w 0xa3422384f909aa 0x24fc44a81270ef2 0x1f8c32085d910c2 0x5e219ccbfd01be))) (q (q (w 0x12644bb8d8b0212 0x1ebc20883ad1a3a 0x10a6093877901fa 0x2fec32f83350249) (w 0x11a426a84cb10be 0x1fac0c984290382 0x176449f8895051a 0x1f8c430836b0c82)) (q (w 0xc420e0cbfd01be 0x2ff40e088f109aa 0x37c3f1828d024e 0x49e3ca83390eb6) (w 0x7061ef893f0dbd 0x13543208aa509ae 0x31c02189ae851b 0x3ac07487e50d3a))))) (q (q (q (q (w 0x246c2ca87dd01ce 0x13541ef828d1656 0x1f84464865f09ae 0x1f8c3208aa5024e) (w 0x2a940e0428d81be 0xd3c06f87e30c82 0x1f8c146896d10d6 0x19042ec428d81be)) (q (w 0x22fa188c0df0fc6 0x1cfc56b8699127a 0xce632c859717d6 0x10440cc84eb1a39) (w 0x12a409a80a506d6 0x1f8c26a85e510c2 0x1e5409387e101be 0xd5c68e44298696))) (q (q (w 0x18cc25484c3063e 0x1e5409f81270fc2 0x37c3f18beb069e 0x117e4a486728863) (w 0x1e540c984290861 0x1f8c1a7819d0eb6 0x2d2c456442981be 0x23c4222866909aa)) (q (w 0x37c3f184290fd6 0xa34188834f0c82 0x10a627586268623 0x2b422982430865) (w 0x10a406f87e31a3a 0xc7a218c1270fc2 0x10c40b28473834a 0x2b543f581930852)))) (q (q (q (w 0x225443085b50502 0xc44464865f09aa 0xa340ce87950eb6 0x190409387e10c66) (w 0xa3606f87e3027e 0xb3c68e83570fb9 0x10a4239815d02ca 0x37c3f186330326)) (q (w 0x57609f81270fc2 0x64e59984450d41 0x2ca43ad815d0fd6 0xb2c17781270fc2) (w 0x37c3f18795069a 0x2e543bc415d851a 0x57609387e102ba 0x66430b826d1109))) (q (q (w 0x4d41df80b1095e 0x102c70587330852 0x6141e687910072 0xd6c3ca80f512ee) (w 0x1f8423887af020a 0x5760ae826d824e 0x1d6c146c3631c45 0x40c2458399155a)) (q (w 0x1de406f87e308e2 0x1f840ae87ef172a 0x16a45fc4311824e 0x12bc442837b0c22) (w 0xc7a1abc4710332 0x169c35084090476 0xd5c2148b330646 0x18cc3d780a5055a)))))) (q (q (q (q (q (w 0x1f8c121844506c6 0x1fbc5ca877901be 0x49c3f0813502ba 0x9bc52c87e686af) (w 0x12bc442862b012a 0xefe3d782ad0332 0x25c2b484050191 0x7742bd83bf0852)) (q (w 0x15540528357055a 0x90c4ad8733026a 0x1ebc2e984450f2a 0x37c3f184710c66) (w 0x49c3f08b950ef2 0x5743f783630622 0x1fa43ca40df84da 0x1fbc3d780df0fd6))) (q (q (w 0x2843f640df82ba 0xcec1e340a181be 0x37e31484b703c2 0x16dc3348b6f0719) (w 0x141c5da88aa824f 0xe320aec61b094a 0x37a0eeca7304e6 0x220206fc01707d6)) (q (w 0x1c5a0f0c8e70096 0x2cc433642439716 0x1332136c63f0c06 0x1a0c378427384b6) (w 0x16dc2b089d88623 0x19cc58a841f03be 0xdac1bd850d11ce 0xacc3ce8c6f09d2)))) (q (q (q (w 0x1efc15785d3063e 0xbfc25d8d5b0062 0x186430883110962 0x1a0c5b0864d0c7e) (w 0x1fa46c18858855f 0x44c0d3884f0f52 0x356c15787d51062 0xc4425d84b10d06)) (q (w 0xc464348830855f 0xcee34184bb0de1 0x1e0427284b10a15 0xabc19d878d0062) (w 0x22ca157c6831ab6 0xc9c050433b809e 0xd5e5aa876e864f 0x98a1c6c3290141))) (q (q (w 0x186430d864b1c16 0x76c2ce8bcd1ad6 0x1ea2131c2af125a 0xca41dfc7d50fd2) (w 0x2214637426384c6 0xc7a1e3c5a50faa 0xbfc3d483c70582 0x94a1e3c26314be)) (q (w 0x2e1c05f425386c6 0x6ea05fc263078e 0x2fc0188b9704a6 0xd2c40f40bf8ba6) (w 0x26f4073816b112e 0x319423884b1090e 0x98e05f82af0d06 0x2b7415985ad1b61))))) (q (q (q (q (w 0x19ac4ff864d063e 0xc413183630f3a 0xabc34182ff0c66 0x3702131c0bf017a) (w 0x12ec41881db0566 0x225c2d3864d15b2 0x2fc05e866f0cd6 0xd8c34185ad04c6)) (q (w 0x2f44d5816a817b 0x2f605f82af0d06 0x12c44de8dc51035 0x2fc1578683017a) (w 0x192c25e8564817b 0x2f405f86830cd6 0x98e19080bd86c6 0x1eb2157c2fd0141))) (q (q (w 0x1a0c3ac42b38846 0x26740ae43c7817a 0x57630d861109ca 0x287a1f5c3630ac9) (w 0xfcc1c98b2114f6 0x168c1108015003e 0x184430d815d07d6 0xd8c17f83670cde)) (q (w 0x1a0c4de80bd04c6 0x58c6138182817b 0x117a0aec64d0cda 0x40c19f422186de) (w 0x824319880484c7 0x1c5c22688c6867f 0x2f0c2e0841886cf 0x7f41bf8bce8727)))) (q (q (q (w 0x9410e41398272 0x112a0fec3d7079e 0x8763c5875513ee 0xdfe085810f0d1d) (w 0xfae1b78b2b1461 0x10261e38131100d 0x28220cc04d0d59 0x128c3e541cd839a)) (q (w 0x10c65e189b08853 0x215c4c785871069 0x1244695444b8546 0x1c044a384391866) (w 0x1434789ef12ba 0xb2452481bd037e 0x11361a6846908d6 0xb43bd89e307a5))) (q (q (w 0x16c35186dd00ee 0xc6c1a6844d1146 0x2924302846b08d2 0x1c4a226c2c915e2) (w 0xeb421f860f0c86 0xf4c1eb89c30e42 0x1dc557802d03ce 0x117c47f869488bf)) (q (w 0xfc436c86dd0dbe 0x2bc452488a300b6 0x1c745ae445f8592 0x11ce0df82c90db2) (w 0x232465282eb199d 0xec441b8b3f0b0a 0x11e60df8835036a 0x2ffc106838911cd))))))) (q (q (q (q (q (q (w 0x454347820d8e02 0x6f40df8479092e 0x87a252c2c91492 0x12a60f387d1155e) (w 0xf644778cad09b1 0xf6636f8731073a 0xf6432083ad110d 0x1b7c36c874d0952)) (q (w 0x174c451805b07e2 0x8321ecc2c915e2 0x1294235868f08f2 0x29241ec81bd037e) (w 0xcc4566420d8592 0xbc43058cae87b3 0xea223ccd950b02 0x14741468aa3161e))) (q (q (w 0x28043b2834b129e 0x13ac62144a5837e 0x9d469f44a989da 0x11142c38a568997) (w 0x7840158590899b 0x164c0948a928a97 0x10c61d684308aab 0xfca2b2c031100d)) (q (w 0x29122b4c4e109ca 0x2c5c240458f8de6 0x171409d45a38e6a 0x12c41d18569094e) (w 0xeac2d1813f05fe 0x1fc64883d3086a 0xe441cc80a10b36 0x168e2b18ab88277)))) (q (q (q (w 0xd6c12f45ad8f96 0x16b439a8b170b8b 0x166c5df8db301ce 0xe440d88aab0142) (w 0x1ec1eb45ad8e76 0x1b9c2838021086a 0xe642b484b10d16 0x17da283c59b0722)) (q (w 0x167c20185d10d16 0xe44120850707c2 0x137c2ac45078b36 0x166c0d785070c56) (w 0x15a455583970a72 0x137e1c889870962 0x156428885e7167d 0x10a425c868b0c56))) (q (q (w 0xe5c2cd84df0eee 0x12e61c881af1556 0x137e09883c70e79 0x4ec3db823b0f25) (w 0x158c21484df0e6e 0x6c42cd84b90ae2 0x1e4a09dc391035e 0x4ec6fe83910f62)) (q (w 0x1f5418e87b68277 0x76e01881db078e 0x1f5c3e5856b10e9 0x1cec39e859b0226) (w 0x1ddc25e8ba8863b 0x12e418e85ac8973 0x76c39b84030e7a 0x166c1c8813b0e76))))) (q (q (q (q (w 0xc5c3bb41db8746 0x1b4c71888a8863b 0x16cc4d183ad164a 0x33fc17f831d00fe) (w 0x9740ed83150142 0xe8c39a83f50732 0x76e1c8813b0e76 0x1d2403d83b107a1)) (q (w 0x2ec42f38c1d0852 0xe440d78399072e 0xea421a813b0e76 0x166c22d802103b6) (w 0x10a44d18748863b 0xf462b885630142 0xe642cd83a9063a 0x76c09d873b0722))) (q (q (w 0xe641e8859a863b 0x205c3e543d18722 0x1edc2d983ab0762 0x6bc1cc80a10b5a) (w 0x137c39b83d10722 0x532201c13b0e76 0x2dc45083eb18be 0x19404485b50226)) (q (w 0xbf411485ff0e7a 0x4fc20182c1062a 0x13d41c881af1556 0x1cdc1e8859b0d16) (w 0x4ee09d873b09be 0x4ec3bb84bd0a21 0xc742cd868b0722 0x82a09dc1db0752)))) (q (q (q (w 0x1f642cd83a90d02 0x2dfc1e941db8722 0xeac01085b30142 0xe5c2cd855d155a) (w 0xe440d78aab0732 0x29f2105c13b0ea2 0x14b41f8866504b6 0x2ab40df87b91476)) (q (w 0x82c2b580a1148a 0xe6412e859b0c56 0x1d440ed87350e76 0x89c13541db8276) (w 0x841d48dfd0b36 0x4ec3a88399155a 0x841618c3b0142 0xea46fe8aad07c2))) (q (q (w 0x2841c882410b36 0x4ec3a88a930b0a 0x163c39a87490732 0x1cd41cc81db0e92) (w 0xd2c073818483b7 0x2f2c0508a03189a 0x2f4c16483a90816 0xe440ed87770642)) (q (w 0x2c3c01041db8e6a 0x3f41a583a91b4e 0x28409d87510f72 0xc841cc87351796) (w 0x82113c3910eee 0x22c2058aad0b12 0x166c10483a91bfa 0x4fc09d87510732)))))) (q (q (q (q (q (w 0x2ae439e42fd844e 0xec43e5856b1032 0xe5c066806507a6 0xbf405082c10722) (w 0x842058dfd0b36 0x1d441138399155a 0x76c24783a90276 0x2c0c06a81fc83b7)) (q (w 0x13542d782e707be 0x161447788c909ae 0xc8459f86411716 0x14743bb84a30852) (w 0x1cf44cc873a83fb 0x82c2c2862d0c56 0x9742cd8563167e 0x4ec3a881db1556))) (q (q (w 0x5bc63e869c8417 0x1c5c12f80e901d6 0x135c26a834b07be 0x190412488ef1192) (w 0x1d240d8858501ce 0x1d440ed81fd0416 0xe6455583910276 0x1712113c59b04ba)) (q (w 0xb9e1c881b11556 0xf7c26a86431619 0x3a4075869d0e86 0xebc1da843d05ce) (w 0x15c405085b31922 0x82c3a482271762 0x9742cd80e703fa 0x4ec3a88aab0732)))) (q (q (q (w 0x7f61c881db0a3a 0xfec2b88c910141 0x23bc2c283391762 0x166c499834f069a) (w 0x76c1c8851d04ba 0x82e09d87510732 0x89e64884f7125d 0x1940a784f707ad)) (q (w 0x2842b882c30452 0x2aac2cd820b044e 0xe445568021035e 0x4ec3a8839903b6) (w 0x82c08282e68417 0x135c26a81c08417 0x2e2c2c288ef194a 0xc8459f86411236))) (q (q (w 0x7f410587770852 0xe4455583990b36 0x4ee09d875103b6 0x1f640fec59d17e1) (w 0x76c1c8859b0276 0x19cc2298d188277 0x2b9c31f83f306d6 0x19e41b18b611446)) (q (w 0x28f409f86810112 0x6bc3c982c10452 0x2f2c1948823035a 0x2b46bc40898b36) (w 0x17b418a838107e6 0x2d845b68ae70c96 0x91c12083630346 0x22459480210d02))))) (q (q (q (q (w 0x137c3a8859b1796 0x161452a40898e6e 0x1cd43ac8b6d01e2 0x166c340813b12ae) (w 0x22639b80890142 0x166c04487e90f35 0x4fc0d340898e6e 0x68e16f837481e3)) (q (w 0x12a20d3c64f0859 0x91c0ab41db89ce 0x82e0818a2882af 0x9aa113c3e11535) (w 0x4ec1e6424188b2 0x9ae2e189e4848f 0x7720bcc75302f1 0xdf41e241dd84ee))) (q (q (w 0xb7e1db839284ef 0x1fd2002c1bd0009 0x14542a742e78716 0x6ce32981b285fb) (w 0x26218ec3dd0939 0x15cc05043298ec2 0xad615a80a08673 0x282154c2a90141)) (q (w 0xb0405042bf857e 0xdd62b880a08583 0x2821bec5670141 0xc5405043818ad6) (w 0xb0e16180a0862b 0x282043c0870141 0x7dc05040838106 0x7ee0fd80a083ef)))) (q (q (q (w 0x2820fcc1f90141 0x73c05041cb8396 0x88e11180a0839f 0x812050c2290141) (w 0x82410342058412 0x75e10481d6840f 0x2320ecc20903b1 0x8242bd408d8412)) (q (w 0xe4610485748453 0xc7a045c2090115 0x174c56342098412 0xcfe2e9833e863f) (w 0xe4e44f83311275 0xede1a783591191 0x218444a82810726 0x310c04482ff04ba))) (q (q (w 0x1d3c03f88a9175a 0xf8c1ca813b0256 0xdd428e83e907de 0x4ae2cd85630e92) (w 0x118c3a784b51791 0xe5409d894715e2 0x1cf416481e70112 0xdd42b187490256)) (q (w 0xf32095c2470b36 0x1ce429d826703ae 0xfa41f7813b072e 0x73429d42818256) (w 0xe4e18a873c839b 0x122c07383c59146 0x73429d81b5072a 0xa0409583970276)))))))) (q (q (q (q (q (q (w 0x14ec13381d68257 0x4ec15542678a6e 0xf462e185828503 0x1bdc2368b1f06e1) (w 0xb940cf86d50c1e 0x13544e584fb069a 0xf4435d871310c2 0xdd429d42e58c82)) (q (w 0xf8e4b282f287a3 0xaac3a88beb110d 0x1f0432c86df0e9a 0x16c04c832907e2) (w 0x9740df86411656 0xb2419380890276 0x16e39d84b517a6 0x4ac13385630851))) (q (q (w 0x4ec2cd805b0e6a 0x1cec193813f072e 0xb442586a280b7 0x1ee4179860d059a) (w 0x26609f81bf1406 0x161432e860712cd 0xf8e1f181b50a7a 0x1d2418b87a50e79)) (q (w 0xe5c09d82670ac6 0xfa602d83270b36 0xfa439a87c117a5 0x2fac46a43f3864e) (w 0x149a201c9a50b26 0x49432c8c570c12 0x24fc44a831d0806 0x2641f8834f07e6)))) (q (q (q (w 0x22412e82810ea2 0xfa439a81bf00b6 0x73202dc321064e 0x15bc133409986ea) (w 0x166c19c8bba8503 0xc64348873c87d3 0xfa41408735037e 0x4ec2cd80170e92)) (q (w 0xa0602d874f072e 0x31ac1f8804b1111 0x1fc0df89690cca 0x854507874887d3) (w 0xd3c1a682eb0ac6 0xfa439a83e304ce 0x1fc497895301d2 0x11c41cb813b0b36))) (q (q (w 0x16c3a7808900e6 0x1c5c509839287e7 0x2af4201c05b0e9e 0xfcc0a68b3b12da) (w 0x71402d874f0112 0x5bc4b68abe8853 0x22402d874f01d2 0x13ec26a8402885b)) (q (w 0x16c3a780890292 0x7141f9842d157a 0x196429344298852 0x10b617882f30c16) (w 0x13fc21680e71545 0x22443584290276 0x5bc201814c88c7 0x10b438b80eb01d2))))) (q (q (q (q (w 0x21ac21483f309aa 0x10dc044805b0e9e 0x4aa201c4fb08c6 0x100c39a83d1035a) (w 0xe5c09d859b07e6 0xf4411d820887e7 0x4ac0d881ad035e 0xe5c09d859b0e6a)) (q (w 0x4ae02d879b0502 0x86410a81ab1b91 0x9740df83f100fe 0x1d3c1f9819d0112) (w 0xb920d5c12b00b6 0x1e242aa85150492 0x11c1a686dd0c82 0x22044a3881f04f2))) (q (q (w 0x6740a283150e7a 0x2241e281c3038a 0x16c3a783f30356 0xfac45040478256) (w 0x1a6c1a686d91292 0x43c085881f1426 0x52c1e281c3038a 0x22409581ab008e)) (q (w 0x6ac1c9805b0e9e 0x18ac6128558808f 0xe5c2cd80890702 0x197c2628718821f) (w 0x7b43228a67001a 0x43c3a4851510ee 0x3ac24788cb0386 0x1cf44a381df01d2)))) (q (q (q (w 0xfcc0238141062a 0x1d3c044812b0356 0x38ec2ae400d80b6 0x1d241c0862b10c6) (w 0xd344bb8b0f10ee 0x77c006834b069e 0x50418a873d128e 0x11c07380eb01d2)) (q (w 0x674010879b0356 0x2241cb859b07e6 0x142a006c05b0e9e 0x1d44258868b0cce) (w 0x14f2006c59b001a 0xaec13381d70bde 0x243c2fe40218582 0x26cc4514047871e))) (q (q (w 0x1b6436a86f706e2 0x183472186fa821f 0x246c10d837101d6 0x149449f810f1656) (w 0x16c3a7864110c2 0x3439d808907e2 0x44443c821a821f 0xdc437b818d0daa)) (q (w 0x24fc32080eb134e 0x246c49d412b90c2 0xfc4087812b1146 0x3439d8861127e) (w 0x43e044805b0e9e 0xbbc3dd811110f1 0x7144d383928257 0x4ec2cd83d10e6a)))))) (q (w 0x1d3c006873b072e 0x11a006c1b500b6 0x14f401085ed0bd6 0x340df873504ce) (w 0x16d41b5810f036a 0x4ec2cd889510c2 0x2a1c006c089072e 0x219046)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,215419098289421144135301373970),(3,10847144930335655264275),(4,138554573168781),(5,136904097587362),(6,80273342496821),(10,119860593524869),(11,2040039),(13,119860593524871),(15,119860593524883),(16,80273342496888),(20,8744788131264694026292),(24,16979533911),(26,436862909092601864),(30,14497235077),(31,1139537709519003701),(45,84122438516868),(46,37782141857665005685907481),(47,9076694405056833142919),(48,14698610836),(51,144128933447737351),(53,391835709717291015),(57,238713322386694149),(60,33853723433382603550695449),(65,79723788034088),(67,79723788017704),(68,80273342496892),(69,684622468900487209),(70,83572548509737),(71,131956429430928),(72,2029380561430840123417),(76,8892362092100639424552),(80,8560081975006121230376),(81,3320765255822310834192),(83,71938096854073946101915783),(90,571993285661066193087746924678),(94,1139534415280136247),(95,1139543211975827509),(98,1035937327514755217),(99,125908510998661),(107,4612194973017929228297),(110,7674638255618497020039),(111,136904298946775),(112,1297059234885861385),(113,100067571884085),(119,131957436039359),(120,1139537705156648985),(121,140754468110405),(122,118208171499572),(124,103365100068916),(125,534853873785703163543575216273),(128,68009973104784121855967256),(130,1220660),(131,8523251546600273862791),(140,1992356458997481521156),(143,1013427571419430952),(144,8191322758108935544991),(145,74357719601440902302318798),(146,33854018585804027250196524),(147,62129319837743),(148,68727664648261),(149,215419702678512448857073418244),(150,9150409306713055330424),(152,16980385975),(156,7932924208295196221575),(157,108311694327940),(158,1026944425064693846),(171,120409074098350),(173,2068941968996903739531796521590790),(174,9335133490564545601695),(175,10404378038771523207186),(181,131956026753228),(182,968376734893375635),(183,218254735982601),(184,14610330262619115962409),(185,8043627195132495962252),(187,7010614015760444596366),(188,6973598930423086456973),(190,8560320698772324827284),(195,797226205157925004),(196,42540367064273329611994768036806688901),(197,936853736726454417),(198,1769943792292634630),(199,56630687965263),(201,968336048801390613),(205,9076798002144061153427),(209,139100771573907),(210,999917327058460826),(211,120410953179295),(212,1117016417613045880),(217,1080994212629946490),(221,68009973244400110096007221),(224,4612091385279905480748),(227,10773348923201055662084),(228,88255274414892394825711620),(229,125905692565544),(230,8560320698773867495464),(231,125905155432488),(232,125905692565556),(233,8707894651363544899717),(234,125905155432500),(235,774709854475821097),(236,1026915284113858601),(237,1004420928095117408),(238,6912614447),(240,34088551882759),(245,56628540227631),(247,508929300297293832),(248,10847144907794660253702),(249,67103315912816914985115793),(250,53327991848977),(251,127005338427432),(252,127005875298344),(253,127004801294376),(254,16980517093),(258,819750800901324841),(259,1035923583015108649),(260,1116992773346992169),(261,119861264629893),(262,596754803393570123559224123433),(263,22542538801157),(264,4501446954582133850135),(265,562979093499682854),(269,563017027187785773),(270,72541157635654984176836632),(271,1787976884513071108),(272,67073900716079),(273,11074084904),(274,18611443541020892584898934961667948569),(275,1085494519159013581),(276,1117024664621449257),(278,136904633532470),(280,3763527634443584086020),(282,1071984270166769830),(283,220455974060076),(285,968374537145335967),(286,9150364261369926058000),(287,108314513014917),(288,132504909652104),(289,14610370798864858447940),(290,391835709247488007),(291,968354193227153460),(292,8188125263),(293,102266259734690),(297,139104395993303),(302,80273342496881),(303,846774597487591476),(304,108309479432200),(305,968387180253814917),(307,70126147164355527891656745),(308,8892253977669553758348),(309,56631627276335),(310,1139514068072964164),(313,55529901105197),(314,558512880690389039),(315,74356538807131808883458192),(317,30239925592079),(319,1153060609002873020),(320,9187446902900583858229),(321,4058562949632722518030),(322,16577495188),(323,247727118711201797),(326,16979730565),(328,74357793388417197140459718),(329,3689754181594427990020),(336,9334737104521325355032),(340,11879702568),(341,15101100185),(342,6530877072654057218190),(343,426024),(344,123708816695429),(345,9076843046387410673871),(346,97318390079528),(347,17181941869),(350,15089828494601804316697),(351,11879456808),(352,16174686248),(353,132503030603816),(359,32989308706842),(361,14905252968024146075666),(362,12282388532),(363,12550823988),(364,16711868612),(367,68726389661775),(368,309501634506904309066553769988),(369,136903559659545),(371,76171219011327288455700642),(378,508966138433347621),(379,932349587141869715),(380,12684795956),(381,11074183220),(382,463926289104052231),(389,391826363130101764),(390,14497120277),(392,1117010363385962518),(393,279801652587390578101906882564),(394,1499176),(397,2213857015963320467462),(398,4612190477666853822508),(399,1117018609252900881),(400,1253428),(401,61964385023746814304723057),(402,16948752297899146146178560586592354308),(403,1253416),(404,7969556449176353939497),(406,16980090932),(411,441397847553171511),(412,136905372803112),(413,62125024354311),(414,47832447131655),(415,8449153783441662484497),(416,981871590118670476),(417,138555311210685),(418,37782658497103458747097113),(420,1022421581635739802),(424,14647106645077568585732),(427,9150233644884560478233),(428,490921499461754888),(429,1548340),(430,118761081897108),(432,71939609694265668510605484),(434,9335083923479846879284),(435,277328795487595776311523065872),(441,1108009218291196102),(442,132506789388328),(443,139104395984992),(446,128108608659496),(447,1751930493294796804),(448,132506789404712),(450,29138736037893),(452,19042611039491840274481158),(454,2039848),(456,1080992019110461481),(458,950348591616016516),(459,124804368744580),(462,8389238854),(468,125358017388676),(475,562979093499682824),(476,495452589698260999),(479,139104865886328),(483,16980385847),(484,1648379043114606670),(486,14430011444),(492,7382474811),(495,224306412503116),(497,69219342047122519245684789),(499,3320801288466613714948),(500,309515537153829871254816047108),(501,1819522973162725429),(502,132506252411085),(503,986377388634980484),(504,68723436593188),(508,51132458631176),(516,139103322161238),(522,53332153065480),(524,3173159765939943784452),(525,10335977524),(526,7584014415),(528,62568921720526025079791752),(530,932341889620869256),(531,2140043014223769698320),(535,932349587141902486),(536,81372249776207),(541,454909196123938857),(545,1085494519158644788),(549,67704458129435344933036049),(550,309519165185856479833627107352),(559,309519165185851976233999736868),(560,72543260843754245170823301),(562,118761014329477),(567,1751949738842415122),(569,20771256442958580881072569323023048741),(572,37480426925107860409270292),(573,139103120875667),(576,15101255732),(580,8389255176),(594,344402976709967939655211772884622462230553),(595,999917878962077846),(597,563012081197359145),(598,9187564039927108395215),(607,309517956260018862351150596140),(611,441403896880578610),(612,432396696753373211),(613,4575342035962545569839),(614,563012082741321825),(615,1004404982089474194),(616,140752589643991),(617,986375739501838468),(621,191323345518685),(632,123160269267102),(633,238718270792998917),(640,56630687506439),(651,213861857525859),(653,37783101282034165031223372),(655,37782953708079925550268453),(658,5838675987),(660,2535581002109120070639040177037353),(661,14497275925),(677,18740379584585983085174805),(678,8523368657784918950023),(680,56629546967087),(681,72543814246061062355009672),(685,7583957039),(687,454893802491289620),(690,1139528365683712054),(694,986392782670315662),(699,596756921412191515098672783505),(700,1031448024357462222),(702,56630687752199),(703,62129789599789),(704,558479892791279660),(709,6973598930422750871688),(712,108099036849946628),(716,1044961022799651021),(717,131951194325124),(721,8892371100941846765593),(722,16980517037),(728,9298240007367680368812),(729,38487470710809),(732,62129319985231),(733,37783101318059662709833774),(743,131957436039342),(744,131407076245678),(747,37782510923149768753676313),(748,68727664812109),(751,508967235126427693),(756,83572883357720),(761,16040583293),(762,563012083211083824),(765,27203708975707365537128454),(792,563017029201076269),(795,118759873478789),(796,9298267022916855414939),(797,215510721765392),(808,138555311210682),(810,8855513630054561226892),(816,563000534513369133),(818,454892702577008665),(820,67077793251375),(827,67625804152854),(829,1139547610023682263),(831,1967616584337292349532083813761030),(839,213856219611140),(840,463901000940683289),(841,216055242866692),(842,218254266122244),(843,37783101092859337825787910),(844,213858904293420),(845,222652312633348),(846,224851335888900),(847,9224412492627606724791),(848,968317902564565013),(849,108097937136992260),(850,3252501),(852,3318037),(854,3173083187703512612868),(855,3350807),(861,3318049),(862,3542180229004751282192),(864,3219749),(865,3252517),(866,2662693),(867,3350821),(868,16949604191293171962596845208933040134),(870,3252519),(871,141303955292256),(873,3350823),(874,216057927548972),(876,217707194990636),(877,216060075294796),(878,222105241501740),(879,224854020571180),(885,3350833),(886,220458121805900),(888,140752589619407),(889,463926291520200745),(895,16711950558),(897,3252549),(898,3318085),(900,3187015),(902,3252551),(903,3318087),(905,222657145061452),(906,1787978535861379090),(907,217709342736460),(909,33851952311759398404145168),(910,218259904036963),(911,12282224787),(912,224307217989731),(913,1787958190802116614),(914,222108194734179),(915,3318109),(918,1459221260218761286),(919,508963385963290661),(922,1026900988382969956),(924,8707908163813708087502),(925,963850593599782998),(926,819735405523927094),(932,1035908187637710950),(935,684627416702812184),(936,1008886589873487968),(937,105016045355167),(940,17181941812),(942,8191151594932198842510),(949,2535578532576713813183376046538774),(957,563017031214538760),(959,619044376919470622146894938165),(964,30829748429675369062522886),(971,4095641102957586735129),(978,56630687752233),(984,123709488234655),(986,9335178533160573436052),(990,9445872508401712857236),(992,463926290647785513),(993,72543998749500355939475473),(994,16039731222),(995,563017031214661709),(996,454892702778163205),(998,463893304023654407),(999,508950742452011053),(1001,1026941126060900484),(1003,56630687752217),(1005,16107348102),(1007,18135842856281025699545094),(1012,139104395477151),(1016,633898146455071686178555314335),(1017,1117012568181407864),(1019,30238247649287),(1020,14646962506250126950404),(1021,463901001746030617),(1022,123616465476733266517180420),(1023,1126023616599310495),(1024,4612122917074501034037),(1025,14646962521644095184919),(1031,8389255239),(1038,1013428677306998929),(1039,32989040254996),(1040,309519165517929411003717992494),(1041,1116972980930379896),(1042,218258896764932),(1046,68725315878991),(1052,563000535184474158),(1057,68725651234869),(1065,139104060145774),(1066,1116994974048518160),(1067,1031390842704961553),(1071,6912925778),(1072,1024062),(1074,1842001386330562566),(1075,108313439240333),(1076,6912925718),(1077,68725986926624),(1078,7895895594564756512854),(1079,4575067280097163911190),(1080,67077793439806),(1081,36876406867773700704780332),(1082,1044962112981884950),(1083,255033179546553311831286497284),(1085,609138438938087785239549386760),(1086,16846094484),(1087,270245117720600596),(1088,34088551882774),(1089,84122774044758),(1090,105014904504479),(1091,1648384541343924302),(1093,10268639272),(1095,83566507917336),(1096,3624206360),(1097,37782990552020230328475692),(1098,1024110),(1101,7382687766),(1104,8389509182),(1105,30240126828564),(1106,30240126607365),(1107,7933045821429597528223),(1108,1499188),(1109,1035947775090065607),(1110,3320765255823988736044),(1112,55528894136325),(1113,62127104729095),(1114,7584145470),(1115,8302007724501015715990),(1116,549493036447866899),(1117,1153045214162247825),(1118,4612122899480167415840),(1119,745534),(1120,507955),(1122,88859811125191751070040070),(1124,8389492796),(1125,32989040255012),(1126,4543789646985258791548028705710216),(1127,67707742001203571594543246),(1128,9076816018191838306482),(1129,14161658060),(1130,33854018585810625662386222),(1131,56630687506451),(1132,6912958551),(1133,76171182117838041390874820),(1134,62129319985239),(1135,1044962119425245271),(1136,123709488029855),(1138,56628540219439),(1139,34088551882790),(1140,454917442998018089),(1141,105015642619928),(1142,454892702644117542),(1143,8389492828),(1144,7584096348),(1145,16711860310),(1146,136899398647832),(1147,62128917282848),(1148,1085481871016599694),(1149,140754200363223),(1150,62128916733969),(1151,5838921747),(1152,508960088904769561),(1153,43985163067417),(1154,896278454763593753),(1155,47833453879321),(1156,67102135280663800927477910),(1157,1135030809477693494),(1158,436871705521209361),(1160,33539064520742),(1161,6241755206),(1162,1134975282261442614),(1163,4612185974616713781292),(1164,62128917102660),(1165,68723033874452),(1166,13429734148748914237484),(1167,22541666271252),(1168,8707709976289488437393),(1169,103364361855109),(1170,609139043400997663483308130470),(1172,110016861775403971802210345),(1173,1139547611433074904),(1174,14362280022),(1175,22542136057876),(1176,138555177050236),(1178,391858252256043033),(1179,1085464827848286356),(1180,30238717452295),(1181,283758665985802284),(1183,1024047),(1184,136903559659574),(1185,117661570228358),(1186,1139537163924217958),(1187,30240126844950),(1188,61026586763311),(1189,14497234965),(1190,103365704056965),(1191,1139533865389334624),(1192,1044961022799282309),(1193,22542136057878),(1194,1139536064412590180),(1196,7382458423),(1197,12617769107),(1199,562981842882773036),(1200,9297978736455073431572),(1201,999903581552361495),(1204,454892702174330905),(1205,1126035161940942995),(1206,68725987041312),(1207,14094540933),(1208,9297843639466133823521),(1209,139103523578072),(1210,6107619350),(1211,120409141010580),(1212,609136625549371947772552855685),(1213,1108009767241474203),(1214,563017031214342189),(1215,1139547610292166844),(1216,12685000866),(1217,4612194978517433688117),(1218,1837518131426869265),(1220,59380406190085),(1221,118761685811348),(1222,74357830281905344559308935),(1223,62129655119889),(1224,26391030841369),(1225,495452589698629654),(1226,62127104729096),(1227,8188207207),(1229,103365704056977),(1230,8523409190731657134287),(1231,9076811514592278274246),(1232,15436669071),(1233,463918594938707993),(1235,391843406835556356),(1236,3209981195944710053909),(1237,17181941979),(1238,4095641104608263618604),(1242,14497120308),(1243,67627347927110),(1244,68173814939692),(1245,9445818456959042117839),(1247,7932955736241568268447),(1248,14646953499050939301892),(1250,62126970511368),(1251,62126970707985),(1253,8389361724),(1254,4990067043843388858170196792492191),(1256,1108009218291196054),(1257,8191250689517163757703),(1258,9445872508951536099516),(1259,1080981565830127687),(1261,8389533799),(1262,1002760449472315026431040233493),(1263,67077793480751),(1264,8892371100950437871782),(1267,17248190604),(1268,508963388580618281),(1269,1085494519158989007),(1272,247606143699950350403966803974),(1273,17593863929873),(1274,139100838281325),(1275,8855121781692070961176),(1277,8855473062466562695209),(1278,792725353370058887),(1280,508929300297359377),(1281,454896551270432809),(1282,103365704106129),(1283,4612194980714644938793),(1284,9076784491345179041942),(1285,33853944789819433645621292),(1286,62128917086216),(1287,31131979875570177766735876),(1288,102266460979345),(1289,1787959290313760772),(1290,792713258540826705),(1291,846764150851944561),(1292,139104060145843),(1293,1648379043114541134),(1297,139102919516319),(1299,139104395575458),(1301,34088551653395),(1302,4501460462632102674469),(1303,30830818381368988665061396),(1305,32989308690452),(1306,8191210140077483237511),(1308,558497487125069900),(1309,26391030824985),(1311,9150589481488032718968),(1312,4169419068205819101221),(1313,62129789829217),(1314,15301247017),(1315,62129655382095),(1316,391843407506776071),(1317,2068937015120757474300021983723524),(1318,7584145495),(1320,70126220951342823417462991),(1321,62129185644621),(1325,68727060865084),(1328,112712559730836),(1333,5838921735),(1334,68727060865116),(1335,9150611950002508800092),(1336,9150553421901131186296),(1337,8187682863),(1339,1153045214162247839),(1340,13355319304),(1342,4132331908230449299472),(1343,486444287844851717),(1344,2535603291982183741980529763196974),(1345,1040450275608289415),(1346,167681563672652),(1347,2039860),(1348,47832447107091),(1349,2662705),(1350,56631425687559),(1351,59380540940324),(1352,454917440850272261),(1354,7583948862),(1355,11732678730510846312494),(1358,483383),(1359,454917444944371744),(1361,14430011540),(1362,67076719501344),(1366,53330877554705),(1367,22542538678277),(1368,1837521980321570894),(1370,69823657410009289765150852),(1372,1044962112981884953),(1373,90712930852872),(1374,6510207008),(1376,463924641380319239),(1378,139104395706530),(1380,819752446477123600),(1381,1139543212379906212),(1383,8892262985418564313228),(1384,76473450461723493535613024),(1385,8892371093253319286929),(1387,33853944789827131569438764),(1389,8892375605650314944687),(1390,981902380337037398),(1391,558497487125069893),(1392,1139540459775164578),(1393,614083549412826601206813065336),(1394,1153054008510218415),(1395,1153054008510218385),(1396,1031444175932506318),(1397,3800421130838347161625),(1398,936845489248256133),(1399,8191250689517163823239),(1400,562979093835259945),(1402,16711868564),(1403,563012082606932016),(1404,132503634845858),(1405,6509821969),(1406,30830781591473526803578884),(1407,9076798001593969721415),(1409,302088200883787143912926838834),(1410,15053106167432971141196),(1411,143617064521512632635050999812),(1413,1121531563320582360),(1415,112712559526033),(1417,6493970066010503446663),(1420,68726255534157),(1423,2089231806845254059076751080964100),(1425,463924644199129120),(1427,9150566960191495512184),(1428,6509764625),(1429,68723168157741),(1430,1153060609606951141),(1431,33539064520726),(1433,7584096288),(1435,508966138030718993),(1437,53331481591816),(1438,37783101282034714585505833),(1439,1085497268072390820),(1442,1108004270018969750),(1444,136905304703000),(1445,8188207183),(1446,3320805789321354485764),(1448,62127776047141),(1449,15101255828),(1450,62126970576913),(1451,1153054010859307213),(1452,53332421533776),(1455,136904298971352),(1456,17181942010),(1457,1153054010859307153),(1460,1112515566226948150),(1461,3763527634444456624153),(1462,17181941996),(1463,62127776063527),(1464,9076770979996205965462),(1465,7583981647),(1467,14497276057),(1469,9076798002144061571207),(1470,136904097587335),(1472,125357547167876),(1474,74357461301979076927676551),(1476,9335137996365948010660),(1477,67076719501380),(1480,74357129229057803783684231),(1481,14497235097),(1485,8191286718314182787207),(1486,1130525566757953671),(1488,139103322226904),(1489,68727060881470),(1491,7969556451925133008937),(1495,12027736550504988786756),(1500,1085480221950484616),(1502,60480052191239),(1503,463918594066292761),(1504,1117020816129425449),(1505,8389271631),(1506,68725987041360),(1507,9076811514592278274198),(1511,7932955736241568268438),(1514,47832447107094),(1515,112710277824657),(1516,131957436039345),(1518,7969709596305851031687),(1519,3320765255824324354092),(1522,454896551404675113),(1523,8523409190731656716435),(1524,7932955736241568268423),(1526,563017031214538822),(1529,30240126918697),(1530,47832917008409),(1531,558479892791304238),(1533,563017029805056045),(1535,1459221259547115524),(1536,391858251249393671),(1538,130298906689572),(1540,21442624430087),(1541,15235317908),(1543,140750240579633),(1548,3320801288470640820242),(1549,119305065381912),(1554,1958013),(1555,131957302001805),(1557,74357461319989076585472166),(1558,30829305680793252013326340),(1559,16845930644),(1563,74357498236005668643004591),(1567,247606143699950350403966746630),(1568,62129789739056),(1571,53332153065540),(1573,56628540252207),(1574,454892702778335252),(1575,8449613206687204286623),(1576,15906218132),(1577,432396697558696012),(1578,29140346839060),(1580,283753167957860360),(1581,8389361716),(1582,391847256133115929),(1583,222657547345936),(1584,125908578574484),(1586,15101255876),(1589,454892702644117512),(1592,74357461319992923332534415),(1593,463904850171043881),(1594,2089231806845364757556692634509333),(1595,62129319977008),(1596,15101255749),(1597,3542036096222341898256),(1600,463901001746030614),(1601,3800421122591875735577),(1602,26391030702085),(1603,463901001410486280),(1604,140750106263677),(1605,16980590828),(1607,3800484172986658979881),(1608,43985028849689),(1610,51132458410009),(1611,15101255813),(1612,252556090025577527100190015492),(1615,139104932888791),(1618,68726724976693),(1623,55531914371117),(1624,77380144848956866030076110),(1625,6912925758),(1626,31131795439656287464644612),(1627,30225285519868054475153412),(1629,30829600855720029130375172),(1630,486445391383273513),(1631,1153025970024071330),(1634,62129320009815),(1635,7382818903),(1636,62129655357488),(1638,999919526551478414),(1641,62125561405457),(1643,15369699461),(1644,62129655373895),(1649,9076838540037728886919),(1652,59847953106111429574983815),(1653,8187781179),(1654,499771),(1657,302087596051928944325132083250),(1658,1783487578738401321),(1659,27204041017110589860069415),(1660,114903528841233),(1661,123314603001751481291939888),(1663,47833319546887),(1671,8388993063),(1672,1153060608935755924),(1674,9298172442926566744188),(1680,56826228920444157758062646),(1683,9334836216703308955793),(1684,860288145685758111),(1687,105015642783906),(1688,9334836222201068511380),(1689,10847144917140509089798),(1690,1153060609002422434),(1692,47832447205383),(1694,360325355799781397),(1695,67077793103919),(1697,1153054010859307215),(1701,15089720408761308700718),(1703,9445818437715709345954),(1710,1116971880478351369),(1711,9150301217023463555192),(1712,74357830281905344559308966),(1713,9150598490336890331256),(1714,9150598493085333971064),(1715,1153060607929024717),(1720,1153060608197116066),(1722,279805279438555332391464910852),(1723,614085362469514625425756831864),(1727,1044962114592628775),(1729,62129319895062),(1730,508960090381033489),(1731,8523220018653901873302),(1732,1153054010859258061),(1738,558479892791279653),(1739,558480992504234021),(1740,53331011706888),(1742,727939572700690847966047551493),(1745,3209981195944777261074),(1746,117661570228367),(1748,9187527987483609169974),(1749,16710549528),(1751,9445872480911237595281),(1753,391843406902665236),(1761,6862963503626974257287),(1768,74961001721437225540026488),(1771,139104060399804),(1772,67102135271651103913197710),(1774,508962289068720132),(1775,77380144830941916288123055),(1776,8302016714654820188293),(1777,1062963875027648657),(1780,26391030841351),(1781,1130507972356915350),(1786,77380403053821106177958008),(1788,1153045214363582623),(1792,140754468757692),(1793,29139474219027),(1797,125908712800453),(1799,1769619),(1800,136905304703030),(1801,136904230830134),(1806,62129319632937),(1807,1459221261091119108),(1809,12617654405),(1810,8191286718314182787217),(1811,8301967182756440096913),(1812,7231853341407437701252),(1815,504459239197163524),(1829,2515169837068721618490681435766790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2632563 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaba023c8a90e79 0x34123410f801a 0x11e00680468357 0x176454e84170449) (w 0x218449f8895120e 0x2fd439d41af8c82 0x6c602d874f0356 0x22412e876b0931)) (q (w 0x1d3c0d5873b0226 0x6c444a836f00b6 0x2240878047177e 0x16c3a781ab0e76) (w 0x3445440478e6a 0x14ec0d68e288113 0x36cc3a480e70ac6 0x264044873d177e))) (q (q (w 0x340d5873b008e 0x4ec1cb805b0e9e 0x2b7c50640478b36 0x28ec14f888680b7) (w 0xec45ef8d330372 0x12645fa88250c0a 0x1b3424a8a6b17aa 0x25d436d87450e2e)) (q (w 0xe1461640898226 0x65a04cc04f0762 0xcac3c3410f8156 0x1a0413f413b802e) (w 0x1f41518c6a832f 0x6b6238896e8357 0x14fa0d8c4b70959 0x18020dcc59f0746)))) (q (q (q (w 0x7b6160868b06ea 0x265210cc3151025 0x862112c76f1aba 0x91e4278d830226) (w 0x7b622a859f03d9 0x20c425e82470f19 0x7b442c83a318ca 0x61c06e41ed8976)) (q (w 0x3194526883081bb 0x167c42c84bb109e 0x22a2123c4bb0746 0x353a12ec03703ae) (w 0x302c0bd81750692 0x1a2c697825d0a7a 0x216422a840f013a 0x204c1d887d5044a))) (q (q (w 0x12f43c681ed177e 0xe8c6328831109e 0x378a04ec2470976 0xe8c123809d08ae) (w 0x5d63838bfe813b 0x1c5c38384390e59 0x1d4036816f0d3a 0x33402880c882f7)) (q (w 0x326089814c80a3 0x319441888a91026 0x12f43c6807f0746 0x32441841ed8976) (w 0x2642064c78d00fe 0x6540ef8503181e 0xd0c32883471bd6 0x2f5c13b422586f2))))) (q (q (q (q (w 0xf8434f847f02c6 0x16ac0e942478c5a 0x7fc02382470496 0x25ac3ea83a30406) (w 0x53a0e9c5190c5a 0xc3c311848b01ce 0x1ea41bc822503a6 0x204c316807f0212)) (q (w 0x1e340f680f10192 0xe8c6328831097a 0x53425d83e5013a 0x12ec25e878d00fe) (w 0x6141a588ca8193 0xc5440988a301ce 0x14ec2d38009036a 0x3241be8739039a))) (q (q (w 0x89c25d83a307c2 0x32604e851907ca 0x1c1c1d583a107a5 0x10c0fd869d0aba) (w 0x122c30a8475072a 0x39c0a380eb01d2 0x73c10c87d51146 0xdf40e6853b036a)) (q (w 0x14641d1851d07ea 0x74e081812c839b 0x7b638f80dd008d 0x21544bd83550305) (w 0x11fc07b804700a2 0xd02112c0b70976 0x25ac3118395020e 0x18b43ea8c2f0916)))) (q (q (q (w 0x1dbc151898e848f 0x16ac6978247044a 0x14643ea840f0b0a 0x7341f2822710b2) (w 0xe8c25e878d0192 0x89604e862d0976 0x103429e826503ad 0x3240e68519044a)) (q (w 0x12ec25e878d013a 0xdc29e42258746 0x40c0204247881a 0x19541b0425d811a) (w 0x89c1f08e2306aa 0x91c20785ab07ca 0xa4213fc3a30a32 0x103c13f825d0a62))) (q (q (w 0x8940078943048e 0xf94113851907c2 0x12f43c680c9039a 0x18b425d83a318ca) (w 0xa8c55d400f813a 0x358c202876f0a7a 0x216428c800f044b 0x73403f83e5044e)) (q (w 0xe8c25e878d0192 0x892007c4bb013a 0x75a112c07f07ca 0x14f42078265006e) (w 0x6141a588c8806f 0x75e004858510ba 0xdc0eb80e71b65 0x3c40078813044a)))))) (q (q (q (q (q (w 0x89c42c85191062 0x27406481cd07ca 0x12f43c683a318ca 0xd6c0c2400f8976) (w 0x169c0048037820a 0x27400783e5044e 0x25c500876e8013 0x7341f2822710b2)) (q (w 0x12ec25e878d0192 0x27428c853d036a 0x261d18009081e 0x3c0048407006d) (w 0x24d42a389468013 0x3322007c6090226 0x1b8426c82a50b1a 0xde36f86990e62))) (q (q (w 0xea4307851d0e39 0x1b64205803908ce 0xd2c1a68185090e 0xb3c06b837c813b) (w 0x13241eb85190a72 0x16342ea87a1036a 0x23244e58a5b1196 0x16dc0d987a3013a)) (q (w 0x22541cc841d0442 0x12f415580fd1656 0x13d43d587a70c82 0x59c02340c98592) (w 0x3c60ff82030496 0x1a5a0b3c0530195 0xd3400080eb0fbe 0x75e234860e839b)))) (q (q (q (w 0x16344ee8c530e4a 0x272c0e68a5b0256 0x24ec1a682cb194a 0x19044be893f10c2) (w 0x2d340e688ac8257 0xda112c64112fa 0x196c652807f00f6 0x8942c685d90ef6)) (q (w 0x24fc320897d083a 0x8964be893a806f 0x329409585d51789 0xdc1ed8089044a) (w 0x293444a893f10c2 0x1dcc3d58641083a 0xc43c740378062 0x23c426a88008113))) (q (q (w 0x1eac3cc80c90f3e 0x107401b85d30062 0x71a01bc037062e 0xb2c1f882ef0056) (w 0x32636086d5069a 0x3262095c1310ef9 0x52c1668cb50096 0x1fc0df8c4d1162)) (q (w 0x13c481404b92d2 0x32d42938c990bb6 0x3a44b4807f0c16 0x28ec14f804b01d6) (w 0x1a346444225837e 0x280c1a584a5107e 0xa7c02580e7044a 0x20ec3198a3b0532))))) (q (q (q (q (w 0x3a4701404b837e 0x124026814a844b 0x14640e78950848f 0xe9c4c541cf86fa) (w 0x76c1d182d884bb 0x13b471241db8f3e 0x96c03e8a7c84ff 0x2f946478cbd042a)) (q (w 0x2d1214fc1e7037e 0x8215dc05300ae 0x6640b081631b86 0x83c34d42e5832a) (w 0x31cc54483eb0712 0xc5c40481e70afa 0x253c41f8321064e 0x83e247832b107a))) (q (q (w 0x1b7c390844d0c1d 0x4fc106883b153a 0x8841648b2b041e 0x20fc32083171012) (w 0x123c195883d129e 0x836190851d064e 0x1c34d81c51311 0x1b74107820d106a)) (q (w 0x190411086d90d9a 0x20fc18b88091656 0x123c195883d129e 0x157c53f830a8683) (w 0x83441a813f0682 0x221a185c3171012 0x1b7c3a686410b0e 0xc2c52483268683)))) (q (q (q (w 0x2cac10688350682 0x83c32082210592 0xcac41e894f107e 0x83e18b8809091e) (w 0x87c3e481c51521 0x20b440786090932 0x83441a86d9041e 0x190411082c91656)) (q (w 0x253c41f83171012 0x2a74247832b107a 0x83619083171012 0xa742fa827d11d9) (w 0xbc01688a2841f 0x9f6226845e805b 0x228c40f834d0009 0xd061a68a328617))) (q (q (w 0x2c4a10fc21f1bb9 0x26b444a43438106 0xd260fb8d60868f 0x27545c443618702) (w 0x21445df88148727 0x6c00a8046872f 0x6e2278015803e 0x7400980190019)) (q (w 0xf166c48014803f 0x29da1e8c4bd0a15 0x13441e243db8962 0x2d321f9c4b11376) (w 0x217c306846909e6 0x37e427480148807 0x72c2d08b3e880f 0xc3c0818188881b))))))) (q (q (q (q (q (q (w 0x1864310861f001a 0xa5c63880b3015e 0x1c7c65f85c903fe 0x7e1bc862d003e) (w 0x16a4059c1cb0a71 0x72e10688268313 0x131a106c2510f9d 0x2a40b5440f898a)) (q (w 0x14602880cb012e 0x14422b845102d5 0x2a6056801480a3 0x2712095c12b0f1d) (w 0x2294506407180e2 0x200c0a44429805a 0xd041a78cb6885b 0x117222fc81f1146))) (q (q (w 0x334212826f080a 0x11146ba426f812a 0x4d4674445d8852 0x118e1e181fb0106) (w 0x1a5223fc3b31165 0x37a224ec6cd000e 0x28446f041e983d2 0x81e14782068947)) (q (w 0x35fa147c2d711a1 0x264448185e10452 0x18cc151844910ae 0x7442d4892085af) (w 0x1afc0e441d1865a 0x1296557837f0286 0x83c2c38cd91501 0x2924351830a8953)))) (q (q (q (w 0x16410344ad8592 0x81e190877c80b3 0xb4616880d10611 0x196a25cc2c915e1) (w 0x1b62262c65f04b6 0x4d45c844c78ff2 0x20c043859a89a3 0x5fc0b0800c89bf)) (q (w 0x2ee404b8083010e 0x25c1a1400d8586 0x13fe1318015008e 0x740098019008d) (w 0x239c0f0845c8027 0x198445640199456 0x5bc1e9401d98a6 0x149e50989468a0f))) (q (q (w 0x3292298c103018d 0x2a8a29bc22f15ae 0xc5440a453f9c16 0x228c6ca881e8a8f) (w 0x2a605480ca8a9f 0x24e414389c10859 0x2a65dc80a88197 0x2ee405484530029)) (q (w 0x14845d742c38586 0x183c178870f0e42 0x36406886d10da6 0x25642db845d03e2) (w 0x11765b782c90c92 0x25641b685b70031 0x5ac27681f28aab 0x4c2d385a91446))))) (q (q (q (q (w 0x15661ec858082d7 0x37622b3c9f51485 0x114c05688f909da 0x26da2b4c013026e) (w 0x15ae12485c1075e 0x15c62df829d1881 0x15ce1778d9705e1 0x2b5c38283a11715)) (q (w 0xfc45018741037a 0xb2c652834d1252 0x135426b8641045e 0x15ee0ef823a8aeb) (w 0x15f65788213058e 0x18642e585990029 0x1dba2c1c6010bf2 0x634385458995f6))) (q (q (w 0x306c5c9458f8776 0x11c4247878d0b33 0x16ae1be85388b3f 0x16b64f582270fe5) (w 0x9ba2d7c4ed189d 0x58426f80470076 0x8e469381830686 0x4c04a82b506d2)) (q (w 0x114422b80148077 0x14404980208307 0x52028c4df084a 0x358c02880cd012e) (w 0x18443ff405189be 0x36a211cc477178e 0x9be00b880d0de6 0xad66268afb0ecd)))) (q (q (q (w 0xb2415a84f7079d 0x1bcc41a426f84de 0x2d141d5826f106e 0xce412084f1026a) (w 0x2c2c34388fb0752 0x39c14082bb0632 0x2bd401e8e0f0732 0x18a400b847105b2)) (q (w 0x160a137c4b30ba6 0xbc2140cb2d0b3a 0x2460f382c90122 0x9be009826f0015) (w 0x2db447d852f193d 0x10ca15ac2d90cfa 0x23c2768199093e 0x36bc00a82890516))) (q (q (w 0x19bc1bd85a7071e 0x4c1b189ab1ae2 0x309c0b987bc811f 0x2443cc41738cde) (w 0x2052144c5af0f46 0x1e4408428b93b6 0x212215dc84d108a 0xa2c1648c4d13b6)) (q (w 0x21042af880c8517 0xc6414482bb0516 0x39c16c800b002e 0x1e2a144c01315ea) (w 0x1e1c3c7828b93b6 0x9bc15a80170512 0xd3c43f426f871a 0xebc1da85fa8513)))))) (q (q (q (q (q (w 0x2d8431f8996856b 0x7fc61542bb90b2 0x1fcc15d884f077a 0x18bc0cb8d710b4e) (w 0xd8c7008b6d1356 0x8ec0b941978026 0x1dbc42a87db13fa 0x21646138a01030a)) (q (w 0x65c42381bf077e 0x2db45b0861d0c9a 0x9bc3c683631356 0x2b820b9c26f0412) (w 0x29409c8055047a 0x5ac50b8a1917d2 0xde4497819d0ede 0x4c1b188590f52))) (q (q (w 0x14fc26880208273 0x1ea4511871f0b5e 0x4e40738aa3018e 0x19b209cc62f08e2) (w 0xc8c06e8deb080a 0x2940cc8a3f012e 0x6743b78855142e 0xde409b815d125e)) (q (w 0x4e41b188590f52 0x98455141398026 0x216403f813901ce 0x1a043c6883d0412) (w 0xe3a09cc26f02e6 0xaa43d4815d86f6 0x5ce00983631ae2 0x265c42784630b11)))) (q (q (q (w 0x1dbc42a8342832f 0x1f6c3d48197033a 0x309c42c863f030a 0x2d843268b6d06c6) (w 0x11a0b9c173077e 0x13fa0cbc7db018e 0x137c01d88850842 0xd8c4ad8a23057e)) (q (w 0x6742c4403b8026 0x4d401d82a98ede 0x8fc55142bb907a 0xaec11fc7db008e) (w 0x1a043d4836312b6 0xa020b9c83d02e6 0xbc1d042818c96 0x1e3409c81728577))) (q (q (w 0xbfc104413984de 0x28fc71287f282e7 0xb665118379026e 0x5844ad87530329) (w 0x73c0cb8a710673 0x4c238862b170a 0x13ac3ed853e86d3 0xda61b4846309da)) (q (w 0x1ea41b489db109d 0xda642c88fd0ede 0x285c1d4c34b14b5 0x1334427442188c6) (w 0x1dbc1b488470842 0x217442c87a911fa 0x4c097833886d3 0x57405781768673))))) (q (q (q (q (w 0x158455185cf17b2 0x80c1e184ed0b5e 0x276c4278b850a32 0x18bc42c8471032e) (w 0x2be09b83790e3e 0xe3c50b80a50559 0x281c500834b0ede 0x4dc0578847037e)) (q (w 0x1ea4009885906f2 0xda442e81731026 0x20f43c681390d1a 0x73c02340af84de) (w 0xda6238862b170a 0xb9c1c7894d1109 0x32c38b42e78026 0x21c2c540cb957a))) (q (q (w 0x10860098e230126 0x5844ad817902fd 0x333222bc01301ee 0x9041618885147e) (w 0x11c0528083047a 0x1dbc2108a7108ae 0x4c3d480cb033a 0x9061af8a04847b)) (q (w 0x135c41e823d0431 0x8f641e885d09aa 0x2c1a23bc62b1709 0x12e404884f306da) (w 0xb243208c4b0cea 0x16b427584768123 0x2bbc090449f88e2 0x116404b80dc899b)))) (q (q (q (w 0x137e15484598026 0x204c1bc84cd147e 0x10c24f884f0122 0x2462988a7108e2) (w 0x3dc19c85af1545 0x24629880910042 0x388c4c087530aed 0x6744b4876f03be)) (q (w 0x174c03c884f0196 0x40c49b8091108e 0x6b43f940cb8026 0x6940cc81650856) (w 0x204c1bc81370242 0x1332065c4710196 0x213c03c881306f2 0x32c538804708ee))) (q (q (w 0x24442385d308e2 0x232065c4d709aa 0xd7c0ec804104d2 0x26c1d281851302) (w 0x11a020c0130206 0x32c51f804109be 0x2174057823d0122 0x9bc41e878d0272)) (q (w 0x28fc205877e8083 0x5fc30b861d0c42 0x5840b680e50672 0x10407b812f0e3e) (w 0x5fa020c26f08e2 0x388c0498355099e 0x1ea2008c1030022 0xbc2020c26f0082)))))))) (q (q (q (q (q (q (q (w 0x2361d082bb01d6 0x2461e381311025 0x2be27084e50af1 0x1ea457187ff1155) (w 0xe8c5bd8b9d0c56 0x14c42438c650fb6 0x314a065c4b108e2 0x2ad209cc587148e)) (q (w 0x265c427899d0416 0x4c25884710986 0x2b8c11c88aa82db 0xfd464b8ab514e2) (w 0x190427a816d0272 0x21742588509086a 0x1ea400988590122 0x12c428480cb108e))) (q (q (w 0x142209cc0410352 0x279a065c4b10196 0x1a2c1f940338066 0x4e609c804102db) (w 0x2e842728d670029 0x6a634484b70cf6 0x139c3d389db0f45 0x5c0d4893116be)) (q (w 0x6a60208139096e 0x12dc0d880df0789 0x4e40d480df8d0a 0x30dc00a40418082) (w 0x19b46eb8ae10c32 0x166209cc0130c56 0x10409f848f08e2 0x9ec5b782828083)))) (q (q (q (w 0x36143b741a986de 0x256c11f81350076 0xd8c42c80410f52 0x21c21241ad907a) (w 0x2b40cc8a710126 0x6b43c64093857e 0x6c609784ae835b 0x76642789db10b1)) (q (w 0x29c411cc457008d 0x118c134c421047b 0x361413dc76f04df 0x1e343d488590082) (w 0x20f40d6885d03b2 0x1ea400987e9035b 0xa0e6ae814e83b3 0x5466680a504d1))) (q (q (w 0x9a2049ca3f0126 0xd0c13442bb88b2 0xaec0498885012a 0xb04216819d0ede) (w 0x312c1a786d90026 0x6b440f834d109e 0x76442e878d107a 0x24e15d809283b3)) (q (w 0x7643c6826f0505 0x9a40ce827a84d3 0x7660ec878d107a 0x9a61a6834f0db1) (w 0x10427d426f9426 0x25456787f284f7 0x24c3a9888512ee 0x9ec0ce876f0576))))) (q (q (q (q (w 0x20f43c681d901ce 0x1ea400981ad0582 0x101450c40938432 0x25c11d81ed035b) (w 0x5cc40982d90646 0x285c53880a5055a 0x6743d4876f051a 0x1e34020836311ee)) (q (w 0x7660098093107a 0x4c15680c3030d 0xe3c1a589ca8187 0x82409b83790186) (w 0x23dc0ce87a90ede 0x1040ec885d0d1a 0x1e3441e88590126 0x133422c8a3e830f))) (q (q (w 0x4dc1bc82630042 0x86238871f0ad2 0x24bc0ce876f0412 0x1e3441e8093030e) (w 0x98c11e41d98f52 0x85a11ecad3093e 0x6fc170428394fa 0x3204427823d108e)) (q (w 0x4c3b787e910ba 0x8f40108812847b 0x9ec0ce81410ede 0x20f43d480e901d6) (w 0x61c049878d03b2 0x24e02783d48043 0x8453780af0195 0x24442e804110b2)))) (q (q (q (w 0x1645e740cb8042 0x1664d081210c46 0x2d60cc84cd0169 0x22120c3c0130495) (w 0x4c4c041d98026 0x92e0098a10847b 0xfba13dc0130729 0x4c57c42ad8026)) (q (w 0xb660098d2e8577 0x2422191c0131a51 0x4c69a43438026 0xe960098d70872b) (w 0x289a1e2c0131a61 0x4c69343ef8026 0xfd60098ac487e7 0x1fa2202c0131b5d))) (q (q (w 0x4c0f944258026 0x127e0098ab483e7 0x1fc2005c0130015 0x4c49b44af8026) (w 0x3ee00980fa896f 0x5e2266c0130eb9 0x4c0c541798026 0xb9600982e48317)) (q (w 0x3c2267c013197d 0x4c0f640f18026 0x37600980dc83db 0x82009c0130945) (w 0x2ba2010c0cb02da 0x32e2388b711412 0x31da02cc0590331 0x4fc2cf44a38546)))))) (q (q (q (q (q (w 0x137e1c680218042 0x2022270c3151021 0x4dc02c44e5862a 0x77410b44f186f2) (w 0x12cc01041dd83c6 0x18a44828b4483c7 0x14260738af489ff 0x1fc27f81090296)) (q (w 0x14be1c8892a89ff 0x1e9c18481090195 0x18a470882c903ce 0x14bc27f8017109a) (w 0x9ba2b0c0170c52 0x207c6258c8109e6 0x2134708826f8592 0x13fc42d8509002e))) (q (q (w 0x42464044ff8ac2 0xc643be87730196 0x14bc00b87870c52 0x32e27f80170c52) (w 0x1e2c00b89db0f0d 0x137c27f80cb0f1e 0x1e8a065c1e30042 0x13fe41b880d11c2)) (q (w 0x66c3a887db04b9 0x18a40ed879f16fa 0x66c057800a8337 0x2e01080cb03c6) (w 0x20ec41a8a6d0d9d 0x2c1c8863d0d12 0x32c0f186290082 0xcac010801709be)))) (q (q (q (w 0x252c2af400b8042 0x11c42b780171082 0x327c42440418966 0x174c03c40cb8042) (w 0x66c64f878e8337 0x137c010800b0196 0x1e144a5826e8197 0xa7a0cdc4b308e2)) (q (w 0x66c5f2834d04d6 0x15bc2e980410196 0x10626f800b0042 0x76408480c51689) (w 0x1d7c5648ae70296 0xbcc0ce834b0f32 0x6fc03f85d3125e 0xc643be880b1296))) (q (q (w 0x18a400b84710966 0x842b7868709be 0x1a1c47d80410016 0x20d2020c0210016) (w 0x20dc404878300f2 0x174c00b831901be 0x1a1c02088fb0ade 0x2e26f800b0042)) (q (w 0x2a020c5c31275 0xa5a005c0210656 0x8f40fb80ab0f8a 0x23f43b782bf071e) (w 0x44c43087a906d6 0x2c4188a4d109e 0x2174346821910b2 0x13d4526884f007e))))) (q (q (q (q (w 0x1e34005883110b2 0x44c6c1884e8043 0x250a03cc00b1062 0x3bc2e7829513a6) (w 0x31615981230522 0x7dc411823d12b5 0x108c20f823503f6 0x382a065c37d039e)) (q (w 0x31406586110ffe 0xdf428c800b0a1a 0x32e0718638818b 0x76411e810f10cd) (w 0x37e0be818102fe 0x17340c38c510165 0x1fcc1e080b10866 0x5840b181650b36))) (q (q (w 0x11f4062850501be 0x2446d8d650906 0x24428c81cf06fa 0xdac1d4838e8167) (w 0xe7c11840c590c2 0x1504005883106ae 0x31442e40df80f2 0x31615f88590122)) (q (w 0x285c02880a51999 0x62c1c5885912b6 0xafc06285030a0a 0x1e4059884701be) (w 0x2164010883d0f52 0xdf455c40b38f1a 0x2c418885900f2 0x3dc0b08bd680f3)))) (q (q (q (w 0x1f4a028c0510fe6 0x108440e805107ca 0x20f43d480df057e 0x2cc03c884710b2) (w 0x8610c80210f1a 0xfc028ca4d109d 0x20c201fc00b1062 0xe3a028c00b00a2)) (q (w 0x121c42a80a502ee 0x23f431182db0ede 0x4cc3168379061e 0x5cc41188130406) (w 0x1a343d48e0f19ae 0x216401f84f50982 0x314a03cc78d0016 0x44c64a80b392ea))) (q (q (w 0x4b451a40c5883a 0x388c1bc8d65142e 0x3be1fe83f881bf 0x112444a85b510f5) (w 0x4b2087c07f0546 0x2b471383550026 0x4e1bc87f301be 0x318404b80dd0fb5)) (q (w 0x1dbc6b180130012 0x3bc62984c3021e 0x20f428c88130c5a 0x216403f841d018a) (w 0x1e43d4800b1062 0x216401f885d00a2 0x21ca009c78d0042 0x14632084d509ae))))))) (q (q (q (q (q (q (w 0x388c06f809703d9 0x28043b78d630f52 0x20f40778c530986 0xd2c1a6834f00a2) (w 0x6fc1a28a071026 0x217420e8013108e 0x1e34010807f007e 0x4e005883110b2)) (q (w 0x2172010c163030d 0xdc201fc859007e 0x2d34075881f0682 0x1bb437c893f10c2) (w 0x1904009865e80f3 0x10740e040c5807e 0xd3400588591062 0x1f1c062803f069e))) (q (q (w 0xfc32088590026 0x37e0898974818b 0x3be430893f1275 0x1e344218bfb01be) (w 0x31401f86410026 0x21c2009c00b1062 0x28ea01fc6411276 0x31603f814b05d6)) (q (w 0x37e2c285190b55 0x82087c4250025 0x4b4411842f014e 0x114c05688f915da) (w 0x2c188884e8043 0xf842278df4814f 0x36cc1c088748247 0x5de0758e2e825b)))) (q (q (q (w 0x204c2a085d3025a 0x2c418878d0026 0x1e3448f8314825b 0x1e3400985d302ee) (w 0x4b400588310a82 0x73c17340a7814e 0x9da096c3810582 0xaec25b812303a6)) (q (w 0x1a2c005801f058a 0x116441141778c5a 0x61a0bfc20b0fe6 0x9040c880ab02ae) (w 0x1c7c010817f02ca 0x225415485b5058a 0x424009810f10ba 0x29c089881306f2))) (q (q (w 0x13d426088310f1a 0x10bc13b40218016 0xde416282bb02c6 0x1a2c5ab8d76821f) (w 0x6fc6028cb082af 0x244238bc10a2a 0x55c6b2845507da 0x4c345884f0246)) (q (w 0x8441e831502ee 0x204c1bc81090026 0x20c43c680a70226 0x43c26740098016) (w 0x860ce80668027 0x19e3458ddf099d 0x1ea2053c4f31c5d 0x10ac6d240098012))))) (q (q (q (q (w 0x2e4213410f919e 0x148c2ee85e30b7e 0x222c00440b98386 0x23fc1c488ca8247) (w 0x204c16483b3060e 0x2c4188009062e 0x55e00588310932 0x48a0bbcbe5108d)) (q (w 0x10745ef415782ae 0x23c45e284d712fa 0x5fe222864110c2 0x4920c5c3831335) (w 0x226c24c841715e2 0xb24430836f06da 0x1c0470f89c68323 0x27a0cdc0230d1e))) (q (q (w 0x30ba04fc5a70b52 0x66c04f866d04c2 0x1dbc03e81ab108e 0x6140918117022a) (w 0x24418815701fa 0x70642e800b06c6 0x23c20e9c8cd07e5 0x2418b88130382)) (q (w 0xfcc1bd88cc8383 0x13d407e81c10186 0x240ab87a90212 0x76e42c800b10ba) (w 0x704040808504f5 0x5640aa848708ea 0x21642c800903b6 0x1ea4042842510b9)))) (q (q (q (w 0x204c0bf8858810b 0x20c40428009062e 0x124467941558016 0x2f9432082c907aa) (w 0x7062238bc500fa 0x19d41b788d51129 0x76e32085d30822 0x78e1d3828512f1)) (q (w 0xc5c40984d70381 0x13e400588310012 0x2942b641c1888e 0x78c13380471c16) (w 0x3f43d4810903b6 0x1464409800b0012 0x7620edc84f0ac6 0x76c0bb418b8316))) (q (q (w 0x3f422b818b1026 0x1ea408484d509ae 0x204c3d281c10ede 0x2c4188009062e) (w 0x48c0aa86410cbe 0x1602042c08502ae 0x8041f94123841a 0x271c05880630ede)) (q (w 0xe4205859b0fe6 0x121c24581590732 0x125424c84670756 0x3f44bb895b030a) (w 0x222c3d480850696 0x217442c8a4d109e 0x18e00588310012 0x54c0a886371abd)))))) (q (q (q (q (q (w 0x1ea4042834b00c6 0x20c404289830012 0x1dba031c8590016 0x7ba058c9230336) (w 0x1dba0a8c76f00fa 0x2449180b10356 0x33aa058c0850696 0x5443368d950c7e)) (q (w 0x1dbc0d58847013e 0x217405880fd030a 0x2fcc0318115022e 0x2141a5888b10b2) (w 0x20c400483171026 0x2040e9409f8016 0x166c04f80c30316 0xd2c07e895b0162))) (q (q (w 0x216427a87a9010a 0x45c08a81091116 0x2418b881300c6 0x18e42e800b1062) (w 0xd3c02885bd1129 0x21644788063069a 0x7645724051810a 0x142031c5a507de)) (q (w 0x357c1724051877e 0x13bc6e887f30136 0x6141b58bdf0822 0xd3c26a84d710c2) (w 0xd2c00480fd12ee 0x20600584f50f52 0x13ea04dc44709f1 0x1b7435d809b033e)))) (q (q (q (w 0xd3c040886106de 0x204c028885d069a 0x214004813f062e 0xe461787b480a3) (w 0x2c9a040c185039e 0x2166fc85110de2 0x6144ad80fb10cd 0xe2c45b84871ba2)) (q (w 0xaac07e8085070e 0x20f43d48009097a 0xe44f3408580a2 0x3fc6b282ab0a16) (w 0x20f400484bd0562 0x243d48d5f00a2 0x44c4064009810a 0x1da201cc0170276))) (q (q (w 0x1463b1876d149a 0x142042c38d0011 0x2204486836b080a 0x19f418c880d0072) (w 0x20dc428813b06c6 0x21400588f3002e 0x293447940518012 0x14602880090016)) (q (w 0x2d241c68bbf1c21 0x5c028809b909a 0x146005800911e6 0x12ec1b1897f12e5) (w 0x14600480511262 0x27e00588f30011 0xc6400b817f1019 0x27c526800900a2))))) (q (q (q (q (w 0x20dc5df8e128163 0x2c40058827002e 0x2ac2058c009010a 0x3ee27e896d057a) (w 0x5c4268aeb1c21 0x2400b884d13ae 0x214058800b105e 0x5c52687868163)) (q (w 0x2400580b1125a 0x245a480090656 0x1bfc00440b18162 0x2c17140ff8162) (w 0x31440f41178012 0x60c63089fb01ce 0x3fc3d184e3080e 0x45c1a288410226))) (q (q (w 0x1a24288808500a2 0x2c400484bb002e 0x14604281171906 0x250452680170459) (w 0x14602880090016 0x24b46d589e90275 0x24005808500a2 0x2400b809a80a3)) (q (w 0x1460058051105e 0x2f5204dcd89080d 0x142a058c89b0f2e 0xb0c3b8409b8136) (w 0x2cb2032c06500f6 0xe44a940c58502 0x3fe04f80850012 0x2efc08bc4250f31)))) (q (q (q (w 0x5c1cb80ff02a3 0x27c04280510012 0x3fc12480fa82a7 0x27c04281530c82) (w 0x3fe21287a281f7 0xe40c8415182a2 0x5441cb85d3101a 0x2400b809f00a2)) (q (w 0x24ec6594039810a 0x504177834d069e 0x170c42f84990c1a 0xe45df83b1112a) (w 0x5c07d8151072e 0x27c04280510012 0x1e6425d809a802f 0xe45df88090d0e))) (q (q (w 0x2404f808500a2 0x10c0234017802e 0x5c18c80088073 0x243d2813a802f) (w 0x23d40058017125a 0x241958009002e 0x11ec0cb4009810a 0xef41e1849b0a7e)) (q (w 0xdf428c81f70aba 0xe9404787a30c56 0x14e40be85b08017 0xdf428c80cb0a76) (w 0x2c42880178c56 0x2122005c47105fe 0x2e073800b1a22 0x12412780cf187d))))))))) (q (q (q (q (q (q (q (q (w 0x283448c85e306d2 0x1dcc1cc85850b5e 0x1302028c53b0a72 0xb2417786330016) (w 0x2e00488cb036a 0x39c419887d16c1 0xb24177800b0a56 0x2160c9884c8017)) (q (w 0x198c31280e30301 0x18ac1be85190a72 0x39c17f8363010a 0x11c400486330d1a) (w 0x16bc4ad8368811f 0xd8c3cf853b0137 0x23c41b837d0a32 0x23e00486330d1a))) (q (q (w 0x23c42281931069 0xdf428c8050811f 0x1e1c3c18785088a 0xb24177808f0f16) (w 0x2732028c8cb036a 0x1e7439d861503f6 0x73c28c8e0f090e 0x1304415895506fa)) (q (w 0x39c319868d00a2 0x14600482c905de 0x216164808505dd 0x20da00bc471002d) (w 0x6d417f8017010a 0xb2417780e71196 0x2431984c10ca6 0x23e1b78cb6802f)))) (q (q (q (w 0x20d42aa80191656 0xac00b809f908a 0x5e16482ef1196 0x1e1c3c280df1191) (w 0xdf428c8a5081bf 0x216238808501c7 0x2834595806d13e1 0x12341cc8085105e)) (q (w 0x21616482ef01ce 0x209c41b847101c5 0x12340308e0b010a 0x5c16482ef01ce) (w 0x2c46581b501be 0x2c06f809f00a2 0xbbc0da802b00a2 0x121a005c2c91196))) (q (q (w 0x9e46168c0108ce 0x44c62e84c10612 0x18cc28e800b091e 0x3a407388cb0056) (w 0x5e00482c905de 0x232c01589a70015 0xc22028c2c905de 0x284c0b786950126)) (q (w 0x111400c836f0db2 0x216c030c2c90aaa 0x2045c08184810b 0x21341b180818916) (w 0xac030809381ce 0xb2417780e91196 0x38e030882e813f 0x147c29187150485))))) (q (q (q (q (w 0x232432084d709aa 0x3ee46582c91396 0x11c407d809f0109 0xbbc074802b01c6) (w 0x269c46581c30592 0x5c16482ef0056 0x202042c8cb00a2 0x253c1b1808188e2)) (q (w 0x20ec41b8a5b107e 0x39c00b8051010a 0x5e00482c905de 0x6d400580df0111) (w 0x2e00b80091196 0xb4406982cf0f11 0x9b402482210d46 0x122c1cc8a0d1232))) (q (q (w 0x1e3c3c0847106c6 0x2c0e18a5b0112 0x39c00b878b0f06 0xb2446582ef0056) (w 0x1554047400b8012 0x61a00bc0190852 0x4bc0d181990156 0x76455683690eda)) (q (w 0x14ec0c483990b5e 0x20bc3d3837d0a32 0x9540da8017109a 0x18200cc2c905e2) (w 0x3a40758445041a 0x1e9c04d8aa28093 0x124073884d105e 0xbc200cc34b0032)))) (q (q (q (w 0x1114024820d002e 0xb2400c885b00a3 0x183c5c58a1a8033 0x5c38e874d005a) (w 0x2cac36c86df08be 0xb2417886410442 0x1860278bfe802f 0x1a54509816f0612)) (q (w 0x3ac07486d90e06 0x19041a68221002e 0xb245b580191656 0x5c0288844802f) (w 0x4bc22b40178592 0x2d541b487650033 0x6d429d83990b5e 0xb2451782f1104e))) (q (q (w 0x20dc28c837d1076 0x338c0cb40518f3e 0x6241e2895b0a7e 0x18ac4bb851906fa) (w 0x23e15f838e810b 0x18ac04280cb0301 0x209a04dc51908e2 0x39c075809b0462)) (q (w 0x20dc41a879f00a2 0x5e1a582ff002e 0x1b2c11981f11221 0x42c377869306a6) (w 0x14612a886f06fe 0x9a404fc7890a4d 0x144320834d0442 0x1fdc17887c904aa)))))) (q (q (q (q (q (w 0x23c3b640cb8592 0x284c0f0802106d6 0x190411082690d2a 0x11c4049868d10b6) (w 0x3ac0748049105e 0xd2c3198b6b0196 0x8600480170a3a 0x253a024c09f0db1)) (q (w 0xcec0d040818102 0x284c35c89390612 0x88413482370092 0x20fc5958641069a) (w 0x32c07380eb0102 0x1474010883b106e 0xd2c00482c9002e 0x9a40448bae802f))) (q (q (w 0x1c2452185bf0b7a 0x1afc36185850732 0x6d40e385390a76 0xdf40048445041a) (w 0x863c387850a32 0x1e3c3c080850ee5 0x11ac3c040818112 0x1c7404d80ed0c1e)) (q (w 0x8843b982690d4a 0x228c07380810c82 0xb2417f87850042 0x1e2c21487870696) (w 0x6a2010c0090f06 0x1c4a040c2c91292 0x1b7426b84d51696 0x216320834d14da)))) (q (q (q (w 0x244454a81e108b9 0x2242c08331165e 0x8340108081010a 0x5c3c58783088a) (w 0x122005c0090016 0x15fc58f40179272 0x7ac22285550b6e 0xbbc07488cb0056)) (q (w 0x4d401d40218592 0x2a8c4ad8867032e 0x23e4228363030a 0x93459581c310b6) (w 0x20bc3d38a9d163e 0xac07380e90042 0xb240f588cb05de 0x155409140218fae))) (q (q (w 0xb240f589db088a 0x1db415f8c888127 0x10b4329819d0d1a 0x7ac31986d91b2a) (w 0xb2417880210696 0x1ec01a409b8012 0x42401d876d006b 0x26c1a68b2f10b6)) (q (w 0x24c3d387d7105e 0x33b458f403b8042 0x7ac01d80eb01d2 0x23a01dc0210592) (w 0x216c2a78a8f01ce 0x8bc595825504b6 0x20bc3d3803b049a 0x1f5c16481eb0126))))) (q (q (q (q (w 0x239462040218042 0x96417a403b9292 0xbbc01580e9163e 0x153a047c2c91196) (w 0x16dc4ac82c903d6 0x1b6439185b7112a 0x25645de82c903d6 0x9442ef40938b6e)) (q (w 0x256404780930137 0x8441d85b703d6 0x214a010c00b0592 0x71c52d878f06c6) (w 0x10a42c085851196 0x15fc36c86c30bba 0xec4ed8959088a 0x843c587830b6e))) (q (q (w 0x2304177400b8016 0xee1528cfa8043 0x5bc59d8a0d033a 0x2a54389802101d2) (w 0x1a6449d86e1117e 0x8636c86dd0dbe 0x148c0fa82a50bc5 0x1b8c2228baf0d5a)) (q (w 0x151a047c6930e16 0x34e004809f8062 0xbb4015808f13e1 0x11ba071c2ef01d2) (w 0x1afc28b860f16b2 0x2d64542413b838e 0x14842f1860f054a 0x1340fa839b0a46)))) (q (q (q (w 0x38c0368a0d07aa 0xbbc01580e90276 0x8432482cb05da 0x135c03c402b888a) (w 0xac47880d3178a 0x111401086491696 0x23da015c4450ab6 0xf541ef81471226)) (q (w 0x1c2c1b883bb117e 0x1114349869d0dee 0x38e18a880680f3 0x1340a681518d42) (w 0x34c03c806d07aa 0xbcc30380eb12fa 0x16f45a8822505da 0xac117822b0afe))) (q (q (w 0xbc506402b888a 0xec5d7407980ea 0x2ccc38486e5033a 0x71c35f86c70d86) (w 0x1e42de85bf088a 0x364516403b85e2 0x2eba0a9c14b141a 0x1ba438682a51482)) (q (w 0x36c52987130e2e 0x2ccc0ce8153028a 0x16f42df8445011e 0xf5203cc2f100f2) (w 0xea047c06d048e 0xccc19a88bf00f2 0x34c2c086490662 0x1114047802b041a))))))) (q (q (q (q (q (q (w 0xd344af403b8b7e 0x8342df803b00f3 0x160201dc4450056 0xf64222820d0ab6) (w 0x2284334893a81b7 0x36e1ec80db0c82 0x1114015820d0076 0x34c0a88b328077)) (q (w 0x22b20a8c03b088a 0x24ec0b788bf0ef6 0x544320834d04d2 0xac10685bf0b7a) (w 0x36c01d80e9088a 0x1384222802b041a 0x19244cb402b8016 0x16dc2bf81270042))) (q (q (w 0xfc2c04021888a 0x49c2bf802107b2 0xac27084450b6e 0x2c27240218016) (w 0x2e00588910042 0x2c010c6330411 0x11c4090402b8012 0x1c446a585728077)) (q (w 0x16f451c83bb117e 0xff43508567011e 0x240403f8a0d11e2 0x2ccc17f8571088a) (w 0xfe1b180090062 0x11c2428623020d 0x1d8c1bc871f051a 0xfc260882b0f3a)))) (q (q (q (w 0x28341cc86330062 0x24599819d00fe 0xb1c35082ee807f 0xe3c1a5823d1b0e) (w 0xde422281370186 0x41c1638572811f 0x28e407387db117e 0x107447883fd091a)) (q (w 0xde404784c11066 0x1a343d5885112e2 0xe643198b33007e 0x2c2b8807f141a) (w 0xa4a01fc02b0012 0x135449d84a9039a 0x15c450688f110c2 0x1fc3bd84450956))) (q (q (w 0xfc480880f0c82 0xae005802b05fe 0x13f426e84370791 0x2194398874d09f6) (w 0x1fc49789391676 0x860108008807f 0x2af4026c04d0b1d 0x39c55183990b66)) (q (w 0xc4417892f12a6 0x5ac114408f8012 0x80c3108a190aba 0x256c11f83c3020e) (w 0x1e9c3b6836306f2 0x18ac010808f033a 0x18cc42d8031105e 0xf8a047c84d0012))))) (q (q (q (q (w 0x11c10a83a705d6 0x11c435680431812 0x3a4039807f091e 0x175c41740db925e) (w 0x211428c80db024f 0x24bc4a980e907d2 0x309414b415180e6 0xe3c11e80ab03fe)) (q (w 0x38bc417415386f2 0x28ec0848137037a 0x1db40a982990186 0xbfc38f8151033a) (w 0x194c34687a70042 0x18cc015884d011e 0x28e2015c0090016 0xebc4cb88f10c8e))) (q (q (w 0x16dc52183ff1202 0x8ea047c07f141a 0x276c0474151835a 0x1ab2047c00b0056) (w 0x2a8c1cc85b3076a 0x24bc4a980e701d2 0x3720aac7fb00e6 0x154c04b805502a2)) (q (w 0x8fc27680a5002a 0xd8c1bc80c300b2 0x16638f81371446 0x5540ce87a70eda) (w 0x20442a08031105e 0x55204bc0090ff6 0x24ea06ec127091e 0xd2c2e189cb0aea)))) (q (q (q (w 0x30c1c7889510c2 0x1e9c1bc81370afa 0xe7420141279022 0x1db4093882f13ae) (w 0x1a3442d80dd033a 0x23c2b587fb012e 0x2400586330056 0x3244209804c8057)) (q (w 0x39c55183990b66 0xc403f892f029a 0x52a047c009129e 0x1acc021837f031a) (w 0x1e7c0d08a170d6a 0x25e3b282c909e6 0x5ac1bc8a19020d 0x1e7c06ec363142e))) (q (q (w 0x25c404804b106a 0x253c16b876500fe 0x24047883b106e 0xac005883f06c6) (w 0x150402c879e811f 0x253c40488570eca 0x243fd804b106a 0xac41d883f011e)) (q (w 0x18cc0b9408f8016 0x36a083c009012f 0x20d428c879f0e3e 0x1cc49780e907d2) (w 0x202441b807f029a 0xf7c17481d681b7 0x1ac15e8c990e42 0x41c06d8827083a)))))) (q (q (q (q (q (w 0x24bc0a680e907d2 0x1fc320877b00e6 0x8f413886d481b7 0x30c0d0838f0d6a) (w 0x25f41a0812786f2 0x5463b2883b0c82 0xd7c1f185af03e5 0x30c093838f069a)) (q (w 0x25f409b847106f2 0x20d428c80db0c82 0x202422587650096 0x20ec0048837020e) (w 0x1a6c03082148187 0x197c36e82eb0e0a 0x30c3cf40619086 0xa7462c8d3e8187))) (q (q (w 0x4de1a08c7a824f 0x1fc0a5810902a1 0x504059806082a3 0xdc0a880eb01d2) (w 0x112c0618827083a 0x36c08388090096 0x1904093877b12fa 0x276c004807f1076)) (q (w 0x20ec04786530d1a 0x2400586330056 0xcfc06e87548057 0xac3c1878b088a) (w 0x11e2025c0090016 0x6fc62682f30596 0x1e2c2b8804b0f0a 0x2c01587830f1e)))) (q (q (q (w 0x144c4538290811f 0xe6448c88e90756 0x12c55182290f0a 0x1e2c319808f01ce) (w 0x1e0c238878f0c56 0x1dcc004800b0056 0x1e3c15087810042 0x12e01587870016)) (q (w 0x1d5457b833f0f09 0x1e2c222800913ee 0x92c19786d4811f 0x2dc0cf81530d6a) (w 0x2ccc04780210ee6 0x194c320897d0d1a 0x15c431987870096 0x1e2c004800b0f06))) (q (q (w 0x150402c404b8056 0x8740108a4d0f02 0x2c3c1804b0b6e 0x1e3c3b9802b0f16) (w 0x1e2c02589db0056 0x2514428400b8056 0x12e18683408057 0x28bc089893902b5)) (q (w 0x10e448140598592 0x2fb45ef408f875a 0x19dc2dc846912fa 0x44c62e800f126a) (w 0x1354478400f8762 0x52452589468167 0x1eac27389d10212 0x2f442880810c56))))) (q (q (q (q (w 0x2062588939050e 0x534074806d15f9 0x2da205bc3850292 0x39c5a940c38c56) (w 0x2d14084814901b7 0x31e41e740dd8962 0x20406180dd0756 0x2dc026814e8103)) (q (w 0x1eaa026c4390796 0x2de25880bd0f62 0x1a0c09888bb0ebd 0x2dc2a380dd8962) (w 0x20604084350892 0xdb40a380b91145 0xeac1e7830707aa 0x27441b988490212))) (q (q (w 0x1eac5f384e706d2 0xb2405e88510c56 0xe645aa40b98962 0x2f62a38c6501ba) (w 0x2f405c8435016d 0x20600580810016 0x20405cc4091065 0x4c410440818016)) (q (w 0x204004800b0c66 0x240c1d5899e817b 0x121a06ec4351a2a 0x2dc40a8a830fb6) (w 0x1dc4258847101ba 0x2144419862b05ae 0x2f400580810012 0x88434b80488103)))) (q (q (q (w 0x19044be8939050e 0x11c0088756816f 0x27442a680cf09ce 0x1b403a81090d5a) (w 0x11c44f9814f0292 0x16fc44a40118962 0x13fc4a5801080eb 0x11c425880b70186)) (q (w 0x1194230401189ea 0xb403881a0817b 0x1fdc36e80490d76 0x19041108b2b0682) (w 0x13c4598c5e80e3 0x251c1838c2d07d6 0x1c407580e90282 0x1c616486410442))) (q (q (w 0x2d5431d40dd89ea 0x12c52d83990192 0x25f403a895f069a 0x13d400880dd0c82) (w 0xd3c02440118962 0x38a03ac81f0fee 0x38a05bc011016e 0x13d400880b700e2)) (q (w 0x24ba008c0810016 0xd0426340b781b6 0xb840f2838881bb 0x3a40a08947060e) (w 0x37616484f301ba 0x11c403f894b0295 0x2744057813c81c7 0x37406180e30212)))))))) (q (q (q (q (q (w 0x1fc320812712fa 0x2c2588ba7016e 0x103a057c0810022 0x13c26c821505d2) (w 0x1c7434a872717fe 0x1fc36c86dd0e06 0x1dec4be806101d2 0x324205bc0e900fe)) (q (w 0x14f41cc85b3009a 0xfc465281b50b0a 0xfa441480b70a32 0x1cc497814d01d2) (w 0x31ea026c82b00fe 0x175444a40c392fa 0x146429e83991922 0x329450381b51052))) (q (q (w 0x6cc061834d07e2 0x13416b813701ce 0x1fc320897d024e 0x4405780091056) (w 0x46040800b09ea 0xbca026c2751169 0x36c040cc550e5e 0x19ca057c5b70136)) (q (w 0xbbc30382cb1276 0x1342db80930ab2 0x2bc06d800909ea 0x136008800b0172) (w 0x29e2040c09b0101 0x12c43d884a7086a 0x276c026409389ce 0x16dc04040118022)))) (q (q (q (w 0x2065a980b8809b 0x440188a2f0a8d 0x367434a409b8012 0xb5c36440af8d9a) (w 0x36cc122814b021a 0xac04d807f125e 0x44247800b09ea 0xf6449d409b8012)) (q (w 0x180c17784cb0ce6 0x16dc46e804d0c16 0x2c27a809b0fae 0x3ba026c0090022) (w 0x28bc04dc3411236 0x38e01b80088187 0x33d40d08cd31321 0x43405786b70db2))) (q (q (w 0xa246d982450296 0x13d4061807f125e 0x154449d40c38682 0xec41a08ba31236) (w 0x2c02680c3001e 0x10fc35e400f8022 0x30b404c83d508fe 0x25d44a38275028e)) (q (w 0x3ac0898c5d00b2 0x151c004841d01d2 0x25d41b68312809b 0x3ac0898c5d067a) (w 0x10ea04cc41d01d2 0x285c24b8bff0696 0x2bc02181110766 0x1fc07480eb0e06))))) (q (q (q (q (w 0x1ac40af81708187 0x2ffc3908210820f 0xb2c64c8707037e 0x1ac15e814d0c92) (w 0x1cac0d084db020e 0xb5c3b880c30d6e 0x3ac026807f0132 0xac01b841d01d2)) (q (w 0x13d4018848f0012 0x24008800b001e 0x21940a18174806f 0x16dc66283b91326) (w 0x3ac00880370762 0x1c402c4037801e 0xa4c1a88716809b 0x3bc088869680b3))) (q (q (w 0x1ae320897d12ea 0x277a02cc77b00b1 0x1a5c38b86d90b1a 0x19044be806d02de) (w 0x1dec28d805880db 0x1904026806b00da 0x1c94207404d883a 0x16405b89dd0596)) (q (w 0x107407480eb00c2 0x1fc3bd812712fa 0xfa46ee406b8c82 0x3a4075804d00d6) (w 0x3c01b800b09ea 0x5ec02c404d8022 0x107466288d9073a 0xdc02683b10c82)))) (q (q (q (w 0x4400780eb01d2 0x464588c98801f 0xde1e381311021 0x136007800b10b6) (w 0x58402cc477008d 0x183c1b5819508ce 0x1f2439088e70212 0x1e242738023070a)) (q (w 0x8843d380490dbe 0xd0442682c90fee 0x1ae2708b2b0c82 0x1ec44ce80bd093d) (w 0x1ac07384b108e2 0x13442687a709ce 0x372026c00f0016 0x188c2bd406b97e6))) (w 0x1db414d80b5042e 0x36c27106f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,215419098289421144135301373970),(3,10847144930335655264275),(4,983093),(5,131956428963893),(6,72845344513005343035793448),(7,1080947481036365849),(8,16949705603341190220962476843717427206),(9,633899657944207428516792492182),(10,14631420108),(11,16948833462204113462208488191880798212),(12,118208171499665),(13,1085491219885859020),(14,2535538912147710571716303238086702),(15,5192893615457531263271939228295221),(16,100065759109161),(20,8744788131264694026292),(21,1035945570361876582),(22,37936842579973),(24,16979533911),(25,141296640532613),(26,53327991832593),(27,139104328884336),(28,9798975495),(29,999917328065290399),(30,14497235077),(31,2515296120252794374001499486552089),(32,4095641089763648651308),(35,9798992004),(36,16948833462204113462208488191410880516),(37,972885280040640565),(38,72543481961432667599994905),(40,20605102891491077868082918441514745860),(44,69823657405502941157277828),(45,37480869809114459960623112),(46,37782141857665005685907481),(47,9076694405056833142919),(48,1393962649320437424546685318499555689692725252),(49,1153060609002537119),(50,623994625623959996607456550921),(51,72846340961486831948906672),(53,309501634506917822614953205768),(54,2676403881621147778354841647527529074137571336),(57,238713322386694149),(58,20771256383536552227191100363944132612),(60,4611960767695028600876),(64,123704991252566),(65,79723788034088),(66,309519165702428367590812663852),(67,79723788017704),(68,684615321202122776),(69,684622468900487209),(70,97926681079911213450018841),(71,508954591950610457),(72,139104865755256),(73,1013428124329885704),(75,684613667505217577),(77,68723101048852),(78,294036700261193179211995393668769370193964),(79,558512880086335528),(80,8560081975006121230376),(81,3320765255822310834192),(83,277329399618297541717613813782),(84,72845824349043035328356488),(87,982955220793479184595938246662),(88,463918594066161686),(89,68727060832347),(92,123709420437590),(95,1139543211975827509),(98,77380587593332633128796335),(99,125908510998661),(100,118781573913544846685339688),(101,252570295641913349577896042516),(105,558494186174062632),(107,4612194973017929228297),(109,15101255701),(111,406090276678895526644539523096),(112,1297059234885861385),(113,86869002608693),(120,8523220015354830086276),(121,140754468110405),(122,118208171499572),(124,103365100068916),(125,309515538777346030968089518098),(127,139104396034150),(128,68009973104784121855967256),(130,1220660),(135,8265105224756295360662),(139,139104395640886),(140,1992356458997481521156),(143,1013427571419430952),(144,8191322758108935544991),(145,4575301481022420893742),(146,33854018585804027250196524),(147,549501280100622344),(148,68727664648261),(149,1013393487364014104),(150,633901471333121484849392164904),(156,626468995062089382146610790572),(157,1360484308933389308519641613150380963592814596),(174,1153024870512451743),(179,7674638251220450525319),(182,16175079639),(183,218254735982601),(188,851267750814949517),(193,123709689569425),(195,12483674284),(197,105014031974545),(198,1769943792292634630),(199,56630687965263),(203,1080989819079901318),(210,999917327058460826),(211,120410953179295),(215,37783064393050166793789465),(216,74357129229057803179778195),(220,1085495068914720932),(221,68009973244400110096007221),(228,88255274414892394825711620),(229,123159664861280),(232,9335083922380335226932),(233,42041379156344949739302383768097136776),(234,125905155432500),(236,12819202207),(238,56628003282952),(240,34088551882759),(244,56628070391815),(245,56628540227631),(252,127005875298344),(253,127004801294376),(254,16980517093),(258,819750800901324841),(259,100059182432280),(263,4612194980714175127593),(265,562979093499682854),(269,563017027187785773),(271,14647223756814452973572),(272,67073900716079),(273,11074084904),(274,29139474259987),(275,1085494519159013581),(282,1071984270166769830),(283,220455974060076),(284,716154813855875204),(285,968374537145335967),(286,1548462),(290,391835709247488007),(292,8188125263),(293,12483698833),(297,139104395993303),(303,846774597487591476),(304,108309479432200),(305,968387180253814917),(307,70126147164355527891656745),(308,1783494176009527342),(313,55529901105197),(318,309519165185730377943743758360),(319,7933032301282249064593),(321,277316099921608229407858753544),(323,247727118711201797),(324,562979093499682836),(325,1080947481842081816),(326,16979730565),(327,9076816018191838306356),(329,3689754181594427990020),(336,9334737104521325355032),(341,15101100185),(342,120406322233476),(343,426024),(346,31133160611322576867893269),(347,17181941869),(352,16174686248),(353,8892312515667676954664),(359,32989308706842),(360,30239120072723),(361,14905252968024146075666),(362,12282388532),(364,12819292332),(367,68726389661775),(379,932349587141869715),(380,12684795956),(381,11074183220),(382,463926289104052231),(389,309511305987302251089151295506),(394,1499176),(397,2213857015963320467462),(398,4612190477666853822508),(399,1117018609252900881),(400,1253428),(401,105015642783903),(402,16948752297899146146178560586592354308),(403,1253416),(404,7969556449176353939497),(406,16980090932),(411,441397847553171511),(412,122060220391571),(414,47832447131655),(415,8449153783441662484497),(416,68723436593172),(417,8191178623127905362070),(419,4612149938672131063852),(420,74357830281905344559308840),(428,490921499461754888),(429,1548340),(430,118761081897108),(432,9076883578784056729640),(434,9335083923479846879284),(435,277328795487595776311523065872),(442,132506789388328),(443,139104395984992),(448,132506789404712),(450,29138736037893),(457,77380587593332633128894628),(458,140754468872366),(459,76170812957718852141391897),(462,8389238854),(475,562979093499682824),(483,16980385847),(486,14430011444),(488,140752589668505),(493,140752589611167),(495,224306412503116),(499,3320801288466613714948),(500,309515537153829871254816047108),(502,132506252411085),(503,16980517038),(504,68723436593188),(505,1139506373907873937),(506,16980517054),(508,51132458631176),(513,31133049939868082644525081),(515,9445746398265492471967),(518,1085494519158644776),(519,53882311630898),(522,53332153065480),(524,3173159765939943784452),(525,10335977524),(526,7584014415),(528,87420906283048),(530,16980517023),(532,508960087898234885),(534,14646962521644095184916),(536,81372249776207),(545,1085494519158644788),(550,309519165185856479833627107352),(559,309515234996215998633901981700),(561,8523364123394603802664),(569,20771256442958580881072569323023048741),(571,8523395679382683246727),(576,15101255732),(580,8389255176),(590,119989651124386389173518340),(591,8523395679932774604932),(593,508963389251592209),(594,247604632505741808273891450901),(597,563012081197359145),(598,2535516618647980040922327681220612),(599,77380144830941367941718175),(603,132503030718612),(604,562980193548214313),(607,309517956260018862351150596140),(610,68727664771117),(612,432396696753373211),(614,999896434726805646),(616,74357129229057803783757959),(617,986375739501838468),(624,131948911968296),(626,123151745204264),(632,8486502191233452204073),(633,238718270792998917),(640,56630687506439),(643,1787967539536666642),(655,37782953708079925550268453),(658,5838675987),(660,2535581002109120070639040177037353),(664,15369691269),(667,309518863434048459936100737077),(671,1031444175865364628),(675,138546787041320),(677,18740379584585983085174805),(679,4575053769298483200020),(680,56629546967087),(687,454893802491289620),(690,1139528365683712054),(697,4575076286196907098132),(698,37783064370529967754616873),(712,108099036849946628),(721,8892371100941846765593),(722,16980517037),(727,1031446924644360351),(729,38487470710809),(733,37783101318059662709833774),(744,131407076245678),(748,68727664812109),(756,83572883357720),(761,16040583293),(792,563017029201076269),(816,563000534513369133),(818,454892702577008665),(831,1967616584337292349532083813761030),(839,213856219611140),(840,463901000940683289),(842,218254266122244),(844,213858904293420),(845,222652312633348),(849,108097937136992260),(850,3252501),(852,3318037),(854,3173083187703512612868),(855,3350807),(861,3318049),(862,3542180229004751282192),(866,2662693),(870,3252519),(874,216057927548972),(876,217707194990636),(878,222105241501740),(879,224854020571180),(885,3350833),(898,3318085),(902,3252551),(905,222657145061452),(906,1787978535861379090),(907,217709342736460),(909,33851952311759398404145168),(910,218259904036963),(911,12282224787),(940,17181941812),(957,563017031214538760),(964,30829748429675369062522886),(978,56630687752233),(992,463926290647785513),(993,72543998749500355939475473),(996,454892702778163205),(998,463893304023654407),(1003,56630687752217),(1007,18135842856281025699545094),(1019,30238247649287),(1021,463901001746030617),(1022,123616465476733266517180420),(1024,4612122917074501034037),(1031,8389255239),(1038,1013428677306998929),(1039,32989040254996),(1040,309519165517929411003717992494),(1046,68725315878991),(1052,563000535184474158),(1057,68725651234869),(1071,6912925778),(1072,1024062),(1074,1842001386330562566),(1076,6912925718),(1077,68725986926624),(1078,7895895594564756512854),(1083,255033179546553311831286497284),(1086,16846094484),(1088,34088551882774),(1089,84122774044758),(1091,1648384541343924302),(1095,83566507917336),(1096,3624206360),(1097,37782990552020230328475692),(1098,1024110),(1104,8389509182),(1105,30240126828564),(1108,1499188),(1110,3320765255823988736044),(1112,55528894136325),(1115,8302007724501015715990),(1116,549493036447866899),(1118,4612122899480167415840),(1119,745534),(1122,88859811125191751070040070),(1124,8389492796),(1125,32989040255012),(1127,67707742001203571594543246),(1129,14161658060),(1130,33854018585810625662386222),(1131,56630687506451),(1132,6912958551),(1135,1044962119425245271),(1141,105015642619928),(1142,454892702644117542),(1143,8389492828),(1144,7584096348),(1151,5838921747),(1153,43985163067417),(1157,1135030809477693494),(1162,1134975282261442614),(1163,4612185974616713781292),(1164,62128917102660),(1165,68723033874452),(1166,13429734148748914237484),(1170,609139043400997663483308130470),(1172,110016861775403971802210345),(1175,22542136057876),(1180,30238717452295),(1183,1024047),(1187,30240126844950),(1192,1044961022799282309),(1193,22542136057878),(1194,1139536064412590180),(1196,7382458423),(1197,12617769107),(1199,562981842882773036),(1200,9297978736455073431572),(1201,999903581552361495),(1204,454892702174330905),(1206,68725987041312),(1208,9297843639466133823521),(1210,6107619350),(1211,120409141010580),(1214,563017031214342189),(1218,1837518131426869265),(1222,74357830281905344559308935),(1233,463918594938707993),(1236,3209981195944710053909),(1238,4095641104608263618604),(1242,14497120308),(1244,68173814939692),(1247,7932955736241568268447),(1251,62126970707985),(1253,8389361724),(1261,8389533799),(1262,1002760449472315026431040233493),(1264,8892371100950437871782),(1269,1085494519158989007),(1272,247606143699950350403966803974),(1281,454896551270432809),(1283,4612194980714644938793),(1285,33853944789819433645621292),(1286,62128917086216),(1287,31131979875570177766735876),(1289,1787959290313760772),(1290,792713258540826705),(1291,846764150851944561),(1293,1648379043114541134),(1297,139102919516319),(1301,34088551653395),(1303,30830818381368988665061396),(1309,26391030824985),(1314,15301247017),(1316,391843407506776071),(1325,68727060865084),(1328,112712559730836),(1333,5838921735),(1337,8187682863),(1342,4132331908230449299472),(1347,2039860),(1349,2662705),(1350,56631425687559),(1351,59380540940324),(1355,11732678730510846312494),(1358,483383),(1359,454917444944371744),(1361,14430011540),(1362,67076719501344),(1367,22542538678277),(1376,463924641380319239),(1381,1139543212379906212),(1384,76473450461723493535613024),(1385,8892371093253319286929),(1387,33853944789827131569438764),(1389,8892375605650314944687),(1390,981902380337037398),(1398,936845489248256133),(1400,562979093835259945),(1407,9076798001593969721415),(1409,302088200883787143912926838834),(1410,15053106167432971141196),(1415,112712559526033),(1420,68726255534157),(1423,2089231806845254059076751080964100),(1425,463924644199129120),(1428,6509764625),(1429,68723168157741),(1431,33539064520726),(1433,7584096288),(1435,508966138030718993),(1437,53331481591816),(1438,37783101282034714585505833),(1439,1085497268072390820),(1445,8188207183),(1451,1153054010859307213),(1457,1153054010859307153),(1461,3763527634444456624153),(1465,7583981647),(1467,14497276057),(1477,67076719501380),(1485,8191286718314182787207),(1489,68727060881470),(1491,7969556451925133008937),(1495,12027736550504988786756),(1505,8389271631),(1518,7969709596305851031687),(1522,454896551404675113),(1529,30240126918697),(1531,558479892791304238),(1533,563017029805056045),(1535,1459221259547115524),(1548,3320801288470640820242),(1554,1958013),(1571,53332153065540),(1573,56628540252207),(1577,432396697558696012),(1578,29140346839060),(1581,8389361716),(1584,125908578574484),(1589,454892702644117512),(1593,463904850171043881),(1594,2089231806845364757556692634509333),(1595,62129319977008),(1600,463901001746030614),(1602,26391030702085),(1603,463901001410486280),(1605,16980590828),(1608,43985028849689),(1612,252556090025577527100190015492),(1618,68726724976693),(1623,55531914371117),(1629,30829600855720029130375172),(1635,7382818903),(1638,999919526551478414),(1654,499771),(1658,1783487578738401321),(1659,27204041017110589860069415),(1660,114903528841233),(1663,47833319546887),(1671,8388993063),(1674,9298172442926566744188),(1680,56826228920444157758062646),(1692,47832447205383),(1694,360325355799781397),(1697,1153054010859307215),(1740,53331011706888),(1745,3209981195944777261074),(1753,391843406902665236),(1792,140754468757692),(1797,125908712800453),(1806,62129319632937),(1811,8301967182756440096913),(1815,504459239197163524),(1829,2515169837068721618490681435766790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2632563 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xe3c0668033008d 0xae404a8183014a 0x9c41a1806d047a 0x6640b2816112be) (w 0x21342738379034a 0x1e9c408803710b6 0xa240a5810900d6 0x216c03f8341125e)) (q (w 0x2c02680db006e 0x28bc2704033801e 0xcc41784e11352 0x1d0c494404d801e) (w 0xcf402e88651086 0x24fc36c405d9b66 0xa240a5810d015e 0x17403f82450682))) (q (q (w 0x1b6004803110b6 0x24a420089dd0e81 0x1fc030895f194a 0x190407480eb00ba) (w 0xfa47174061927e 0x3ac03f83b700c2 0x13d4036806181d2 0x134004803110b6)) (q (w 0x3c0058033105e 0x52c08480928067 0x10b435d81a100f6 0x7ac36c86dd0f4e) (w 0x246c1a084f50592 0x1384026c03710b6 0x3c005882f01b6 0x1544450406d8066)))) (q (q (q (w 0xe7448d89ad115a 0xd041d882df11b2 0x210c330834680e3 0x3ac3fe8c530c1a) (w 0x23641ce807107be 0x24e46b83b105be 0x13d4036803110b6 0x24019800f0016)) (q (w 0x3c01b800a80db 0x1e9c27384f0806f 0x1362a0804d1022 0x216c0268071105d) (w 0x24c417404d81b6 0xdc42d84f5009a 0x2c007803300da 0x4ac1e3878e801f))) (q (q (w 0x11c401e849e8067 0x1e1c00584e70962 0x3c3b9800f0f02 0x231424883d2806f) (w 0x401680270c1e 0x228c164845f0e3a 0xf640f82690d9a 0x9a401e88b1043d)) (q (w 0x223c320881f0442 0x2c019878b006e 0x6d406f404d801e 0x1dec410406d9196) (w 0x3b4307802508d2 0xd3413486a50e3a 0x324365800700da 0x25f420e804d09ea))))) (q (q (q (q (w 0xdc11082c90f16 0x3c00580330c82 0x14b4016821e800f 0x296c2c382eb04d2) (w 0x19040268221000e 0x1e2c01b800b0066 0x1e007888f001e 0x2e00780330015)) (q (w 0x2c026c00f0515 0x11342394007800e 0x2fcc25c88a30682 0x2664ba8b0280db) (w 0x16346d1846b022a 0x190416488c91196 0x2be175827c814b 0x1b40578a070149))) (q (q (w 0x92c3aa406d883a 0x1e2c036877c814b 0xdc150878f000e 0x49c4af40af801e) (w 0x2d6320897d01ae 0x1a8c08c846b0131 0x146429e839919fe 0x6f42c2858d0f0a)) (q (w 0xfc46528a07036a 0x2d41a682cb0682 0x1c3c5841d0c82 0xdc150878f0f0e) (w 0x13400780af05fe 0x3fc42840078016 0x1f24568883e8017 0x1ec0a78051033a)))) (q (q (q (w 0x6d43fb881f0592 0x10943ab400f9146 0x1a0403140378ee2 0x13406587a0809b) (w 0x11a026c34b1596 0x118c028802312b6 0xdc02688330f56 0x1fdc1a581b5001e)) (q (w 0x3e164881f1146 0xd22011cb29107d 0x1e741f78e010c56 0x8c21283630d02) (w 0xd82026c0070702 0x18ac1b183951c02 0x14634084250f3a 0x5402384eb0671))) (q (q (w 0x2b4c231800d0842 0xdc02888330f56 0x2c00780e7009a 0x45c40a400b800e) (w 0x1eaa005c0070016 0x1a2c05f811f07b6 0x1c005800f8ba6 0x201c1298814806f)) (q (w 0x2e003800b006e 0xde0a6841907a5 0x52005c3150015 0x61c0d3804d844e) (w 0x7e446f405186c2 0x123c0158b6b102a 0x123c01583810012 0x2c00380310012)))))) (q (q (q (q (q (w 0x2cbc5fb400b8012 0x8400540638282 0x1fc03983248133 0x2be0df822512d2) (w 0x2641fa85a505b1 0xec1024099800e 0x1eac1dd85af0086 0x27842ab870d0b92)) (q (w 0xeac209843d0e2e 0x382c2d98c910986 0x158c29882670732 0x18ac00389eb0a32) (w 0x264419883f10a2 0x18c5f2403b8016 0x174c40a8961007e 0x31ac33281bf000e))) (q (q (w 0x326201fc00b00fe 0xb1c27982630072 0x1eac569871f0476 0x77c112803f05fe) (w 0xec4248969037e 0x1c41f80230ee2 0x2144419800b00fe 0xbfc48540238132)) (q (w 0x4e1bc80128073 0x26401180390041 0x44c05340218016 0x3c407240238592) (w 0x42423a82dd01ee 0x2cfc71780470b42 0x8540da81bd12a2 0x158c46f81df0406)))) (q (q (q (w 0xe603f85d30a32 0x4201dc3851c5d 0x2bc01d81110282 0x205401c8849037e) (w 0x1fc2e985250046 0x1c24780090056 0x24010800b0062 0x190455288868017)) (q (w 0x3a427b813a8023 0x207c46589cb01d6 0x8659582c90c82 0x8e38a83dd1435) (w 0x8c00180e900e9 0xd34134871d0c1e 0x3243a280110042 0x19041108b2b0592))) (q (q (w 0x1d1c0c6842c8043 0x8e00889390e8a 0x42c0a080cb01f5 0xf545e188868057) (w 0x1d340a38039809e 0xdb436f80750092 0xac1c28881128e 0x2cac11080210046)) (q (w 0x190441b880d0043 0xfe19c80468057 0x142010c6410041 0x18ac4f58519081a) (w 0x5e1438016809f 0x251a028c8b100e9 0x3ac0a080490072 0x5c0d0807b00a2))))) (q (q (q (q (w 0x1b7c36a874d0d6a 0xac0278835153a 0x209c32082211656 0x2c2e980210f3e) (w 0x306428f4017800e 0x210c4b680e90043 0xb2c1a083f1194a 0x232201cc641154a)) (q (w 0x11a024c34f0b2a 0x118c35680cf0842 0x53c458875f008a 0x13c40580350292) (w 0x221a01ac8070f32 0x10c69040458e8e 0x3ac07480450d2a 0x9c411e803501ce))) (q (q (w 0x21ac552803912be 0x13c40580490c82 0xd640385d30f32 0x108400cc019008d) (w 0xd40ce875f08c6 0x5c40388090f32 0x2c00385d30056 0x1ac0114017862a)) (q (w 0x1fc1db880d0047 0x1fc1db80228057 0x16bc23b803e8047 0x14642b1853104ce) (w 0xfc44af403588e2 0xedc0df86650073 0xd4405403f80fe 0x8c4038799007e)))) (q (q (q (w 0x2c00385d30056 0xd441a4023802e 0x5343cf80e907d2 0x2024035892f00e6) (w 0x1c0118837104e 0x5c005807f076e 0x29cc68782168047 0x15d4421402b8c82)) (q (w 0xac1db895f008b 0x161459f405180fe 0x20d41f88ca5036a 0xac1db803f12be) (w 0x174c028883700fe 0x1c00582ff007f 0x5b400bc0170046 0x6ec0044023800e))) (q (q (w 0x8c028c0070ba6 0x1a2c1ed4017802e 0x17fc2f980668047 0x44c01d40638d16) (w 0x7ec210823880cf 0xdac084810f046a 0x218401d85b50ebe 0x1e641c088951652)) (q (w 0x174c033880d1012 0x5c247800b000e 0x19e2e980668077 0x1ae48d834112bd) (w 0x113c22a84d30029 0x39c031812d08b6 0xb0434583810ca6 0x19c40687990136))))))) (q (q (q (q (q (q (w 0x5c00580070076 0x17401f403b862a 0x184035403f8ba6 0x13d402e807f0056) (w 0x5c005803b007e 0x1742005c0070ba6 0x17e43008423018a 0x153a00bc3750b3a)) (q (w 0x103c27d402b953a 0x2a7c015886507be 0x145456081eb1646 0xf9c19b403b8592) (w 0xbbc4588a2b117e 0xfe164854f0ae6 0x2c16481eb0055 0x1ec22380c08057))) (q (q (w 0x5e450a84fc80bb 0x8f4055814d0212 0x1942758ccc80c3 0x1743b880ab00c2) (w 0x62030c23d0582 0x77c0508083010e 0x1844b88141128e 0x2c7c0da824f04ae)) (q (w 0xe3c1a58a9d1196 0xb240f58541095e 0xdd421282c10016 0x6607480eb000e) (w 0x53405684ed12c5 0x25dc3b88065002a 0x6e40ec806100ba 0x6d4126824f04ae)))) (q (q (q (w 0x147421288cb13e2 0x176164893906ea 0x191c20785430ce1 0x2cec5ff82b509f6) (w 0x1741a5897700ca 0xb2449c88650e0e 0x3ac073851d084a 0x5409782f680bb)) (q (w 0x20c0438977008e 0xb0a030c0a10716 0x232c1a589770446 0xdac0ef8061036a) (w 0x5040068881128e 0x39c00c805d12e2 0xb0400583750056 0x232a006c007084a))) (q (q (w 0xdb458f81c3195e 0x3ac07481411102 0x145401d8ac1007e 0x212200cc2c903d6) (w 0x640038425001a 0x1094419400d8016 0x20fa006c007001a 0x36003800d084a)) (q (w 0xb0400b80190f41 0x343d5879f0d02 0x360058541000e 0x1e6200cc4250a8d) (w 0x660038019062a 0x62015c3750725 0x94c003400d801a 0x144003800f0a8e))))) (q (q (q (q (w 0xb2463a400d801a 0x662368346801f 0x117c28a8b190c1e 0x1904007838510ee) (w 0xee16481eb1656 0x10f427b8a0b11dd 0x51401687c907ae 0x3c216803b1426)) (q (w 0x2cac16481eb0db2 0x150c207403f953a 0x1c4c50588ef112a 0xf4c1eb83af0882) (w 0x5140d0802d0f92 0xec35d842d1426 0x7ac1a086dd0db2 0x132201dcb2b0592))) (q (q (w 0x256416784010b82 0x3c1a68ca51086 0x7ac595803f0076 0x170c44a400f8592) (w 0x174c007806b0077 0xfe006800b000e 0x10f443581291a79 0x1354010853680bb)) (q (w 0xb2c1f88ca51086 0x1c5c14985068043 0x1245fd84d5056a 0x17407480eb0492) (w 0xec010895f0c82 0x190402e80e90492 0x2c006800f007e 0x3c27280070ba6)))) (q (q (q (w 0x1c006800b0ba6 0x340b68050801b 0xbf45ff400d800e 0x1c1434d816f076a) (w 0xed45ff400f8db2 0xee382869b0043 0x27a007c00f0db9 0xfe00487d700e2)) (q (w 0x331c43485c10cfd 0x12646c88d70a02 0xfc024809301a5 0x159440a403f8fae) (w 0x2c01f800c8093 0x6dc62a8a3a801b 0xbbc3058a8c807f 0x7744dc80518fbe))) (q (q (w 0x1e403f814b007e 0x52c3fd81dd00a2 0x34005803f00fe 0x23454582a6807f) (w 0xdc22381e905fa 0x2cec16584fd0d5a 0x1fc0ee8953001e 0x283c141400f8ff6)) (q (w 0x85c2a48670806f 0xed40c686e3054e 0x3a40ee80370c92 0x7a2028c07f01d6) (w 0x1c1c34786eb054e 0x33b45018bff0e02 0x67401b82cb00a2 0x77407480eb001e)))))) (q (q (q (q (q (w 0x25a401d400f80fe 0x3ac03f8a0f0dba 0x2041bb403781d2 0x174c00780e7122a) (w 0x1c14010400f8ff6 0x24a439f87410d1e 0x3c1a688431406 0x3ac2e980370596)) (q (w 0x3e03f81dd01d2 0x181c5ff8549152d 0x63417687070dee 0x854547825110ca) (w 0x6dc1ac8a3b0f9a 0x1fec075800f045e 0x1c01f807f03ba 0x100a007c00d0016))) (q (q (w 0x240c0c789a307ee 0x2c006800f0762 0x3621287728017 0x3e003800b0f1e) (w 0x19046cc880f110d 0x14845c58bae8043 0x231434a80d90c1e 0x67c223802100d2)) (q (w 0x1d343c280111162 0x13c366870d0d76 0x1dcc13486dd0dbe 0x3c1a086410442) (w 0x228c40f82c90ba6 0x1e1c3c083150efa 0x1e0a01bc00b000e 0x1e0401b803b82da)))) (q (q (q (w 0x228a01bc0070016 0x1df401b881f04aa 0xfba01bc00b062a 0xfe315851906c2) (w 0x1a4076878905a1 0x440cf8021004a 0x1b7c35486bb0e9a 0xdc2e98a9d0dba)) (q (w 0x1df400786410442 0xec0058007062a 0x13e00580070f02 0x70c46580f304e5) (w 0x1e3c340803f0f0a 0xc54005877d1656 0x1e043c3804f000e 0xde01b80e70016))) (q (q (w 0x71436c8a6b0939 0x8844518341007a 0xb4623403d8c82 0x2a7469c81250d46) (w 0x884164889511fe 0x30942fc403f8c82 0x1e1c1c088c90b0a 0x2c150878f000e)) (q (w 0x298400d404f806e 0xe3c0ec806312ee 0x1e0c345804f0696 0x1dcc01e80e7007e) (w 0x1e3c3c383810ba6 0xdc00382c10542 0x2cac00588910016 0xdc150878f1122))))) (q (q (q (q (w 0x152444a401b8016 0xde08d83d3128e 0xc000802d004e 0x183c00c869a804f) (w 0x117c28a8ac11632 0x1b5436e86ab004e 0x312c16488a30682 0x9401b40198c82)) (q (w 0x2252001c003005a 0xb4406a860f0a8a 0xa012c2c90c82 0x1a9c01280ed0002) (w 0xc1a000cc4b046e 0xb241b683f10a96 0x1b5435580008007 0x2c62580190006))) (q (q (w 0x5b400340018036 0x400740198f06 0x4005888e8003 0x1e141b1802a8003) (w 0x1a0400581b50386 0x2a3c3c24025800e 0x1c465825b002e 0x4005801b0a82)) (q (w 0x1e3c34080251122 0x1c00582c10002 0x965958890802f 0x6000800b002e) (w 0xe7416f89171125 0x224400bc8d90762 0x2400d80010112 0x2c04480250016)))) (q (q (q (w 0x124a000c0010012 0x1dca00dc6410c62 0x43c38007006a 0x1f401040258016) (w 0x1ad43a28011033e 0x6fc1f88bf30daa 0x29cc68788ec8023 0x444af80218c82)) (q (w 0x943c281bf07e2 0x3c00080070ba6 0x25c00040258016 0x9400c40278012) (w 0x7f400340198016 0x6fc15b8a8e804b 0x1c34080250f0a 0x1e3c3c080190002))) (q (q (w 0x10443040258016 0x174c0138045112a 0x9400c8001000e 0x1c01d800b0f02) (w 0x1dca00cc00b0f02 0xb1c0ef88eb137e 0x12e457882130efa 0x2c3c08019001e)) (q (w 0x1ad4070400f8002 0x22f409286d5082a 0x6649f8895008a 0x12dc0998103008d) (w 0x2b6c38f801f0026 0x123c3c285190ac6 0x1c345800f0016 0x8401c40138c5a)))))))) (q (q (q (q (q (q (q (w 0x9c3be8013037e 0x643c187870ee6 0x400780090112 0x4e00580070ba6) (w 0xb3403780771975 0x8ac1db84b90426 0x22432080130436 0x2c0048001001e)) (q (w 0x24fc02286dc8027 0x1f40ee88ac803f 0x861ce83670a6e 0x840df83f1068d) (w 0xb7c1ce8713003e 0xec400d83b111b2 0x3c0448013003f 0x1c2e9800b0002))) (q (q (w 0x2e441340018012 0x16bc2688046800f 0x2e2388e0b018e 0x2c12007c031000d) (w 0x83c042401389ae 0x86320897d140e 0x2012cb731059 0x101c1e84027864e)) (q (w 0xfca015c68b07da 0xd6000876301fa 0x425a8b770001 0x2cbc0f08590806f) (w 0x2f942af812306da 0x9c5f98001027e 0x1e7401887aa8073 0x21b201dc0370012)))) (q (q (q (w 0x24018876312b6 0x228a01ec0370002 0x23fc00288cb1c96 0x409f8a49153a) (w 0x160138bf30592 0x20cc01d8425105d 0x74a01fc037000a 0x92c1bd828d1106)) (q (w 0x58c01a8763007a 0xd8c4aa81810f86 0x427a803901fa 0xfc21484450ba6) (w 0xdc01d80051066 0xdc0248009004e 0x12f401540058012 0xe9c1568e0a8057))) (q (q (w 0x2f9418d8849019e 0x2f7440e8a170696 0xaac1cc89c70ee2 0x425e813f01fa) (w 0x216c01382c91492 0x40e5803b0056 0x2401b8007001e 0x2401b8049000a)) (q (w 0x24741fd83d6800b 0x122400988ef0b2e 0x2a42298adc801f 0x22f201ac977161e) (w 0x1cfc007807d033e 0x1b7434c86df0d76 0x9c000813f008a 0x1aec0cf8b32801f))))) (q (q (q (q (w 0xe6000813f0dba 0x409f80030681 0x3c3e080108007 0x2fcc25c8001027e) (w 0xcfc01c400f804e 0x3c01084451052 0x9c25c8bf30006 0x2002007c0370012)) (q (w 0xc0c4ba8499101e 0x1b641858695155e 0x2fcc430800311fe 0x9c1648a490972) (w 0xac3ce400f801e 0x1e72008c0370002 0x31cc084836b116e 0x121c04e88d31902))) (q (q (w 0x2e9c4148c610556 0x1904008882f0202 0x12e4164813f17e6 0x3f400781cb097a) (w 0xdc0008009004e 0xf5c4c28a7c8023 0xb403b8c850912 0x183c18584ad08d2)) (q (w 0x1b6436f871d1172 0x19045f982c90006 0x4fc01384b9002e 0x12fc00e40038002) (w 0xca41f8831d0b26 0x5c00181bf17ca 0x72c25e84b90592 0x2fcc0008037001e)))) (q (q (q (w 0x1b2001c011004e 0x9c25c813f002e 0x1400880030002 0x2fec26a8cf68007) (w 0x7c00c801b0426 0x19040138001027e 0x40e585d9127e 0x190401b8003100e)) (q (w 0xac3cc400f800a 0xc4088001001e 0x17640518b32801f 0x409f86411696) (w 0x18cc405831f0166 0x72c0078005004e 0x400180370012 0x201c00081cb167a))) (q (q (w 0xdc002800f0006 0x38c4034011804e 0x20741ae4017806e 0xd0402580e70746) (w 0x5c05a8001097a 0x2e9c405831f0ebe 0x201c0078011097a 0x18cc00080050006)) (q (w 0xe0048027006e 0x600183170001 0xe4bb8b0f0029 0xa3a002c0010641) (w 0x415740098002 0xc141b68a7c801f 0x41412f82c71652 0x6d40ee81e706b6)))))) (q (q (q (q (q (w 0x1fc6438691049e 0x8c41f40118002 0x462e987ab0022 0xd6c3b881050005) (w 0x560008b290f56 0x5400bc481107d 0x1e3c008885113d6 0x400780051066)) (q (w 0x6670e885a8023 0x57457682051249 0x3d423b84cd008e 0x1eac1ad84ed015a) (w 0x18cc27a80150d1a 0x431582ff08e2 0x146418f8771002e 0x4442d801910a2))) (q (q (w 0x14419878f0c66 0x2052008c001001e 0x4600080111152 0x41ad84b7071d) (w 0xabc2d18396802b 0x1e3c00888a9102a 0x23c200bc001000a 0x66047807f00b6)) (q (w 0x2b471384cd02cd 0x285c0c58d1509d2 0x41ad89770006 0x1eac4ba8019107e) (w 0x44c1578db301ce 0x1dc400088a9102a 0xabc00b885b063e 0x143c786330022)))) (q (q (q (w 0x185c00540118002 0x288c08283cd04be 0x16200bc00101f2 0x6623883a70b5e) (w 0x65c001813504fd 0x6e000810501ea 0x48402f80f5008d 0x18bc23883a70b5e)) (q (w 0xf3400082d50646 0x7600082d506ca 0x343c58e1d0f0d 0x642d781b0803f) (w 0xe6448c83ab0ee6 0x7c1e6862b08e2 0x36000800d0f16 0x1df43b985e90039))) (q (q (w 0x3c0088001001a 0xcc3c1400d800a 0x42006c005001a 0x28343d3401d83fa) (w 0x41e680170732 0x1fc34881b5002f 0xe641e6401f86c6 0x44268021941a)) (q (w 0x99429a81388047 0x61400b83a30a66 0x8c0008105079a 0x5e03f8363003e) (w 0x22a41e682611021 0x7403f80170002 0x36007800d0022 0xc7c3b2801b0f3d))))) (q (q (q (q (w 0xcb43ac883b070e 0x5e00086330902 0x642d9812f15fd 0x18ac23883990b5e) (w 0x3c00b80108033 0x26d2006c01d001a 0x1fc50680178732 0x20bc27a86330982)) (q (w 0x343c0800f003a 0x400280110062 0x44018800d000e 0x1c543885c800f) (w 0x1a043ac400d8002 0x445440118002 0x7440ec801a803b 0x128c14c876f0f52))) (q (q (w 0x20f41b1884f18ee 0x3c00888590122 0x460008007001a 0xf3407a8a230015) (w 0x4431587a9020a 0x2a1c0008007001a 0xa4246400d8002 0x41419684871916)) (q (w 0x4082887d0002 0x1442e80910982 0x2a1a002c00d000e 0x20da002c0050002) (w 0x218400240078902 0x11c2508b9a801b 0x2c243853f0b5e 0x11c41b583cd0a62)))) (q (q (q (w 0x4082897701ea 0x41ad800d0017 0xc843c08773001b 0x4c47840118002) (w 0x12ac430836d0dbe 0x7e3d287868037 0x41426a843111a9 0x24fc44a85d91072)) (q (w 0x8e000864110c2 0x434581050029 0xe6467c8754802b 0x234c2458b630a1a) (w 0x132013cd4316ae 0x143a014c4e909c6 0x2cfc29d85f10906 0x9c17c82fb071e))) (q (q (w 0x8c3c1868b0052 0x1464221856303b2 0x174c3b9801f0a82 0x40088321000a) (w 0x58c59b80a4803f 0xe3c0c085bb0532 0x20e4082835b09aa 0x2d2c3468a9d06d6)) (q (w 0x194c27a8861127e 0xc843c587730c82 0xd6c00140238002 0x1c7467a40038002) (w 0xc0c18082170c1e 0x1dec410846912ea 0x16fc430836d01ae 0x8c4ed841d112a))))))) (q (q (q (q (q (w 0xc84008801f0f16 0x14320851d001e 0x7544a840118002 0x2c40d7401f8002) (w 0xc0c43040238226 0x9e497814d094a 0x1c6a014c00100fe 0x1a4464381dd049e)) (q (w 0x10ca015c07f03ce 0x22842da804700ae 0x1407a800b09da 0x2bb4054882b0002) (w 0xc4bb80ad08a6 0x1da4082835b058a 0xa40ce802b0f46 0x2e000851d000a))) (q (q (w 0x36413800d0f3d 0x4a40e486c50741 0xac05d8c91005e 0x1fc0f38691190e) (w 0x20aa015c0010c82 0x2c006802b0902 0x428e80050052 0x1428e80268017)) (q (w 0x11a006c00100fe 0x240b48187131a 0x4141ad853f0302 0x14642b1801f0886) (w 0x26000862b13d6 0x14c02a88cf0469 0xd42e380ad0116 0x4141ad82c50006)))) (q (q (q (w 0x243ce876303b2 0x110c09f84f5033a 0x428c8563003e 0x1e740ec8014803f) (w 0x110c00f8009104e 0x26005800d0002 0x2e426802b0051 0x43d380190799)) (q (w 0x1474004882f0016 0x1fc0104009800a 0x276c00380010012 0x20ac00080050012) (w 0x3c004800513b6 0x462d40078022 0x1224222801a8017 0x3603f8641024e))) (q (q (w 0x12043cf80191545 0x240068001020a 0x130400b400d800a 0x1fc09f84f5141a) (w 0x17340c340178002 0x58c1e080950866 0x6142748451015a 0xd6c001841b142e)) (q (w 0x1e74001c001020a 0x343b18017104e 0x3c004831f000e 0x4a41fc40078022) (w 0x3641c800998a6 0x2b5c1fd81291921 0x5e32088ef098a 0x5a00ac36b0029))))) (q (q (q (q (w 0x1fc24480230012 0x44c4ba86410a3a 0x11142944009800a 0x5343bd86bd10c2) (w 0x24012807f063e 0x44c007864112ea 0x1e0028011000e 0x2600e8001040e)) (q (w 0x1abc02380430239 0x3d400280130a62 0x34400088070f32 0x1fc244892f12a6) (w 0x3242008c0050016 0x2a8c1cc801109ee 0x41400288070016 0x24404800f0002))) (q (q (w 0x217c581400b800e 0x121c389846705a6 0x14942ec84d5020a 0x1474320886118b6) (w 0x1fc20a8001000a 0x3c09f848f0982 0x1c00488090016 0x424088068017)) (q (w 0x2182008c0070016 0x4e0028799002a 0x190446c800d1745 0xc3cc400d8002) (w 0x1904093800d101a 0x1d7c047807f09ea 0x3c0098811063e 0x1400880090016)))) (q (w 0x4543801d000e 0x3c0008a448007 0x6 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h47 h52 h53 h58 h59 h63 h64 h78 h80 h92 h96 h100 h106 h110 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2632563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4047,(R u1 Z3 1),(R u1 Z3 1)⟩,Z981,(R u37 Z1913 37),Z2911⟩,⟨Z172,(R u21 Z1144 21),(R u106 Z2152 106),(R u96 Z3305 96)⟩,⟨(R u106 Z501 106),Z1353,Z2466,Z3632⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R Z1605 u127 127),(R u101 (R u85 Z2745 85) 101),Z3930⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4096,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1024 92),(R u101 Z1986 101),(R u121 Z2943 121)⟩,⟨Z300,Z1198,Z2206,Z3384⟩,⟨Z542,(R u96 (R u92 Z1432 92) 96),Z2551,Z3697⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R (R Z1737 u33 33) u42 42),Z2792,(R Z3973 u15 15)⟩⟩,⟨⟨⟨Z87,Z4141,Z87,Z87⟩,(R u85 Z1065 85),(R u36 Z2024 36),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z379 u136 136),(R u96 Z1226 96),(R Z2274 u100 100),Z3489⟩,⟨Z566,(R u85 Z1481 85),Z2594,Z3816⟩,⟨Z899,Z1810,(R u63 Z2823 63),Z3999⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1106 85),(R Z2060 u100 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z440 65),Z1282,Z2409,Z3545⟩,⟨(R u78 Z645 78),(R u96 Z1541 96),Z2646,Z3905⟩,⟨Z941,(R u101 Z1889 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4056,(R u1 Z10 1),(R u1 Z10 1)⟩,Z989,(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨(R Z189 u100 100),(R u85 Z1158 85),(R (R u106 Z2167 106) u122 122),(R u96 Z3309 96)⟩,⟨Z512,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2483 u80 80) u110 110),Z3642⟩,⟨Z763,(R u96 (R u92 Z1643 92) 96),Z2765,Z3935⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4125,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1038,(R u101 Z1996 101),(R u121 Z3028 121)⟩,⟨Z333,(R u96 Z1213 96),Z2219,Z3418⟩,⟨Z547,(R u96 (R u92 Z1438 92) 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3742⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1761 u100 100),Z2797,(R Z3978 u15 15)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4146,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1073 85),(R u36 Z2030 36),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z403 u80 80),(R u57 Z1239 57),(R u37 Z2285 37),Z3498⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1496,Z2613,Z3823⟩,⟨Z908,(R u36 Z1819 36),Z2839,Z4003⟩⟩,⟨⟨(R u36 Z148 36),(R u85 Z1110 85),(R u57 Z2076 57),(R Z3206 u122 122)⟩,⟨Z462,Z1296,Z2417,Z3550⟩,⟨(R u78 Z651 78),(R u78 Z1546 78),Z2678,Z3911⟩,⟨Z946,(R u101 Z1894 101),Z2890,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4061,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,Z1958,(R u121 Z2935 121)⟩,⟨Z247,(R u85 Z1168 85),Z2185,Z3318⟩,⟨Z521,(R u96 (R u92 Z1421 92) 96),(R (R Z2487 u80 80) u110 110),Z3651⟩,⟨(R Z771 u80 80),(R u101 (R u65 Z1692 65) 101),Z2769,(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4130,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1049 21),(R u101 Z2000 101),(R Z3050 u127 127)⟩,⟨Z344,Z1218,(R u106 Z2250 106),Z3445⟩,⟨Z554,(R u21 Z1449 21),Z2580,Z3749⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1773 36),Z2803,Z3983⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4152,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1078 21),Z2046,(R Z3155 u127 127)⟩,⟨(R u1 Z408 1),(R u57 Z1251 57),(R u101 Z2322 101),Z3505⟩,⟨(R u92 Z594 92),(R (R Z1521 u14 14) u32 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3866⟩,⟨Z927,(R (R (R u36 Z1840 36) u44 44) u164 164),(R Z2858 u127 127),Z4009⟩⟩,⟨⟨(R u36 Z154 36),Z1129,(R u121 (R u106 Z2093 106) 121),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z486 78),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2432 u127 127),Z3601⟩,⟨Z660,(R (R Z1574 u15 15) u32 32),Z2686,Z3916⟩,⟨Z959,(R u101 Z1901 101),Z2901,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4086,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1971 37),(R u121 Z2939 121)⟩,⟨(R u78 Z290 78),Z1182,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3323⟩,⟨(R Z533 u15 15),(R u96 (R u92 Z1427 92) 96),(R u121 Z2516 121),Z3666⟩,⟨(R Z775 u80 80),Z1712,(R Z2777 u53 53),(R Z3965 u15 15)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4136,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u36 Z2017 36),(R u92 Z3096 92)⟩,⟨Z370,(R u96 Z1222 96),Z2256,Z3472⟩,⟨Z558,(R u21 Z1458 21),(R Z2589 u122 122),Z3769⟩,⟨Z895,Z1785,Z2812,Z3990⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4162,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1083 21),Z2053,Z3178⟩,⟨(R u1 Z421 1),(R u121 Z1271 121),(R (R Z2351 u14 14) u42 42),Z3521⟩,⟨(R u92 Z611 92),(R u78 Z1536 78),Z2642,Z3899⟩,⟨Z931,(R u37 Z1873 37),Z2869,Z4014⟩⟩,⟨⟨Z158,(R u21 Z1140 21),(R u121 Z2106 121),Z3301⟩,⟨(R u106 Z495 106),(R u92 Z1326 92),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3610⟩,⟨(R u78 Z705 78),(R u96 Z1585 96),(R Z2698 u100 100),Z3922⟩,⟨Z971,(R u37 Z1907 37),Z2907,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4048,(R u1 Z5 1),(R u1 Z5 1)⟩,Z982,(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨Z173,(R Z1154 u151 151),(R u106 Z2158 106),(R u96 Z3306 96)⟩,⟨(R u106 (R u78 Z503 78) 106),Z1358,Z2467,Z3635⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R u96 (R u92 Z1633 92) 96),(R u101 (R u85 Z2746 85) 101),Z3931⟩⟩,⟨⟨⟨Z35,Z4098,Z35,Z35⟩,(R u92 Z1029 92),(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨(R (R Z326 u5 5) u15 15),Z1201,Z2213,Z3412⟩,⟨Z543,(R u96 (R u92 Z1433 92) 96),Z2560,Z3701⟩,⟨Z830,(R u106 Z1755 106),Z2793,(R Z3974 u15 15)⟩⟩,⟨⟨⟨Z88,Z4143,Z88,Z88⟩,(R u85 Z1066 85),Z2025,(R u57 Z3111 57)⟩,⟨Z382,Z1227,Z2276,Z3491⟩,⟨Z567,(R u85 Z1482 85),Z2606,Z3817⟩,⟨Z901,Z1811,(R u63 Z2824 63),Z4000⟩⟩,⟨⟨Z139,(R u85 Z1107 85),(R Z2062 u100 100),Z3186⟩,⟨(R u65 Z449 65),Z1288,Z2412,Z3546⟩,⟨(R u78 Z647 78),(R u96 (R u78 Z1542 78) 96),Z2674,Z3908⟩,⟨Z943,(R u101 Z1890 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4057,(R u1 Z15 1),(R u1 Z15 1)⟩,Z990,(R u101 Z1938 101),(R u57 Z2927 57)⟩,⟨(R Z191 u100 100),(R u85 Z1159 85),(R (R (R u106 Z2168 106) u110 110) u122 122),(R u96 Z3310 96)⟩,⟨Z515,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2484 u80 80) u110 110),Z3644⟩,⟨Z764,(R u96 (R u92 Z1645 92) 96),Z2766,Z3936⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4126,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1044 21),(R u101 Z1997 101),(R u121 Z3039 121)⟩,⟨Z334,Z1215,Z2220,Z3424⟩,⟨Z548,(R u96 (R u92 Z1439 92) 96),(R (R Z2566 u58 58) u178 178),Z3745⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,Z2798,(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4149,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2031,(R u121 Z3137 121)⟩,⟨(R Z404 u80 80),(R u57 Z1242 57),(R (R Z2299 u47 47) u173 173),Z3500⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1500,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3824⟩,⟨Z922,(R u36 Z1825 36),Z2842,Z4004⟩⟩,⟨⟨Z149,(R u85 Z1111 85),(R u57 Z2080 57),(R (R Z3207 u110 110) u122 122)⟩,⟨Z473,Z1305,Z2421,Z3551⟩,⟨(R u78 Z654 78),Z1553,Z2680,Z3913⟩,⟨Z954,(R u101 Z1895 101),Z2896,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4062,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1959 37),(R u121 Z2936 121)⟩,⟨(R u78 Z284 78),(R u85 Z1170 85),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3319⟩,⟨Z522,(R u92 Z1422 92),Z2488,Z3661⟩,⟨(R Z772 u80 80),(R u101 (R u65 Z1698 65) 101),Z2770,(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4131,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1050 21),Z2009,Z3052⟩,⟨Z346,(R u96 Z1219 96),(R u106 Z2252 106),Z3469⟩,⟨Z555,(R u21 Z1452 21),Z2583,Z3756⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1774 36),Z2804,Z3984⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4155,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1080 21),Z2047,Z3158⟩,⟨(R u1 Z411 1),Z1256,(R Z2325 u110 110),Z3506⟩,⟨(R u92 Z601 92),(R (R Z1524 u14 14) u32 32),Z2630,Z3868⟩,⟨Z928,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2859,Z4010⟩⟩,⟨⟨Z155,(R u21 Z1130 21),(R u121 (R u106 Z2096 106) 121),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u106 Z489 106),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2434 u127 127),Z3603⟩,⟨(R Z670 u69 69),(R u96 Z1580 96),Z2691,(R Z3919 u15 15)⟩,⟨Z962,(R u101 (R Z1904 u69 69) 101),Z2902,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1017 92),(R u37 Z1974 37),(R u121 Z2940 121)⟩,⟨(R u78 Z291 78),Z1188,Z2201,Z3325⟩,⟨(R Z534 u15 15),(R u92 Z1428 92),Z2537,Z3668⟩,⟨Z776,(R u36 Z1724 36),(R Z2778 u53 53),(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4137,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1061 85),Z2019,(R u92 Z3098 92)⟩,⟨Z373,(R u96 Z1223 96),(R u106 Z2261 106),Z3473⟩,⟨Z559,(R u21 Z1462 21),(R Z2591 u122 122),Z3773⟩,⟨Z896,(R Z1791 u33 33),Z2813,Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4163,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1085 21),Z2057,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z429 u137 137),(R u121 Z1274 121),(R (R Z2352 u14 14) u42 42),Z3522⟩,⟨(R Z613 u80 80),(R u96 (R u78 Z1538 78) 96),Z2643,Z3900⟩,⟨Z932,(R u37 Z1875 37),Z2875,Z4017⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1141 21),(R u121 Z2109 121),Z3302⟩,⟨(R u78 Z496 78),(R u92 Z1328 92),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3611⟩,⟨(R u78 Z714 78),(R u96 Z1587 96),(R Z2699 u100 100),Z3923⟩,⟨Z972,(R u37 Z1908 37),Z2908,Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4052,(R u1 Z6 1),(R u1 Z6 1)⟩,Z983,(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨Z178,(R u85 Z1156 85),(R (R (R u106 Z2164 106) u110 110) u122 122),Z3307⟩,⟨(R u106 (R u78 Z504 78) 106),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2478,Z3639⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R u96 (R u92 Z1637 92) 96),Z2753,Z3932⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1033 92),(R u101 Z1988 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z331,(R Z1203 u32 32),Z2217,Z3415⟩,⟨Z544,(R u92 Z1435 92),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3703⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1756 106),Z2794,(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4144,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1068 85),(R u36 Z2028 36),(R u57 Z3112 57)⟩,⟨(R Z400 u80 80),(R u96 Z1228 96),(R u37 Z2281 37),Z3495⟩,⟨Z570,(R u85 Z1490 85),Z2607,Z3820⟩,⟨Z903,(R Z1813 u100 100),(R Z2829 u53 53),Z4001⟩⟩,⟨⟨Z141,(R u85 Z1108 85),(R Z2063 u100 100),Z3193⟩,⟨Z455,Z1293,Z2413,Z3547⟩,⟨(R u78 Z648 78),Z1544,Z2675,Z3909⟩,⟨Z944,(R u101 Z1891 101),Z2887,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4058,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z992,(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨(R Z192 u100 100),(R u85 Z1166 85),(R (R (R u106 Z2169 106) u110 110) u122 122),(R Z3311 u127 127)⟩,⟨Z516,(R u92 Z1369 92),(R (R Z2485 u80 80) u110 110),Z3645⟩,⟨Z765,(R u96 (R u92 Z1650 92) 96),Z2767,Z3937⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4128,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1045 21),(R u101 Z1998 101),(R u121 Z3040 121)⟩,⟨Z335,(R u96 Z1216 96),Z2221,Z3427⟩,⟨Z550,(R u92 Z1444 92),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3746⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1770 36),Z2799,Z3981⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4150,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z2035,(R u121 Z3138 121)⟩,⟨(R Z405 u80 80),(R u57 Z1245 57),(R u101 Z2316 101),Z3501⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1507,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3825⟩,⟨Z924,(R u36 Z1831 36),Z2851,Z4006⟩⟩,⟨⟨(R u36 Z150 36),(R u85 Z1112 85),(R u57 Z2083 57),(R (R Z3209 u110 110) u122 122)⟩,⟨(R (R Z481 u14 14) u42 42),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2426,Z3560⟩,⟨Z656,(R u63 Z1566 63),Z2682,Z3914⟩,⟨Z956,(R u101 Z1896 101),Z2897,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4063,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R u121 Z2937 121)⟩,⟨(R u78 Z287 78),(R u85 Z1171 85),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3321⟩,⟨Z528,(R u96 (R u92 Z1425 92) 96),(R u57 Z2490 57),Z3663⟩,⟨(R Z773 u80 80),(R u101 (R u65 Z1703 65) 101),Z2771,(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4133,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1053 21),Z2011,(R u92 Z3087 92)⟩,⟨(R Z349 u69 69),Z1220,(R u106 Z2253 106),Z3470⟩,⟨Z556,(R u21 Z1455 21),Z2586,Z3765⟩,⟨Z883,(R u36 Z1775 36),Z2806,Z3985⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4157,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1081 21),Z2051,Z3166⟩,⟨(R u1 Z415 1),(R u121 Z1265 121),Z2332,Z3517⟩,⟨(R u92 Z605 92),(R u96 (R u78 Z1529 78) 96),Z2639,Z3895⟩,⟨Z929,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2862,Z4012⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1131 21),(R u121 (R u106 Z2100 106) 121),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z491 78),(R u92 Z1317 92),Z2435,Z3606⟩,⟨(R u78 Z702 78),(R u96 Z1582 96),(R Z2696 u100 100),Z3920⟩,⟨Z968,Z1905,Z2904,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4090,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1020 92),(R (R Z1983 u47 47) u167 167),(R u121 Z2941 121)⟩,⟨(R u78 Z293 78),Z1189,Z2203,Z3327⟩,⟨(R Z538 u15 15),(R u92 Z1429 92),Z2541,Z3670⟩,⟨Z795,(R u36 Z1725 36),Z2790,(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4138,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R u36 Z2022 36),(R Z3099 u122 122)⟩,⟨(R Z376 u136 136),Z1224,(R u106 Z2262 106),Z3475⟩,⟨Z562,(R Z1470 u157 157),(R Z2592 u122 122),Z3774⟩,⟨Z897,Z1808,(R u63 Z2814 63),Z3997⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4165,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R Z2058 u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z434 65),(R u121 Z1277 121),(R (R Z2354 u14 14) u42 42),Z3524⟩,⟨Z618,(R u96 Z1539 96),Z2644,Z3901⟩,⟨Z933,(R u37 Z1879 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4018⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1142 21),(R u106 Z2145 106),(R u96 Z3303 96)⟩,⟨(R u106 (R u78 Z498 78) 106),(R Z1339 u122 122),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3612⟩,⟨(R (R u78 Z718 78) u80 80),Z1591,(R u101 (R u85 Z2736 85) 101),Z3924⟩,⟨Z979,(R u37 Z1910 37),Z2909,Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4055,(R u1 Z9 1),(R u1 Z9 1)⟩,Z985,(R u101 Z1935 101),(R u57 Z2925 57)⟩,⟨Z179,(R u85 Z1157 85),(R (R (R u106 Z2166 106) u110 110) u122 122),(R u96 Z3308 96)⟩,⟨(R u106 Z505 106),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2482 u110 110),Z3641⟩,⟨Z761,(R u96 (R u92 Z1639 92) 96),Z2764,Z3933⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4124,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1035 92),(R u101 Z1995 101),(R u121 Z3027 121)⟩,⟨Z332,(R Z1206 u32 32),Z2218,Z3417⟩,⟨Z545,(R u96 (R u92 Z1437 92) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3706⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 Z1758 106),Z2796,(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4145,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1069 85),(R u36 Z2029 36),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R Z401 u80 80),Z1235,(R u37 Z2284 37),Z3496⟩,⟨Z576,(R u85 Z1493 85),Z2610,Z3821⟩,⟨Z906,(R Z1814 u100 100),Z2838,Z4002⟩⟩,⟨⟨Z146,(R u85 Z1109 85),Z2064,(R (R Z3205 u110 110) u122 122)⟩,⟨Z459,Z1294,Z2415,Z3548⟩,⟨(R u78 Z650 78),(R u78 Z1545 78),Z2677,Z3910⟩,⟨Z945,(R u101 Z1892 101),Z2888,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4060,(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,(R Z1957 u110 110),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z193 u100 100),(R u85 Z1167 85),Z2170,Z3317⟩,⟨Z520,Z1393,(R Z2486 u80 80),Z3649⟩,⟨Z766,(R u96 (R Z1656 u80 80) 96),Z2768,Z3938⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4129,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),(R u101 Z1999 101),(R u121 Z3041 121)⟩,⟨Z343,(R u96 Z1217 96),Z2222,Z3430⟩,⟨Z551,Z1447,Z2579,Z3747⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1771 36),Z2802,Z3982⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4151,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),Z2045,(R u121 Z3150 121)⟩,⟨Z406,(R u57 Z1248 57),(R u101 Z2317 101),Z3503⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1518,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3854⟩,⟨Z925,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R Z2856 u127 127),Z4008⟩⟩,⟨⟨(R u36 Z151 36),Z1128,(R (R Z2086 u33 33) u42 42),(R (R Z3210 u110 110) u122 122)⟩,⟨(R (R Z484 u14 14) u42 42),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2429 u127 127),Z3598⟩,⟨Z657,(R u63 Z1571 63),Z2684,Z3915⟩,⟨Z957,(R u101 Z1898 101),Z2898,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4084,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1970 37),(R u121 Z2938 121)⟩,⟨(R u78 Z288 78),Z1180,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3322⟩,⟨Z532,(R u96 (R u92 Z1426 92) 96),(R (R Z2511 u33 33) u53 53),Z3665⟩,⟨(R Z774 u80 80),(R u101 (R u65 Z1704 65) 101),(R Z2776 u53 53),(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4134,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u36 Z2016 36),(R u92 Z3088 92)⟩,⟨Z353,Z1221,Z2255,Z3471⟩,⟨Z557,(R u21 Z1456 21),(R Z2588 u122 122),Z3767⟩,⟨Z894,Z1782,(R u63 Z2811 63),Z3986⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4159,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1082 21),Z2052,Z3168⟩,⟨(R u1 Z420 1),(R u121 Z1268 121),Z2343,Z3519⟩,⟨(R u92 Z607 92),(R u96 Z1530 96),Z2641,(R Z3897 u15 15)⟩,⟨Z930,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2863,Z4013⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1133 21),(R u121 Z2102 121),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u106 (R u78 Z492 78) 106),(R u92 Z1325 92),Z2450,Z3608⟩,⟨(R u78 Z703 78),(R u96 Z1584 96),(R Z2697 u100 100),Z3921⟩,⟨Z969,(R u37 Z1906 37),Z2906,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1022,(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨(R Z296 u69 69),Z1195,Z2205,Z3328⟩,⟨Z539,(R u96 (R u92 Z1431 92) 96),Z2548,Z3689⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u36 Z1728 36),Z2791,(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4139,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),(R u36 Z2023 36),Z3105⟩,⟨(R Z378 u136 136),(R u96 Z1225 96),(R u106 Z2265 106),Z3488⟩,⟨Z565,(R u85 Z1475 85),(R Z2593 u122 122),Z3810⟩,⟨Z898,Z1809,(R u63 Z2815 63),Z3998⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1104 85),(R Z2059 u100 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z437 65),(R u121 Z1280 121),(R (R Z2355 u14 14) u42 42),Z3525⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u96 (R u78 Z1540 78) 96),Z2645,Z3902⟩,⟨Z936,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4021⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1143 21),(R u106 Z2147 106),Z3304⟩,⟨(R u106 Z500 106),Z1341,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z1596,(R u101 (R u85 Z2742 85) 101),Z3927⟩,⟨Z980,(R u37 Z1911 37),Z2910,Z4046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
