import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2693902 : Store4 := (node (node (node (node (node (lf 57349) (lf 3959840787) (lf 51133398294557) (lf 3326245)) (node (lf 3422724115) (lf 68723570745373) (lf 1892455) (lf 138548129792016)) (node (lf 1466531) (lf 98531217821735768159698950) (lf 7584211023) (lf 136351656640566)) (node (lf 4094042157) (lf 7583965261) (lf 16846119099) (lf 4094042157))) (node (node (lf 4630683653) (lf 12685058213) (lf 16980353237) (lf 3350935)) (node (lf 47832446984211) (lf 516143) (lf 132506789404901) (lf 11275624488)) (node (lf 125906229436549) (lf 1695949) (lf 62129789829168) (lf 16913031292)) (node (lf 15906218125) (lf 14430150867) (lf 1153060608667254972) (lf 15906218125))) (node (node (lf 13355835527) (lf 2039991) (lf 1827031) (lf 3211615)) (node (lf 51129505521691) (lf 680003) (lf 876643) (lf 100066832859176)) (node (lf 127004935774343) (lf 3984911095072614285324) (lf 811091) (lf 126459138850916)) (node (lf 16040452263) (lf 120960574963908) (lf 3219847) (lf 16040452263))) (node (node (lf 918828892453707908) (lf 9224227824150620029082) (lf 15504023779) (lf 3187075)) (node (lf 14966546575) (lf 97926681115943859833552900) (lf 110016824881924623630434348) (lf 117659824472116)) (node (lf 15637815465) (lf 7449731143) (lf 16712130775) (lf 16913358972)) (node (lf 62125695639569) (lf 6376104027) (lf 3293463) (lf 62125695639569)))) (node (node (node (lf 1106053) (lf 12550856883) (lf 68725718556701) (lf 3309863)) (node (lf 12013756563) (lf 139100906021021) (lf 60480052543526) (lf 100066027552796)) (node (lf 55528357437477) (lf 127008023044231) (lf 110620845065368920025317422) (lf 15301640259)) (node (lf 7315234853) (lf 14027448465) (lf 68727731888189) (lf 7315234853))) (node (node (lf 1613957) (lf 30239992635415) (lf 16980353181) (lf 3195211)) (node (lf 1270064574820999186) (lf 12819292335) (lf 132506789404841) (lf 1335363)) (node (lf 30239724216359) (lf 1794255) (lf 141303419363537) (lf 14227955796)) (node (lf 7449485359) (lf 14430134419) (lf 8188182622) (lf 7449485359))) (node (node (lf 1187973) (lf 2039977) (lf 14967087313) (lf 3309923)) (node (lf 33537319477261) (lf 1728707) (lf 1925347) (lf 117659019165736)) (node (lf 6715398561535624495238) (lf 14027432077) (lf 2056439) (lf 136354743648356)) (node (lf 1450033) (lf 52232641372183) (lf 3293443) (lf 1450033))) (node (node (lf 11745222791) (lf 8389107771) (lf 59930162274341) (lf 92368640737296)) (node (lf 14899429518) (lf 125908377182341) (lf 132507057823917) (lf 15772057652)) (node (lf 10994736881380318609442) (lf 4058707078566841466894) (lf 2039929) (lf 10994736881380318609442)) (node (lf 132503030849681) (lf 6376087579) (lf 3326235) (lf 132503030849681)))) (node (node (node (lf 1204359) (lf 1482805) (lf 12839492372788972978204) (lf 3244331)) (node (lf 46731190509587) (lf 139100905906333) (lf 131407277777095) (lf 125354795368476)) (node (lf 55528894341157) (lf 5369282628) (lf 131407143362735) (lf 1925187)) (node (lf 12685025453) (lf 16174948497) (lf 68727664771132) (lf 12685025453))) (node (node (lf 1105927) (lf 30239925518358) (lf 139103053652125) (lf 3342667)) (node (lf 14698127515) (lf 4228259873) (lf 136905372803241) (lf 15302156388)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 9445818464107210014928) (lf 138552693194836)) (node (lf 4228243471) (lf 51132995510293) (lf 141304224751857) (lf 4228243471))) (node (node (lf 86321394720901) (lf 8254906427) (lf 14899970256) (lf 3309933)) (node (lf 3394471141484863324172) (lf 6778626117) (lf 62129722662989) (lf 15771959336)) (node (lf 26391030841380) (lf 15906611405) (lf 2056419) (lf 131956831289446)) (node (lf 62125695688721) (lf 51682885550102) (lf 3178773) (lf 62125695688721))) (node (node (lf 1187857) (lf 4094074909) (lf 59380406452260) (lf 116557896908816)) (node (lf 2214830097) (lf 1630279) (lf 139104127590573) (lf 13087719478)) (node (lf 1433763) (lf 14027448463) (lf 2056315) (lf 1433763)) (node (lf 797232803100295312) (lf 16846135515) (lf 3277089) (lf 797232803100295312)))) (node (node (node (lf 1597587) (lf 32988906012708) (lf 139103053766869) (lf 3244337)) (node (lf 46732801187861) (lf 4228341815) (lf 8781695141208057757862) (lf 131951865233436)) (node (lf 125905692598437) (lf 647245) (lf 62129856946257) (lf 16107724912)) (node (lf 11611185293) (lf 6107603027) (lf 1153060609606910172) (lf 11611185293))) (node (node (lf 1171591) (lf 12282405033) (lf 1576312102422495310) (lf 3178845)) (node (lf 981886983818403986) (lf 4161142816) (lf 1117024664621449384) (lf 16107462768)) (node (lf 88858040197222780681601030) (lf 7315529805) (lf 9445818463007429755056) (lf 15772336214)) (node (lf 12819243183) (lf 50583239688212) (lf 141304157634800) (lf 12819243183))) (node (node (lf 112710479093893) (lf 12819325107) (lf 17181671632) (lf 3285391)) (node (lf 120958896808090) (lf 6778560517) (lf 62129722466349) (lf 100067638165556)) (node (lf 11879653543) (lf 5436465223) (lf 1859763) (lf 16108052592)) (node (lf 7583703085) (lf 135254360342726) (lf 3326229) (lf 7583703085))) (node (node (lf 936845489248256140) (lf 8389107741) (lf 1062977070778040484) (lf 9664552976)) (node (lf 417827) (lf 6912925767) (lf 1957999) (lf 126456051843126)) (node (lf 1925307) (lf 16040845519) (lf 1007707) (lf 1925307)) (node (lf 3959857203) (lf 16846119067) (lf 3195173) (lf 3959857203))))) (node (node (node (node (lf 155653) (lf 92484965266054652776169490) (lf 68725718605853) (lf 3211559)) (node (lf 1812127763) (lf 95509714816837451367415836) (lf 56631493189671) (lf 10940022812)) (node (lf 1859747) (lf 127008023109831) (lf 7584210991) (lf 138550679928886)) (node (lf 7315267629) (lf 7583965201) (lf 1135045110511911098) (lf 7315267629))) (node (node (lf 4630814725) (lf 103366241173668) (lf 14832803997) (lf 3227973)) (node (lf 47832446984199) (lf 4228341815) (lf 136904835916005) (lf 12080930868)) (node (lf 6641602578041397330052) (lf 1679555) (lf 62129789599792) (lf 117661971955796)) (node (lf 1433647) (lf 14698586323) (lf 8255299679) (lf 1433647))) (node (node (lf 13356032135) (lf 1482921) (lf 1827023) (lf 3318163)) (node (lf 51131384569883) (lf 811075) (lf 1007723) (lf 11274838056)) (node (lf 127005875364007) (lf 14027432133) (lf 811059) (lf 15301697636)) (node (lf 12819226767) (lf 14765695172) (lf 3227907) (lf 12819226767))) (node (node (lf 9731956871) (lf 1548349) (lf 1876069) (lf 3219847)) (node (lf 14966841499) (lf 125908377247941) (lf 110016824868412175078228012) (lf 125356405981236)) (node (lf 1908905) (lf 5302181903) (lf 16577781975) (lf 136355548954736)) (node (lf 7583703057) (lf 8255152219) (lf 3326231) (lf 7583703057)))) (node (node (node (lf 1204357) (lf 12282388627) (lf 68725718491165) (lf 3326247)) (node (lf 14161240211) (lf 103915996946589) (lf 56631426072614) (lf 13087506460)) (node (lf 29139809902597) (lf 963883583311200390) (lf 132507192058063) (lf 15302418532)) (node (lf 7315365933) (lf 16174948557) (lf 68726792364093) (lf 7315365933))) (node (node (lf 11074117765) (lf 34638307581975) (lf 139103053717709) (lf 3244363)) (node (lf 1270064576834265106) (lf 105015844192430) (lf 136904835915945) (lf 1597603)) (node (lf 25841275035655) (lf 1925327) (lf 132507057856721) (lf 15772319828)) (node (lf 4228243495) (lf 14698569875) (lf 8188182590) (lf 4228243495))) (node (node (lf 1384581) (lf 136351657132200) (lf 17248805085) (lf 3342691)) (node (lf 51131384602653) (lf 1859779) (lf 2056427) (lf 125355600674856)) (node (lf 8486285992611741450374) (lf 14832738501) (lf 2023651) (lf 138553766936676)) (node (lf 3288719401) (lf 51682885648454) (lf 3318163) (lf 3288719401))) (node (node (lf 13892706439) (lf 33539064504349) (lf 59380406698052) (lf 98965710602256)) (node (lf 14899724442) (lf 954875284410613892) (lf 139104396091597) (lf 131953475846196)) (node (lf 1433773) (lf 14027448519) (lf 16712130793) (lf 1433773)) (node (lf 132503030833321) (lf 4501428942933745877018) (lf 3178785) (lf 132503030833321)))) (node (node (node (lf 1335431) (lf 33538661834773) (lf 14832853205) (lf 3260715)) (node (lf 46732801122323) (lf 851282596235411612) (lf 128108608413863) (lf 126454307012636)) (node (lf 55528894275589) (lf 573508) (lf 1080995317913600174) (lf 1597547)) (node (lf 11879686285) (lf 1080978823360118928) (lf 68726725247036) (lf 11879686285))) (node (node (lf 2617434119) (lf 34088551759894) (lf 1826911) (lf 3178833)) (node (lf 120407060603027) (lf 4094042145) (lf 1080992019110461608) (lf 15436374118)) (node (lf 56627600613383) (lf 1679437) (lf 9445818464107210014896) (lf 125358687682646)) (node (lf 7449600047) (lf 50583239802948) (lf 17249050873) (lf 7449600047))) (node (node (lf 95118293082253) (lf 4501284810151336230938) (lf 17181688028) (lf 3342701)) (node (lf 121508719730829) (lf 5167947781) (lf 62129722662957) (lf 131952670539816)) (node (lf 2751774756) (lf 15906480269) (lf 2056403) (lf 136354877866086)) (node (lf 3288703017) (lf 1108007568553951430) (lf 3227925) (lf 3288703017))) (node (node (lf 11879456911) (lf 8389107765) (lf 130307766132933) (lf 117657408552976)) (node (lf 158331889221648) (lf 5839118407) (lf 130307497500845) (lf 116560447045686)) (node (lf 1532079) (lf 14966972615) (lf 1024123) (lf 1532079)) (node (lf 1080961229026328744) (lf 14832853147) (lf 3293473) (lf 1080961229026328744)))) (node (node (node (lf 873787397950718084) (lf 32988906012692) (lf 121510733455517) (lf 3227955)) (node (lf 46732801122309) (lf 516155) (lf 9076843046387410583718) (lf 136349911810076)) (node (lf 125906229469349) (lf 745549) (lf 62129856946225) (lf 16643981379)) (node (lf 15906218149) (lf 5704933395) (lf 1153060609606910140) (lf 15906218149))) (node (node (lf 1368199) (lf 1499317) (lf 14967070935) (lf 3277149)) (node (lf 1286173) (lf 4026925088) (lf 1925227) (lf 16644333688)) (node (lf 88859811084653856798556166) (lf 6241755205) (lf 1007715) (lf 131955757547606)) (node (lf 16040468655) (lf 120960574963908) (lf 3162371) (lf 16040468655))) (node (node (lf 112711552966797) (lf 12819325083) (lf 1859683) (lf 3309935)) (node (lf 990895282651873420) (lf 55531042086981) (lf 68726792429645) (lf 12080144436)) (node (lf 11879653543) (lf 6376005711) (lf 1728691) (lf 16643981419)) (node (lf 62125695672337) (lf 135254830145734) (lf 3211543) (lf 62125695672337))) (node (node (lf 1204243) (lf 33538661785629) (lf 1044961022799544484) (lf 15771762704)) (node (lf 811043) (lf 5839052807) (lf 7584211047) (lf 12214689846)) (node (lf 1053944579064430754) (lf 8781650092566125265038) (lf 1007675) (lf 1053944579064430754)) (node (lf 3557187603) (lf 9224371956933029675162) (lf 3227941) (lf 3557187603))))) (node (node (node (node (lf 155655) (lf 12282405043) (lf 68725718556749) (lf 3227943)) (node (lf 3422740499) (lf 103916399665309) (lf 61029808136231) (lf 92369446043676)) (node (lf 1351717) (lf 118211393151111) (lf 7449927759) (lf 14228676692)) (node (lf 4094009381) (lf 12396716465226540220432) (lf 2072701) (lf 4094009381))) (node (node (lf 1155205) (lf 1499191) (lf 16980353229) (lf 3342663)) (node (lf 1252030384766599174) (lf 4228309039) (lf 128108608659625) (lf 12214255651)) (node (lf 8412490009117514285188) (lf 1925325) (lf 62129655382064) (lf 125358553464916)) (node (lf 3288719399) (lf 14295916691) (lf 8255168575) (lf 3288719399))) (node (node (lf 1187975) (lf 16711590057) (lf 14967070935) (lf 3162467)) (node (lf 33537319477269) (lf 1614019) (lf 1941739) (lf 13087604776)) (node (lf 127005338427527) (lf 14832771277) (lf 679987) (lf 15772450916)) (node (lf 16040583343) (lf 1761367) (lf 3252619) (lf 16040583343))) (node (node (lf 11745239183) (lf 4094124085) (lf 59930162520101) (lf 85771570872336)) (node (lf 14966841487) (lf 117111747289221) (lf 139104396091621) (lf 126455917625396)) (node (lf 385069) (lf 7449862223) (lf 16577781943) (lf 138554572243056)) (node (lf 91882494582086001678942224) (lf 6376087635) (lf 3195163) (lf 91882494582086001678942224)))) (node (node (node (lf 1335429) (lf 12550824083) (lf 12839492372788973043788) (lf 3162411)) (node (lf 115460667555987) (lf 139100905971885) (lf 60480052314150) (lf 116558702215196)) (node (lf 55528894308389) (lf 1035941177349128326) (lf 132507192058031) (lf 15435874371)) (node (lf 7315234829) (lf 14027432081) (lf 68727664902236) (lf 7315234829))) (node (node (lf 13221601413) (lf 34088551858214) (lf 121510330736797) (lf 3260747)) (node (lf 10537361555) (lf 4228358193) (lf 136905372803301) (lf 14228414548)) (node (lf 56628003282983) (lf 1794243) (lf 141303419314353) (lf 131955623329876)) (node (lf 3154436111) (lf 8043744303020015894674) (lf 8188051518) (lf 3154436111))) (node (node (lf 1384593) (lf 4228358203) (lf 17248805073) (lf 3178861)) (node (lf 51131384569877) (lf 1613893) (lf 1941613) (lf 126455112319016)) (node (lf 1384489) (lf 15906480325) (lf 2023635) (lf 15435915366)) (node (lf 62125695688745) (lf 51682885648406) (lf 3326211) (lf 62125695688745))) (node (node (lf 13892968591) (lf 68723570860085) (lf 59380406698020) (lf 100065222246416)) (node (lf 122058542629006) (lf 1026932878448541828) (lf 139104396091565) (lf 136351522422836)) (node (lf 1417379) (lf 14966989007) (lf 17249018089) (lf 1417379)) (node (lf 132503030833297) (lf 14967087323) (lf 3211553) (lf 132503030833297)))) (node (node (node (lf 1597575) (lf 29140480991253) (lf 16980353243) (lf 3309867)) (node (lf 29139004465157) (lf 1135011022429913260) (lf 9076870068535266394310) (lf 10469859356)) (node (lf 88255274378863047984037892) (lf 655430) (lf 1076488969238724782) (lf 1925315)) (node (lf 15906250925) (lf 1728595) (lf 141304224768237) (lf 15906250925))) (node (node (lf 4764917767) (lf 16577454263) (lf 6376087639) (lf 3211601)) (node (lf 12550627475) (lf 4161241136) (lf 1117020816129425576) (lf 1335403)) (node (lf 56628540203047) (lf 5436448837) (lf 8892402629997261095088) (lf 126458199326806)) (node (lf 4058562945784431820814) (lf 50583239802900) (lf 17249050865) (lf 4058562945784431820814))) (node (node (lf 112710479126669) (lf 12819341499) (lf 140752388325584) (lf 3211631)) (node (lf 103364630364300) (lf 6778691653) (lf 68727060930637) (lf 136350717116456)) (node (lf 3221561382) (lf 8707854109071898083468) (lf 2056371) (lf 138553901154406)) (node (lf 62125695672361) (lf 122060220809414) (lf 3277077) (lf 62125695672361))) (node (node (lf 14026940559) (lf 4094009373) (lf 130307497435301) (lf 125353990062096)) (node (lf 303139) (lf 6912860231) (lf 8855504637150434525356) (lf 117659958689846)) (node (lf 1925295) (lf 16040714439) (lf 8389615707) (lf 1925295)) (node (lf 1466419) (lf 14967070875) (lf 3326241) (lf 1466419)))) (node (node (node (lf 1089541) (lf 29140413874196) (lf 139103053766813) (lf 3309875)) (node (lf 10182836931262867980292) (lf 4228309039) (lf 9076870068535266164902) (lf 138548935098396)) (node (lf 125905424130181) (lf 745551) (lf 62129856716849) (lf 16644595832)) (node (lf 12684992653) (lf 6107619411) (lf 1153060609606779068) (lf 12684992653))) (node (node (lf 1630343) (lf 16711606453) (lf 1827035) (lf 3293533)) (node (lf 18143888236565) (lf 565315) (lf 893035) (lf 16912769148)) (node (lf 88859811120685952352403462) (lf 7315497029) (lf 1007699) (lf 136353804124246)) (node (lf 12819226791) (lf 14765695186) (lf 3187075) (lf 12819226791))) (node (node (lf 774704907479523460) (lf 12550824091) (lf 6913040483) (lf 3342703)) (node (lf 120958896808076) (lf 46734412128261) (lf 68726792429613) (lf 13087703092)) (node (lf 1384615) (lf 7449747535) (lf 1126035161941164210) (lf 16644923512)) (node (lf 3288670225) (lf 1108007568553951430) (lf 3227927) (lf 3288670225))) (node (node (lf 1543675923) (lf 68723570810925) (lf 1062975421309026468) (lf 131951059927056)) (node (lf 1351843) (lf 56630687948871) (lf 62129856897103) (lf 15772074038)) (node (lf 1417261) (lf 1712209) (lf 16980599003) (lf 1417261)) (node (lf 3959873587) (lf 1810525) (lf 3260709) (lf 3959873587))))) (node (node (node (node (lf 9518817198302440767492) (lf 12148170899) (lf 51132995575837) (lf 3260711)) (node (lf 3025491222364862709779) (lf 139100906021045) (lf 60480052543558) (lf 98966515908636)) (node (lf 29140078370853) (lf 127007486173319) (lf 7449927727) (lf 14362894422)) (node (lf 3020201997) (lf 16174948559) (lf 68727732019293) (lf 3020201997))) (node (node (lf 1351813) (lf 34638307680295) (lf 14832738461) (lf 3162443)) (node (lf 1252047976952643590) (lf 12819325111) (lf 136905372803303) (lf 12215148598)) (node (lf 1368103) (lf 1695939) (lf 141303419363565) (lf 126458065109076)) (node (lf 4228259887) (lf 14698602707) (lf 7449862207) (lf 4228259887))) (node (node (lf 1384583) (lf 2039989) (lf 14967038159) (lf 3228003)) (node (lf 51129505521685) (lf 1630403) (lf 1958123) (lf 116559507521576)) (node (lf 127005875298439) (lf 15906513101) (lf 67076786634802) (lf 131956697071716)) (node (lf 16040452239) (lf 52232641470487) (lf 3260675) (lf 16040452239))) (node (node (lf 13892722831) (lf 4094124061) (lf 55531981545509) (lf 10939924496)) (node (lf 12751945870) (lf 125907840311429) (lf 132507057823949) (lf 12080472116)) (node (lf 483373) (lf 7449731087) (lf 16577650871) (lf 138555109113976)) (node (lf 132503030849705) (lf 8255168603) (lf 3277083) (lf 132503030849705)))) (node (node (node (lf 1597573) (lf 6863008549520194945170) (lf 12839352759550854397980) (lf 3195179)) (node (lf 29139004465171) (lf 139100905971869) (lf 135805726957799) (lf 117658213859356)) (node (lf 55528088969221) (lf 5369282628) (lf 132507191861423) (lf 15436636262)) (node (lf 11879686309) (lf 132505178579089) (lf 68727664902204) (lf 11879686309))) (node (node (lf 13221798021) (lf 34088551858198) (lf 139103053717661) (lf 3293515)) (node (lf 12550643867) (lf 4228358177) (lf 132506789388457) (lf 14362632278)) (node (lf 30239321546759) (lf 1925339) (lf 132506789224625) (lf 136353669906516)) (node (lf 7449468967) (lf 1744981) (lf 7382745150) (lf 7449468967))) (node (node (lf 92368641507460) (lf 4228341811) (lf 140752388325584) (lf 3195245)) (node (lf 2213753419977885646860) (lf 5704884293) (lf 68727060930661) (lf 11275165736)) (node (lf 26940786663461) (lf 13758931085) (lf 2023603) (lf 15772467302)) (node (lf 7583703087) (lf 47834259308566) (lf 3350935) (lf 7583703087))) (node (node (lf 927837190414786694) (lf 4094074925) (lf 55531914428452) (lf 13087408144)) (node (lf 14899724430) (lf 1026937276495052932) (lf 139104127590605) (lf 138550545711156)) (node (lf 1925293) (lf 16040730831) (lf 140754200477928) (lf 1925293)) (node (lf 132503030800529) (lf 14832853203) (lf 3244321) (lf 132503030800529)))) (node (node (node (lf 1335443) (lf 33538661720085) (lf 14832853149) (lf 3326251)) (node (lf 46731190509573) (lf 1564735) (lf 9076870068535266394278) (lf 15771861020)) (node (lf 88255274414894044026257412) (lf 655428) (lf 1974385) (lf 16107044931)) (node (lf 12684992677) (lf 5839167571) (lf 141304224653501) (lf 12684992677))) (node (node (lf 4765048839) (lf 1107989974220161190) (lf 6376054863) (lf 3293521)) (node (lf 14698111123) (lf 4161241120) (lf 1117024664621465768) (lf 1925283)) (node (lf 56628540137479) (lf 6241787981) (lf 9445818464107209818288) (lf 14362173526)) (node (lf 11879702695) (lf 46734747664404) (lf 17249018097) (lf 11879702695))) (node (node (lf 95118293049477) (lf 12685107355) (lf 17181688016) (lf 3244399)) (node (lf 120956816408716) (lf 5704818693) (lf 68727060930605) (lf 138549740404776)) (node (lf 3221561380) (lf 1695823) (lf 1859795) (lf 16107044971)) (node (lf 3288702993) (lf 135254830145746) (lf 3293461) (lf 3288702993))) (node (node (lf 14026940557) (lf 8389107757) (lf 1062977070778040516) (lf 126453501706256)) (node (lf 319523) (lf 5302181895) (lf 9298240007368015970476) (lf 125356540198966)) (node (lf 1532067) (lf 13893165199) (lf 8389615675) (lf 1532067)) (node (lf 3691421747) (lf 14698569883) (lf 3178789) (lf 3691421747)))) (node (node (node (lf 2483200005) (lf 32988905898004) (lf 14832804045) (lf 3277117)) (node (lf 10182981046450943836164) (lf 516151) (lf 9076870067985174806694) (lf 11274616867)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 62129789829200) (lf 16912449603)) (node (lf 15906349229) (lf 5839151123) (lf 1139548160517701820) (lf 15906349229))) (node (node (lf 11208351879) (lf 1499305) (lf 14967038159) (lf 3342685)) (node (lf 33537319477275) (lf 581699) (lf 909419) (lf 98967321215016)) (node (lf 127005875314855) (lf 7315628109) (lf 1007667) (lf 138552827412566)) (node (lf 11745419407) (lf 14295908548) (lf 3195139) (lf 11745419407))) (node (node (lf 918828891648401540) (lf 16845856923) (lf 106993846205060452603936802) (lf 3252619)) (node (lf 12819062927) (lf 55531042021381) (lf 110016382146554406048989228) (lf 116560312827956)) (node (lf 11879653541) (lf 6375989319) (lf 16712130791) (lf 16912449643)) (node (lf 7583703081) (lf 1794139) (lf 3277079) (lf 7583703081))) (node (node (lf 1812111379) (lf 68723570810909) (lf 1062977070777794724) (lf 136349106503696)) (node (lf 1368227) (lf 56630687883271) (lf 62129856897071) (lf 131953610063926)) (node (lf 3288703013) (lf 7583965263) (lf 16980598971) (lf 3288703013)) (node (lf 3691405331) (lf 68725718605909) (lf 3309861) (lf 3691405331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b23b4c2f90795 0xe5c1e6476b8ae6 0x163429e83b28edb 0x1dc629e85ac8edf) (w 0xf423b9c34f00bd 0x4a4116477585f2 0x184408a8169054a 0x170c2de85c50bee)) (q (w 0x16aa3bbc0070b76 0xe8c1de477989f6 0x1df629f822e8ef7 0x10f4198477f8b5a) (w 0x154c1de47818886 0x8ba3c2c5990f07 0xe5c1da478783ee 0xf542a683da8f13))) (q (q (w 0xf6e32c860687ab 0x1bac37784e50dc5 0x1cc427287248c0f 0x15242cc478b8e5a) (w 0x1e3e22e84868f1b 0x18a23c8c3970795 0x91c36a47938cc6 0x150423747958486)) (q (w 0x1e6622083d68f2f 0xf2c3cdc53d0b51 0x1afc12486ec8f3b 0xa7c2d647958f2a) (w 0x179633185e48f3f 0x1a123d0c5db0149 0x8b23d1c69b0492 0x8720d6c1b1035a)))) (q (q (q (w 0x13942d041b183ee 0x172e2e585e08f4b 0xc7c30a86430c5d 0xd9c3ce45e182d2) (w 0x173c30b436386c6 0xe841de436782d2 0x1e763b883ca8c2f 0x16723d3c54308dd)) (q (w 0x197c2ee47a9851e 0x1eae21783bc8bbb 0x1eb635f823f0db1 0x1eb4121823b0d81) (w 0x178e2e785e28f5b 0x1c7635d871d0035 0x1ebe367823f0df5 0x1ec611f82490e01))) (q (q (w 0x10c621884eb0b41 0x16b23d9c44107a9 0x139429847b58af2 0x1ee62be83fa8f6f) (w 0xeda3ddc425089d 0x18540b447bd8a8a 0x1efe27d85ae8c2b 0xcc21f9c3f308a5)) (q (w 0x11641b983ed0696 0x2cc1fd47c188ae 0x133c2c940b38756 0x1f160fb821a8f87) (w 0x1b7a3e3c5730b21 0x91c36c47c9848e 0xa7c11647cb8482 0x1f3e08682188f9b))))) (q (q (q (q (w 0x19523e8c5450435 0x14243e9c31f0f26 0x1f5e08281508fab 0x1e7a3ecc2cd061d) (w 0x170a3edc7cd0a7e 0x1c30887dd8cbe 0x11ec0cd84f68fbf 0xa340bd47e188ee)) (q (w 0x1f9626685248fc7 0x18aa3f1c2870fc5 0x1f7618f80070fba 0x1e823f3c4cd0b1d) (w 0x170600385bf0b82 0x11b23f4c1f70431 0x10741fd47eb8a76 0x13bc23c47ed8162))) (q (q (w 0x1fc60fb822c8fdf 0xa26144829102f5 0xaaa3f9c10d08dd 0x1fd607780e904b6) (w 0x2322e6c5cf0b99 0x150423545cf840e 0x65c0bd47f78766 0x1fee104855c8ff3)) (q (w 0x5423fec3a70b02 0x15cc2c647ff821a 0x200e14f87f09003 0xed2402c57d0ab9) (w 0x9cc10d48078132 0x1bdc26786fe9013 0x203626b858e9017 0x146c2c7480f84e6)))) (q (q (q (w 0x204e22283d69023 0xeca40ac2d50771 0x170c003481785aa 0x2bc07545c38b8a) (w 0x206616a86e28b8b 0x1bda40dc3670cb9 0xcf42c6481d85aa 0x208614b85aa903f)) (q (w 0x5a23efc7df02d1 0x14ec23546118c22 0x18ae315831e9047 0xa16145828502f5) (w 0x88a412c2d5061d 0xa3c3d488278aaa 0x20ae0ef87fe9053 0x372044c089041d))) (q (q (w 0x2bc130420f80a2 0x20be2788478905b 0x16b2418c2cd076d 0x20d63e688338a7e) (w 0x16ee2de85bb000d 0x11ea2dec0b10661 0xb1c18547d78fae 0x142414d881a906f)) (q (w 0x206e2d485ad0366 0x11ea41cc3fd0779 0x15141e7483b85d2 0x20fe139858e907b) (w 0x362420c10d02a5 0x10c41b4843815a 0x211e0298078908b 0x86c424c53f0b21)))))) (q (q (q (q (q (w 0x21360f680789097 0x232427c2e90785 0xe941058851815a 0x21563cf86f690a7) (w 0xaea42bc0b101b1 0x133c2c6485983be 0x21763cf86f490b7 0x157242fc3a107ad)) (q (w 0x190212fc25f04ba 0xa523c9c31f0f26 0x6fc037486184ae 0x219605680e890c7) (w 0xc2e16383770615 0x15ba433c5730f3d 0xddc2de48698abe 0xb1c3c080ef01d6))) (q (q (w 0x21ae16683c28b7b 0xdcc436c36b08a1 0xe0c292486f8846 0x21ce1d083be90e3) (w 0x164243ac409102d 0x150c23648778812 0x10243c44879843a 0x121a43ec09910f7)) (q (w 0x16a243fc3cf0a82 0x10241da488189f6 0x128c230849a9107 0x10fc1e948858abe) (w 0x2226166847c910f 0x21da445c45d0911 0xdd4289488d8ae6 0x22460cc80dc911f)))) (q (q (q (w 0x224e28285070bc1 0x125a44ac5410915 0x4c4246489788c2 0x226e29d84869133) (w 0x16a244ec43308ad 0x1ba43c0489f8ae6 0xe1c22b47818dba 0x228e22084569143)) (q (w 0x22961c3843f08ad 0x127a453c4cf0b1d 0xe0c18b48a985e2 0x225644a83ce9157) (w 0x1c9a456c4e50b35 0xf3a457c72d09f6 0xf424d48b185f2 0x22d62b1849e9167))) (q (q (w 0x1a45bc34708b1 0x65423e45cd8b9a 0x22e617c848c832b 0x148a45dc06501dd) (w 0x148245ec38309f6 0x77433e48bf89f6 0xac06e48c183be 0xbe422e848a9187)) (q (w 0x231e21083bc918b 0x220a464c43308a5 0x118424a48838132 0x233601483be9197) (w 0x1a22467c5730b55 0x1a4a468c70304f2 0x11f2469c75504f2 0x235e2cc88d58aa2))))) (q (q (q (q (w 0x236601581990249 0x218a3b9c02d0ee5 0x3f446c4863807e 0x160e265858291b3) (w 0xc3228ac4c70a29 0xb241d6430d858e 0xbae16282ea875b 0xbba176c2c505d9)) (q (w 0x3fc0a442ef858a 0x52e07f814a8293 0x13d2289c4c70a25 0x131427b44f5898a) (w 0x49607e812489ef 0x222091c0fd0245 0x131c447408984ba 0x138e25e84e284bb))) (q (q (w 0x137a270c4bd09c1 0x3dc09c44df897a 0x4f607b813c8273 0x80a09dc0f70275) (w 0xaf4170420381f2 0xc0615f830085c3 0x117a284c4bf0a11 0x3d408a445f8982)) (q (w 0x45e07a8116822b 0xd8a3e0c2c50f81 0x12fc4494363886e 0x1dde07a8776911f) (w 0x1a2e4c5c9000d 0x171c00345bf8b7e 0x171e3068168800f 0x5a2306c60f02d1)))) (q (q (q (w 0x186c10141698c26 0x80e30e82028c1f 0xc7a309c627063d 0x18b418f461b8c52) (w 0x189e317831e8c3b 0x117a18fc631063d 0x192c22f46298c8e 0x18be324845e8c5b)) (q (w 0x171a22fc64508bd 0x198430945c78cc2 0x117e330845e8c27 0x193a2fcc6630bf1) (w 0x198c2df46318cc6 0x1836331860c8b7f 0x174a30dc6630c35 0x197c2fd45d38cbe))) (q (q (w 0x181632f86048bf7 0x183a311c65f0c45 0x197c314460f8cbe 0x17f632c85fc8c53) (w 0x5a2003c659000d 0x196430e41698cb2 0x175e32185d68c3b 0x18da2f9c6430be5)) (q (w 0x190c31e46378c86 0x172632185c88c7b 0x1802313c6430c4d 0x18842f446018c42) (w 0x182e310860a8bd3 0x17d22ecc6210bb1 0x1c5400d45f58c42 0xc9e193801a8c43))))))) (q (q (q (q (q (q (w 0x6a164c2c90035 0x1c4c00d42c5858a 0xb1e163801a8c87 0x6a165c2cb0035) (w 0xcb400d43238646 0x1916362801a865b 0x6a323c70b0035 0x1c8400d46498e0a)) (q (w 0x193e38c801a8c97 0x6a32cc7070035 0x1c3c00d465f8de2 0x198e36e801a8cc3) (w 0x6a337c66f0035 0x64198401b8d16 0x1a2e35583308033 0xcc2007c00f0661))) (q (q (w 0x1adc3454015802a 0x188635b86208663 0x190a044c1010111 0x40c16546438d6a) (w 0x18b607d862c8597 0x117a317c0fb0c5d 0x3ec314445f81f6 0x18a6350864481f7)) (q (w 0x1922322c6b10c8d 0x1af432546478d5a 0x192e35c864e8c93 0x197a327c6af0cb1) (w 0x1acc33046598d4e 0x198635186628cbf 0x6a331c6670cdd 0x43443c401b8d06)))) (q (q (q (w 0x19be266847c8ccf 0x862345c10d08e1 0x1b1608686ab8f4e 0x1b7613882730d39) (w 0x1bc60fd81f90fbd 0x1c1610f821b0216 0x3c00a80190e39 0x9c415d47078eba)) (q (w 0x1c3e2b2849a8e17 0xe2c2984713827e 0x67c2ce471589ce 0xd342a9871989ea) (w 0x10843c283bd0786 0x78c26788708e43 0x21e617c86e48ebb 0xf441cf82fb0b85))) (q (q (w 0x13ec3724893879a 0x9e434348db8dd6 0x1c642cc48dd84e6 0x237e1c3844e8e33) (w 0xf0c1de83a50589 0x238e09f849691c3 0x1f3a472c2cd0781 0x16aa473c8a70a7e)) (q (w 0x15ec3cf48e989f2 0x23b646c80dc91d7 0x1f761cd83990fb9 0x1f7a477c7bd0435) (w 0x1482478c12d0266 0x4c424448f389f2 0x222a47ac45d09f6 0x12fc29048f78262))))) (q (q (q (q (w 0xe9c3f648f9897a 0x2323f6c57d088a 0x23ee05682070752 0x23f6313865109c5) (w 0x8ba47fc1ff045d 0x15fc2ce49018a8a 0xa0c0b4861e9207 0x88c01782ec8507)) (q (w 0x10cc2d6461f869a 0x241e098848a920b 0x242622e84fb090d 0x8c2485c53f0459) (w 0xff41da490d825e 0x2446266851e921f 0x12f4261858f0ebd 0x24562b988a69227))) (q (q (w 0xf041a7802d05d9 0x15dc2c8491781ba 0x69c0d485aa9233 0x130c25f85aa9237) (w 0x184c32684e0923b 0x24860c1891f897a 0x69c0d2890b1235 0x248e01084709217)) (q (w 0x8b2492c6130c65 0x60c2704927829e 0x24ae260846c9253 0x8b2496c5430915) (w 0x3d40a9492f834e 0x6042c940f581ee 0x136c16d87f69263 0x246613489189267)))) (q (q (q (w 0x136c19a88230b19 0x24de01a848a926b 0x24e60d481a51115 0x121a49dc45d08d9) (w 0x24da49ec35f06ca 0x117423549378066 0x248e0878922927f 0x250619d833f08e1)) (q (w 0x250e11185550b39 0x194a4a2c33f1241 0x24a625e892906ce 0x251e26184bf0b51) (w 0x252614d857b0b59 0x24da4a5c33f08d5 0x13342cc494d88ba 0x254626e8470929f))) (q (q (w 0x163a495c4bd1255 0xada4a9c4dd0302 0x11942a349558536 0x208c2c749578b0e) (w 0x256e2f280a892b3 0x1fae26e87eb12a5 0x54a4a9c143046d 0x54322495d803e)) (q (w 0x24c24afc00f0032 0x10cc1ea49318306 0x258e082847092c3 0x1fda4b2c55b07ad) (w 0x25824b3c3350672 0x195c284496185e2 0x12f4260846a92d3 0x25b62bd85aa92d7)))))) (q (q (q (q (q (w 0x1dba4b7c127046d 0x137a3b7c3350672 0x14224b8c6270ca2 0x15d42c849738cba) (w 0x2556134895492eb 0x25de0e581d30c29 0x25e62868143092d 0x6400780150c9d)) (q (w 0x159c1eb497b8e72 0x25fe4a485e092fb 0x167a4c0c3990765 0x117423749838afe) (w 0x261e2be8706930b 0xef41df834b05d9 0x166a4c5c00b1313 0xb34189498d8afe))) (q (q (w 0x25424c8c3bf131f 0x4ac0aa49518212 0x264e00782ec8257 0x241a4cac0150cb1) (w 0x54325490788ba 0x1dfa4cbc7590032 0x7040a4477f853e 0x160a4ccc49b092a)) (q (w 0xea416443f187e2 0x267602a80dc9337 0x267e0f4806500f1 0x268646c855b0445) (w 0x268e16884db08d5 0x8b24d2c34d05d9 0x8c24d3c29d026a 0xd6424349a9826e)))) (q (q (q (w 0x9403c49ab86ba 0x26be1a18706935b 0x124624883750619 0x1824d8c0a30275) (w 0x1ba030c079004a 0x26ce07580e90386 0x14824dac4fb113d 0x16d42cc49b7899e)) (q (w 0x26ee21083c29373 0xc4a4dec4e50b31 0xec45949bf85aa 0x2706273847e9167) (w 0x270e27e82f5090d 0x11e24e2c06f01dd 0x11e24e3c4e9023e 0xe5c3b449c988c2))) (q (q (w 0x128c23084769397 0xd8e1b18368939b 0x11ba1b4c50105e6 0x10842d049cf85aa) (w 0x9dc49882ba93a3 0xf841f283b49263 0x2756230855c93a7 0x151a473c27311cd)) (q (w 0x20442d549d78ae6 0x27660fb85469023 0x276e20482790f8d 0x11524eec29f056d) (w 0x11424efc5b50722 0x10fc43649e186fa 0xb0415f83ce90db 0x279601483c293c7))))) (q (q (q (q (w 0x279e15e82bf0625 0x27a622a837d061d 0x2644f5c2710435 0x3ba4f7c1f713db) (w 0x27ce22b89f186e2 0x167a4fac56307b1 0x9406e49f7885e 0x27ee14f82b493f3)) (q (w 0xf624fec38908ad 0xefa4ffc3d706e6 0xae2500c3bd0696 0x129c2b74a0383ba) (w 0xa7c2d54a058abe 0x28262518868940f 0xf0a505c29f0ef1 0xc141ea4a0d883e))) (q (q (w 0x5141bc8512860b 0x15ba507c49b092a 0x283c508c5610b6e 0x283e2b0830907aa) (w 0x284e23d84f30245 0x28560fb829f045d 0x11e250bc5731415 0x110c2274a198442)) (q (w 0x1534239856e9437 0x27aa50ec7851376 0x10cc4334a1f83ee 0x288e45b85a09443) (w 0xfca512c38b08a1 0xe941de43f387ea 0x289e07882ba87eb 0x13da4c6c4e51319)))) (q (q (q (w 0x118423d4a298342 0x28b622184509457 0x26ca3dcc43b0f71 0x3a401c837100ea) (w 0xeec2a9859880eb 0x2032517c343068e 0x109c228480d84ee 0x78c1c185229463)) (q (w 0x28d61d383d69467 0x13ec16182bf090d 0x28e60ef8522946f 0x14ca51dc28f0f49) (w 0x53425a4a3d8a1e 0x204e1d38812947f 0x167a520c12702a9 0xa5c15a47e58fca))) (q (q (w 0x16d43d24a43846e 0x291e2b38236948b 0x253e23583fd129d 0x1c5a524c0430619) (w 0x7740ab4a37946e 0x293613986c49497 0x217a527c4210775 0x7d410d485f8ace)) (q (w 0x294e219845094a3 0x191a52ac1990245 0x1cac00a800f0032 0xf5c184899a94af) (w 0x35a4cdc56307aa 0x1f7a52cc42700aa 0x269c118829900fa 0xe5c1e747df845a)))))))) (q (q (q (q (q (q (q (w 0x12642b1883694b7 0xf8418f4a5d892e 0x15943fd4a5f867e 0xa8c15285e08ff7) (w 0x298e017812294c3 0x11e4532c477032e 0x1e942cc855114cf 0x4e2534c5b109ca)) (q (w 0x122e243848b035e 0x260a389c4610e25 0x17324c1c17b0512 0x1ee2535c0930136) (w 0x2e23dcc415074e 0x9540bd425b84b6 0x1d64007899694db 0x1bc6378821a932f))) (q (q (w 0x1642537c25b01d1 0x8c2e04a7184fa 0x86c10f81f703f6 0x129438945c18762) (w 0x28c48681148e27 0x185430885c90bf6 0x8640c4859294e7 0x5cc14a4a7584fa)) (q (w 0xdc1e74a7782d6 0x1e8253cc0a30462 0xff43e34a7b8c36 0x225e0a1889694fb) (w 0x185a3cdc79b0799 0xcf41874a7f8842 0x2a0e1a682ea9503 0x2972542c4df0b1d)))) (q (q (q (w 0x20da543c49906d6 0x13d2544c49706ea 0x1672545c3530342 0x154c1e04a8d8852) (w 0x2a461b68458951f 0x225a549c5790a8d 0xcdc29248978aca 0x20b254bc33f152b)) (q (w 0x6440f84a998412 0x2a7601782ea9537 0x2a7e275838b0a71 0x115a511c4251445) (w 0x13342984aa18722 0x160c2ae4aa389f2 0x2a9612f80890162 0x3dc3e6823f0d49))) (q (q (w 0x3d434f40f781f2 0xb0c31740f581ee 0x3e616180fa81ef 0x117a07dc2c30c59) (w 0xd4c51442c38586 0x117e1a28a2e86a7 0x2752316c5610f31 0x12f452f462f8abe)) (q (w 0x1a9620c877a8d3f 0x23f2499c4051265 0x5fc3f548fd897a 0xda621b83688fd7) (w 0x126624c854b0939 0x259a24ec3a51315 0x12b45344967866e 0x24d619b89349317))))) (q (q (q (q (w 0xda23b7c4050edd 0x4340d8436986fe 0x1fce22e87f29453 0x372517c4291475) (w 0x3ec2a34a3b9516 0x29a6089821c94bf 0x8c2545c397102d 0x10743d44aa78262)) (q (w 0xd342d0441d8afa 0x2aa61be83148f53 0x1174555c2f9090d 0xc3c1ca88e4955b) (w 0x1d144af48e58796 0x13b414685a092bf 0x13b62a083b4851b 0x2abe05081ff0461))) (q (q (w 0x2ac6202881f0765 0x3d42dd85d10139 0x2ad60bf81169567 0x2aca548ca9108a5) (w 0x167a55bc0a10146 0x109c22a4ab98852 0x6bc2914abb8716 0x9dc2c84abd834a)) (q (w 0x70c0ce8a6c957f 0x3ac07480d701b2 0x8b401980a6833b 0xf41ea41c3845e) (w 0x2c220899a94db 0x134c2f04ac1802e 0x3d4237846d067a 0x15e421a85a89587)))) (q (q (q (w 0x1df63be85aa958b 0x1782487c90f08a1 0x2b1e07a8435086e 0x2b261c68389001d) (w 0x223a40dc0f51035 0x3d4382488f81ea 0x23c607a88f08e0b 0x1a2ddc0f50b75)) (q (w 0x3d42df400781ea 0x1f7607a87dc8b7f 0x170a2e6c0f50b99 0x3d42e445c381ea) (w 0x185607a86148b93 0x18421b3c0f506cd 0x3d42e3461181ea 0x183607a860c8b8f))) (q (q (w 0x224a0b4c0f502d1 0x3d44bf489381ea 0x178607a85e092ff 0xa0a4bbc0f512ed) (w 0x3d4494428381ea 0x1f7e07a87de9253 0x1702530c0f514c1 0x3d437845c181ea)) (q (w 0x29ae07a8a6a8de3 0x1f1a07ac0f514e5 0x14143a84a7384e6 0x182409d4acb8a02) (w 0x172430a4acd8b92 0x1ccc08686c8959f 0x145628a853495a3 0x2b4e08a85c90bfd)))))) (q (q (q (q (q (w 0x2b5630886050271 0x25da56bc5cd063d 0x2b6615b82bb0532 0x1ea256dc3a912f9) (w 0x43410e47a98696 0x2b7e2aa859895bb 0x67e0d0819f01b9 0x2b8604583f70171)) (q (w 0x2b8e3098639081d 0x2b964cd830d07a9 0x86410d801f15a5 0x16a41ad851e95a7) (w 0x85c2384ae78a02 0xf2a574c2d5076e 0x1e82575c43705e6 0x5cc14947a18b7e))) (q (q (w 0x44410c4aed82d6 0x2bc603e8ab295df 0x212a579c1a90a11 0x1142425c4090132) (w 0x2bde1a88af5868e 0x1de257cc2cf15ad 0x49c4544afb8ae6 0x4fe09f849e9153)) (q (w 0x166e26284cb0b35 0x1d1257ec03d106d 0x15944714aff88fe 0x2c06086815691c7) (w 0x2c0e24b80430929 0x1d82582c4c9098e 0x4c43f84b078b36 0x2c2e0518ad69613)))) (q (q (q (w 0x55c18b81051111 0x1782444c4c9098a 0x4c40aa4b0d89ae 0x2c46210872a961f) (w 0x1a5a589c565046d 0x11e258ac76113ee 0x132c2cc4b17820a 0x2c044af4b19898a)) (q (w 0xcbc19583250942 0x11e453184769637 0x1324262816f14c7 0x2c7e05083cc963b) (w 0x1e62590c04101dd 0x98c1114b238742 0x110441b4b25856a 0x9cc2c883fd08a2))) (q (q (w 0x7c41c8832b0dd2 0x15cc0ba816f03e6 0x14c42da87610476 0x7c40f984c50722) (w 0x5d4582814902de 0x2c9e26384c9092e 0x243c1d98021156d 0x108c395839714b6)) (q (w 0x9cc228869707fa 0x219c15a843304f2 0x158c37e8739053e 0x1c441788b270aca) (w 0x14c42da87610392 0x7cc26384c50722 0x243e0ba816f03e2 0x219c01f84330fe9))))) (q (q (q (q (w 0x12642b286fd0292 0x16d43b084c9092a 0x131c26283910a62 0x5d40b781f103e6) (w 0x2c9e02087f494b7 0x2bfa487c90f14b5 0x296e26282cd05aa 0x43457fc23b0dd1)) (q (w 0x2ca63a286d102ae 0x2c1e1318273160d 0x2ca2595c7a1079d 0x7cc48784a10392) (w 0x2c92594c17502de 0x127c374854f053e 0x55c0938105021a 0x72426484c702aa))) (q (q (w 0x1d143688b290dfa 0x5bc0f9890f0942 0xbc44df4b2582ea 0x12843a28b25165b) (w 0x243c0ba816f03e6 0x1bf40e489fa964b 0x108c22a4b2f9652 0x1a5c14f876b0866)) (q (w 0x98c2cd876104f2 0x1bf4592872b165e 0x243c296852f1652 0x243e0ba816f03e6) (w 0x238e26484c711c5 0x29720acc159121d 0x131c0ac8499164e 0x894264832b02ea)))) (q (q (q (w 0x238a0acc90f02c2 0x564592c6fd02c2 0x5844874159921e 0x1bf414f879c9653) (w 0xc2439c8b2911c6 0xbc40ac8433121e 0x180c0c2860c8f3b 0x14ec2bc813b1586)) (q (w 0x1e7c01985010a06 0x1dfc4fd89490b5e 0x1c4425d829f106a 0x10cc0a684810392) (w 0x1d64252874502b2 0x1f6a471c90f0952 0x125c09381590866 0x238c2b184c70992))) (q (q (w 0xcac3ce8837164a 0x159409f479d921e 0x126209fc4c9098e 0x4fc37e84c711c6) (w 0x49c3ed48e3921e 0x243c09f86fd11c6 0x4fe3ce81590866 0x62c4d589a70bc1)) (q (w 0x14fc29d85790672 0x1de445f852312da 0x72438884bb09f6 0x56614f813f0e9e) (w 0x90c3b082730dd1 0x19ec07886971572 0x98c0ac875903de 0x132c14f89fb0572))))))) (q (q (q (q (q (q (w 0x2aaa0acc1c9098a 0x7be27d87790a76 0x5660ac823f0df9 0x98c13882731629) (w 0x11e23cec4c50996 0x57e26484c502be 0x1d6431c89c30c25 0x1c4425d85b50822)) (q (w 0x26ac18747db8ec2 0x11743ed42f585ea 0x168419f813f0e9e 0xedc1dc839907fa) (w 0x1314237846b042e 0x98c09f874f08ba 0x1cac139876104e2 0x1e7439582d50f3a))) (q (q (w 0x1bf20afc15f0e8a 0x57c15a823f053e 0x26c534415f8392 0x1f6e1e482328f3b) (w 0x57e0af82430dd1 0x238e0c2818b08d9 0xad2487c04d0cf5 0x2b0e14b89c384e6)) (q (w 0x1ffa58ac7710ed1 0x7ec4784b258262 0x90437e4b2983f2 0x296c439872a965f) (w 0x55c1898105059a 0xbc43d94a5b8392 0x86252dca5b1663 0x1e8437482730216)))) (q (q (q (w 0x15041cf823b126e 0x219c1e586fd0a8a 0x4fc3a7871107a2 0x8ec03987f49667) (w 0xff43e382730dd2 0xe44599843308a2 0x5bc0f886d103e6 0x296c39c82f902ea)) (q (w 0x16d43b0813f0e9e 0x131c26283910a62 0x5d40b781f103e6 0x1f32039c15f0da2) (w 0x1e620afc131125a 0x2b6a0f8c3a10ace 0xb543f94a5b8882 0x2cd608687449667))) (q (q (w 0x1ba459bc10b02ad 0x1bf438887a10476 0xbfc05188949673 0x2cee12386e8912b) (w 0x2cf62ba83ff0b19 0x7d437e81310459 0x9cc37482230476 0xad4131859b0ec2)) (q (w 0x2cfe09f874f0392 0x24b6098892d0459 0x1d3c0e48b251675 0x1d143688b2f027e) (w 0x5d40b781f3095a 0x2c96039816100e6 0x14b40a88105167d 0x58436881f30262))))) (q (q (q (q (w 0x7240ba816f053e 0x2cbe09f874f00e6 0x22b43b0827315fd 0x1bf409f84cb096a) (w 0x5bc0f9852d165e 0xad4131807302ea 0x1e6257fcb250392 0xa5c592c2370ab6)) (q (w 0x2cbc37e856715fe 0x54257fc07302c2 0x1f1c3b04b2f91e2 0x2cee22c83fd0842) (w 0x2ce259fc0930f41 0xff409984ed0126 0x169c22a848d090e 0xbe445883cb0866))) (q (q (w 0x14b409f874f0392 0x1cc0b086d10a5e 0x1cac57f8739072e 0x14bc58382b51676) (w 0x1ba411281c90a5a 0x7ca276c0730476 0x5d40b784ed02c2 0x1f6c41a407380e6)) (q (w 0x586098829f02be 0x1cc37e81590da2 0x2bfc39c813f0e9e 0xec0ad814a80e7) (w 0x56e22083d282b3 0x1ca0f9c3670cb9 0x1ce0ba813f02b2 0x178209fc2eb08f9)))) (q (q (q (w 0x2c140a4415989fe 0xa4a276c55f092e 0x5e40b782470852 0x132c3b0859b0b32) (w 0x43449d44ff898a 0x5d426384ec8a5b 0x133c29644ed8992 0x1b443748b1d0e8a)) (q (w 0x924276874f048e 0x1cc299875909fe 0x13b612084c5098e 0x13b227fc5730b1d) (w 0x4c4401452d8b66 0x1f6e13989148a5f 0x16dc3ac82470dd2 0x13b6276852d0ec2))) (q (q (w 0x13b43a282491639 0x41410f44ed848e 0x2bfe27d8aac8a5b 0x1782582c1311189) (w 0x2a2a58ec4d309a2 0x10a42cc4b3987fa 0x149259dc4c50996 0x98c15a4b418702)) (q (w 0x22e609888b89687 0x3bc5a2c0410619 0x2c243a74b4787aa 0xa7c12486d1094e) (w 0x1bf412386e909da 0x77c15a4b498482 0x2c1c5a487591697 0x1bf436886e9053e)))))) (q (q (q (q (q (w 0x15b41208249048e 0xb541db44ed89da 0x2d260fc8218960f 0xb544c0c3ff1301) (w 0xe7421a83ca969b 0x171c3264b4f85f2 0x60c26f891b16a3 0x1f1c2c782bb067e)) (q (w 0x2d4e4aa85730976 0x2d5608481d302ad 0x11ba492c9250709 0x25b25abc10f05be) (w 0xa3c55c4b598536 0x1a5a5adc4c50996 0x14644674b5d84e2 0x184409785c296bf))) (q (q (w 0x2d8e0ef852496c3 0x16325b2c2971695 0x163a5b3c57507c2 0x17825b4c57704da) (w 0x108458c4b6b8702 0x2d7655c8b5c9633 0x17825b6c5030c21 0x76415a41818302)) (q (w 0x147a5b8c27716df 0x94a5b9c5230306 0xb441874b758152 0x2de60e785e096ef) (w 0x2dee26484c508f9 0x147a5bec60d0c05 0x2dfe26a858d066e 0x140c5becb7d0275)))) (q (q (q (w 0xa8414d86149703 0x2e1643180ee9707 0xada5c3c89b0ef1 0xe44131867b01e2) (w 0x1d642da85370b36 0x167c3c48b108b37 0xad413180c50196 0x2c4626284cb0572)) (q (w 0x77c5c4c2430da1 0x1d845ad86971622 0x166c11d86fd053e 0x1a5c03984c5098e) (w 0x8ec37e829f16b6 0x2c572459b8ec2 0x3ac1ea80b9164e 0xcbc19586b70882))) (q (q (w 0x5e4155876116b6 0x8ec2cd873902ea 0x135454a858c865f 0x12ec15a8269158e) (w 0x16ac281880d0e22 0xff4229459b8ae6 0x16e42cd851b0b1a 0x15cc2d585850a2e)) (q (w 0x5522cdc43309da 0x14245798a95835e 0x1c4425d861b0caa 0x2d6e1cb8ab09623) (w 0x14d431084a10939 0xe403783910092 0x13141958175098e 0x1cac0ba87f500e6))))) (q (q (q (q (w 0x5843a78b1116b6 0x15cc2d583650866 0x219c2cd8759086a 0xcbc11d86fd053e) (w 0x1244cd40399712 0x2c9c0af806f0e9e 0x90c1ea86d105e2 0xcac0ba86b70fea)) (q (w 0x8ec37e88670866 0xe601c8739065e 0x2ccc0938a5d0e9d 0x131c3a284b90ffe) (w 0x1b4427684c90656 0x290411b41758a2e 0x166e10581df065f 0x554085810711e1))) (q (q (w 0x1ade38884bb02ae 0x1ec2cd85650e9e 0x2cd22cdc1df0dd2 0x9c014815716f6) (w 0x1ba40ef859b0c42 0x1d3a2cdc23f0da2 0x77458d831505f2 0x14dc1be83910cf6)) (q (w 0x131426385b50a66 0xf424f48f180e6 0x13242638565028e 0x1141c1867a9623) (w 0x2c443a784fb0a46 0x77c14b829b0b36 0x1ba43b088f10eb2 0x166e11f86d10072)))) (q (q (q (w 0xad4588c26316b9 0x1d640ef859b164f 0x132c11f86d111e2 0x1d8401c86e9098a) (w 0x231424283128b37 0x1d3c22e82d51556 0x12bc39584a90e8a 0x23c42998b190da2)) (q (w 0x1cc26284c70b6a 0x1d163b080390dd2 0x1de2478c565093d 0x78c4874b358af6) (w 0x13142658b1113f6 0x1d143ac8761121f 0x1bf412580390dd2 0x166e27680390b36))) (q (q (w 0x9c0148b7b02e9 0x77c3108a7f0e56 0x2c841ea41758da2 0x2c9c3a2c2970882) (w 0x1b440ef8a5b02ea 0x1ba426284cb047e 0x222425a41758072 0x13b436881dd1636)) (q (w 0xdf41c8867b047e 0x1d642da85330a6e 0x1cc26284c702ea 0x16ba0bac0390dd2) (w 0x243c37444cb9702 0x1bf4276824b0072 0x1a5a299c03902ea 0x2c6439589ed1676))))))))) (q (q (q (q (q (q (q (q (w 0x7dc29987590b6a 0x166c39c81750dfa 0x5d601c86e90ec2 0x1c4299c05f01b9) (w 0x100c34b80f313f2 0x17cc2d48501063e 0xa6c5c18ac706ce 0x5bc15d82b50542)) (q (w 0x15cc38884bb064a 0xa6c563459b87fa 0x73c28d85a90b56 0x1c4425d880d0b36) (w 0x15cc2c787c7067e 0x55c0838b828b37 0x1d3a3b0c1dd056a 0x55435b81271626))) (q (q (w 0x1ade15a82970536 0x210425a812711e1 0x1dac1588b5308c6 0x20dc29a84510866) (w 0x1adc0ee867b0722 0x131c310807b0416 0x1cc26484c50656 0xf1413987c707fa)) (q (w 0x1d6427680390dd2 0x41c38240738da2 0x1c4425d832b843e 0x1a5c0228532896b) (w 0xad415084b5018e 0xff4192816f0576 0x11433d43258062 0x1f1c039832503ba)))) (q (q (q (w 0x1b4401c86e904e6 0x27943954073847e 0x1cc4fc86971096 0x1ba413987c707fa) (w 0x1ba4139859b0072 0x5e40ba8585052a 0xad2039c03902de 0x19ec368832583ba)) (q (w 0x16e41c8823f0e8a 0x2b6c22984510c42 0x212c34b89f90882 0x1cc39c81f10e56) (w 0x5bc0bc8585052a 0x1ba413987c707fa 0x1ce0ba84ed0072 0xcc0638a6b15c5))) (q (q (w 0xadc1b283e10d3e 0x219c3e2822f0b56 0x1bf40fb829f1006 0x163c3e3833f00e6) (w 0x12ec0ba857304e6 0xe601c86e90e22 0x1232039c361063d 0xbe4496416f824e)) (q (w 0x5e616a86c482eb 0x122225ac1dd0e15 0x13ec44084bb8a76 0x131e05185c2898b) (w 0x132615a814f0fe1 0x1222276c1371129 0x25ba299c1ab0366 0x8640a8859b83ea))))) (q (q (q (q (w 0x1fc40a782188c43 0x177a33dc1f7056a 0xee234bc1c3000e 0xb543cb46b785ae) (w 0x156c1ee46d1902e 0x85c23746e9948e 0x1bf640b88150a82 0x1852385c09b0b85)) (q (w 0x148a388c6270212 0x2e0a395c36506b6 0x2bc239cc2bb04ea 0xe5c3b683cb006a) (w 0x134c563474593ce 0x169c291852112ce 0x134e47c829b0542 0xad23a7c10f02ad))) (q (q (w 0x21da3acc2b9018a 0x252c1d9479784f2 0x10a4414488985b6 0xd8444f48298b6a) (w 0x187431d8410912b 0xc7618e841091e3 0x25b2487c397160d 0x2e0c21b894b95e6)) (q (w 0x18424f2c61112df 0x16aa32bc6571296 0xc7c57988890a76 0x222430d494b8cba) (w 0x142412986550a86 0xd9c054896d0af6 0x25d2054c94b0bd2 0x13742c745e987fe)))) (q (q (q (w 0x296e16d83b29297 0x4f2127c24f0405 0x2c460a98157034a 0x104258cc03702a5) (w 0x59c1014b1b8c72 0x15c42d44b21822e 0x16d45174b278b3e 0x2a162bb8a849677)) (q (w 0xffc30985e10c9a 0x2d762bb858e96a7 0x45c0aa81650279 0x2c6a08bcb11156a) (w 0x2a1258dc61316a6 0x12142d54a8584d2 0x17fc08b4b7b8af6 0x2e062df85c90c06))) (q (q (w 0x12fc5c4c2cf063d 0x278c21a829f0efa 0x278e1cb83cf06be 0x2ad60a98ab502a9) (w 0x2e2e25e84c3107d 0x87a39cc7390571 0x17825c6c10d04e2 0xafc44f894706c2)) (q (w 0x15cc5ad831e971f 0x87a5c8c435086e 0x1ca088c26f0222 0x2e0c2d685af07c6) (w 0x6cc5c740738b92 0x252a5c7c89f0ed6 0x53c445494b84ee 0x2e560fe86149727)))))) (q (q (q (q (q (w 0x18ac2fb8605022d 0x8a455a4b978c26 0x182c08b4b998a8e 0xb0e16180fb0bee) (w 0xb0c2a383e3172d 0x2e62161cb81010a 0xc7c07d85ff07c6 0xb0c05085cd0b92)) (q (w 0x279c1cb82f305f2 0x292161c0350676 0xb5c16143e38b96 0xb0e1cb83cb0eda) (w 0xffc2f082691635 0x2e5e1348b5c9637 0x18c63188a850c19 0x2c6c17e8b110c06))) (q (q (w 0x54c0d281d303be 0x2a1619d802302ae 0x2e6616b82f315ad 0xe5c1da82c3076d) (w 0x77c47c42c3921e 0xb0e4a382c29737 0x1782039c5cd00e5 0x126a5cec2fd025a)) (q (w 0x101c56b4b9f828e 0x55a5d0c0970802 0x7cc5794ba3803e 0x1d145d181df03a6) (w 0x20d41b081af1742 0x279c0b0829f0b5e 0xe5c1e5803500fa 0x1d164a489470eda)))) (q (q (q (w 0x25da5d2c23b0e05 0xd403e8ba307c6 0x25243a283e38f42 0xb0c03e89e7128e) (w 0x1db41cb83cb006a 0x130c26085468e8b 0x2ea63018b10974f 0x1e823a2c2110e89)) (q (w 0x2eae4f383cb006a 0x252414f89770eb1 0x1f42e48bab128e 0x1d141d9802115e2) (w 0xe5c1e5803513ce 0x1d1610882c30eda 0x2eb6083826f043d 0x87c0ab82ad1065))) (q (q (w 0x2cfa5d7c023043a 0x2ec64f38b3f8136 0x2eb419d8baf00e5 0x9bc4fd4073876e) (w 0x170c2e4861112ee 0xd44f383e2975f 0x92a1f1c94900fa 0xb0c37383e3044a)) (q (w 0xe5c1e587450ad2 0x15e418f42c38eda 0xf8e2d785ad06c2 0xf8a3a2c18302ad) (w 0x2ece0e582ad06ce 0x16bc2bc836111e1 0x4f40aa4bb58b5a 0xa84308860505f2))))) (q (q (q (q (w 0x2ece4f68bb3176a 0x1ddc5cc82a30f69 0x2840d8810d020e 0x1db41e5803503ee) (w 0xe5c1da83b70676 0x7ec5d9821a8f6b 0x1ed44a48bad00e6 0x1db41e5803513ce)) (q (w 0xedc19d89470b0a 0x1ca5dbc397076a 0x279c1da8bb70006 0x1db41cb83cb006a) (w 0x4a45d74bb7928e 0xd44f389491006 0x251c3b683970796 0x2ebe16180930136))) (q (q (w 0xd41618bb71762 0x2ec63b683970796 0x2e0601082d51701 0x1ed60d8810b0f69) (w 0x2eaa5dbc9e70f41 0x16ba5d5c76d072e 0xbe45884bb98a06 0x7dc08387769777)) (q (w 0x2ef6278847c8eef 0x2eca3bbc10d0eed 0x1db41e580351292 0xe5c1da83b70676) (w 0x2e3a5d9c21b128e 0x86c5d983ff04da 0x42c0838bab03f6 0xedc19d83cb13ce)))) (q (q (q (w 0x1ca5c7c397076a 0x251c5c7821d03f6 0x1db41e5803513ce 0x1d7a039c397076a) (w 0x2cfa5c7c4bf113e 0x2eae4f38b3f806a 0x1db41cb83cb00e6 0x1cc5d787b480e7)) (q (w 0x279c1618bb1171e 0x15ec12685ac80e7 0x18e417986128587 0x3da3dac33b0822) (w 0xbcc17c8b8f8c4e 0x1ed42c48547175f 0x3dc2a34bb18676 0x244c139875e9767))) (q (q (w 0x7540e68610977f 0x10141ff862a9783 0x9bc1328b2e9787 0x2d261368b48965f) (w 0xc725c0c2f91701 0x1f45db43198632 0x2f161e58035063b 0xbe418f860b0279)) (q (w 0x4a4308413d85e6 0x4c43ef4bc782a2 0x26c08581b08fbf 0x9944bb8bc69793) (w 0x2f1e0fb821904de 0x18425c4cb890765 0x151c15a8251053a 0x1f7c07980f703ba))))))) (q (q (q (q (q (q (w 0x2f1c139810715b2 0x17bc0fb8ba713ce 0x17be0fc897684a3 0x14b6131852d11ad) (w 0x1f7e2728a450b6a 0x14b6272852d0f49 0x2e625e5c4290d29 0xc625ccc2cf05f6)) (q (w 0x247c13886510c7a 0x2eb410f894109c2 0xe5c1da866713a6 0xcc0a944e1821a) (w 0xad258ccb19079e 0x104413889ed0bde 0x189c30e8b830c76 0x1d5c3ef875e8bdf))) (q (q (w 0xb3419d85ef0e86 0xed41db8bad07fa 0x85c3b083848fbf 0x18d45cc8b19062a) (w 0xc7c313861b14d6 0x3ca3b0c093072e 0x2e0c15a82b703ba 0x18825e6c107042e)) (q (w 0xa5c33c854903ba 0x85410989df137a 0x1bec5e585ab0b6a 0x130c25f8ba70e86) (w 0x188616787608427 0xcdc18b467993ce 0x2f2e1d988f10ec3 0x26421982130cf2)))) (q (q (q (w 0x1cc21a84370fbe 0x1882109c39713ce 0x84c3ab8bcb0eae 0x10d421b87df0132) (w 0x84e1cb89e700e6 0x1d7c5e5875f0c41 0xe5c3ef80990426 0x1cc21b843513ce)) (q (w 0xc7c4a08a5a8427 0x2c6404d80930b9a 0x84c08684e11256 0x279c1cb8435086e) (w 0xcec2f7421380e6 0xed41db89d3175a 0x13860ef872b1736 0x29522f7ca9711e1))) (q (q (w 0xf842f746218056 0x9bc15a45ef8e56 0x169c19e88fd0cf3 0x77c3958a390a4a) (w 0x29ac5e68b188fbf 0xcd418f86270bea 0x17bc1d984350fbe 0x2e6c39584e10132)) (q (w 0x1cc4f3839703be 0x9ec10f42138426 0x7ec2e644e1820e 0x199c10e82df0d3e) (w 0x199e08683b5076e 0x7ec3efc35f1655 0xedc10e866705be 0x199e08689e7072e))))) (q (q (q (q (w 0xecc4a083e10821 0x264535863f05aa 0x84c0868b190cce 0x84e03989e7072e) (w 0x18e41e780a10b75 0x18fe19d84110f6a 0x30c3bb80a1010d 0x29e45d38bc904d6)) (q (w 0xe5c1da81f70436 0xedc4e9863f0362 0x29e45d38bc9076a 0x2f1a043c39703ee) (w 0x172404c8ba7179a 0x24c2dd85eb0b86 0xe5c0fb8a79010e 0x1232043cbc913ce))) (q (q (w 0x30e0988b090b4e 0x8bc09885a514bd 0x21c03945eb8462 0x1cac26f40878426) (w 0x72c3268213863e 0x2eb438285bb0b9a 0x86c0fd821f0216 0x4ae4bb812a8c7f)) (q (w 0x171a52ac6270bc2 0x137c0aa864d0396 0xd941e78a390066 0x193652a835f06b6) (w 0x14fc0fc858f0c7e 0x9cc5d6821b1226 0x223c246463f8b0a 0x18ac2f080f9025a)))) (q (q (q (w 0x274c202863e94ab 0x18fe1cb89e7076a 0x180c3d08bbb079d 0xe5c10a8b190b7e) (w 0x296e4f380930136 0x2c642e187df1785 0x279c049809b072e 0x296e52d863e8fbf)) (q (w 0x29d42c9833d0425 0x9cc48c89770bd2 0x17243298397174e 0x24c04d89e714d6) (w 0x84e31f83b114b6 0x17a42c9833d0c99 0x41c10b83971232 0x2e9c1d882131632))) (q (q (w 0x21c31f839714b6 0xf3a109c9e700e6 0x177c326c35f014a 0xe5c5358007063e) (w 0x1e049809b13ce 0x2d4a48cc2fb0625 0x297e20281cb03be 0x189c52f8b830569)) (q (w 0x10dc52fc40507c2 0x85c1cb8ba713ce 0x84c1d987df020e 0x1cc31f8a5b174e) (w 0x205a109c397010e 0x24ac58c86670fbe 0x1cc1cb8213021a 0xd6c18a4213810e)))))) (q (q (q (q (q (w 0x2ec42a38a550c7f 0x1014083826d0b12 0xedc0d889d30436 0x7dc5d38883076a) (w 0x220c1284589872e 0x162404985c30b92 0x279c1cb81f714f2 0x84c04380731792)) (q (w 0x1ffc0d387f084a3 0x9f42e486150252 0x6c410c809304da 0x2e9c53c8251021a) (w 0x21c10981f71792 0x45a043c9e7072e 0x173404281179162 0x2945bd83ce834f))) (q (q (w 0x1824588861b0bb6 0x93c0a989e70c4e 0x69c00180230406 0x189c18f85ff0c12) (w 0xedc19d89d313ce 0x2c42101c397076a 0x1e842ef802307b6 0xf3c2438085014a)) (q (w 0x279c101835f06ca 0x2161cb83b70a86 0x18fa101c5ff1641 0x80c313821386be) (w 0x21400280011632 0xed41db89d30676 0x21c03989e7072e 0x80e5cd8756810b)))) (q (q (q (w 0x93e373823b0df5 0x1fe2042c085010e 0x235c576857f01fa 0x1b8c30385a10b32) (w 0x8ec37b42518072 0xe2c1c3899487b7 0x235c2be84550242 0x8ec37f84e5137a)) (q (w 0xf6c01c82cd07fa 0x2ec16683fd04a2 0x16262da86ea84a3 0x1bfa2efc0f10e71) (w 0x18fe2da86078476 0x9422efc1dd0bbd 0x23c418f85cd00f6 0x25b2128c9e70676))) (q (q (w 0x74c4bb84851706 0x2c440ab8153079e 0x18240018023014a 0x94431f85888ccf) (w 0x176c33380870866 0x10dc1cb86270c36 0x94619d89e700e6 0x199e2d184fb1765)) (q (w 0x23f439cc18902ad 0x189c0ef86670a42 0x1143244667974e 0x1fe65d286ee8fbf) (w 0x279c21b866704a2 0x274c0428ba7010e 0xed41db833b00e6 0xcc1e74251872e))))) (q (q (q (q (w 0x17fc17d8667956a 0x220e00082130c4e 0xedc4e9833b04a2 0x279c1cb8ba7076a) (w 0x216042808700e6 0x94606680c70575 0x1f42ff8609022d 0x1e845c083ce822f)) (q (w 0x17fe01089e7072e 0xb3c4418627022e 0x45e4f383970042 0xff422a837d062d) (w 0x162408b892b8766 0x26563738433072e 0x45c1d982510bdd 0x1b9c4ca825183be))) (q (q (w 0x10dc21a89e7072e 0x296e2a88476932b 0x10d411d86fb022d 0x16d437f4a75886e) (w 0x2bb60488ba0952f 0x1bfc51786891232 0x279c11d86fb0dee 0x29d431f83970766)) (q (w 0x94231fc995086e 0x279c1cb863f1736 0x1cc3fc8437086a 0xae2042c085010e) (w 0x18fe4fd82518196 0x11da4cac5a50a8d 0x28447f4a2f8942 0x77c4b7897691ff)))) (q (q (q (w 0x1734011815703a6 0x220c313831f0cb6 0x58447f891d086e 0x265447f491d853e) (w 0xb5c2e6499583fe 0x3de1cb80f7132a 0x2abc2e6802302a5 0xcec4e9891c94eb)) (q (w 0x279c1cb83b5076e 0x2e8c3ac8ab2923b 0x2ad2590c9e703be 0x17e62fc85bf025e) (w 0xc3a55ac4f10245 0x4bc2e64b2b86b6 0xa7c47f89e30466 0x279426185aa93c7))) (q (q (w 0x1d640e581d315e6 0x2adc59085c30b92 0x17e432a89e30146 0x23fc21b89e70042) (w 0x18322fcc161053e 0x2acc32a8ba303a6 0x12fc5908aed0a12 0x1df40fe812f0252)) (q (w 0xa7c4f3822f0466 0x33406382b68cab 0x17c407982b693cb 0x151c2bd81690506) (w 0x8a45d3865701f2 0x54c0e581d303ba 0x279455b801f1746 0xecc32a80a31642)))))))) (q (q (q (q (q (q (q (w 0xa7c47f81610bf2 0x24744f38397086e 0x2160398087010a 0x5ea0a9c461145d) (w 0xe43e041698072 0xa0e01c828882f7 0x1f82142c0390509 0xe42de42898072)) (q (w 0x17c601c87e28b7b 0x52007c039001d 0xe400c40158072 0x195e01c89928033) (w 0x2b223e0c0391305 0xe40ce47e18072 0x5342c280848073 0x2abc4ae809c833b))) (q (q (w 0x17f41af86668fc7 0x93c2e885d50c26 0x279c0028001013a 0x2045d789d68bab) (w 0x279c18e8ab3079e 0x186c2e5864c8bfb 0x7c58886030c12 0x17544f385fd0006)) (q (w 0x16ac0ea8af28bfb 0x7f41138ba3158e 0x196c4ca85471566 0x189c07c812f0252) (w 0x10145e185d90fc6 0xe5c5c885730812 0x1cc1f089e7010e 0x4c407b41d5829a)))) (q (q (q (w 0x3c33040f794ea 0x189c44180f6844f 0x279c04383971722 0x5340398437086a) (w 0x220c2ff40f7880a 0xecc2f48593067a 0x2442048279049e 0x279c0438073072e)) (q (w 0x18c42ed45d9829a 0x3e42a345ff814a 0x2bc445846098c22 0x15cc5ad85fd0baa) (w 0xe5c04384350bb2 0x17560a6807313ce 0x72c0e981df1635 0x45c1d985d51746))) (q (q (w 0x10d44f38087072e 0x15cc5ad8073086e 0x21c12785d9029a 0x12fc0ea4117829a) (w 0x17e40b085ab0766 0x10dc2b98117053e 0x5340438073072e 0x74c0ef85fe822f)) (q (w 0x2a140ab83cf0396 0x220c43d80030046 0x274c1da8405076e 0x279c0398087022e) (w 0x29520eac397029a 0x1ce22eac26904ee 0x175452f858f03a6 0x182c0d38547175e))))) (q (q (q (q (w 0x10dc2b98b910c02 0x279c043888303aa 0xed4202807313a6 0x93c0a68397022e) (w 0x18520d3c14d010e 0x3dc1db41d5853a 0x45c0d38397076a 0x1a441080ee81ef)) (q (w 0x47c09081690c86 0x36405780ad0446 0x244c34a81f504c6 0x12fc3738ba70e86) (w 0xff407b86b50986 0xe5c08b83b510f6 0x6740398433010e 0x2160a68085029a))) (q (q (w 0x3de5ce893902a1 0x233a08bca8b0109 0x246c0a881af0356 0x1174588419d8ae6) (w 0x274000801f16ae 0x80407b8614834f 0x11b42c384dd0a8e 0x4ac2e340f788ba)) (q (w 0x27455985d10bae 0xb54042409d93ce 0x3dc4ab846a8257 0x6ac09e40f788ba) (w 0x69a09ec151056a 0x4f20d3c5d30c0a 0x133c2c58ac712de 0x196c238819d09ba)))) (q (q (q (w 0x4f61f084370c4e 0x9a42f089771529 0x255c5c189590b56 0xf3c07b813d0212) (w 0x4ac1db807d0102 0x189c2b98397000a 0xf840428933086e 0x53403989e7022e)) (q (w 0x163c134860e8103 0x2c6423384690a8e 0x69c1db82df0b86 0x10dc2b9862b0102) (w 0x1cc1cb811707c2 0x21449989e7010e 0x2141cb8875029a 0x2060a68087049e))) (q (q (w 0xd7c16a895114c1 0xe5c05088ff079e 0x214040893313ce 0x3de0a6807307c2) (w 0x279c1cb8a610151 0x2a604280811266 0x17b42f28b750c19 0xf3c11582b701e6)) (q (w 0x72c0ee80a906be 0x1174559874f12ba 0x21c2378b190a86 0x53403983e113ce) (w 0x4ac1db80f70812 0x13742c38081072e 0x45c2c58085099e 0x255c0fe809c8153)))))) (q (q (q (q (q (w 0x21c26e80a9003e 0x45c07b8409029a 0x2041cb812b076e 0x9dc04e4081810a) (w 0x2044ac892304d2 0x102407b812b076e 0x5340438397022e 0xb544b54081810a)) (q (w 0x2060428081013b 0x1fe2054caed076d 0x3de0a68081010e 0x134c095c2510569) (w 0x20a437f413d83be 0x4145b1823b0d12 0x23c44a08967067e 0x279c09e8072833b))) (q (q (w 0x1bfa09ec14d010a 0x4f411d866d13be 0x67420386270bbe 0x204042843313ce) (w 0x10dc08b83e107fa 0x67607b814d00e6 0x23c416d8967062d 0x177c4ef866a834f)) (q (w 0x101c09e86270dd6 0x10dc07b819d034e 0x21c08b83fd07c2 0x214039843313ce) (w 0x192207bc14d0102 0x5432f41178032 0x278a09ec00f0032 0x279c16f82db1616)))) (q (q (q (w 0x1cc21b8435010a 0x3dc0a6829f11fe 0x2adc00f8940833b 0xedc32a89e511e2) (w 0x58447f819d0766 0x3dc21a8437053e 0x279c0438073072e 0x2740408085029a)) (q (w 0x7dc53c4073810a 0x2161af8b2a8103 0x21e00c8015044d 0x27600780190c51) (w 0x1ac07bca6f01dd 0x69e49b848a833b 0x28aa100c4690229 0x5408b4227894a))) (q (q (w 0x5fc15a4117801e 0x4ea127c21915a6 0x9bc30a42518906 0x9e4342446784ca) (w 0x28c17d83ce88e3 0x14c02a84f485f7 0x22c2241c0dd0b3e 0x46c113448b8146)) (q (w 0x79c0f58168844f 0x7ae53583b683cf 0x5a2128c2510a8d 0x167a269c2a9054e) (w 0x5400d44f5833e 0xf2a2c3c00f0032 0x2b401c45d39756 0xbcc5cc80a88bab))))) (q (q (q (q (w 0x2bba054c401072e 0x13e451945d784de 0xe241c681168bb3 0x179613885c08bbf) (w 0x1f9a04ec0150139 0xa9412845f984c6 0x94611782310b4a 0x24457685cd1711)) (q (w 0x6bc09d45fd812e 0x2a40ec85ee8bff 0x2e4416e85090766 0x186c2df860d0cba) (w 0xdc09d86030c16 0x8cc24281af03fa 0xe5c1e7877d045e 0x10dc21a86c30153))) (q (q (w 0x17be039829f11fe 0x1734307c2d70625 0x18c603986c31722 0x2be2326c4290ba9) (w 0xcdc478465585ae 0xedc1d9830f0bfa 0x1b0c1cb86310caa 0x28c0398437086a)) (q (w 0xa7c47f85ef0792 0xc5a2f7c0730f5a 0xb7428486318702 0x182c30d85bf0cba) (w 0x12140d7813b0c06 0x16bc41a857906c2 0x1cc14f879f0142 0x1db41cb83cb006a)))) (q (q (q (w 0x1b0c2f787ad05bb 0xaf432a448580e6 0x2a232dc3b70bdf 0x279c21b843500e6) (w 0xc3a054c29f11fe 0x140c2d5465d866e 0x175600b85d48ccf 0x2ada242c2430909)) (q (w 0x195430783b70bfa 0x28c14f88ff072e 0x2a4a054c0a90792 0x1cc3d645fd81f6) (w 0x10d421b80a88d2b 0x121436d869505ba 0xedc3b080068153 0x10d405483971232))) (q (q (w 0x862003c3970766 0x146c15a44858312 0x163c4078b830b56 0xad234ac57304e6) (w 0x237a39cc5ab15e6 0x62408a474f8b6a 0x1d86139821f0b1e 0x171626985c502d1)) (q (w 0x2a403985730ec1 0x1d8616a82d70762 0x169c18a85210709 0x61c06782b501e2) (w 0x2e64055818902fe 0x87c0fd81f9022a 0x2a4039827113da 0x179c30d86350762))))))) (q (q (q (q (q (q (w 0xcec18f86010c3a 0xb5c15e8437086a 0x1d84055c8f105aa 0x10d419d831f0c02) (w 0x33e00382bd086e 0x2aa0c3c91b0569 0xaf421b84350676 0x11a40c484de8157)) (q (w 0x9cc34a858f043e 0x189c32880a90762 0x10d421b857316b6 0x2a45398007057a) (w 0xc402586588bcf 0xaf421b84350caa 0x1a243268093000e 0x1e2421980a90132))) (q (q (w 0x1a9c2f38703019e 0x8c10040cf847e 0x9cc2c7821f0312 0x194628185208403) (w 0xaa4269828309e9 0x13d62a88559046e 0x1b4c1c180490cd1 0xc541be84550b6a)) (q (w 0x19545cc80310c52 0x26434284290c9a 0x1b5c05583b50126 0xaf406786a10bce) (w 0x10cc21a8437000e 0x1e0548073072e 0x24c04d85c31785 0x802055c3b70766)))) (q (q (q (w 0x15cc1d88bc30bf6 0xd444f83610156 0x2ae1cb89e70796 0x33e049809b159d) (w 0x1f1c1da8a710586 0x227c01a81b30156 0x1dac4f3876d0796 0x2a403983970ae6)) (q (w 0x2cfc1e540ab800e 0xe5c4f3876d076e 0x1822100c0070152 0x17043d0826f03f6) (w 0x2ed43da82a10af2 0xd419d82bd072e 0xbe416a82d71292 0xaf615e85e48b83))) (q (q (w 0x26f425784e514b5 0x170401a82bc8bcb 0x1c3b683970796 0x2ae10080ab0152) (w 0xed400385d30ed9 0x1e05480ab072e 0x87410d81850229 0x3ec5748aee8157)) (q (w 0xa8c306869f0a8e 0x180c30581ab0b4a 0xbe41288231045e 0x279c0fb83970792) (w 0x197418f4201886e 0x183c05085cd0caa 0x2040398201079e 0x2a400389e7072e))))) (q (q (q (q (w 0x16ba100c437086a 0x17f2128c7f10bfe 0xb5c16a86550b9a 0x279c10082dc857b) (w 0x10dc32a4201800e 0x279c04083b3086a 0xe5c10083b50126 0x279c16e80a9000e)) (q (w 0x90c3734007800e 0x20600380730d9e 0x151c0fb80730f5d 0x20426083970986) (w 0x7dc5d34007800e 0x206544849a80e7 0x97424b40a98956 0xb763b487528403))) (q (q (w 0x20ba2d2c5b31519 0x143424b45c18232 0x179e20b87068ba7 0x17f61c4838d0e0d) (w 0x17fe2da839108b1 0x1d3a304c4430e0d 0x16d44de460b8886 0x1a7e27d889a8c1f)) (q (w 0x1d8627284af08f1 0x5a23d0c3fd0f11 0x208c42d47b589e2 0x1f9e21987688fc7) (w 0x11ec23c834d09ed 0x208654184788ff3 0x1662411c3fd102d 0x20be38c8829916e)))) (q (q (q (w 0x21d62d584f9092d 0x2c323f7c7ef05d5 0x109c00c487b89aa 0x253c1d94883882e) (w 0x1c0a687949137 0x24760588706916f 0xf2a491c2eb0511 0x179a49cc2fd086e)) (q (w 0x109404345e7884e 0x854237494f882a 0x1c0210ac547076e 0x7ac18f4951942a) (w 0x219a0f5c3ff080a 0x28c0f58957886e 0x256650a87b083d7 0x7ae16a839703d5))) (q (q (w 0x1ec20c3c2a1030d 0x1c6c2c8895903d6 0x1c45b857304e6 0x1c3b380070e92) (w 0x25660e7865083d7 0x12624aec8f3092d 0x9240f5496b89f2 0x28c050824e83d7)) (q (w 0x7dc139829f142a 0x1c0438d8463029a 0x1d9c11f8007116e 0x7ae12481eb000e) (w 0x25be20283ff0bc1 0x1c1a4c1cb5109bd 0x11540588993870e 0x265655d86bb0072)))))) (q (q (q (q (q (w 0x11624e9c2a9046d 0x2c406b49d78716 0x2a62af80a893bf 0x22024f1c2f112d5) (w 0x1954515c4350af2 0x22c405180a1076e 0x1a6a517c3971272 0x25ac3a94a5593da)) (q (w 0x110c45e85af15fa 0x19fc32681e30866 0x11c026815d0e3a 0x1aec1e281630096) (w 0x7ac14f85b50ec6 0x22da326c0070f62 0x19741d9496b942a 0xf245358655063e))) (q (q (w 0x10dc1cb896b0146 0x23c232ac093086a 0x25ae1db83b5059e 0x16fc301829f04a1) (w 0x284051814d0136 0xe5c3b488b70eda 0x7dc3268a5484a3 0x193600388b70f62)) (q (w 0xb5c2dd85f70155 0xbc4389875294b7 0x2542389c3cf1162 0x254600388b7047e) (w 0x297e20a84250e0d 0x1a6c21482d513d1 0xf2421980070132 0x22dc1cb8951160e)))) (q (q (q (w 0x127a4a8c64d03d6 0x94438049e9906e 0x2544128c71b047e 0x7524a8c90f000e) (w 0xe5c38941d58532 0x1d240038701000e 0x22dc50a800712a2 0x183c1c589868e27)) (q (w 0x1c3d849878c16 0x1ec438d86548f63 0xeda32ac007116e 0x28c050865514b6) (w 0xe5c38987b103ee 0x254438d88b7029a 0x15fc0f34655800e 0x13944c3860f0a72))) (q (q (w 0x942389c6bb095e 0x11ea128c0070caa 0x118425281051062 0x94451787530362) (w 0x1c6c1cb87130ec6 0x22dc4a887490f62 0x94600381eb0c9a 0x944326c42914a9)) (q (w 0x7ac45b87b103ee 0x15c43cf41eb800e 0x1956431823684a3 0x156410485d302d1) (w 0x15662b284d3046e 0x1be22e9c24903d5 0x78c45e47138482 0x28c050865a8f63))))) (q (q (q (q (w 0xb542e680fa9063 0x22de1db854705ae 0x117410a85711135 0x1d8435c421585aa) (w 0x42c3bb476181fa 0x30e06183ca8eef 0xec42d084cd0d15 0x10441b489b87fa)) (q (w 0x129c25687408083 0x13862708704917b 0x2472413c8d9104d 0x1a40b448d98c16) (w 0x254605183cc923b 0x261e23b8ab508f5 0x27ca296c3fd0a59 0x16c38349f38886))) (q (q (w 0x295606c80dd0162 0x1a4a52dca9902d1 0x299c45645a58b4a 0x16c427285490a96) (w 0x49c4f1454b895a 0x299e21989ca93c7 0x223a535ca8b0d21 0x29c62d685a90536)) (q (w 0x15bc2a48b390b39 0x10a45354a758b62 0x14ac22c4a6b87fa 0x16c453a8a6b0b42) (w 0x14ae1cb8b070132 0x14ac535c2630d89 0x2c2445e452b85aa 0x2c243a048bd853e)))) (q (q (q (w 0x1bdc14f88bd10d2 0x14ae2d882410a56 0x1b645028b050dc9 0x16c429586e30482) (w 0x152c256856e8a57 0x14ae29585b10a97 0xe5c50282150d99 0x1b2a10ac6bf0b62)) (q (w 0x16c429582150a96 0x14ae16a8a6a842b 0x14ac21888d901b1 0x26434d84290b6a) (w 0x1a6a295c397160e 0x1e941fe8429100e 0x16d42958749072e 0xf2c21989948a97))) (q (q (w 0x298c250875305f2 0x10a414889bd0aa2 0x14ac3a484e5072e 0x1bb436a854b0b6a) (w 0x12844e44807842a 0x235c16688ee917b 0x26f42bf8293032e 0x14ac3a484e50f42)) (q (w 0x2642a582630b6a 0x1b5440386ed0d36 0x2e0c2d74215842a 0x152e094882a8a57) (w 0x3d0c57f0f69 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8120885333),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(28,999920074428227738),(32,117661570228367),(48,62871669684270893469147278),(57,58829375463477),(58,14899880090),(64,74357498236005668575559814),(66,6375989316),(67,981897982156111924),(68,100067639189659),(78,981897982156013608),(84,75264155684703894810968198),(85,88255274419400942389723140),(89,9224371956933029240979),(97,31133049957879182753439785),(103,2150145887743171664255145149112326),(122,1182075622925584638699248678375628351238979588),(123,999918974513856654),(124,218259904036963),(125,224307217989731),(136,55528894341140),(138,10773348923201055662084),(139,1135026966690889852),(145,810742502202318980),(146,1026915284316102788),(149,51131451834397),(156,10846928735012546469894),(157,10847144907794660253702),(158,1035947774888738918),(159,71335072983978957992132740),(164,819750800968704134),(165,1035923583082487942),(169,1085497268072390852),(172,18777597050402363529304283675741339692),(173,135254360342726),(175,56629546901545),(176,56630687752233),(180,102266259734690),(183,91816603738182),(186,463918594536169513),(188,454910295635566633),(189,140751448629445),(192,2150158270771006118243477641109550),(195,8187772975),(202,8449626707038779580580),(206,8191336267255731339399),(207,130306893258909),(211,88859848212345678522023959),(214,30239925592079),(216,30240126828564),(225,10256777048639016419346),(234,1819512527802261548),(243,1085469776657326242),(245,1116985623434682453),(247,62129319895102),(248,14430150839),(249,1652879341253935148),(256,609139043437913678974176051366),(257,16107003945),(263,990895282651799685),(265,778319),(266,76473450232009123261243477),(275,1040457421158785193),(295,2028404387190916764624879892971526),(296,16845094967),(301,981889732597473426),(302,131957435981998),(303,1108009767241474203),(321,1139514621251829917),(322,851279847053607069),(324,76171182117838041390874820),(326,9445872508950931742893),(350,17614339960404300322178292959496257542),(353,6308732987),(354,887298196832829572),(355,896305396087570564),(356,950348591616016516),(357,124804368744580),(366,9150620954451239428178),(368,11953940565911115702276),(373,116561924366468),(374,125358017388676),(375,125358554259588),(378,56631426146372),(381,47834259185671),(384,12027736550504854511622),(386,122060220784775),(389,117661100007558),(390,126457663250566),(396,1567320846287626268),(398,243207025671061508),(399,15053020595190753755202),(401,923326993851793540),(402,34088887328785),(403,932334193106534532),(405,262463237818372264576912883718),(406,986377388634980484),(407,9076653868811559501865),(408,119860593524899),(425,138554573168781),(433,4058707082415199346758),(435,1842030525603495980),(436,7584014415),(470,981902380739747986),(490,14899929286),(493,125356473090102),(497,123314344733815953424924734),(504,138555311235258),(505,17181663387),(506,14765695123),(526,1153060607526084765),(536,9445872508949925167261),(559,1153060607123661005),(563,1819512527668027438),(568,756690507694317608),(577,626473226597592430476898050193),(578,490925348289396781),(581,463918595878346759),(584,131407277514886),(588,1071984270166769830),(590,15302566035),(602,238713322386726929),(605,67627347927078),(610,62129319952422),(611,119989097627488584571437060),(612,2287666511357753499685),(613,18777495628448103840467231110435495942),(617,105015642783906),(623,13429734148748914294828),(624,2150098844208105591414070947512326),(625,13429788191944442740780),(630,56630687752199),(634,626472017192121420791814570141),(635,1135039063399170220),(639,8389492796),(644,13503521126143398363182),(649,131957436039342),(650,596758434119235748101247860910),(661,1819514729711517740),(662,633901773564567401644704571412),(663,56628540252201),(665,56631426015279),(677,4169419054460850004009),(684,72846340961463739788607650),(705,138555311210682),(707,981897982155915292),(708,1157564204535644212),(717,1107989974219120679),(722,76473782584184913745723420),(733,1751936540138848260),(734,112163542253725),(735,1769950938648330244),(736,9335097462319832473769),(737,1787965337157812228),(738,8191178623127905386653),(739,1751958533056086060),(740,1823994134176776196),(741,3318039),(742,1842008532686258180),(743,115460868882579),(745,92915846799445),(746,122060555919507),(747,55528894382125),(748,16039944209),(750,3252503),(751,1135026966891733116),(752,262470492037476332793191841836),(753,3350807),(754,77380587593330983257538729),(755,1117014217448464504),(756,68725584339004),(757,1010189298707611369461237751830),(759,32039855016569794759639046),(760,1139514621721690274),(761,3318049),(762,3350817),(764,130304812490874),(765,3252517),(766,1117012568382251128),(767,139104395952273),(768,3350821),(770,3252519),(771,131953542955062),(772,1117015317765783672),(773,139104395952335),(774,1769972931565568044),(775,1139548160853319900),(776,1783483730447679532),(777,14352044320389790793794),(778,1819512527466643500),(779,14765711573),(781,14499618272979467206722),(782,14794766178158820032578),(783,8744783619967881224370),(784,98967322140813),(785,3252549),(787,14942340130748496445506),(788,756685010740740136),(789,14610298737421724516418),(790,16711868626),(791,9224493560170953719986),(792,7583932484),(795,3318097),(798,3318109),(799,418868853897297949),(801,80273342496875),(802,1026900988382969956),(803,954843394345042004),(804,1134987379439861884),(805,1080944183911415920),(806,76473708671047349289001010),(807,963850593599782998),(808,62129655119919),(810,74356538820642609040588943),(811,1026940575633998021),(812,819735405523927094),(813,262470492295757778017409187846),(814,51132458647620),(815,1035908187637710950),(816,810728206269186100),(817,657604719426961424),(819,67077793103919),(823,1031448572636463213),(828,34088417624109),(829,279256165937225769),(837,486444289657053225),(842,1819522976518586421),(843,212945636320753039272520499204),(847,67627549253702),(850,16980336853),(853,454900949786730532),(859,50583239294981),(866,454900949786730537),(872,55531511914532),(878,138548934582325),(884,74357129229051205573337254),(888,2150098844208105591415719610859524),(894,3726656680788855595061),(898,2150098844208105591415721020260358),(899,1117012568181407864),(901,119989023840511190087385094),(903,8560329705973257527462),(904,17614319690372888063741565640026431525),(905,136904633532470),(906,9445818464106941554893),(908,77380587633869427754893516),(910,1116972980930379896),(912,1153060608935755989),(917,62128782958640),(924,110621214004751793209720892),(930,59926403948580),(935,1139543211775852751),(940,34088081924117),(942,68727060865041),(944,9335083949867857633392),(948,56631157776466),(949,8389378110),(950,51682885672982),(951,68725181653069),(952,6308913214),(953,108313439240333),(954,56631157776406),(955,2150098843603716500108249126813702),(956,67077793439806),(957,14765744341),(958,60477300727830),(959,6308683798),(960,122609238179892),(961,16846127317),(962,1153060608667254997),(963,34088551882774),(964,50583374045204),(965,8744711522236567945300),(966,1153060609405583580),(967,60480052568134),(968,51682885673030),(969,12950091770787864870978),(970,8053489704),(971,68727664713757),(972,16510542034),(973,60479448473622),(974,454910295165779973),(975,8188051511),(976,9335183035111000359074),(977,85769960357916),(978,9445872508951536042172),(979,55529901023268),(980,1153060606586691772),(981,139102516822173),(982,3624304680),(983,7181090856),(984,7584145425),(985,1761478),(987,77380587593335931865440464),(988,139102919516314),(989,1153060607727632589),(990,46733808001044),(991,62129319952446),(992,76473265944715673285705885),(993,563012082607030332),(994,32989040254996),(995,8389361724),(996,136903425425460),(997,16710549556),(998,3691397158),(999,454896551270432809),(1000,45633759518740),(1001,13540387581146570522690),(1002,2271904730338006202848682145497134),(1003,70126147164355522254413862),(1004,13221101638),(1005,68727060865077),(1006,262468981064678267941168398340),(1007,1134987380178059388),(1008,119860794368133),(1009,4612194984565687418948),(1010,76473782453557429774450736),(1011,122602459422802),(1012,32989040255012),(1013,68726255132717),(1014,139102919516317),(1015,626467786025566783427304521860),(1016,34088551882790),(1017,463926291520200745),(1018,122058005921934),(1019,486444291267928132),(1020,76171182117838041390612644),(1021,9224412492627606724791),(1022,9076816018191838306487),(1023,454892702644117542),(1024,8389492828),(1025,3691421734),(1026,9335160511064878760114),(1028,68723033915412),(1029,8855464076159572877366),(1030,68727664943149),(1031,563017031214342189),(1032,4612235519708495314993),(1033,16510574807),(1034,55531511914516),(1035,55531511914578),(1036,1026919676791791668),(1037,36876370046356342671261740),(1038,1026920776303419446),(1039,563017029805252677),(1040,70126147164364328347664516),(1041,121502813560914),(1042,55531042111558),(1043,9261292449083476476045),(1044,1153060609606779085),(1046,9224227824150620029085),(1047,9445872513900076630236),(1048,2150158273491421325836659741351956),(1049,6308741171),(1050,51681207705638),(1051,117661570228358),(1052,14295908445),(1053,8560320698775009263749),(1054,47833453846550),(1055,68727664902197),(1056,55528894308390),(1057,120958896808083),(1058,117661570228391),(1059,7674638263315883761806),(1060,68725651243059),(1061,562996686692458525),(1062,8892267487367984693388),(1063,125908847075461),(1064,115460667580563),(1065,117110270566547),(1066,1026920778786701406),(1067,120960977436829),(1068,62126433837088),(1069,563017031214735452),(1070,963870384003465302),(1071,122060220833975),(1072,1135011022027194523),(1073,113260906021007),(1074,122056327979150),(1075,8389378103),(1076,140754200363239),(1077,14765695045),(1078,120960709157063),(1079,117111881523357),(1080,62129655119889),(1081,14430150852),(1082,74357498236005665353973822),(1083,563017029335351325),(1084,1035926876180766772),(1085,2535581007852476998544656895000622),(1086,562997787881807901),(1087,495452589698629654),(1088,67077793439838),(1089,121509860581523),(1090,1121523316177813670),(1091,1108003719927685318),(1092,454917444139106381),(1093,60480052568102),(1094,68725181480989),(1095,33551491928950896100589612),(1096,990895283725705373),(1097,14647138180723541983236),(1098,68725785616455),(1099,8781695141208258961583),(1100,495452588557656105),(1101,5192923313017946214021553973436437),(1102,17181573215),(1103,8389509214),(1104,140753663410383),(1105,17181630672),(1106,140753663353039),(1107,563017031214735420),(1108,9076870067985173766183),(1109,7583858705),(1110,9445872513900143747260),(1111,1080990368634101844),(1112,56630687973398),(1113,1108013067185963143),(1114,8781690634858913120422),(1115,2474706537106217239401666946678790),(1116,495452589698506793),(1117,122058542801041),(1118,1085497268072390820),(1119,62129655570480),(1120,131951059410985),(1121,990895283188768901),(1122,56631627538470),(1123,16980287698),(1124,17181671519),(1125,9076870068535266418886),(1126,14295908485),(1127,8389509182),(1128,1135007172124975158),(1129,1135033560404377661),(1130,1130533264211607716),(1133,1080990366486618164),(1134,98966516506685),(1135,1153054010657964239),(1136,990909026882601092),(1137,55531914371117),(1138,8117526710835718258758),(1139,563012082606710825),(1140,16040017982),(1141,6308716599),(1142,8412706192894945697949),(1143,382843355748802580),(1144,307041169708493860410606764060),(1145,131399223705648),(1146,508963389520142377),(1147,495452590638030889),(1148,7584178224),(1149,118209647976595),(1150,307042076661112988414421516332),(1151,47832917008403),(1152,45633893752854),(1153,1153060607593251003),(1154,14966276158),(1155,463926291654434857),(1156,62129320009798),(1157,3691388975),(1158,247725470047715335),(1159,55531176370196),(1160,130299712094288),(1161,16912310332),(1162,68727060865084),(1163,8412706206641659805853),(1164,5839028231),(1165,8187682863),(1166,837764099563708551),(1167,307042983687519092713074475052),(1168,307042983687519092713074475057),(1169,623994323909329235074583462020),(1170,277330608654923736974124138512),(1171,2287643990610569142309),(1172,307042983687456031321362907180),(1173,1153043556102455364),(1174,463909248687333417),(1175,247725470584791078),(1176,68725651120160),(1177,68726255427661),(1178,68726255394893),(1179,56631425687559),(1180,56630687973455),(1181,59380540940324),(1182,56631426277455),(1183,59380540940356),(1184,55531578957860),(1185,9445872497403912167588),(1186,307042983687532610109160570929),(1187,876638),(1188,770107),(1189,68727664844845),(1190,56631627014151),(1191,1139532215585505332),(1192,423386199232012295),(1193,9076838520244908998831),(1194,8389091360),(1195,68725315854391),(1196,7584186415),(1197,1769964133459124242),(1198,609136625549358410579149946928),(1199,1026940575633997924),(1200,14429184071),(1201,90716957876292),(1202,135254830145715),(1203,55531042119757),(1204,14610325770565971460142),(1205,2515281261345102890347479655743508),(1206,7382483003),(1207,2535563671855448907461402672087084),(1208,2271899778577775274351287710793772),(1209,15053047628335000698926),(1210,68725651497020),(1211,1819512527466668073),(1212,74357830281905344559374511),(1213,981902380337037398),(1214,122060220809399),(1215,262471701406026817888745537580),(1216,68725584339012),(1217,277331515939669825596911108140),(1218,56631627382820),(1219,626467786025566774630070681732),(1220,125358621474948),(1221,76473745654667421699965096),(1222,9445872508951535780027),(1223,1613894),(1224,14295908422),(1225,9150670547930928742520),(1227,1080983771162443888),(1228,609136625549358428175966994566),(1229,1040453574143000708),(1230,990904630581108881),(1231,1085481871150817420),(1232,8412665660499171803277),(1233,68726255534157),(1234,130307430326404),(1235,56628540227631),(1236,463901001544548359),(1237,56631426162767),(1238,936845489248256133),(1239,9150566960191495512184),(1240,727939573918184966781059522583),(1241,999912377309855878),(1242,68727060881502),(1243,563012083211083824),(1244,1139548160853377244),(1245,16980287684),(1246,9445872513900143747292),(1247,6778691654),(1248,8892375604549394137252),(1249,68723637919792),(1250,8191282214715562000518),(1251,8892375604550803300525),(1253,56631157776469),(1254,1121526065091354820),(1255,55531914567716),(1256,1153060608667197628),(1257,1107986125593895078),(1258,9224480049372071608498),(1259,140753663393997),(1260,549493036112338997),(1261,8389304349),(1262,4026982432),(1263,120960977182860),(1264,14899970129),(1265,1044962114592628775),(1266,51131451678741),(1267,67),(1268,609138438938087858917432672390),(1269,29140413816852),(1270,46732801359901),(1271,46732935602205),(1272,122059818131646),(1273,17181565118),(1274,127008023134406),(1275,9335178530960543547549),(1276,120958896808069),(1277,4026982448),(1278,140752388219025),(1279,135254360342735),(1280,14295908557),(1281,34087612186641),(1282,140754200436967),(1283,8188182583),(1284,140754200355045),(1285,67077793439799),(1286,14295867588),(1287,9187523510829668032647),(1288,136905372795095),(1289,4807505549463016331527576549130372),(1290,3691421718),(1291,68727060881463),(1292,8707908163813707849909),(1293,140752254009551),(1294,77380587629359780276642003),(1295,30240126771220),(1296,14966300727),(1297,140754468577468),(1298,132506051117261),(1299,32988570296337),(1300,454893802491289620),(1301,62129319927895),(1302,14765654223),(1303,279806489213136868885754470420),(1304,122059751006365),(1305,7584202769),(1306,135254830178519),(1307,16106971203),(1308,62129789599785),(1309,8855504633851362640029),(1310,77380144848956864486310063),(1311,1117020816129425449),(1312,11207573545),(1313,9076622340864583630896),(1314,1139543212245614780),(1315,968378385771675814),(1316,126457663250599),(1317,2751758353),(1318,563005483322351657),(1319,139102516822212),(1320,98410317651988),(1321,14765654111),(1322,74961518311344329976946808),(1323,981901280825409620),(1324,112710479200401),(1325,619027450555921858451016532125),(1326,71939646596776409689276550),(1327,1139547059999326328),(1328,262470492037476332793527459884),(1329,71335183677961894102401192),(1330,584377824689863841435209760933),(1331,122602459422805),(1332,454892702778163205),(1334,14899929223),(1335,8191336258459638317198),(1336,36876037950913222093062188),(1337,8389361717),(1339,138551150149807),(1341,2150158270771006118239627001348102),(1342,14832083004),(1343,16980304085),(1344,59928753053766),(1347,71939646596776409890603142),(1351,138003474981060),(1352,17181671631),(1355,1157564204669861942),(1357,851277648030400656),(1358,116561924366501),(1359,9445872508951737245872),(1360,140753663410321),(1361,9445818460806795092077),(1362,623996137076612135549507182747),(1363,463901001544704022),(1364,1712198),(1365,60480052543575),(1366,60480052568151),(1367,47832447107091),(1368,563017029335531597),(1371,215421516141055859897210675204),(1372,1139548160517439645),(1373,1153054010657841309),(1374,62127776063527),(1375,68727664771117),(1376,15503909011),(1377,105011749494832),(1378,7382720599),(1379,262472003526792244406432153644),(1381,131956831281231),(1382,252559716987521837668862312452),(1384,8412679160296561352741),(1385,2028404386586195586886435954900998),(1386,262460819745340580137078677510),(1387,262470492037476332790507159556),(1388,14905446626106859135008),(1389,122060220588179),(1390,454892702778335252),(1391,1153060608667254963),(1392,116010960257179),(1393,262471399174598936929398964252),(1394,8191322755907495968900),(1395,67077793480783),(1397,5839142991),(1402,130307027861709),(1403,15906619597),(1405,68727060881470),(1406,14362984647),(1407,62129320009815),(1408,55528894365737),(1409,9076870068535266394247),(1410,463926292795285545),(1411,55531042127892),(1412,463904850171043881),(1415,56628540211241),(1417,1040435979809603750),(1418,56631157776446),(1419,1062977070778040357),(1420,391858250309730311),(1422,2292182188181463838263381710028846),(1423,423386199232012307),(1425,16510542037),(1426,1108003718585311398),(1427,9335115471767988977758),(1428,2150190453584401461496005454520324),(1430,13355491413),(1431,17614360195765834698019496634926383108),(1432,1761351),(1433,463926292661051433),(1434,62129319690299),(1435,29140279697413),(1437,1139543212245295261),(1438,68726725238869),(1440,62129655357488),(1441,12684083248),(1442,126457663250575),(1443,1035949974515990718),(1444,68723436593188),(1445,62126568210473),(1446,68726255476821),(1447,6912958551),(1450,6778363945),(1451,454917444138770437),(1452,901179),(1453,563017029469773901),(1454,68726724984891),(1455,563012083143811134),(1456,17613609726801645310645872814238875652),(1457,62129655382057),(1458,105010944245801),(1459,68726725271643),(1460,68726724976693),(1461,2292174755704786923710474099212332),(1462,14610330274165867102252),(1463,62126568210477),(1464,68727060545581),(1465,62129789599789),(1467,55530706542662),(1468,2292174755704676234238832587186220),(1470,262474118076930293647676858374),(1471,563017031214809165),(1473,222108462866476),(1474,999912379725963408),(1475,508967237945180222),(1477,8389484597),(1478,454892702174257172),(1479,262474119626695511910847709250),(1481,4058747622506346389541),(1482,14905446623357811671084),(1483,8389492795),(1487,74357498236005667501957255),(1489,26391030702085),(1490,138550612820022),(1491,7181320242),(1492,14462706750639845965830),(1494,29140078370836),(1499,243207025469734916),(1500,62128715710511),(1502,9335083949869669654692),(1503,16912310325),(1504,14610330271413866733609),(1505,119688268305299409180672066),(1506,28412966863737468869582852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693902,get4 s2693902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x167c27884d314b5 0x201e3138b828f6b 0xf2a415c2a10e09 0x254438942ff85fe) (w 0xce447e42ff85fe 0xa4013847a91af 0x2656094880291b3 0x1d424e4c5c908ce)) (q (w 0x1da43a04a5b8ed2 0x29d61a3871894d7 0x168253cc9ef0ded 0x1676141859d0f42) (w 0x1a4a3d0c13302a9 0x1b2a541c71313de 0x2a161cb8a09160e 0x274a53aca750b31))) (q (q (w 0x1fbc4c349d38286 0x22da3f7c00d01fa 0x15c43b689510142 0x1bdc417843303ee) (w 0x9044f38a0908a6 0x12041cb8b070852 0x1a441208a78916f 0x12540a38836930f)) (q (w 0x261a53cc513092e 0xe5c58388b71412 0x10dc21a896a916f 0x1d0c3848a6b130f) (w 0x29ae1cb8b070b0a 0x1c342d282630655 0x16740d182510e9a 0xbfc3b486b30e26)))) (q (q (q (w 0x10a453584530866 0x11f2128c3970176 0xbe4061432b832e 0x2a0c46487688187) (w 0x22dc128878907fa 0x98c44d4251872e 0xb541cb88170d8a 0x226e2d385228b4b)) (q (w 0x15c421985a510a9 0x2156214882f08a6 0x282442a85a50d21 0x215612880990482) (w 0x296c45bc4291191 0x119c15a4a5b8d32 0x17242ce829f0346 0x169435987410e26))) (q (q (w 0x114c219876905fe 0x24c04d83970852 0xbfe0ef88f913ce 0xbfc34980c30d11) (w 0x26442a824114b6 0x2a14061c39704a2 0xbfe12086c084a3 0x1b3c12886cd145e)) (q (w 0x94606186d30d86 0x114c2b884330f3d 0x282436085a5905e 0x26434282410852) (w 0x1b3445b8768905f 0x94404c8685105e 0x119a061c3970186 0x16cc0614251839e))))) (q (q (q (q (w 0x20be50486e28187 0x167242acba3156d 0xb5418b459d8852 0x115c2128780916f) (w 0x22da47cc5b308b2 0x16cc41788f906fa 0x226436c482f8186 0x236c37288790482)) (q (w 0x85406186bf105e 0x56627e81588187 0x2cba27ec1070431 0x254c3e0482f842e) (w 0x261a3e0c56509a6 0x127a44cc585072e 0xaa40a185bd11e6 0x2ae43da84cd09de))) (q (q (w 0x22de2b284610852 0x4fa479c56513a5 0x4fe02d819900ae 0x254e0b4859501ba) (w 0x15542bf88f30b3a 0x98c35d83af116e 0x8543b181df0852 0x1d2423082710d36)) (q (w 0xe5c37686d5160e 0xfdc1d649878186 0x9c444c43ad8116 0x28415e83b687ef) (w 0x1c040fb89510eda 0xe5c1b48481130e 0x1bb410a876307ee 0xb74061875b0e36)))) (q (q (q (w 0x1c6c3ad839707ee 0x23ca15ec0c30dda 0xb7645b828314a2 0x23cc2ce828312a5) (w 0xebc16e85550afe 0x11843b181df0d76 0x10a41cb8b070e92 0x1bb436a82bd0d36)) (q (w 0x3aa16ec0c3042a 0x1c1c2ae8443075a 0x193420a842503ea 0x9821fbc3c5075e) (w 0x98610487fb075a 0x5a447981f513d9 0xebc2cf84f104c2 0xcba130c461078a))) (q (q (w 0x13c4195464d8aca 0x8241db8293059a 0x1aec1fb82610c9a 0xe5c583874908c2) (w 0xad414b80bb0aca 0xaf43b181df05ba 0x30c10a86ed0daa 0x100420386268413)) (q (w 0x5a40be8b830f12 0x8242aa857f11e6 0x1aec38d875b056a 0xaf40ef82dd06d2) (w 0x30c36a82150ec6 0x2d2c5d68b828413 0x10d41db82cf0c4e 0x1c0410487530ed2)))))) (q (q (q (q (q (w 0xe5c1b482bd0f8a 0x1b54376871b0eb6 0x82610a80c30ec6 0x126a130c82f0ea5) (w 0x15c38e8147060e 0x155447987c114f2 0x10a435d8ab90aa2 0x12e451d80ad0aca)) (q (w 0x36406e83c50527 0x26434d842904c6 0x5a42ca813e857b 0x11842aa88f30b3a) (w 0xcae022871c85bb 0x13c427789f900be 0x1aec05682dd0b3e 0xb7621480d901ba))) (q (q (w 0x159415e846104be 0x10a413180d9075a 0xebc1e280990d36 0xe5c17d89c8857b) (w 0x1c0415e826087ef 0x77c38d875b07ee 0x26c10a87630daa 0x30c37682090126)) (q (w 0x36414980dc84c3 0x2bc16e42938852 0x10a41d780d90526 0x1b540bc87488527) (w 0xc42e4852a857b 0x11f427c82e7058a 0x2bf40828107093e 0x110c38384ef02ae)))) (q (q (q (w 0x13d40ef83c5087a 0x1a6c21485650286 0x23cc10586bb0132 0x1d6c38d809b0126) (w 0x1a40e389e88063 0x10cc018406980da 0x13d415e806901de 0xa4414184d30286)) (q (w 0x1aec1e285650526 0x1d8c04c869b0852 0x27ec38040318daa 0x1d8c0ef82610062) (w 0x1bb410486d5042a 0x16d454f40318186 0x71e081876080db 0x1f7210ac56512f1))) (q (q (w 0x60c49442938582 0x676008819c857b 0x2c7216ec4bd10f5 0x12fc0ac43f7897a) (w 0x1a60df806882b3 0xf8a203c2a312d9 0x251c40d42bf857e 0x13d613f884a87c7)) (q (w 0xafa0cec3290339 0xa0c3da42bf928e 0x17bc2bc879e8a57 0x193646b85228b2b) (w 0x1bea061c2470185 0x1b9a3b0c5d30482 0x174c26184c113b2 0x9140618761072e))))) (q (q (q (q (w 0x155411b42458186 0x10f430447618a92 0x1d6c0f582088c13 0x22ec2e24209848a) (w 0x8ec38047b589a6 0x1f7612282090f83 0x1ea4298850d0be1 0x11dc09082eb0716)) (q (w 0x16d42508461117a 0x7ac36a47a989ca 0xed420085ee8ff7 0x24e41e780a1076e) (w 0x1a6c3a982f90916 0x243c3a48b3b0f52 0x1aec3ad8397075e 0x9143b187dd0412))) (q (q (w 0x28c05085948413 0x1d6c1cb83b70eda 0x9143ee820906d2 0x16561cb8830879f) (w 0x23fc119812f0cb5 0xe5c1e784350b2a 0xda43ee829f0eb6 0x1d6c3fd82450412)) (q (w 0x2c40754209848a 0x16561a780dc879f 0x10a414788ed1285 0x1f761c484548f53) (w 0x1fee37180990d21 0x1bb436a826102f1 0x5e606187490186 0x28ec06e88271571)))) (q (q (q (w 0x1ea42da828f0852 0x228240dc1790f53 0x209e2128a5f0c12 0x1164229838b0c11) (w 0x1d62413c0c3104e 0x5e4417c7c1053e 0x77c104881b0d36 0x5e63b180c30daa)) (q (w 0x5e240dc0c3104e 0x5e6061881b0b6a 0x2eda40dc60908a9 0x20c643f848d0066) (w 0x10cc22a837d1471 0x1a6c3b484fb0852 0x1bb401880990ea6 0x209c3b18209072e))) (q (q (w 0x1c1a43dc0c30daa 0x13bc02f881b0712 0x250c2d080dd0242 0x1674147841d02d6) (w 0x1a6a20ec6bb0852 0x77c43d841d105e 0x1b5410488270ec6 0x20c220ec1790186)) (q (w 0x1d4c27d89fb05f2 0x1b540ef82610062 0x24c20e85b50ec6 0x30c10486ed0136) (w 0x98642a876c8063 0x8ba09fc4f1027d 0x48455b822303ea 0x2ec108871b003a))))))) (q (q (q (q (q (q (w 0x1dc1a4805e803b 0x118409f801d08a2 0xa3c06e8179075e 0xa7c13084330852) (w 0x84405d823b0e02 0x16d43b181df0062 0x1074104871b0daa 0x2154458401d8186)) (q (w 0x8ec380801d0ea6 0x1c6c10483970176 0x16d43b186d503be 0xc410880c3083a) (w 0x1b540ef882e803b 0xc420e85b50ec6 0x824061801d0d36 0xc62d88a04803b))) (q (q (w 0x9143ad81eb0039 0x20d44f185ae803b 0x30e1a182ea80bf 0x22f200ec0070039) (w 0x5a209fc46114ca 0x2b4a0bcc5f11206 0x1bc20f5c16704ca 0x446088821f0226)) (q (w 0x826229845f0f01 0x2912122c57d0e31 0x98625084e5027e 0x27220ec38908a1) (w 0x1eaa20cc4190856 0x94415c459d874a 0x199a128cb83056e 0x19c07746f18542)))) (q (q (q (w 0x109452b481b8886 0x6e40b44827882a 0x20be1c0851e8373 0x20ea418c1d91705) (w 0x1a3208ec461023a 0x44242ac4210852 0x9d430a411188ce 0x20c415d487b84ce)) (q (w 0xe041a04831856e 0xfaa1a0c4d105a2 0xfae21a839d0af2 0x2b1418f84d1105d) (w 0x9ac13d861489a3 0x29a416c87a684d7 0xd0c176427b8226 0x20c40b284668f4f))) (q (q (w 0xe045bb425184a2 0x20be1e484350c4e 0x1f9613182b30fc9 0x295a418c1f90435) (w 0x9bc3e248998712 0x132e4a484ca916f 0x22ee50a89b11005 0xdac1c987e105d9)) (q (w 0x15c443a48d78686 0xb1243ac5490aa2 0xb8c19880150032 0xb241e048ed85d2) (w 0x5400786570032 0x21ac18b43c18662 0xbb4547465786fa 0x224c1b089689207))))) (q (q (q (q (w 0x2ea21b0c3d10f36 0x2b432348938b7e 0x24a619a8312921f 0x1e6c1e681b30ee1) (w 0x2824390436186c2 0x23b23cdc0310b66 0x15448149438746 0x10bc06e820f0906)) (q (w 0x77c0e78acc8907 0x28544fd88030146 0x10d41ce83cc9207 0x184430288ba92a7) (w 0xe745e283608c0b 0x4ea1b0c9e7086a 0x1d6410c890b029e 0x1744301809f04e2))) (q (q (w 0x7dc4f385bb0b7e 0x27a0a7c803053e 0x27e4f385bb0ba2 0x149429184d916d9) (w 0x16ee3158bc10702 0x174604f801f0431 0xf3245dc39f163d 0xc7604f831d073e)) (q (w 0x1164266837d16c5 0x20ac15a43cd8b32 0x138429f86f09057 0x11400d44e18436) (w 0x1a6445586650092 0xf0c16683bd074a 0x1334239895c92d3 0x20aa239c9f70906)))) (q (q (q (w 0x3fc331847304c6 0xb240ef88ab175a 0x155c2a986430c52 0x1142241c2cd074a) (w 0x127c1be88ed06f2 0x22cc01e83170972 0xf0c1668565028e 0xa5c40d88ec828f)) (q (w 0x98c3e782b50c8a 0x198c04f847303f6 0x77c45580ff1746 0x51c24186290592) (w 0x15944f3801d1232 0x8fc16685570aa6 0xe941d189690052 0x11ce21083c3077a))) (q (q (w 0xa423981470c95 0xe942ab83c3047e 0x11ce21083bd0746 0xb240ef80ff1485) (w 0x9c42ad864b0c52 0x77c0f186688907 0x51c014848283c7 0x8fc1d183c30aca)) (q (w 0xef42398557074a 0xa433044738842 0x120e4dd88c7074a 0xe8c241823f028d) (w 0x11cc21088c70aae 0x3fc0b18080828f 0x155c2a683c50592 0x231c1d2804b008e)))))) (q (q (q (q (q (w 0x240a0a3c1470496 0x7dc3e28219003e 0xd9a239ca150142 0x23fc45d85eb0356) (w 0x1ddc1cf80a1155e 0x1f140c281f71452 0x28c48641858362 0x293a0c2c1f7030a)) (q (w 0x6419882c9058a 0x1a941c58015001e 0x16d421084591522 0x2b5a0a3c1470907) (w 0xb441b08aeb1632 0x87c2a281fb0042 0x279c08687cf0d8a 0x17ae43586c486c3))) (q (q (w 0x53a3bbc36712e5 0x7dc3e28219003e 0x23c04a85c89057 0x51e3cd81469207) (w 0x127a486c1df1601 0x11401e86710bb2 0x554093890f1233 0x27e40ef856501b2)) (q (w 0x24343928461121f 0x8fc363868d04c6 0x74396827110aa 0x1f3c2cd87fe92bb) (w 0x206c07886708b37 0x11f24b4c82710aa 0xf3432385970052 0x4143b089190416)))) (q (q (q (w 0xa0c0ab814311e6 0x1c9423086ad121e 0x8fc36381df0b36 0x8da0a1c01d0aca) (w 0x55432381270416 0x3c43388049008a 0xaec4b481430d1a 0x1b1c0ef82b5052e)) (q (w 0x1594396895d047e 0x50e00e81470dbe 0x36430580b114ad 0x215434683cd8862) (w 0x16d400e826304e2 0x11dc2128a9c8b37 0x11842508261117a 0x166c1b0878b0e4a))) (q (q (w 0x50c28b823f0d8e 0x1ca42408585044a 0x50e00e81470dbe 0x28cc26885f501e5) (w 0x20bc23382510a06 0x94621b827113ce 0xd8639687290e4a 0x167c26689590c09)) (q (w 0x132c1b084a510ea 0x200c09387290d8e 0x2154137826504c6 0x2854051882b04e2) (w 0x1cb4240829f11fe 0x2e8c0a74361803a 0x1cb41b081df030a 0x20ac132872913ce))))) (q (q (q (q (w 0xa7c47f8a150146 0x20ac2cd801d0902 0xa7c50a88ff0146 0x1b7c24081430de6) (w 0x9aa0a1c01d028e 0x2a4452b414f9206 0x98c1388a2310aa 0x9ae0fb87ce830b)) (q (w 0x139409fc4a1027d 0x13461ca83bc86c3 0x26f42f2857d11d9 0x17962be89968b37) (w 0x11be08782d908dd 0x17040f38a3d02d1 0x12bc27285510afe 0x1e1427583c083cf))) (q (q (w 0x79c2cd44eb8d4a 0x17062f287188b37 0x14440a28307093d 0x262c2a88a188a23) (w 0x12b427289bd0f4a 0x13ac1c38a1a8bcb 0x287446344eb8842 0xcc416446a58842)) (q (w 0xb44471891e8e33 0x4343f987cf1276 0x1514458476188ba 0x5e61468178905f) (w 0x1d82146cb190b91 0x2ab42a2839d0a0a 0x7a403047618ed2 0x21ec56c406182d6)))) (q (q (q (w 0x243e0e582b89207 0x24ea481c903053a 0xa8448749199726 0x7a60f48168921f) (w 0x1da245dc8bb013d 0x1b344aec8810a7a 0x245c4d080dc92d3 0x10bc51d89f6922f)) (q (w 0x186032806092e7 0x25e613a81d30575 0x14262d481b30a11 0x11f423f8461096d) (w 0x55c16684cd020a 0x11fe0f083170a4a 0xbe42a081a707a1 0x31c3e241a78ed2))) (q (q (w 0x25413d43d18196 0x17462e887c484f7 0x9bc2d781af0c09 0x25244158803053e) (w 0x8e4375482b928e 0x28426342398dfe 0xa7414c8b7c898f 0xc524c3c7870462)) (q (w 0x7dc2e8498b85f2 0x244648884768ba3 0x26861a3834308ed 0xe1417081dd166d) (w 0x186c31586350c46 0xb861898315066a 0xb8219ac437086a 0x1da42a0839d1356)))))))) (q (q (q (q (q (q (q (w 0xbe400e86eb066a 0x1b4c48486ca85c3 0x248433c891e866b 0xb4456584350b4e) (w 0x1fcc55687611276 0xb463758747021a 0x28e4311c43313c1 0xb4427d895d0c6b)) (q (w 0xcd4210858513ce 0x181a168c48305f2 0xbe419a8747160a 0x58457f83da8c0f) (w 0x120c17c83350c0e 0xce430d42d185a2 0x76430188bf0a46 0xa8414f8ad50272))) (q (q (w 0x14ec01987790536 0x2aac43f848d158a 0x1b3c369836909f6 0xc5219ac2f90d86) (w 0x80c17c846305c2 0x58437f823b13ce 0x34407942e1866a 0x103415d807d0106)) (q (w 0x18ec0c5818d014a 0x187447e85e30bea 0x28e419c8133063e 0x28cc43f848d158a) (w 0x77c1b484fb117e 0x80c4f3816105c2 0x742c282f9066a 0x20e24182d108c6)))) (q (q (q (w 0x2963a8890d0e81 0x27ec131861f0b3d 0x1be44dd85530ab6 0x294372823b077a) (w 0x1b343a881df0842 0x19da052c4830106 0xba445588e1008a 0x1acc21089bb059a)) (q (w 0x29424180830ea2 0x29601d82368107 0x151a068caff0dfd 0x2ab458a85a3078e) (w 0x2404458413388ba 0x6341148132831b 0x262a099c29f118a 0x131c4d4418d8a3a))) (q (q (w 0xa640ea86110b92 0x14ec1e484868453 0xa7c3be85ab0b5e 0x4cc241874709f6) (w 0x34611f80d08267 0x120c068823f0ded 0x183a068c0830266 0x145c0e384210b36)) (q (w 0xb4c2e441338b6a 0xdf42338ac7061e 0x10cc1e3845100e6 0x269c50a82f9162a) (w 0xa7c47f84ed03ee 0x23fc12781eb04de 0x1ce14f81f709da 0x114456a837d16e5))))) (q (q (q (q (w 0x21fc24684330066 0x1bfc37d84fb12ba 0x8fc17c82a10536 0x21ac18741c7829a) (w 0x2c54219845106fa 0x1cc0e3842105f2 0x118c21089e7029a 0x1ce04180d10266)) (q (w 0x76430d84d9117d 0xcc09c8ad50c06 0xbe41b4887f091a 0xa8414d84fb158a) (w 0x7bc12186ea8273 0x130409c41c7853e 0x8e40f784fb1556 0x1cc4f3814d038e))) (q (q (w 0x1ce04180d10266 0x22fa068c1f903d5 0x4e60ec826f090a 0x5940e7864d12b1) (w 0xcc12884ca82cb 0x200c50a829f04de 0x8fc37c41c788e6 0x20c0a681c7039f)) (q (w 0x120c3a8874d0e1a 0x1b920e3c0730e82 0x20c0e381eb8486 0x140c0b241c780e6) (w 0x9bc4158605086a 0x11cc01980a104ca 0xda40e78803142a 0x1c340a6801d0b0a)))) (q (q (q (w 0x4cc3a884630e9a 0x7ac0398083038e 0x4f2039c0730106 0x211424b4083887a) (w 0x258c1114133892a 0xf0c266855b059a 0x1ca0b2c59f077a 0xdcc22841cf8286)) (q (w 0xb944cc83c111ae 0xe8c2ab854d0012 0x7ae2b484b9077a 0x1144219805f0795) (w 0x7ac1768343053e 0xe544dd823b00e6 0x12e40e78421077a 0x39a02fc5690906))) (q (q (w 0xad45708069052e 0x98c143828f0be2 0x1a9c37b81df02ca 0x120c02f86ff0d82) (w 0x153411d8073078a 0x10841de85570aa6 0x154c4b9405f839e 0x59612181ce80d3)) (q (w 0x1f404f405f80be 0x8e623a822283d7 0x14442f842518b3e 0x27ec35342d1858a) (w 0x1a8435c81df0476 0x183c128826305a2 0xe941d182e911da 0x26ec2a685530ab6)))))) (q (q (q (q (q (w 0x73c2108461077a 0x17e0b2807300be 0x1f02039c4eb0e41 0xa7c3604165853e) (w 0x9463cd81c6839f 0x19fc02488b311c1 0x1aec3d4869b01e2 0x10841de85570a9a)) (q (w 0x12e40e381650572 0x1cc2da876303be 0x51c02f82510daa 0x99410c4073838e) (w 0x2b3430181130c1a 0x8bc05185d70276 0x51e0fb87f111fe 0xf4a0b2c10d139d))) (q (q (w 0x20fc37341c78742 0x1d7c26184bd0476 0x27cc32a80ee85a3 0x1e642da8aa10ab6) (w 0x80c21982970ace 0xb443d789470b56 0x80e37d84bf0986 0xb4626084bf0911)) (q (w 0xed2170c50b1195 0x80c39b43358fa2 0xf0614f8b4a8407 0x1f2c13c85b70dd6) (w 0x92434386ef0d7e 0x4a45b043d3848e 0xf4c36e8b4a87b7 0x2f0c201809e881b)))) (q (q (q (w 0x11ce4f385c30c56 0x1d9223ac5b70d31 0x27943e344858b6e 0x103423a84850436) (w 0x10361e981f70dba 0x1b2c10c8461162d 0x15cc41f88a7099a 0x16dc3698a170d9a)) (q (w 0x15b4124840d0dae 0x10361e981f70dba 0x11d621e841308a1 0x103220ec4430839) (w 0x27c4228440d853e 0x1dec47644898886 0x2d9436044c18912 0x136626083c28997))) (q (q (w 0x1362275c4f50d11 0x1b7427586f314fa 0x1c0c37f88e70dee 0x16dc37f84cb0d82) (w 0x1b741208249081a 0xcf426f440d87a6 0xd6c2a083ca867b 0x4d444544cb9356)) (q (w 0x12540218148826b 0xb5c1db44d9892e 0x13ae20a845285af 0xaaa25ac0f10969) (w 0x40c2ae41c5838a 0x74370451d8202 0x74323459b8dbe 0xb5449f45a380be))))) (q (q (q (q (w 0x25ec00e8a568bc7 0xdac00a830c8beb 0x181e21f89fc8c0b 0x2b1a307c43b09d5) (w 0x13f230ec27704d2 0x24141eb44fd84fa 0x187e2a485530ae2 0x114c1f9842304b5)) (q (w 0x18ee2ad8a0087e7 0x114218ec8bb0639 0x1daa32ac3fd1552 0x30457146798866) (w 0x2b1c21a843704a6 0x2812060c0070ed6 0x2434314470d8b6e 0x1bca3b0c64b0492))) (q (q (w 0x11fa3cdc6f5003a 0x10f4275447f8706 0xd9c32984e289d7 0x1f06251847a8f5f) (w 0x14523e8c9a30bc1 0x2c1a28ac3210686 0x166a0b2c1650a82 0xbb23f9c6e100be)) (q (w 0x19841a788b30946 0x108c4fc83c301ba 0x155c2a6826311ba 0x217c323482b874a) (w 0x16bc29d8433139e 0xb2c24b84f911d2 0x3fc2b28237052e 0x105c19848458202)))) (q (q (q (w 0x40c07f88b490d7 0x1ac425187f890ff 0x3f40b6858511ce 0x23a23fcc6b90206) (w 0x1962445c573053e 0x3400b88b58482 0x222c24b48bb8026 0x158408180ff0d66)) (q (w 0x4c412486a09117 0x22ec44588cb9006 0x3400b82470cc2 0x14bc314488b8026) (w 0x5c50b864b0962 0x18a2258c013001a 0x1acc25384ab0ff2 0x4c00680170962))) (q (q (w 0x12c412386a28963 0x197a258c8bb1116 0x1d84330488b9612 0x5c009800d048e) (w 0x16cc504888a8ec3 0x198414f87610d62 0x92431488bb048e 0x1d8600b8013001a)) (q (w 0x18a43b080311115 0x1af412386610492 0x5c45d829f0962 0x22ea258c013001a) (w 0x4c12386611196 0x1fa23b0c017001a 0x142c41b488b84e6 0x157c253849b092e))))))) (q (q (q (q (q (q (w 0x40c07f87610d66 0x129e00986bb0962 0x18a23b0c2490d75 0x22ec14f87611612) (w 0x3400982470cc2 0x2a23b0c6bb002e 0x2a608180ff0026 0x80625182011109)) (q (w 0x1af400e864704a2 0x157c05486290ff2 0x198425387610d66 0x1aec25886af048e) (w 0x5c0b8810301fe 0x22f2054c013001a 0x14ec237425189ca 0x23a44b6807d07b6))) (q (q (w 0x200c50a81b10bae 0x211432c81f7053e 0x4c0068017021a 0x125c27c86b50d52) (w 0x129e07f81030ac6 0x14741d089bf0d59 0x126c178829f10ea 0x12c608180ff0ac6)) (q (w 0x1a8c258823b0cb1 0x9443228629094e 0x125c24d817104ba 0x40c2d1864f0ac6) (w 0x3400b80fd01fe 0xe8428e44a78026 0x222404288f08963 0x1ab44f682d5102e)))) (q (q (q (w 0x14f412186610962 0x23a41f3853f0a76 0x196414f85af10ea 0x94432284a7047e) (w 0x1aa40b880fd04ba 0x125c27c849b0d6a 0x1af42d1864f0ac6 0x40c0098017001a)) (q (w 0xe3451844a781fe 0x1aee14f86588a3b 0x5c3b0c297046e 0x158c009800d0202) (w 0x109c43547f981fe 0x13e43fc88ce908b 0x3fc0818563092e 0x2023fcc6b3094e))) (q (q (w 0x20608180ff0026 0x3b405c842308a1 0x2a1c24c832906ee 0x1dac27c843314ba) (w 0x5dc08180ff119e 0x1ab205cc0170026 0xaac14f80b9000e 0x1abc04085650cb2)) (q (w 0x5dc0b884a70ff2 0x5c009800d0d66 0x115c1c486628103 0x18a435c85b908fe) (w 0x3400b84a50942 0x23743e340b98026 0x2e417683be82e3 0x2e6190800d0a9a))))) (q (q (q (q (w 0x108c3e382790035 0x127c1b5845107fa 0x3fc3b584330172 0x1c32385690206) (w 0x3400b85a30d7a 0x88c351401b8026 0x3f4080826304e6 0xe741f083ca8173)) (q (w 0x129e19d865c8653 0x191435c87eb16f1 0x25dc35084a50952 0x189c009800d002e) (w 0x1962254c6b50d52 0x6c14b829f1626 0x20435980ff0202 0x6e009800d002e))) (q (q (w 0xcfc25481fd0181 0x10d415b890b0306 0xa7c4fd858f086e 0x19642b987c70f3e) (w 0x6c41b849f0aca 0x1abc2d186bd0172 0x1ad4354810301fe 0x5c009800d0d66)) (q (w 0xcfc571401b8102 0x191c30f84b08183 0x1d840098017001a 0x3400b80ff0202) (w 0x4043b044a98026 0x6c359856301fe 0x12c600b8013001a 0x30c412847d0d61)))) (q (q (q (w 0x109457b845106fa 0x1af42208a350662 0x158c08180fd001a 0x19761d7830305e2) (w 0x11f42dc80c302f5 0x40c07e800d0942 0x1e4e3c9843882f7 0x2bdc0bd8645169a)) (q (w 0x28d41ca83311562 0x1aa400980170f32 0xebc18185630d6a 0x10cc2c283c5001a) (w 0x15cc467876b06ca 0x21fc25485690cba 0x20400d86b30ac6 0x1d84467401b8962))) (q (q (w 0x12a614f877c82f7 0x6c04084910f65 0x5ec35e44918026 0x123c24886af0b46) (w 0x404040801b09f2 0x4c006801701fe 0xff42c9401b8d66 0x13fc35e40818786)) (q (w 0x3400b80130b46 0x13344c7847c82f7 0x40c07e86b102f6 0x168c35e80b905f2) (w 0x3400b80a90036 0xff4228417b8026 0x1af41be80b90b22 0x3400b80130b46)))))) (q (q (q (q (q (w 0x13744bf448f8866 0x16442c7848f0652 0x1ad435484cb0ae6 0x11744d180b905f2) (w 0x1af455688c5035e 0x3400b80130b46 0x6c17c817b062a 0x11a4040417b8152)) (q (w 0x29f41de4081859a 0x3432383a10172 0x1af205cc013002e 0x191c1d080b9118e) (w 0x193c0098017001a 0x2e6009800d002e 0xca61ea82f102bd 0x6c32c848f8882))) (q (q (w 0x18a400680170026 0x2a40bd864f0486 0x5c009800d0d46 0x11f2248c6a30476) (w 0x139423e44b189de 0x1fbc25b810301fa 0x14143c940fd8206 0x1dac20283ff0207)) (q (w 0x1af413987c7119e 0x1ad435482eb01fa 0x8441d784810ad2 0x3fc2b38237052e) (w 0x6c59986b10202 0x193c11f86290172 0x132e00b8013001a 0xe3c03c80df01a9)))) (q (q (q (w 0x77c331864b00aa 0xad434181c903ba 0x161413984f5052a 0x3400b817702da) (w 0x5b614b82110026 0x1a0c03c80df01ad 0x7240ee80990cc6 0x3400b82b511de)) (q (w 0x1a0a0bbc2970026 0x5dc131827101ba 0xb341a1834f0696 0x132c0b686bd01fa) (w 0x8fc3148b330d62 0x3fc0808567046e 0x193c00d84810ad2 0xebc009800d002e))) (q (q (w 0x196207ec2110172 0x4c00680fd0a5e 0x34314801b002e 0x1a5a07fc0170026) (w 0x4060fb80930136 0x17820b6c5b50861 0x15e4243817786be 0x1de427d87bf0a76)) (q (w 0x1ae435a86a9053e 0x9bc35e868302da 0x98c139827104ca 0x7dc4d383330f8a) (w 0x5c009800d0cb2 0x172409b880282db 0xa5635a86a908ce 0x45409b894d0461))))) (q (q (q (q (w 0x1aa430885fb0b86 0x4dc080438f8d6a 0xe3c14c84cb8fe2 0x3fc0a686a902fe) (w 0x24c04d82950fd2 0x6c0fb89a702da 0x124407e86590172 0x4c00680a902f6)) (q (w 0x26c14a89fb002e 0x7dc4d3816d0126 0x124407e86590172 0x5c054801b02f6) (w 0x1f1207fc013001a 0xa7c05c86a90996 0x5ec24880fd0cb2 0x3400b80a90036))) (q (q (w 0x1fb4198401b8026 0x10fc43683d48153 0x1c2a054c4290152 0x2a434140b98126) (w 0x6c13986bd04e2 0x5ec32780ff0922 0x36009800d002e 0x3a2009c39b0769)) (q (w 0x5e1ea89b306ee 0xf0a00dc36b0619 0x157c10040a98846 0x3fe1a2845281fb) (w 0x185a0b6c41308a5 0x20444fd417b8846 0x1eca100c573053e 0xcc60068295858e)))) (q (q (q (w 0x56a1c7c5670d75 0x124600682c9058e 0x12442b187bf0cbd 0xb1c1ea44918866) (w 0x56a248c491001a 0xb241638491071e 0x704289415b801a 0x191a0e0c49b092a)) (q (w 0xb141df438f877e 0x126e00684918592 0x25ec00e8a170c91 0xcb4193832302b6) (w 0x174c31444cb801a 0x168e0cb88908b27 0x22d22e1c19f08fa 0x239c2c944cb8996))) (q (q (w 0x25ec00e86490c86 0xcb4191832702b6 0x164e1238661001a 0x164c4af84a30511) (w 0xb2c28b84cb0cbe 0x56c4bd801d058a 0x341968323064e 0x63e0c781948997)) (q (w 0x656265849b0c8d 0xf2a265c4fb1555 0x191a2c9c39d16ce 0x56c4bd80070922) (w 0x341968323064e 0x6720cac1950e3a 0x140444f419d8886 0x2ee430a44918e56))))))))) (q (q (q (q (q (q (q (q (w 0xa042c745d39706 0x193a2fdc36705ba 0x193a314c049008a 0x1ef2321c0470096) (w 0x1f3a323c9ed0132 0x1a94390465d9092 0x1a0e18182e08cc7 0xefa352c1df1385)) (q (w 0x23b2017c3a1005e 0x266c1ec83ed06e6 0xf521b9c5630742 0x221a1bac37506f2) (w 0x275a354c5630606 0x60c15d46b3883e 0x1184387418b8316 0x1ae61d283be8d6b))) (q (q (w 0x1aee06b886101b9 0x14b2385c279144d 0x14b61db83b5059a 0xef2387c4610f81) (w 0x9e44ee47618836 0x1f0636e82b48efb 0x1b923f5c2e31419 0x21a3f7ca09142e)) (q (w 0x115c22983870826 0x1fbc37586b30f02 0x108410488f88fdf 0xe2c3c042098b66) (w 0x5c23fcc45308b2 0x21c3778811882e 0xff41c58387129e 0x1f2a3fcc7f9104b)))) (q (q (q (w 0x1bbc424c43310ce 0x1fe63fc88f908ae 0x21862b9885b0dc5 0x82437787ef0f95) (w 0x21ae26788008fdf 0x82437787ef10c1 0x1baa3f7c7f90dd6 0x21a430c7f910c2)) (q (w 0x1b6243ac38d0712 0x28243728241142e 0x166a43fc4ad0dd6 0x21fc104c6ef0412) (w 0x115c00d83d4910b 0x282a443c43f060a 0x21c27785990ae2 0xf522ccc6ef129e))) (q (q (w 0x10fc227888986d6 0x183c44385989123 0x1bac43f86ef110a 0x1b9412086d9095a) (w 0x2bec37545999412 0xa7c50486e50ff2 0x158410482410db2 0x1bba104c5990ade)) (q (w 0x16dc37585b3142e 0x17b407945998412 0x16643e545ed8c1a 0x21fe510899a8b33) (w 0x16417385c30d75 0x204c043842710fe 0xc0c23086ef0d46 0x9242af8a0f1332))))) (q (q (q (q (w 0x1f2c251824108c2 0x16cc2cc86e507a6 0x21bc175487f8412 0xa244598999106e) (w 0x1184124855f0b6e 0x1b941e984a30482 0x21fc10485b30b32 0x10c0b580fc90df)) (q (w 0x128c1a6883714c6 0x2732021c32108c2 0xc840e080431426 0x157c10485b710de) (w 0x1b9423084a30492 0x118446c887f0b32 0x10e2cc86e50946 0x98c4fc83fd1001))) (q (q (w 0xf4c3778915099e 0x1c3443486eb0b66 0x1fe207ec0430dc6 0xf4e37582098b6e) (w 0x1f2c47b820911b5 0x10c37185690f2a 0x3f607e82098dca 0x166637080730b35)) (q (w 0x15ac41bc5530f31 0x183c043882901fa 0x16cc12485991122 0x1b922b5c6ef0086) (w 0xf541788303120e 0xdac3d94599887e 0x253c2cc859a9053 0x1b643ca856b0842)))) (q (q (q (w 0x1b8c2b486ef0482 0x784438456b8086 0x1b8c26780490cd6 0x1b7a2ccc56b0086) (w 0x1b842b081c70bc6 0x133c4848aff05e2 0x1b942b580430dc6 0x166435f80fd0956)) (q (w 0x21a62198880838f 0x12ac3728573038e 0x15ac07e85990d7e 0x10c43040fd87a6) (w 0x166a0e3c44b07fa 0xf140e386ef0842 0x71c22086e0838f 0x9a413b896e838f))) (q (q (w 0x77c4db89150a02 0x12ae4eb808687a7 0x16cc2cd860f087e 0x15ae0e388490dde) (w 0x15ac3c289a50785 0x16cc0e380fd0086 0x198a0e3c8490dde 0x2124377856b8b66)) (q (w 0x11042cd41c7838e 0x71e42486ef038e 0x2184377459988a6 0x198e2cc83fd0086) (w 0x12cc33083a90d51 0x158412483050ade 0x1664331894f0b36 0x3f60e380fd0086)))))) (q (q (q (q (q (w 0x71c22983fd0fdd 0xef207ec7f901fa 0x20041e986df1056 0x82426786e70db6) (w 0x1bbc4db8503122a 0x77c02186e30b66 0x16dc37585690f2a 0xff42c641c781fa)) (q (w 0x1bbc2b984cf038e 0x10c37185b70dd6 0x1efa021c0fd0b66 0x253c25540fd853e) (w 0x21a0e3c60f114a 0x114a104c3870716 0x29f422a43d38882 0x97e1d6825e8957))) (q (q (w 0x2a92259c1fd07b5 0xdcc1df43ad875a 0x1a0a1b9c3a1077a 0x139c0a9456f8ac6) (w 0xdca2cdc8ed0b33 0x159c1ee46638016 0xc5424c887887bb 0xdac027816302ba)) (q (w 0xdf443a808706de 0xd1420980110016 0x1c36f83a5077a 0x1fca008c0430dda) (w 0x8c20aec94f1052 0x58e2a2839b07b6 0x1c37085630f31 0x21c20983ef0dbe)))) (q (q (q (w 0x11fc37143ef868a 0x55c455852508d2 0x1bac2b486bf03c2 0x7440ed87d083c3) (w 0x149429d85750aee 0xc9a0e8c4cf10b6 0x1c36f8011023a 0x12540a085630dc2)) (q (w 0x1b8c23084a50932 0x1a8c37386db03a2 0xdac1b7835706fa 0x19ac0f083890cd6) (w 0xff41be83ef0712 0x460ae86ef0dd6 0x1bbc1fe88110411 0x2042008c01102ba))) (q (q (w 0x4760ae86ef07fa 0x21d433588db1465 0x4441286eb023a 0x47602186ec8023) (w 0x158451a40118022 0x57627d8b868283 0x10c37681c70fe5 0x24dc4d441c78dde)) (q (w 0x1114223808683a3 0xd520f0c3d503b7 0x12842b7405980b2 0x11a628485ac87df) (w 0x145c2c28589038d 0x115c0088452838f 0x142618489f48023 0x26422b7c3fd02e1))))) (q (q (q (q (w 0x10ac0f0c1e105e2 0xe840f0442b8742 0x78421688dc83c3 0x10ac37783fd0f8e) (w 0x106c4ef41e18c2e 0x1dcc054805c8857 0xb41a782ea80bb 0x1a0e12486d68b13)) (q (w 0x6e612a81910371 0x956406853f09f9 0x11a416181b303e5 0x15cc21a8ac50ed6) (w 0xbc40b7823683e7 0x5be1eb83d50ab6 0x192a161c2790d19 0xc245cf4195832a))) (q (q (w 0xe9c40244698aca 0x3c17384b089fb 0xb9c23e44b18242 0x74364464b8242) (w 0x47c5de46a98d8e 0x1e5647684768f0b 0x1d9434c887d0e75 0x1c37047d18e5a)) (q (w 0x1cf23f7c6df0dda 0x1fda3fcc72f003a 0xf843ea47f785aa 0x16ac0d4851b06ca) (w 0x161448982b50b5a 0x1f1c2b9883f067e 0x107c04e451b84e6 0x77438548058826)))) (q (q (q (w 0x209629f87cc9023 0xc5a415c5b71411 0x1f4a19bc3370676 0x1f1c2c78739067e) (w 0x15cc2c883e10ae6 0x1ce6467876b06ca 0x253c3e9c3030f65 0xe043c9484988a2)) (q (w 0x1f8640987e090b7 0x1a8c220899b1092 0xb7419b88009093 0x140c10082690c3a) (w 0x15cc3cf8365086a 0x108c32b8450866f 0x1b9c19b873911ba 0xa7c2b487ef0db6))) (q (q (w 0x1b642b9879f0866 0xcde3f986ef0dc2 0x9dc15a81830b1d 0x200419c8a808caf) (w 0xd7418a4339894e 0x227c1e5839d0bc2 0x107c38344a7958e 0x9e415a48618826)) (q (w 0x1084413486f853e 0x5062228140904f 0x79a170c4a105c1 0x12f43d741e7801a) (w 0x1dde25f8776888b 0xb5a28ac34d0a29 0x279c08042d78136 0x58e16081628203))))))) (q (q (q (q (q (q (w 0x1bd2160c14d08fd 0x65c06e447f93f6 0x1aea0cbc6210d76 0x1aea310c353033e) (w 0x6dc26c47af8ee6 0x1152438c535092e 0xdea43fc417087a 0x3c0ca4885870e)) (q (w 0x224605880ad110f 0x22d65d38b8f0a8d 0x1184113811b1041 0x17ec20788009043) (w 0x18e418f857305ba 0xa04571440f8c26 0x1642140c80109fe 0x257a2fdc57507c2))) (q (q (w 0x37231cc38b070e 0x54245dc429051e 0x105c22948cb925e 0x23662da89d091af) (w 0x2a4422883870b71 0x46c061887091d3 0x22f423085630242 0x2842061c4a102a6)) (q (w 0x3c4501411b895a 0x23be173815290e3 0x3fe22080ff1145 0x23de00e805f0e4d) (w 0x23e61c4843f08a1 0x10a4548808308a5 0x1cd447b87530b66 0x23dc3a985b308be)))) (q (q (q (w 0x116439a801d0e4e 0x23dc3a984290b66 0x10a41e940838e6a 0x241622080829203) (w 0x1fb422888290279 0x4f2484c0830852 0x20c484843f0876 0x6e536801a9213)) (q (w 0x24140418a310f66 0xd7c44a40839212 0x31406387c6912b 0xd741ad889e920b) (w 0x1b5c02f86c686b7 0x6ac0d9848c9213 0x244e0038766921b 0x5b248fc2470085))) (q (q (w 0x27343a5416d887a 0x1d9407e87550f9e 0x45c1a3838b0686 0x7dc2298a910866) (w 0xfcc005804e9243 0xe244f9819d01d2 0x11241a2811706e2 0x904381816d1242)) (q (w 0x1bbc36e86830492 0xd1422b400b848e 0x2c043a5437188a6 0xa7c15f83ca87e7) (w 0x10f422181170666 0x10cc4a880a10b9a 0xe5c48f82d70e3e 0x2a215fc4330eda))))) (q (q (q (q (w 0x107c13186dd0b2a 0x7dc3e786828893 0x103400584588b2b 0x16543a582e30152) (w 0x107c12386ef0892 0x110c08b82bf0e62 0x2c243aa400b887a 0x16543a58a09057f)) (q (w 0xa7c34186dd081a 0xafa224c2470dde 0x45c1b5836f092a 0x15342ab83a30ada) (w 0xef422884530686 0x1bbc22484230152 0xa7c0058683048e 0xc2c4cc44498e62))) (q (q (w 0x128c1d688b301d2 0x1a7415f855f08c2 0x8941e2814d0132 0x196a15fc6ef075e) (w 0xe5c4e58939086a 0x273457a82888617 0xedc3c482cd07fa 0x1d54230882b0946)) (q (w 0x1d7c05082bf0616 0x1d2c341839705f6 0x1bbc14f800b142a 0x119c2ca400b848e) (w 0xedc04985c9132a 0xbec16b800b05aa 0x1d7c1cb82470dde 0x2e22486830e3e)))) (q (q (q (w 0x45a15fc41f08b1 0x50407f88a306d6 0x2c38142d78f66 0x90438142fb8482) (w 0xbee17d873e8617 0x11dc1f942d785ae 0x155c57b83430ada 0x77c0a0862d022e)) (q (w 0xb5c2268683090a 0xbee48f82fb1052 0x18ba005c00b0e7d 0x95c04482ef0b06) (w 0x15452c80dd06aa 0x1f043aa8621009e 0x45c219844b01fa 0x19241d489ff07ae))) (q (q (w 0x1a0c0ef85b7029a 0x89410882fb075e 0x204c16b8485053e 0xc0c3aa404f8ac2) (w 0x5c51888911612 0xf40278049081a 0x16dc34187b30882 0x2c16b829f05f6)) (q (w 0x2a027c91f0616 0x103438184230c2e 0xb5c02787310482 0x10d421b85ee8017) (w 0x2c420b83fa809f 0x95e005891281fb 0x266419080091245 0x8a20e0c4610382)))))) (q (q (q (q (q (w 0x53c0d84229934e 0x1243ef414f8fd2 0x184155881a85af 0x173c3f58117016a) (w 0xb5c24e8475074a 0x21c2155c23b0722 0x2e9412186d7053e 0xbee16688aa85df)) (q (w 0xbbc34e830b8152 0x47c11142ef8eca 0x110c2dc845686d7 0x173c05b88ed0712) (w 0xb5c24e83a50d72 0x2de12382ef0d02 0xaac177c42307e9 0xdac02e42ab85ae))) (q (q (w 0xa406e89170ab6 0x1a740548423077a 0x77415a887104c6 0x2e9414f82ab0d02) (w 0x17605b82430dae 0x2de1d184130779 0x1d2c3b284e70c95 0xc544df86810706)) (q (w 0x28d42ab81170092 0x158c4cd830307ae 0xf54178815f0eaa 0x1b5c12b873f0d7a) (w 0x45e02e87310486 0x1d9416b83830d01 0x1d2c2f784a100f6 0xc544df831306ba)))) (q (q (q (w 0x11843a5415f8ebe 0x13e40af89bf092e 0x57e12b873f0ac6 0xbc424f855707b1) (w 0x13e43aa856302be 0x15e401981270262 0x16b43bf88350b5e 0x95c39f81170866)) (q (w 0x17439882430dae 0xa4a02ecba5053e 0xb541dc8b07067e 0xc520afc5e3022f) (w 0x1e7c53d42939252 0x14f417c83390a0a 0x21a155c39f073a 0x20321b5c813060a))) (q (q (w 0x1ecc3f943d98ae6 0xfce37780430dda 0x78436f43f5965a 0x10c37687f307ea) (w 0x1c4423643f58dde 0xad429d85750366 0x26dc1ae8b5d114e 0x133c5b1893503be)) (q (w 0xbc4520849886bb 0x78437085930972 0x24d42f0896f0dbe 0x26dc5b1865109f2) (w 0xf645cb8ae710d6 0x1b6c37385690ae6 0x133c28b814d08c6 0x4740ef83f50dca))))) (q (q (q (q (w 0x133c48c89b6823b 0x2cf405486de87b3 0x2d8c1ec893502b2 0xb3446e826904ee) (w 0x1b6c373893f06ba 0x4761fa811d099e 0x56626d84050b19 0xf0a1aec83d045d)) (q (w 0x7b40f442e585ca 0x7b608e86ea83d3 0x194c18f84df1679 0xfd6029884c87b3) (w 0x7b637181c703d9 0x1bac16088490cd5 0x98402186ed0fe6 0x1fcc3e9894f03da))) (q (q (w 0x5342b280430dda 0x139c477899a83db 0x1f4c04386a30882 0x42130c5651026) (w 0x10c13084410b72 0x22cc330426183da 0x1a1c21185d5109e 0x11421fdc6df08c2)) (q (w 0x1f1c33583fd0722 0x12841fd82791022 0x1bbc2b280110b72 0x1e021fdc04303da) (w 0x1c36f83fb0fd6 0x98437080430dda 0x2a4408868684c3 0xfee02480290cd6)))) (q (q (q (w 0x104e054856f0785 0xbcc228843307c5 0xbb4189841f0716 0xfec2b98413059a) (w 0x12040f086e11296 0x1b8c08e86eb0ae6 0x4760f686ef04c2 0x7b62208b2d07a9)) (q (w 0x1b8c08e86df0fde 0x1eb208ec04304c2 0x5ba08ec11d044a 0xbc446d815d052e) (w 0x1b9428b84410f66 0xebc3f78567023a 0x19bc37142618086 0x205c40080270052))) (q (q (w 0xe54518836b0cc2 0x11441fe87990aae 0x114437783fd02e2 0x4456d82090b6a) (w 0x159c13086eb1026 0x110402183af0fde 0x5c602183af0fde 0x15cc37288690021)) (q (w 0x1fcc2dc86eb0dde 0x10c37686df03c2 0xc5438583848023 0x2afc319818315c6) (w 0xce456386130502 0x16ac21b82a110f2 0x1b9c5ac889f158a 0x1bbc2b986e10db6)))))))) (q (q (q (q (q (q (w 0x1bb436f81e10fe6 0x5c400885170086 0x24dc1554011823a 0x1b9c3ba87690a82) (w 0x19543e342618db6 0xce413084330c3a 0x1bbc36d86e710f2 0x1b8402186ed0fe6)) (q (w 0x141c0b886df03c2 0x46008811d0dca 0x1b6208ec02302ad 0x5c646e801113ba) (w 0x5c4078804d0cd5 0x12c33041718d0e 0xc140268017015a 0x109c0ed8417010e))) (q (q (w 0x21e0e386ef02e2 0x8241d3861f01f9 0x1b6414f844108a2 0x1bbc0b880870022) (w 0x1dec1044087838e 0x108c3b5843308a2 0x21c37080070dbe 0x1bb400886d9053e)) (q (w 0x71c37781710086 0x21e02180110496 0x92a0b8c3610f49 0x233a0e3c99b0096) (w 0xa7c1f9808711b6 0xcda0edc0110db2 0x76c24088cf0f66 0x4436c83f3053e)))) (q (q (q (w 0xcda0edc0430dda 0x120402186ed0022 0x2cf428c83148413 0x140436d86e70f26) (w 0xf143b580870dd6 0xbc40f086df0672 0x1b6414f820903b6 0xa7c46742098022)) (q (w 0x82600886d90412 0x76c181894f13c1 0x10c37687f30882 0x11da130c2090dde) (w 0xb041a386bf094a 0x1184166866b0726 0xbc4130830f1032 0x78436f844108a2))) (q (q (w 0xc0c4a780870dd6 0x76c02186ed0fe6 0x13f2140c2090dde 0xa0443a87b90112) (w 0xc3c40c846108a2 0x1b7c4a7844104c2 0x1fcc0f085630606 0x1bb400882090dde)) (q (w 0x10e0ed82f10086 0x236c243853b140d 0x76c17880430dca 0x4600886d9010e) (w 0x1eda021c3771689 0x4a446540878b6a 0x1054212897a8113 0x78619d881e83b7))))) (q (q (q (q (w 0xa7c09888250b55 0x118425089c68413 0x7f4151825284c3 0x1c39242538af6) (w 0x16d43dd428180be 0x136026824a8547 0xaae21e844312bd 0x1de01e807706f5)) (q (w 0xaaa176c41b10ad 0x34c41642ab80aa 0x19142c080b3041a 0x194031895f02d2) (w 0x15402986b100ce 0xaac07782ab00a2 0x134c0e280768167 0x5cc3fa40778d62))) (q (q (w 0x1de35884d300ee 0x1dc4af80b101d1 0x14c05982ab00aa 0x1dc432864480ef) (w 0x23203bc2ab00a2 0x5a432283ab04b2 0x19403180df12be 0x144059807700ce)) (q (w 0x146358805300aa 0xa0c1fe87c70e95 0x19406a80d704c6 0x14e05680510d62) (w 0x1e41a2836d12bd 0x35406b81b907da 0x14402980e90d62 0x19c4414053815a)))) (q (q (q (w 0x14406b80ad01ce 0x2202029c053015a 0x107c17240778d3e 0x34e0ff84b28167) (w 0x35639f82570e61 0x6d206bc43d01f9 0x7439640fd9216 0x6d63b2817380be)) (q (w 0x1a320e2c27f09fd 0x295a106c68f000e 0x1c9a12cc97b000e 0x1782155c735000e) (w 0x62410f42e596d2 0x1cd219bc27d09fe 0xa04399434591ee 0x18840cb84788503))) (q (q (w 0x9740e043478846 0x128c230855f09b2 0x36a1b5ca090b6e 0xd4c27b8351075a) (w 0xdac0b58a7714c6 0x157c2db840d068e 0x92450484a308c2 0xd1c10887ca868f)) (q (w 0xd463538372868f 0x11841a8802f1075 0x144c26c402f8946 0xd342db84f702d6) (w 0xc0c504870f08f2 0x118425180091332 0x9c1a382490abe 0x51456086588013)))))) (q (q (q (q (q (w 0x11842af84d9092e 0x2412483470946 0x298c4418620828b 0x97432c816b081a) (w 0x157c0e083030612 0x2450484a308c2 0x9241a3802f028a 0x1a220e0c517048e)) (q (w 0x84427a813f01ba 0x1624175834b0f96 0x70437f852708ee 0xbc3798009028a) (w 0x128c2308703068e 0x2822004c2491412 0x298a004c0090b66 0x16cc307402f89ee))) (q (q (w 0x516173800e827f 0x220e0c53f107d 0xe3422c40098482 0xb9e21485a084bb) (w 0x1b040ef8b010ded 0x1bfc12480090f96 0xd1e13b83668013 0x86a004c2410011)) (q (w 0x1f8422841c18382 0x1a421a6c4410697 0xe3404e435191ce 0x1a3400e868e86a7) (w 0x17ac1fe865c86d7 0xdee16a8a4c86e7 0xeae2138417001d 0x372004c70d0011)))) (q (q (q (w 0x9cc1b943ad850a 0xf8c17984a687db 0xfee0fb880887e7 0x104e02480450591) (w 0x51a20dc4cf0fc5 0x7c2e44449834a 0x86c2eb81d50146 0x1fc41188aaf0432)) (q (w 0xb92118c1f713ce 0xcc08042e5901e 0x4060fb822f045a 0x279c11780d30465) (w 0x112e14f800881a7 0x2d02180c3010621 0x140447185e107ee 0x16bc29d85790a06))) (q (q (w 0xc464f388eb0b5a 0x152c56e812f019d 0x7dc132826f0ffe 0x113a067c1df13ce) (w 0x154c007842514ea 0x266c1ea83d70606 0x1f3c1318a22825f 0xfde54885c087af)) (q (w 0x7439d843f025d 0x105421089970e5a 0x1d1c0fb83d707ee 0x2643e2412f8da6) (w 0x98c0f182b487af 0x2a4404e8a23071a 0x4fc3d1842908b2 0x15a436386a913de))))) (q (q (q (w 0x1fec50f413f8b66 0x1f4c1b543f78d22 0xfdc3e782710b0e 0x169420a84250852) (w 0x215412243f783ee 0x98c13881851446 0x4fc1fb87250f9e 0xc4123812f0e42)) (q (w 0x16cc48f81f71412 0x17d2018c0090abe 0x3c00a801902b6 0x19ea097c4250842) (w 0xc4005813f84e6 0x242258249001a 0x2438686d28013 0x1032004c91f0492))) (q (w 0x128c5048479032e 0x13341fe86cb08c2 0x15cc41f8591122a 0x2c123801104e6) (w 0x2412380110d4a 0x3422580310016 0x98492 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,8120885333),(4,2040039),(5,16913473660),(6,163),(7,119860593524869),(8,1474612),(9,50583239294995),(10,119860593524871),(11,999917325112180870),(12,119860593524883),(13,1035949974516015303),(14,16979255381),(23,5111761501465225093726588064071848),(28,999920074428227738),(32,117661570228367),(33,15436669071),(38,136351657132177),(39,32040039493021579400593414),(40,1026907036435193956),(41,1026907036569444452),(44,71334740861516989099909253),(46,16912916604),(47,139102516093015),(48,8892267504412428304529),(52,76473413554718503075283101),(54,1139543212446818480),(57,1139536064345866327),(58,14899880090),(59,62129319952454),(64,7858875980883658506277),(65,139103657238630),(66,6375989316),(67,9335137999664684245200),(68,247725470450524196),(78,981897982156013608),(79,3099179116718851145732),(82,1107989974220161159),(84,14295793821),(85,88255274419400942389723140),(89,14295867525),(91,1794261),(92,14647097636781151133702),(96,269902968529932455462302138396),(97,4888650045273899197649841059971253),(103,279806489139340872196783775785),(104,30225580726324976785965062),(105,32038821863774984626946052),(106,138552828133500),(107,137453652033693),(122,1182075622925584638699248678375628351238979588),(123,999918974513856654),(124,218259904036963),(125,224307217989731),(126,4058562949632722518030),(127,17181630669),(128,3173222820734921252885),(129,274854729056031379333298356290),(136,1000287592003346619396503273478),(138,10773348923201055662084),(139,269902968825057839341090422788),(141,136905372770519),(142,37936372719621),(145,810742502202318980),(146,1026915284316102788),(149,51131451834397),(151,1139532216391024753),(153,74357719601440902302318798),(154,495452590638030895),(156,508963386298875949),(157,10847144907794660253702),(158,1035947774888738918),(159,562984041973194793),(160,16711901399),(161,139103724535895),(162,1031444175261311109),(163,17614340000019892293831591029203386408),(164,819750800968704134),(165,1035923583082487942),(167,262463237633904823839481896966),(169,1085497268072390852),(172,563017030409297997),(174,62129319755838),(175,262474421894980846719814647812),(176,56630687752233),(177,2150145892881106406623418683408388),(178,454910295165706260),(180,102266259734690),(182,17181663445),(183,74357129229046807056466023),(184,633901773564576426994425036968),(185,1139542655241158743),(186,463918594536169513),(187,2150170653798176453410861072367660),(188,77380587593326032837787810),(189,14430150813),(192,2150158270771006118243477641109550),(194,77380587489738836851269685),(195,8187772975),(197,7315234848),(198,508967787701133361),(199,1031448572636569773),(202,131951194325124),(206,13892812935),(207,130306893258909),(211,10847149437785720930344),(214,30239925592079),(216,30240126828564),(218,1080932088410931287),(220,105016045478050),(224,563009331076177940),(225,10256777048639016419346),(226,68726724927517),(227,74961924211786389636153506),(231,100066832932904),(232,463924641380319239),(234,1819512527802261548),(237,1139532216122589270),(240,68727664648261),(241,92368641335345),(243,77380587638373577205080233),(244,1085469776657268881),(245,3099179117818564100100),(246,14429233237),(247,62129319895102),(248,14430150839),(249,2535578531065556493629093774336044),(256,68727060529207),(257,7181353014),(260,60480052191273),(262,963886878959804444),(263,990895282651799685),(265,778319),(266,8892375605650314944687),(275,1040457421158785193),(276,17614360247760827874246398087079804932),(280,32040260853936719080628262),(284,8744788123567508594866),(295,2028404387190916764624879892971526),(296,1139543212379906212),(297,32989308706842),(298,563012079385419817),(299,138546787311701),(300,8043744303019680432249),(301,981889732597473426),(302,140752253984913),(303,9076816015442857910427),(304,1085494519158710445),(309,454896551404675113),(317,55528894210053),(320,1139536064412590180),(321,1139514621251829917),(322,851279847053607069),(324,76171182117838041390874820),(326,1002757728983297929059017834500),(329,630854),(330,968362990125498500),(337,1139543211775754445),(341,1035945576267456614),(350,37480832969660160073408558),(351,140751784247501),(352,9150666050372171538449),(353,954848891298807869),(354,887298196832829572),(355,896305396087570564),(356,950348591616016516),(357,124804368744580),(360,7181492262),(363,138548264181884),(366,309519165997544756919495245870),(368,9076883578784258318534),(370,170161456479584663999728471862468642512942),(371,1153060608666992797),(373,116561924366468),(374,120410818969757),(375,14295474323),(378,56631426146372),(381,13221371921),(383,136900472389672),(384,98531217821736868141105158),(386,122060220784775),(389,117108525375505),(390,126457663250566),(392,279806489139381405143588593712),(396,1567320846287626268),(398,28412966872730374338822148),(399,15053020595190753755202),(401,923326993851793540),(402,34088887328785),(403,932334193106534532),(404,999917321688899625),(405,1116972981668577400),(406,986377388634980484),(407,9076653868811559501865),(408,118207298977924),(410,414377898989232148),(411,68723033874452),(412,8389238854),(414,13429734148748914237484),(416,508962289404715020),(418,1139537163924217958),(419,15089999660526044921902),(421,9076798004343084294277),(422,1108006469041791109),(424,68914527665196939723743260),(425,8043721781720458076200),(429,8389271631),(430,391851654649405462),(432,76473450461726243993059496),(433,4058707082415199346758),(435,1842030525603495980),(436,7584014415),(437,1139528367697264668),(440,17181688013),(441,7858875980883054469161),(442,16040779983),(445,563005484463202345),(455,7748515296758318792788),(469,121509860581509),(470,8117382639633141309580),(480,62126433951785),(486,633901773564526878050527453268),(487,122060489080989),(488,418865005472260125),(489,17181671639),(490,14899929286),(491,382838957366747165),(492,67793163363561775000773786327532978220),(493,2150098843603716459575852614696964),(494,999917328870719671),(497,4501510013224797978668),(501,50583642497050),(502,959335446885081129),(503,1085494519158989007),(504,138555311235258),(505,1393962651314563493291142797621485099517591596),(506,8892267487368790024334),(509,68723168157716),(515,7382458423),(518,141304157642908),(519,20771479608895015411726165731332014126),(521,116009349562513),(524,9335047913926496157736),(525,563012082607030340),(526,14765645969),(533,120410818715788),(536,9445872508949925167261),(546,37480722248663321169739820),(548,144296673280162957671068393711234342780967),(559,1153060607123661005),(563,1819512527668027438),(564,8560329705974398378119),(567,55531914207237),(568,756690507694317608),(569,2535563671855190644012429787316228),(570,14698586320),(575,963870381587267632),(577,16980517077),(580,14765646014),(581,463918595878346759),(583,118204412649513),(584,68727060684848),(589,117107787350148),(596,7382425622),(597,1153043564357197884),(600,76473007717344430653874309),(602,29139809837073),(605,67627347927078),(608,1031445275242700990),(610,62129319952422),(611,14647106643980540108804),(612,2287666511357753499685),(613,62129319985239),(616,14765695059),(617,105015642783906),(623,13429734148748914294828),(624,2292174748450457130167866723827718),(625,13429788191944442740780),(629,17181941979),(630,56630687752199),(634,68725181423645),(638,9335160511064878801074),(639,8389492796),(644,127008023134343),(648,9076838540037728886919),(649,131957436039342),(650,72846340956972236466946222),(653,563006032944021557),(654,122059549286545),(661,626473226191728011716364353693),(662,633901773564567340621071032340),(663,56628540252201),(665,56631426015279),(684,72846340961463739788607650),(693,139104932987093),(708,14228693133),(716,1085494519158907076),(717,72846304058987637320040653),(718,139102516387987),(721,120957890240669),(733,980482667179540401472563265577),(734,112163542253725),(735,1769950938648330244),(737,8449626720234194182301),(738,8191178623127905386653),(739,1751958533056086060),(740,1823994134176776196),(741,3318039),(744,25389656068923176257732614),(745,14905478176595635552300),(746,122060555919507),(747,55528894382125),(748,16039944209),(750,3252503),(751,1135026966891733116),(752,262470492037476332793191841836),(754,77380587629366377950445736),(755,1117014217448464504),(756,68725584339004),(757,8117526714682196795433),(758,32038674249289997767376912),(760,1139514621721690274),(761,3318049),(762,9335034403677772824780),(764,130304812490874),(765,68725852823612),(766,1117012568382251128),(767,139104395952273),(768,3350821),(770,1035947775090065607),(771,140751918456977),(772,136354408792184),(773,139104395952335),(774,1769972931565568044),(775,140754468692183),(776,1783483730447679532),(778,1819512527466643500),(779,14765711573),(781,14499618272979467206722),(782,309517049860838085356178350126),(783,16846086206),(784,9298240007367076249757),(785,14764728401),(787,14942340130748496445506),(788,117657543254102),(789,14610298737421724516418),(792,7583932484),(794,990854047811231785),(795,3318097),(796,1085492869153300580),(797,14295867571),(798,3318109),(799,418868853897297949),(801,117659086766166),(802,1026900988382969956),(803,46733808017437),(804,1134987379439861884),(806,20605326119331164229889256190315462700),(807,963850593599782998),(808,62129655119919),(811,68727664525357),(812,819735405523927094),(815,1035908187637710950),(817,8523427204580276191379),(819,67077793103919),(828,14966300734),(829,279256165937225769),(837,486444289657053225),(842,1819522976518586421),(843,212945636320753039272520499204),(850,563012079989465129),(852,1139528367697362984),(853,454900949786730532),(857,140753663336653),(858,8560329707622524969126),(859,50583239294981),(861,9298149904035226034316),(866,454900949786730537),(872,55531511914532),(878,138548934582325),(884,74357129229051205573337254),(888,8188207151),(894,3726656680788855595061),(898,2150098844208105591415721020260358),(899,1117012568181407864),(901,68722698199057),(905,136904633532470),(906,9445818464106941554893),(908,65894242622850078675615876),(910,1116972980930379896),(917,62128782958640),(924,37783064411067312673112124),(930,59926403948580),(935,1139543211775852751),(940,34088081924117),(942,68727060865041),(944,120410819149981),(948,56631157776466),(949,8389378110),(951,68725181653069),(952,6308913214),(953,108313439240333),(954,56631157776406),(955,33854018585804027250196524),(956,67077793439806),(958,68723167985693),(959,6308683798),(961,16846127317),(962,9335083949869669720237),(963,34088551882774),(965,8744711522236567945300),(966,1153060609405583580),(967,60480052568134),(968,51682885673030),(969,32040039506532928642973762),(970,71335183677961896652873934),(971,68727664713757),(972,16510542034),(973,1139528367697477686),(974,454910295165779973),(975,8188051511),(976,56628070391815),(977,85769960357916),(979,125358352932996),(980,1139536062198382749),(981,139102516822173),(982,3624304680),(983,76170444090422164391698576),(984,7584145425),(985,1761478),(986,8191178622027722629265),(990,46733808001044),(991,62129319952446),(993,563012082607030332),(994,32989040254996),(995,8389361724),(996,136903425425460),(997,16710549556),(998,3691397158),(999,454896551270432809),(1000,76171182036763897550995509),(1001,15503909071),(1002,2271904730338006202848682145497134),(1003,70126147164355522254413862),(1004,13221101638),(1005,68727060865077),(1006,1153043565163176081),(1010,76473782453516195873660961),(1011,122602459422802),(1012,32989040255012),(1013,15369674957),(1014,139102919516317),(1016,34088551882790),(1018,122058005921934),(1019,59380406648917),(1020,1139547059529613432),(1022,9076816018191838306487),(1024,8389492828),(1025,3691421734),(1026,995412629463040040),(1027,32039854985043497655459884),(1029,8855464076159572877366),(1030,68727664943149),(1032,68722228437009),(1033,16510574807),(1034,55531511914516),(1035,55531511914578),(1037,13893091473),(1038,1026920776303419446),(1040,70126220964851420994281604),(1041,121502813560914),(1042,8254840870),(1043,139103053660244),(1047,56630687719446),(1048,32989308690452),(1049,6308741171),(1050,51681207705638),(1051,16846340311),(1052,14295908445),(1055,68727664902197),(1056,55528894308390),(1057,120958896808083),(1058,121509860630685),(1059,7674638263315883761806),(1061,562996686692458525),(1063,125908847075461),(1064,115460667580563),(1065,117110270566547),(1066,139103052660764),(1068,62126433837088),(1069,279806488918002475056046391362),(1070,963870384003465302),(1071,122060220833975),(1072,1117014217918627960),(1073,113260906021007),(1074,122056327979150),(1075,8389378103),(1078,120960709157063),(1079,68723168116765),(1080,34087612162065),(1081,14430150852),(1083,563017029335351325),(1085,1819512527667970077),(1086,562997787881807901),(1087,140752186900637),(1088,67077793439838),(1089,121509860581523),(1090,8892402622299001897102),(1091,8855419053362740609158),(1092,122060220801231),(1093,68723168157732),(1094,68725181480989),(1095,33551491928950896100589612),(1096,8855365009064546492550),(1097,252559717282674244798575067140),(1098,8389255239),(1099,8781695141208258961583),(1100,8043735294171023548500),(1101,508958990064410672),(1102,17181573215),(1103,8389509214),(1104,140753663410383),(1105,17181630672),(1106,140753663353039),(1108,9076870067985173766183),(1110,9445872513900143747260),(1111,1080990368634101844),(1112,56630687973398),(1114,2474706541639984282934696663859250),(1115,30240126902292),(1116,495452589698506793),(1117,139100368904332),(1118,1085497268072390820),(1119,62129655570480),(1120,131951059410985),(1121,990895283188768901),(1122,56631627538470),(1123,16980287698),(1124,17181671519),(1126,14295908485),(1127,8389509182),(1128,1135007172124975158),(1129,1135033560404377661),(1130,1130533264211607716),(1131,140752388317341),(1132,1139543212715319484),(1135,1153054010657964239),(1136,990909026882601092),(1138,8117526710835718258758),(1139,563012082606710825),(1140,1135043460439179471),(1142,1031444175731146949),(1144,307041169708493860410606764060),(1145,127005875388591),(1146,508963389520142377),(1148,120960709157009),(1149,118209647976595),(1150,307042076661112988414421516332),(1151,47832917008403),(1152,140754468659357),(1153,14905446623357140467741),(1154,68721691566101),(1155,463926291654434857),(1156,6198664521646495924264),(1157,3691388975),(1158,56629546967087),(1159,3154452512),(1160,70126147164355526617055312),(1162,68727060865084),(1165,8187682863),(1166,837764099563708551),(1167,2039860),(1170,277330608654923736974124138512),(1171,2287643990610569142309),(1173,1153043556102455364),(1174,463909248687333417),(1176,68725651120160),(1177,68726255427661),(1179,56631425687559),(1181,59380540940324),(1182,56631426277455),(1183,59380540940356),(1184,55531578957860),(1185,1031441426817859781),(1186,307042983687532610109160570929),(1188,770107),(1189,68727664844845),(1193,6107619350),(1194,8389091360),(1195,68725315854391),(1196,7584186415),(1197,1769964133459124242),(1198,62129319952471),(1200,14429184071),(1202,135254830145715),(1203,55531042119757),(1204,8486258940772507901992),(1205,2515281261345102890347479655743508),(1207,2535563671855448907461402672087084),(1208,2271899778577775274351287710793772),(1210,68725651497020),(1211,1819512527466668073),(1212,24741763350557),(1213,981902380337037398),(1214,122060220809399),(1216,68725584339012),(1217,277331515939669825596911108140),(1218,56631627382820),(1219,2150187974379776882291625731211270),(1220,125358621474948),(1222,9445872508951535780027),(1223,1613894),(1225,9150670547930928742520),(1229,1040453574143000708),(1230,990904630581108881),(1231,1085481871150817420),(1232,1044961022799651021),(1235,56628540227631),(1238,936845489248256133),(1239,9150566960191495512184),(1241,999912377309855878),(1242,68727060881502),(1243,563012083211083824),(1244,1139548160853377244),(1245,16980287684),(1246,9445872513900143747292),(1247,6778691654),(1248,8892375604549394137252),(1249,68723637919792),(1250,8191282214715562000518),(1255,55531914567716),(1258,9224480049372071608498),(1259,140753663393997),(1260,549493036112338997),(1261,8389304349),(1264,14899970129),(1266,51131451678741),(1267,67),(1269,29140413816852),(1270,46732801359901),(1271,46732935602205),(1275,9335178530960543547549),(1276,120958896808069),(1277,4026982448),(1283,8188182583),(1285,67077793439799),(1290,3691421718),(1291,68727060881463),(1298,132506051117261),(1299,32988570296337),(1301,62129319927895),(1302,14765654223),(1305,7584202769),(1307,16106971203),(1308,62129789599785),(1311,1117020816129425449),(1314,1139543212245614780),(1315,968378385771675814),(1316,126457663250599),(1317,2751758353),(1321,14765654111),(1322,74961518311344329976946808),(1323,981901280825409620),(1324,112710479200401),(1327,1139547059999326328),(1328,262470492037476332793527459884),(1329,71335183677961894102401192),(1331,122602459422805),(1332,454892702778163205),(1334,14899929223),(1335,8191336258459638317198),(1336,36876037950913222093062188),(1337,8389361717),(1342,14832083004),(1343,16980304085),(1352,17181671631),(1355,1157564204669861942),(1357,851277648030400656),(1361,9445818460806795092077),(1363,463901001544704022),(1366,60480052568151),(1372,1139548160517439645),(1373,1153054010657841309),(1374,62127776063527),(1375,68727664771117),(1376,15503909011),(1377,105011749494832),(1378,7382720599),(1379,262472003526792244406432153644),(1382,252559716987521837668862312452),(1384,8412679160296561352741),(1386,262460819745340580137078677510),(1389,122060220588179),(1391,1153060608667254963),(1392,116010960257179),(1393,262471399174598936929398964252),(1394,8191322755907495968900),(1395,67077793480783),(1397,5839142991),(1403,15906619597),(1405,68727060881470),(1407,62129320009815),(1408,55528894365737),(1409,9076870068535266394247),(1410,463926292795285545),(1411,55531042127892),(1415,56628540211241),(1420,391858250309730311),(1425,16510542037),(1426,1108003718585311398),(1427,9335115471767988977758),(1428,2150190453584401461496005454520324),(1430,13355491413),(1432,1761351),(1434,62129319690299),(1437,1139543212245295261),(1438,68726725238869),(1441,12684083248),(1443,1035949974515990718),(1444,68723436593188),(1445,62126568210473),(1446,68726255476821),(1447,6912958551),(1450,6778363945),(1451,454917444138770437),(1452,901179),(1453,563017029469773901),(1455,563012083143811134),(1457,62129655382057),(1459,68726725271643),(1460,68726724976693),(1461,2292174755704786923710474099212332),(1463,62126568210477),(1464,68727060545581),(1470,262474118076930293647676858374),(1471,563017031214809165),(1473,222108462866476),(1474,999912379725963408),(1477,8389484597),(1478,454892702174257172),(1482,14905446623357811671084),(1483,8389492795),(1489,26391030702085),(1494,29140078370836),(1499,243207025469734916),(1500,62128715710511),(1503,16912310325)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x652018c3a30ec1 0xa7c09f405380a6 0x56e0d282b4827f 0x65e00e80730e49) (w 0xb1a122c2d50d8d 0x1c62123c3ab1106 0x11c436b43ab801e 0x8e62ad823887ef)) (q (w 0x221a225c2790d1d 0x1e4a226c019002a 0x209c0bc444f86ca 0x11ba242c50b0a1a) (w 0x11be11780d30a86 0xb721d5c0150755 0x31c10d44878a02 0x9e40fb877d0f8e))) (q (q (w 0x127621e88d68933 0xdc422b83870139 0x285c3c886d30866 0xbe400e800b093a) (w 0x127617f80090d9a 0x16dc3698a1705fd 0x2c00486cd093a 0x10cc4ae42ff803a)) (q (w 0xccc04e449d8da6 0x10dc152840e8947 0x227c467840716fe 0x272203c573158a) (w 0x1c36444a78c1e 0x1c48444b38d8e 0xe2c05b809c8973 0x2baa26cc80508a2)))) (q (q (q (w 0x180c0d344d189a2 0x1aea0d3c61b0faa 0x2a411d817d069e 0x100c3b486850eee) (w 0x1b3c36181a7073a 0xccc24186d70a2e 0x2afc3b481f289ef 0x69c27b839d0f8e)) (q (w 0x145c36786c309a2 0xa8414f83330ae6 0x1b5c44f876b0536 0x2743b581cf0906) (w 0x201426c8433087a 0x22320d3c4830dae 0xfdc3e341f387ee 0x185c1fe842309a3))) (q (q (w 0x13661d088c70dae 0x229404e842513ad 0xa8e1c582a289ef 0x42293c8ed02a5) (w 0x18c4484207840e 0x206c07580ef0a3a 0x140c48d852280c7 0x152e44d82b88a3b)) (q (w 0x157e3af805f0e51 0x10c402a899f0505 0x16d4305887f14ae 0x2ec42a86ad0722) (w 0x36c0dc80788863 0x394071844d00aa 0x36e20e8451087a 0x1c8c0a181ef0e4d))))) (q (q (q (q (w 0x36c1c68a570fda 0x1cb414b86ad083a 0x36206dc0bb10aa 0x42071c011051e) (w 0xe3444c40e59176 0x1c9c45d81428adf 0x1134391805512ba 0x1cb4219843d0882)) (q (w 0x2ec42a841d0862 0x15bc05880e2889b 0x113405d885508a2 0x84406d806281c7) (w 0x18e218844d01c6 0x1f1a06dc1e10c61 0x26ec054873f0896 0x6842cf40e38052))) (q (q (w 0x3742a984130ee6 0x10842ea87ab0152 0x231c04580748343 0x1084228819d064e) (w 0x22e1a189ba80eb 0x22c4bd80e300e9 0x114435783e107be 0x1d621a84330842)) (q (w 0xa3c14182a90495 0xd0c4bd84890342 0x108422880750152 0x15a40a6843307be) (w 0x25ea03ac4350d5e 0x2a4228834311d2 0x17ec39f844b0846 0x15a421983df0e7e)))) (q (q (q (w 0x4203ac075086a 0x88c008408b8516 0x686121801081c7 0x42111c23b0021) (w 0xa1c0084205840a 0x47e08f80108477 0x92a090c1210021 0x84409142438422)) (q (w 0x88611080108247 0x42125c28f0021 0x17c40084285850a 0xa2e47d8010850f) (w 0x42147cb3b0021 0x1ea40084227844e 0x11361088a628863 0x50a1b0c21106c1))) (q (q (w 0x5e400841438422 0x8f611e801082f3 0x422bac2110d75 0x8443d744b18962) (w 0x160641080108af7 0x18822c1c7850021 0x8440b845878422 0x30e061801082e3)) (q (w 0x71a02ec05d0021 0x84402641c78422 0xbe108802e809b 0x42108c2610021) (w 0x121400842398472 0x461d6801084c3 0xb7e16f87bd14d1 0xeb639780090e4d)))))) (q (q (q (q (q (w 0x15cc2d5844f0ed5 0x145c2b482c0890b 0x55445483148b1b 0x2cf457382e48b27) (w 0x246c0c042e58ae6 0x2b9c2908b67049a 0x2dfc44f88cf09fe 0x7540ad41818ae6)) (q (w 0x7439a415b8462 0xb6c20d424d875a 0x133c59e896f0bc2 0xd1e134834685b7) (w 0x40a20dc3db02a9 0x1f1c467876b0806 0x40c20587c68207 0x60c27f410384f2))) (q (q (w 0x1656083827d02a2 0x2c9212bc01d04ad 0x63c42345a18ace 0x2422081c6831f) (w 0x1696106869a838f 0x11622e0c1070e89 0x1cea2e6c8a514be 0x2df22e7c5690582)) (q (w 0x346068824f04de 0x9cc34782e70e7d 0x2322173c26304e2 0x200c48f45e387fa) (w 0x1cd412086f50262 0x92439e86c90012 0xe944c445ef8e7a 0x184e14f81008be3)))) (q (q (q (w 0x6ce0d781b30fe1 0x8cc01a81ff014d 0x1774098892d0f9a 0x177614f86110eee) (w 0xeaa310c4230db9 0x13421d1c3a50746 0x12e402f841d07fa 0x10721d5c4d90d92)) (q (w 0x201a1d5c3ab0846 0x75c3e3840b0806 0xfdc078870b056e 0x1a141ab86c30d9e) (w 0x136436484b900be 0x23a20ebc3ab0cd2 0x15a40eb84230886 0x75e26c86c900be))) (q (q (w 0x75c26c81a70d91 0xd0c1d183bc834f 0xd0e0eb88050786 0x17c2b485b908b1) (w 0x1b240d381d7100a 0xfca0d3c34309b2 0x47c07141d78ae6 0xd0e216899c823f)) (q (w 0xeae2b98a070d81 0x1b5400486cd09f6 0x90436a43f3834e 0x114a1f9c3f3034e) (w 0x10b60d386d50b6e 0x16dc21688a11009 0x69c36a83f30da6 0x16cc210845287e7))))) (q (q (q (q (w 0x69c36a83f30016 0x1b54004896887e7 0x1b241f98433034e 0xde4298442d89b2) (w 0x13942f2841906da 0x1b4c2d883f3095a 0x1cc0d386d5085a 0x1b021b6c4d90d92)) (q (w 0x1b541bcc24110ce 0x1b5c1f98433034e 0x4e410241a786da 0xa7c01b8a4715aa) (w 0x6ac29f8297039e 0x22042d78077024e 0x13ec36784c51292 0x62429040778d92))) (q (q (w 0x4e613781d90432 0x69c363825700ed 0x626132883080ef 0x179203bc9b500ed) (w 0xde436b41ab8b62 0x6ae03b86d30356 0x1ecc2d084891491 0x1b243b58297039e)) (q (w 0x1b540d386c7000e 0x26e43c6883683b3 0x1b241b6c4e50b6a 0x6ac0ec82570dae) (w 0x1b4c24081a70d8e 0x25bc4ba407780ee 0xa845dc41ab8bc2 0xde62da845483b3)))) (q (q (q (w 0x21c0b881bb02f1 0x12844d085b500da 0x1104364406d88c2 0x21e0d386c7000e) (w 0x266c077834d00dd 0xa5c0e7821508d2 0x1184350876b010e 0x1b241f785630942)) (q (w 0x1b540d386c7000e 0x1be03b86cd0012 0x1b5c2da806d094d 0x1c36483ef00de) (w 0x1b540d386c70d42 0x1b603b86cd0012 0x204c04e85b904b9 0x23e42c285630012))) (q (q (w 0x2436a806d0966 0x1be0d380770d9a 0xa5c2208b850b41 0x1b0411187d31386) (w 0x12cc03781e310ce 0x2436a806d0da6 0x1be0d380770d9a 0x2c9c2b885011169)) (q (w 0x5fc3f440878b3e 0xc0c251861a82e3 0x4ec409849f0c06 0x15e427c8501024e) (w 0x1e7c2d788350066 0x8940e7877f03b2 0x158c23086c30d9e 0x69c03686d30966))))))) (q (q (q (q (q (q (w 0x1dc36680090daa 0x17841318b6e82f3 0x20cc3b88501010e 0x2682043c1d90b5e) (w 0x11042d084510926 0x1f4c04e8461052e 0x21a0bfc5631026 0x1eca043c5ad0af2)) (q (w 0xccc277808702fe 0x1f4c409809d1292 0x158c23186c30d9e 0x1b0403786d70da6) (w 0x1b5403684b302f2 0x69c03b86cd0012 0x13f40fa87cc80db 0x158c23084ef013a))) (q (q (w 0x60459e844e80df 0x1b3c03786d70672 0x13341e2806d0d86 0x1b040d386c70da6) (w 0x140c172406f824e 0x27203bc3390302 0x13c427781690ffa 0x21e2b184610d42)) (q (w 0x225c04380770dad 0x1b3c369806f0446 0x125c0d386c70d86 0x118424a830305e2) (w 0x5a2037c4cd0ac6 0x158c23088970ffa 0x21e2aa80d680ef 0x21c2ae83f901d9)))) (q (q (q (w 0x1dc0a481bd037e 0x20041d384090d0a 0x13a427386d7013a 0x1a84266806f09ca) (w 0x69c363806d0866 0x125c24a83031606 0xc4a037c56308c2 0x11dc166849505e2)) (q (w 0x1be2b1846100de 0x14a4289816b005d 0x1144229836f1342 0x118403684330b0a) (w 0xd84522402f80de 0x147c266844c80ef 0x1144289837d02d6 0x1b4c519866911f2))) (q (q (w 0x10cc01786d700ee 0x1bc27c846100da 0x2b9440984b0805f 0x1a841ea83750612) (w 0x1b4219856308c2 0xeaa03bc02f00de 0xbc111806f09f2 0x1b5a017c0770dae)) (q (w 0x146c15a861f0fca 0xe0c519854b0b4e 0x1be361866903c6 0x1bc2b1834b1335) (w 0x10cc25084810da6 0xbc03682230d42 0xc0c2588ae480df 0x49c27e849f0612))))) (q (q (q (q (w 0x8bc11984f903ea 0x10cc35084a9142a 0x1b042b1846100da 0x12c203bc06f039e) (w 0xf544cd88130606 0x118403684330d42 0x15c455c40878ac6 0x98c4ac8667099a)) (q (w 0x346231824f01a2 0xb3c32984e312b1 0xedc300826516fa 0xe6c05587c5116e) (w 0x1a14068800300fa 0x200c4f781f70066 0x1b3c36b8077010e 0x1b4c24084630d86))) (q (q (w 0x69c363802f0942 0x1be03781cf0d82 0x1bc2c285b908a5 0xbc250806d0866) (w 0x60c306402f8012 0xe0432085230a3e 0x1b0c36787930872 0x1b2037c4fb078a)) (q (w 0xab40d540778c46 0x148c28f8183088a 0xc6c1f385ab00ee 0x13ec36186cf00de) (w 0xbc366846300da 0x2442037c1a70d8e 0x24f41bf82cd08b6 0x1b425b806f010a)))) (q (q (q (w 0xbc36684fb0a2e 0xa5c0b781ce80df 0x10cc1af84fb02ba 0xd4a043c5610d9a) (w 0x10e41ef845111f2 0x183432083c50866 0x148c28f86690306 0x21c4f086cf1466)) (q (w 0x13ec036843300de 0x1b32037c02f0d9a 0x12ea043c29b166a 0x1dc27d851d157a) (w 0xbc043806f0d9a 0x167c0d28b4280df 0x1b5c2b884bb09ca 0x1b4c15088cf0b56))) (q (q (w 0xbc366850700de 0x21e04c833480ef 0x2644f685450a59 0x1bc1b686d28157) (w 0x3b63b7831681a3 0x5ae400833d09be 0x194c0b5821312dd 0x5ae1348277068e)) (q (w 0x12341028127148d 0x195c14b85a7039e 0x2d620b7c573066e 0x5e64b8898306ca) (w 0xd7c04283b102dd 0x1f1c20281790f26 0x1b5c0b584ff0bf6 0x1b3c037807701a2)))))) (q (q (q (q (q (w 0x118c0d386c70d86 0xbc36683c500da 0x246c0d284ba805f 0x69c01784b280db) (w 0x1b5417f86c680df 0xbc36481a700de 0x1a141fb887680df 0x1aa412b857300de)) (q (w 0x69c363802f0d92 0x1b1c4ed8256805f 0x10c07b406f834e 0x5043cc87b30752) (w 0x1a1403786c90ac2 0x21f412b406f8012 0x46c364891f00ef 0x34634281a70d8e))) (q (q (w 0x24366849d0d91 0x1be03780d10882 0xbc1fe84710f8d 0x16d40ae86d281a3) (w 0x19a43d9860705e2 0x1c36482b701e2 0x3ba07bc1a70d8e 0xa5c0b7c3d50086)) (q (w 0x10fc36680f702ff 0x1b1c04e80070d92 0x1f4c36440f7834e 0x1b1c03786d5000e) (w 0x109420a809d034e 0x3dc01780d10dae 0x1b5c0178425082a 0x1a1403786d501a2)))) (q (q (q (w 0x10fc444845681ef 0xbc2128415013a 0x69c36380070d92 0x1c1ea86c88307) (w 0x73a0d2c1a70d8e 0xc0c366815d0446 0x16d436981a505e2 0x10fc07b82710306)) (q (w 0x1b5c2128415013a 0x1b5400386c901a2 0x69c363868500de 0x13ec0b5406f805e) (w 0xddc3fa86cd0346 0xeac43387b30606 0x1f1c13982230d82 0x69c36386c30d9e))) (q (q (w 0x10fc01783fd08c6 0x105c04e84290dae 0xbe037802f084e 0x1b1c00382ff0da9) (w 0xbc364409d834e 0x233a017c06f013a 0xcc3c3406f8a0e 0x110422840338fe2)) (q (w 0x3de04d82de81a3 0x1b1a0b5c60f09ed 0xbc36581a703da 0xc5c1ac89be8307) (w 0x22541ad830e834b 0x60c04e86c88357 0x95c00e81f2813b 0x27434281a70d8e))))) (q (q (q (q (w 0x276c0b586d68307 0x27434281a70d8e 0x1b5a0b5c1830d92 0x69c36385b503e6) (w 0x5ae0b5809d0d0a 0x1b2c36b83f70f85 0x5ac369809d005e 0x69c36386d70812)) (q (w 0x1eb20ddc09d0d0a 0x1fdc29e8519140e 0xdf422883fd0766 0x191c369843f062e) (w 0x274342816b048a 0x69c363802f0d96 0x4ba04ec1830d92 0xe34228412f882a))) (q (q (w 0x1b24598830e839f 0xbc36582450306 0xdf4068402f834e 0x6ec04e812f005e) (w 0x5ac36981830d92 0x27622187dc805f 0x34638380090279 0x1c1a09ec4830ff1)) (q (w 0x484175416b8876 0x69e4f3841a8307 0x1d4a0ddc1090da1 0x1d243b1814315fe) (w 0x6842f782490906 0x78c12487f883c7 0xb544dd872283c7 0x154c3d541ed859a)))) (q (q (q (w 0x1a3c131872313ee 0x1cdc4f5821b022e 0xe943214117899a 0xa6408041f3918e) (w 0x7cc39180b90c22 0x261417a8113022e 0x269c0e881ed127e 0x7dc2eb89e708ba)) (q (w 0x78c39b82810342 0x74601b89be822f 0x744566829d0201 0x279c07b80931006) (w 0x1403e898683a3 0x7cc391400583ee 0x1a203ec14d03a2 0x1a621483bd0906))) (q (q (w 0x21431e85d30e75 0xb9c47884110b6a 0xe6423584cd067e 0x1c8c58383b90a82) (w 0x1a3c131826500d2 0x7b403e89eb0436 0x7dc2eb858513ce 0x1cdc0f182810342)) (q (w 0xe7c458407d822e 0x2164f382290456 0x1864078818d03c9 0xad447f84c7013e) (w 0x2ab4042835d056e 0x279c4d384ed05f2 0x51c2e4815a810b 0x214002829f0066)))))))) (q (q (q (q (q (q (q (w 0x1f143f482310226 0x157c0fb85d713ce 0xf32042c01d0b0a 0xd1455688af0b6a) (w 0x9c41b588550286 0x7402f808504c6 0x6840f1828100fa 0x2c141d6407d829a)) (q (w 0x740398197010b 0x1ce03e802f0bde 0xf2426382d90625 0x44e03087f4813f) (w 0xd042f081a30fe9 0x32413a826707d6 0x77c5a582b9017e 0x110c03381130e5a))) (q (q (w 0x21c41ab86710ade 0x109420a8855104e 0x8944f383fd0852 0xbc14f85850abe) (w 0x27c2dd4113803a 0x279c13a826708de 0x10c41b5409f886a 0x2d2c1b48311013e)) (q (w 0xa7c2c2855f03be 0x1cc03e802f0502 0x17fc338409f803a 0x5cc218836b10e2) (w 0xa0414f8113013e 0x74039807d005e 0xbc58283450286 0x27e039807d0502)))) (q (q (q (w 0x9944a082bd034d 0x1a2c0448093019e 0x175c13586fd01ee 0xbc0fb8ad102ca) (w 0x26fa044c2d50e6e 0x205c2e48163006a 0x31413380cd1206 0x25c04889e704ea)) (q (w 0x6944b38384806b 0x33616a8637062e 0x31c0fe89270da1 0x334481897703aa) (w 0x89423f81d303ba 0xbc1408737006a 0x69a066c07300fa 0x2d2c06382990376))) (q (q (w 0xd4066885903be 0xa040178091012e 0xd6039873700fa 0x2460958299034d) (w 0x2440ef81a51289 0x2d5c4e7846b0212 0xee42a0839b0732 0x10c43478035160e)) (q (w 0x1cdc39182d50112 0xa042c289e7013e 0xd6039807d005e 0x2260ef84830e75) (w 0x32c06483410f25 0xae403a872b0d1e 0x98c14f831100d2 0x224241873b08fe))))) (q (q (q (q (w 0x279c01a805f0e6e 0x1f40178281044a 0x9841a2403580e6 0x5d42da83910a6e) (w 0x77c15881730f16 0x17c35685850392 0x7d40714069803a 0xa7c15a822f04c6)) (q (w 0x1ce0348157020a 0xdac14782c10e59 0x19c203ac01d01e2 0x118c50a807500e6) (w 0x17c00e8569006a 0xfac5b5831680e7 0x99c2e4802306d2 0x21ec06580bf04ea))) (q (q (w 0x8ac12882b50e5a 0x55408283450252 0xd44f38157161e 0x742c2855f00be) (w 0x1f603980a30142 0xac403484c9029d 0xdac03e81cb0566 0xd423189e700c6)) (q (w 0x28c00e85850abe 0xf6a034c05f00e6 0x1744083810b04ca 0x77403a815702aa) (w 0x28c034867101e2 0xd44f380730142 0x16142af805f0ad2 0x22e41a24069803a)))) (q (q (q (w 0x14dc29c84f90942 0x1e2c33885b50722 0x7240ef81dd02e6 0x17c01a84630b0a) (w 0x1a415c4073803a 0x682034c073053e 0x79c41340738286 0x1d62da8a45115a)) (q (w 0x98c03a815d0e59 0x1cc1a282f9056a 0x7401a8069005e 0x160203ec29f00be) (w 0x12940a182270052 0x7dc127408980be 0xd1427681a113ce 0x23fc15984630112))) (q (q (w 0x1a4017807d0562 0x7bc396407d806a 0xa7c15b826300ea 0xbc03e8073068a) (w 0x7401a805f00d2 0x2d641508ac680d3 0x13ec57d89b516fe 0x75a039c573101a)) (q (w 0x249418a4075958e 0x141421b836280fb 0x20e42c8408986b6 0x25e14f851a8123) (w 0x27e37980070de9 0x2fe00781451381 0x1d4a064c17d0ae9 0x3e2066c73d12ba)))))) (q (q (q (q (q (w 0x18ac23284730916 0x1fa441f87c70bd2 0x9cc2b98b5b13b2 0x255c049809b072e) (w 0x19ca04dc2730f8a 0x17ba067c671003a 0x6dc11b41098ad2 0x14dc25781e91536)) (q (w 0x182c4bd838b0e2a 0x16b42d4829709f2 0x2b7c2b8857d0afe 0x139435789bd0f1a) (w 0x143c14341138b6a 0xaec0e485370156 0x10a40ed868f070e 0x98c2da84e50d5e))) (q (q (w 0x10cc089885c822f 0x182c4bd838b06f2 0x44e4de85710afa 0x120c2da8723022e) (w 0x44e2da8112822f 0x19cc0308087050d 0x76c347838701e2 0x44c1fe8429084a)) (q (w 0x1abc08b84830e46 0x88c37a408784c6 0x19cc438829f0227 0x160a08bc02f0d1e) (w 0x7a40b480790b12 0x2ac08b806100ce 0x1544212898d0d5e 0x79c1c384290d1e)))) (q (q (q (w 0x16d44568a4503b6 0x139404388d90e46 0x18401a811280c3 0x1aac11f8ad080f3) (w 0xba043c73305ce 0x133434580ab847e 0x1bd42da8079010e 0x120c39182d5006a)) (q (w 0x239203cc0610e66 0xba043c43706b6 0x9ac3224047808e 0x4ae22487f0822f) (w 0x281c0a2c3650eed 0x56e29f8833029f 0x8320b1c01f03d5 0x21a0b2c68f00be))) (q (q (w 0x2d7c400408785e6 0x115425583fd055e 0x17c3cd417386fa 0x23542cf41758dea) (w 0x65e00682c4831b 0xc120d2c2570abd 0xd1412641b7888e 0x746190859a8377)) (q (w 0x266a0e9c845048d 0x12f44c141d5801a 0x4d6283813483af 0x25c20edc4bf0fa9) (w 0x255c12b41e3897a 0x1b60d4806c83cb 0x7020f3c503090d 0x15cc0c341c184e6))))) (q (q (q (q (w 0x22617e8088830f 0xba0f5c249005d 0x12c01741ed894a 0x46608c802e8097) (w 0x522017c1a1005d 0x5340a54149829a 0x4960a681248297 0x90a091c14d0245)) (q (w 0x1c203414d829a 0x7ce28b82c08343 0xc9c19682950be9 0x192424d800d0646) (w 0x8360fe85dc840b 0x84e13e85c109fd 0x11dc23d819b0245 0x89e462864e8337))) (q (q (w 0xcb419387b304b1 0x126c00682c70646 0x8a40f5871c8453 0x66c13981168457) (w 0x814120891f0cb2 0x8a438e82cb032e 0xcc411341178456 0x65408b84ad0c8a)) (q (w 0x2432f822b0262 0x19620cdc2290e3a 0x8a438e819b047a 0x65c1bd838e8337) (w 0x12b4322800d0592 0x66c1028195022e 0x45e114871d0456 0x87c2a1858b08d9)))) (q (q (q (w 0x6bc0ad4195843a 0x252c117823303fa 0x56e2b9829f140e 0x1d320cbc3c500d1) (w 0x4520cdc75b0012 0x171c05385f70006 0x119c132826f0b96 0x8bc09b821b043a)) (q (w 0xe0fb822d0202 0x45a053c43f02d5 0x3e00c8015001e 0x66400ac02b0245) (w 0x1cfa00cc47d06aa 0x100c16e402b89fe 0x9fc0e287c7022b 0x6be1378b6e82d7))) (q (q (w 0x5763df896102b9 0x95a102c2e910e5 0x247408b409b8136 0x3ac07780ad015e) (w 0x87e4178aa6843b 0x1ce2113c64d117d 0x93a100c29f0402 0xad447f89a70256)) (q (w 0xa740fb867b0066 0x8c01081b08257 0x6c613688308047 0x8a613c82690bd9) (w 0x5da037c2a100dd 0x16ac3c7889f0a66 0x5de2b9845d111e 0x8ae2128415001d))))))) (q (q (q (q (q (q (w 0x30a11ec43f11bd 0x3a11fc4e50446 0x110c0074243870e 0x13a445e424582da) (w 0x12c08b41198232 0xbd40af4047808e 0xc22e82d501ee 0x3de03080348097)) (q (w 0x57e0d881d70381 0x4a0e0c2170769 0x6fc0a540938126 0xdfc17b83148297) (w 0x91e46180e2842f 0x1ada045c08b023d 0xe6c2a3411f9746 0xfc0a5424983fe))) (q (q (w 0x163c20281d6807f 0x11408b414b8b22 0x7d408280e2849b 0x78c5b4425182a2) (w 0x281c101416782ce 0x11a0f1c4c3097e 0x6cc2d74259815a 0x964075425d854a)) (q (w 0xee401185be81d7 0xcc0e181010bb6 0x8e04981f713ce 0x16242e180150319) (w 0x562cf80dd0aa2 0x3bc0df80430dd1 0x1dda049c5670552 0x904379418d8352)))) (q (q (q (w 0x1bda0dfc52f0353 0x12245a341c38482 0x98614f815c84b3 0x9ae1c4838d001d) (w 0x1ecc4368a6d0619 0x9b61fe80090882 0x3a143c52f0d11 0x1d3c007429593ae)) (q (w 0xa662da84411576 0xe9c409854901ad 0xa0c4798092853b 0x154c2ad85b90b3e) (w 0x6a049c00d12fa 0xe2c57b8093038e 0x1144436829d001e 0x3422087b308a6))) (q (q (w 0x114c1c580a68037 0x6a053c5b50b9a 0x3a156c26d07fa 0x16d4151860f047a) (w 0x29fc397423d8882 0x216405542a38132 0x1d8c13887c50e02 0xe9c4be804c855f)) (q (w 0x3c4228867f0bfa 0x8f41518441055e 0x9b4156869b07fa 0x11441c8867e8547) (w 0x217c380877d01e2 0x102439783fd0882 0xab434d82a30ece 0x16e41e942ad84da))))) (q (q (q (q (w 0x9b41fe82a3055a 0x6b455e80fc84db 0xfc52340fd854a 0xfe02183dd0ab6) (w 0xa0a0b4c00d02d1 0x3414241ad801a 0xa1600683268507 0x134a01cc00d0071)) (q (w 0x342e242a3801a 0xab60068558854b 0x1ed2157c00d0a55 0x3433142b1801a) (w 0x6e600681b8857b 0x104a0f4c00d03d1 0x3400842c1801a 0xb1600688e08023))) (q (q (w 0x8720e3c00d038d 0x13d43b3400d801a 0xaf615e8116843b 0x1d8a01fc03f01dd) (w 0x1c02163c75304c2 0x2c8a163c2c70156 0xf5c39742c98ac6 0x2ac38082710592)) (q (w 0x534163c69b058e 0x204c537803e8593 0xf540218adb0ace 0xb241638441007f) (w 0x73c513867e8597 0x77c138844114be 0x204c3e9800f0ec6 0x7c4397821d0ace)))) (q (q (q (w 0x1a6c16382c90596 0x23c04a8696839f 0x229452f421d83ee 0x73e0e785b5047a) (w 0x1a6c138826d0f8d 0x29ca0e7c1cf0ece 0x11a11ec76704da 0x11043d9804310ca)) (q (w 0x10a40534043839e 0xb1e220816e814f 0x10a430285b91145 0x73c00d87b3084e) (w 0x14bc38085671026 0x8f2021c7530086 0x10e0e78043014e 0x6c3d983030bcd))) (q (q (w 0x55200dc043039e 0xa12021c12d00da 0x29cc005406d836e 0x228c07f8604814f) (w 0x242d980ff8f66 0x6c053812d8282 0x16dc07f401b84da 0x1142053c1410012)) (q (w 0x13cc1aa41418c12 0x644423405b80b6 0x1f1c060858e8323 0x12419540c18ae6) (w 0x117c2fe8392836f 0x73e21084591522 0x19fc433826b1139 0x73c3b3877d01e2)))))) (q (q (q (q (q (w 0x1d4a0e7c69b02da 0x73c2dc814303de 0x1d6c38d809b0e5e 0xa7c00d873d0ec6) (w 0x2a444d741cf8e02 0x11a0f7c16d08b2 0x108c0f785b90b3a 0x320e7c1cf0152)) (q (w 0x1cba006c05900b6 0x1c6c0e780598136 0x6c380873d0eb6 0x3c4026867e80b7) (w 0x1c0424187670efa 0x264c228405b80b6 0x2cc01686090856 0x11a016c0a90846))) (q (q (w 0x16e02d869b05de 0x16201cc0b10071 0x1cf43ad871b00b6 0x16605587010036) (w 0xe4383405b829a 0x13ec31a40398c12 0x1cf40a18753019a 0x2c63b1801b00b2)) (q (w 0x2c42dc81ef0785 0x1f1c3b340b18e5e 0x9c405883fd0842 0x50c3a940b18e5e) (w 0x6dc2dc867f0f62 0x1d8c39e885303de 0x6c02d80a90846 0x2c639780b10d36)))) (q (q (q (w 0x159423085d90b25 0x77c1c187b10ea6 0x3840c885748167 0x296402a899d08aa) (w 0x19fc04e8039071a 0x16e447387490166 0x1dc34d801d00b6 0x2c402c876304ae)) (q (w 0x29ca00ec01b0e7a 0x1cf412b801d07fa 0x1d9a00ec0b10036 0x1dc39784831022) (w 0x1a6c00d873d003a 0x7a2058c67f00b2 0x14541d2808d016a 0xd3c51f81b7133e))) (q (q (w 0x5041e187eb0c76 0x74058839100b2 0x120c3b3827f14fa 0x6c39e80770e5e) (w 0x19fa046c01d0d36 0x50c3b380591022 0x1d22058c01b0e7a 0x11d40a081d106e6)) (q (w 0x1dc397839104fe 0x1640a18767003a 0x234058801b0e7a 0x1d9c13f8a7d0d36) (w 0x6c39e808d0286 0xe1c228408d8d36 0x1d2417186090072 0x77421180a91602))))) (q (q (q (q (w 0xe600e808d00b2 0xe2c273898f0019 0x1cf417c83cf0e0e 0x36046801d0036) (w 0x1cba058cac304ad 0x6c39e803914ce 0x1d24244800c8167 0x77412b837b0162)) (q (w 0x1cbc059801b0e7a 0x29f43a980590072 0xe4397825704e6 0xef2006c01b0e7a) (w 0x6da01cc2ef0582 0x2c6046805b10a6 0x1f9c059c5d5036d 0x234058872f072e))) (q (q (w 0x19fc3a9801b0e7a 0xfd415840b1801a 0x109c2f3860900ce 0x19fc1c880b1016b) (w 0x16c00e808d001a 0x64c0dc80dc801b 0xb8427485350b7a 0x16c2b2808d0942)) (q (w 0x7428583870642 0x118410a82a5001a 0x234006801d0942 0x218c35a40b180b6) (w 0xad414b80ef0082 0x2c043a484a10162 0x19fc0ee800d04e6 0x7400d813d0ece)))) (q (q (q (w 0x227a020c05b00b2 0x1284230813309f2 0x10cc2218b010e92 0x19fc0ee800d0aca) (w 0x7400d813d0ece 0x102006c05b00b2 0x1d9c139800d14fa 0x3600e801b027a)) (q (w 0x29642ba80e107e9 0x4f4059860900aa 0x341c8801b011a 0x341c880b5003a) (w 0x3602d801d011a 0x7647e81cd0ca1 0x10622c841f0489 0x77c27d8a2b044d))) (q (q (w 0x242b581ba80ab 0x1e6a02cc00d0036 0x7ac02c856b0a5e 0x16600d800d0016) (w 0x16e50b80770de5 0x236004813f0df1 0x5b4135804108ad 0x3c4336840d0083)) (q (w 0x16141388a1710b2 0x16c393408d811a 0x1640f58077011a 0x6c2f7800d0012) (w 0x164120800c80b3 0x95c2b5872c80b3 0x19f202dc00d0016 0x10340f580411022))))))))) (q (q (q (q (q (q (q (q (w 0x16c2c2800d0fa2 0x10600d85ef00b2 0x243498241050d 0x106020800d0f46) (w 0xda421a82dd117d 0x257457d82a10536 0x15ac005405983be 0x6a429781ea80b7)) (q (w 0x95c005808300b6 0x34004801b0212 0x7ac006405b8082 0x23612086fe80ef) (w 0x15b423c85a30245 0xc442788ed1522 0x2c621183bd0aae 0x161c058852f0e81))) (q (q (w 0x239c21185850152 0x161c05840b38012 0x2cc21180a90386 0x16c2c2807711ce) (w 0x1d1a059c041001a 0x90405886ff160a 0x161403b80a90b0e 0x1d44020842300b6)) (q (w 0x2cc39d800d0012 0x26c38940418036 0x24020874d0e4e 0x6c2f789e7001a) (w 0x279c03b805b00b2 0x23202cc01b0bde 0x1cb43ab87170136 0x16400d873b0082)))) (q (q (q (w 0x22840074041801a 0x166359816d048a 0x16e5aa8b290f9d 0x16203bc5f1022d) (w 0x3402080598b6e 0x240df8726811b 0x236046800d03d6 0x2a441c5843d001d)) (q (w 0x16dc1fe845308b2 0x95a006c00d0082 0x6c2f7808d14e6 0x6cc07e400d801a) (w 0xd143aa401b83ee 0x1a7402f868e8083 0x1a340318670811b 0x7600e85e080c7))) (q (q (w 0x223c2f0890d119d 0x2245a78339066e 0x216a04dc1b105f2 0x6c12e872b0af2) (w 0x256a00dc90b0de2 0xadc05e807f07d2 0x94c4a486030f8a 0x6c5be813b04ca)) (q (w 0x1f3414f81af0066 0x5ac079401b83ee 0x1a54150829b0be6 0xa6203fc9e706d2) (w 0x137427f40b18fda 0xe2c12140b384fa 0x2f60ba8702816b 0x27ea031c05f00c5))))) (q (q (q (q (w 0x58a066c26f02e2 0xfec3f480330c26 0x9cc14f8a150932 0x2e0c4f280c081c3) (w 0x2d3c3e3809b0c4e 0x1c17c80890672 0x302079c273001a 0x2245a7809b120a)) (q (w 0x26e139800d000e 0x61c14d833f00e9 0x1d639c84ff0f8e 0xce40b380430bc1) (w 0x4345a4817681fb 0x2d3c044833901fa 0x1a4a07ec21305f2 0x1cda041c7550106))) (q (q (w 0x136c49f4109834a 0x28dc039412383c2 0x57a039c5171716 0x1e439f413b866e) (w 0x5064f38096827f 0x3fa0afcac1008d 0x25c37a41678c1e 0x1cec09f89e70156)) (q (w 0x279c10e89ea812f 0x5ae14f803303ee 0x25e04b80ab038d 0x1be4070816b0105) (w 0x25e04b81718156 0x6a0afc15f02e1 0x2ac37a873713ce 0x1d200dc15f012e)))) (q (q (q (w 0x9cc05586f70166 0x6c02f8bbf13ce 0x2ac3814097801a 0x6c02f809702bf) (w 0x2ac04f4097801a 0x6c1e2809702e3 0x37c0754097801a 0x188421987f501b2)) (q (w 0x4ac12e82630dba 0x1d2c0d281470346 0x8944f3829f0282 0x25c00d800d00be) (w 0x3ae0a180d481bf 0x6c1e281758282 0x202a04bc09701be 0x145c13984ff0156))) (q (q (w 0x3400d805f02be 0x7641be889c81bf 0x6940a38803157a 0x37c14f81410e96) (w 0x145c4f385690b72 0x25c00d800d00be 0xf143ed80ea81bf 0x25c06f87250036)) (q (w 0x25e006801b000e 0x20456680370625 0x54a002c005003e 0xa5c41f84cd0982) (w 0x9cc3e3851b07fa 0xf144f380bd0ae6 0x15ec0544037801a 0x23fc12786dd0c42)))))) (q (q (q (q (q (w 0x7dc14f804d0066 0x15a408c80ab006e 0x6c02f846313ce 0x1e5201bc00d012e) (w 0xff4266816d1522 0x2f413987c709fe 0x15a402f85b9078a 0xbec3404081801a)) (q (w 0x1d943f5804d0512 0xdc05580810282 0x17c23081ed0ad2 0xde00d8097001a) (w 0xdc0ba81710019 0x1be201bc01b078a 0x12040c0370156 0x1f14118812b0bae))) (q (q (w 0x1d0404081f70fd2 0x9cc155874d13ce 0x6c1e280370082 0x24c407a4005801a) (w 0x1a4c1fe857701e2 0xe9417783bd0122 0x134023867700f6 0x222c09583fb003e)) (q (w 0x118c05586f903ee 0x279c2b48273000a 0xdc15580410e9a 0x1600d83c5001a) (w 0x7e10c81630435 0x1a0201bc4810009 0xadc0b180f1009a 0x86c1128569045e)))) (q (q (q (w 0x13600687e903ee 0x10dc21a83d115c5 0x1dac15b84bd067e 0x9cc4f384ff0f8e) (w 0x2061d7807b853e 0x13fc079809b0315 0x1413980810df6 0x210c023400593ce)) (q (w 0x98c31086dd008f 0xa7c3f88137009a 0xdc0028041017a 0x2ac006805f075e) (w 0xcfc1f08484800b 0x279c27f87c70ed6 0x13614f82730e6e 0x13602680ab0de9))) (q (q (w 0x10bc0234081800a 0x98c00280810e7e 0x2854019808d003e 0x2041d7829f02d6) (w 0x16006800503ee 0x14023c0ab0179 0x1ea002c00d0102 0x34002809f000e)) (q (w 0x3540cb80bc80f7 0x1ee002807b001a 0x10a455d860b0be9 0x2ac03d40818b6a) (w 0x25aa026c04d00f7 0x15e449e86110172 0x1efc5ac853b0a7a 0x4fc39d84fb0ef2))))) (q (q (q (q (w 0x334026873713ce 0xcc39a81f7134e 0x1c8c4f78037053e 0x134023800500f6) (w 0xff430b4005801a 0x11e00282730f8e 0x7c53f86210779 0xa7c0b58a150066)) (q (w 0xf141d083af03ee 0x29fc381404d800a 0x11e0028047009a 0x1cb42da860f0309) (w 0x7e0fb8261003e 0xf1439881010095 0x25aa025c0050066 0x9242bc80230632))) (q (q (w 0x4442e4863d0736 0x404001845d0f3a 0x269c019804b003e 0x7dc14f816b142a) (w 0x78c00d804713ce 0x59a001c005078a 0xa5c0ae801f952e 0xc381844102de)) (q (w 0x141e2801b006e 0x110414b82588007 0x17a419f83fd090a 0x9cc41f86f30f8e) (w 0xf1401b89e701c2 0x2e2c0238573000a 0x532001c0ab0006 0x1600680030ad2)))) (q (q (q (w 0x1a0439881c11495 0x9cc4fc83fd0852 0x16e200dc00304c6 0x114c228800f0716) (w 0x1ecc006856910da 0xa5c19240238882 0x109c3e385bd0d02 0x204c001802307fa)) (q (w 0x24a011c7b30ace 0x2c448089f90b2e 0xb0400d80230852 0xf456d8395022e) (w 0x1ecc0f884410f32 0x142b3800d0ad2 0x8e25a80028037 0x96c3e988f31389))) (q (q (w 0x29b41608017007e 0x159c4098adb0006 0x14220897d0ab6 0x4fc39d40178036) (w 0xa02019c0170037 0x55c08682a9055e 0x1400b800d0006 0x156c08b803b046e)) (q (w 0x1eac3c180290a9a 0x108400280a905de 0x5c0ef87230e7e 0x231a014c0330006) (w 0xa0401bc9bb1286 0x8c339841d0bd6 0x1cfc210800d0006 0xa434782710e46))))))) (q (q (q (q (q (q (w 0x294c5934029802e 0x22fc51c84cd06fa 0x10a400181df09f6 0x342c68002807f) (w 0x12e21e85f4808f 0x5c1d7803f0555 0x12c158403f801a 0xc00a84f109de)) (q (w 0xac200ac429002e 0xe2403382eb031e 0x118400a83210886 0x14214820f007e) (w 0x1241264015875e 0x19407380ad007f 0x5414881ad0546 0xcc0028047019e))) (q (q (w 0x1cfc01483af06d6 0x2c041404015802e 0x5c0ef873f002a 0x560198003001a) (w 0x85c19d84010039 0x2eb42708647066a 0x26413881f9171a 0xa4019801513da)) (q (w 0x5c39b800313ce 0xe8c1c38a2c802b 0x7621187eb077a 0x2a42014c3ed0005) (w 0x741de83a30b72 0x108c01487330fd6 0x542c2800d0ad2 0x52a00ec0170d1e)))) (q (q (q (w 0xa6c2b9837b0426 0xffc2028187090a 0x279c39182730f8e 0x7439b80150006) (w 0x124416e4029802e 0x121414d802903be 0x1f1c1ff8405030e 0x9cc00e87230056)) (q (w 0x5c39b800313ce 0x25ea00ec0150b0a 0xff420e84750fd6 0xe4400a827f0f8e) (w 0x1cec00e80230ce6 0xfb43994029802e 0x5c00a80030052 0x189c0c485d28053))) (q (q (w 0x135c06384030f26 0xaec3e3849109aa 0x5c39b89e70056 0x5400e827f0b0a) (w 0xa6014800303be 0x9fc014884b0e45 0x5600b8015003a 0x761768343001d)) (q (w 0x1d2c17c88bd0081 0x292c082810d0626 0x5c340857b033e 0x5402f87650006) (w 0x2a41668423001a 0xae01888ec8053 0x23421180390051 0x232014c00d002e))))) (q (q (q (q (w 0xce00680170616 0x1a0401cc4230071 0x5c04680290066 0xa6006801500be) (w 0x230407e82e10ced 0x8dc14b82b503ba 0x15342ad803d0076 0x23b41de81170072)) (q (w 0x108c177803105d2 0x2efc00289e70152 0x3400a805f0006 0x1d2018c02904e6) (w 0x292c083803381fa 0x17c0018bbf13ce 0xa4139800d002a 0x107423a85268073))) (q (q (w 0x3f41fe84cd0d26 0x19941c887c709fe 0x279c01886990072 0x5402f8003177e) (w 0xc60148273001a 0x279c2bd817d0065 0x2a4139805f177e 0xfb401886910846)) (q (w 0xa4001800d002a 0x75c02880c88067 0x1f1c0c38949067e 0xe44228843309fe) (w 0x1a443a384230066 0xfb4139805f0062 0xa4001800d002a 0x15342ad80a48063)))) (q (q (q (w 0xba417783bd022e 0xc2019c4230152 0x12402940398616 0xcc01c8675008a) (w 0xa5c28b83ed000a 0xc01480310d4a 0xd440f9807e8067 0xc435288590066)) (q (w 0x15a45df802904e6 0x3400a805f0006 0x25e44aa81d68053 0x61c205813b018e) (w 0x9fc00181c50f8e 0x124414d81148063 0x279c0e287c7030e 0xc0ef86a504fe))) (q (q (w 0xeec2ab80188067 0x3c476841f09ce 0xbe402040198006 0xefc16689d50626) (w 0x3a4570820b046a 0x19c15383f105ae 0x6440d841d0886 0x11d400280bb002e)) (q (w 0xa401186810722 0x66006801500be 0x210458c805b1125 0x2e343e7808f0a8a) (w 0x643a5810d04f6 0x1411289e704e2 0x54014805f0006 0x1d9400680170212)))))) (q (q (q (q (q (w 0x6600a800d00be 0xc13f83730061 0x3a00cc0290032 0x16e40b685df057e) (w 0x2d2c34082971036 0xc2b4802304e2 0xa4006801500be 0x62018c0190a2e)) (q (w 0x6601480310066 0x42c131831d0e09 0x291421987a1020e 0x215404081dd1496) (w 0x1ca44f3816500c6 0xc0a182ab09d6 0x5400380170032 0x2eda014c00d0b6a))) (q (q (w 0xe7c4f58937012a 0x1da43ba85450a82 0xc600a8005044a 0xc421b829300f9) (w 0xbe45a780290046 0x279c0a182ab0086 0x1cc43948003002e 0x5400380190e5a)) (q (w 0xe445514023801a 0x28fc0678aad1276 0x4340a18a4b0556 0x1cb42da80230e4a) (w 0x1cc400180170ad2 0x3400a80070032 0x1542a181388047 0xda415588af0996)))) (q (q (q (w 0x5c4f384630286 0x1c00c87310006 0x8c28b800d002a 0x50c57f82aa8053) (w 0x1cc401180290e4a 0x540038019002e 0x49c1564023801a 0x1d4250817d0b2a)) (q (w 0x5c4f380fd0556 0xc01182730e52 0x1c00c872d000a 0xa32014c00d002a) (w 0x1854010854503f6 0x1b143e781951692 0x1ca44f3810d0166 0x15cc1398591030e))) (q (q (w 0xc00a80070032 0xcba010c023001a 0xe7407c854703ea 0xa6c06085650c22) (w 0x1a9424882ab052e 0x77c019807304aa 0x61c01087250052 0x279c011857304e6)) (q (w 0x1ca40018005002e 0x3400a80070032 0x1621983288007 0x27da006c4fb0411) (w 0x8e200ac0030496 0x67400180150496 0x231c3c1884f058a 0x17421080371376))))) (q (q (q (q (w 0x8ec4c640158006 0xc01740178006 0xca40bd88d28033 0x16143b587c70866) (w 0x142415e4021853e 0xff401082050742 0x8b2010c0150c2e 0x2bec0988507041a)) (q (w 0x195c1ab88cf0e6e 0x23a2011c29f0ae6 0x8c100844b0846 0x1fac007876b0866) (w 0xa7c0108737016e 0x644f380150b0a 0x4a412887cc8043 0x98c134818d0eee))) (q (q (w 0x12fc0b087390cae 0xa7c2b989e7119e 0xd5c28b80238006 0x543f580b7001e) (w 0x9a416e85248053 0x77c15c89fb02e6 0x8c21984350a06 0xa42dc876b119e)) (q (w 0x3c1ab89e70b0a 0xa7c00a87eb016e 0x682010c0190042 0x22d2014c9e709f6) (w 0x103c0fe822f078e 0x36c21a857313ce 0xda401485730ed6 0xa64f381a10a06)))) (q (q (q (w 0x8cc11781291729 0x25540a788668063 0xc2019c573121e 0xb4c4f3862714c2) (w 0x29f2018c95301a6 0xde2c283bd11a2 0x1b201cc0030225 0x81401b802b0516)) (q (w 0xe41d0801510e6 0xc111402b8006 0xae010802b0073 0x1be201dc2dd16c5) (w 0xc4c00882f90a22 0x153416682c10ee6 0x156c04580030aae 0xbbc17483bd058a))) (q (q (w 0x1fac00780a90846 0xb12008c003016e 0x54022804914fa 0x1a2446888110cda) (w 0x6400a85850022 0x4601c802b0042 0xef200ac003123d 0x247c00840218846)) (q (w 0x143b540118006 0x5843918005853e 0x44147802f00ba 0x584081402b8006) (w 0x123c07b402f853e 0x64017805d032e 0x1ca44f3802b0d1a 0x1f22015c0030022)))))))) (q (q (q (q (q (q (w 0x1e2017c0030022 0x5a4286823f00d2 0x4402e85b5002e 0x1f5a01ec0030422) (w 0x1ddc06e81290b12 0x98c1348277031a 0x233c39c876b06ca 0x118414f872913ce)) (q (w 0x4439687270942 0x22f40c181528083 0xff42138801099a 0x4439687270082) (w 0xb0c39c40418006 0x1c9c00c803d0082 0xbc397802b053e 0x279c00887290e5a))) (q (q (w 0xbe00180e28057 0x8ea020c003040d 0xc09040438006 0x11e0018220808b) (w 0x1f2a025c0030495 0xc141404d8006 0x14e001828a80a3 0x12c202ac003051d)) (q (w 0xc061405b8006 0x18e00180e480bf 0x84202ec00300b9 0xc12340658006) (w 0x1a614f863e8007 0x1b624085b502cd 0x1740158257027e 0x1cc247873a80e7)))) (q (q (q (w 0x1ce01582570032 0x83203cc9db0b49 0x141c28287cd0cae 0x1c2b9829f0412) (w 0xc4a03dc13105a2 0xf2c24580a1009e 0x543ad82f9043e 0x123c03d85ef072e)) (q (w 0x1ce01580730032 0xd1c27f85e902f1 0xf407f407d87b2 0xf602e85b50c1e) (w 0x19402f850d02d1 0xf43a9405f8022 0x18400b811b00be 0x17412b84e50b6a))) (q (q (w 0x9a413b8144802f 0xf639c876b119e 0xf40e5812902a9 0x18614f874d00bf) (w 0x2c0c01e81a30291 0x233c27c84bf092e 0x11405f407f93ce 0x1284220881303aa)) (q (w 0x184040c56307de 0x1cc00b801913ce 0x41401740618056 0x72c094826302a2) (w 0x22e14f803d0e72 0x128414f807f0a9e 0x6439a873708c2 0x5c4f3800700c2))))) (q (q (q (q (w 0x1d4a030c02b00e6 0x45a03fc11b0102 0x2362a7854d10a2 0x142c03583071109) (w 0x11c06e406b8886 0x139c2cc834f117a 0x543a985e701a2 0x11e2a4854d01ae)) (q (w 0x11445e85f9005d 0x153c023806b011a 0x11600a87530ae6 0x5a4028825f01b1) (w 0x442f381330a1a 0x11e250806508c2 0xddc0a481bd01dd 0x110c170806b092e))) (q (q (w 0x118402280470a16 0x543a980190942 0x1fc008807900fe 0x54039802b002e) (w 0x27e40ea401780c2 0x116214804b0882 0x1104409805b03a9 0x11e3e9856308c2)) (q (w 0x1d8c01580070e76 0x5c03987510012 0x644b2808a8097 0x12c02e88670866) (w 0x1d8c003873b0ac6 0x5c3ab87510012 0x5e4f3802b00e6 0x3b2015c8d11119)))) (q (q (q (w 0x195c282807d03c2 0x12e2b988cf0ed6 0x1bc0258297058d 0x279c231805500ba) (w 0x1bfc00886f30df6 0x7a025c481002e 0x17200fc0170902 0x12c344801f0056)) (q (w 0x7e00b80110de6 0x1bfc00f80810df1 0x54380401f802e 0x4400f802b813e) (w 0x7d40174017802e 0x1c9c4578208803f 0x47c00981a68097 0x9d406280cb0027))) (q (q (w 0xae40f1808304ce 0x77c025800d1696 0xf1428b8011053e 0x1d9a025c019002e) (w 0x11c02540558016 0x2094333404780ba 0xc02025c29f0252 0x7fc0d38001023a)) (q (w 0x2d8c0f383e50a8e 0xd1c0b9862501f6 0x2d2c5b882b904d2 0x124425f85030866) (w 0x15a446785b90ed6 0xf1428b89e708c6 0x282c0ef829f0b0a 0x5c02385730032)))))) (q (q (q (w 0x400a87528003 0x5c02385731416 0x114c53681d280b7 0x1a6c22087b30fa6) (w 0x21bc02d80090b72 0x6428b81df0002 0x600b80470b0a 0x18a2023c10502ad)) (q (w 0x173c339802f0082 0x5c5a582630a2e 0x11c000829f0032 0x1cf400c801703be) (w 0x169c3cf40418002 0x3542b981a10052 0x118c00381970e52 0x5c00089e70022))) (q (q (w 0x25bc02783b28053 0x15cc1cb804b0f3e 0x9a405080a303ca 0x5c3ad89e704ee) (w 0x43fc80d50032 0x10400880290e5e 0xc44b783b2808f 0x9a413b80470096)) (q (w 0xe5c14f81e50782 0x1fe4397875b01aa 0x279c00880410052 0x5400b80190002) (w 0x3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15369420855),(1,990895284061184133),(2,968342646274056233),(3,8120885333),(4,2040039),(5,16913473660),(6,62129319632937),(7,14631420108),(8,1876181),(9,2150163224646119311756781083238420),(10,249),(11,15369420912),(12,40),(13,117656066588758),(14,959379982945329297),(15,12617809971),(16,14295908509),(17,4612190469419644149801),(21,117661972742198),(22,9150670545178659430520),(23,12617924772),(25,37783064393027074163810336),(26,139103523487799),(27,7859258831388044927030),(28,183),(29,2535581002109120070633542283280425),(30,37783064411067312673112110),(31,1196177),(33,16980091067),(34,139103724822685),(38,2039862),(40,12685000861),(41,14429692051),(42,16912449656),(44,16712081621),(46,2064508),(47,309518863655463425418134478889),(49,16979828876),(52,51130982072349),(53,132506654990471),(54,139104395911271),(55,8389451823),(58,309518863655463436963275046956),(59,125358620852356),(61,37783396479482788240089129),(65,126452159528988),(66,64077496113064433309638697),(67,990909024399188047),(68,68726389661775),(78,140752254001297),(79,963886880704634934),(83,16712081623),(84,14295793821),(90,16175022289),(91,1794261),(94,963870384137904182),(96,309517049676357134919712342044),(127,140752925180119),(139,9798992004),(145,563017030543646797),(146,1026915284114505769),(150,16980582615),(151,139103053660273),(154,56631627276335),(158,1139547061341569144),(159,132505513459798),(172,563017030409297997),(173,4612190477667524861974),(174,118205084131390),(176,56630687752233),(180,12483674284),(185,9445732833583627378721),(189,14430150813),(191,126458737123391),(192,4612194985665668923458),(198,33854018585804027250221100),(205,8053940326),(206,13892812935),(213,8389255236),(218,1080932088410931287),(234,127008492937348),(237,277332120254960645426268094510),(241,876630),(242,47834460708919),(245,2039848),(249,1117018609252900881),(256,4612163456067411869751),(257,7181353014),(262,18611443550924110667632491313517396009),(276,37782842847445657124610064),(277,16980353230),(299,8322211925),(320,1139536064412590180),(330,1153054010523730126),(334,14698602653),(365,20771479608898339994623588610886451244),(399,15053020595190753755202),(412,8389238854),(435,1842030525603495980),(440,17181688013),(470,116556286443604),(497,4501510013224797978668),(577,16980517077),(578,37782842978072038698663998),(583,118204412649513),(584,68727060684848),(611,14647106643980540108804),(639,8389492796),(746,122060555919507),(753,17180647517),(755,1117014217448464504),(759,14362280022),(775,140754468692183),(782,309517049860838085356178350126),(783,16846086206),(789,14610298737421724516418),(796,1085492869153300580),(828,14966300734),(924,37783064411067312673112124),(940,34088081924117),(942,68727060865041),(949,8389378110),(971,68727664713757),(972,16510542034),(973,1139528367697477686),(979,125358352932996),(985,1761478),(995,8389361724),(998,3691397158),(1001,15503909071),(1004,13221101638),(1010,76473782453516195873660961),(1024,8389492828),(1029,8855464076159572877366),(1032,68722228437009),(1034,55531511914516),(1038,1026920776303419446),(1041,121502813560914),(1072,1117014217918627960),(1075,8389378103),(1078,120960709157063),(1079,68723168116765),(1080,34087612162065),(1094,68725181480989),(1119,62129655570480),(1126,14295908485),(1127,8389509182),(1128,1135007172124975158),(1146,508963389520142377),(1155,463926291654434857),(1162,68727060865084),(1170,277330608654923736974124138512),(1173,1153043556102455364),(1177,68726255427661),(1189,68727664844845),(1207,2535563671855448907461402672087084),(1216,68725584339012),(1220,125358621474948),(1238,936845489248256133),(1241,999912377309855878),(1243,563012083211083824),(1267,67),(1283,8188182583),(1291,68727060881463),(1298,132506051117261),(1322,74961518311344329976946808),(1336,36876037950913222093062188),(1343,16980304085),(1392,116010960257179),(1430,13355491413),(1445,62126568210473),(1446,68726255476821),(1447,6912958551),(1457,62129655382057),(1483,8389492795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xa6240817f02b9 0x1be4018c04903a9 0x11040f9866d0052 0x5400080170032) (w 0xe400080110056 0x2d3449984848003 0x5e0da87628023 0x43a482810e95)) (q (w 0x1d1c03687328053 0x18e422c402b8002 0x16d43e9860f0456 0x1d1c01587410002) (w 0x43a580010e66 0xf1400a80288057 0x1400c40298056 0xae00087330052))) (q (q (w 0xa7c015805f0031 0x401487430e12 0x10601c86f68057 0x1daa015c0010056) (w 0x8e14f8023086e 0x104014802b0032 0x29fc39d40298002 0x1f32020c4830057)) (q (w 0x12fc0988135041a 0xa7c3b588cf06ca 0x11e01485731296 0x5443e68105003d) (w 0xf415982630252 0x11c00fc0330e72 0x6446784bf1296 0xa7c020805d0ae6)))) (q (q (q (w 0x4fa019c02913ce 0xae02e802b14fe 0x5ec37a83a1006d 0xac01c80378dea) (w 0x8ac14a402b8066 0x16d430780ff0fa6 0x19f422080308067 0x1d44022869910e2)) (q (w 0x6414f848f0066 0x1bfa018c01b00ba 0xc401980418072 0x17a00dc05d0036) (w 0x6c4f3829f000a 0x78c008400583c6 0x6ac4c0831e8023 0xa6c1b3881d1266))) (q (q (w 0x252c37980110542 0xe400081e30ae6 0x6c01589e7000a 0x7a002c0290032) (w 0x252c4f3829f00f6 0x640f1801b0ae6 0xac00287230052 0x6e01c809e8023)) (q (w 0x1601580050022 0x17409680330ec5 0x179c512800e8023 0xa7448387530fa6) (w 0x1ecc1788441014e 0xe844668988801f 0x9e444680010e5e 0x44053800f0d36))))) (q (q (q (q (w 0x1d8a007c0190052 0x1c02007c00f002a 0x17bc00780150072 0x18740604005800a) (w 0x48c0378b4f14e2 0x15cc4a58005000e 0xd4380400f8052 0x1741e280348023)) (q (w 0xe405e401f8002 0x1400fc3c5003e 0x8e01180048057 0x98c22880030f4d) (w 0x3c1f180750866 0x108c01080870ab6 0x15cc4a580bb0152 0x3e00080050052))) (q (q (w 0x2241e189250fb1 0xff4205840305f2 0x234440887c700ea 0x8c37d800f0d12) (w 0x142b9894b0b0a 0x6401580390052 0xce4315400f93ce 0x4a40a8810f098e)) (q (w 0x10d4134818d0792 0x281c0ad803d086e 0x58414f88670402 0xa400285731296) (w 0x279c00787290036 0x640158007078a 0x6640924007800a 0x406e8003005e)))) (q (q (q (w 0x3e1e2813c8007 0x2a43d3867908a1 0x6e000802d0846 0x1dc33f80671359) (w 0x21bc0ce81c903ba 0x1dac219845110c2 0x2dc00d869b016a 0x1400c800f00ba)) (q (w 0x6e0008007053e 0x15c52a806b022d 0x36406e80af02d2 0x68c41180510baa) (w 0x281c219843503b6 0x79434d829f0b5a 0xa41cb857302b2 0x6c39781610ea6))) (q (q (w 0x64007805d0e02 0x1e5c003871b000a 0x15cc380801b0e5e 0x1c002800f00ba) (w 0x401a40078072 0xe2ad8002801f 0x1a00dc1eb000d 0xd43cd402b80b2)) (q (w 0x214002402d8002 0x10cc49540318052 0xc41cb82d510ce 0x1c2b485b7000a) (w 0x2c02680290036 0x141e2802b005a 0x904003400b800e 0x8c00c40078016)))))) (q (q (q (q (q (w 0x1040038005002e 0x34002c015000e 0xbc0218ae0800f 0x156c012802700c6) (w 0xc243cc80491366 0x20c3e9856303aa 0x110400c87b3000e 0xe4a005c05d001e)) (q (w 0xfc43680630692 0x1ecc214805308a2 0x2c37a86890882 0x2e02e80050a2e) (w 0x3600080130e49 0x1f92009c8150e4d 0x1f4c097845106fa 0x9d4133800d0026))) (q (q (w 0x1d6415c81e30c3e 0x110414f8b4b00d2 0x1c00281df14fe 0x2c02e800f0032) (w 0x1ecc59686f28017 0x2c37b86f514fe 0x1f1a005c00100ba 0xe4a006c76b0bc6)) (q (w 0x133c03887410fa6 0x115c1b88b630452 0x640ef82b902e6 0x12fc28182770866) (w 0x285c467800d0ed6 0x414f80050a2e 0x1428b85850b72 0x1dac2f18800801b)))) (q (q (q (w 0xa7c0068733099e 0x145c00585850b72 0x1bca006c001000a 0x1404134827712de) (w 0x60427f80370a06 0x145c101880b1002 0x400589e7000a 0x1d02005c039001a)) (q (w 0x3600086f7000e 0xeb2005c0150015 0x2a003c6f3000e 0x5cc01d400f803e) (w 0x10d45a582b904d2 0x1dac24885030866 0xa7c00c81df119e 0x1428b85b90016))) (q (q (w 0x4e2b4800f0b0a 0x1d74336809d0039 0x13fc1fe826311a2 0x1bdc405809f1002) (w 0x2c1e289e70026 0x161400285170b72 0xe40008569001e 0x1d24004800c801f)) (q (w 0x64006c001001e 0x2c1e280108027 0x82000c001001e 0x9e434d84230006) (w 0x402a891504c6 0x1400c8013001e 0x22fc37c4001802a 0x140c28082da8007))))) (q (q (q (w 0x24544db801184ee 0x77c5cb89e70eb6 0x40038257099e 0x34002800b001e) (w 0x77c00140138032 0x40038257099e 0x34002800b001e 0xe00980090032)) (q (w 0x24544db819b0021 0x133c5cb800311ea 0x77c006800704ae 0x2c00280010032) (w 0x1c89e7001e 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h48 h52 h58 h59 h63 h64 h74 h75 h76 h79 h100 h108 h112 h122 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u112 (R u79 (R u76 Z810 76) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u68 := (R (R (R u76 (R (R Z613 u74 74) u75 75) 76) u80 80) u108 108)
  have u92 := (R (R (R u76 (R (R Z614 u74 74) u75 75) 76) u80 80) u108 108)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u4 := (R u68 Z141 68)
  have good : Claims4 f s2693902 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u57 Z1254 57),Z2336,Z3496⟩,⟨(R u1 Z414 1),Z1520,Z2594,Z3916⟩,⟨(R u85 (R u65 Z873 65) 85),Z1791,(R u63 Z2814 63),Z4062⟩,⟨(R u21 Z1078 21),(R u36 Z2023 36),(R u121 Z3150 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u1 Z44 1),(R u92 Z1325 92),(R u112 Z2367 112),Z3613⟩,⟨Z528,(R u63 (R u32 Z1562 32) 63),Z2674,Z3982⟩,⟨Z929,(R u101 Z1889 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4100⟩,⟨(R u85 Z1112 85),(R u121 Z2093 121),(R Z3210 u122 122),(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u92 (R u76 Z1430 76) 92),(R u112 (R u79 Z2415 79) 112),Z3752⟩,⟨Z675,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z4018⟩,⟨Z972,(R Z1931 u166 166),(R u57 Z2926 57),Z4141⟩,⟨(R u85 Z1168 85),(R (R Z2168 u74 74) u122 122),Z3320,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1496,(R u121 Z2516 121),Z3866⟩,⟨(R u79 Z765 79),Z1737,Z2777,Z4040⟩,⟨(R u92 Z1033 92),(R u37 Z1970 37),(R u121 Z3028 121),Z4159⟩,⟨Z1201,(R u37 Z2278 37),Z3428,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u121 Z1274 121),Z2348,Z3505⟩,⟨(R u65 Z449 65),Z1536,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3945⟩,⟨Z896,Z1811,Z2829,Z4087⟩,⟨(R u21 Z1083 21),(R u112 Z2046 112),Z3168,(R u21 Z1083 21)⟩⟩,⟨⟨(R u68 (R u65 Z65 65) 68),Z1355,(R u112 Z2371 112),Z3663⟩,⟨(R (R Z640 u5 5) u15 15),(R u79 Z1596 79),Z2680,Z3991⟩,⟨Z941,(R u101 Z1895 101),Z2893,Z4118⟩,⟨(R u21 Z1133 21),(R u121 Z2106 121),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 (R u68 Z178 68) 76),(R u92 (R u76 Z1440 76) 92),(R u112 Z2463 112),Z3773⟩,⟨Z685,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z4024⟩,⟨Z983,(R u101 Z1935 101),(R u121 Z2935 121),Z4145⟩,⟨Z1182,Z2188,Z3325,Z1182⟩⟩,⟨⟨(R u79 Z343 79),(R u32 Z1504 32),Z2560,Z3900⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),Z1758,Z2792,Z4045⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z1983 u167 167),Z3052,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1218,(R u37 Z2291 37),Z3449,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1288,(R Z2353 u48 48),Z3521⟩,⟨Z466,Z1546,Z2626,Z3953⟩,⟨Z901,(R (R (R u36 (R Z1841 u4 4) 36) u52 52) u164 164),Z2851,Z4092⟩,⟨(R u85 Z1104 85),(R u112 Z2057 112),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1104 85)⟩⟩,⟨⟨Z88,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2375,Z3670⟩,⟨(R u79 Z648 79),(R u32 Z1614 32),Z2691,Z4002⟩,⟨Z945,(R u101 (R Z1904 u69 69) 101),Z2906,Z4122⟩,⟨(R u21 Z1143 21),Z2135,Z3301,(R u21 Z1143 21)⟩⟩,⟨⟨Z284,(R u21 Z1462 21),(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3816⟩,⟨(R Z696 u142 142),(R u36 Z1724 36),Z2765,Z4029⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R u121 Z2939 121),Z4150⟩,⟨Z1192,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3412,Z1192⟩⟩,⟨⟨Z353,(R u32 Z1512 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3907⟩,⟨(R u32 Z791 32),Z1765,Z2797,Z4052⟩,⟨(R u85 Z1065 85),(R u101 Z1988 101),Z3105,(R u85 Z1065 85)⟩,⟨(R Z1229 u96 96),(R u101 Z2310 101),Z3472,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2361,Z3547⟩,⟨Z478,(R u32 Z1554 32),Z2643,Z3957⟩,⟨Z922,(R u37 Z1873 37),Z2862,Z4096⟩,⟨(R u85 Z1108 85),(R u57 Z2070 57),(R Z3205 u122 122),(R u85 Z1108 85)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u92 Z1422 92),(R (R Z2404 u15 15) u48 48),Z3742⟩,⟨(R Z669 u69 69),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2699 u100 100),Z4010⟩,⟨Z957,(R u37 Z1908 37),Z2911,Z4128⟩,⟨(R u85 Z1157 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3312 u96 96) u127 127),(R u85 Z1157 85)⟩⟩,⟨⟨Z291,(R u85 Z1484 85),(R u112 (R (R Z2487 u80 80) u108 108) 112),Z3823⟩,⟨(R (R Z720 u74 74) u80 80),(R u36 Z1728 36),Z2769,Z4034⟩,⟨(R u92 Z1020 92),(R u37 Z1959 37),(R u121 Z2943 121),Z4155⟩,⟨(R u32 Z1197 32),(R (R Z2220 u75 75) u108 108),Z3420,(R u32 Z1197 32)⟩⟩,⟨⟨(R Z403 u80 80),(R u32 Z1516 32),(R Z2589 u122 122),Z3912⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1773 36),Z2806,Z4058⟩,⟨(R u85 Z1073 85),(R u101 Z1998 101),(R u63 (R u57 Z3117 57) 63),(R u85 Z1073 85)⟩,⟨(R u57 Z1242 57),(R u101 Z2322 101),Z3489,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1256,Z2339,Z3500⟩,⟨(R u1 Z417 1),Z1525,Z2610,Z3942⟩,⟨(R u85 (R u65 Z875 65) 85),Z1808,(R u63 Z2815 63),Z4063⟩,⟨(R u21 Z1080 21),(R u36 Z2030 36),(R Z3155 u127 127),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1339 u74 74) u122 122),(R u112 Z2368 112),Z3635⟩,⟨Z532,(R u63 Z1566 63),Z2675,Z3984⟩,⟨Z930,(R u101 Z1890 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4114⟩,⟨Z1129,(R u121 Z2096 121),(R u63 Z3225 63),Z1129⟩⟩,⟨⟨(R u65 Z130 65),(R u92 (R u76 Z1434 76) 92),(R u112 (R u79 Z2417 79) 112),Z3756⟩,⟨Z681,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z4020⟩,⟨Z980,(R u101 Z1932 101),(R u57 Z2927 57),Z4142⟩,⟨(R u85 Z1169 85),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3321,(R u85 Z1169 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1500,Z2541,Z3868⟩,⟨(R u79 Z766 79),Z1755,Z2778,Z4042⟩,⟨(R u92 (R u68 Z1035 68) 92),(R u37 Z1971 37),(R u121 Z3039 121),Z4162⟩,⟨(R u32 Z1202 32),(R u37 Z2284 37),Z3430,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u121 Z1277 121),Z2349,Z3506⟩,⟨(R u65 Z450 65),Z1543,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3948⟩,⟨Z897,(R Z1813 u100 100),Z2838,Z4088⟩,⟨(R u21 Z1085 21),(R u112 Z2051 112),Z3178,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1358,Z2372,Z3665⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1601 u96 96) u127 127),Z2682,Z3992⟩,⟨Z942,(R u101 Z1896 101),Z2897,Z4119⟩,⟨(R u21 Z1140 21),(R u121 Z2109 121),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R u21 Z1140 21)⟩⟩,⟨⟨(R u76 (R u68 Z181 68) 76),(R (R u92 Z1442 92) u96 96),(R u112 Z2464 112),Z3774⟩,⟨Z687,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z4026⟩,⟨Z985,(R u101 Z1936 101),(R u121 Z2936 121),Z4146⟩,⟨(R u32 Z1187 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3326,(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 Z344 79),Z1506,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3901⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R Z1760 u100 100),Z2793,Z4046⟩,⟨(R u85 Z1060 85),(R u101 Z1985 101),(R u92 Z3087 92),(R u85 Z1060 85)⟩,⟨Z1221,(R Z2299 u173 173),Z3469,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1294,(R u112 Z2356 112),Z3522⟩,⟨Z469,(R Z1547 u96 96),Z2630,Z3954⟩,⟨Z903,(R (R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52) u164 164),(R Z2856 u127 127),Z4093⟩,⟨(R u85 Z1105 85),(R Z2060 u100 100),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2382,Z3689⟩,⟨Z651,(R u32 Z1620 32),(R Z2696 u100 100),Z4004⟩,⟨Z946,Z1905,Z2907,Z4125⟩,⟨(R u21 Z1144 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u112 Z3302 112),(R u21 Z1144 21)⟩⟩,⟨⟨Z287,(R Z1470 u157 157),(R u112 (R (R Z2484 u80 80) u108 108) 112),Z3817⟩,⟨Z717,(R u36 Z1725 36),Z2766,Z4030⟩,⟨(R (R (R (R Z1013 u4 4) u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u121 Z2940 121),Z4151⟩,⟨(R u32 Z1193 32),(R Z2217 u108 108),Z3415,(R u32 Z1193 32)⟩⟩,⟨⟨(R u68 Z385 68),(R u32 Z1513 32),Z2579,Z3908⟩,⟨(R (R (R Z799 u12 12) u15 15) u48 48),(R u36 Z1770 36),Z2798,Z4054⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u63 (R u57 Z3106 57) 63),(R u85 Z1066 85)⟩,⟨(R Z1230 u96 96),(R u101 Z2311 101),Z3473,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2362,Z3557⟩,⟨Z479,(R u63 (R u32 Z1557 32) 63),Z2644,Z3958⟩,⟨Z924,(R u37 Z1875 37),Z2863,Z4097⟩,⟨(R u85 Z1109 85),(R u57 Z2074 57),(R Z3206 u122 122),(R u85 Z1109 85)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),(R u92 (R u76 Z1423 76) 92),(R u112 Z2409 112),Z3746⟩,⟨Z671,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2700,Z4012⟩,⟨Z959,(R u37 Z1910 37),(R u57 Z2923 57),Z4129⟩,⟨(R u85 Z1159 85),(R (R Z2164 u108 108) u122 122),Z3317,(R u85 Z1159 85)⟩⟩,⟨⟨Z293,(R u85 Z1487 85),Z2488,Z3824⟩,⟨(R Z721 u80 80),Z1729,Z2770,Z4036⟩,⟨(R u68 Z1021 68),(R u37 Z1960 37),(R u121 Z2944 121),Z4156⟩,⟨Z1198,(R (R Z2221 u75 75) u108 108),Z3424,Z1198⟩⟩,⟨⟨Z406,Z1517,(R Z2591 u122 122),Z3913⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1774 36),(R u63 Z2811 63),Z4059⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2009,(R u63 (R u57 Z3118 57) 63),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u57 Z1245 57),Z2325,Z3491,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z1265 121),Z2346,Z3501⟩,⟨(R u1 Z420 1),Z1532,Z2613,Z3943⟩,⟨Z883,Z1809,(R u63 Z2823 63),Z4082⟩,⟨(R u21 Z1081 21),(R Z2035 u48 48),Z3158,(R u21 Z1081 21)⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),Z1341,(R u112 Z2369 112),Z3651⟩,⟨(R (R Z533 u12 12) u15 15),(R u63 Z1571 63),Z2677,Z3985⟩,⟨Z932,(R u101 Z1892 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4116⟩,⟨(R u21 Z1130 21),(R u121 Z2100 121),(R u63 Z3227 63),(R u21 Z1130 21)⟩⟩,⟨⟨(R u76 (R u68 Z172 68) 76),(R u92 Z1435 92),(R u79 Z2421 79),Z3765⟩,⟨Z683,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),Z4021⟩,⟨Z981,(R u101 Z1933 101),(R u57 Z2928 57),Z4143⟩,⟨(R u85 Z1170 85),Z2170,Z3322,(R u85 Z1170 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1501 32),Z2548,Z3896⟩,⟨(R u79 Z770 79),Z1756,Z2790,Z4043⟩,⟨(R u21 Z1044 21),(R u37 Z1972 37),(R u121 Z3040 121),Z4163⟩,⟨Z1205,(R u37 Z2287 37),Z3443,Z1205⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u121 Z1280 121),(R Z2350 u48 48),Z3517⟩,⟨(R (R Z455 u74 74) u75 75),Z1544,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3950⟩,⟨Z898,(R Z1814 u100 100),Z2839,Z4089⟩,⟨(R u21 Z1086 21),(R u112 Z2052 112),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2373,Z3666⟩,⟨(R u79 Z645 79),(R u32 Z1608 32),Z2684,Z3996⟩,⟨Z943,(R u101 Z1898 101),Z2903,Z4120⟩,⟨(R u21 Z1141 21),Z2112,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R u21 Z1141 21)⟩⟩,⟨⟨(R u76 (R u68 Z184 68) 76),(R u21 Z1449 21),(R u112 Z2469 112),Z3810⟩,⟨Z690,Z1712,Z2753,Z4027⟩,⟨Z989,(R u101 Z1937 101),(R u121 Z2937 121),Z4148⟩,⟨Z1189,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3327,Z1189⟩⟩,⟨⟨(R u79 Z346 79),Z1507,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3902⟩,⟨(R (R u79 Z774 79) u80 80),(R Z1761 u100 100),Z2794,Z4047⟩,⟨(R u85 Z1061 85),(R u101 Z1986 101),(R u92 Z3096 92),(R u85 Z1061 85)⟩,⟨Z1224,(R u101 Z2304 101),Z3470,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1296,(R u112 Z2358 112),Z3524⟩,⟨Z476,(R Z1548 u96 96),Z2641,Z3955⟩,⟨Z906,(R (R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52) u164 164),(R Z2858 u127 127),Z4094⟩,⟨(R u85 Z1106 85),Z2064,Z3186,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1374 92),(R u63 Z2394 63),Z3690⟩,⟨(R u79 Z656 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2697 u100 100),Z4007⟩,⟨Z954,(R u37 Z1906 37),Z2908,Z4126⟩,⟨(R Z1154 u151 151),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u112 Z3304 112),(R Z1154 u151 151)⟩⟩,⟨⟨Z288,(R u85 Z1475 85),(R u112 (R Z2485 u80 80) 112),Z3820⟩,⟨(R (R Z718 u74 74) u80 80),(R u36 Z1726 36),Z2767,Z4031⟩,⟨(R (R (R (R Z1014 u4 4) u28 28) u52 52) u148 148),Z1957,(R u121 Z2941 121),Z4152⟩,⟨Z1195,(R (R Z2218 u75 75) u108 108),Z3417,Z1195⟩⟩,⟨⟨(R u68 Z386 68),(R u32 Z1514 32),Z2586,Z3910⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1771 36),Z2802,Z4055⟩,⟨(R u85 Z1068 85),(R u101 Z1996 101),(R u57 Z3111 57),(R u85 Z1068 85)⟩,⟨Z1235,(R u101 Z2317 101),Z3475,Z1235⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2365,Z3560⟩,⟨(R Z480 u12 12),(R u32 Z1558 32),Z2645,Z3959⟩,⟨Z925,(R u37 Z1879 37),Z2869,Z4098⟩,⟨(R u85 Z1110 85),(R u57 Z2076 57),(R Z3207 u122 122),(R u85 Z1110 85)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u92 Z1424 92),(R u112 (R u79 Z2412 79) 112),Z3747⟩,⟨Z672,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z4014⟩,⟨Z962,(R u37 Z1911 37),(R u57 Z2924 57),Z4130⟩,⟨(R u85 Z1166 85),(R (R (R Z2166 u74 74) u108 108) u122 122),Z3318,(R u85 Z1166 85)⟩⟩,⟨⟨(R Z294 u69 69),(R u85 Z1490 85),(R u57 Z2490 57),Z3825⟩,⟨(R (R Z723 u74 74) u80 80),Z1730,Z2771,Z4037⟩,⟨(R u92 (R u68 Z1023 68) 92),(R u37 Z1961 37),(R (R u121 Z2945 121) u122 122),Z4157⟩,⟨(R u32 Z1199 32),(R Z2222 u75 75),Z3425,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z408 1),Z1518,(R Z2592 u122 122),Z3914⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,Z2812,Z4060⟩,⟨Z1076,Z2011,(R u121 Z3137 121),Z1076⟩,⟨(R u57 Z1248 57),Z2329,Z3493,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1271 121),Z2347,Z3503⟩,⟨(R Z429 u137 137),Z1533,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3944⟩,⟨Z894,Z1810,(R u63 Z2824 63),Z4084⟩,⟨(R u21 Z1082 21),(R u112 Z2045 112),Z3166,(R u21 Z1082 21)⟩⟩,⟨⟨(R u68 (R u65 Z64 65) 68),Z1352,(R u112 Z2370 112),Z3661⟩,⟨(R (R Z534 u12 12) u15 15),(R u79 Z1591 79),Z2678,Z3986⟩,⟨Z936,(R u101 Z1894 101),Z2887,Z4117⟩,⟨(R u21 Z1131 21),(R u121 Z2102 121),(R u63 Z3231 63),(R u21 Z1131 21)⟩⟩,⟨⟨(R u76 (R u68 Z175 68) 76),(R u92 (R u76 Z1436 76) 92),(R u79 Z2426 79),Z3769⟩,⟨Z684,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z4023⟩,⟨Z982,(R u101 Z1934 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4144⟩,⟨(R u85 Z1171 85),Z2183,Z3323,(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z335 79),(R u32 Z1503 32),Z2551,Z3899⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),Z1757,Z2791,Z4044⟩,⟨(R u21 Z1046 21),(R u37 Z1974 37),(R u121 Z3041 121),Z4165⟩,⟨Z1215,(R u37 Z2290 37),Z3446,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1282,(R Z2351 u48 48),Z3519⟩,⟨Z465,Z1545,Z2625,Z3951⟩,⟨Z899,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2842,Z4090⟩,⟨(R u85 Z1103 85),Z2053,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2374,Z3668⟩,⟨(R u79 Z647 79),(R u32 Z1609 32),Z2686,Z3998⟩,⟨Z944,(R u101 Z1901 101),Z2904,Z4121⟩,⟨(R u21 Z1142 21),Z2117,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u21 Z1142 21)⟩⟩,⟨⟨(R (R u68 Z190 68) u100 100),(R u21 Z1458 21),(R u112 (R Z2482 u108 108) 112),Z3811⟩,⟨(R Z692 u142 142),(R u36 Z1723 36),Z2764,Z4028⟩,⟨Z990,(R u101 Z1938 101),(R u121 Z2938 121),Z4149⟩,⟨(R u32 Z1191 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3328,(R u32 Z1191 32)⟩⟩,⟨⟨(R Z349 u69 69),(R u32 Z1511 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3905⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R Z1762 u100 100),Z2796,Z4048⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),(R (R Z3099 u108 108) u122 122),(R u85 Z1064 85)⟩,⟨Z1227,(R u101 Z2307 101),Z3471,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1305,(R u112 Z2359 112),Z3525⟩,⟨Z477,Z1553,Z2642,Z3956⟩,⟨Z908,(R (R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52) u164 164),Z2859,Z4095⟩,⟨(R u85 Z1107 85),(R u57 Z2067 57),Z3199,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1393 u75 75),(R u63 Z2399 63),Z3694⟩,⟨(R u79 Z657 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2698 u100 100),Z4008⟩,⟨Z956,(R u37 Z1907 37),Z2909,Z4127⟩,⟨(R u85 Z1156 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u112 Z3307 112),(R u85 Z1156 85)⟩⟩,⟨⟨Z290,(R u85 Z1481 85),(R u112 (R (R Z2486 u80 80) u108 108) 112),Z3821⟩,⟨(R (R Z719 u74 74) u80 80),(R u36 Z1727 36),Z2768,Z4032⟩,⟨(R (R (R (R Z1015 u4 4) u28 28) u52 52) u148 148),Z1958,(R u121 Z2942 121),Z4154⟩,⟨(R u32 Z1196 32),(R (R Z2219 u75 75) u108 108),Z3418,(R u32 Z1196 32)⟩⟩,⟨⟨(R u68 Z392 68),(R u32 Z1515 32),(R Z2588 u122 122),Z3911⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1772 36),Z2803,Z4057⟩,⟨(R u85 Z1069 85),(R u101 Z1997 101),(R u57 Z3112 57),(R u85 Z1069 85)⟩,⟨(R u57 Z1239 57),(R u101 Z2320 101),Z3488,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u112 Z2366 112),Z3602⟩,⟨(R Z481 u12 12),(R u63 (R u32 Z1560 32) 63),Z2646,Z3981⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4099⟩,⟨(R u85 Z1111 85),(R u57 Z2080 57),(R Z3209 u122 122),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u92 (R u76 Z1428 76) 92),(R u112 Z2413 112),Z3749⟩,⟨Z674,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z4017⟩,⟨Z971,(R u37 Z1913 37),(R u57 Z2925 57),Z4131⟩,⟨(R u85 Z1167 85),(R (R (R Z2167 u74 74) u108 108) u122 122),Z3319,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1493 85),Z2511,Z3854⟩,⟨(R u79 Z764 79),Z1732,Z2776,Z4039⟩,⟨(R u92 Z1026 92),(R u37 Z1969 37),(R u121 Z3027 121),Z4158⟩,⟨(R u32 Z1200 32),Z2276,Z3427,(R u32 Z1200 32)⟩⟩,⟨⟨(R u1 Z411 1),Z1519,(R Z2593 u122 122),Z3915⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,Z2813,Z4061⟩,⟨(R u21 Z1077 21),(R u36 Z2017 36),(R u121 Z3138 121),(R u21 Z1077 21)⟩,⟨(R u57 Z1251 57),Z2335,Z3495,(R u57 Z1251 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
