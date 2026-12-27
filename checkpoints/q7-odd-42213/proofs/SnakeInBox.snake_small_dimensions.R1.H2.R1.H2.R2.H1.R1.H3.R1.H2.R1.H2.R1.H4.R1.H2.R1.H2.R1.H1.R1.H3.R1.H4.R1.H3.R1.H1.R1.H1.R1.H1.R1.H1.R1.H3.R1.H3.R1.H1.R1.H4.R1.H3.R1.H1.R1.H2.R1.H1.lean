import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2752319 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532067) (lf 123159329751244) (lf 3244321)) (node (lf 112709673787525) (lf 29140480991253) (lf 53332555817045) (lf 9663963152)) (node (lf 14563860629) (lf 103916332548268) (lf 128108608643271) (lf 15771959336)) (node (lf 88253503491431971867082756) (lf 4698177544) (lf 141303956185305) (lf 16913301604))) (node (node (lf 1089541) (lf 12684992653) (lf 51132995510293) (lf 3326251)) (node (lf 7674638256168252850312) (lf 1499191) (lf 1008927827197329612) (lf 11274616860)) (node (lf 972878684649324680) (lf 4161241120) (lf 128108541542568) (lf 116560447045686)) (node (lf 30239724216359) (lf 1925339) (lf 141304224653533) (lf 30239724216359))) (node (node (lf 7231862348606289805445) (lf 12819226767) (lf 47834259308566) (lf 3342675)) (node (lf 46732801122309) (lf 12416639157) (lf 141302345441441) (lf 12080930868)) (node (lf 87971266216078) (lf 5704818693) (lf 139104127590605) (lf 1925187)) (node (lf 127005875298439) (lf 13758931085) (lf 17249050849) (lf 127005875298439))) (node (node (lf 13356032135) (lf 97318457409704) (lf 136904298930389) (lf 3195245)) (node (lf 12282159251) (lf 12819341499) (lf 59380406698020) (lf 1925155)) (node (lf 303139) (lf 6912925767) (lf 7382859856) (lf 125358687682646)) (node (lf 128105521160329) (lf 16040714383) (lf 3211529) (lf 128105521160329)))) (node (node (node (lf 286739) (lf 3288703013) (lf 6107603027) (lf 3309861)) (node (lf 11745239183) (lf 29140413874196) (lf 53332555767837) (lf 100065222246416)) (node (lf 12416376969) (lf 4228309039) (lf 127008828350631) (lf 12080144436)) (node (lf 95119098552453) (lf 745549) (lf 140754200363192) (lf 16913317990))) (node (node (lf 2483200005) (lf 4228259887) (lf 50583239688212) (lf 3350935)) (node (lf 3422740499) (lf 34638307581975) (lf 1576312652513886286) (lf 14227767324)) (node (lf 12550627475) (lf 565315) (lf 893035) (lf 126456051843126)) (node (lf 56628540203047) (lf 6241787981) (lf 1153060609606910172) (lf 56628540203047))) (node (node (lf 4764803079) (lf 1450033) (lf 118211661586583) (lf 3342685)) (node (lf 14295408787) (lf 16711622839) (lf 1153045214430625952) (lf 1597475)) (node (lf 104463940632718) (lf 97926681115943859833552900) (lf 1067481769849749676) (lf 16644595832)) (node (lf 1384489) (lf 5436465223) (lf 3162371) (lf 1384489))) (node (node (lf 2751537157) (lf 3557187603) (lf 1117015867454570708) (lf 3211631)) (node (lf 1761431) (lf 16845856923) (lf 1062977070778040516) (lf 2064419)) (node (lf 1351843) (lf 98531217821735768159698950) (lf 811091) (lf 136353804124246)) (node (lf 8560118009301034107016) (lf 6510223439) (lf 3178773) (lf 8560118009301034107016)))) (node (node (node (lf 1335429) (lf 7315365933) (lf 102157552558725185994768402) (lf 3260711)) (node (lf 13892968591) (lf 103916265447589) (lf 12839352759550854397980) (lf 123154966773776)) (node (lf 14563844233) (lf 1564859) (lf 1044962122311188646) (lf 123157382692916)) (node (lf 125905424130181) (lf 1695949) (lf 8255135803) (lf 16913465464))) (node (node (lf 10000343173) (lf 7449600047) (lf 972894631594852500) (lf 3211591)) (node (lf 7748434236364146507923) (lf 34088551759894) (lf 53332690051105) (lf 15435874332)) (node (lf 51131384569883) (lf 1614019) (lf 1941739) (lf 16912924726)) (node (lf 88859811120685952352403462) (lf 7315628109) (lf 1153060608667254972) (lf 88859811120685952352403462))) (node (node (lf 9597689991) (lf 3288703017) (lf 118761685827734) (lf 3293535)) (node (lf 14295670933) (lf 16711622825) (lf 6913040483) (lf 14228414548)) (node (lf 6509830173) (lf 125908377182341) (lf 7449927727) (lf 123159530176596)) (node (lf 26391030841380) (lf 7449731143) (lf 3227907) (lf 26391030841380))) (node (node (lf 92918464454791) (lf 12282405043) (lf 8255152219) (lf 3342703)) (node (lf 14429642899) (lf 33539064504349) (lf 1062977070777794724) (lf 11274838056)) (node (lf 1351717) (lf 1035945575865442498) (lf 2056419) (lf 15033262176)) (node (lf 483375) (lf 6510223437) (lf 3326229) (lf 483375)))) (node (node (node (lf 1597575) (lf 15906250925) (lf 14698602707) (lf 3195179)) (node (lf 114908697059465) (lf 846777897163571348) (lf 123709890928845) (lf 136349106503696)) (node (lf 14564139145) (lf 4228358177) (lf 128108608659625) (lf 15772057652)) (node (lf 6641602578041397330052) (lf 1695939) (lf 2056411) (lf 6641602578041397330052))) (node (node (lf 13221601413) (lf 16040468655) (lf 52232641470535) (lf 3260747)) (node (lf 46732801122323) (lf 828762948696850582) (lf 53332622835744) (lf 2064412)) (node (lf 51131384602653) (lf 1613893) (lf 1941613) (lf 14362894422)) (node (lf 100616656707719) (lf 15906513101) (lf 17181917374) (lf 100616656707719))) (node (node (lf 11208351879) (lf 3288670225) (lf 14564384981) (lf 3228003)) (node (lf 47832446984199) (lf 8254890043) (lf 59930162520101) (lf 15033720928)) (node (lf 1843361) (lf 1630279) (lf 16040714415) (lf 15772319828)) (node (lf 128104447402149) (lf 16040730831) (lf 3318163) (lf 128104447402149))) (node (node (lf 11342585993) (lf 12282388627) (lf 14832853147) (lf 3277179)) (node (lf 14429905047) (lf 33538661785629) (lf 60480052543558) (lf 123156577386536)) (node (lf 55528894308389) (lf 4765294601) (lf 1859763) (lf 126459138850916)) (node (lf 1417379) (lf 663569) (lf 3326231) (lf 1417379))))) (node (node (node (node (lf 155653) (lf 1925307) (lf 114912791199888) (lf 3178789)) (node (lf 112161729912964) (lf 33538661720085) (lf 53332555816989) (lf 10939924496)) (node (lf 10805764233) (lf 138551150198956) (lf 131407277777095) (lf 136350717116456)) (node (lf 88255274378863047984037892) (lf 5369282568) (lf 141303956185273) (lf 15435915366))) (node (node (lf 1409359877) (lf 15906349229) (lf 50583239802948) (lf 3309875)) (node (lf 7674638256168252833928) (lf 34638307680295) (lf 1135030266232520908) (lf 12080021532)) (node (lf 972878685320429704) (lf 34088887386144) (lf 136355080093864) (lf 117659958689846)) (node (lf 30239321546759) (lf 1053962173398220994) (lf 141304224653501) (lf 30239321546759))) (node (node (lf 1105927) (lf 16040583343) (lf 51682885550102) (lf 3178845)) (node (lf 10182836931262867980292) (lf 136901614297269) (lf 1153045214430691536) (lf 12214255651)) (node (lf 104464343318678) (lf 6778560517) (lf 139104127590573) (lf 1597547)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 17249018081) (lf 6715398561535624495238))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 15101272277) (lf 3244397)) (node (lf 14429642899) (lf 12685107355) (lf 55531914428452) (lf 1335403)) (node (lf 319523) (lf 5839052807) (lf 7382859824) (lf 126458199326806)) (node (lf 6789194545579406164104) (lf 1712209) (lf 3227913) (lf 6789194545579406164104)))) (node (node (node (lf 9518817198302440767492) (lf 7315267629) (lf 5704933395) (lf 3326245)) (node (lf 13892722831) (lf 32988905898004) (lf 53332555702301) (lf 13087408144)) (node (lf 14563860617) (lf 1432179320012849198) (lf 131407143297191) (lf 13087703092)) (node (lf 125905692598437) (lf 745551) (lf 140754200232120) (lf 16643981419))) (node (node (lf 4630683653) (lf 7449485359) (lf 121510330671253) (lf 3178821)) (node (lf 3025491222364862709779) (lf 34088551858214) (lf 1576312102422495310) (lf 14362001436)) (node (lf 14698111123) (lf 581699) (lf 909419) (lf 12214689846)) (node (lf 56628540137479) (lf 7315529805) (lf 1153060609606910140) (lf 56628540137479))) (node (node (lf 2617434119) (lf 3288719401) (lf 118761685926086) (lf 3211615)) (node (lf 117110136283283) (lf 12416622761) (lf 1153045214162190496) (lf 1335363)) (node (lf 1318945) (lf 125908377247941) (lf 1135037413930401964) (lf 2064451)) (node (lf 26940786663461) (lf 6376005711) (lf 3187075) (lf 26940786663461))) (node (node (lf 2751602697) (lf 3959873587) (lf 1794139) (lf 3244399)) (node (lf 12282159239) (lf 1548349) (lf 1062977070778040484) (lf 2064547)) (node (lf 1368227) (lf 127008023109831) (lf 811059) (lf 16913186902)) (node (lf 385069) (lf 53331750412305) (lf 3195157) (lf 385069)))) (node (node (node (lf 1597573) (lf 11879686309) (lf 14430150867) (lf 3309863)) (node (lf 927837190414786694) (lf 101716973625493) (lf 123709890978005) (lf 125353990062096)) (node (lf 14564139157) (lf 12819292335) (lf 1071984270166769830) (lf 125356405981236)) (node (lf 99517413499013) (lf 1679555) (lf 1702428286225432634) (lf 99517413499013))) (node (node (lf 11074084997) (lf 11879702695) (lf 990909030104334484) (lf 3162443)) (node (lf 1220629) (lf 100617327796375) (lf 53332689952801) (lf 876572)) (node (lf 18143888187405) (lf 1630403) (lf 1958123) (lf 14227767363)) (node (lf 100617059377319) (lf 3984911095072614285324) (lf 17248936127) (lf 100617059377319))) (node (node (lf 10134560903) (lf 401453) (lf 118211594469526) (lf 3318163)) (node (lf 117110136283269) (lf 1116994424628740264) (lf 106993846205060452603936802) (lf 14362001443)) (node (lf 6509830161) (lf 1026937276964839618) (lf 13503516619794991923246) (lf 125358553464916)) (node (lf 22542538801160) (lf 5302181903) (lf 3252619) (lf 22542538801160))) (node (node (lf 11342520455) (lf 12550840499) (lf 6376087635) (lf 3252619)) (node (lf 118209782145171) (lf 4094074925) (lf 1892455) (lf 13087604776)) (node (lf 29140078370853) (lf 963883583311200390) (lf 2056403) (lf 15772418144)) (node (lf 876603) (lf 53331750395921) (lf 3211543) (lf 876603)))) (node (node (node (lf 1335443) (lf 12684992677) (lf 14430134419) (lf 3244331)) (node (lf 6493974569610265067656) (lf 828761849185206420) (lf 139103322218709) (lf 16912613392)) (node (lf 828750302433935496) (lf 4228259873) (lf 136904835915945) (lf 136351522422836)) (node (lf 8412526040113757855906) (lf 1794255) (lf 2056379) (lf 8412526040113757855906))) (node (node (lf 11074183301) (lf 12819226791) (lf 52232641372183) (lf 3293515)) (node (lf 29139004465157) (lf 855785096552431766) (lf 53332488618016) (lf 11274616867)) (node (lf 51131384569877) (lf 5704884293) (lf 7315693645) (lf 15033172035)) (node (lf 127005875314855) (lf 14027432077) (lf 17181819070) (lf 127005875314855))) (node (node (lf 13355835527) (lf 401425) (lf 136904298930391) (lf 3309923)) (node (lf 1252030384766599174) (lf 4228341811) (lf 55531981545509) (lf 15302156388)) (node (lf 15100813457) (lf 5839118407) (lf 1076488969238724782) (lf 136353669906516)) (node (lf 101716705222823) (lf 14027448463) (lf 3326211) (lf 101716705222823))) (node (node (lf 756683911430455428) (lf 6863008549520194945170) (lf 14698569883) (lf 3309947)) (node (lf 118209782145159) (lf 11658617006051033448476) (lf 60480052543526) (lf 125355600674856)) (node (lf 55528088969221) (lf 5436399625) (lf 1728691) (lf 15301697636)) (node (lf 1532077) (lf 6510223377) (lf 3326235) (lf 1532077))))) (node (node (node (node (lf 155655) (lf 1053944579064430754) (lf 1728595) (lf 3195173)) (node (lf 1171471) (lf 32988906012708) (lf 51133398294557) (lf 92368640737296)) (node (lf 12416458903) (lf 1564735) (lf 131407277777063) (lf 16912810024)) (node (lf 88255274414894044026257412) (lf 5369266184) (lf 141303956054201) (lf 15772467302))) (node (node (lf 2483101701) (lf 15906218125) (lf 50583239802900) (lf 3178813)) (node (lf 1543675923) (lf 34638307680279) (lf 53332690034775) (lf 12214255644)) (node (lf 972878685320413320) (lf 4161142816) (lf 136355080077480) (lf 123157516910646)) (node (lf 56628540153895) (lf 1679437) (lf 141304224522429) (lf 56628540153895))) (node (node (lf 1543577607) (lf 16040452239) (lf 119311441748119) (lf 3244381)) (node (lf 10182981046450943836164) (lf 12416639145) (lf 1013430876934635680) (lf 12215148598)) (node (lf 104464343318670) (lf 55531042086981) (lf 130307497500845) (lf 1925315)) (node (lf 8486322024707362447522) (lf 15906480269) (lf 141304224751841) (lf 8486322024707362447522))) (node (node (lf 1122313) (lf 3691421747) (lf 16711885013) (lf 3309933)) (node (lf 1237127) (lf 12819325083) (lf 59380406452260) (lf 1925283)) (node (lf 417827) (lf 56630687948871) (lf 7382630448) (lf 14362173526)) (node (lf 8560118005452542083208) (lf 6510223439) (lf 3293449) (lf 8560118005452542083208)))) (node (node (node (lf 1106053) (lf 4094009381) (lf 6107619411) (lf 3211559)) (node (lf 11745222791) (lf 101716973740197) (lf 51132995575837) (lf 116557896908816)) (node (lf 12416458901) (lf 12819325111) (lf 1071984270166999238) (lf 116560312827956)) (node (lf 99517145063557) (lf 876635) (lf 136904768684216) (lf 2064491))) (node (node (lf 4630814725) (lf 4228243495) (lf 990910679573217476) (lf 3227973)) (node (lf 10134659219) (lf 34088551858198) (lf 1843297) (lf 15033171996)) (node (lf 14698373275) (lf 680003) (lf 876643) (lf 15772074038)) (node (lf 88858040197222780681601030) (lf 6241755205) (lf 1153060609606779068) (lf 88858040197222780681601030))) (node (node (lf 4764917767) (lf 3288719401) (lf 118761685926038) (lf 3244383)) (node (lf 12147925125) (lf 136901614280873) (lf 9445746396616225063072) (lf 1597603)) (node (lf 2214830097) (lf 117111747289221) (lf 1957999) (lf 2064579)) (node (lf 22542605918217) (lf 7449747535) (lf 3195139) (lf 22542605918217))) (node (node (lf 9740061023700435124228) (lf 3691405331) (lf 6376104027) (lf 3285391)) (node (lf 14429642887) (lf 4094124085) (lf 1044961022799544484) (lf 98967321215016)) (node (lf 1466531) (lf 118211393151111) (lf 679987) (lf 125359358771296)) (node (lf 483373) (lf 6510223437) (lf 3227925) (lf 483373)))) (node (node (node (lf 1204359) (lf 12685025453) (lf 14698586323) (lf 3326247)) (node (lf 2951695242168969052168) (lf 103915996881045) (lf 139103322218715) (lf 126453501706256)) (node (lf 12416458889) (lf 1564855) (lf 1071983720075411622) (lf 126455917625396)) (node (lf 125906229502117) (lf 1794253) (lf 2072827) (lf 125906229502117))) (node (node (lf 13221568645) (lf 12819243183) (lf 990910679573102740) (lf 3195211)) (node (lf 29139004465171) (lf 855785096552530086) (lf 53332622934096) (lf 1925148)) (node (lf 33537319477269) (lf 1728707) (lf 1925347) (lf 14228676692)) (node (lf 96218610196615) (lf 14027432133) (lf 17181917422) (lf 96218610196615))) (node (node (lf 11208302727) (lf 3288670225) (lf 123709622509781) (lf 3342687)) (node (lf 1237015) (lf 1531963) (lf 15504023779) (lf 14362632278)) (node (lf 1297089471455658000) (lf 954875284410613892) (lf 16040911055) (lf 126458065109076)) (node (lf 26391030841352) (lf 7449862223) (lf 3260675) (lf 26391030841352))) (node (node (lf 9731907717) (lf 12148170899) (lf 8255168603) (lf 3187075)) (node (lf 12282159239) (lf 4094074909) (lf 56631493189671) (lf 116559507521576)) (node (lf 55528357437477) (lf 1035941177349128326) (lf 2056371) (lf 136354475212896)) (node (lf 10994736881380318609442) (lf 794705) (lf 3277079) (lf 10994736881380318609442)))) (node (node (node (lf 1597587) (lf 11611185293) (lf 8043744303020015894674) (lf 3260715)) (node (lf 7674566190327676371080) (lf 846776247694688404) (lf 139103322218701) (lf 286748)) (node (lf 972865490509791368) (lf 4094042145) (lf 136904835899561) (lf 16912908340)) (node (lf 8412490009117514285188) (lf 1925327) (lf 141304224768237) (lf 8412490009117514285188))) (node (node (lf 13221666949) (lf 11745419407) (lf 51682885648454) (lf 3342667)) (node (lf 46731190509573) (lf 855784546461073558) (lf 141302345474265) (lf 11275624488)) (node (lf 51131384569869) (lf 6778626117) (lf 7315693613) (lf 15033983072)) (node (lf 127004935774343) (lf 14832738501) (lf 16779165886) (lf 127004935774343))) (node (node (lf 11208417415) (lf 97318524493969) (lf 15101272279) (lf 3342691)) (node (lf 1252047976952643590) (lf 4228341787) (lf 59930162274341) (lf 15436374118)) (node (lf 15100813457) (lf 6912860231) (lf 7449747505) (lf 16913170516)) (node (lf 128104984289445) (lf 16040714439) (lf 3350935) (lf 128104984289445))) (node (node (lf 9887652997286160605188) (lf 1482805) (lf 1126020867820241050) (lf 3342715)) (node (lf 10805764245) (lf 139100906021045) (lf 56631426072614) (lf 126455112319016)) (node (lf 55528894341157) (lf 5436383241) (lf 137454121795762) (lf 15772450916)) (node (lf 1925293) (lf 123709085573265) (lf 3178785) (lf 1925293))))) (node (node (node (node (lf 286727) (lf 1417261) (lf 5839167571) (lf 3227941)) (node (lf 9731956871) (lf 32988906012692) (lf 53332555767885) (lf 98965710602256)) (node (lf 14563942551) (lf 4228341815) (lf 128108608413863) (lf 100067638165556)) (node (lf 99517413531813) (lf 647245) (lf 140754200363224) (lf 136354877866086))) (node (node (lf 4630585349) (lf 3288719399) (lf 46734747664404) (lf 3326271)) (node (lf 3422724115) (lf 30239992635415) (lf 53332690001999) (lf 1597468)) (node (lf 1270064576834273307) (lf 4026925088) (lf 1925227) (lf 125356540198966)) (node (lf 56627600613383) (lf 5436448837) (lf 139104127525053) (lf 56627600613383))) (node (node (lf 2617319431) (lf 8781505959783715618958) (lf 119311441649815) (lf 3277149)) (node (lf 12147925139) (lf 136901614297257) (lf 1153045214430691488) (lf 548899)) (node (lf 104464343285902) (lf 55531042021381) (lf 139104127393965) (lf 16643981379)) (node (lf 8486285992611741450374) (lf 1695823) (lf 141304157634784) (lf 8486285992611741450374))) (node (node (lf 2751537159) (lf 3959857203) (lf 16711950553) (lf 3342701)) (node (lf 1499287) (lf 12550824091) (lf 128108474179749) (lf 16644333688)) (node (lf 811043) (lf 56630687883271) (lf 7248412720) (lf 15772336214)) (node (lf 8560118009301034123400) (lf 663631) (lf 3178765) (lf 8560118009301034123400)))) (node (node (node (lf 1204357) (lf 7315234853) (lf 5839151123) (lf 3227943)) (node (lf 13892706439) (lf 103915996995749) (lf 12839366271999406604316) (lf 117657408552976)) (node (lf 14563942549) (lf 12819325111) (lf 1071984270166999206) (lf 117659824472116)) (node (lf 125906229469349) (lf 12175328519692063703106) (lf 2056315) (lf 2064619))) (node (node (lf 9463472261) (lf 7449468967) (lf 990910679573217428) (lf 3293509)) (node (lf 14161240211) (lf 30239925518358) (lf 53332690051153) (lf 15301640220)) (node (lf 119859250946194) (lf 811075) (lf 1007723) (lf 136351656640566)) (node (lf 88859811084653856798556166) (lf 7315497029) (lf 1139548160517701820) (lf 88859811084653856798556166))) (node (node (lf 4765048839) (lf 401455) (lf 972895731106496662) (lf 3277151)) (node (lf 14295408773) (lf 16711622837) (lf 1859683) (lf 14227767331)) (node (lf 53328528777233) (lf 125907840311429) (lf 7449927759) (lf 117661971955796)) (node (lf 26940786647049) (lf 6375989319) (lf 3219847) (lf 26940786647049))) (node (node (lf 9731907719) (lf 92484965266054652776169490) (lf 6241869907) (lf 3309935)) (node (lf 14429905047) (lf 4094124061) (lf 1062975421309026468) (lf 100066832859176)) (node (lf 1859747) (lf 127008023044231) (lf 67076786634802) (lf 126458870415456)) (node (lf 876589) (lf 663629) (lf 3293461) (lf 876589)))) (node (node (node (lf 1335431) (lf 11879686285) (lf 14295916691) (lf 3162411)) (node (lf 2951695242168969035784) (lf 846777897163571364) (lf 139103053766869) (lf 15771762704)) (node (lf 14563942537) (lf 1564847) (lf 136904835916005) (lf 12080472116)) (node (lf 125906229436549) (lf 1925325) (lf 16980599003) (lf 125906229436549))) (node (node (lf 11074117765) (lf 11879702671) (lf 1761367) (lf 3244363)) (node (lf 46731190509587) (lf 855785096552530070) (lf 53332622934048) (lf 16643981340)) (node (lf 51129505521685) (lf 1859779) (lf 2056427) (lf 14362001475)) (node (lf 127005338443943) (lf 14832771277) (lf 140754267521214) (lf 127005338443943))) (node (node (lf 13355786375) (lf 401449) (lf 136903762043093) (lf 3162467)) (node (lf 47832446984211) (lf 4094124083) (lf 1876069) (lf 15033172003)) (node (lf 1319057) (lf 1026932878448541828) (lf 16040911023) (lf 14227955796)) (node (lf 26391030824968) (lf 14027448519) (lf 3293443) (lf 26391030824968))) (node (node (lf 11342520453) (lf 12550856883) (lf 16846135515) (lf 3219847)) (node (lf 14429642887) (lf 4094009373) (lf 61029808136231) (lf 117659019165736)) (node (lf 29139809902597) (lf 5436399685) (lf 1859795) (lf 16913268832)) (node (lf 1433773) (lf 6510223377) (lf 3293463) (lf 1433773)))) (node (node (node (lf 873787397950718084) (lf 15906218149) (lf 1744981) (lf 3309867)) (node (lf 7674638256168252850316) (lf 846777897163456660) (lf 139103053717709) (lf 1335324)) (node (lf 972878685320429716) (lf 4161241136) (lf 136355080093924) (lf 13087719478)) (node (lf 1368103) (lf 1794243) (lf 141304224768221) (lf 1368103))) (node (node (lf 13221798021) (lf 16040452263) (lf 51682885648406) (lf 3277139)) (node (lf 46732801187861) (lf 101717107974313) (lf 141302345441489) (lf 12080021539)) (node (lf 12819112087) (lf 6778691653) (lf 13429720636300764741676) (lf 15302418532)) (node (lf 127005875364007) (lf 15906480325) (lf 17249050873) (lf 127005875364007))) (node (node (lf 13355901063) (lf 97318390276241) (lf 16711885015) (lf 3178861)) (node (lf 1237139) (lf 8254906427) (lf 59380406698052) (lf 876579)) (node (lf 1335331) (lf 5302181895) (lf 7315529777) (lf 123159664394326)) (node (lf 128104447385737) (lf 13893165199) (lf 3178761) (lf 128104447385737))) (node (node (lf 95117487743109) (lf 33538661834789) (lf 1810525) (lf 9663905808)) (node (lf 12416376981) (lf 139100905971885) (lf 60480052314150) (lf 11275165736)) (node (lf 55528894275589) (lf 5369282628) (lf 2039929) (lf 136354743648356)) (node (lf 1532079) (lf 123709085556881) (lf 3211553) (lf 1532079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10f22c9c52f0b25 0x129c21e479386c2 0xbd435b479586ca 0x1e6613882b68f2f) (w 0x110a3cdc407087d 0x914049479d86c2 0x1e862bc850e8f3f 0x10fa3d1c5730b69)) (q (w 0x15cc21747a58ada 0x99415647a78b52 0x1eae2ca85a88f53 0x11323d6c4070849) (w 0x39400f47af81d2 0x19b430847b181be 0x1c742df87aa8c23 0x56409147b38e36))) (q (q (w 0x1ede26884f88f6b 0x10f23dcc0d1085d 0x19dc31a47bb880e 0x1efe2ca85ac8f7b) (w 0x1f0616582cf0e05 0x17042ca82ff0b59 0x1f162df85868f87 0x138a3e3c3150575)) (q (w 0xc5415b47c98ad2 0x1bb4168871a8f97 0x16542d547c18f82 0x1efe2e087be8f9b) (w 0x1aa23e7c5f301b5 0x3723e8c6a301a2 0x99414445f38be6 0x11fc29c85ae8fa7)))) (q (q (q (w 0x1c6c068875a8fab 0x17662ec85f68faf 0xe3c30f86530c75 0x9d414c45f783ea) (w 0xbac2d647d98196 0x177431047db88fe 0x104c217462183ea 0x1f7e0dc82ba8fbb)) (q (w 0xc923f0c56b09c5 0xb1438347e3860a 0xb0437747e58dda 0x1a923f2c7e50596) (w 0x1fa635087e7858a 0x8122fcc5dd0bf1 0x1d2400f47eb8426 0xb1439547498dce))) (q (q (w 0xb4439747ed8dfe 0x101c21347ef858a 0x1fce18782048fe3 0x7923fac5bf0b11) (w 0x16c23fbc16902d6 0x15ec15c47f98a72 0x1ff62b684268ff7 0x1efa30fc61f03e9)) (q (w 0x56426547ff8936 0x200e23c84c69003 0x3a436a87390f61 0x1cd436887b0900b) (w 0x5b415c86c48f63 0x994143480782d6 0x202e0a583269013 0x1c32406c5730b79))))) (q (q (q (q (w 0xb3c383480f859e 0x5e414248118592 0x20562b682869027 0x16d240bc33906fd) (w 0x19cc2e848198b2a 0x2076005861b1037 0x13a4276821f0a95 0x208617f8204903f)) (q (w 0x13a4411c5390acd 0x208617e8820904b 0xe3c005881b0c6d 0x17342e787ce9037) (w 0xd4440f45cf8016 0x20a61328284904f 0x13aa415c2710535 0x15ac155482d8a82))) (q (q (w 0x20c613282aa905f 0x2c22edc5dd0bb5 0x15a426f40b184ea 0x86c10245dd8846) (w 0x1e6414d8299061a 0x9dc2be430d84e2 0x20d60bc81d09067 0x109241bc2770409)) (q (w 0x12ea41cc489017e 0x76c0e1483b87ea 0x166c10241db8466 0x20fe12b81d4907b) (w 0xc9a420c3f50705 0xcfc21448438492 0x211e19f8422908b 0x17462e985d10015)))) (q (q (q (w 0x1c9a2e9c33f0e25 0x2cc2144849867e 0x213613882969097 0x7d2427c1b70409) (w 0xfdc25d481d903a 0x214e1fa837e90a3 0xe3a30dc61b03e9 0xcfc1bf46378c6e)) (q (w 0x215e2df878090ab 0x10a242cc3f510a9 0x86c0cd485b8912 0x95c41a419b8522) (w 0x217e10d829890bb 0x13aa430c4891075 0x121c21148638a86 0x172c2e4800a90cb))) (q (q (w 0x172e24484248b93 0x122425b48678d72 0x21ae18a85bc90d3 0x108a41ec5371079) (w 0x16542db486d8672 0x76e0b581da90df 0x1a92438c3050561 0xccc1b948738912)) (q (w 0x21de13282ae90eb 0x21e6102859d1065 0x13b243dc56d055d 0xd4421a487d86a2) (w 0x105c13c857c90ff 0x220e18885bc9103 0x161c16785bf0e39 0x221628384650b1a)))))) (q (q (q (q (q (w 0x1ae4443c15110c1 0x22142df88898eba 0xb3c40c871c910b 0x142c28388850b12) (w 0x222e24486a0910b 0x223605f84890f59 0x117c2c6488f8d72 0x224e16485071123)) (q (w 0x46a44ac0671081 0xce440f489781ce 0xd6442a878106fe 0x27244cc5070a12) (w 0x227601c889b80ea 0xdcc1c883f51131 0x226644980610666 0x13ac431841d10f1))) (q (q (w 0xd4c1aa803f001e 0x3c20e857c86a7 0x150c102819904ee 0x107627484ed0b3a) (w 0x22622cec06b1081 0x20d43a948798b7e 0x1bd41a9841d04ae 0xe441cd88790eba)) (q (w 0x5ac0cf889306e6 0x6fc13e80610666 0x141c28488850376 0xd4e16485070b12) (w 0xdca20ec4650b19 0x10741a9839d1122 0x141c03083330592 0x26c1dd840086a7)))) (q (q (q (w 0x16fc40c439d8142 0x203243cc50b0a13 0x4340e1842f0476 0x1d74232841d05a2) (w 0xe441cd84a3111a 0x184199816b06e6 0x142c3b586b9095a 0x141c442835310f2)) (q (w 0x224e12b832686e7 0x163416888998e0a 0x54417a837308be 0x141c44288790d72) (w 0x1941ce869a86e7 0x1c1411e88410b3a 0x163416881db0386 0xd640b5845f06d6))) (q (q (w 0x21e428384ad00c2 0x1d720edc37306a6 0x2264168841d111a 0xbd40a881db0ed6) (w 0x21e444285070d72 0xd4e11d814683b7 0x11321b9c2d10839 0xb9c2be439d8826)) (q (w 0x95419342e785d2 0x167606a844085d3 0x12ac1c787bd0c95 0x70c18785bc8f7b) (w 0xc3e0b581ff0b36 0x24a43cc59b1105 0x5443544883847a 0x2266167858c910b))))) (q (q (q (q (w 0x227e1fd81530975 0xc0a450c1510d45 0x1622451c1f703fe 0x39c15b48a585a2) (w 0x22a61648588914f 0x70a455c45f0b0d 0x8ec2c482c905a2 0x141c030816b0b76)) (q (w 0x119c44c48ad8a16 0x22c629c8562915f 0x1dda459c3f90acd 0x170c0ed88b58b7e) (w 0x104c21848ad915a 0x22d62e188b4916f 0x1382453c2c9114d 0x13e245cc2890ad6))) (q (q (w 0x22f622088bb8ad2 0x162a45fc0890141 0x135428848c188c2 0x23162ab82049187) (w 0x109a463c4190895 0x1d22464c33f0f92 0x134427d48cb81e6 0x9cc0ce8296919b)) (q (w 0x15a427e48cf83f6 0x234e26a850e91a3 0xa6a46ac1a509fd 0x235e06681250066) (w 0x145246cc0ef100d 0x23762a688db86b2 0x237e22785070571 0x23860918031023d)))) (q (q (q (w 0x1632471c0cf085d 0xfe41c248e58a2e 0xa62474c06b11cf 0x11fc05985ad0aea) (w 0x1102475c423084e 0xd6427e48d191a2 0xc4019829e91db 0x23be1b084408063)) (q (w 0x14423f5c2350fd5 0x34421848f180ae 0x23d62bc829691e7 0x23ca47bc5790535) (w 0xee426648f98826 0x23f61e2808291f7 0xe122edc5db0015 0x70415c48ff80d6))) (q (q (w 0x240e1b084fe9203 0xa6a3f9c3130fe5 0x8fc15a4905832e 0x165418985b7120f) (w 0x1e6411d82b89213 0x217c14d490b84e2 0x24362a685bc90bf 0x13f2487c7f30f31)) (q (w 0x244e1b0891189a2 0xc32109c21304c1 0x2424410430d9216 0x16404d491584e2) (w 0xa8446c491780aa 0x246624d842e91b3 0x16e248dc0350861 0x39c3e5491d860a))))))) (q (q (q (q (q (q (w 0x15c4277491f84e2 0x81418885b89243 0xcfc3c04923907a 0xdc10e819c924b) (w 0x1e7e1f0879e843b 0x872441c0591105 0x5ac0e2421d82d2 0x9ee0b6827a838b)) (q (w 0xdc22adc5330ab5 0xccc1ba43718666 0xd56198835486eb 0x70a1abc33106ad) (w 0x5ac0e341c382d6 0x15262988548838f 0x6722a5c5310a95 0x5a40cc419d82d2))) (q (q (w 0x66e0b4819a8333 0x23e248fc2c1123d 0x5a43f548f988b2 0x14fe294853e8fd7) (w 0x6c20d6c1630359 0x58c0d741b182c6 0x9be0b2826e835f 0xd22208c32d0821)) (q (w 0xcac1b443498652 0x6060b0818086d3 0x134a2a9c52b0aa5 0x5840c144d38a5a) (w 0x6160b081848307 0x2a467c201119d 0x173400545d78bae 0x2e2ea800a8b9b)))) (q (q (q (w 0x7d22eac61703e9 0x18740fa46178c32 0x9be311826e83eb 0xe3a30cc633071d) (w 0x18e41c7461d8c6a 0x18ce31d838e8c47 0x10421c7c63d071d 0x190420846358c7e)) (q (w 0x18e632c84d28823 0x134a31dc65d09a5 0x195c269463d8cb6 0x18fe33c859289a7) (w 0x164a320c67d0b25 0x19d42ea45938cf6 0x186633a86188bab 0x17aa269c67509a5))) (q (q (w 0x19dc30245eb8cee 0x195e33b86608c0b 0x185a2e6c6770b99 0x19dc30e46178cee) (w 0x178e33985e28c3b 0x181a2f6c6730bd9 0x19cc30746078ce6 0x18b6339862c8c1f)) (q (w 0x2a31cc6730c71 0x19b40fa400b8cda 0x188e336862283eb 0x17ba2f2c6530bc9) (w 0x194c31745ef8ca6 0x194632986508c5f 0x18ca2ebc6530bad 0x18a431346338ca6))))) (q (q (q (q (w 0x182e314860a8c4f 0x18522fdc6290bf5 0x18a42f846158c52 0x18a63a2801e8be3) (w 0x7a1ccc399003d 0xcc400f4335866a 0x194e364801e8663 0x7a32cc743003d)) (q (w 0xcdc00f43338666 0xe4e1c9801e866f 0x7a1cfc39f003d 0x1cfc00f465b8de6) (w 0x198639a801e8cbb 0x7a336c74d003d 0x1c7c00f46738e72 0x19de39e801e8ceb))) (q (q (w 0x7a33cc70b003d 0x1a9c00f467b8d16 0x7600e83a2803f 0xe8a33ec6cd0745) (w 0x641d140138026 0xe8e372867c8033 0x194a314c6e50c51 0x1b8c32c465382be)) (q (w 0xcde0b783368cb3 0x18f231dc1670c75 0x59c269463d82ce 0x18e60b3863889a7) (w 0x197232dc6bd0cb5 0x1b44330465d8db6 0x19b6375866c8cc3 0x19d2339c6d50ce5)))) (q (q (q (w 0x1b6433b46758d8a 0x19e636086788cef 0x7a33dc6830cf5 0x5e445c401f8d3e) (w 0x1a0e0bc84e48cfb 0x1a2e0bc87e10509 0x2072353c2f50d71 0x5dc364c26904ce)) (q (w 0x672366c28b050e 0x1bce14d885f0066 0x1442385c2f5064d 0x88c2d6471f8376) (w 0xefc2b987358a92 0x126c3d3842f086a 0x217c18182988e73 0x1cfe2ba859b0e7b))) (q (q (w 0x63c3a1c2750535 0x1d363f982b68e8b 0x1e9e06480cf0cb5 0x17423f0c3610e29) (w 0x10fc221840f06c6 0x249e12d83249173 0x24a6138818d0535 0xcc239ac7350b51)) (q (w 0x24ae21a87b9082e 0x165421683bf0e69 0x10ca496c49b0f56 0xec14b492f8672) (w 0x233e46782731263 0x206a499c3f50acd 0xe1240dc40b0812 0x5c4271493587ea)))))) (q (q (q (q (q (w 0x108c0598569053e 0x1ff414349378852 0x24ee2ca85b89273 0x24f629c854d0ac5) (w 0x24fe0b8819f03a1 0x233e13988cf0531 0x25061f483f1071d 0x23324a1c53b0ac1)) (q (w 0x1f542b34945834a 0x251e1fa87d58976 0x158a4a4c2a903a9 0x7424a5c5290a56) (w 0x14fa4a6c16302c2 0xab2332c6330cca 0x1204211494f84da 0x254e23f87f892a3))) (q (q (w 0x15224aac4db0add 0x15b415649578786 0x256e03281d692b3 0x51a4aec08b013d) (w 0xbdc193495f810e 0x258e0d284fc92c3 0x10ba4b2c3c30b59 0x13742b3496781a6)) (q (w 0x68c157496983ae 0x25b623f842492d7 0x15824b7c5390ac1 0x15ba4b8c5290a56) (w 0x3dc3a4426b84d6 0x3ec465497381e2 0xcb419484229197 0x25de18a893a92eb)))) (q (q (q (w 0x2082270c52d09c1 0x25e60b58533047e 0xaaa4bdc56b09f9 0x5840e9497d8452) (w 0xd142ee497f82c6 0x260e02684fc9303 0x109421483451035 0xf5427c498592ea)) (q (w 0x12c4c14987879e 0x262618282aa9307 0x13924c5c4d109bd 0x137a4c6c3ad0762) (w 0x13444c1498f8762 0x264e17583209323 0x13824cac5390b51 0xfc19844e18a52))) (q (q (w 0x266601481d2932f 0x4c00e80190cb9 0x26762e385b89337 0xaf24cbc169132d) (w 0x184229499f81f2 0x14a429684de9343 0x10c41de84a29347 0x269e0cf82bc934b)) (q (w 0x187a4d4c17b09c5 0x19ca4d5c24b04a2 0x1d9c00e80130032 0x232e465844c935b) (w 0x13444a283d109f9 0xef41ab49af834a 0x32c4d8c42f0862 0xce41c049b3801e))))) (q (q (q (q (w 0x4c1ab49b58862 0x23b64768452936f 0x25424dcc46d0955 0x115c21749518812) (w 0x13444b149bb8826 0x26fe07c87ca937b 0x16f24e0c5bf0f99 0xf5c20049c387ba)) (q (w 0x271e1fb84b8938b 0xa5a4e4c5370b69 0x27224e5c16d02d2 0x15d414d49c98a66) (w 0x3541ac8452939b 0x143411f81c2939f 0x32c21849d18a22 0x24c6498829893a7))) (q (q (w 0x20644eac2430ab5 0x25944e049d79276 0x276620d833492cb 0xa724edc0870135) (w 0xf3c25c442b8856 0x1ef24eec3e506fe 0x261c25c49df8796 0x27864ee87bc930f)) (q (w 0x278e18481a90555 0x13e24f2c1ab055d 0x261c1e6c3cd0792 0x279e1078180930f) (w 0x22b628688ad0a1d 0x140c4f4c3dd06e9 0x27b622f858a93d7 0x27c050802f0105)))) (q (q (q (w 0x21a60a8886893df 0x50c0a082410125 0x9062e2858a8127 0x22ca4f8c5c30b15) (w 0x119c12049f384b6 0x27d624d84348483 0xe024fbc9eb0b69 0x11743d749f9867e)) (q (w 0x15602a88f093f7 0x137a478c46713e1 0xfd425c49fd8a72 0x280603a812493ff) (w 0x48a501c41b0899 0x2816037815701ca 0x281e2a7835d09f1 0x282608f80530249))) (q (q (w 0x6723cfc79f0b79 0x16ba0cec29b10be 0x15d43cf4a0b8a86 0x222e44584ba8f3f) (w 0x143a506c54d10f1 0x1e4a507c50d03b6 0x13542744a11880e 0x8cc04d4a138a2e)) (q (w 0x241a50ac1c30112 0x1740e349078486 0x28660cf82ba942f 0x286e28b84d5141d) (w 0x16ec2dc89071079 0xcfc27149078fe6 0x287e11c85ba943b 0x288623684730849)))))))) (q (q (q (q (q (q (q (w 0x288e0b181650555 0x265a512c2230605 0x265e14f829904ea 0x289e194832b10a5) (w 0x131a514c1511075 0x9140a34a2b82b2 0x118c3dc4a2d8b76 0x28c6182893a945f)) (q (w 0x63c14f4a338642 0xb641354a358596 0x104c22c87ae84d7 0x289e513873a946f) (w 0xdfa51cc5c10e95 0xcac51c84c907c6 0x28e651381590652 0x2fc51dc2f5050d))) (q (q (w 0x25d251fc265147b 0x126c3a54a4188fe 0x289c51c8a410e66 0x132c1ed8146944f) (w 0x29062aa85149473 0x16e2521c2f50641 0x291e2ca8a45862e 0x26ea524c4570899)) (q (w 0xc5c0a34a4b893e 0x55c03c811a949b 0x29462df893a949f 0x13e24d2c9a5085d) (w 0x9541924a538a9a 0x295e28b858694ab 0x161a52cc4990869 0x17c2264a5b8b86)))) (q (q (q (w 0xdb42284a5d8896 0x115c52e4a5f81ee 0xd542764a618826 0x27542dc482d905a) (w 0x2cc14349d58b6a 0x29961328a3a94c7 0x299e23d8479085d 0x1332534c18f0535)) (q (w 0x5341934a6b82b2 0x29be112854a94db 0x11f2538c4d509d9 0xf642dd4a738b32) (w 0xf6c04c809294eb 0x1460a0811d00a2 0xee421685730b51 0xfe42b24099876a))) (q (q (w 0xb3c2c54a7784b6 0x29ee111854a94f3 0x163252ec41914b9 0xb444f64a7d8a36) (w 0x2a0612b856494ff 0x2a0e196832b0879 0x146c22f82d10b19 0x2a1e0a8870a950b)) (q (w 0xc14544c1510641 0x2a36074811c9517 0x1f72547c0d5055d 0x4823eec0d108b2) (w 0x10642264a9181d2 0x2a4e164858c8833 0x114254ac19f03a9 0x208c2d74a9787ae))))) (q (q (q (q (w 0x2a6618a82bc9047 0x1f8a54dc153064d 0x16fc2c547e38296 0x2a7e232858a953b) (w 0x265626f847f1329 0x75a1cec4590739 0x126c2164aa184aa 0x126c2e087aa9547)) (q (w 0x2a9e0dd82b8954b 0x47a554c0d10535 0xf40904aab82b2 0xb2420e4035806a) (w 0x2abe1318286955b 0x2ac60c780c70535 0xaba559c14b0245 0x743304ab58f4a))) (q (q (w 0x2ade3ac80190026 0x2ae606380cd0cc1 0x1144226836f13b1 0xc1c052881c93b3) (w 0x207615589e3055e 0x2aee0c78273052d 0xe3a55ec4070881 0x161a55fc3b108da)) (q (w 0xfc0cc4ac188c2 0x2b0e27584e90436 0x176a562c4d50e3d 0x27a563c0b90182) (w 0x4ba04fc219044a 0x17042dc42e585ca 0xb841024ac98ae6 0x2b2e2d685a90446)))) (q (q (q (w 0xbe01b802f03c5 0x502364c6c9050d 0x11a408f4acd85ca 0x2b461bb84b4959f) (w 0x994134802d0b9d 0x173e21082870516 0x2b4e077845d08a1 0x2b1256ac54509dd)) (q (w 0x25ac0c14ac58a32 0x186c2eb860701b2 0x11d43204ad78c3e 0x9141f0855a95b3) (w 0xabc027844095b7 0x18cc2c94add81b2 0x1b840af830c95bf 0x1b8612b894c82bf))) (q (q (w 0x1aea4a6c3590885 0x11944794ae18dc2 0x2b96077844e95c7 0x24a2573c0f90571) (w 0x57a494c2bf019a 0x194a0afc2bf01ce 0x57c329c0c7019a 0x9c407382b90372)) (q (w 0x6fc469415f857e 0x57e0af8ae0837f 0x1ed2469c57b0535 0x58c1574ae981aa) (w 0x1944bf416382ca 0x1b0c35d816315d2 0x194c08f497f82be 0x354574807302b2)))))) (q (q (q (q (q (w 0x57c0b186c28ca7 0x2b82329c97f0ca6 0x2472329c6530596 0x5942b78a230b1e) (w 0x57c361840702ce 0x117436984630d9e 0x218a0b3c5c10ca6 0x17e44a04653832a)) (q (w 0x1eb40a880dd0976 0x1a7424484250812 0x1c05980d10d9e 0x1b5c36f86c70012) (w 0x57c361816302ce 0x14e417585ae800f 0x12ec2b3832708fe 0x96c1fd81530013))) (q (q (w 0x3540038a4e8bf3 0x1a0437086bb02c6 0x16540af86c30bf2 0x1aec16581670dae) (w 0xb3c4f640078dc2 0x58e2a685ba82bf 0x1ba20b3c3f50ac9 0xefc1aa4007800e)) (q (w 0x1aee2b984528d03 0xb3c44846c38b7a 0x1b3e16788f08d8f 0x21d2369c2cb149d) (w 0x1b7e28786d787ba 0x1b8607580730235 0x16322cec3590b39 0xb2412046e9858e)))) (q (q (q (w 0x1afc17a869c9123 0x1afc0b08285000e 0x22fa003c165000e 0xea42b3416184ba) (w 0xbac4a941658762 0x1afe03283848d3b 0x18e231ec32f0c79 0xcbc31d4639865e)) (q (w 0xcbe19784d28c77 0x2922269c3c514dd 0x34455c48bf8826 0x2661db809892a7) (w 0x2ac24bfc529157d 0xb3c20e4a238596 0x1b8616286e0883b 0x259239fc5950e7d))) (q (q (w 0x170449649658b2a 0x24ae068892a925b 0x288a332c5290cc9 0x105c4d94a2384ea) (w 0x25962df89649367 0xe3a524c1790fa5 0x1a0a537c481090e 0x1a0e34588470d3a)) (q (w 0x211a34ec17f0511 0x170440c4ab1880e 0x2afe16385889573 0x29e2570c1a5055d) (w 0x2b1c5374ae988ca 0x2bae0038847084e 0x13e2576c82f09f5 0x2bc62688aef86c2))))) (q (q (q (q (w 0x10f41bf8405125d 0x1df63be899a925f 0x6b24cdc5950af9 0x247c39841ad808e) (w 0x1d3257ac71d15e7 0x2bde16280ef11b2 0x2be630e864b0951 0x2bee19e853b09bd)) (q (w 0x4bc0a44afd8ad2 0x35c13682ae8293 0x2bfe117855284db 0x1c2e485e90185) (w 0x2b3e1658ace9603 0x1eec581c3cb0705 0x8240c247bb86b6 0x28060668a00960b))) (q (q (w 0x2c1e07180c7023d 0x16f2584c37100c5 0x14cc4624b0b8aae 0x36458048c58a2a) (w 0x8bc2b24b0d81ae 0x82c3324b0f844e 0x18d2588c5610aca 0x12c06e447388e6)) (q (w 0x26ca31ac2ad0556 0x11423a2c0cb0e8a 0x4a029c05300ae 0x25da589c3ff07fa) (w 0x150c2d44b158b82 0xea425b4b178e6a 0x1c3664b198972 0x172600385c88d9b)))) (q (q (q (w 0x1732005c0070015 0x1c40d45cd800e 0x176e00385da9037 0x175a2e8c0070ba1) (w 0x1c30f45d7800e 0x188600386208c3f 0x175230dc0070c35 0x1c30b45d5800e)) (q (w 0x7d600381f48c2f 0x261245cc0071171 0x1c2fb4985800e 0x26ae00389aa8bef) (w 0x173a40ec0071039 0x1c36445cf800e 0x2b1e0038ac68d93 0x1da2003c00715ad))) (q (q (w 0x1d3a56bc46508b2 0x184c0d74b1b88be 0x188c3234b1d8bae 0x2c862eb861e963f) (w 0x2c6e2bf8ad71635 0x1a6a591c7a10571 0x175c30443f787ee 0x11c456f4b258306)) (q (w 0x19da4c2c56f130a 0x1dcc00e80130032 0x2c9e2ed838e95bf 0xc8419383071355) (w 0xf941ad837e9653 0x106c079844c9657 0x2cbe0bc8288965b 0x242a427c16b109d))))))) (q (q (q (q (q (q (w 0x11ec0974b318582 0x14c08e40af815e 0xdd4228405381da 0xa4592412f93b2) (w 0x18ea23dc285050e 0x2cce1b08363158e 0xc023e7c5cd0f9d 0xa1259ac1f703fe)) (q (w 0xafc4264b3782fa 0x2cee0528b009673 0x2cf625384a50c6d 0xaec3a681b3106d) (w 0x3341608904906f 0x2d063f985bc967f 0x2d0e1e183b90989 0x10ca5a2c33b164d))) (q (q (w 0x67c46d4b4781a6 0x2d2602b887491b7 0x23ca5a5c17903ad 0x282414c89970af6) (w 0x1842864b4d81a2 0x2b40924b4f8a1e 0x6944184b518246 0x53e0a784ba96a7)) (q (w 0xada5aac1a503a9 0x49250bc2b5142e 0xd841bf4b57819e 0x2d6e06b843e96b3) (w 0x18a25aec47f0975 0x47a5afc0c7019a 0x3bc0914b6181be 0x14cc29b886a96c7)))) (q (q (q (w 0x2d9e3e7844096cb 0xc925b4c1510d69 0x14dc2de83050492 0x2dae3b98b690a66) (w 0x1e3a5b6c35910a9 0x2dac5b7c5331572 0x2dc617a86b496d7 0x14dc5b9c3050b79)) (q (w 0x1fec2264b758a66 0xb1407382ba96ef 0xd741e6837e96f3 0x2dc45ba831e86bb) (w 0x37c0c68628879b 0x2dee074811a8c53 0x2de2452c5bf1149 0xbcc3104b7d862a))) (q (q (w 0x6340f24b7f85da 0xc0c14b4b8180ee 0x17ce2e685f29707 0x23461b380d911a1) (w 0x25ee0d2897b0555 0x1f3a5c2c0e908a1 0x18843384b878172 0x2e2e2a885f69713)) (q (w 0xa62299c5330a11 0x14cc3c74b8d81a2 0x2e3e19f84de8a67 0x17da5c8c1a51225) (w 0x2ac25c9c53d0a76 0x23844ec4b9588fe 0xc7a5cbc15901d2 0x6944814b9985d6))))) (q (q (q (q (w 0x16e02d83749207 0x109a5cdc257063d 0x5c42774b9d867e 0x138c4f384de973f) (w 0x2e8622a84c493cf 0x138a4c8c9910bad 0x24425d1c17b068e 0x12ea488c1a706ce)) (q (w 0x2e961f68385075a 0xfb419e898f0975 0x186c0d185d0974f 0x2eae12b85669753) (w 0xc7a5d6c3ab0a7d 0x82c2b04baf84a6 0x1e163ce87848417 0x1ad25d8c4870975))) (q (q (w 0x2ece1f884bb0916 0x1832093c2dd024d 0xc1419042dd8c2e 0xb7616e81ae976b) (w 0x25ea5ccc2571731 0x2dbc3b9497b86c2 0x2dbe12a870a8ee7 0xc925dbcb690ee5)) (q (w 0x1dcc12b8b7516d2 0x2eee0a884ba9773 0x23124e4c5c71391 0x7f40cf82a9129a) (w 0x7f629a82030dca 0xfa42fb84830d69 0x1d0429384b9096e 0x17da101c7731766)))) (q (q (q (w 0xc1c10184a7094a 0xc9c190822904a6 0x1cb45d987410a4e 0xa7a101c77316ca) (w 0x21c5af86d30c52 0x11fc25d83e30142 0x2edc10182eb0b5e 0x1a5c165815700f2)) (q (w 0x14dc5dc85f90e02 0x1dcc38c8b6b0a62 0x1dcc29984ad1392 0x1c0412b83cc8407) (w 0x3642e843cd8406 0x14d61368ab50a67 0x1e12314c3070c35 0x2d9439682a903fa))) (q (q (w 0x94c107893283fb 0xc240fe85350c36 0xa43a08527060e 0x9943b98287050a) (w 0x7f61018b650e5a 0x250429d83450765 0x1e542c8863714de 0x31426884070ade)) (q (w 0x17a430f81af00fa 0x175c2e8860d0bce 0x11ec2e685c90bb6 0x93c0a880d901ae) (w 0x20c4156825304b6 0x149c0fe831f0642 0xa41e681c90e82 0x9943b98287050a)))))) (q (q (q (q (q (w 0x1f61018b650e5a 0x1f20fec4690245 0x159a03ec20316e2 0x94c10783270966) (w 0x16460d588d08a6b 0x17a429d89810189 0x17442e4847b167a 0x54425880d901ae)) (q (w 0x14d45ba8321055a 0xf340e487410a4e 0xa1c142802900fa 0x2d9439682650ee6) (w 0x1f61018b710406 0xa12101c263134d 0x99418f88310396 0x18d400585f4879b))) (q (q (w 0x14d65b483208a4f 0x1f222f3c1a30bad 0x108a31ac847067e 0x12842d7469786f2) (w 0x14c41d083970a6e 0x1e3c3b9841f095a 0x1dcc1758534872f 0x29521cbc39716ea)) (q (w 0x15b441c43a182a6 0xe743ac4531947a 0x3a403e8767072e 0x174203ec07d0ece) (w 0xf2c2b243978182 0x13459d439d87aa 0x289c203879b087a 0xc9409a831e8a6b)))) (q (q (q (w 0x1ad606c85da8a6f 0x108a372c5c11275 0x15ba380c345131e 0x191c247471988e2) (w 0xe2c24746238c46 0x1cb62038b9c8c8f 0x2514136852b164d 0xb6c1374741834a)) (q (w 0x75c11381b08eb3 0x13c0e9476783a6 0x6140f6826e8ee7 0x1e3e1388a988f0b) (w 0x7ac0d847958e62 0x1d9c582818503aa 0x24ce2c9856e8f93 0x175c30686090f91))) (q (q (w 0x2c140ea494d8b9a 0x2c54388498183a6 0x269e383871d131f 0x27260bc82f50515) (w 0xa2a55ac5d704dd 0x21ba582c2f302fa 0x243a5afc557062e 0xb0413882b902d6)) (q (w 0x183c3e44b6580fa 0x2da630c86370c06 0x2dae2b782a71301 0x18ec30186150f91) (w 0x247c392432f865e 0x15bc2388b6896e3 0xcbe4a680a9065e 0x18ec304847116d5))))) (q (q (q (q (w 0x35c2ed85d7071e 0xd6c1bc8361065e 0x1341d68a27080e 0x2da616082b8865f) (w 0xcba5b5c5d901b5 0x101c21e879b0682 0x2dd612b81d6865f 0x2ece1a0835b164d)) (q (w 0x101c212832f084d 0x95c4a5432f8e5a 0x15ba197c32f1297 0x12345934bb785b2) (w 0x26625dcc0bd090a 0xa40eb49998046 0xb043984bbd8046 0x2dae5b589aa977f))) (q (q (w 0x2f06043806f00c5 0x74c0cf878f0d49 0x35429a80230052 0x2f43e74bc38f36) (w 0x1340528a271786 0x2f0e3cd8407087a 0x2f16297852d0add 0x2f1e29a82571779)) (q (w 0x2f261e483d10ac1 0x2f2e0b982f30515 0x25325c3c0c1170d 0x1f3a4a6c02b067e) (w 0x13ba5e6c04d144e 0x1345c34bcf8a86 0x21c0314b87944e 0x2f4e58a876c97a3)))) (q (q (q (w 0x13451381770f9d 0x9c5b581d697ab 0x2f541448267179a 0x101c21e8427009a) (w 0x2c3c0ea4b6b8f36 0x2f36125837906ee 0x123c321835b0c31 0xd8431c4bd5875a)) (q (w 0x11c45e6856f0c36 0x101c51e82ed17aa 0x18e60b98179144e 0xd6c1b086330c79) (w 0x2f343198932979b 0x18e41434bd786b6 0x109c5b582690512 0x252c203843d084a))) (q (q (w 0xec429f4639865e 0xd841bc894c96d7 0x191e1c38646929b 0x101c21e8b870c71) (w 0x2ee45e34bd98f36 0x25342118bc30e2e 0x294513840706b6 0x101c21e804d0c72)) (q (w 0x1c6231ccbd90f36 0x5e41d68bb30c7a 0x2f143e98425084e 0x2f0e1b0840704ca) (w 0xea441881cd0709 0x11c4320848f060e 0x101c0bc8b330ade 0x2f66210864904ca))))))))) (q (q (q (q (q (q (q (q (w 0x2f6e0e881a10c35 0x19025eec1a51039 0x13ba16cc47105b2 0x5dc3e94bdf8b4e) (w 0x175c5e14be18182 0xde44a44be397c2 0x2f6412b8423063e 0x2f842ed84070506)) (q (w 0x35c06c8be3017e 0xbb44d58bda9293 0x2f66132828505e6 0x101c1328bc51292) (w 0x3645f085d70ba2 0x734418494981ae 0x25265138948839b 0xa9c2118bc51771))) (q (q (w 0xa9e0eb81d106f2 0xcfc42389a31771 0x2604154831e97b7 0x7bc5dc842306f2) (w 0x18241538185041a 0xd6c12b8a270bae 0x10f44a4832f0a6a 0x18e43cd80d701b2)) (q (w 0xd6c5ed4185880e 0x35c06c8535080e 0x10f44a4832f144e 0x61431c879b080e) (w 0x61405e8bc6830b 0x1e6c21e8949065e 0x2f5a0c2c4070c72 0x173c13f82ed178a)))) (q (q (q (w 0xcec0eb84b50902 0x134513837906ee 0x29ba0f7c407087a 0x108c2138ac71296) (w 0x1e6c0268a2703de 0x7be203843d06b6 0xa1a13fcad10845 0x2ecc1348bd7176e)) (q (w 0x109c153c407179a 0x12042438a6f158e 0x7ba31cc35b080e 0x2f1a0f7c18504ae) (w 0x252619781850912 0x54429a4ad183de 0x101c21184b70056 0x7bc1978ad10a6b))) (q (q (w 0x2f643e741ef830a 0x10f402685d70ba2 0x2e4513879b080e 0x5e42708b9d0182) (w 0x25240f7c1ef080e 0x252429a81849293 0xa9a0c2c1ef065e 0x1141c141ef86c6)) (q (w 0xcec1b18bb2854f 0x14d605f86b8865f 0x1dca4a4c9770e49 0xcfc34147738092) (w 0x12c02281d28d07 0x12a23b9c7730882 0x18742b3864b095e 0x28845e583ad0cca))))) (q (q (q (q (w 0xe744a58425084e 0xebc2b34ad184ae 0x5960b28622976f 0x25264a48b150d49) (w 0x754220804b0f9d 0x1ab25e3c37d06ee 0x2fc4a480bf0b82 0xe7423681649293)) (q (w 0xaf41be8a9482cb 0x158c2a685bd0aea 0x24fc15e4a958ace 0x24fe2b8857509de) (w 0x16f42a68bc71501 0x289c54a8539127e 0x39c18a833904ae 0x108c4a487810e62))) (q (q (w 0x95c513840702ca 0x24fe05c80c1017e 0x25064a08bb7071d 0x12cc2b383af0cc9) (w 0x1dcc0b98283064e 0xe744a58941158e 0x12942038ad104ae 0xc9c14187729283)) (q (w 0x108c53784b1158e 0x95c1ce894b1282 0x2b4449f840715a2 0x61451384071296) (w 0x24fe03383828507 0x25060b982f90515 0xd1c4bf82690bb5 0x1094213867d0512)))) (q (q (q (w 0xf3c5b3467d82f2 0xa2433e834704d2 0x5e45138407084e 0x11b459e848e84d3) (w 0x192419f8423131a 0x30405c8ac70ba2 0x13843b98269017e 0x289c203828302f2)) (q (w 0x35c2e44269830a 0x123c5ea86430882 0x35c0554283875a 0xf5427f863c8157) (w 0x2f0c1c781a10ade 0x175c2ed80070c7e 0xbc409880ab0016 0x288456e8bc517c2))) (q (q (w 0x109c1d68265050e 0x1f4c0b98407084a 0x123e06b84408017 0xa0c59e85d103de) (w 0x109c51083ad0016 0x2b745e28be1084a 0xe0a005c40704ca 0xf3c1e58307039a)) (q (w 0x11d432a84a90c82 0x5cc5ee863b0ade 0x175c5638bc517b2 0x2b7400580b90ba2) (w 0x2f84513840704ca 0x15bc16f8640839b 0x99441884ff0c76 0x9a40e6818483df)))))) (q (q (q (q (q (w 0x29bc19d8422839b 0x2f1459e8ac7094e 0x2f8400580b90ba2 0x734203826515ba) (w 0x2e1348185144e 0x2e42eb85d117b1 0x2b7400581790fa6 0x9a41328be1178a)) (q (w 0x2a02005ca27080e 0xe020e6c3cb07aa 0x20c2134c36300ce 0xa0e0d088350452) (w 0x110447783790f91 0x18fe2ed80a909c3 0xc8233eca2715f1 0x1d6416b867d0962))) (q (q (w 0x184c31f800304de 0x289c319838f0c12 0x109421383ad1442 0x18443b3426f880e) (w 0x1f3c2fa802d004e 0x110427c80a901b6 0x289c13783cf07aa 0x2a620384270ad6)) (q (w 0x24fa06dc6090f09 0x36c31983cf0796 0x2a400280010ee6 0x10942138a21075a) (w 0x19da054ca27080e 0x2a40c240db81d6 0x2be2054c94b0016 0x2f1451381cd075a)))) (q (q (q (w 0x109c0c28a210152 0x1102054c407084a 0x9be1e783cb054e 0x19c4c0804b0881) (w 0x9bc319860906c6 0x95c004426f8002 0x12bc25885950013 0x2bd42038425054f)) (q (w 0x2a600581850152 0x19b20b2c48d02c9 0x5a448780e101d6 0x9c4415890510be) (w 0x1c743c08731177e 0x184c27042d780fa 0x1102270c0a50c12 0x289c20387cf129a))) (q (q (w 0x247429b45f58056 0x2dc42e08b150d4a 0xb5c4d382570b2a 0x13842fa46138166) (w 0xac19d826f0c66 0x1dca270ca27080e 0x29c55a882b02e2 0x289c0f98bc50582)) (q (w 0x7ce20384e10166 0x2ee22fac72b09c1 0x2c309463f816e 0x138421146138152) (w 0x16f42a68a81095e 0x1c5c3838595062a 0x138625284a7080e 0xac25284a703e5))))) (q (q (q (q (w 0x7ce25284a70bea 0x101c0f982a70845 0x2a43098af509c2 0xc92054c00b030a) (w 0x155c55c41f38272 0x7344a58af8854f 0x17d606b894e89c3 0x176c016802703a5)) (q (w 0x2884270461384da 0x101c2128427075a 0x73457c44e1944e 0x2c023acc78d0cfb) (w 0x289c12b8bbd0a6e 0x1dce01183848ecf 0x68c22080491301 0x68e30285cd01b2))) (q (q (w 0x1d9a3c2c5430331 0x180c2b789810546 0x289c2ed85c90c76 0x24742fa47c98056) (w 0xd8c2ca85c10f92 0x1f261bc840711de 0x159c0eb8539173d 0x1dbc26a87cf84ae)) (q (w 0x23bc1bc87c90eda 0xce4203843b06ee 0xa943b347c988ea 0xa96052863b0ade) (w 0x15342b589890b75 0x18ee0d288d509fa 0x13bc27884d50a45 0x159c10781d08ecf)))) (q (q (q (w 0x15ac1be825717ba 0xac0d284fd1302 0x180c00585db054a 0x110406c80a50b92) (w 0x1f240158a27080e 0x2c0c2838d08ea 0x2f1419d8af8871b 0x12a432581a3014e)) (q (w 0x6145138407071a 0x13840e6802b0016 0x2be21c6c1850152 0x11b44a5825702ca) (w 0x108a3e4c3cf02cb 0x24762038a2702ca 0x247449fc3cb06fd 0x101c1c684230f92))) (q (q (w 0xc821c6c185144e 0x1f3a3e4c13b026e 0x135419c837706f2 0x23bc3c443798f02) (w 0xde6203843b06f2 0xdf429182571049 0x69427e8981099e 0x12a423a82a509e6)) (q (w 0x176c2e4864b0c06 0x110405280d90346 0x289c203857f06f2 0xac19c838d0f02) (w 0x61400580a909c2 0x5920d1c185039a 0x108c2368759070e 0x289c203838d0346))))))) (q (q (q (q (q (q (w 0x1f41024165830a 0x73603e88268347 0x207a102c07d0619 0x1f43f542a580fa) (w 0xde603e87f2861b 0x248a1c6c07d1041 0x1f448a44e180fa 0x1fae03e890e8f9f)) (q (w 0x4a3a6c07d0e99 0x1f400c401380fa 0x7603e801c8033 0x241a3f9c07d136d) (w 0x1f4565481f80fa 0x209603e8b129043 0x2d02413c07d15ed 0x1f4427490780fa))) (q (q (w 0x1f603e8836909f 0x154a0b2c1c902c9 0x20de2b085670456 0x30a481c52b1205) (w 0x12ea487c26d1332 0x176c0a8838f074e 0xe9e0158a271602 0x101c1d3833b04dd)) (q (w 0x12942538a270016 0x24562108165030a 0x1104183833b17ad 0x35c48ec0a70bea) (w 0x2a45138407122a 0x24560c28165094a 0x164c19282a30add 0x243c135c26b1356)))) (q (q (q (w 0x18cc2f8863d1652 0x1224258848714de 0x2c20389150846 0x252c25284a7144e) (w 0x24560c280a902ca 0x18f4594826b0c25 0x121c537863304de 0x245421284270962)) (q (w 0x289c00584071296 0x61425284a70152 0xdf44c0426b82ca 0x54430184230976) (w 0x266458085c90912 0x240c1c7426f944e 0x109421384870c26 0x69413688d104de))) (q (q (w 0x59425384a504d6 0x2c0c284070152 0x38406d40a9944e 0x154c126856682cb) (w 0x37c336426b8ac2 0x23bc05280c284df 0xac513838f0be2 0x23465b8871086fb)) (q (w 0x1a92481c0130cf1 0xaa40e84915923e 0x2526184861e9247 0x19bc0d28aff1621) (w 0x2a24a6c78d0c66 0xcfc054494f9562 0x266619f89a29303 0x1d0231fc63f084d))))) (q (q (q (q (w 0x26bc48887011746 0x2a4513840709a2 0x26ae2a68a808e83 0x165418a89af8b7a) (w 0x122425789150e0e 0x6140058af5129e 0x243c57f8a80936f 0x17c43378981084e)) (q (w 0x12bc2438a6f0c66 0x26dc3a0894f0912 0x61420384a7094a 0x2bd23a0ca270016) (w 0xf2c42a490f8016 0x12345138af9079e 0x2d924c0c46d0d4a 0xf3c22080d50f86))) (q (q (w 0x24542468af8936f 0x131a510c46d144e 0xa6c5b480fd0202 0x1f0c40f816902d6) (w 0x207e16082710b82 0x23444c089b71441 0x11fc0548407121e 0x2c0c28741129e)) (q (w 0x243e3a0800b134e 0x225a0f9c1f3063d 0x1bce16082710de6 0x193a44bc01d0cd9) (w 0x12a4184830703ea 0x109c2b58b0d055a 0xd14380817b02ea 0x2c2038623131a)))) (q (q (q (w 0x243c3a080a9144e 0x1d62005c18508da 0x12343ac4345870e 0x253c23683450016) (w 0x2e3a08a27030a 0x11b4356848d0cf9 0xee439a4345944e 0x16a40ac84c90cfb)) (q (w 0xd14380c5950b82 0x253c23f84d70e82 0x26640c280a90016 0x99456e400b8152) (w 0x6161e7893e8153 0x240a1a2c0a9158d 0xa6a3a0c01d0032 0x1f23acc16d02d2))) (q (q (w 0x16e203ec0e7062a 0x39c18a87cb0aea 0x293c3cf81469207 0x1b8407383150f96) (w 0x6a42a884fe8dc3 0x12a23cfcb330c7a 0x196a1c4c3870712 0x68a487c013003a)) (q (w 0x61c4ab493f862e 0x28d414f87cd0b5a 0x2b340a3494f8b2a 0xd12047c0e5011e) (w 0xdf40d74345880e 0x142fa826d0612 0x2cf42f6860f0186 0x54401584a5094e)))))) (q (q (q (q (q (w 0x260629886b886fb 0xb2c38249998e3a 0x28860248440936f 0x2a5641d81511229) (w 0x2c54a837d1075 0x1eb4203842312ea 0x101c211833b04fa 0x2c4db437d9332)) (q (w 0x46c03287ba92eb 0x110406a81591333 0x28924dbc407079e 0xa6c2778a2584e6) (w 0x24940c78a3511ee 0xce4059800b0e0a 0x2a563d684070846 0x2a52538c51914e1))) (q (q (w 0x6444b497592ea 0x82418f48978026 0x18f254ac28508f6 0x164c30d856f0352) (w 0xaa454a82ed05e6 0x110449284d703de 0x101c57c83cf07aa 0xe242eb85d10016)) (q (w 0x6ba0f7c65504ca 0xab4157830909ea 0x22cc0aa44f58876 0x11ec104820f064e) (w 0x187a23dc265050a 0x11ec2c9c2ed05e6 0x249426b863d13c6 0x18040f784750ade)))) (q (q (q (w 0x2a413285d10bae 0x1c7405f80b9068a 0x289c1be800b0e62 0x25d421284230056) (w 0x10920f7c91f080e 0x101c0f7871d0a6a 0x13d4183893283df 0x1405385f50882)) (q (w 0x29e51380c3161a 0x30e06c83630881 0x1a921bec0b7074e 0x2c3448e43a79452) (w 0x108c0158a2704fa 0x110419784070f5a 0xac513827d161a 0xdf43d684070846))) (q (q (w 0x1eb42118ab1074e 0x9f420384a7094a 0xe7412d869086fb 0x291c1c646018da6) (w 0x24763ac8a350c7b 0x15842b282530a7d 0x17443318ab90a9a 0x51a331c37706c6)) (q (w 0xc5c516493395b6 0x13842a185aa92eb 0x16540ac8975071a 0x110406a8a2d8b82) (w 0x1af451384070cc6 0x2dc19d800b0df6 0xac00586f90d42 0x23dc2d184ee8cc7))))) (q (q (q (q (w 0xb2c0c78a35123a 0x253c522838c948f 0x1654523876d0b82 0x2cc33182cb0eb2) (w 0x2ac421284230672 0x247c0f7840706fa 0x198e18b8b0a86fb 0x1c1c522c5310d49)) (q (w 0x183c1a280a6956b 0x2cf4319838f0bda 0xcec25284a7080e 0x1bb429886a08bdb) (w 0x2b4651486a29597 0x2ad456885310bd9 0x108c0158a270016 0x17b6203837d084a))) (q (q (w 0x1c1c55ac0bf0d49 0x101c1be842515a3 0x2fc42386ae95ef 0xdf421284230ba6) (w 0x5643884b0b880e 0x1b2586c37d0bda 0x2c1ce87bb04b6 0x20840b185608f77)) (q (w 0x16a459a83e30a72 0x17042ca87bf0992 0x23bc1bb883682c7 0x25d427043778882) (w 0x150c1bb80d51627 0x81c2704b338a72 0xdde36083770a7e 0x133c38a8a531571)))) (q (q (q (w 0x86c2788bdf0a32 0x2cd41bb843b09c2 0x19bc3dd8b330f9a 0x17242eb85df0cbe) (w 0x1bb426b8339080e 0x1b040b185c10016 0x2c34061833b06ef 0x7bc38886a3016e)) (q (w 0x1094211802b144e 0x2bdc2f6840706fa 0x564356466f9616 0xbb4179861a94a7) (w 0x11d42b7879f08f6 0x2fc00587bb15f2 0xd1432a83890ba2 0x17242fe85df04ca))) (q (q (w 0x2e420380a90bae 0x2bdc58584d70cde 0x108c0158a270bda 0x1a1a23ac407084a) (w 0x1b840ab814b10a2 0x11ee15086ed0fca 0xfec2efc1570cfd 0x2b2a1fdc14b0976)) (q (w 0x2cc15087e90dc2 0x1e409245ed817e 0x2fc1fd85ec8bfb 0x2c3d680b308f6) (w 0xdf423a898f07f7 0x294c370447b83de 0x2cc00586f9058a 0x249c33f45ed817e)))))))) (q (q (q (q (q (q (q (w 0x17b2337c14b02ba 0xfec3d6847b162a 0x7be23a837d03de 0xdf62ca85f90bbd) (w 0x37c0728021003d 0x1a943508acf014e 0x107c05986b906fa 0x2c2bf8407086e)) (q (w 0x11b43198489095a 0x29bc2f88615090e 0xfee25381ef144e 0x2b7427a83071309) (w 0xa6c17582630642 0x110400f818d053e 0x35406f80e5068e 0xdf45238acf0d5e))) (q (q (w 0xb2c3528615090e 0x109c19c86b90d42 0x10dc2bf84ad080e 0x129c5138a6f083e) (w 0x2c0f784890962 0x89448b81e286fb 0x68c12485af030e 0xc5c1888325071a)) (q (w 0x19fc0438147060a 0x39403985f90bbe 0x31c066801f002e 0x165435082cb06fa) (w 0x11fc00583fb0d72 0xdf60f784b10912 0x12241be82a11229 0x25bc2d4437d83de)))) (q (q (q (w 0x16542e083cb07aa 0x1a94246873115f2 0x7bc236847f16e2 0x29a1fdca2706fa) (w 0x17ac30884270ee6 0xeb4325864f0ca2 0x101c57c84a90752 0x289c0f7846d0016)) (q (w 0x1be2053c37d07f6 0x17843dd43a9959e 0x1fc423ac3410b9a 0x1a8416589990166) (w 0x2af406a80d901ae 0x29c1e78a530016 0x29e1fd8a2706fa 0x55c0438a4d0719))) (q (q (w 0x33434885af0cee 0x180412d8539018e 0x2af406a839d0ac2 0x1be436c87770b2a) (w 0xf541e583cf0016 0x12c64ba838c88f7 0x1c142e087c31625 0xb2c4db44f58d7a)) (q (w 0xf3c22080d509ea 0x11d227ac00b080e 0xf3c22080d701b2 0x101c27a80b3084e) (w 0x123457c847b02b2 0x11b423f83fb014e 0x29e513837d03de 0x1dba1fdc18f14e1))))) (q (q (q (q (w 0xad40cf81bb09fe 0x2be418a83cf07aa 0x11b4356848d0e76 0x29c160827103de) (w 0xdf61be800b0df2 0x61c0c681650fd5 0x207c57a41658db2 0xa840f7847f06fa)) (q (w 0x22404d40a7814e 0x11d624486a286fb 0x11ee05381ef0e22 0x13d6246846d15f1) (w 0x174c1a080d706ed 0x13d41e781850882 0x30c38486a3091a 0x7bc38e8159095a))) (q (q (w 0xdde20380a708f6 0x269c053847503dd 0x1f7a053c0a706ee 0x49c055437781d6) (w 0x109c01685d10bea 0x2a413283450512 0x1a94093c5fb080e 0x129c53784870c6e)) (q (w 0x11b40538489144e 0x2334588434583de 0x67c0dd854d0d62 0x39c18a87c70b7a) (w 0x1a8435c87e90b2a 0x29bc31b8127068a 0x129c24484af090e 0x29c0f7846d0016)))) (q (q (q (w 0xe6c0a44345944e 0x9e40a4cadb0ab6 0x16f40fb81fb0376 0xc5403e87c70f96) (w 0xb142ca86d901ce 0x1ddc00586f90e4a 0x109a23dc34508eb 0x12a41d68655158e)) (q (w 0x191227ac46d15f2 0x13d43238649024e 0x49e20380a908da 0x11ec1328a3d144e) (w 0xd1605381ef068a 0x2aba23dc6030305 0x39c37087cb0166 0x1a9458a86b889eb))) (q (q (w 0x5641a245eb868a 0x1c1458a86ee8bdb 0x58c39845f18016 0xb1427a41638d8a) (w 0x17b417a85f102c6 0x9f40f7847f0bd6 0x7ba0b1c345014e 0x289c1a284ad024e)) (q (w 0x60a093c0a702c6 0x1904301856f09b6 0xbe405585db0b92 0x109c01682f10262) (w 0x49c05f87d3050e 0x58c0548265144e 0x11b40058407014e 0x63c59c40a783de)))))) (q (q (q (q (q (w 0x49e19f86388157 0x176c26d82d90add 0xd6c0938aea8263 0x4c2093c4070c72) (w 0x109c14482870d3a 0x101c13f843c8263 0x7400c801e82c7 0x1e40fe41ef8026)) (q (w 0xb2c2fc85df0cfe 0x1ae42ca86a10d46 0x2c2bf8437083e 0x12243cd80d5095a) (w 0x58c09380a702c6 0x289c3cd843d009a 0x16b2093c0a7080e 0x2ecc2134163871a))) (q (q (w 0x1a4c511867a83fb 0x9fe039807900ee 0xa5a0fec0b303f9 0x9c43f5816505fe) (w 0x186a16cc2cb0db2 0x249c184830712c2 0x17440a5869104b6 0x2cc01583a90da6)) (q (w 0x36421284230d5a 0x35416c872501ae 0x107c37c87770f36 0x2c2bf8407086e) (w 0x14642764345944e 0x211c51686fa89b7 0x1e2227ac6bd0e0a 0x63c1b088f709b6)))) (q (q (q (w 0x253a26dc339124a 0x1d642e081590962 0xb2c26d84b18596 0x108c21e80b309ea) (w 0xd143cd80d5084a 0x29c093800b080e 0x13543f0843c868b 0x174c0c5854309de)) (q (w 0x1bb420384230672 0x25d4270871d0016 0x17043cd80d502b2 0xd1436087110e3a) (w 0x36a1a2c0a7024e 0xb64494829b015a 0x36e165827102ca 0x186c3b683470ba1))) (q (q (w 0x4ec17b8a35084e 0xc24183832705d6 0x52c348892704b6 0x10dc20f83a90da6) (w 0x1c94513857f080e 0x7f400586f901b6 0x10f4356848d090a 0x1e6c06a80d701b2)) (q (w 0x1be43bb80db0e4a 0x36e513800b080e 0x35448588210f31 0x1c143cd85950b82) (w 0x59600586bd0dde 0x1e220fec1b90cd9 0x1e540cf81bb1226 0x594258873105ae))))) (q (q (q (q (w 0x36c3cd80d508fe 0x1f940538127068a 0x7f43ca42d78016 0xd6421e41fd8e62) (w 0x6d40f1823700c6 0xa541c6867500e6 0x7f42e087bf0f9e 0x201c16b80c7019a)) (q (w 0x1f940b2879b01aa 0x36c23f800b080e 0x5960538127068a 0x17043e181591625) (w 0x239a0fec6bd0e0a 0x136c08d869b00ca 0x3540fe82cb0da6 0x8de0ac800b08fe))) (q (q (w 0x1ae41d684851765 0x101c11b80b3084e 0x9240f14237944e 0x4441f1816b0ace) (w 0x56426384c91626 0x1efc29c84b1052a 0x16542e087c30b52 0x10f40fe82cb046e)) (q (w 0x1e6c06a80d701b2 0x2c20380db02ca 0xd1423f80a7024e 0xd6c197863e81b7) (w 0x269a0b2c485080e 0x1a8a0fec12701b6 0x35c06c843d02ca 0xd1406d879b03fa)))) (q (q (q (w 0x36e0538407144e 0x2cda0b2c12708e9 0x28f435641fd85e6 0x49c0b2823784ca) (w 0xbac3df416581b6 0x2494562878885af 0x2bfc184883085b3 0xc1c418432f8aa6)) (q (w 0xc921a2c1af0c3e 0x20c41a28155044e 0x1384182820714ee 0xd6c4ba832f0b72) (w 0x1a7c2ca85c106c2 0x18345c38a530d72 0x17342eb86710bfe 0x2e405f80c1158e))) (q (q (w 0x13406a8a270016 0x29c3cd8407087a 0x49e09380db02ca 0x5920aac019121d) (w 0xb64398432f8be2 0x289c16b85ce85b3 0xd641b082d908fe 0x101c2138425009a)) (q (w 0x29c3cd843d065e 0x36c203812702ca 0xb41798b2482cb 0x35c3e982870262) (w 0x1094213816504ca 0x1e6c21e804d024e 0x2c20380db144e 0x15442b240a7814e))))))) (q (q (q (q (q (q (w 0xc24127832481b7 0x17d411681ae824f 0xc140a3413184da 0x6d403981e282cb) (w 0xb661a08b4485af 0xde45bc43298652 0xe3411a81e2865f 0x6f428c81e4868b)) (q (w 0x11d610785668753 0xa24143820d0305 0x6ec27d8782841b 0x12c6296852b033e) (w 0x2b1426dcb8f0ef5 0x14ac2948aef0f06 0x2c05386ff0a5a 0xcfc1fd877a89eb))) (q (q (w 0x14b42958aef0f06 0xce400580a70dfe 0x1dec0598a6887f7 0x98c1fd89a3084e) (w 0x1bfc296852f0ade 0x29c38b84070016 0x2c37f87170596 0x167415c43fb814e)) (q (w 0x1cac258826309ea 0x101c297856f04ca 0x2c37f83fb0a5a 0x99400587ed014e) (w 0x14b4203852f0ade 0x2aaa005c0a707f6 0x1b7c28840a781ce 0x24d2258c51b07f7)))) (q (q (q (w 0xd1227ac0230056 0x146c2c44295852a 0x16760c58862868b 0x173e06f80e50e91) (w 0x1cd42d483b90991 0x1cb22e9c5950b82 0x11fc38045eb8166 0x1e4400584d70eea)) (q (w 0x1eb22f6cab10016 0x122455845f18166 0x211a2fdc00b0d6e 0x17ec2f645ff8912) (w 0x17ee2e0891c8bdb 0x6d40f18295143d 0x17040c787bf071a 0x180623f87ac852b))) (q (q (w 0x3343a48073052a 0x1e4437385fb0166 0xa56005877f1446 0x1adc244886d148d) (w 0x101c35b84890be2 0x1e443bf82950eea 0x218c0d142958016 0xa562f682948be3)) (q (w 0xe3455d88f50be1 0x8ce0f281e90466 0x1ed22f6c63d053d 0xa522f8c07301ca) (w 0x1cc33645fb91e2 0x17fc35c461180ee 0x17ee20385fb0eee 0x23dc14d8a2509d5))))) (q (q (q (q (w 0x18e60c7851d146a 0x1dda31ec51d115d 0x18e4059863d0b96 0x101c2fd87810d72) (w 0x17fc35845fb852a 0x16fc4fe85a88c73 0x18f423f88468c7b 0x1dbc19f863d89a2)) (q (w 0x18fe14d8575080e 0x101c19f863d0c71 0x17b63ac85ec8c73 0x146c31cc6390c7d) (w 0x18f614d82410aea 0x6dc0f280730961 0x15d4120863d0c72 0xa7c47b829b071a))) (q (q (w 0x29aa31cc4370eb2 0x18f639a85a90772 0x1db22f5c5eb0c71 0x17ac3578241110e) (w 0x25942a489c08bd7 0x18fe0ac81248c73 0x18e41c6831714a1 0xa542f5818702d2)) (q (w 0x1fdc11945eb8bf6 0xcdc4164233831e 0x288c119807700e6 0x107c2f5851d031e) (w 0x1a0214ac5fb052a 0xf627684eb007a 0xa7c13981870345 0x6a427d45eb8532)))) (q (q (q (w 0xa5438e41a98aa2 0x17ee2a6896e89f7 0x2c14a88f10e35 0xd143f088588c73) (w 0x2c38d84fb0b7e 0xa5438986390e22 0x18e428e87f48c73 0xa5427d800b0e36)) (q (w 0x13ee4ca8422852b 0x1f0231ccb0f1639 0xa5600582950392 0x2ae22acc5590b79) (w 0x2e542e946418aaa 0x1d02322c77f02b2 0x138a323c495093a 0xa062b784270502))) (q (q (w 0x9ba325c0d91639 0x2b6c2de426f81ca 0x67c157464f828e 0x1a1e00587908d03) (w 0x1a1a36fc1bb0961 0x21e40d146e18b86 0xaec2d987a08e03 0x146c384c1bb154e)) (q (w 0x2b1c5958a6e8e2f 0xcfc06184270ee7 0xa54398874b080e 0x1dda3cac407108e) (w 0xa54370c6e1111e 0x1e6e16289028f33 0x20e435b479f8f32 0x1b7a3dac4070f5b)))))) (q (q (q (q (q (w 0xb4447846df81ea 0x229a3e1c6870f77 0x14742c447df862a 0x1fae16883448fc3) (w 0x1e7c3e187950eed 0x1e543f087808f2b 0x1e56343879905a2 0x2c9a3ccc60f1679)) (q (w 0x27521b3c36706ca 0x6ac590479f87b2 0x1fb60a989c68f87 0xcbc0c5825f03c5) (w 0x28f435b432f80f2 0x17043d687748fe3 0x2c3ca8295080e 0x1fde0a989268f5b))) (q (q (w 0x101c16c87730845 0x30c05c84a5094e 0x83216cc295080e 0x108e1a085c90c06) (w 0x1dce12f825d0345 0x23bc1ac8ac50f0d 0x18142f0481f8882 0xa5405f86b68c0b)) (q (w 0x2166396882d8016 0x218e18383091641 0x2522436c8750a29 0x9943f8488f860e) (w 0x2c203881e8fe3 0x21643bf800b0e5e 0x2c14a87f10016 0x1cbc3f78902903f)))) (q (q (q (w 0x108c21347ef8016 0x99406c80d7105a 0x724203881f0fde 0x21643d68747052a) (w 0x150c3e644238016 0x1e542df84228f5b 0x188e1f786228fdf 0x13ea40fc4670995)) (q (w 0xcfc26882810b1e 0x1fac3944281880e 0xa0439344fb8f36 0x13ec3cd82d10fc2) (w 0x1fbc3ca8423052a 0x23c41a2876e89f7 0x1f843b6458f85a2 0x163c14082d111e2))) (q (q (w 0xb441a286b08b1f 0x1fbc2c784071072 0x20b614a87950846 0x101c51382d90f25) (w 0x1fbc27d882d0b1e 0xb6614a87950846 0xb6421287db050d 0x1fbc27d8265080e)) (q (w 0xb663ca8595052a 0x16b4250839b13a9 0x13ee28b859512ca 0x16542db854d11a9) (w 0x1b5c4e8458f86c2 0x1b5e11f82ba8b6f 0x1382366c9410d99 0x24ec18b838d0f5a))))) (q (q (q (q (w 0x1eb624486b68f2b 0x1e16274878509d9 0x143a02ec05d0a21 0x1f6e0d1884f0aae) (w 0x6623f7c3791431 0xc4449f482d801a 0x101c41c86a0909f 0x162e164858a9073)) (q (w 0x1cd242cc151064d 0x2d4a453c5a911f6 0x26ac28448af860a 0x99c2fb48cd87ea) (w 0x20e6466883891f7 0x2f4a485c46714ad 0x1c9a487c407173a 0x2e74357890f147e))) (q (q (w 0x28fc392490f880e 0x119c28b88a90d5a 0x1aba454c90f14ae 0x1a0e05f84070d06) (w 0x1a0c52b84670d59 0x1a0e41c88a9017e 0x69e03381a703a9 0xe441cd84a11041)) (q (w 0x142452889d50486 0x22a62ca841f0db2 0x2c5c170c2e10601 0xe4430085950f7e) (w 0x16544548a5113aa 0x20043cf85088c03 0x2fc356879f88ce 0x20e434185950c02)))) (q (q (q (w 0x295c5ce86fa8c03 0x1e7c37c840708ce 0x18042ca88390df2 0x19f633e85a88d07) (w 0x180434180bf0d41 0x1a0e29c8baa8c03 0x59a41cc3550f09 0x16fc30048a984ae)) (q (w 0x14241ec86468c03 0x119c2df85d31002 0x21bc28287c68ba7 0x174a487c31501ce) (w 0x242a2e9c4d702b2 0x174c389879f0b7e 0x16542df88cd0e22 0x6fa2e9c6010dda))) (q (q (w 0x153c5c541bf8aae 0x39c499886a8c03 0x2024397479f862a 0x2c543f8872e9217) (w 0x1ed638d87b50eea 0x19c0ea47f18ba6 0x24762a6886a922f 0x914436492982ce)) (q (w 0x2cfa048c091011a 0xb141bb424584e2 0x21b61658b8086ef 0x2c0240dc32d1035) (w 0x289c59d4933944e 0x1f6162807c927f 0x17aa38bc2c70e2d 0x1d6410245eb9396)))))))))) (q (q (q (q (w 0x23e00a808e840b 0x2e4a197c2c5065d 0xcac1b349498a52 0xd9e29586008657) (w 0x4c2048c23d0121 0x1d2c4a64131800a 0x18062e288c0847b 0x23a4a6c45d172d)) (q (w 0x15342b2408f8736 0x24ec1538820929f 0x258624484ba854f 0xfd45ce86af02a2) (w 0x2e743b64985880e 0x101c16788f1130a 0x145c16787f4930b 0x285a4c2c5d3130a))) (q (q (w 0xb0c2df8909062a 0xb0e4c285d304e2 0x21cc55887950e4d 0x1b1440888f10e4a) (w 0x1ac2362c5bf04fa 0x13ec12b82eb10b2 0x23c43fa876f0a42 0x21662df841f059e)) (q (w 0x1a7c484c1511125 0x263c18b838c931f 0x1fd429084fb05d6 0x107c256858f059e) (w 0x1db227dc8590b7e 0x1b643ca458f8d9e 0x13ec2c782cf11e2 0x13ee2df86c50e5a)))) (q (q (w 0x1af439687950df5 0x261416185bf09f6 0x1dec16c42c38ba6 0x163e45282c289f7) (w 0x1cb42c7851d09f5 0xef42d442c38586 0x13ee2ba82bc877b 0x154a2c7c2c30f69)) (q (w 0x54435b45d39712 0x1b3e3d686c58976 0x1ed6161872d87ea 0x170437387950c89) (w 0xb0c3da87750c8b 0x2c38b1e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1182075622925584638699248678375628351238979588),(4,9335178454535558733856),(5,8120885333),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,80273342496796),(23,6789194545579405975685),(24,846777897163235461),(26,972885833756622981),(30,8560320698774942154901),(40,7969934780135912947860),(41,972895727750643847),(42,1044962122310688903),(45,126457663250575),(46,8560329705973257265287),(62,100616858050722),(71,13892845703),(72,1040455773099253903),(73,7600779218981177393286),(76,9445872495206566863053),(79,8744693534779314937998),(83,1013428675763691668),(84,391858251249393671),(85,1031427681043259561),(87,14161494171),(88,7748447747163028619411),(97,47834259185671),(109,56630217932847),(147,3691372576),(151,65289927286972264288927876),(152,10847144930335655264275),(164,72241804080034195042386066),(167,436899746758762513),(170,981897982156013608),(175,140754200223925),(176,7674633757517434462344),(177,77380587633858429484122274),(178,87970997715007),(179,7382769712),(192,10773132750418941878276),(193,10773348923201055662084),(194,6375989316),(204,810742502202318980),(205,1026924631305814181),(206,68915560935102388437680260),(209,102266259734690),(211,56628070391815),(212,56631425949743),(214,10846928735012546469897),(215,10847144907794660253702),(216,10847144912193109417990),(223,1044962122512392367),(225,819750800968704134),(226,1035927981531660455),(227,1035923583082487942),(230,76170886956420413016080517),(237,1121523314164293729),(247,119860593524764),(249,51131451834397),(250,1806001728584532012),(254,55528894382125),(257,855784544581083175),(258,828762948898046100),(261,60478508638253),(262,88255274419400942389723140),(265,97318457376933),(270,125355601207437),(281,76473118411300978417803400),(283,1008859098793828405),(286,5111414835331860794593193176145959),(288,139104932864184),(290,125906363785349),(308,47833319546887),(309,13503503106795610161193),(310,47832447107091),(311,16912670852),(317,837769598330101906),(319,815244450481340432),(320,77380586971763857009844277),(321,454893802491338793),(330,92914571714612),(338,9298203974172413624516),(339,77380587633864479751241890),(353,1139476682261569556),(363,6789194548878142374023),(364,92915846799445),(366,262474118076930293647676858374),(368,105016045502636),(370,119859586490514),(371,124258908332187),(372,32988100558865),(390,105015844151461),(391,1071959526927032454),(404,32039855016569794759639046),(405,262474421489161483201370275844),(407,8449433037410657386641),(408,887298196832829572),(409,896305396087570564),(410,950348591616016516),(411,124804368744580),(418,1153058409308160169),(420,11953940565911115702276),(425,788221754749403278),(426,116561924366468),(427,125358017388676),(430,56631426146372),(435,33551491928950896100589612),(436,12027736550504854511622),(440,126458200178887),(441,136904768659625),(442,126457663250566),(443,104465886945415),(444,105015642783906),(446,6494042131851214160008),(452,192420978090061),(454,1139514621721690274),(455,15053020595190753755202),(457,923326993851793540),(459,119989023840511190087385094),(460,932334193106534532),(462,6375989296),(463,986377388634980484),(464,53330475032593),(465,119860593524899),(467,100062068441142),(468,69823915520285844989608071),(478,9445872513899808006341),(486,279256165937225769),(507,138548129570897),(509,8560329705974331129990),(520,15052948535398095282194),(524,120411020517526),(526,136904768659637),(529,1116985623434682453),(533,66801010733996155004666020),(569,14757823148216879308818),(570,43983686705189),(573,14315123785353289572356),(583,391858252256043027),(600,75264155684703894810968198),(617,16913375373),(621,1026880095849824341),(624,140749166706850),(634,6509731845),(637,1130507972356915350),(644,16980582638),(659,212945636320753039272520499204),(664,53332018634781),(665,119989097627488584571437060),(666,138544169787413),(667,34088081924117),(671,1639370194458083372),(676,130307430383788),(677,138554371571884),(681,1648378493358686254),(684,137452846563503),(685,131407076245678),(709,140754200232119),(712,56630687752199),(713,1819512527668027438),(718,9335097462319832473769),(731,591805464999363113123472277638),(740,1751936540138848260),(741,436895898602283028),(742,1769950938648330244),(743,136349576364152),(744,1787965337157812228),(745,33551602663459632861003820),(746,1751958533056086060),(747,1823994134176776196),(748,3318039),(749,1842008532686258180),(750,486444291267928132),(751,10804756496),(753,3252489),(754,3318025),(755,122406174453919455710953476),(757,6936804533563708219540),(758,9445872477612232966292),(759,3318037),(760,1013428675763576967),(761,3173137230899041058820),(762,47832917008403),(763,262470492037476332793191841836),(764,139104998924305),(765,16040960080),(766,7969822195093433647249),(767,454916894383292445),(768,1139547610023633080),(770,2400521),(771,3252517),(773,3350821),(775,3252519),(776,138549807693961),(777,1012661248817965633038679588870),(778,3350823),(779,1769972931565568044),(780,14352044320389790793794),(781,1783483730447679532),(782,14499618272979467206722),(783,1819512527466643500),(784,1842030525603495980),(785,262472305979671135590703185948),(787,3350847),(788,14610298722576773791788),(790,3252549),(791,3318085),(793,14942340130748496445506),(794,55531511914532),(795,14610298737421724516418),(796,252563948965760251819355848708),(797,1152978134153748521),(798,77380587633862830483800280),(799,1013428675763404936),(800,139103724904655),(802,76473708689095285252218965),(803,9335065932723052249140),(805,16949421679317904687820941075666845700),(807,1126026363431813270),(808,3318111),(809,9335097462319832539309),(811,3219821),(812,80273342496875),(813,756685010740740136),(814,1026900988382969956),(816,954843394345042004),(817,16779108527),(818,32946918338680239438708780),(822,138548264091780),(823,123705863159836),(825,963850593599782998),(826,819735405523927094),(827,1008886589873487968),(828,810728206269186100),(829,657604719426961424),(830,9445872513899271258321),(832,91812912316438),(833,15905456169),(835,138555108810837),(837,454900949786730537),(843,414377900465774601),(846,454892702778163205),(851,16911933493),(858,123615875086332472095555588),(861,138003139313814),(863,9194569796),(865,1071974922103275670),(866,1116958684795863120),(867,136904768676021),(868,2150098844208105591415719610859524),(870,2150098844208105591414070947512326),(871,1116958684795805776),(873,815244451354149009),(875,8818399452329718177942),(879,75264155684703895750516887),(880,1157563648538484789),(882,16980385982),(884,1121523865061089449),(889,8412539555860442251412),(896,130853562056866),(900,77682044239922806981468310),(901,29140279623709),(907,9482747977199800098966),(908,441403896880578610),(911,8560329705973257527465),(918,136347495702613),(922,9445872513899271258316),(924,77380587534781988810170516),(926,9297996783847522844820),(927,138001058799764),(928,981897982156111924),(929,828761848245551251),(930,7969952807730374058131),(932,1116972980930379896),(934,6789226075725002719382),(940,101167217795220),(947,9150648035979233132708),(953,837766848812695697),(958,1026940575633997924),(962,626467786025566774630070681732),(967,100617462005910),(969,56631157776466),(970,1153060608197173410),(971,136347495407669),(972,89162190343223924555874370),(973,17181368489),(974,56631157776406),(975,137454390010016),(976,1071984270166614182),(977,17181819091),(978,51682885394454),(979,959359089606967336),(980,34088551882774),(981,140754468831452),(982,1116958684795871317),(983,14497276114),(984,116558367064148),(985,1062970470419071028),(987,60480052568134),(988,990910679573217461),(989,16711950505),(990,32040039506532928642973762),(991,139103322210492),(992,101712879058984),(993,17614360195764928077432756408097587204),(994,139104932921560),(995,101167352037526),(996,51131451678741),(997,101167352135830),(998,140754468831420),(999,77380587359119061139497122),(1000,81919253839900),(1001,30240126828564),(1002,76473782309392211704676384),(1003,1116974629257904180),(1004,959370087072440467),(1005,70126220951326327857029282),(1006,120960709206197),(1007,16711606450),(1008,1153058409173942441),(1009,12819111984),(1010,101708449873960),(1011,101716167409692),(1012,101708449775644),(1013,140754200354985),(1014,6510329873),(1015,6789226072425796648999),(1016,9334863241596990316629),(1017,1026940575633998021),(1018,139104932921528),(1019,6510067729),(1020,1153060607593250925),(1021,950360688727212182),(1022,46733808001044),(1023,139103322153148),(1024,140752589619408),(1025,9445746396066468855963),(1026,10134519894),(1027,101166009729078),(1028,32989040254996),(1029,10805018672),(1030,15973638334),(1031,1121512867863625780),(1032,136901613240372),(1033,454896551270432809),(1034,45633759518740),(1035,13221101638),(1036,17181941998),(1037,32039670540121858879045636),(1038,17614360195764021198591594200123359236),(1039,1153058408905703584),(1040,77380587633858430155210914),(1041,9335178522162771918896),(1042,1013429776952729733),(1043,968374537145385129),(1044,32989040255012),(1045,828762948898160788),(1046,810742502202318983),(1047,54429986775078),(1048,34088551882790),(1049,1126024165750956215),(1050,454892702644117542),(1051,1648376844091261006),(1052,5132024103121443089840328007811204),(1053,6510313504),(1054,138000387637410),(1055,2751774728),(1056,6510133256),(1057,11878760480),(1058,55531511914516),(1059,55531511914578),(1060,1026920776303419446),(1061,81919790981188),(1062,846777897297813668),(1063,12819202210),(1064,53332488224785),(1065,6510133316),(1066,55531042111558),(1067,141303956144228),(1069,436895897662758932),(1070,55528894308390),(1071,828761849185280148),(1072,53332018462749),(1073,262463237929061735117369688068),(1074,436895898602676292),(1075,1134960438116237332),(1076,53332622876701),(1077,16779165879),(1078,1044934630695026821),(1079,140754468847806),(1080,105007051751446),(1081,819708464737198134),(1082,117661570228358),(1083,30240126844950),(1084,1949883),(1085,45633423851542),(1086,8560320698775009263749),(1087,8449599696438547349637),(1088,1126024165952250003),(1089,113260906021007),(1090,116554742792225),(1091,6510256157),(1092,16913170529),(1093,6198542904664877498400),(1094,436896998315434013),(1095,1819512527802261548),(1096,139104932864183),(1097,4026867744),(1098,53331011903495),(1099,138553096519884),(1100,136904768684213),(1101,7674566190327676371077),(1102,7674732831760427630725),(1103,6510313489),(1104,98962556485665),(1105,16912982191),(1107,633901773896604307323291893920),(1108,7382769705),(1109,140754200363223),(1110,1121527164670107874),(1111,860244157368016937),(1112,15905701936),(1113,7248150545),(1114,17249017952),(1115,972895731307806868),(1116,14647138180723541983236),(1117,60480052420678),(1118,495452589698629654),(1119,136903627808918),(1120,1153058408905744568),(1121,1044962122512515238),(1122,69823804902881143901438114),(1123,120411020517574),(1124,55531041751060),(1125,74961370777936232245657720),(1126,139104931815465),(1127,8412562077158187901096),(1128,123151745204276),(1129,950360688592978068),(1130,495452588557656105),(1131,7969822201691711471749),(1132,118209849516195),(1133,1071983720074371111),(1134,1040455769877504071),(1135,4726373431238916359465472586301590),(1136,972878685320429701),(1137,990910679573217413),(1138,1121523316177961144),(1139,4563542024),(1140,4563738641),(1141,633901771609009859601386586180),(1142,7933045790087140098086),(1143,56630687973398),(1144,16711950520),(1145,972894631594852533),(1146,1022420481855627428),(1147,1022418282630906004),(1148,118211795779765),(1149,2150158270771006118239079124811820),(1150,130303671771268),(1151,43985028849681),(1152,8523224525002509566087),(1153,17181376695),(1154,8449437547608159715461),(1155,1126030761008660642),(1156,53330340814877),(1157,9150404781666843664404),(1158,16778772591),(1159,9445872504553623453879),(1160,463926292795170823),(1161,56631627538470),(1162,12147146780),(1163,26391030841351),(1164,9335065929974743187604),(1165,7969952822021810364549),(1166,16778715247),(1167,1499317),(1168,1130533264211607716),(1169,2324537477657939705879),(1170,138553766617157),(1171,4161011729),(1172,137451235188784),(1173,66498890031610684440100996),(1174,9335079445721628975314),(1175,66498779058364432614293574),(1176,846777897163571333),(1177,1918587496001439842308),(1178,6510116872),(1179,56826302738913760392159300),(1180,382843355748802580),(1181,17181941950),(1182,16040960048),(1183,1918587497101152796676),(1184,238715522013962260),(1185,60479918178381),(1186,495452590638030889),(1187,9335178504564478705696),(1188,32946955232168386186657838),(1189,876585),(1190,1040455223410622626),(1191,16039673904),(1192,53332421550148),(1193,99515802632276),(1194,4501460462632102674469),(1195,130307430523052),(1196,45633893752854),(1197,75319768064036),(1198,7674777876553801015436),(1199,855771900198133895),(1200,436895898468089885),(1201,463924642386993193),(1202,139104932700348),(1203,8117540287063797440645),(1204,3726602628795891785736),(1205,247725470047715335),(1206,121501739794452),(1207,15905701968),(1208,876624),(1209,1117010915222388856),(1210,140749233717398),(1211,17181941943),(1212,1139542110049312935),(1213,463918594536169513),(1214,247725470584791078),(1215,15053034108739421585474),(1216,138544975355957),(1217,56631425687559),(1219,463924644199129120),(1220,105007051849766),(1221,59380540940356),(1222,55531578957860),(1224,122407539720160235898421252),(1225,12684083232),(1227,7268863942938726662278),(1229,139103389237426),(1230,1135044561695670462),(1231,968378385771675814),(1232,968389379813982343),(1234,76170591758970140204089492),(1236,454917442997919749),(1238,981902380337037398),(1239,137451704811561),(1240,8412688192243149996164),(1241,1026939476591943827),(1242,7969952822021809815560),(1244,1576312102623821902),(1245,1121517267924459668),(1246,463926291654434857),(1247,118209849516210),(1248,139104932954300),(1249,137452846637246),(1250,123159329734855),(1252,454892702174257172),(1253,103366442524835),(1254,1130504673687797908),(1255,118211593429015),(1256,70126220951332925597876358),(1257,7969952822025031950483),(1258,140754267455694),(1259,140754468782286),(1260,8523368657781697724548),(1261,6493974569610130817159),(1262,53331616104480),(1263,32040039506532928844300354),(1264,2150175607070007445843803644641312),(1265,56628540227631),(1266,463901001544548359),(1267,88255311515560969450618884),(1268,131407076188294),(1269,131407277514886),(1270,140754200223928),(1271,62871669684270893737582734),(1272,136904298922168),(1273,884753),(1274,9335065929974743072916),(1275,1153058959198314630),(1276,55531042029576),(1277,15101255890),(1279,6510329888),(1280,7969822201690503389317),(1281,118761685434515),(1282,118759605018759),(1283,6913015887),(1284,972878685320413319),(1285,9335178527112722612397),(1286,1532015),(1287,9187550532977523703905),(1288,56631157776469),(1289,1121526065091354820),(1290,450660955346235410771977764998),(1293,1121527164602982497),(1294,55531914567716),(1296,391858249034440711),(1297,125906229469331),(1299,67),(1300,6510313501),(1301,140752589652184),(1303,1013430876733325493),(1304,17181941823),(1305,140754467389472),(1306,1031427680908943508),(1307,1761493),(1308,77379554463060768196919446),(1309,29140413816852),(1310,46732801359901),(1311,46732935602205),(1312,1040455772629680294),(1313,34088417493021),(1314,819708464200073269),(1316,454893802491289620),(1317,9335174015816044224660),(1319,828755250236260497),(1320,16980582590),(1321,10805313564),(1322,34087612186641),(1323,1153058409308528856),(1324,8302007727800557535380),(1325,136904768757976),(1326,120411020517511),(1327,118761685901447),(1328,136903627808903),(1329,81917643235378),(1330,30240126771220),(1331,986407079945396372),(1334,32988570296337),(1335,123314344747336099095494722),(1336,1040457421158686884),(1337,120960977617050),(1338,140751515803838),(1339,901137),(1340,140754200232117),(1341,138554371571901),(1342,1121523315305283753),(1343,140754200223913),(1344,7382630441),(1345,6308945987),(1346,136904701567145),(1347,53329871110173),(1348,53330475188253),(1349,105009870503965),(1350,972895727750643848),(1351,83016819294246),(1352,972895729361256584),(1353,136904768684215),(1354,2028404387190916764624879892971526),(1355,972895731039461526),(1356,100617260679318),(1357,53330340872209),(1358,139104932790456),(1359,140754200207544),(1360,22542404427784),(1361,9335065929974743187652),(1362,139104060448981),(1364,959367887847833764),(1365,1013428675763421332),(1366,136904768659639),(1369,972878684649226273),(1370,819701865049923605),(1371,981901280825409620),(1372,16980492513),(1375,1153058409375260841),(1376,1153058409375604949),(1377,71335183677961894706446504),(1379,15089819494550180372486),(1380,139103322136766),(1382,8043640691637190017166),(1384,819754093932625941),(1385,123709488152759),(1386,8449626711987856973988),(1387,119311306784854),(1388,224308627234874),(1390,391858251249369095),(1391,1008926177124515936),(1392,463901001544704022),(1393,1121513419298078901),(1394,972895731106496695),(1395,968375087236792486),(1396,140754200207541),(1398,495452588020785190),(1400,60480052568151),(1401,16912916534),(1402,16911876148),(1404,32040076422541273222185026),(1405,6778798157),(1406,6778675277),(1407,1648378493358686247),(1409,52232104493064),(1410,55528894341140),(1411,7969961814929628725395),(1412,569517103203430547493825347719),(1415,5369094183),(1416,33249149793584996378312770),(1417,1153016073479782550),(1418,16980385975),(1420,53332622811168),(1421,136903760986196),(1422,252559716987521837668862312452),(1423,12876304794493026664514),(1425,71939646596753318401589398),(1428,14905446626106859135008),(1429,53332153065540),(1430,118761685704851),(1431,454892702778335252),(1432,100617462079638),(1434,12685050031),(1438,119687567288493311217205314),(1441,1067476821242126496),(1443,8117526774614708363397),(1444,117661570228361),(1445,454892702644117512),(1446,7969952809929598738592),(1447,1071984270166999175),(1448,972878685320405128),(1449,463904850171043881),(1450,463901001410486280),(1451,7969952807728964501637),(1452,56630687957060),(1453,423386199232012307),(1454,121502545084448),(1455,140754468790447),(1456,972878685320413331),(1457,7969961814929762943112),(1461,1639370194458222636),(1462,109408185655376),(1463,238713322386726929),(1465,16779165759),(1466,2751758344),(1467,7969961814929762992278),(1468,104465886945446),(1469,968375085693042824),(1470,12282306726),(1471,1842030525804879918),(1473,76169189653278907144962212),(1474,14497276102),(1478,959370087072440498),(1480,463926292795285545),(1484,12684083241),(1485,4161241129),(1486,55531042127892),(1488,8302025743299115614368),(1489,454917444138770437),(1490,53331481591816),(1491,454917444944371744),(1492,17613609726801645310645872814238875652),(1493,7248412713),(1494,1639370194458124332),(1495,4161241133),(1496,436895898468458528),(1498,12818284576),(1501,53332488618013),(1502,26391030702085),(1503,138550881722422),(1504,891803995751981191),(1508,7248404551),(1511,9335083949869669654692),(1512,7305658333200229924999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752319,get4 s2752319 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752319 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164a2c7c0e70409 0x179e141885d0bce 0x233a3dac15113fd 0x87c14f485985fa) (w 0x1d641c681a30f9a 0x162442c852116be 0xb3c05985bf10b3 0x1e562df8794914b)) (q (w 0x2cc1678759114a 0x1562452c7f10586 0x1d408e4559862e 0x263e452872c930b) (w 0xb0c05982cf10b1 0x1fc44c787750b7e 0x145c2aa88ac8587 0x1e54161485989aa))) (q (q (w 0x263c3ba86d90fe2 0x69412b81d08587 0x229432282c28f2b 0x8d42dd42c38fe2) (w 0x1e0c140877a846b 0xb441a287e105b2 0xb0c14a82c30b7e 0x14a429684da8503)) (q (w 0xd161c685ea852b 0xa043c584230585 0x15e415b42818016 0x4b6096847c8587) (w 0xb0e07382c50585 0xad42bc82770fb5 0x1b22211c1bb06f2 0x11f6582828b02fe)))) (q (q (q (w 0x1cd226dc5c51581 0x127c0aa452d8b2e 0xec21a45eb892e 0x19161a8887d0077) (w 0x2ada364c08b028d 0x13ba39ac495093a 0x159a3f0c5410696 0x7ba3f8c20f0412)) (q (w 0x21f20f7c497093e 0x1aa2452c4d50322 0x164c23e498f8936 0xbbc17b861e88fb) (w 0xcf41f783b2932b 0xbe430f43b38a76 0x2bf431b42f185e2 0xbe621f88b9081a))) (q (q (w 0xa9e2ca85c1054d 0x208e175831d1045 0xc9a4ccc3fd156d 0xa2e179828b0412) (w 0x110a4d1c3f51755 0x269e06c82af009e 0xe8c00c801d0661 0x1a4d5c3510696)) (q (w 0x2afa0b9c17902e6 0x1ce238bc51b0e2e 0x26de2e2846114ae 0x5ca4e3c4151355) (w 0x22c20b9ca2704ca 0xc5c12348b18462 0xc024fec25d0112 0x103421f4a1785c6))))) (q (q (q (q (w 0x17242f480c49433 0x103c5ad4a1f944e 0x22561b18894944b 0x17da516c257150d) (w 0x8a41838a478916 0x12ec10484a7094a 0xa144ff83270642 0xfd413282f502a2)) (q (w 0x29a641284c4949b 0x29ae231842f082a 0x2a9e12b825b0d09 0x1ab2557c0670bad) (w 0x2aee4048ab185ea 0x294a4b5c0d912d5 0x126c2634abd85ea 0x2d405d85d69583))) (q (q (w 0x15cc1ab8aa2958b 0x145c266863d0132 0x126c2e280cf021a 0x11944db860109b6) (w 0xd5e4ad81228133 0x20d226dc2d114f9 0x2882101c8130406 0xaf40cf81d5008a)) (q (w 0xa1c36682630ada 0xbc656282f08c7b 0x1f1a366c2651025 0x10ac277483581ce) (w 0x256e20a857c8857 0x26de188831504f5 0x1654510c3171041 0x2b161688a9e94fb)))) (q (q (q (w 0x2b7a565c6810a21 0x16ea567c497093e 0xcd45514adb94fa 0x29cc5178a169547) (w 0x285e24d87bf082a 0x29d43d18a2f05c1 0x29ce23184c307b2 0x165433e84631001)) (q (w 0x11942c54a758936 0x2bbe1d1833495d7 0x2bde2d48541156d 0x2ca2580c2f50d61) (w 0x122c25d4b05932a 0x92c1924b0b87da 0x1bca582cb050612 0x1a9433f80d102ae))) (q (q (w 0x2a860358aa08de7 0x268a519c2eb1465 0x1a843d589a38a72 0x1bba3d5ca3302a2) (w 0xfc44bb85f7060e 0x8a437886ff04a6 0x12ec25384a504ae 0xbac1938321096e)) (q (w 0x95c518831e9467 0x28cc0a886a1161b 0x1eae17587ab08fe 0xc94190824f1329) (w 0xfc43778633111e 0x12dc25d8977094a 0x1a841e3820702a2 0xf0c23f85eb0a92)))))) (q (q (q (q (q (w 0x1bc42ca87cd0b5a 0x24f42dd43c78dfe 0x95c19283050f9a 0x27a2f5c3c707e3) (w 0x2eac2a4808b07c6 0x14e41e1867f03de 0x54c2ca87cd0b5a 0xf1c2f5814b02a2)) (q (w 0xf1e4d185b0813f 0x98204fc7ab013d 0x272c36045b1842a 0x98411c82348bd7) (w 0x24f651486a0846b 0x16542d689a388fe 0x2eac1f189ee9397 0x1f3429c8543046a))) (q (q (w 0x127c0f7867f0116 0x52c0a88153078e 0x1eac04f89cb07e2 0x27c58686f8813f) (w 0xc240b941ef85d6 0x5344ae8690846b 0x28c419243c78296 0x2eac1f183c707e3)) (q (w 0x152410c822504ae 0x1f341e185390df2 0x16542d686ad159e 0x20623d5c09f03de) (w 0x1be412b85630a9a 0x27c0f787cd0a72 0x8941f183c6813f 0x14e42a48bab0432)))) (q (q (q (w 0x1bfc3788a4c83df 0x28c1da84008a93 0x10cc19c893500ca 0xc040578221095a) (w 0x17dc29c82d50b5e 0x1e9c1fa8b0b0ac2 0x51c0a18555010e 0x15340ab80e70f3e)) (q (w 0x1ed425384a50b7a 0x94c18285490dde 0x1c2c1908249049e 0x1bfc37886ed05ea) (w 0x16542fc868502a2 0xc84129888e8a93 0x93c3ea47a7864e 0x18cc3d382eb132a))) (q (q (w 0x2c2c25384a512bb 0x1bfc37883f513fe 0x247c37749cb82a2 0x15262ca85491396) (w 0x15244f7c47f1075 0x22c42d7454982a2 0x15262a486a09467 0x2634526cb1f0921)) (q (w 0x2c5e1338812961b 0x184c13689a90655 0x134448881a509fa 0x184e037811a8657) (w 0x244603483431269 0x1ad65418a250d69 0x176c35a87a5134d 0x1eda35aca251506))))) (q (q (q (q (w 0x17da3d2c54f06ca 0xc942ca85af1162 0xfa417582f705de 0x120c44982571296) (w 0x2c6425b84b908fe 0xfa6513854902a2 0x6c42b784d903a1 0x185c30a86b505b6)) (q (w 0xd842a986690ce2 0x10f421f804d1222 0x2eac18f853d0462 0x11c412b88231502) (w 0x289c1408a4d081a 0x12d423f84b90b2a 0x6c41d88baa8363 0xfa41fa894b096a))) (q (q (w 0x103c2ed41b18a92 0xf4444a8911087a 0x12d424886491502 0xe2c1c38a270502) (w 0x15241f481b107ca 0x16540a880088363 0x2c5a004c54907ea 0x217458789490b26)) (q (w 0x7c417d42db9756 0xcac4478553063e 0x1864312838f0c66 0x1a8a0f8c61d0cd2) (w 0x14f416d81f10de6 0x54c12b8a811756 0xa0452686330976 0x252c25284a7144e)))) (q (q (q (w 0x6c62a481b10012 0x15240d8853b1755 0x103c22041b187ea 0x224c175894683e3) (w 0xbee1f284b885b7 0x94617b8251064d 0x260d880090d5d 0x21041bf80690691)) (q (w 0x7ac33241b187ea 0x6c41b0826b0aa6 0x186430e862b0cd2 0x289c1fa8b110a56) (w 0x14e40b887668363 0x23fc2b381d70672 0x68a0f5c25900d6 0x14e42a18561141a))) (q (q (w 0x1bba12cc5950cc6 0x2c442a6886b1396 0x165451384d707ea 0x135c14081b10012) (w 0x12942538b0b0012 0x120c25b426b93fe 0x2eac350432b894a 0x14ac58843e98762)) (q (w 0xfd425d83e9149a 0x129c2528a270502 0x9ac00484d713fe 0x4b620a812c84d7) (w 0x17221f4c1510d41 0xe0c013840f00ce 0xd6c5958643087a 0xc2a238ca4d0922))))))) (q (q (q (q (q (q (w 0x2dac0f6820f1246 0x19a433886570c4e 0x8c421f87930aa6 0x11c418f838b081a) (w 0x2eac23f83b11046 0xa041fa8167096a 0x165412b8a2702a2 0x2426b85491296)) (q (w 0x67c43841ed84d6 0x1ac426a85150b7a 0x1a941ac843b06c2 0x15341d7886b06fe) (w 0x1a845408bab0362 0xa0425284a709ae 0x5440f684b30b2a 0x2022004c00904d6))) (q (q (w 0x29920d8c139026e 0x49c4ca41ed8176 0xc2e319826b8f4e 0x293a1c5c1bb16f9) (w 0xd6c17c443f81ce 0x11c627a8a1e85f3 0x11fc40485951045 0xbc04144b7896a)) (q (w 0x1e404d80a10776 0x7dc044825d036e 0x1d641a2867f0d62 0x11c425b86a30596) (w 0xa04497836106c6 0x12d423f8a250296 0x54c004815107ea 0x12dc3e8402f93fe)))) (q (q (q (w 0x5441fa802f0166 0x22017c9ff0502 0x10fc33f44718fce 0x11c40a9843f8d4a) (w 0x3ac3e344718012 0x7c35287e90372 0x54423880cf0192 0x27fc00481c9005e)) (q (w 0xb2c28c8232805f 0x19fc35186b100f2 0x7a25bc36108e3 0xcbc06780c90372) (w 0x1a7c3f4867f087e 0x14ca197c1c90d4a 0x2bc43c140d781ae 0xc1c16e443f8a56))) (q (q (w 0x13d63d482af0612 0x14ce1fa8b0b12b9 0x1b415685e5111d 0x159c061843b04a6) (w 0x2bf4012856b06fe 0x2e945d3833d0762 0xa042998b0d149a 0x12ec25284a7144e)) (q (w 0xfd42fc897107ea 0x1654004802f0392 0x1dec29986ae8a93 0x129c51385950a92) (w 0xd222a4c02f094a 0x17961c1837f004e 0x10ec1b08aff055d 0x18b43348b110bca))))) (q (q (q (q (w 0x12942538b3d0c3a 0xc1c30b461587ea 0xd842a987a90cd2 0xdfc12782530876) (w 0xec41d685610ace 0x25c413284a70c2a 0xa041fa84d70976 0x18560178549144e)) (q (w 0x29341d684b706fd 0x165451382810a66 0x18542fc89710976 0xbc25384a50a92) (w 0x12de1fa85950012 0xe0c5d387990359 0x2bc448984d10aa2 0x1e7a299c3f506c2))) (q (q (w 0x14cc394869502ae 0x15ba21fca27087e 0x137426c837f0872 0x158416f8267050a) (w 0x94c19085530bee 0x19a438582f5049e 0x1a9221cc61d149a 0x2c2c29d8561123a)) (q (w 0x14cc21c83f50b2a 0x289c00481c90502 0x12dc01784a5094e 0x10e61fa89710976) (w 0x55c5bc81bb0f3d 0x10e43938693062a 0x165425b80090bf2 0x6ec53b843e8873)))) (q (q (q (w 0xc544358b790a9a 0x10fe0e487070e26 0x1cac33185330e51 0x1d6448f83450e4e) (w 0x1654513843f01a2 0x12dc21c81c90fca 0x2cf221cc009005e 0xeb421fc5e50c5a)) (q (w 0x2c2c58844d986fe 0x143435285338a9a 0x289c39484d50a32 0xcba2a4c3f509ae) (w 0xd842a4886b0a66 0x12ec4b884d906b2 0x129c51382810bf2 0xfd42ca84d7094a))) (q (q (w 0x2425b8439005e 0x174406b81f08873 0xdfc1a1833d167a 0x18720f8c3610b22) (w 0x16f4306854d1286 0xab41168305035e 0x25c421d8363055e 0xe1401284e2896f)) (q (w 0x12dc2e8856b0686 0x4c6307813106c6 0x35c061804710f5 0xdfc1c1834300da) (w 0x30e51385e30262 0x19ac59e853b106d 0x7244b881f10186 0x12cc25284a7144e)))))) (q (q (q (q (q (w 0x54c004802f0b2a 0x10e40a886af0872 0x4c6207848e8187 0x7c61b08591143e) (w 0x1b42f081310b99 0xd6421d8aca8263 0x1b4302820c8687 0xdfc1c1802703e2)) (q (w 0x7c613283610b22 0x29c4274816904b1 0x14641a1837f0672 0x54c0f886b109aa) (w 0x724140826502a2 0xbc21c84b30012 0x4c20f8c0c309ae 0x16441bf8383004e))) (q (q (w 0x11c4013ca2706c2 0x30c0f8815102a6 0x10e425980090392 0x183c0d640c3805e) (w 0x2bc44898b3d0aa2 0xdfc1c18727067a 0x289c27983610f3e 0x1ac41c586a48263)) (q (w 0x52c0e489710262 0xcbc0a885950966 0xbc004815102a6 0x1e9a004c0c30872) (w 0x13a2017c6330b26 0x1a40b940c392de 0x9b40e88309060e 0x4c60d28b5316aa)))) (q (q (q (w 0xc9c0d6c14b0f3d 0xbd4529879e83e3 0x4c4392859503e2 0x243b8876f04ae) (w 0x4c600486f90e22 0x2e44578891d0e49 0x7c62ca876f0eda 0x51c235808b1355)) (q (w 0x55c25480d5060a 0xabc155879309da 0x133c0b886910c9a 0x1a42e8856b0ad2) (w 0x13f40e8854f00d6 0x23545aa859104da 0x95c1b0873b034a 0x7c413e800911a2))) (q (q (w 0x243b786f90262 0x28aa098c57f0a46 0x83623181f18936 0x4c212cc2eb1015) (w 0x4c609885c1041a 0x2b22106c5c114e9 0x23ba197c5c114fa 0x1574013433d92b2)) (q (w 0xe3a21cc25b0687 0x23bc310840d15fa 0xc7a21dc2a9060e 0x244c21c843b1562) (w 0x1e943b88a2715e2 0x9940fe84d10352 0x6a60e480090eda 0x23bc2068afd15f1))))) (q (q (q (q (w 0x1a4221dc2a90f3a 0xc9406a814d0da6 0x244c21c843b067a 0x1dc451381c915e2) (w 0x1c4406886ad0f4a 0x6a6004876d0352 0x16543b6891d15e1 0x240d487250012)) (q (w 0x35c4f241a98262 0xc1c447861b0bae 0x6a610681a88873 0xe061f783490701) (w 0x159c0a6806d06c2 0x83c2f0862b0f4e 0x17342e485d704a6 0x202414280b50872))) (q (q (w 0x135c0e482f503da 0x9941848771144e 0x2414086ad0b22 0x10ee1a8867687df) (w 0x62c2a1888109de 0x165436c807d0586 0xfbc392807d86ee 0x2a52161c009060a)) (q (w 0x9942fa85911562 0xdde00484d70392 0xddc392831500f9 0x6a40048a270586) (w 0x26ac4fa407d8262 0x17042318a73142e 0x2a942a1849b0f7e 0x26ac1d18aa28587)))) (q (q (q (w 0x285c06480cf0032 0x170423182c314e6 0x150c2a0849b0f7e 0x1f40d482c3954a) (w 0x22f415484fe80fb 0x19dc11c82d686ef 0x2b3c21983510b7a 0x15d42bd83170ab2)) (q (w 0x344165829b068a 0x1b643888a23031e 0x2409881a900fa 0x25203ec1a90586) (w 0x8343b7413187f2 0x1dba0d4c07d0012 0x1f40d480090586 0x6a6558828480fb))) (q (q (w 0x243b6817904ca 0x1b64331838c87df 0x2403e859508d7 0x15e45a4850c88e3) (w 0xc9414e80a303de 0x87c10c82250a8e 0x21e42de81a3060a 0x153434881570cc6)) (q (w 0x2eac2b188b307c6 0x1b6421b85af0a72 0x1be412b807d0b2a 0x242bf852501a2) (w 0x87410983c683df 0x1e84289829d138a 0xc940a5808f0386 0x15542ac85bd060a)))))))) (q (q (q (q (q (q (q (w 0x1f40f7849f159e 0x11c42bf85250542 0xfbc38880d104ae 0x1ab400486f90b2a) (w 0x2ac410141ef8012 0x95c3b6831501ce 0x1be40f788d10e4a 0x103457c41ef8012)) (q (w 0x35c45c80a9073a 0x4cc30d85d70766 0xc1c184888f0362 0x7f40f6831f064e) (w 0xbd440480b504ca 0x11c58185f68267 0x22e4157840d15fa 0x186c06c80a906c6))) (q (q (w 0xc843d383070bae 0xab2054c26503fa 0x2a418d88310c96 0x1f42798133049e) (w 0x7bc0e487710e76 0x2d40f682650eda 0x2438882f51012 0x2a41c587248153)) (q (w 0x1ab4004807d03de 0xbe422140a98012 0x2440ee82468267 0xa7c14c85790f42) (w 0xc9c19282eb060a 0x27f43484091836e 0x22434841b1829a 0x244124825b048e)))) (q (q (q (w 0x6dc2ab81b1062e 0x10dc06882cb068a 0x7bc03e80090db2 0x83400486ad0152) (w 0xa1418382348123 0x99417a8537016a 0x2aec3b88bbd0d5a 0x168c56140a98012)) (q (w 0x77617181428363 0xd44198806f13b5 0xc0410d822109de 0x2cd42d185b103ba) (w 0x165404884d51102 0x158a0eec07d01ce 0x7742d78539123a 0x52c0a683050d22))) (q (q (w 0x165436c870b0a6e 0x27c12b80a90e4a 0x7b600486f90e22 0x1ab20f7c0a5143d) (w 0x18f20f6c00903da 0x1a4407381dd1466 0xc7c0a5814d060a 0x1dc439d82f50e16)) (q (w 0x27c12b85950db2 0x2439286f90e22 0x95c05481ed0d5a 0x2a600486f90e22) (w 0x155417a8b73063d 0x2a42ca8acf0d5a 0x1be403e871104ae 0x2423580a98012))))) (q (q (q (q (w 0x1c020eec07d0b2a 0x150c2b1854d0cc6 0x16540ee85af0a72 0x1b64048807d04ae) (w 0x10ea0eec0090df2 0x10ac277808f04ea 0x68c19281950296 0x15642de8879060a)) (q (w 0x16942cf82570aaa 0x13540ee8acf0b42 0x27c36c807d0122 0x27e00486f90152) (w 0x16842aa812d15bd 0x1f8427584e10b7a 0x7fc2ca86d909aa 0x5c40d440a98622))) (q (q (w 0x24403e82650152 0xb1421140a98012 0x1c443ed80a90e4a 0x14642ce80090db2) (w 0x2a603e809109aa 0x288c11980730ced 0x146445280a90596 0x1f40488009013e)) (q (w 0x1f61a884ee8013 0x1f2048c2c30121 0x244004407d832e 0x24623287c48013) (w 0x27e59782f11025 0x1dfc3818b910f0d 0x224a054c0910012 0x1c0c2ca8797035a)))) (q (q (q (w 0x2439780090e36 0x2a629080a90122 0x1c0c48f8b910e5d 0x107400480a90efe) (w 0x1072096c0a90a42 0x2409687870a42 0xe343ea40a98152 0xfd437381510cc6)) (q (w 0x1adc004859504ae 0x4b600487030eea 0x4b438d8a2d0d6d 0x2438187750152) (w 0x95c4b48934825b 0x54c33f41a987ea 0x16fc3d541ad82a2 0x264054412d825a))) (q (q (w 0x29d40964099825a 0xa12054c12d0b82 0x18340bf861705da 0x3640fe81af163a) (w 0x99441885f5055a 0x142c1ee855a825b 0x15cc27d8453047e 0x25c20d7c5b90b76)) (q (w 0x117c54941dd87ea 0x80e0bc8a1c83db 0x1962109c40b084d 0x208424e80190026) (w 0x16543718b2d0832 0x24ec1ee83131276 0x86e2288ab90b82 0x86a10ec45f1539)))))) (q (q (q (q (q (w 0x3bc0ee877108ba 0x86e3b2878d0e56 0xbac119c15305d1 0x91e2028452846b) (w 0x1c72161c8150849 0x6845d442e9859e 0x2e6a180c2ab05f3 0x1ab2188c2e90d4e)) (q (w 0x170c37c43458b86 0x1be2188c2d10622 0x5cc142436394b6 0x1d4451b875f04ca) (w 0xc2405f80b50176 0x296c1438771060e 0xd1417482650d4e 0x16142c1831106c6))) (q (q (w 0x124c262417385a2 0x5cc2e1872485d3 0x2a743ae41738592 0x70a1a2c2c70623) (w 0x70e287850d00c2 0x28aa1b1c5c113ad 0x17ec56d438b892a 0xe2c23186d10b52)) (q (w 0x56426483e30b2e 0x2c5439043b3892a 0xfbe0a68b6e878f 0x10760b6816f0af9) (w 0x1c3a030c0610579 0x1982211c70d0502 0x262a215c0090502 0x4f404b443b867e)))) (q (q (q (w 0x26b41408ab688d7 0x123e2ca85ae88e3 0x112a172c80305c9 0x198224fc333066a) (w 0xa0439044a9946e 0xfe40f544b38e46 0x1884333853e83d7 0x13262df87ea896f)) (q (w 0xc4226cc51709d9 0x1fd43ae43118592 0x1d7227fc2c909c7 0xc4427f8581121e) (w 0x55c34643118592 0x194035812309ff 0x1ebc3a783611082 0x1f7c478857b0ea2))) (q (q (w 0x1d5416483450dea 0x24340b343118622 0x1d72289c257068b 0x144c37a879b0b7e) (w 0x1d443ef83150aea 0xc46073831108ce 0x14ce14080090ea1 0x80e10185691739)) (q (w 0x14fe38780090845 0x151e0b7816b0a29 0x5a40b681f91705 0x27ac22845498402) (w 0x117c3e280e90a12 0x254a2a9c6eb002e 0xb3c14d85490502 0x1b540b4801702da))))) (q (q (q (q (w 0x2d4c33c45498aa6 0x4400d86e70a92 0x29443754549802e 0x15263738549060a) (w 0xa042df8ac50cc1 0x1b542a486bd0dd6 0x4400b801b0aa6 0x1f7c33a45498dce)) (q (w 0x5c373816d0a92 0x12c22a4c01b0022 0x12c60b7816b002e 0x119404c85170f89) (w 0x12c437582810cc2 0x154c36a85490dba 0x5c008801b0dce 0x12c616088d88133))) (q (q (w 0x1a7a2a4c4130839 0x19e42a9c265147a 0x1e433a81e50596 0x5a40b681f9104e) (w 0x19ec215867302d6 0x5c008801b14ee 0x170422e84ca8abb 0x59c1f1814b0db2)) (q (w 0x196c12b8a81064a 0x4421586730aba 0x12da2aec0170036 0xdfc42a82530676) (w 0xc1c1fa81670ac2 0x1b9433a86d90612 0x1b442ae8305133e 0xd642a685950a92)))) (q (q (q (w 0x10ac33985110a1e 0x5bc0b5816d0dd6 0x6c00b80110dc6 0x10ac375455d8dba) (w 0x4400d80170adf 0x16542a445818daa 0x6c00884a88a93 0x1a0c32d44a9802e)) (q (w 0xce436d851909de 0x1b641fa837f10aa 0x5bc0b486eb1572 0x1b742a384a906b2) (w 0x4400d80170aba 0x2014228416f8b02 0x27fc0a8869e8a8f 0x131c1db83a28b03))) (q (q (w 0x11740ae838b0996 0x6143de43a38b82 0x10dc37186cb0b02 0x1b7428c865d0a76) (w 0xfd454086bd0ac2 0x254400d8011002e 0x1af428c865d067e 0xe8c36c83f51502)) (q (w 0x15243688a770cf6 0x6c00886eb0aaa 0x15740b780170a9a 0x15bc36a416f8dba) (w 0x5c008801b02de 0x442a3867282df 0x152a2a3c0170036 0x15bc04c45498696))))))) (q (q (q (q (q (q (w 0x157600b80110036 0x4400d84a90ce5 0xe8c04944a9802e 0x2ae43d783dd015e) (w 0x1174074815908a2 0x1b621d1c0170402 0x7c18183a31212 0x5c008820103f2)) (q (w 0x196c1d1c2eb0036 0x5b414e829b0596 0x1b042ae867302d2 0x15be00d80170022) (w 0x50c27e8305105d 0x5bc33a854706b2 0x2bc00b80110036 0x1bac1008595083a))) (q (q (w 0x17ac08980ff021a 0x19cc0b781a50746 0x6c00b80110cea 0x78c0a8884281ff) (w 0x5a422e81110db2 0x27a455c411182d6 0x10142a385cb0db2 0x2cc2798595083a)) (q (w 0x5bc33984a90222 0xc0c00b80110036 0x1af416585eb05d6 0x7c10081f901fe) (w 0x4400d80170d82 0x12c404c855d0ade 0x442ae86730d82 0x13ba00fc0170036)))) (q (q (q (w 0x3bc54c40998a82 0x44339816d02d6 0x12a207fc01b002e 0x4407f86750aa6) (w 0x149a008c01b002e 0x5e13280b90182 0x462ae8011003d 0x51c1ef83e10d85)) (q (w 0x7e05c83968037 0x50207fc40b0849 0x24e228809307be 0x131a088c51714b5) (w 0x16644ea4113876e 0xf041da80a282d3 0x124c263416b86aa 0x11fc3fc84de82db))) (q (q (w 0x11745c2416f8ad2 0xcd4199845283f3 0x80621b88050022 0x8721cbc54d0a11) (w 0x115c21843a385a2 0x107622a842c87c3 0x4419a833115c5 0x804238866c88ab)) (q (w 0x441cc8393073e 0x119c2c5445588aa 0x12c616488f08953 0x294226fc51b06e5) (w 0x19b42ca857d136e 0x4419a833708aa 0x1d24215866c866f 0xe4c10089ad066e))))) (q (q (q (q (w 0xcde008839f0732 0x256a1c9c159011d 0x17041c5439f8b32 0xa1c060818288ab) (w 0x149e1768267050a 0x151e06380cd0ce5 0x154e07080eb0ce5 0x1576231833f0e9d)) (q (w 0x15be03a806f0ce5 0x160603980770ce5 0x161651e80bf0ff9 0x18ca2c5c45d1555) (w 0x69443b4597894e 0xee01f803a8b3b 0x110a2cfc2f50465 0x104c1f04443894e))) (q (q (w 0x16861ee845087c3 0x112a02ec05d13a1 0x105c4e945b186d6 0x172e1f386228b93) (w 0x10ba26cc4d509b1 0x1dda065c4170196 0x11942e8ca9d13e2 0x128a2f5c4ad0bc7)) (q (w 0x29622fdc3910736 0x1714560460d8696 0x1c74307c15908ca 0x5a61cd81688c2b) (w 0x1c744f685eb0845 0x1c7430784228c2f 0x1d042a087b28c1f 0x2a5a30cc71d0c8e)))) (q (q (q (w 0x188e26384c3020a 0x3a423385a11571 0x1c74307838b0c32 0x296a307c4670afe) (w 0x170c307461988ce 0x189643a89d08c1f 0x108a086c10d0081 0x432313c70f0152)) (q (w 0xf141dc84cd022a 0x16b42d4819b077e 0x4342b989fa821b 0x189c311838b0e82) (w 0x183c2e2861705a2 0x1c52086c71d08ce 0x11441ac836b137a 0xf5c0fc4115820a))) (q (q (w 0x191c2118115103e 0x1c1c3e0810d0936 0x1c742e288910c2e 0x183c38984670afe) (w 0x15cc082844c821b 0x183c211867d0c2e 0x1c7423384c3098e 0x19e420d85b0822b)) (q (w 0x29fc52f85870a42 0x45438e86470846 0x1854086860f08ce 0xe5c4a2410d8b86) (w 0x1c4446687c0822b 0x16fc2bf810d153e 0x95c191419b8e3a 0xc8c1d186ec8647)))))) (q (q (q (q (q (w 0x108c4e082eb060a 0x1c74528871d0336 0x1382191c6a302a2 0x150c52885090486) (w 0xc8c38e85bf0d82 0xc8c30787108647 0x1c741d184228647 0x140c5c2438b8336)) (q (w 0x1bb438381150e2a 0x1c4c2df84231156 0x1c74284819b0646 0x66c211831508be) (w 0x16fc49d871d0716 0x3c424f41158e3a 0x1c42078c9d901ee 0x29741ba419b821a))) (q (q (w 0x3e42294323918e 0x1c3c005870c86eb 0x12ea1c5c45d08c6 0xe5e23f83e31142) (w 0xf5c1cb81f90e21 0xe5c38843a38a7e 0xaba1d1c3a30c8e 0xee62b6840b05f2)) (q (w 0x10621d1c3a30e39 0x1e8c22543c581d2 0x127e209844a8847 0x66e1d1819b0e35) (w 0xe8e1ec83d70845 0x127a1e2c45f0789 0x213c0a2449f88ae 0x66e1cb819a828b)))) (q (q (q (w 0x114a1cbc98313c9 0x13e2159c57b0566 0x10142b4844b06b2 0xcee19d88648987) (w 0x131a110c2210105 0x113a0cdc4cb0336 0x33c48d44cd86de 0x66e0ac819a89c3)) (q (w 0x298445f80ad0665 0x3dc26640ad893e 0x165451085b881ef 0x238c05689ba893f) (w 0xd52056c41308ae 0x1c121e0c0390782 0x270c43a44f985a2 0x1e045c887888b0f))) (q (q (w 0xa84382887d13a2 0x46402045a9801a 0xd4403e88f309a6 0xa342c385a90a4a) (w 0x15fc2ba85790af6 0x3400480d1086e 0xa362bf85248233 0x134e3ae800b0ed5)) (q (w 0x65c009834f0131 0x65c1a784ee8133 0x149641f86f6869f 0x622d4c19515a9) (w 0x24021cfc555073e 0x9c416085b181d6 0x183c12283368c1f 0xb0407082048c1f))))) (q (q (q (q (w 0x31c30746158c1e 0xa0437b460f8c2a 0x6545e746158dea 0x16ac25e85ae8c2f) (w 0xe2e1c5871a897b 0x188e3ad82810ed1 0xe622eec33f0bb9 0xc321ccc0c9019e)) (q (w 0x33c3a4430d84ee 0x56417446278192 0x184e072861285d3 0x154a315c49b0e69) (w 0x56c364455381de 0x157622e855c82b7 0x12da086c10d0715 0x44589438b8a52))) (q (q (w 0xd6e1ad8442896f 0x257a221ca831171 0x2a0c09940f581ea 0x5e51380168267) (w 0x7aa196c32d0771 0x441bc41eb8392 0x14a600983368773 0xccc19a8ae50ce9)) (q (w 0x1d8414087528667 0xfb61f68bb08c7b 0x2952321c97d03a1 0x15c0974647829a) (w 0x11740ac88e10246 0x1d52097c0e903f2 0x982325c2810012 0x1bd20ffc1fb03fe)))) (q (q (q (w 0xe0a130c7050012 0xb2434343818702 0x1cc2326c6e11206 0x195e06a80e70b3a) (w 0x134e231845d09a5 0x131c2cc83b7112d 0xc1451c88010b72 0x1e2232cc15908ce)) (q (w 0xf641eb8b530a2a 0x1664478889709f2 0x1a9c53143d78ae2 0xf6444b880300a2) (w 0x131c1db83d70b6a 0x56423382651002 0x14632c8831033e 0x1ea1ebca790229))) (q (q (w 0x50408e82e5001e 0xff451c83930732 0x131c1db889707b6 0x119c375815902da) (w 0x225a007c5eb05a2 0x207c1db83a3078a 0x56422d85c3098e 0xb961d184ca8283)) (q (w 0x1d721ccc78d05b1 0x1c143c685eb05b2 0x5742fe43b78ed6 0x13e40a083b6878b) (w 0xf6e5a58780876f 0x109a22dc9250709 0x170c23383d70a6a 0x142265c33f080e))))))))) (q (q (q (q (q (q (q (q (w 0x170c1eb83b70cae 0x295c3c4805188ce 0x170c265878108ce 0x119c00788008997) (w 0x3c265875c801f 0xb242658730801f 0x132e0a0876b11e2 0x295c12a806b07b5)) (q (w 0x14441287890d36 0x39406f816d0cda 0x230439881051002 0xedc265875d15d6) (w 0x1cc2028c46707ae 0x14447882c9001e 0x1daa007c1410ed6 0x170c007405181d2))) (q (q (w 0x50616f8ad8801f 0x15e40b6c5871189 0xc145c688cf0aea 0xc9c3c4832505d6) (w 0x55c50a81d1034a 0x5c4150800d0dd6 0x2c3ae82570326 0x1c1401b81970ed6)) (q (w 0x746269863e8327 0x55c08d80e90325 0x2a8434d4193819a 0x1c740b887050326) (w 0xede0a886b88327 0x52c09284d30eee 0x64e38e80cd0326 0x15d415683051339)))) (q (q (q (w 0x2c3ae8aa904c6 0x46c06a80e90ed6 0xbac119869b02ae 0x1c142bf8193053e) (w 0x64e066827d095a 0x1d401882350d35 0x1a1a018c7050326 0x31c3364193801e)) (q (w 0x1e342f34235819a 0xa0c2c944cb8e96 0x14d629a82888507 0xefc1aa800d0c49) (w 0x14d40b884d909d6 0x10dc42c851709aa 0x1a1c13282a1083e 0x30405c84ca8a6b))) (q (q (w 0x1e041328813165e 0x1c7438287890a6a 0x14d619d8b3c8997 0x15c626587950e09) (w 0x2b8406b85351421 0x994382874b0f1a 0x5dc20381930eee 0x1c7426585710e0a)) (q (w 0x5de4f1843881af 0x10e63bb84890d71 0x101c3c088470326 0x153454087048997) (w 0x1e241fa84cb1436 0x132e0c987770d0e 0x48a29ac0b310cd 0x1a6c0ab8a0104de))))) (q (q (q (q (w 0xb3c420806500d6 0x2b8413189048ae3 0x40606a810104de 0x55c08085350235) (w 0x19403587810d36 0xb3c20388411722 0x35c26583610ae2 0x64c3bb86870e0a)) (q (w 0x35c326873081af 0x35e06b8af28203 0xe6406b81010e39 0x16f412d894e81af) (w 0x1cfc0ab813f0d36 0xfd43088121024a 0x3c23287770e8a 0x40616580d70eba))) (q (q (w 0x64e252848b0615 0xd6c57a89ff0976 0x5441fa874b0f1a 0x12ec253819286b7) (w 0x64e0a883f513fe 0x3540c982050e61 0x1d2c3c6877706b6 0x7421adc2cb04fa)) (q (w 0x1d7426987450c22 0xd6c3c882cb01ae 0x68a080c6b90202 0x1f6442f82e31146) (w 0xd6e20b82750162 0xe66270857b11ad 0x47c092840784de 0x8cc23584ba8997)))) (q (q (q (w 0x1bc34d83f704aa 0xd6c0a887050cda 0x19437586b90202 0x20a417887d286b7) (w 0x1d4037866c85e3 0x3b4071866c88d7 0x51c04281308ae3 0x95c0a68647060a)) (q (w 0x134c0ac811d00ca 0x1c14167879101a2 0xa72042c6b90596 0xc7c42782eb032a) (w 0x4ac4d5815b060a 0x105c13a85c90162 0x21434d846b1366 0xb2c38286eb04ae))) (q (q (w 0x1e442698159023a 0x1e02042c0d1059e 0x75c47481eb09ba 0x4c603583f90ace) (w 0x1fc21880af0289 0x28444d889d03fe 0x124c44b88250116 0x4c434d8a6b0932)) (q (w 0x21412b826f0212 0xb2c38286eb02b2 0xb3c3c884d301a2 0x101c08f407f8eee) (w 0x118c068815903a2 0x1fc3bb800f0f22 0x4943a2861080ff 0x132a042c0d10596)))))) (q (q (q (q (q (w 0xc1408c413181a2 0xfc14e8263055a 0x3a43b5826f01a2 0xb3c3c880d5177e) (w 0x1e24146805c807f 0x1104477819706b2 0x15ec2028577053a 0xb04068803f0862)) (q (w 0x354074876b04de 0x4c41678791010a 0x105404084a2807f 0x10621884350082) (w 0x110444b83591481 0x1762028577082a 0x11dc4ce8a8b0d71 0x1e2402e87b9134a))) (q (q (w 0xe43c08a151722 0x1a6c020834d06a2 0xfc17582910466 0x42413780e90ed6) (w 0x12b406880d501ca 0x2143828bbf0582 0xe609882cf00fe 0x105c058812b1349)) (q (w 0x11b409e8a4c807f 0x12ec04b8ba5079e 0x95411984b90706 0x11ac34d83f702a6) (w 0xe408e8065007e 0x34420f874b0f1a 0x21403f8705095a 0xfdc39f89ae8073)))) (q (q (q (w 0x4fc082815700fe 0x3a43b581010e0a 0x234a01fc03901a2 0xce06884e10066) (w 0x12e4236848b0b2d 0xcac2fb40418976 0x1041f983eb00bb 0xbbc1d08b050612)) (q (w 0x1d2c3c6832705ee 0x95435c814b00fe 0x1a6c06881010e0a 0xd6a01cc03902ae) (w 0xe45df81210066 0xce01f807f01a2 0xce0198a370ed5 0x10412583e500b9))) (q (q (w 0x2c14585832505de 0x1ae40a88a8904a2 0x15342e385ba8073 0x95c18284ad02ce) (w 0x1d2c3c680390e0a 0x1fc22c876b177e 0xcc23282cb0e0a 0xfe0ab83f68073)) (q (w 0xd6c582811b0082 0x544382803104de 0x1d2c3c686b90202 0xe422c876b01a2) (w 0xcc232879100fe 0x110c30d403395e6 0x19b420289a08073 0x1a6c52780cd0a6a))))) (q (q (q (q (w 0x3a412481e304b6 0xcc3ae80d70ed6 0x1065118611031e 0x21a458589df0975) (w 0x1ae4204848902a2 0x35c3a5878d0a6a 0x46a02ec0330eba 0x1844020829f04b2)) (q (w 0x1dac0748a23031e 0x106019875d01ae 0xfb425c895113c1 0xfdc0208153124a) (w 0x3a402e8a4f0d36 0x35c3b5874b0f1a 0x1ae2020c0330eba 0x25444ee8633160a))) (q (q (w 0x1c143a5878d124a 0x1fe019875d07da 0x106c05881290e79 0x55c309408184ea) (w 0x12041e9823c810b 0x12ec0ea80950706 0x1a6c1fb825500d6 0x135c040866d010a)) (q (w 0xc438283ed00fe 0x3a448f87310082 0xcc3ae80d70ed6 0x142018c05d076e) (w 0x106019875d01ae 0xb2c09087430c21 0x1d7406b876b01d2 0x288c22d40518066)))) (q (q (q (w 0x19403c861107ee 0x1dac5bd80330eba 0xb2c019875d01ae 0xfdc4b086b880bb) (w 0x1d7403fc14b149e 0x41c165805d0066 0x14422e877700ba 0xcc3ae80d70ed6)) (q (w 0x15c4165807e80a3 0x35c3b58051031a 0x17602e80330eba 0x15c402e858b0eed) (w 0x35c3b58051031a 0x146019875d0596 0x52c01fc03f0975 0x1ae4019875d0912))) (q (q (w 0x1742f8877680bb 0x31c33682cb021e 0x1dda02ec051019a 0x117c3c8845d0062) (w 0x3342b8805d0246 0x14406386110596 0xcc3ae80d70ed6 0x102420583288063)) (q (w 0x10e2028c429084a 0x35c3b5812308ba 0x53a02ec0330eba 0x222203fc69b07ee) (w 0x280a040c7770066 0x25e22e809581c6 0x1945df825716a9 0x8d43c4811d023e))))))) (q (q (q (q (q (q (w 0xc43828a5f06d6 0x20422e804108a2 0xcc3ae80d70ed6 0x27e41a787808163) (w 0x14c032846b00f6 0x15dc04b8031023a 0x2d0c2288359089a 0x10420c80b1112e)) (q (w 0x1d7406b876b08ba 0x13ba018c0810066 0x1e0419c805d0526 0x2e74213842500ae) (w 0x114401880b3046a 0x2d0c2268577080a 0x10420c80b1112e 0x1d7406b876b08ba))) (q (q (w 0xfa018c0810066 0xc40a586b90912 0xcc3ae800f0eee 0x122403f403f8f22) (w 0x5640ab87770d72 0xc6019875d0062 0x10a45ce83b11035 0x10621d8033867e)) (q (w 0x24ca029c58313ed 0x20ca02ec40b00ce 0x3d203dc1a3107a 0x16542e3407f82ba) (w 0xabc4e784fc8103 0x2c62b684050ad2 0x1c72071c3090ba9 0x45438d84370a7e)))) (q (q (q (w 0x2e741ac824681eb 0x89447e410190aa 0x1c4443086a2820f 0x3d43878a370e1a) (w 0x3d4450871081eb 0x17040cd810d01eb 0x2a3207ac0f50e3a 0xf7c02d410d82b2)) (q (w 0xeec047840080b7 0x21c03780a10136 0x4560d08642811f 0x46624a849d1359) (w 0x502095c4890eb9 0x1d4a098c2df0c42 0xb4a09ec0090016 0x50608e811f00f2))) (q (q (w 0x3142fa83090c51 0x60c30486070bde 0x23742b241458052 0x133419b414f86fe) (w 0x68639f80f48337 0x40e08581030731 0xcda06fc0df066d 0x1d72085c19d018e)) (q (w 0x1f0a0e8c76b01ae 0x9943d482af045a 0x8964cb88b683ff 0x3ce07d80f3066d) (w 0x1aa2116c60913cd 0x1d8a11ac6ab0016 0x14cc3af423d8c96 0x4f609e8760848f))))) (q (q (q (q (w 0x135426c854909d5 0xb4447242598a2e 0x6660cc825884df 0x1bbc08888a90e49) (w 0x5ca088c26f0a9a 0x145c26a8111141e 0x145c3e288e514ae 0x12ca0b9c4650223)) (q (w 0x1cc4088817308be 0x2ab422f81d08223 0xf0c50941739526 0x135432281cd06a2) (w 0x1b7c38b41cd8a2e 0x5ce28b817284b3 0x5cc28b82c90fe9 0x3c3bb41118222))) (q (q (w 0x1c7c223825882e7 0x1c242d982b50af2 0x2afc37481bb058e 0x39c59142598a36) (w 0x146c16381bb04b2 0x1c8416c872284b3 0x146c395837308be 0x1cc212cc4db04b2)) (q (w 0x9be08882590152 0xa3620984650f5d 0xa462aa836b0845 0x9be137828d0e45) (w 0x1c9c3908ad10405 0x44440882cf0dde 0x35a146c26f04b2 0x444a640d78502)))) (q (q (q (w 0xa3614680d70e46 0xfd40748b6d089d 0x10142ff86a48527 0x117c14687250526) (w 0x44439380d70e46 0x26c40648332851b 0x33c1f042938826 0x4442668293006a)) (q (w 0x44074841308ca 0xa3413787208527 0xcda146c4b104df 0x33406385531202) (w 0xa0435542c784e2 0x3342c742d98d52 0x66a085c5b10216 0x9e446f419b81e6))) (q (q (w 0x9ba079c0f30336 0x7043fd42df8592 0x8120cdc19b066e 0x11420e0c0ef058e) (w 0x3bc22f8b7703b6 0x3ca0edc26f05be 0x1aaa079c19b0836 0x52c449819b85ea)) (q (w 0x95c0bc80e706ae 0xb1e18880a91636 0xb1c194ca2d0d71 0x44412c82df03b6) (w 0x2a43c042c784de 0x76c18882c70ec2 0xb1e088825904de 0xc463b0888d0d5d)))))) (q (q (q (q (q (w 0xa0410180bf0d55 0xb1c20f831103a2 0x1852163c11103b6 0x76c38286f70152) (w 0x76e12c8111058e 0x76c07a82710215 0x9bc12c811105be 0xa0405487508217)) (q (w 0x7020edc75f0eee 0x1a2a0e0c1db086e 0x7b407988e1157a 0x1d7c19f845f01de) (w 0x1be43b687770502 0x5ca079c1c101ea 0x1d44149875f0152 0x44412c826f01e6))) (q (q (w 0x9bc164810b051a 0xb3c469842e81e7 0x129450c410b88ca 0x70616780f48223) (w 0x76e20984570859 0x47a0f6cae901e9 0x96c54d425981be 0xa36113812c84df)) (q (w 0x223c06c80290bad 0x9b4142828703fa 0x9945138831055e 0x137c264875c81b3) (w 0x5e025801684db 0x9b420f84c903a1 0xab400b82aa84db 0x2a14136401784ca)))) (q (q (q (w 0x119c089881e84db 0xa4e53b86908227 0x1d44163c28102e5 0xb7e22f84650ebe) (w 0x1be43b68ab11025 0x174416780f504ca 0x22d452b431181e6 0xb7e13682df0622)) (q (w 0xc463a98a3d0d5d 0x6400e820108e1 0x80624e849b0026 0x115432085c5093e) (w 0xb7c008817308ce 0x32407b833085bf 0x104c4dd81db11c6 0x4544b5809e83b7))) (q (q (w 0x27e0bc8265144e 0x9ea112c22501e9 0x151441641fb83f6 0x136415286251132) (w 0x135428b88591426 0x3d213dc0f30542 0x7ec1cf4331926e 0xa842db88ac83f7)) (q (w 0xbac137433381e6 0x2814500825884df 0x89c18f425982ae 0xd3600880f0844f) (w 0x14a1abcb9912c9 0xd5a029c8c714ba 0x14c148877d1462 0x215c10e87c50b2a))))) (q (q (q (q (w 0x117c13687810df6 0x153445484f880a7 0x145c50d88e50f8a 0x14e16f845f00a6) (w 0x6641a5801503f5 0x7440e6827b0666 0x3cc15088990f8a 0x286c28b84d504da)) (q (w 0x15041de401585be 0x1fd416788390f0a 0x74400685950b7e 0x145c00a84650666) (w 0x1d4a00ac26d09aa 0x1d840ccc2810152 0x9b402980150f02 0x14e1b58b84802b))) (q (q (w 0x1c1401f832901e9 0xfe13682df0afe 0x2e40608aaf0505 0x5e4101881303ae) (w 0x1bd20bcca2704ca 0x16fc24f41cd867e 0x6a40328a9083f7 0x5416f80f5059e)) (q (w 0x1acc0bc86a884f7 0x3cc12b827b145a 0x1a82079c01505be 0x9b407986f5110e) (w 0x14c3f940f385be 0x22dc0ed8a4b092e 0x5426b801101e6 0x80c3544053807e)))) (q (q (q (w 0x95c2df83d7150e 0x14c059803f002a 0x216c35040f385be 0x9b407986f5039a) (w 0xb7c02980b3002a 0x32407b833681e7 0x14c0798413019e 0x3ce2df83d680a7)) (q (w 0x9b40298615145a 0x14c16c82df007e 0x28b435540f7807e 0x9b437b82df07ae) (w 0x14c07b80a90b7e 0x5426b826d007e 0x12ec0a882d8802b 0xfd45af816308fe))) (q (q (w 0x165400882df01ea 0x117c23281d10b7e 0x28b416c403f802a 0x744136861505be) (w 0xfc00a846508be 0x4e0098aee802b 0x259c069803b11a5 0x27410b80828077)) (q (w 0x64294403f8142 0x155440c401d803a 0x4e00c801280a7 0x663208119054d) (w 0x2762e286d5093d 0x38a07bc2cd01e9 0x12b416340e3860e 0x76e1ca852c82f3)))))))) (q (q (q (q (q (q (w 0x2062101cb4d01e9 0x3d210bc44b07ba 0x2c130426d9262 0x57e0af80f484c3) (w 0x261213dc4a705f5 0xe6c191428382ae 0x9d613a80f48523 0x15ec2c684e70339)) (q (w 0x42c01d87b9086a 0xa2c47d82868217 0x67619083270452 0xa2e3c680090ead) (w 0x3d2153c3ff1331 0xa5c07a4187830e 0xa6e14d80f4852f 0x3d214cc29901e9))) (q (q (w 0xa7407a40d181a2 0xa7e14f80f4853b 0x3d2063c0c701e9 0x34c07a40cd819a) (w 0xb1e16580f481a7 0x3d20c6c18d01e9 0xb0407a42bf857e 0x9c613880f48583)) (q (w 0x3d2147c28f01e9 0xbf407a427384e6 0x63e0c780f48597 0x3d20cac19501e9) (w 0x9f41694197832e 0xb3e17f80f4859b 0x3d2169c84d01e9 0x247c07a4205840a)))) (q (q (q (w 0xbee47c80f485bf 0x3d217ec8eb01e9 0xe3407a42ff90be 0xca63e780f48647) (w 0x3d2199c8d701e9 0x23dc07a435791ea 0xdce49580f486b7 0x3d21c6c97901e9)) (q (w 0x28bc07a4395946a 0xe7e4a980f48733 0x3d21d0c82b01e9 0x288c07a43b18fba) (w 0xef636980f4876f 0x3d21e7cb0701e9 0x2d1c07a43d39402 0xf7e59880f487af))) (q (q (w 0x3d21f0c86d01e9 0x1e3c07a4245848a 0x2ae05580f487d7 0x3d21f9c91501e9) (w 0x17b407a427f84fe 0x101e32980f487ef 0x6c2170c27d05c1 0x1f407a41b184fa)) (q (w 0x58e0b180f480fb 0x3d220cc6c701e9 0x32c07a4423971a 0x10b63ec80f48197) (w 0x3d21a7c34f01e9 0x26407a44358b52 0x10e630b80f48133 0x3d2220c60f01e9))))) (q (q (q (q (w 0x273407a40318062 0x111e46980f48887 0x502225c54701e9 0x40c07a414184fa) (w 0x96612c80f48207 0x3d201dc03b01e9 0x1ff434e40f58216 0x543aa410b868e)) (q (w 0x236c1c1427d8eb6 0x2dfc4bf41d583aa 0x16f404085ba868f 0x36444782268103) (w 0x166c139857c844f 0x10cc1e184ee88af 0xa3e1a5857b051e 0xbe617c89170bad))) (q (q (w 0x20221a5c0cf10fd 0xc1437243c38d4e 0x334163829e8867 0x11ae1cf811e88b7) (w 0x7aa229c0e908a5 0x28fc35544718afe 0x23c2249c74f08ef 0x126c24944978382)) (q (w 0x23c40e0876b013a 0x1da42e184a90e46 0x124e20b89b0813b 0x1aaa23dc0e308f5) (w 0x126604e875f0912 0x1d7c24c8a290d55 0xb4454e4499813a 0x126458d87690ed6)))) (q (q (q (w 0x221c35544998ed2 0x91612285528947 0x1d7c3b4859f0381 0x55c34786ab013a) (w 0x1aaa254c4990dee 0x1a3c24c86f70b3e 0x12c604e875f02ae 0x5c40d282d30e45)) (q (w 0xbac37b81d70a4a 0x95400a8763064e 0x1da403584b10dee 0x1a3c0a584990dee) (w 0x2942254c4a902ae 0x1d7a258c769062a 0x1bdc12b809d02ce 0x22bc43744b98932))) (q (q (w 0x543b184b90a9a 0x12c439184990dee 0x12c63b587690b7e 0x98c1388ae10e45) (w 0x5c414d44b98dee 0x27441d875e8993 0x2743af81510912 0x80c2d280f48997)) (q (w 0x1d3c58d81ed01a2 0x7043b586ab0996 0x12a424c87690962 0x8bc118883081eb) (w 0xf5a0f6c24d0aca 0x12ec402847f06a2 0x111c2c083f50236 0x224c37b818f076e)))))) (q (q (q (q (q (w 0x80e35580d102a2 0x18cc1c58bc90bc9 0xbbc17b848b0c5e 0x80c25d846d132a) (w 0x5441fa89ff024e 0x1d3c39b87650d56 0x2a84347420389ae 0x65c117c673010a)) (q (w 0x34414f842d02e2 0x1d7c119868e8463 0x34408f815902ae 0x1c8a245c23105d6) (w 0x67c18282bb0406 0x19435581d31512 0x8cc34781570236 0x201424584630ebe))) (q (q (w 0x34420f8171032e 0x1d7a101c23105d6 0x1d7a119c4631536 0x52c0ac847f10a2) (w 0x954119811f085e 0x201433980850d1e 0x88c2d383028917 0x122c1a8807d07ae)) (q (w 0x111c14d827304ea 0x8c4175820306b6 0x169c2a5420381a2 0xd4403e83d70446) (w 0xd6c14d828f088e 0xb5c191407d831e 0x1a3c119876b0492 0x20143398a4f0242)))) (q (q (q (w 0xedc175858100fa 0x80c37b818f072a 0xa6203ec0d10daa 0x65c402420384ea) (w 0x65c13a822e8463 0xbac14f829902e2 0xe4c08c87be845f 0x1ac3478a0508d2)) (q (w 0xbac2bf817103ae 0x1ae3b5844b01ea 0x16b42a084bf007d 0x11a41c98119097a) (w 0x55c2b78087140a 0x1a3a08cc0f50afe 0xa5c2ba811908e2 0x3d403e82eb00d6))) (q (q (w 0x1dac06680c70896 0x142035c257045e 0x159c2a7866716d6 0xfe453b825b0c42) (w 0x1dac08c868f13c6 0x10c3b182ef05ee 0x98c2ba85190d56 0xf4059844b0e46)) (q (w 0x2ac1ab829708b6 0x1bdc0c78395076e 0x135c3b282eb00d6 0x1a3a021c07d0e9e) (w 0x52c0a6830512be 0x2752035c327063e 0x12fc1fe81071242 0x28404d808f02d6))))) (q (q (q (q (w 0x1a3c02c8157140a 0x1ac124825b03c6 0x112c35588050752 0x63c021807d019a) (w 0xef202cc3b70b02 0x78c347819f151e 0xedc2c0824904b6 0xa6c13183a10e46)) (q (w 0x78a035c18f00b2 0x1aaa08cc7730d02 0x8be19381d7829a 0x1b5406a81190d1e) (w 0x1c8c1db85810086 0xa6c13982630742 0x466035818f00b2 0x1ac08c880b0235))) (q (q (w 0xedc2c0804300b2 0x1ae006880480b3 0xc140b682cf0ed5 0x12e43b182730daa) (w 0xab413182af033e 0xd6c221829f01aa 0x1ac225829b04c6 0x91411880590e46)) (q (w 0x74c13a84c880d7 0x46608d80650ade 0x16437b80431125 0x18c1a981c482db) (w 0x13ba031c08706e2 0xeec0838083032a 0x20e04d80a102d6 0x20c1248165063d)))) (q (q (q (w 0x1d7c1c9806309aa 0x21c03786ab02a2 0x164021807d001a 0x2dd2031c14b00d6) (w 0x15bc13a829b02e2 0x16437b811b00ca 0x112a03ec06b0296 0x5b4150807d00c6)) (q (w 0x18c0eb868e80c7 0x954117406382da 0xbfc3f7811880fb 0x9c436a806f0896) (w 0x18c391807d0d1e 0x10c02c86f700d6 0xe441fe803e80c7 0x21c0b28b9a807f))) (w 0x1a3c031811b0896 0x16437b806b00fa 0x1f434781570086 0x10e02180590dee)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1182075622925584638699248678375628351238979588),(4,139102516093015),(5,8120885333),(7,16913473761),(8,163),(9,981900731069595794),(10,2040039),(11,3173222820734921252885),(12,9335092956520376451158),(13,968387732090126486),(14,14631420108),(15,14647097636781151133702),(19,3800421136335905292304),(23,2150158270771006118240178770657312),(24,2064436),(25,269902968825057839341090422788),(26,972885833756622981),(28,262471701295256264959789809668),(29,8117540287062052216884),(30,8560320698774942154901),(31,68009715026025071334457476),(32,262474421894980846719814647812),(33,1031441974760751156),(40,3911124121526621863942),(41,140754468790479),(42,1044962122310688903),(45,15436669071),(46,210474893807917696933313978372),(48,7342659925882862485639),(61,8338874177855457427618),(63,1013414382045110407),(64,136355415589054),(66,101165003055239),(71,1008903084292841607),(72,139104932921557),(73,65289927079802283383455878),(74,14497276051),(75,15101255827),(76,76473007717344430653481012),(78,123709420404822),(79,32040260853933970167242781),(83,1013428675763691668),(84,1139536064345866327),(85,1031427681043161140),(86,1121517267924459682),(87,14161494171),(88,968330550303973414),(97,8560320698773867970640),(99,10000425012),(101,990910679572701236),(102,10000310324),(104,14295408692),(105,117107988668468),(107,712789),(108,32040260853936719080628262),(109,56630217932847),(111,10134536324),(113,1751958533391704108),(120,1040450275608117380),(121,139104932790324),(122,14362280022),(123,136901614182452),(127,50583239294995),(128,7932775547170254880788),(129,7859141720754028060724),(133,454910295165534213),(134,1013428677843779720),(136,53332421566486),(137,1153058408905679008),(138,247725470450524196),(147,3691372576),(149,1135023660840230941),(150,17614340000019892293831591029203386408),(151,1013428127484280994),(152,4538376475924081524780),(153,3911164658871674519556),(158,1139536064412590180),(160,614083548195143307569361199157),(162,17614299400537456790225941803330404373),(164,72241804080034195042386066),(167,8523413666834432950320),(170,981897982156013608),(173,1013423728363749521),(175,140754200223796),(176,7674633757517434462344),(177,77380587633858429014261812),(179,7382769712),(180,17181753563),(181,64080337249461892902092932),(183,77380587354569825738973252),(185,16913473632),(187,17614360247760827874246398087079804932),(188,136904297865301),(192,10773132750418941878276),(193,10773348923201055662084),(194,6375989316),(195,95119098552372),(198,92919806599220),(199,125905424130100),(201,3911146640623465324573),(202,125905692565556),(203,125905155432500),(204,1139536061325410391),(205,117653516034101),(206,2150158270771006118242927549612052),(208,138001058529332),(209,102266259734690),(211,56628070391815),(212,55531847098376),(214,9664471073),(215,1153039714859016342),(216,636377653311096785366848700469),(223,1044962122512392367),(224,16711622708),(225,71939646596776408078729384),(227,1035923583082487942),(230,954855486757838888),(232,16913187028),(234,71939609680689989180268552),(237,1153060608130384091),(238,876641),(245,136354810109969),(246,360318210316558377),(247,3099179117818564100100),(248,1153060607929024725),(249,51131451834397),(250,1806001728584532012),(252,15101255878),(253,139104932823202),(254,55528894382125),(255,17614360195764928077464281604348329988),(256,1139534415615705294),(257,846777894948724788),(258,828762946817654836),(261,60478508638253),(262,139103523578069),(265,46733807747091),(267,9445872495206701088975),(269,7181353014),(270,139104932782264),(272,112162870763652),(274,534855084593248318369779728436),(275,8194355953692190300877398026346540),(278,122105234464770586342391812),(282,117661972242460),(283,1008859098793828405),(286,1139537163924217958),(288,139104932864184),(291,1139533865389334624),(296,24741763350557),(300,972878684515082292),(304,92367097618472),(308,47833319546887),(309,1819512527265202205),(310,846777896961876020),(311,12684369937),(312,12282388532),(313,12550823988),(314,12013690932),(317,53332153065504),(318,116556286443604),(319,761183660283428880),(320,16979255381),(321,972859992817410181),(325,66527634841684),(326,144296673280162957671068393711234342780967),(328,126458535805143),(329,123154966888544),(330,15301697621),(331,846777896962129972),(332,846777896961998900),(333,828760198978109492),(334,846774597487591476),(335,846777896022474804),(338,9298203974172413624516),(339,8302016734450324480084),(345,968382783818195111),(351,101717107875892),(352,12416639028),(353,414377898989232148),(355,12416524340),(357,139100906020916),(358,1116994424628641845),(359,139100905906228),(361,846777897297674292),(364,139102583947292),(365,9335178454533411250208),(366,262474118076930293647676858374),(367,1499188),(368,105016045436981),(370,9445746394417134690464),(371,124258908332187),(372,1013430327178862800),(376,262463237633904823839481896966),(380,67294317385454969782232824327218282500),(381,118211795779636),(382,633901771609009806824627011636),(384,17613609736706072651362042559250710532),(389,262470492037476332792990400541),(390,860288146155643045),(391,1071959526927032454),(392,1026937269984337970),(401,1139514621251829812),(404,77380587359119061139341364),(405,436899197472735261),(406,2150145892881106406623418683408388),(407,1139534415548539042),(408,56826302378620841930293300),(409,7969822200041235849268),(410,950348591616016516),(411,9798992004),(413,53332018872397),(414,463918594536169494),(417,33551491915428551205388304),(418,137451704950832),(419,2211045118801780238390740793073710),(420,11953940565911115702276),(421,1031445275444158597),(422,127008090284164),(423,8707894651364148551732),(426,116561924366468),(429,1022418281489924148),(430,56631426146372),(433,139103657795790),(435,33551491928950896100589612),(436,12027736550504854511622),(441,66498890031600237200572468),(442,118211594469559),(443,4058747614811174461495),(444,105015642783906),(446,6494042131851214160008),(448,11953940565910712549380),(452,192420978090061),(453,4021840609816753848364),(454,1139542110049198132),(455,15053020595190753755202),(457,15101190279),(459,463924641380319239),(460,1013430876733325364),(462,6375989296),(463,81922609545268),(465,1153040266292764879),(467,100062068441142),(472,120960709206068),(473,1153060607929049172),(476,12819292332),(480,14228693133),(481,138542156521492),(482,8302007711855222620305),(483,1139534415010627638),(486,279256165937225769),(487,7969961814928219332660),(489,7969822190144624566324),(493,9298185863004934184968),(495,100617059221556),(496,1044928033423663156),(500,92365486620705),(501,100616455241780),(502,53332018831392),(503,29139809837073),(504,140754467291168),(505,3624304668),(507,9445872477611091984436),(509,8560329705974331129990),(515,9335097462319832473652),(520,15052948535398095282194),(524,136904768675892),(526,8302025743299115630788),(529,959370087072415796),(533,9334710100518767632471),(534,959370087072161844),(537,16980385855),(538,8449626711987856973876),(540,9335083949869669654580),(541,59380540940373),(543,17614299425299583302709274226899599426),(544,127008962437172),(545,1130504672546816052),(553,14430126278),(554,139103322202328),(555,124258908332084),(565,65288783381667513293766708),(569,14757823148216879308818),(570,43983686705189),(571,963817604961984565),(573,262473513798528459466831339524),(574,1000287592003346619396503273478),(583,139104060407996),(585,8412688192238989238404),(587,16711950388),(588,117659086553174),(591,140754468700322),(593,117654254436437),(601,1139528367697477686),(603,140749032390806),(609,972895724394831955),(625,1121523864792662100),(634,2150187974379776882291625731211270),(637,1130507972356915350),(639,116559037759504),(644,16980582638),(649,137451704950825),(659,88255274563521079140515880),(664,53332018634781),(667,34088081924117),(684,16778911919),(685,131407076245678),(686,1013429219948675141),(706,46733808017437),(712,56630687752199),(713,1819512527668027438),(715,1002763471934474052089535889474),(718,463901001746030614),(720,1076479072627450006),(741,32040076413534074168688668),(742,1769950938648330244),(743,136349576364152),(744,136903694680160),(745,33551602663459632861003820),(746,1751958533056086060),(747,1823994134176776196),(748,3318039),(749,1842008532686258180),(750,59380406648917),(751,10804756496),(753,136903493353568),(760,1013428675763576967),(761,3173137230899041058820),(762,47832917008403),(763,262470492037476332793191841836),(764,139104998924305),(765,138553499295951),(768,1139547610023633080),(770,2400521),(773,3350821),(774,8449622214436684669076),(778,1139528367697362984),(780,16712007905),(781,1783483730447679532),(782,14499618272979467206722),(783,1819512527466643500),(784,1842030525603495980),(785,1139547059529613432),(787,1117009815576559736),(789,1139534415615606868),(790,3252549),(791,3318085),(793,14942340130748496445506),(794,55531511914532),(795,14610298737421724516418),(796,252563948965760251819355848708),(797,1152978134153748521),(798,1139536064413335652),(800,139103724904655),(807,1126026363431813270),(808,3318111),(813,756685010740740136),(817,16779108527),(818,32946918338680239438708780),(823,123705863159836),(843,414377900465774601),(851,16911933493),(861,138003139313814),(863,9194569796),(866,1116958684795863120),(870,454896551404675113),(871,1116958684795805776),(875,8818399452329718177942),(882,16980385982),(901,29140279623709),(908,441403896880578610),(918,136347495702613),(924,77380587534781988810170516),(934,6789226075725002719382),(953,837766848812695697),(975,137454390010016),(979,1819512527600934944),(980,34088551882774),(982,1116958684795871317),(983,14497276114),(984,116558367064148),(986,6510329885),(989,16711950505),(990,32040039506532928642973762),(991,139103322210492),(992,101712879058984),(995,101167352037526),(996,51131451678741),(997,101167352135830),(998,140754468831420),(1000,81919253839900),(1001,30240126828564),(1002,76473782309392211704676384),(1003,1116974629257904180),(1007,16711606450),(1009,12819111984),(1014,6510329873),(1016,5369077797),(1018,139104932921528),(1019,6510067729),(1023,139103322153148),(1024,140752589619408),(1026,10134519894),(1027,101166009729078),(1028,32989040254996),(1030,15973638334),(1031,1121512867863625780),(1033,454896551270432809),(1035,13221101638),(1038,17614360195764021198591594200123359236),(1041,9335178522155524005921),(1044,32989040255012),(1048,34088551882790),(1050,12349530278),(1058,55531511914516),(1059,55531511914578),(1060,1026920776303419446),(1061,81919790981188),(1063,12819202210),(1065,6510133316),(1066,55531042111558),(1073,262463237929061735117369688068),(1076,53332622876701),(1077,16779165879),(1079,140754468847806),(1081,819708464737198134),(1083,30240126844950),(1084,1949883),(1086,8560320698775009263749),(1089,113260906021007),(1090,116554742792225),(1091,6510256157),(1093,6198542904664877498400),(1095,1819512527802261548),(1097,4026867744),(1099,138553096519884),(1103,6510313489),(1105,16912982191),(1107,633901773896604307323291893920),(1111,860244157368016937),(1117,60480052420678),(1121,1044962122512515238),(1122,69823804902881143901438114),(1123,120411020517574),(1124,55531041751060),(1125,74961370777936232245657720),(1126,139104931815465),(1130,495452588557656105),(1137,990910679573217413),(1139,4563542024),(1142,7933045790087140098086),(1143,56630687973398),(1144,16711950520),(1153,17181376695),(1155,1126030761008660642),(1156,53330340814877),(1157,9150404781666843664404),(1160,55531847098373),(1164,9335065929974743187604),(1171,4161011729),(1172,137451235188784),(1174,9335079445721628975314),(1178,6510116872),(1180,382843355748802580),(1181,17181941950),(1182,92365487046696),(1183,1918587497101152796676),(1184,238715522013962260),(1189,876585),(1190,1040455223410622626),(1192,53332421550148),(1194,4501460462632102674469),(1195,130307430523052),(1201,463924642386993193),(1205,391843407506776071),(1206,121501739794452),(1209,1117010915222388856),(1210,140749233717398),(1211,17181941943),(1213,463918594536169513),(1216,138544975355957),(1219,463924644199129120),(1220,105007051849766),(1221,59380540940356),(1222,55531578957860),(1223,1139534415614607388),(1224,122407539720160235898421252),(1225,12684083232),(1229,139103389237426),(1230,1135044561695670462),(1231,968378385771675814),(1233,121507309953064),(1238,981902380337037398),(1240,8412688192243149996164),(1242,7969952822021809815560),(1244,1576312102623821902),(1247,118209849516210),(1251,1031441426817859781),(1252,454892702174257172),(1258,140754267455694),(1262,53331616104480),(1265,56628540227631),(1267,88255311515560969450618884),(1269,131407277514886),(1270,140754200223928),(1271,14831853600),(1273,884753),(1274,9335065929974743072916),(1276,55531042029576),(1277,15101255890),(1279,6510329888),(1283,6913015887),(1284,972878685320413319),(1285,9335178527112722612397),(1294,55531914567716),(1295,3099179116718851145732),(1299,67),(1300,6510313501),(1302,53329871052829),(1307,1761493),(1309,29140413816852),(1311,46732935602205),(1313,34088417493021),(1314,819708464200073269),(1315,17614238568165740544017971682778382365),(1316,454893802491289620),(1318,262471399174598936929398964252),(1319,828755250236260497),(1320,16980582590),(1327,118761685901447),(1329,81917643235378),(1331,986407079945396372),(1332,68010194902618800041107589),(1334,32988570296337),(1335,123314344747336099095494722),(1339,901137),(1341,138554371571901),(1344,7382630441),(1348,53330475188253),(1350,972895727750643848),(1354,2028404387190916764624879892971526),(1358,139104932790456),(1359,140754200207544),(1362,139104060448981),(1363,11275468849),(1369,972878684649226273),(1370,819701865049923605),(1372,16980492513),(1376,9445872500154570547360),(1379,15089819494550180372486),(1382,8043640691637190017166),(1385,123709488152759),(1387,119311306784854),(1390,391858251249369095),(1395,968375087236792486),(1398,495452588020785190),(1400,60480052568151),(1403,5192923331761019356561456697557076),(1405,6778798157),(1406,6778675277),(1408,126450682798133),(1410,14905446623357140467741),(1412,569517103203430547493825347719),(1413,53331481591837),(1415,5369094183),(1418,16980385975),(1430,118761685704851),(1447,1071984270166999175),(1448,972878685320405128),(1449,463904850171043881),(1450,463901001410486280),(1451,7969952807728964501637),(1452,56630687957060),(1454,121502545084448),(1455,140754468790447),(1456,972878685320413331),(1457,7969961814929762943112),(1471,1842030525804879918),(1474,14497276102),(1480,463926292795285545),(1485,4161241129),(1486,55531042127892),(1488,8302025743299115614368),(1489,454917444138770437),(1493,7248412713),(1494,1639370194458124332),(1495,4161241133),(1498,12818284576),(1501,53332488618013),(1504,891803995751981191),(1508,7248404551),(1512,7305658333200229924999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752319 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x291a02cc24d01b5 0x126c12340638906 0x105c20a801280d7 0x18602f80608027) (w 0x153c1b288bb0879 0x98437b407d894e 0x17140f84083946e 0x1c0c06dc461001e)) (q (w 0x290c3e041078106 0x29441828151153a 0x1c0c08386f90e0a 0x20c38184650106) (w 0x83c2b140838d42 0x41e1798253050a 0x1a8208cc3f5161d 0x59604186f510d2))) (q (q (w 0x1af40b6c5c1093d 0x2c0bc8702838b 0x1be20bcc0830dea 0x5963828165038a) (w 0xc8a0e2c1c50e09 0x158429c848f0362 0x15342ab849f07ea 0x74e38284d50d7a)) (q (w 0x11042a181b1091d 0x20411d81c30346 0x5435e849f061e 0x74c26a850f169e) (w 0x15820d8c4ad0e0a 0x71437c41c387ce 0x29a20d8c1b1038b 0x11740ae80f1118e)))) (q (q (q (w 0x3b45e841d38d7a 0x106c32d806f03af 0xd3c21a81a308ae 0x14e435e8401076a) (w 0x11145e0865a80df 0x6540d184570836 0xfd42b0853909de 0x29dc34281d30df2)) (q (w 0x140c28285570a9a 0x6c435e80f109aa 0xce435f816a83e3 0x59c12483f503e2) (w 0x29dc34281d30df2 0x153404181b10a06 0x13bc1e080a282d7 0x9240b5819700ea))) (q (q (w 0x15840b3806f0a72 0x1a140e986f907ea 0x1554041854d14ee 0x6c428185050aae) (w 0x52c445406f89aa 0x74c37c83f500de 0x15342818a770d0a 0x1be04186f50362)) (q (w 0xfd4041888b0de9 0x1d454640a387d2 0x1be422e80f1019a 0x5ae35e81570146) (w 0x12b43fb83050101 0xd3c20141b1802a 0x56407884c506d6 0x6c437c845d03f2))))) (q (q (q (q (w 0x2a9c1fc85670a72 0x1af4037816b0d0a 0x28fc350406f89aa 0x1bbc04186f500de) (w 0x1bd429881c480df 0x1bc22086a10106 0xce426780c280df 0xf2c105839c8187)) (q (w 0x120424387bc81e3 0x59437886ff127a 0x5ae04186f5086e 0x148c50380c30309) (w 0x1bc37e86bd03f6 0x5ac1f2816507aa 0x1c12037c1c50e0a 0x1be041806f0c2a))) (q (q (w 0x5e40aa82e50ded 0x119c2e1811302d2 0xb92061c159002a 0xc14190814b08ba) (w 0x2c37b86e50b82 0x51a089c0830dea 0x44c0aa416580b6 0x1c14037849d092a)) (q (w 0x9b2089c0c30e06 0xb9432d857b020a 0x170404b82170b42 0x5a622e8a5f1572) (w 0x55408982eb05ea 0x1bdc382849d092a 0x1a8406187030016 0x30e03780830dea)))) (q (q (q (w 0x12e418804b0f51 0x30c37c89a300dd 0x2fc17a82c280df 0x44e00f80508187) (w 0xa720aac84b0539 0xfd42e5416b8166 0x6143f6806c82f3 0x7c2e686370bc2)) (q (w 0xc742b241b18172 0xcc49c83d113ba 0x25440d883f506fe 0xfd41bf80490a76) (w 0x42e060810a8067 0x121c1bf80490361 0x6c61fa8951126a 0x4012836913f1))) (q (q (w 0x1874305863113ce 0x15a450e8409071e 0xe141e489f88003 0x20c06b86f4838b) (w 0xc8c0b4820083a7 0x170422a8243093e 0x1c1435e8ab90dca 0x1a840e6858508ba)) (q (w 0x20c37a806f0df6 0x74c37b80a30df2 0x20e24a820080df 0x28e51382f90c3d) (w 0x9020b4c1750c69 0x63421541cd81ee 0xe7c14c829f04ea 0xbf20e9c281058e)))))) (q (q (q (q (q (w 0x5be19f833102de 0x74c3df83930105 0x188c163816f0e9e 0xe620b7c1cd0c7a) (w 0x5bc24d85ad0ae6 0x3dc300416f8b82 0x74e35b82d9039b 0x201428f823f07c1)) (q (w 0x17044ba8b5f0b76 0x56424c857f060a 0x76c25f83d283e3 0x20c00e81db8442) (w 0x26c0b083fd07fe 0x92434780790112 0x7c4190831f029a 0xb1c17586ab02b2))) (q (q (w 0x7c60b780110646 0xffc153808303b5 0x22404d816107fa 0x2434680790ee6) (w 0xa0419182c70596 0x188c23183c48137 0x58616386990fae 0x1a342f8839f0789)) (q (w 0x26c0b081cd08ce 0xa04163814b029a 0x32c2f8833482c3 0x126c23183990076) (w 0x90431140cb858e 0x32e00882c70196 0x440ac825b0135 0x58417580cb064e)))) (q (q (q (w 0x26e0b7801103e2 0x26c16c800903a5 0xb44300409b83e2 0x126c197892c8197) (w 0x32e06584630dce 0x32e06587bb0c45 0x2cc0b0ca3b0d55 0xcfc2ae874f13ea)) (q (w 0xc1c00b416f8672 0x2a943a7801f0c36 0x5bc4c5853902c2 0x289c26889e3072e) (w 0x4f404d826503fa 0x26b200fc0cb0eca 0x8f455283bf0c82 0x1405284f482df))) (q (q (w 0x10540b7400584ca 0x1d3c23189f51232 0x9940b080b308ee 0x7e00f80cb0136) (w 0x5dc154840f11dd 0x5341a140a5944e 0xc8418f85f5143e 0x5862c88af1014a)) (q (w 0x12c09685d7044d 0x5fc0b080050866 0x289c404882901b2 0xa04145826503fa) (w 0xbd44c787be82c3 0x7c140816105d6 0x72404d80cb027a 0x6645c8827c803f))))) (q (q (q (q (w 0x1bc04e82810152 0x18ac3df409b803e 0x32e175809d8c82 0x1bc14084331736) (w 0x1bc09e8b91047a 0x27e20b0c09b003e 0x175c0e7832d009a 0x2c1431a884705f2)) (q (w 0xbdc09a82ef0276 0x4d605e80b7144e 0xc2418381690145 0x224c12b8b9b026e) (w 0x1bc05b80bd026a 0x26c3b2801f027a 0xc2418380a282d3 0x5d412b81f30147))) (q (q (w 0x15a42058ba3143a 0x1aac0b48b9d0852 0x5843b2874f067e 0x26c00f806f027a) (w 0x32c18f401f841a 0xbac04e823c8137 0x95c219831f12f6 0x10cc04d409d8502)) (q (w 0x150c25b409b8502 0x354065c5c10f9a 0x8f418f833d05d6 0x16ea0b0c01f0136) (w 0xc141bb854d0b82 0x8f41b0816102d3 0x18ac57b409b8136 0x242ca83b30c82)))) (q (q (q (w 0x99454a41618502 0x21c1cf416f944e 0x9fc52782a70142 0x5bc163825b0d1a) (w 0x164419e80d50766 0x2426b8161047a 0xc6c2fa831d0492 0x274037814b0136)) (q (w 0x26e2e08281003e 0x32a04ec5c102c1 0xcf417580d502b2 0x8f41b081690642) (w 0x26e00f809b013a 0x2a2047c157011d 0x255c2d6409d80f2 0x2ac03740a18b56))) (q (q (w 0x2ae22482bc8153 0x1c82065c12b0d71 0x1eb413e412b90e6 0x1c8a0b0c4f3002a) (w 0x1d7a0b4c7210016 0xa04347416f8016 0x15fc07a41778d1a 0xe441cd84a08333)) (q (w 0x74e0f4806e839b 0x1db40c7c18f00dd 0x7a62bd829883b7 0x7c606382750535) (w 0x113a0f9c0c70405 0x3b4090805703d2 0x1ce039806e80af 0x1ba04ac45f0129))))))) (q (q (q (q (q (q (w 0xa3441840ed83ca 0x7a601481ee83cb 0x8d20f7c7a90096 0x12ca100c6ab0012) (w 0x149a101c7230012 0x17dc3058ac708fa 0x1245e48a6f0c66 0x1204243893506fe)) (q (w 0x159c12985610456 0x35c145420b87ea 0x4c62978130841b 0x2752081c1090205) (w 0x14ac2e94109802a 0x88600a899c842f 0x17ca040c0150101 0x201c3a64227944e))) (q (q (w 0x1ba115c2710542 0x97c037422f85a2 0x6260c4806e8463 0x1ba0c3c18700dd) (w 0x146403742338a3a 0x90612e806e8477 0x1ba03cc07900dd 0x1c4037407780ee)) (q (w 0x6360c6806e80e3 0x1ba121c2c500dd 0x7840374245857e 0x6ce0d9806e83c3) (w 0x1ba0dac1b500dd 0x6f403741b7836e 0x6ee0dd806e837b 0x1ba0c5c18b00dd)))) (q (q (q (w 0x77c03741918322 0x7660ec806e83bf 0x1ba0dcc1b900dd 0x3dc037424d858e) (w 0x78e0f1806e81ef 0x71a037c1e700dd 0x72429141c78392 0x94e0e4852083cf)) (q (w 0x5aa0e4c1c90599 0x8bc2c6416b82e2 0x2b9a12ec45f04ab 0x6e419b425f8486) (w 0x15ec4fd822084c3 0x9b618a82bd09f6 0x8842de850b15a5 0xdd428580808443))) (q (q (w 0x9b4110857313f6 0x155c040426d862a 0x14e42474275862e 0x180c001818284fb) (w 0xbcc2ec85d501ba 0xa1c144859305da 0xaac00b82ad0356 0x16c229400384ca)) (q (w 0x37632781470ae6 0xabc418804d10c5 0x60e209841c809b 0x70a0d5c087038d) (w 0x3ac19b41c38a9e 0xcda13fcb510246 0xaea144c27f00e6 0x2eba07dc1b901f6))))) (q (q (q (q (w 0x38419b41b985e6 0x39406f428b81d6 0x976119825c81bf 0x3a408485a10b69) (w 0x1dbc4578a50851b 0x7042e8428f802a 0x15ac4c485bc8533 0x69446a89630a9a)) (q (w 0x9561198254854f 0x8ec26a819110f9 0x5960b28450855f 0x9fa15fc35105f5) (w 0x63414f427f96ae 0x8bc2e842c5819a 0xb3606b8750858f 0xaec15c830d00dd))) (q (q (w 0xaec0d981a28573 0xaee3a6837904ee 0xb1e16384650599 0x1dda14cc4650531) (w 0xb341638299051e 0xb242f182cc851f 0x2a52147c28f0e4a 0xc7c2fa89e303ca)) (q (w 0xc2413283cd0096 0xb401587d283cb 0x77c0f883368057 0x292016c07300ee) (w 0x91c3bb40a58546 0x77e1478775086e 0x2872076c2b901d9 0x16120b5cb9d02d6)))) (q (q (q (w 0x1d443b686ad067e 0x45c59683368533 0x2bb208bc07300ee 0x20c24f42a3834a) (w 0x44029c0530107 0x22604481aa858f 0x6ae3928a450e41 0x4ae392812b074d)) (q (w 0x133c12f819f11d9 0x97e07785790aee 0x62e2a1818b09d5 0xb3613c841b1335) (w 0xb460398077066d 0x86610c821f03a5 0x15fc2e385950f3d 0x27ac159421f8356))) (q (q (w 0x1f1c4df886b01f6 0x15fc2e38595062a 0x98207dc24301de 0x16ba0c4c2b90312) (w 0x6240e9821513de 0xaec10c8595059a 0x15fc2e3825f0022 0x62c14c824301de)) (q (w 0x15fc2e3825f01f6 0x4412180ef0576 0x1ac207dc1170296 0x1d541fa84bb0912) (w 0x87c0a580fb0ede 0x9e416840fb8356 0x90c07387cb0246 0x55c2fc8176822f)))))) (q (q (q (q (q (w 0x91c2348203022e 0x15fc2e3859501f6 0x45e0c382d281f7 0x3bc1ef822b0646) (w 0x31c1024189849a 0xccc14440c781c2 0x982070c271049a 0x31c10283eb019a)) (q (w 0x63414d41ab849a 0x6ac07580fd066e 0x62423480c701c2 0x3ec126812b04e2) (w 0x31e2bf85c70022 0x45a070c3150c9d 0x4aa075c245059e 0x240a07dc0c712ee))) (q (q (w 0x3ec06387310486 0x3ee0ef875e818f 0xca407580a90141 0xc5407c81ae8143) (w 0x442ca80a08153 0xbb440440a1848a 0x3c426884210716 0x261c4ee854f0386)) (q (w 0x27fc25d846d005e 0x278c1f68a2707ea 0x13dc42a402f84ca 0xc640b388310006) (w 0x9944f183f5063a 0x1ac40ee802e822f 0xd7402041ab8a62 0xc268833f0216)))) (q (q (q (w 0xe00b826513c6 0xbb4001811905b9 0x12c00b82071012 0x193c182884f1062) (w 0x4407481ab0296 0xe2ca81dd086e 0xc1412d84ff0c9d 0x12aa020c321064e)) (q (w 0x192432a8491070e 0x11b402082f516fe 0x165421b89ff0976 0x278c44280e907ea) (w 0x77413280030eaa 0x26043ae4003818e 0x5e41c240038006 0x10a421380250812))) (q (q (w 0x289c060802b0fa6 0xc11b87508083 0x11d40ff4003818e 0x2e406a83070636) (w 0x20a44048141002e 0x54c08b8a6302ee 0xbc02083f50296 0x2c298876303a2)) (q (w 0x9941508a270afe 0xd1c193402f83ba 0x96c3f689f3113e 0x278c1fa802702a6) (w 0xbc3aa874f00fa 0x3ec1328a2703ba 0x31c2bf800308d2 0x1bc0c7851e8007))))) (q (q (q (q (w 0xc1c4c9402f83c6 0x158429c838b091e 0x27741ea80f1067e 0x12ec236847f0f7a) (w 0x289c1f689ff024e 0xd12025c3f50016 0x1be2ca83050636 0x7cc19b808f0cfd)) (q (w 0x193c42782cf058a 0x1654126801101d2 0x213c11881ac80fb 0x544074807d0c9e) (w 0x442fc804b0296 0x1f6018859503ba 0x24d431980250459 0x287429d8a0712a2))) (q (q (w 0x1d84268843b067e 0x289c03e87630086 0x1f600581dd049a 0xe7c4278231011d) (w 0x1e40ab811b0c9e 0x1d742ca85f90d1a 0x1f4074824d0022 0xd9a060c0c70006)) (q (w 0xc9c2528211060e 0x27cc53b87f7075e 0x2d640a9825b0fda 0xfd4060874f004e) (w 0x31c513807d0eaa 0x76c14b407d8006 0x98c2b5856d02d6 0x924017819f0556)))) (q (q (q (w 0x15fc190832505d6 0xbc03c8690805f 0xa4a017c24d124e 0x193c2de81570a9a) (w 0x3060ef875f01d2 0x67c348823103c5 0x1ab403982ab029a 0x7cc14b833704c6)) (q (w 0xbc1678187058a 0x16540608305109e 0x1d44018824d0022 0xe063800300fa) (w 0x11f2017c46f0e31 0x18cc52683070f92 0x9940fe802f0bee 0x11ec4c881fe805f))) (q (q (w 0xc8203ec307111e 0xadc0a583050d4e 0x90c077857b0246 0xb4422e873113f6) (w 0xe8c40040c7812e 0x31c078c5c106c6 0x2c540e8411788ba 0xc08b81690233)) (q (w 0xb94182866e822f 0x11742e083630dca 0x3c20a9ca3f0d72 0x54c11a416b88ba) (w 0x45e0018117147e 0xc20a9c24316c5 0x934021416b82d6 0x2840b4801f02ef)))))))) (q (q (q (q (q (q (q (w 0x2c0b581d10b82 0x1d82050c1170006 0x2ed415b411782ee 0x27ec0a9857b0296) (w 0x54e22e824301de 0x1c8440480b30219 0x25c22e82d102a6 0x54e17a86a8821b)) (q (w 0xdb4235410d821a 0x7e40ac80e9025e 0x434008845d049a 0xf1a086c0030142) (w 0x1d7404dc74f0136 0xe00180a1021a 0x24d401280230fa5 0x15e40aa40238056))) (q (q (w 0xae27884eb0672 0x1772050c1510655 0x42c49a80330416 0x1cac39287271092) (w 0x6c42ee410b944e 0x3a449a81010066 0x1abc02083f5067e 0xce11b82950a62)) (q (w 0x12405c8863002d 0xcfc42a8101126a 0x1060fe84370046 0xca05cc57708a5) (w 0x289c11d810b0476 0x40652287248067 0x158419d824f0715 0x1534202810702ce)))) (q (q (q (w 0x50c04082d505ce 0x12c42781a30296 0x135426b82650316 0x28fc35c83f504ea) (w 0xcc08080e903ba 0x102019c0030022 0xc44020c3f504ca 0xcc14a80e904ca)) (q (w 0x40411b8101144e 0x28fc06b86aa8067 0xce019810b82d2 0x6ec07782430f8d) (w 0x15ec055410d8006 0x13540c583b900f6 0x6ec11d88c3037e 0x6ec121883480f7))) (q (q (w 0xce00180330157 0x1ae2097c5c1058d 0xc09780c7147e 0x28fc11a40338066) (w 0x42e019810a818f 0x3b2091c2d10245 0xfec02a805f0486 0x6ec26a823b1186)) (q (w 0x80202fc00300ab 0x1d8419f81d10b0a 0x2c085803300be 0x8c1fa86388067) (w 0x6240954023944e 0xf42d1829e80bf 0x3b626a818f09d6 0xcc008805f0061))))) (q (q (q (q (w 0xefc53d829e80bf 0x63c27584ed007a 0xfda085c4d50476 0x8ec0c780ed007a) (w 0x221c357403d89aa 0x2314165848e81db 0x215427283590a72 0x12042448179067e)) (q (w 0x76431a801108fe 0xa545138171030e 0x934018803d01da 0x53a095c0030066) (w 0x78c12483f5067e 0xcdc19182c482ab 0x7c40aa81bd036e 0x44076802d0256))) (q (q (w 0xcc1268031007a 0x1404229412b8006 0x4ae001812b0aee 0x157c2eb835f10a9) (w 0x121419387a70616 0x2dc09d8137131a 0x232431a84e5017a 0x2e7205ec33f144e)) (q (w 0x289c1858001026e 0x4de2468485067e 0x29dc0c0860500d9 0x2f241af83d10a7a) (w 0x7141f3802510aa 0x2bf40004025867e 0x2f40128137108e 0x1b63b686ad067e)))) (q (q (q (w 0x289c21b84f30256 0x934018803d052a 0x4ae001803300be 0xe3416281f3066d) (w 0x9342868511037a 0xfd442a83590172 0xf407680030066 0x1b40018033049a)) (q (w 0xc401e82950256 0xcc00184f3049a 0xf602f8a27086e 0x18d457e80250001) (w 0xad2000c33f108e 0x9140dd80eb0772 0x122416c402584e2 0x45c3b287370002))) (q (q (w 0xc27980d703a2 0xad2000c03d0066 0x5ba02fc1bb062a 0x20a000c03d0002) (w 0x1704029403d8b82 0x6f403881d680a7 0x9344a6406d86de 0x401980030022)) (q (w 0xc00880188067 0xcc0e880010016 0xe940c883548003 0x14e41c584eb09d2) (w 0x41c0b38561049e 0x68c04082d50a9a 0x9941fa8275109e 0x8ec03d818b0e42)))))) (q (q (q (q (q (w 0xc00884d709aa 0x66000875d0ea2 0x188420889550309 0xc1c05a846d0f7a) (w 0x12ec58588290262 0x2a2451d89ff024e 0x7f41fa815105ea 0x43439086a904ca)) (q (w 0x10dc3a887330eae 0x6600080190ea6 0x3140f780e30bd1 0x1c600280338052) (w 0x1aa203dc0ab0005 0x1c8439987570326 0x643a8874f00f6 0x4bc00140198002))) (q (q (w 0x43ae801900f7 0x1b41cf811a8033 0x1a3403c80e902ae 0x6412685950bf2) (w 0x1d443ae80010006 0x1f4412c406d8002 0x64c2fc868d049a 0x1ccc3ab857f08d2)) (q (w 0x1c842ca874f0ea2 0x1b40018019004a 0x1ec000875d0002 0x241a000c0010eba) (w 0x660fb83130dae 0x2dfc30d8a6f0225 0xfd40d380590a9e 0x96176825702ce)))) (q (q (q (w 0x6e4012886b0e51 0x16542de83051736 0x153451382810436 0x302012c25702ce) (w 0x16540128725062a 0x2a439840258002 0x940e8857f0b8e 0x2d4c1828512804b)) (q (w 0xe1c10b40598b2a 0x2924176806d8716 0xc1400b8b9b0372 0x159c0f6854d0b7a) (w 0x165402c83f502ce 0x401282570502 0x5e0128a3f0d5a 0x3541ac86bb0b71))) (q (q (w 0x2d4c2ce863b060a 0x171c012878900b3 0x744000857f002e 0x2244414017802e) (w 0x38400d814709f6 0xd64153402581f2 0x1ee22684510ae6 0x130c5698ab512d9)) (q (w 0xd8c2a683dd093e 0x20e22e85c11572 0x564012c3150049 0x5c00080830e62) (w 0x8fc0e340838022 0x18603085bd057a 0x35403d84c101b9 0x2d4c2ce8059060a))))) (q (q (q (q (w 0x16600080170106 0x1841828b011735 0x27ec07785730af6 0x28fc358406195a6) (w 0x402c80610e52 0x66c5cd4059802e 0x1862e0893b060a 0x5a402c8119002d)) (q (w 0x5e02c80c700b2 0x1662e082e506c5 0x250416184850cc9 0xf9c35680bf1392) (w 0x2a042b181670756 0x2e6c18280810a9a 0x24a2041c257144e 0x1ab400082570b2a))) (q (q (w 0x40400b808305ea 0x2eb42b140898002 0x2a62a6865f1502 0x5c04480ef04d9) (w 0x1b45d540898202 0x59c17982ed03da 0x13cc020808307ea 0x95c0448a27002e)) (q (w 0x8dc07480011296 0x8844cf40418112 0x20e0e4894c80db 0x15cc2bd831500d9) (w 0x15fc097808313f6 0x402080170022 0x1d7c29882d8802f 0x5c0e8800b002e)))) (q (q (q (w 0x400580608083 0x5e00b804103a2 0xc94020c15107e5 0x3a40ab864f060a) (w 0x165439285f90d12 0x412b80170062 0x52c182864e80c3 0x12a036c8931736)) (q (w 0x11fc01540838632 0x213c0ca85431416 0x20c192814b0c9e 0x79c074806d05d6) (w 0xb7c03080110afe 0x1654000894b04ae 0x1a5a015c0170062 0x2d540d282a70162))) (q (q (w 0x211c488805c8113 0x1de402ec1a9108a 0xfd4411847f0112 0xc940a882570b2a) (w 0x184074806d0106 0x44a5825705be 0xac00b80310b2a 0x2eac23f827c8057)) (q (w 0x1b4175837b0112 0x1dbc5aa80e9054e 0xc42ca80610056 0x5c000825705be) (w 0xfd402087d48057 0x4439282750646 0x412b82df0b2a 0x24fc0284041802e))))))) (q (q (q (q (q (q (w 0x67c03480670562 0x53a028c51503aa 0x101c02883390a0e 0x3b2028c4d50872) (w 0x12d41ce805100ba 0x21e42d781a308fe 0x15340a8806f0a72 0xfd40b3804b1756)) (q (w 0xc8c12b894b0b2a 0x4015804104ea 0x12e00b80310022 0xc1407180a90b79) (w 0x14612b832504a2 0x68c04c8129066d 0xe2c2d7820708f2 0x2a042b183ab0a72))) (q (q (w 0x51c0a1854d010e 0xc1418383090b7a 0x135c19182570b2a 0x15b41a0830080bb) (w 0x4e4212842901fe 0x2e6c29b82ef05ee 0x6c02e406184ae 0x55c0288061060a)) (q (w 0x135c26a81eb0d22 0x1044a58595144e 0x12c35680e904ea 0x400b80310056) (w 0x28a00dc57f0022 0x224c19281350426 0x5ec0ba833f04ae 0x2dc109405d817a)))) (q (q (q (w 0x5ec02e80610146 0x1db419f80bd02ea 0x10402586ad0036 0xc412b894b0056) (w 0x6e0008a27002e 0x14c37287e300b1 0x4412b845d0062 0x6e00b801b0002)) (q (w 0xa0a015c0e900f5 0xb7c391404181d2 0x5e00d80170016 0x6c00584a30ebd) (w 0x1762e083f08097 0x174030843303a1 0x5c3b2873703a2 0x6c005804b04ae))) (q (q (w 0x2c00d86ab0002 0x1d444428892802f 0x5c0a98001002e 0x6e00b872105be) (w 0x12e55c85a10079 0x4422e80ef0eba 0x6e00b87210036 0x412b859505b5)) (q (w 0x5c3a8875d110a 0x99408a82f080bb 0xc14151875480c3 0x2ae437280530a9a) (w 0x6c00b80110eba 0x26c000c05d0002 0x5c3ae801700ba 0x6e0228226802f))))) (q (q (q (q (w 0x3442d280570449 0x5a022c4590762 0x33c19b4053946e 0x17600881fa80af) (w 0x10dc56b406788fe 0xbd4465890a80d3 0x238c21780b30826 0x1d6c35b841300d2)) (q (w 0x1a623f86b70912 0x44056406780ce 0x19c03480cb08fe 0x1a6119858880cf) (w 0x5ca036c5410039 0x176033847f00ba 0x1dd43c8801102d9 0x17623f806700ba))) (q (q (w 0x68a033c24106f9 0x44191406f8022 0x20e008816280f7 0xdca043c011109d) (w 0x4401e40898022 0x660088018807b 0xb42008c0110095 0x30c3ad404b8192)) (q (w 0x26635b8a3700ba 0x117c25d80e91565 0xfd404a82d1045e 0x117c02e8a9d02e6) (w 0x59204ac099045e 0xa3204dc0e902b2 0x28e22f85950b7e 0x1dbc1fa8bbb0d61)))) (q (q (q (w 0x2a600a845f0056 0x2eec2ef80250d49 0x5405483f5113e 0x42012c0a30eee) (w 0x27b40078059020a 0x117c00a80250b86 0x3e04a809900ba 0x960be817f0071)) (q (w 0x1e404786270235 0x15e06480568073 0x129c25281510615 0x1e2c3a38b0b00b3) (w 0x3c3b4872f02a2 0x524435405d8f6a 0xadc13c82770aea 0x1f1c0d981bb062a))) (q (q (w 0x2424047c0e70486 0x17635b82f500ba 0x118c0ac8ac10f21 0x3c3b480d70eb6) (w 0x1e4204ac05d0eea 0x1743ba80950b82 0x25606b875a80bb 0x564053804b04fd)) (q (w 0x2942025c4630486 0x54402e82f5176a 0x2a7c466822e8133 0x3c2df809905b2) (w 0x26600780fb00ba 0x1e22051c00f01e9 0x134457d40a7802a 0x1663c6878100b2)))))) (q (q (q (q (q (w 0x74402c846504a9 0x174053800f0f6a 0x289c0a882f51126 0x26439880990146) (w 0x16f400c814880b3 0x39c2ba827704f2 0x16416487df062a 0x26435c805d002a)) (q (w 0x422007c00f01f6 0x1654400850907b2 0x1740b985c508ce 0x10fa007c00f095a) (w 0x124c19b4019895e 0x8c00d887680b3 0x2d449a88530092 0x8e11e87888037))) (q (q (w 0x12635c80090d55 0x1c8a02ec0530ec5 0x14c3af409980a6 0x29e02987648147) (w 0x1d82054c2030e61 0x8343b240ad80a6 0x2de02986aa8163 0x26205cc053001d)) (q (w 0xb840de80fd057a 0x2cc02b88a71012 0x1ac2bd82eb0446 0x165449687ff0e72) (w 0x118c3b58aa50b82 0x1d8c07d800f002e 0x115403640bd8172 0x118c3b58aa50c82)))) (q (q (q (w 0x2f40078763002e 0x3c051800f00a6 0x2f623182e880db 0x3c05fc4370151) (w 0x3c02580168183 0x1dc06484928097 0x2cc1e1407785a2 0x11c2bb89b48167)) (q (w 0x67c16e83fb009e 0x1ea443b83070612 0x1dc08e80d501ca 0xb440f08b6080ef) (w 0x10341f386328187 0x13c0238add0706 0x4cc16e86510712 0x841838309111e))) (q (q (w 0x35406f87a910ee 0x7f403b80c3023a 0x10dc51381590f02 0x304059878d04ca) (w 0x5c00484630096 0x86007806d03be 0x19434d833911cd 0x183408e8141054a)) (q (w 0x11e059815901be 0x8402a80a9001d 0x154023806d086e 0x135411d84370afe) (w 0x84157800f0012 0x5c03681df08c6 0x10dc0078023001e 0x2ac04c402180da))))) (q (q (q (q (w 0x2ac00780bf001e 0x64c3f88144808f 0xa143c68a2707ea 0x135c3538265050e) (w 0x13cc0108047083e 0x165a025c00f0012 0x44401281511616 0xaa444783070066)) (q (w 0xa1c06c812d000a 0x7f451381e5050a 0x1e04353802104ca 0x13cc004878d0096) (w 0x96023800f083e 0xfd43f8801b00e1 0x5c401484ed0672 0x29c1328285050e))) (q (q (w 0x135400784f30042 0xbd405b404b8476 0x11c20f804b009f 0x2552025c00f004a) (w 0x27fc00d813108e6 0x7d4014802104ca 0x1c2c5448229060e 0xa1c002803302a2)) (q (w 0x8413281fd050a 0x13cc20f8047014e 0x12c056804f001e 0x3c00b800f004a) (w 0x64268802e800b 0x9c1bf889f075a 0x164451384a707ea 0x661b0826513c6)))) (q (q (q (w 0x643f683f5004d 0x107c002878d0046 0x1a6a00cc00f0012 0x3540f4814d0282) (w 0xa842bf82ad0642 0x3c4148265050e 0x8e052881c8037 0x1e40458351007d)) (q (w 0x1a6c05e8431112e 0x1e044f983e30c1a 0x8c0be820f0fe2 0xc141bb854d101a) (w 0xa1c41480290036 0x16441b081590d4e 0x107c513878d0166 0x84007800904ca))) (q (q (w 0x6600c80fb08c6 0x3a00dc9b90975 0x2d403e40218092 0x20a401480211512) (w 0x994513819b050e 0x3c002805d0eca 0x54402440218032 0xbcc4148209064e)) (q (w 0x1a3a010c00f0042 0x14e44f984c702ba 0x1dac03585c1154a 0x8e3af8463001e) (w 0x2a200cc0190042 0xc0078019011e 0x60a001c00f000a 0x2e841ac83e3102e))))))))) (q (q (q (q (q (q (w 0x1624d81f902b2 0xe00780530005 0x2ec003401987de 0x1840f28307016a) (w 0x5445448a3b04a2 0x25ac02486a7013e 0x9940588a270ed6 0x3c00180b90152)) (q (w 0x72c0268380800f 0x2d405d862f039e 0x1c2c12886cd1052 0x54417a8a3b160a) (w 0x289c00380090d56 0x2a420f82650162 0x1e00780030172 0x1a9c34d8a6d0091))) (q (q (w 0x47c09280df00ea 0x564231800f0166 0x8a010c0b901f6 0x1c12b80210012) (w 0x2a4001857f0392 0x3c00b800f0172 0x2e4024874e800f 0xc07d8a2d001e)) (q (w 0x271c48c40218172 0x2c54010402393ea 0x8605c876b000e 0x3c010841f002d) (w 0x3c05c80488043 0x204c1a48268804b 0x2ec05a82670bb6 0x18dc0ce85f70c5a)))) (q (q (q (w 0x94413d824b071e 0x5443c6870b1616 0x2c51380a105ea 0x3ec01280090006) (w 0x2e00780210172 0xf6c3068a670039 0x1fc02b811d00ca 0xc14073815b0286)) (q (w 0x224c5cd869b0296 0x1c00c82f504ae 0x3c01080090006 0x5c0058463004a) (w 0x7040224003801e 0x1132003c00302be 0x116420982bf12e6 0xc40298003000e))) (q (q (w 0xe7425540078006 0x27fc25d865108da 0xfd43558151160a 0x8a005c00904ae) (w 0x3e1a580890726 0x2c07d806b08c6 0x5dc02182c10152 0xc406880090162)) (q (w 0x78a00cc003000e 0xe3411c84eb005a 0x21c49d85bd0b46 0x1ec167824d031e) (w 0xa7c1ad84430006 0xc068818f049a 0xbdc1778062803b 0x1adc0a883270976))))) (q (q (q (q (w 0x289c0b3854f0aa2 0x741fa82570f16 0x115c2aa8012803b 0x1504043806f0102) (w 0x9d403d848f1416 0xc26a8595095a 0x1e1c35b815116ba 0x3ca009c3f5003a)) (q (w 0x4e001801308ca 0x3ec231849b001d 0x6400180d10026 0x1e0018031000e) (w 0x3e00180f700d1 0x1062009c00302ed 0xc12640198006 0x1c367875a803b))) (q (q (w 0x4c003800107ea 0x4e00380168003 0xc2010c0170ed1 0x54402840238006) (w 0x16543c584d70d6e 0x4009872f0046 0x961fa86c48003 0x400980070129)) (q (w 0xc40e0821c8003 0x20a013c0d701ea 0x153423f886f062e 0x3c12b81670976) (w 0xc1fa85bf0b2a 0xc0038031110a 0x15fc013400f8002 0x6001800f0002)))) (q (q (q (w 0x1d6a007c0d70331 0xc14d4027802e 0xbe001829c8053 0x332018c003053d) (w 0xc06940338006 0x10e0018270807f 0x65a022c00304e5 0xc3eb40478006)) (q (w 0x12e001880e8093 0xb7a026c0030409 0xc17d404f8006 0x156001807a80a3) (w 0xf3a02bc0030341 0xc1fb40618006 0x196001842280c7 0x342034c0030859))) (q (q (w 0xc081406b8006 0x1c6001849680db 0x63a01dc0030075 0xc0c640758006) (w 0x1e6001818680ef 0xb12016c0030059 0xc085407b8006 0x1f611986188007)) (q (w 0xa03fc0a30ee9 0x188a001c007003a 0x25ca040c1d1001e 0x170400880630066) (w 0x16c566401188ba 0x2e1404d80e902b2 0x16e04b845d0522 0x1d400e80110006)))))) (q (q (q (q (q (w 0x4c3b4800100fe 0xe003802701ae 0x412e807d01f5 0x77c03f40038006) (w 0x44279805a8023 0xb8c057405b8002 0x1042bd8093005e 0x11c3d780e902b2)) (q (w 0x1e1c1a6800d0066 0x4422e801300b6 0x35c00380210002 0xaa006c007004e) (w 0x3400a876f08be 0x3403880010006 0x403880fa8007 0x1cba001c003001a))) (q (q (w 0x1c94003801700e2 0x602780010006 0x26c2001c0170101 0x14422c80e9006a) (w 0x1e000841300d6 0x3601f80770051 0xc2009c01d000d 0x1a4035833700ee)) (q (w 0x5412980188043 0xa6054872e8033 0x1e02015c57b1361 0xbe000877f027a) (w 0x56407480610245 0x16201ac45d003a 0x494504811f00da 0x4231806b02b2)))) (q (q (q (w 0x106000801e807f 0x43bf8053005d 0x27fc503801a805f 0x544135865107ea) (w 0x29c05b803f0022 0x7401784d10132 0x6c00380f48037 0x1ec0154007803a)) (q (w 0x6e000801d00ca 0x2340da85591611 0x1cc022807900de 0x84032803101ca) (w 0xdc2e7402b803a 0x27401c806703a6 0x92412d869902ae 0x4004801d007e))) (q (q (w 0xac1758055064e 0x4435b81510a3e 0x74024803f00ae 0x107c00384370012) (w 0x1e000802309e6 0x1cb4008402b802e 0x9c001802b006a 0xd403f4003800e)) (q (w 0x1ac145804c800f 0x361218043001a 0x82001c04f0005 0x1a3c3318055010a) (w 0x165402080110bf2 0x74001805d0e46 0x1dac00b805300d6 0x24011401d80a6))))) (q (q (q (q (w 0x1da200ec017003a 0x58451440138026 0xc3c380130d6e 0x743b48007003a) (w 0x4e3c58192800f 0x1c35b8a270e5e 0x7c3c84021803a 0x1dd400384370e5e)) (q (w 0x1e000801d0042 0x36003800d002d 0x90c006805f0f0d 0xe00180070086) (w 0x8a003c4650241 0x8bc2bf80f5043a 0x1ac003400d8006 0x761378030800f))) (q (q (w 0x7403c80870b71 0x165408d81570d1a 0x23c414781d10b7e 0xc1178007086e) (w 0x16b40e68108803b 0x152010c5bf0b2a 0x74087802112ea 0x1c0e88a9d0b7e)) (q (w 0x8bc478800d086e 0x17ec2ad401d8006 0x15c451803b0b7a 0x49403580df027e) (w 0x1ac232801b153a 0xc11788f1002a 0x1e001822f000e 0x3600e80d70019)))) (q (q (q (w 0x1dc01185bf00c5 0xc11787b10066 0x32003c00d000e 0xc003800f01d2) (w 0xb43fa8022800f 0xe001822f000e 0x2a003c071004d 0x2e00180530162)) (q (w 0x8c0058a370ed1 0x2c04c872e8017 0xa400986b68017 0x4400584370012) (w 0x242004c023144e 0x8c004801504a6 0x2602780030002 0x54129804b09c5))) (q (q (w 0x40018009004e 0x400f80288013 0x240138023000a 0x36c0034005809e) (w 0x107c002c0050012 0x1400b87ac800f 0x1c00b8025000e 0x2600380170eea)) (q (w 0x2ae401e855501e1 0x1c00480170f22 0x5c040800908ba 0x64003c007000a) (w 0x1c00780010006 0xa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h32 h36 h44 h52 h56 h58 h59 h62 h64 h76 h78 h79 h100 h111 h120 h122 h123 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752319 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1069 85),(R (R Z2058 u100 100) u120 120),Z3471⟩,⟨Z286,Z1296,Z2330,Z3898⟩,⟨(R u76 Z595 76),(R (R Z1547 u78 78) u96 96),Z2623,Z4029⟩,⟨Z904,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3095,(R Z4146 u62 62)⟩⟩,⟨⟨Z35,(R u85 Z1110 85),Z2135,Z3525⟩,⟨Z404,Z1341,(R Z2377 u78 78),(R Z3943 u78 78)⟩,⟨(R u76 Z615 76),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R Z2696 u100 100) u120 120),Z4054⟩,⟨Z941,(R u101 Z1901 101),Z3198,Z941⟩⟩,⟨⟨Z87,(R u85 Z1169 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3706⟩,⟨Z479,(R u76 Z1423 76),Z2480,Z3984⟩,⟨(R (R u79 Z772 79) u111 111),(R u36 Z1727 36),Z2796,Z4092⟩,⟨Z982,(R u101 Z1938 101),(R u127 Z3293 127),Z982⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1230 u96 96) u120 120),Z2261,Z3811⟩,⟨(R u76 Z541 76),(R u85 Z1475 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4006⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1773 36),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4125⟩,⟨Z1035,(R u101 Z2000 101),Z3352,Z1035⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u21 Z1077 21),(R u57 Z2070 57),Z3495⟩,⟨(R u79 Z334 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2342,Z3902⟩,⟨(R u76 Z599 76),(R u32 Z1558 32),Z2636,Z4036⟩,⟨Z921,(R u37 Z1875 37),(R (R Z3100 u122 122) u123 123),(R Z4152 u62 62)⟩⟩,⟨⟨(R u1 Z43 1),(R u21 Z1131 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3613⟩,⟨(R u1 Z420 1),Z1358,(R (R Z2406 u15 15) u63 63),(R Z3950 u78 78)⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2710 21) 37),Z4058⟩,⟨Z954,(R u37 Z1907 37),(R Z3205 u122 122),Z954⟩⟩,⟨⟨(R u1 Z92 1),Z1182,Z2211,Z3749⟩,⟨(R u76 Z489 76),(R u76 Z1430 76),(R Z2485 u111 111),Z3990⟩,⟨(R (R u79 Z776 79) u111 111),Z1737,(R Z2802 u120 120),Z4098⟩,⟨Z989,(R u37 Z1959 37),Z3317,Z989⟩⟩,⟨⟨(R u36 Z157 36),(R u57 Z1245 57),(R Z2270 u100 100),Z3820⟩,⟨(R u79 (R u76 Z545 76) 79),(R u85 Z1493 85),(R Z2588 u122 122),(R Z4013 u62 62)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1791,(R u57 Z2926 57),Z4130⟩,⟨Z1041,(R u56 Z2019 56),Z3412,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1085 21),Z2086,Z3503⟩,⟨(R u79 Z346 79),Z1325,(R Z2354 u62 62),Z3909⟩,⟨(R u76 Z606 76),(R u127 (R u79 Z1595 79) 127),(R Z2644 u123 123),Z4041⟩,⟨Z925,(R u101 Z1889 101),(R u57 Z3124 57),(R Z4165 u62 62)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1144 21),(R Z2167 u122 122),Z3644⟩,⟨Z455,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2439,(R Z3954 u78 78)⟩,⟨Z681,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2736 85) 101),(R Z4063 u62 62)⟩,⟨Z962,(R u37 Z1913 37),(R Z3210 u122 122),Z962⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1193 32),(R (R Z2221 u111 111) u123 123),Z3755⟩,⟨(R u76 Z501 76),(R u76 Z1440 76),(R u57 Z2490 57),Z3996⟩,⟨(R u32 Z793 32),Z1758,(R u56 Z2813 56),Z4115⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z3321,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z173,(R u121 Z1265 121),(R u37 Z2284 37),Z3825⟩,⟨(R u79 Z551 79),Z1506,(R Z2593 u122 122),Z4020⟩,⟨Z883,(R Z1812 u100 100),(R u121 Z2939 121),Z4135⟩,⟨(R u21 Z1050 21),(R u56 Z2025 56),Z3420,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1106 85),(R u121 Z2102 121),Z3519⟩,⟨Z386,(R Z1337 u122 122),Z2366,Z3915⟩,⟨(R u76 Z611 76),(R u32 Z1609 32),Z2677,Z4045⟩,⟨Z930,(R u101 Z1894 101),(R u127 (R u121 Z3143 121) 127),Z930⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1159 85),Z2181,Z3666⟩,⟨Z469,(R Z1391 u123 123),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3959 u62 62) u78 78)⟩,⟨Z687,Z1712,Z2753,Z4084⟩,⟨Z970,(R u101 Z1934 101),(R u127 (R (R Z3260 u111 111) u123 123) 127),Z970⟩⟩,⟨⟨(R u65 Z126 65),(R u56 Z1201 56),(R u76 Z2253 76),Z3769⟩,⟨Z532,(R u21 Z1456 21),Z2548,Z4000⟩,⟨(R u79 (R u76 Z810 76) 79),Z1765,(R u127 Z2852 127),Z4119⟩,⟨Z1019,(R u101 Z1987 101),Z3326,Z1019⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1277 121),(R u101 Z2311 101),Z3870⟩,⟨(R u79 Z557 79),Z1517,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4025⟩,⟨Z898,(R u36 Z1822 36),(R u121 Z2943 121),Z4141⟩,⟨(R u85 Z1061 85),(R u56 (R u36 Z2030 36) 56),Z3430,(R u85 Z1061 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1073 85),(R (R Z2060 u100 100) u120 120),Z3488⟩,⟨(R (R Z298 u69 69) u78 78),Z1305,Z2333,Z3899⟩,⟨(R u76 Z596 76),(R (R Z1550 u78 78) u96 96),Z2626,Z4031⟩,⟨Z906,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3096,Z4148⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1111 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3560⟩,⟨Z405,Z1352,(R Z2379 u78 78),(R Z3944 u78 78)⟩,⟨(R u76 Z616 76),(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R Z2698 u100 100) u120 120),Z4055⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),Z3199,Z944⟩⟩,⟨⟨Z88,(R u85 Z1170 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3742⟩,⟨(R Z480 u12 12),Z1424,(R Z2482 u111 111),Z3985⟩,⟨(R (R u79 Z773 79) u111 111),(R u36 Z1728 36),Z2797,Z4093⟩,⟨Z983,(R u101 Z1939 101),(R u127 Z3296 127),Z983⟩⟩,⟨⟨Z139,Z1235,(R u76 Z2262 76),Z3813⟩,⟨(R u76 Z542 76),(R u85 Z1481 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4007⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1774 36),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4126⟩,⟨Z1036,Z2011,Z3353,Z1036⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1080 21),(R u57 Z2074 57),Z3496⟩,⟨(R u79 Z335 79),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2344,Z3905⟩,⟨(R u76 Z600 76),(R (R Z1579 u15 15) u63 63),Z2639,Z4037⟩,⟨Z922,(R u37 Z1879 37),(R (R Z3101 u122 122) u123 123),Z4156⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1133 21),Z2161,Z3632⟩,⟨(R Z429 u137 137),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2408 u15 15) u63 63),(R Z3951 u78 78)⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2716 21) 37),Z4059⟩,⟨Z956,(R u37 Z1908 37),(R Z3206 u122 122),Z956⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1187 32),(R (R Z2217 u111 111) u123 123),Z3752⟩,⟨Z495,(R u76 Z1434 76),(R Z2486 u111 111),Z3991⟩,⟨Z777,Z1755,(R Z2803 u120 120),(R Z4099 u62 62)⟩,⟨Z990,(R u37 Z1960 37),Z3318,Z990⟩⟩,⟨⟨(R u36 Z160 36),(R u57 Z1248 57),Z2276,Z3821⟩,⟨(R u76 Z546 76),Z1500,(R Z2589 u122 122),(R Z4014 u62 62)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1808,(R u57 Z2927 57),(R Z4131 u62 62)⟩,⟨(R u21 Z1044 21),Z2020,Z3413,(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1103 85),(R u121 Z2093 121),Z3505⟩,⟨(R Z349 u69 69),Z1328,Z2356,Z3910⟩,⟨(R u76 Z607 76),(R u127 Z1597 127),(R Z2645 u123 123),Z4042⟩,⟨Z926,(R u101 Z1890 101),(R (R Z3129 u62 62) u63 63),Z926⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1156 85),(R Z2168 u122 122),Z3661⟩,⟨Z459,Z1381,Z2444,(R Z3955 u78 78)⟩,⟨Z682,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2742 85) 101),Z4081⟩,⟨Z967,(R Z1931 u166 166),(R u127 Z3246 127),Z967⟩⟩,⟨⟨(R u65 Z116 65),(R u56 (R u32 Z1197 32) 56),(R (R Z2222 u111 111) u123 123),Z3756⟩,⟨Z505,(R Z1442 u96 96),Z2511,Z3997⟩,⟨(R u32 Z797 32),(R Z1759 u100 100),(R Z2832 u63 63),Z4116⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1971 37),Z3322,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u76 Z175 76),(R u121 Z1268 121),(R u37 Z2287 37),Z3854⟩,⟨Z554,(R u32 Z1511 32),Z2594,Z4021⟩,⟨Z894,(R Z1813 u100 100),(R u121 Z2940 121),Z4136⟩,⟨(R u21 Z1057 21),Z2026,Z3424,(R u21 Z1057 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1107 85),(R u121 Z2106 121),Z3521⟩,⟨Z400,(R Z1338 u122 122),Z2367,(R Z3916 u62 62)⟩,⟨(R u76 Z612 76),(R u32 Z1614 32),Z2682,Z4047⟩,⟨Z931,(R u101 Z1895 101),(R u127 (R u121 Z3144 121) 127),Z931⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1166 85),Z2188,Z3668⟩,⟨Z476,(R Z1392 u123 123),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3981⟩,⟨Z690,(R u36 Z1723 36),(R u56 Z2765 56),Z4085⟩,⟨Z971,(R u101 Z1935 101),(R u127 (R (R Z3262 u111 111) u123 123) 127),Z971⟩⟩,⟨⟨(R u65 Z127 65),(R u56 (R u32 Z1202 32) 56),Z2255,Z3773⟩,⟨(R (R Z533 u12 12) u15 15),(R u21 Z1458 21),Z2551,Z4002⟩,⟨(R u79 Z812 79),(R u36 Z1770 36),(R Z2855 u120 120),Z4121⟩,⟨Z1020,(R u101 Z1988 101),Z3327,Z1020⟩⟩,⟨⟨(R Z190 u100 100),Z1282,(R u101 Z2320 101),Z3871⟩,⟨Z558,(R Z1525 u62 62),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4026⟩,⟨Z899,(R u36 Z1825 36),(R u121 Z2944 121),Z4142⟩,⟨(R u85 Z1062 85),(R u56 Z2031 56),Z3449,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 (R Z1075 u69 69) 85),Z2064,Z3489⟩,⟨Z300,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2336,Z3900⟩,⟨(R u76 Z597 76),Z1553,Z2627,(R Z4032 u62 62)⟩,⟨Z908,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3097,Z4149⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1112 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3598⟩,⟨(R u1 Z408 1),Z1353,Z2383,(R Z3945 u78 78)⟩,⟨(R u76 Z617 76),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R Z2699 u100 100) u120 120),Z4056⟩,⟨Z945,Z1905,Z3200,Z945⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1171 85),Z2200,Z3745⟩,⟨(R Z481 u12 12),(R u76 Z1428 76),(R Z2483 u111 111),Z3986⟩,⟨(R (R u79 Z774 79) u111 111),Z1729,Z2798,Z4094⟩,⟨Z984,(R u101 Z1941 101),Z3302,Z984⟩⟩,⟨⟨Z141,(R u57 Z1239 57),(R u76 Z2265 76),Z3816⟩,⟨(R u79 (R u76 Z543 76) 79),(R u85 Z1487 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4008⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4127⟩,⟨Z1039,(R u36 Z2016 36),Z3357,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1081 21),(R u57 Z2076 57),Z3500⟩,⟨(R u79 Z343 79),Z1316,Z2347,Z3907⟩,⟨(R u76 Z603 76),(R u79 Z1591 79),(R Z2641 u123 123),Z4039⟩,⟨Z923,(R u37 Z1885 37),(R (R Z3102 u122 122) u123 123),(R Z4158 u62 62)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1140 21),(R Z2164 u122 122),Z3635⟩,⟨(R u65 Z434 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2435,(R Z3952 u78 78)⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2719 21) 37),Z4060⟩,⟨Z957,(R u37 Z1910 37),(R Z3207 u122 122),Z957⟩⟩,⟨⟨(R u1 Z103 1),(R u56 Z1189 56),(R (R Z2219 u111 111) u123 123),Z3753⟩,⟨(R u76 Z499 76),Z1435,Z2487,Z3992⟩,⟨(R u32 Z791 32),Z1756,Z2806,(R Z4100 u62 62)⟩,⟨Z992,(R u37 Z1961 37),Z3319,Z992⟩⟩,⟨⟨(R Z162 u12 12),(R u57 Z1251 57),(R u37 Z2278 37),Z3823⟩,⟨(R u76 Z547 76),(R u32 Z1501 32),(R Z2591 u122 122),Z4017⟩,⟨(R u85 (R u65 Z873 65) 85),Z1809,(R u57 Z2928 57),Z4133⟩,⟨(R u21 Z1046 21),(R u36 Z2022 36),Z3415,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1104 85),(R u121 Z2096 121),Z3506⟩,⟨(R Z378 u136 136),Z1331,Z2358,Z3911⟩,⟨(R u76 Z608 76),(R u127 (R u79 Z1598 79) 127),(R Z2646 u123 123),Z4043⟩,⟨Z927,(R u101 Z1891 101),(R u127 (R u121 Z3132 121) 127),Z927⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1157 85),(R Z2169 u122 122),Z3663⟩,⟨Z465,(R Z1389 u123 123),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3956 u78 78)⟩,⟨Z683,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2745 85) 101),Z4082⟩,⟨Z968,(R u101 Z1932 101),(R u127 (R (R Z3258 u111 111) u123 123) 127),Z968⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1199 32),Z2250,Z3757⟩,⟨Z512,Z1447,(R u121 Z2516 121),Z3998⟩,⟨(R (R Z799 u12 12) u15 15),(R Z1760 u100 100),(R u127 Z2849 127),Z4117⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1972 37),Z3323,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u76 Z178 76),(R u121 Z1271 121),(R u37 Z2290 37),Z3866⟩,⟨(R u79 Z555 79),(R u32 Z1512 32),Z2610,Z4023⟩,⟨Z896,(R Z1814 u100 100),(R u121 Z2941 121),Z4138⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 (R u36 Z2028 36) 56),Z3427,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1108 85),Z2112,Z3522⟩,⟨Z401,(R Z1339 u122 122),Z2369,(R Z3941 u78 78)⟩,⟨(R u76 Z613 76),(R u32 Z1620 32),Z2688,(R Z4048 u62 62)⟩,⟨Z932,(R u101 Z1896 101),Z3186,Z932⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1167 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3670⟩,⟨Z477,(R Z1393 u123 123),Z2473,Z3982⟩,⟨Z691,(R u36 Z1724 36),(R u56 Z2766 56),Z4086⟩,⟨Z972,(R u101 Z1936 101),(R u127 (R (R Z3263 u111 111) u123 123) 127),Z972⟩⟩,⟨⟨(R u65 Z128 65),Z1214,(R u76 Z2256 76),Z3774⟩,⟨(R (R Z534 u12 12) u15 15),(R u21 Z1461 21),Z2560,Z4004⟩,⟨(R u76 Z821 76),(R u36 Z1771 36),(R u56 Z2869 56),(R Z4122 u62 62)⟩,⟨Z1028,(R u101 Z1996 101),Z3328,Z1028⟩⟩,⟨⟨(R Z268 u5 5),Z1288,(R Z2325 u111 111),Z3872⟩,⟨(R u76 Z592 76),Z1533,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4027⟩,⟨Z901,(R u36 Z1831 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4143⟩,⟨(R u85 Z1064 85),Z2046,Z3469,(R u85 Z1064 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1076,(R u57 Z2067 57),Z3491⟩,⟨(R u79 Z331 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2340,Z3901⟩,⟨(R u76 Z598 76),(R u32 Z1554 32),Z2630,Z4034⟩,⟨Z920,(R u37 Z1873 37),(R (R Z3099 u122 122) u123 123),Z4151⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1130 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3612⟩,⟨(R u1 Z414 1),Z1355,Z2387,(R Z3948 u78 78)⟩,⟨(R (R Z642 u5 5) u15 15),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2700,Z4057⟩,⟨Z946,(R u37 Z1906 37),Z3204,Z946⟩⟩,⟨⟨(R u1 Z91 1),Z1180,Z2205,Z3746⟩,⟨(R u76 Z488 76),Z1429,(R Z2484 u111 111),Z3989⟩,⟨(R (R u79 Z775 79) u111 111),Z1732,Z2799,Z4097⟩,⟨Z985,Z1958,(R (R Z3316 u96 96) u120 120),Z985⟩⟩,⟨⟨(R u36 Z151 36),(R u57 Z1242 57),(R u76 Z2268 76),Z3817⟩,⟨(R u79 (R u76 Z544 76) 79),(R u85 Z1490 85),Z2583,Z4012⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4128⟩,⟨Z1040,(R u56 (R u36 Z2017 36) 56),Z3372,Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1083 21),(R u57 Z2080 57),Z3501⟩,⟨(R u79 Z344 79),Z1319,(R Z2353 u62 62),Z3908⟩,⟨(R u76 Z604 76),(R u127 Z1592 127),(R Z2642 u123 123),Z4040⟩,⟨Z924,(R u37 (R Z1888 u5 5) 37),Z3105,(R Z4159 u62 62)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1142 21),(R Z2166 u122 122),Z3639⟩,⟨(R u65 Z450 65),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2437,(R Z3953 u78 78)⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2720 21) 37),Z4062⟩,⟨Z959,(R u37 Z1911 37),(R Z3209 u122 122),Z959⟩⟩,⟨⟨(R u1 Z104 1),(R u56 (R u32 Z1191 32) 56),(R Z2220 u123 123),Z3754⟩,⟨(R u76 Z500 76),(R u76 Z1436 76),Z2488,Z3995⟩,⟨Z792,Z1757,(R u56 Z2812 56),Z4114⟩,⟨Z1001,(R u37 Z1969 37),Z3320,Z1001⟩⟩,⟨⟨(R u76 Z172 76),Z1256,(R u37 Z2281 37),Z3824⟩,⟨(R u76 Z548 76),(R u32 Z1503 32),(R Z2592 u122 122),Z4018⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4134⟩,⟨(R u21 Z1048 21),(R u56 (R u36 Z2023 36) 56),Z3418,(R u21 Z1048 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1105 85),(R u121 Z2100 121),Z3517⟩,⟨(R Z379 u136 136),(R Z1336 u122 122),Z2361,Z3913⟩,⟨(R u76 Z609 76),(R u127 (R u79 Z1599 79) 127),Z2675,Z4044⟩,⟨Z929,(R u101 Z1892 101),(R u121 Z3137 121),Z929⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1158 85),Z2170,Z3665⟩,⟨Z466,(R Z1390 u123 123),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3958 u78 78)⟩,⟨Z684,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2746 85) 101),Z4083⟩,⟨Z969,(R u101 Z1933 101),(R u127 (R Z3259 u123 123) 127),Z969⟩⟩,⟨⟨(R u65 Z118 65),(R u56 (R u32 Z1200 32) 56),Z2252,Z3765⟩,⟨Z528,(R u21 Z1452 21),Z2541,Z3999⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1761 u100 100),(R u127 Z2850 127),Z4118⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1985 101),Z3325,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u76 Z181 76),(R u121 Z1274 121),(R u101 Z2310 101),Z3868⟩,⟨(R u79 Z556 79),(R u32 Z1514 32),Z2613,Z4024⟩,⟨Z897,(R u36 Z1819 36),(R u121 Z2942 121),(R Z4139 u62 62)⟩,⟨(R u85 Z1060 85),(R u36 Z2029 36),Z3428,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1109 85),Z2117,Z3524⟩,⟨Z403,(R Z1340 u122 122),Z2372,(R Z3942 u78 78)⟩,⟨(R u76 Z614 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2694 u100 100) u120 120),Z4052⟩,⟨Z936,(R u101 Z1898 101),Z3187,Z936⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1168 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3703⟩,⟨Z478,Z1422,Z2478,Z3983⟩,⟨(R u79 Z756 79),(R u36 Z1726 36),(R Z2778 u62 62),Z4088⟩,⟨Z980,(R u101 Z1937 101),(R u127 Z3291 127),Z980⟩⟩,⟨⟨(R u65 Z129 65),Z1220,(R u76 Z2259 76),Z3810⟩,⟨(R u79 (R u76 Z539 76) 79),(R u21 Z1462 21),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4005⟩,⟨Z830,(R u36 Z1772 36),(R u56 Z2875 56),Z4124⟩,⟨Z1031,(R u101 Z1997 101),Z3351,Z1031⟩⟩,⟨⟨Z285,Z1293,Z2329,(R Z3896 u78 78)⟩,⟨(R u76 Z594 76),Z1544,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4028⟩,⟨Z903,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3052,Z4145⟩,⟨(R u85 Z1066 85),Z2052,Z3470,(R u85 Z1066 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
