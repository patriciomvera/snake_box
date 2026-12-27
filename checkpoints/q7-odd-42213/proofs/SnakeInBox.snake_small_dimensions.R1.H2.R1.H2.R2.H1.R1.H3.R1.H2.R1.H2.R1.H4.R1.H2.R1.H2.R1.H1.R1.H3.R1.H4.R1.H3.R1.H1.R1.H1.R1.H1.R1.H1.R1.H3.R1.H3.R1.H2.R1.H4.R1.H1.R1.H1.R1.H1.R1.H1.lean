import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2678354 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 12685058221) (lf 3506485) (lf 141838207991812)) (node (lf 5704687637) (lf 1062963875027648652) (lf 3359091) (lf 5704687637)) (node (lf 100617059377319) (lf 17248805081) (lf 100617059377319) (lf 100617059377319)) (node (lf 3959873587) (lf 17181638840) (lf 3959873587) (lf 3959873587))) (node (node (lf 13221666949) (lf 175926021685296) (lf 3424585) (lf 13221666949)) (node (lf 47832446984199) (lf 1712333) (lf 3506559) (lf 47832446984199)) (node (lf 101716168335525) (lf 1044961022799544484) (lf 101716168335525) (lf 101716168335525)) (node (lf 101716973625493) (lf 140754468946156) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 73733) (lf 6912860231) (lf 3539285) (lf 73733)) (node (lf 122056126677134) (lf 52232641372183) (lf 2064508) (lf 122056126677134)) (node (lf 11879686309) (lf 68726792429645) (lf 11879686309) (lf 11879686309)) (node (lf 105015642841255) (lf 3449251) (lf 105015642841255) (lf 105015642841255))) (node (node (lf 114361021612172) (lf 745549) (lf 3342691) (lf 114361021612172)) (node (lf 125905692598437) (lf 14698569883) (lf 125905692598437) (lf 125905692598437)) (node (lf 16040468655) (lf 1007715) (lf 16040468655) (lf 16040468655)) (node (lf 12819325083) (lf 3309863) (lf 12819325083) (lf 12819325083)))) (node (node (node (lf 9798992004) (lf 1564735) (lf 3424567) (lf 9798992004)) (node (lf 117110136283283) (lf 7449862223) (lf 3187075) (lf 117110136283283)) (node (lf 127004935774343) (lf 17181638864) (lf 127004935774343) (lf 127004935774343)) (node (lf 12148170899) (lf 8389615675) (lf 12148170899) (lf 12148170899))) (node (node (lf 13355786375) (lf 6778691653) (lf 3195211) (lf 13355786375)) (node (lf 12282159239) (lf 14698602707) (lf 1376296) (lf 12282159239)) (node (lf 8560118005452542083208) (lf 1612349146651181126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 846776247694688404) (lf 210014909087838) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 92368171745412) (lf 127008023109831) (lf 3473751) (lf 92368171745412)) (node (lf 1351717) (lf 119311441649815) (lf 1351717) (lf 1351717)) (node (lf 15906218149) (lf 139104127590573) (lf 15906218149) (lf 15906218149)) (node (lf 828762948696850582) (lf 3383707) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 10134659219) (lf 1794255) (lf 3359079) (lf 10134659219)) (node (lf 125906229502117) (lf 1567303803656110156) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040583343) (lf 2056419) (lf 16040583343) (lf 16040583343)) (node (lf 9224227824150620029082) (lf 3162411) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 2483200005) (lf 516151) (lf 3440955) (lf 2483200005)) (node (lf 117110136283269) (lf 14966972615) (lf 3416479) (lf 117110136283269)) (node (lf 819750800968704134) (lf 15504023779) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1482805) (lf 16980598971) (lf 1482805) (lf 1482805))) (node (node (lf 13355901063) (lf 125908377247941) (lf 3342667) (lf 13355901063)) (node (lf 153933104447496) (lf 186923151433796) (lf 126456051843126) (lf 153933104447496)) (node (lf 1433773) (lf 1071984270166999206) (lf 1433773) (lf 1433773)) (node (lf 1396149973036711974) (lf 3162371) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 13758734477) (lf 126458200178887) (lf 3244381) (lf 13758734477)) (node (lf 55528894308389) (lf 972895731106496662) (lf 55528894308389) (lf 55528894308389)) (node (lf 3288719399) (lf 138554371571884) (lf 3288719399) (lf 3288719399)) (node (lf 12416639157) (lf 3522841) (lf 12416639157) (lf 12416639157))) (node (node (lf 14161240211) (lf 6241755205) (lf 3539303) (lf 14161240211)) (node (lf 1368103) (lf 6376054863) (lf 1368103) (lf 1368103)) (node (lf 3288703017) (lf 1859763) (lf 3288703017) (lf 3288703017)) (node (lf 68723570860085) (lf 3326251) (lf 68723570860085) (lf 68723570860085)))) (node (node (node (lf 11074084997) (lf 12819325111) (lf 3522881) (lf 11074084997)) (node (lf 3691175943) (lf 16040714383) (lf 3359103) (lf 3691175943)) (node (lf 22542605918217) (lf 1603340847750348836) (lf 22542605918217) (lf 22542605918217)) (node (lf 1387137825643986964) (lf 1711436586065690716) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 2751537159) (lf 116561924366468) (lf 3391829) (lf 2751537159)) (node (lf 103364428988556) (lf 118761551708308) (lf 125358687682646) (lf 103364428988556)) (node (lf 3288703013) (lf 15638257833) (lf 3288703013) (lf 3288703013)) (node (lf 101717107957927) (lf 3293443) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 13892706439) (lf 180325276237892) (lf 3318163) (lf 13892706439)) (node (lf 10773348923201055662084) (lf 1777879) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 7449468967) (lf 1648378493358686254) (lf 7449468967) (lf 7449468967)) (node (lf 94905178124558541550665754) (lf 3178789) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 5704425491) (lf 15906513101) (lf 3211631) (lf 5704425491)) (node (lf 56627600613383) (lf 14967038159) (lf 56627600613383) (lf 56627600613383)) (node (lf 1466419) (lf 17248755897) (lf 1466419) (lf 1466419)) (node (lf 68723570810925) (lf 3375413) (lf 68723570810925) (lf 68723570810925))))) (node (node (node (node (lf 1106053) (lf 139100905971885) (lf 3522869) (lf 1106053)) (node (lf 46732801122309) (lf 5436465223) (lf 3391859) (lf 46732801122309)) (node (lf 127005338443943) (lf 14899937488) (lf 127005338443943) (lf 127005338443943)) (node (lf 3691405331) (lf 15571026104) (lf 3691405331) (lf 3691405331))) (node (node (lf 13221798021) (lf 1613893) (lf 3457353) (lf 13221798021)) (node (lf 12282159251) (lf 14430150867) (lf 3539327) (lf 12282159251)) (node (lf 97318121824393) (lf 1062977070777794724) (lf 97318121824393) (lf 97318121824393)) (node (lf 846777897163571364) (lf 140754468946108) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 335881) (lf 6912925767) (lf 3359063) (lf 335881)) (node (lf 122058542629014) (lf 188022797295686) (lf 122058542629014) (lf 122058542629014)) (node (lf 15906250925) (lf 68726792429613) (lf 15906250925) (lf 15906250925)) (node (lf 100617327796375) (lf 3482023) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 114361021612168) (lf 181425459019852) (lf 3375461) (lf 114361021612168)) (node (lf 99517145063557) (lf 1126021967331868826) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226791) (lf 1007667) (lf 12819226791) (lf 12819226791)) (node (lf 16845889723) (lf 3375401) (lf 16845889723) (lf 16845889723)))) (node (node (node (lf 1089541) (lf 4228341815) (lf 3506487) (lf 1089541)) (node (lf 12147925125) (lf 14027448519) (lf 3219847) (lf 12147925125)) (node (lf 127005875364007) (lf 1859683) (lf 127005875364007) (lf 127005875364007)) (node (lf 12550856883) (lf 1007707) (lf 12550856883) (lf 12550856883))) (node (node (lf 11208351879) (lf 5704818693) (lf 3244363) (lf 11208351879)) (node (lf 14429642887) (lf 14430134419) (lf 100067638165556) (lf 14429642887)) (node (lf 8560118009301034107016) (lf 1612349146651181094) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 846777897163456660) (lf 210014909087806) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 1155205) (lf 118211393151111) (lf 3490135) (lf 1155205)) (node (lf 29140078370853) (lf 118211661586583) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906349229) (lf 130307497500845) (lf 15906349229) (lf 15906349229)) (node (lf 855785096552431766) (lf 3375385) (lf 855785096552431766) (lf 855785096552431766))) (node (node (lf 14161191059) (lf 14631420108) (lf 3408231) (lf 14161191059)) (node (lf 125906229436549) (lf 1567320846287716428) (lf 125906229436549) (lf 125906229436549)) (node (lf 16040452239) (lf 2056403) (lf 16040452239) (lf 16040452239)) (node (lf 1548349) (lf 3195179) (lf 1548349) (lf 1548349)))) (node (node (node (lf 4630814725) (lf 516143) (lf 3350935) (lf 4630814725)) (node (lf 1237015) (lf 16040714439) (lf 3441021) (lf 1237015)) (node (lf 1035923583082487942) (lf 1876069) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 29140480991253) (lf 138555311210682) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 13356032135) (lf 117111747289221) (lf 3178833) (lf 13356032135)) (node (lf 155037179535378) (lf 186923151433748) (lf 1490998) (lf 155037179535378)) (node (lf 1532077) (lf 1044962122311188646) (lf 1532077) (lf 1532077)) (node (lf 1396149973036711958) (lf 3187075) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 1171591) (lf 117661570228358) (lf 3277149) (lf 1171591)) (node (lf 55528894341157) (lf 999917878962077846) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228259887) (lf 1957999) (lf 4228259887) (lf 4228259887)) (node (lf 12416639145) (lf 3162395) (lf 12416639145) (lf 12416639145))) (node (node (lf 7748434236364146507923) (lf 7315497029) (lf 3178861) (lf 7748434236364146507923)) (node (lf 30239724216359) (lf 1576312102422495310) (lf 30239724216359) (lf 30239724216359)) (node (lf 1369121227842879528) (lf 1728691) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 4094074925) (lf 3211569) (lf 4094074925) (lf 4094074925)))) (node (node (node (lf 13221568645) (lf 12819292335) (lf 3547567) (lf 13221568645)) (node (lf 5838659591) (lf 8781650092566125265038) (lf 3383707) (lf 5838659591)) (node (lf 1333088032240467976) (lf 130307766132901) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1387141674136010772) (lf 1711436586065690684) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 73735) (lf 125358017388676) (lf 3424597) (lf 73735)) (node (lf 10335977612) (lf 972894631594852500) (lf 1753174) (lf 10335977612)) (node (lf 7315267629) (lf 15638241449) (lf 7315267629) (lf 7315267629)) (node (lf 105015777091751) (lf 3326211) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 96766553849992) (lf 1477224662940811272) (lf 3514795) (lf 96766553849992)) (node (lf 10773348927599370608644) (lf 1777877) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7449600047) (lf 131407143362735) (lf 7449600047) (lf 7449600047)) (node (lf 12819341499) (lf 3227941) (lf 12819341499) (lf 12819341499))) (node (node (lf 46732801122323) (lf 15906480325) (lf 3285391) (lf 46732801122323)) (node (lf 56628540203047) (lf 1827031) (lf 56628540203047) (lf 56628540203047)) (node (lf 3691421747) (lf 15638143161) (lf 3691421747) (lf 3691421747)) (node (lf 12685107381) (lf 3391797) (lf 12685107381) (lf 12685107381))))) (node (node (node (node (lf 1204357) (lf 16980091061) (lf 3359031) (lf 1204357)) (node (lf 12147925139) (lf 7449747535) (lf 3252619) (lf 12147925139)) (node (lf 100616656707719) (lf 17181688024) (lf 100616656707719) (lf 100616656707719)) (node (lf 12282405043) (lf 2056315) (lf 12282405043) (lf 12282405043))) (node (node (lf 4765048839) (lf 5704884293) (lf 3539273) (lf 4765048839)) (node (lf 14429642899) (lf 14698586323) (lf 116559507521576) (lf 14429642899)) (node (lf 8560118009301034123428) (lf 1892455) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 846777897163571348) (lf 140754468831420) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 11342520455) (lf 5839052807) (lf 3408215) (lf 11342520455)) (node (lf 122058542596238) (lf 188022797295638) (lf 122058542596238) (lf 122058542596238)) (node (lf 12684992677) (lf 1639370194458083372) (lf 12684992677) (lf 12684992677)) (node (lf 855785096552530086) (lf 3514795) (lf 855785096552530086) (lf 855785096552530086))) (node (node (lf 114361021595784) (lf 1695949) (lf 3391845) (lf 114361021595784)) (node (lf 125906229469349) (lf 68725718605909) (lf 125906229469349) (lf 125906229469349)) (node (lf 11745419407) (lf 811059) (lf 11745419407) (lf 11745419407)) (node (lf 12550824091) (lf 3408169) (lf 12550824091) (lf 12550824091)))) (node (node (node (lf 1409359877) (lf 516155) (lf 3522871) (lf 1409359877)) (node (lf 14295408773) (lf 14966989007) (lf 3375485) (lf 14295408773)) (node (lf 127005338427527) (lf 6913040483) (lf 127005338427527) (lf 127005338427527)) (node (lf 12282388627) (lf 1007675) (lf 12282388627) (lf 12282388627))) (node (node (lf 13355835527) (lf 6778560517) (lf 3260747) (lf 13355835527)) (node (lf 14429905047) (lf 981902380739747986) (lf 1474612) (lf 14429905047)) (node (lf 385069) (lf 1612345298024710182) (lf 385069) (lf 385069)) (node (lf 1499191) (lf 210014908956734) (lf 1499191) (lf 1499191))) (node (node (lf 1417357) (lf 127007486173319) (lf 3539287) (lf 1417357)) (node (lf 55528357437477) (lf 999917878962176198) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906218125) (lf 139104127393965) (lf 15906218125) (lf 15906218125)) (node (lf 855784546461073558) (lf 3408153) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 14161207443) (lf 5436448837) (lf 3424615) (lf 14161207443)) (node (lf 810742502202318980) (lf 1826911) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1450033) (lf 2056371) (lf 1450033) (lf 1450033)) (node (lf 4094124085) (lf 3244331) (lf 4094124085) (lf 4094124085)))) (node (node (node (lf 9463472261) (lf 4228341815) (lf 3375425) (lf 9463472261)) (node (lf 3691175955) (lf 13893165199) (lf 3506557) (lf 3691175955)) (node (lf 1384489) (lf 1603340847750594628) (lf 1384489) (lf 1384489)) (node (lf 1387141674136125476) (lf 2072701) (lf 1387141674136125476) (lf 1387141674136125476))) (node (node (lf 7305658333200028598407) (lf 125907840311429) (lf 3342673) (lf 7305658333200028598407)) (node (lf 1532059) (lf 186922681532436) (lf 117661971955796) (lf 1532059)) (node (lf 1532079) (lf 15638257893) (lf 1532079) (lf 1532079)) (node (lf 1396146124410372118) (lf 3227907) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 1433743) (lf 126457663250566) (lf 3211615) (lf 1433743)) (node (lf 55528894275589) (lf 14564384981) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449485359) (lf 7449927759) (lf 7449485359) (lf 7449485359)) (node (lf 12416622761) (lf 3195163) (lf 12416622761) (lf 12416622761))) (node (node (lf 1220629) (lf 7315628109) (lf 3244397) (lf 1220629)) (node (lf 30239321546759) (lf 14967070935) (lf 30239321546759) (lf 30239321546759)) (node (lf 11879702697) (lf 137454121795762) (lf 11879702697) (lf 11879702697)) (node (lf 8389107765) (lf 3244337) (lf 8389107765) (lf 8389107765)))) (node (node (node (lf 11074117765) (lf 105015844192430) (lf 3375433) (lf 11074117765)) (node (lf 5838921751) (lf 184723389923404) (lf 3408255) (lf 5838921751)) (node (lf 1333091880732508168) (lf 1062977070778040516) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 101716973740197) (lf 1711436586065559612) (lf 101716973740197) (lf 101716973740197))) (node (node (lf 2751537159) (lf 1630279) (lf 3473749) (lf 2751537159)) (node (lf 12617678988) (lf 118761551593620) (lf 1867876) (lf 12617678988)) (node (lf 4094009381) (lf 128108541542568) (lf 4094009381) (lf 4094009381)) (node (lf 105015777091735) (lf 3350935) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 114358739894408) (lf 180324605132808) (lf 3228003) (lf 114358739894408)) (node (lf 99517413531813) (lf 6376104027) (lf 99517413531813) (lf 99517413531813)) (node (lf 11879702695) (lf 16040902830) (lf 11879702695) (lf 11879702695)) (node (lf 12685107379) (lf 3309861) (lf 12685107379) (lf 12685107379))) (node (node (lf 3556941829) (lf 13758931085) (lf 3342703) (lf 3556941829)) (node (lf 10846928735012546469894) (lf 1827023) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 3959857203) (lf 17181769944) (lf 3959857203) (lf 3959857203)) (node (lf 139100906021045) (lf 3424565) (lf 139100906021045) (lf 139100906021045))))) (node (node (node (node (lf 1204359) (lf 16980091053) (lf 3408183) (lf 1204359)) (node (lf 14295408787) (lf 7449731143) (lf 3449251) (lf 14295408787)) (node (lf 127005875314855) (lf 17181688016) (lf 127005875314855) (lf 127005875314855)) (node (lf 12550840499) (lf 1024123) (lf 12550840499) (lf 12550840499))) (node (node (lf 11208302727) (lf 6778626117) (lf 3162443) (lf 11208302727)) (node (lf 118209782145171) (lf 14295916691) (lf 117659019165736) (lf 118209782145171)) (node (lf 8560081976655523119240) (lf 61029808136231) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 828761849185206420) (lf 8255168575) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 11342520453) (lf 56630687883271) (lf 3424599) (lf 11342520453)) (node (lf 999903581216882830) (lf 188022327394326) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 11611185293) (lf 139104127590605) (lf 11611185293) (lf 11611185293)) (node (lf 855785096552530070) (lf 3547567) (lf 855785096552530070) (lf 855785096552530070))) (node (node (lf 1812127763) (lf 1794253) (lf 3457381) (lf 1812127763)) (node (lf 125905424130181) (lf 68725718556749) (lf 125905424130181) (lf 125905424130181)) (node (lf 16040452263) (lf 203417839222834) (lf 16040452263) (lf 16040452263)) (node (lf 16845856923) (lf 3457321) (lf 16845856923) (lf 16845856923)))) (node (node (node (lf 2483101701) (lf 4228309039) (lf 3391803) (lf 2483101701)) (node (lf 14295670933) (lf 16040730831) (lf 3391869) (lf 14295670933)) (node (lf 127005875298439) (lf 194620404039779) (lf 127005875298439) (lf 127005875298439)) (node (lf 837769598330101906) (lf 16980599003) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 11208417415) (lf 55531042086981) (lf 3293515) (lf 11208417415)) (node (lf 1543675913) (lf 1744981) (lf 125356540198966) (lf 1543675913)) (node (lf 163831125229612) (lf 1071984270166999238) (lf 163831125229612) (lf 163831125229612)) (node (lf 34638307680295) (lf 2105597) (lf 34638307680295) (lf 34638307680295))) (node (node (lf 1679501) (lf 127008023044231) (lf 3178845) (lf 1679501)) (node (lf 29139809902597) (lf 999917878962176150) (lf 29139809902597) (lf 29139809902597)) (node (lf 1433647) (lf 130307430383788) (lf 1433647) (lf 1433647)) (node (lf 101717107974313) (lf 3490073) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 12013756563) (lf 6241787981) (lf 3457383) (lf 12013756563)) (node (lf 1026915284316102788) (lf 6376087639) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 3288719401) (lf 1859795) (lf 3288719401) (lf 3288719401)) (node (lf 8389107771) (lf 3309867) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 10000343173) (lf 4228309039) (lf 3408193) (lf 10000343173)) (node (lf 5838659603) (lf 16040845519) (lf 3539325) (lf 5838659603)) (node (lf 26940786663461) (lf 1603336999258325028) (lf 26940786663461) (lf 26940786663461)) (node (lf 1387141674136125460) (lf 68727732019293) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 1122313) (lf 125908377182341) (lf 3375445) (lf 1122313)) (node (lf 1794203) (lf 118761551708356) (lf 1736788) (lf 1794203)) (node (lf 12483674284) (lf 128108608659625) (lf 12483674284) (lf 12483674284)) (node (lf 1396149973036613654) (lf 3252619) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 1695887) (lf 4765294601) (lf 3293535) (lf 1695887)) (node (lf 10773132750418941878276) (lf 14564384981) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4228243495) (lf 7449927727) (lf 4228243495) (lf 4228243495)) (node (lf 101717040857256) (lf 3326235) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 3556941843) (lf 14027432133) (lf 3309933) (lf 3556941843)) (node (lf 56628540153895) (lf 1827035) (lf 56628540153895) (lf 56628540153895)) (node (lf 97318457409704) (lf 17248886969) (lf 97318457409704) (lf 97318457409704)) (node (lf 8389107757) (lf 3309873) (lf 8389107757) (lf 8389107757)))) (node (node (node (lf 11074183301) (lf 516157) (lf 3408201) (lf 11074183301)) (node (lf 47832446984211) (lf 1712335) (lf 3441023) (lf 47832446984211)) (node (lf 1333091880732491784) (lf 1062977070778040484) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 103916265447589) (lf 139105067180221) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 2751537157) (lf 5839118407) (lf 3490133) (lf 2751537157)) (node (lf 10403111055) (lf 1761367) (lf 1884262) (lf 10403111055)) (node (lf 7315234853) (lf 1941613) (lf 7315234853) (lf 7315234853)) (node (lf 101717107859607) (lf 3416479) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 936845489046913160) (lf 180325276221448) (lf 3309923) (lf 936845489046913160)) (node (lf 95119098552453) (lf 14967070931) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819243183) (lf 16040706222) (lf 12819243183) (lf 12819243183)) (node (lf 16845873339) (lf 3227943) (lf 16845873339) (lf 16845873339))) (node (node (lf 5704425477) (lf 15906480269) (lf 3482023) (lf 5704425477)) (node (lf 10847144907794660253702) (lf 14967070935) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 3557187603) (lf 17181769912) (lf 3557187603) (lf 3557187603)) (node (lf 16980091067) (lf 3473717) (lf 16980091067) (lf 16980091067))))))
set_option maxRecDepth 65536 in
private def p2678354 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71a261c2430585 0x38c0d544c5830a 0xe1c1d644c78116 0xf0c21e82b08993) (w 0x124423243c388ce 0x5ec040819688cb 0x133624d84428997 0x126c20244cf883a)) (q (w 0x123e248848e89a3 0xf2a269c3710661 0xd8c0d944d5899a 0xf1424f840b075a) (w 0x135e223844b0782 0xca226cc49b0931 0x126c21b44db861a 0x124420b44dd8886))) (q (q (w 0x10a6245842889bf 0xd9a270c4dd0569 0xff2240c3c90902 0x11fc22443fd890e) (w 0x13441fc44e388de 0x139e248843889cb 0x10ea26fc4df07f5 0xf1425044e9890e)) (q (w 0x13b610883ac89d7 0x6621eac48b07a9 0x116421744ef82f6 0x13c6097826307de) (w 0xfc2279c1890349 0xc5a1f8c12f077a 0x8141d144f586ca 0xfee24883fa89ef)))) (q (q (q (w 0x66421f845b0801 0x11fc21e44f9856a 0x13ee18b82b508ce 0xdfa27ec45b087d) (w 0x126c23444ff83aa 0x140e1b981c88a03 0x124a1f7c3ef025d 0x8440d843fd87fa)) (q (w 0x141e13d83508a0b 0xd64131842908f1 0x111e243844688f3 0x1082284c2c3093e) (w 0x121c2044421890e 0x12141da4409893e 0xd42285c00107da 0x143618e83210292))) (q (q (w 0xd440a181490255 0x7f410181368a1f 0x14460bd81948407 0x144e21c8491083d) (w 0xc7a171c0b705c5 0xd940d84515868e 0x14660bd81b08a2f 0x7fe0ff8207026d)) (q (w 0x31406081e10439 0x81e1de83ba83c3 0x141a039c18900e5 0xc7c09583210286) (w 0xac2095c1d501ca 0x4da0c4c3bf0872 0x69c0d28219028a 0xdd210ec185098a))))) (q (q (q (q (w 0x116c22543bb8316 0x13ca1dfc40b077b 0x62c09b4439810a 0x146e1df81b489e7) (w 0xb3a1e8c3c707a1 0x8a4158451d85fe 0x13a627484928a3f 0x10041e2843f0565)) (q (w 0xedc1da8000878b 0xf0421d82b2876b 0x7d41dbc39d0926 0x2d605a80c28783) (w 0xf02061c04304b9 0xfc423e43c18102 0x9ce13983988877 0x71e08584f3038d))) (q (q (w 0x68a21fc0810955 0xf1c206447d830a 0x124e04084ee881b 0x4ba1e3c3c70805) (w 0xf140cb44038a16 0x7d404083c586c6 0xfb409743c18782 0xd861b0831487db)) (q (w 0x4da215c42b04c5 0x6920fdc20103f6 0x5140d24201803e 0x108e23f84228957) (w 0xad2037c06f031d 0xd8c27644ef8a26 0xf2420284990a0a 0x10160e8847c8793)))) (q (q (q (w 0xc7a24cc1d10989 0x139c1e644f38692 0xecc1d880008a17 0xece23f83e68763) (w 0xea21f3c4d5058d 0xb1a225c44b09d6 0x2dc13544eb8a36 0xd64106843a8a27)) (q (w 0x56e1d483ad02b6 0xe6a106c2370641 0x34408d435983ea 0xf4e24483d2875b) (w 0xdd221dc2370579 0xf8a290c2a7031a 0x7941ba45238936 0x10a422a41e783ce))) (q (q (w 0xefc163442984c6 0x11561c384ec877f 0x94c148828b060d 0x13940cb44ed8066) (w 0x149e0e8837e8a4b 0xc7a294c2fb0605 0x88c15e452b84f6 0x126e24d84628a5b)) (q (w 0xcca297c487093d 0xb32298c3350622 0x804202453385f2 0xbd41664201830a) (w 0x8a415a45358552 0x14e6149835e8a6f 0xb1a29dc3110661 0x14f612182b309ba)))))) (q (q (q (q (q (w 0x11ba297c52f08d9 0x148c234446f88fe 0x119e23f846688d3 0x71223fc3350705) (w 0x640d545238216 0x90c25d4017802e 0xc5c24d84428033 0xc341218229058e)) (q (w 0x126e01483328887 0x69a29fc3710345 0x9e4184454186e2 0x81e10380008a87) (w 0x61426281630391 0x1516186832a82c7 0x972255c4ab034d 0x106c20c454789de))) (q (q (w 0x72c0b280c48833 0xc3419641658436 0x5040bb441b8486 0x5de0b1821c8283) (w 0x11b210ec3870739 0xe1c1d5446d890e 0x740a380ee890f 0x1be0f2806e803b)) (q (w 0x20a3c1d10401 0xfa409740018772 0x4be1f5812e83cb 0x762100c40f03b1) (w 0x109c13141d98822 0xfa621682628773 0x98a1f5c42f04c5 0x117418742638862)))) (q (q (q (w 0x1046230830e881f 0xd9a187c45f061d 0x124410043678906 0xd9e24883668403) (w 0x7921e7c45b079d 0x12241dc41e58912 0x4be245812e8773 0xf7a1edc48507b5)) (q (w 0x121420743df890a 0xfa623d83e8881f 0x2213c45908ad 0x11641f5400188b2) (w 0xf5e20983d687d7 0x4aa0e3c1c70395 0x13d40ca412b8676 0x5f4201441381a2))) (q (q (w 0x65c067840382fe 0x119420940cf8336 0x41c199441387f6 0x10be20681b2885b) (w 0xe841a7814b0745 0x10c626b82c4869f 0xad200ec01d0179 0xf141db445789ce)) (q (w 0x7c0a480ee876f 0xe8c1b681a3034a 0x19c05941a3874a 0xf161b582d080cf) (w 0xb8a22cc0f70a89 0xb8e1c782ff0552 0x25417fc1830365 0x11761c883a288b7))))) (q (q (q (q (w 0xae222fc0f70659 0xd8c0d844618122 0x10c114825e88f7 0x120e1c4839c84bf) (w 0x12160a981550755 0x54e0a9815108f6 0x622219c3b90865 0x7bc2414189845e)) (q (w 0x9b41b083988907 0xed41fa426d8682 0xfd6186831486c3 0xc6613882750631) (w 0x12260d4836d0745 0x22245c2750629 0x4408d44918046 0x8f417682d28023))) (q (q (w 0x5bc0b883ee89af 0x8b6116825c89eb 0x11c22a4c0890571 0xb5c15c454b881a) (w 0x13440d9454d8546 0x59c088454f882a 0x222a8c333065e 0xe1c1d445538556)) (q (w 0x155602a80608753 0xca2291c21b0a45 0x182141c2850506 0x71200ac063002a) (w 0x4fc06b40638202 0x40619f832281af 0x130a142c0270935 0x12ac0774323899a)))) (q (q (q (w 0xc4418e40ef834e 0x2a4004449b866a 0x156608785308aaf 0xcb22adc33506fd) (w 0x14bc1d544e389c6 0x157605481c88a5f 0xdd22afc09d058d 0x8415c45618622)) (q (w 0x13342af4563856e 0xaee16a82ba8acb 0x13da217c42f0899 0xb5c1674567875e) (w 0x12041fc81968ad3 0x15b610883aa8ad7 0xb3a2b7c33506f9 0xb5c2b8c2cd0062))) (q (q (w 0xa5c1af45738546 0x15d6199832f021a 0xccc01782d905a6 0x133c2af4577849e) (w 0x8440d944cf84ba 0x14122bdc17b0af3 0xa9c15c457d881a 0x160618883208aff)) (q (w 0x9e415b836b0741 0x2742bd458384ee 0x161e19c83828b0b 0x1472285c50b0161) (w 0xaa4167451d8552 0x162e08381288b13 0x7220c9c19306cd 0x93c2a9458d820e))))))) (q (q (q (q (q (q (w 0xd7a2a9c2d3059e 0x46412e416182c2 0x3b22c7c41b0486 0x56407e45918046) (w 0x10b207ec329065a 0x100c0cb41598622 0x56619b81588653 0x69a201c10b0a75)) (q (w 0x3a4279453b86e6 0x84420483aa8b27 0x165613d82388813 0x11142af45978036) (w 0xa4c129459986ce 0xe0a2cec3310b37 0x1d4296459f83a6 0x168614683088a5b))) (q (q (w 0x6222b4c2a30ad1 0xa9c2a4418985ce 0x9b6137826c8a93 0xdfa137c4110901) (w 0xe3c27b441183a6 0x90c04b82c68903 0xd861b0817289ef 0x2c2195c5170655)) (q (w 0x90c1634517813a 0xb9c13982b08b47 0x36a139c48f09ce 0x168418240db8272) (w 0x5ec2a782208273 0x2942a9454f8422 0x13c22d0c00505f6 0x9aa2d2c2ef05e2)))) (q (q (q (w 0x16a615085a7853e 0x12fa2d5c33b0b3d 0x134c0e445ad86aa 0x41c19b83308b5f) (w 0x81c13145b18622 0x16d61b683a08b67 0x2f60a6814b0179 0x5361dc844f05d1)) (q (w 0xba62a9825505a5 0x16ca0e7c1cf08f9 0x2740d94553844a 0x3c419845b782f6) (w 0xa601482528b73 0x16ee1988033065d 0x2c22dec0810161 0x164418e45bf87a2))) (q (q (w 0xb641294591863e 0x140e28182ce8b83 0x47a26fc4df0441 0x48c08945c38086) (w 0x3240cd4113804e 0x171604084568247 0x171e108809d0861 0xe642e4c4e90a3d)) (q (w 0x173606881948b97 0x35e18b80d70629 0x6c20bec17d0329 0x8a422b45cf8302) (w 0xac22e9c0810ba3 0xb0a2eac22905ca 0x11ca2ebc24305de 0x5c408f41e583ca))))) (q (q (q (q (w 0x10cc14e40cd819a 0x25c03c80b08867 0xbbc178842a8bb3 0x3d41da45db876a) (w 0xc412940f587da 0xfa422982ea8bbb 0x66c06580ce87d3 0x10ee046843a819f)) (q (w 0x45e11081170a31 0x114e01c809b0161 0x177e04580850011 0x8be117848b0561) (w 0xbc416182870751 0xd0e1a1839a850f 0xe416380250235 0xe241cd40258136))) (q (q (w 0x46c06d811c8073 0xb1c12b80b081b7 0x9cc131411b856a 0x47617782f1070e) (w 0x34e0f980d30335 0xe212bc1f70685 0x8fc2d9403983de 0x43c19943438456)) (q (w 0x3600680108753 0xee2008c0530069 0x9c4175844f047e 0x90c1f5830e806b) (w 0xb94215430f847e 0x7c40be43b985ce 0x894122834282fb 0x3dc1d3826e83e3)))) (q (q (q (w 0x972137c1b50366 0xbfa01ec245007a 0xd24076409f813e 0x83e10783ee85ff) (w 0x16021a1c4dd0b45 0x7cc1f74337866e 0x91416341ed83da 0xc3418b40a18142)) (q (w 0xe9e04084ac83e7 0xcda227c0a10769 0x86409b433781ca 0x9c415a42198436) (w 0x3740e7427187d2 0x5160a283a4839f 0x154a07fc15701fd 0x1fc10341578456))) (q (q (w 0x3942c0448b80f2 0x56429c85b089bb 0x65609f81948aa7 0x2d610c80b5026d) (w 0xee2242c4850441 0xac403d8083076a 0x4f406c407b856a 0x18a041c199032e)) (q (w 0x69425581fb0432 0x16741994063830a 0x14e4198413d8672 0xac619c83330333) (w 0x73a255c33b0705 0x73e10d821903f6 0x18c042808b0aad 0x18c0e7849880c7)))))) (q (q (q (q (q (w 0x5a429c4063895a 0x72c19c84d3085a 0xdfa0e7c1c906e2 0x74c03144d38672) (w 0xad4050848a80c7 0x102c273811d077a 0x142c15a411d880e 0x138e271855e8a17)) (q (w 0x46a1a1c3430a3d 0x102c27383cf077a 0xd2409b4557880e 0x57e0af80c48b03) (w 0xc7a2cec5c90739 0x172619085b18b2a 0xcc21e1c3c3062d 0x16622f0c3ab06a6))) (q (q (w 0x90c18684c1070e 0x5e60d38179097e 0x90c15a8565086d 0x12ca2ccc4bf0452) (w 0x1664259417982f2 0x12f4031817900ea 0x40c0ba812482f3 0xac40848008824b)) (q (w 0x6ac29f84c7010a 0x42619c812503f6 0x2742e3811d0365 0x5e208ec4c10422) (w 0x133422741098212 0xf0c17884630772 0x4741b285c7062e 0x49603f80790452)))) (q (q (q (w 0x4720bcc48b04c5 0x8a409284fb06ca 0x32403184b30982 0x16fc22641098212) (w 0x42608484bc823b 0x4961d784d3097d 0x1d419f85b5034d 0x139c23282b5062a)) (q (w 0x157c22184450192 0x4941868243013a 0x18c2598229075e 0xc7a084c4bd0212) (w 0xc4426e812b0b2e 0x141a092c0e50676 0x6ac190831f0296 0x4ae072833b0a82))) (q (q (w 0xc8418f80210b29 0x4a401b80b0834f 0xf44237832d01e2 0x2742af844d0892) (w 0x39425f82430966 0x4ac0d3830b00ea 0xabc09280e50676 0x42419d84ff075e)) (q (w 0x37409b403780c6 0x7ec0d281ab030e 0x75401b84ac80c7 0x3761c7826a806f) (w 0x143201bc0370959 0x8941f441098472 0xef4050807a824b 0x101c20582f109ce))))) (q (q (q (q (w 0x5ec10881b30862 0x8fc284845480f7 0x84c24240a185e2 0x66c06980d50652) (w 0x105c24e8441078e 0x2c2069c5d3056a 0x4a61e6809b0076 0xe1c11485d301a6)) (q (w 0x7d40c883a701a7 0x20401b412b806e 0x132c27285b6830f 0x73a109c4b30422) (w 0x4ac26041cf820e 0x2742ab85b68257 0x4ae09584bc8563 0x17141ac82230201))) (q (q (w 0xf1c0918101891e 0x2040fa844d088a 0x10ac2d1840e8247 0xbc41778367077a) (w 0x10c4203840b044a 0xe1c0bd81b300f6 0x13f408d407b8422 0xfe420084cd079e)) (q (w 0x4f6083813c8237 0x2c103817f0ad5 0x28c05482630012 0xb1c11f8245061e) (w 0xe1c0fa83130246 0xb9417380810126 0x2e01b833b0782 0xc7c13d80bd06a1)))) (q (q (q (w 0x32418881a70642 0x46c2d1819b0962 0x644157843f0246 0x1ec04981f50676) (w 0xc4c01b83870016 0x13a41ac400b8126 0xc7c111833f056a 0x3c285407b8642)) (q (w 0x9140bf85b30026 0xb1c0cb819b047e 0x48c08d82e705ca 0x7d419d80810782) (w 0x3f2007c387006e 0x11ac18583b907be 0xb0c080807b05e2 0x12fc05a801901c2))) (q (q (w 0x48c0d68115057e 0x5942a98037070e 0x7d41db81d30676 0x3c0c3809b006e) (w 0x3e19d859f0602 0x4e01b81f50425 0x1304095800b001e 0x3e29785448017)) (q (w 0xd4203dc2c10659 0xb9427840b58286 0x7941a240bd85ce 0x40610d81cc81c3) (w 0x1042091c0a90279 0x34c25e412b8676 0x4ac01b81f50102 0x2e26080130016)))))))) (q (q (q (q (q (q (q (w 0xaca009c339097d 0xb1a069c2b5024a 0xef415a82b3006a 0x6cc203840b09ce) (w 0x10bc162403582f6 0x34e27380d2824b 0x83a09ec5d10799 0x84401a41438416)) (q (w 0xf1c265403585de 0xb14092821f089a 0xd2092c09d02f6 0xebc0054035813a) (w 0x5fe0e981ce82cb 0x4e00984110965 0x139c13841cf82ca 0x7962d1853d088a))) (q (q (w 0x3f41b2830d0105 0x10400083dd07c2 0xf1c280842304ba 0xad42208437087a) (w 0x79404b809b02ae 0xdc08a81cf0486 0xbc40058187072a 0xe5401b803505de)) (q (w 0x4a005c00b030e 0x4ac25e4013824a 0x139c15a82290966 0x4c12182c3088a) (w 0x59401b800b024a 0x146c162400b830e 0x34411484f88027 0x20e2cd8550806b)))) (q (q (q (w 0xd601a836509f5 0x2c207ec0810561 0x113424983d10232 0x5ec162811b0026) (w 0xb12009c081013a 0x9bc1e54125823a 0x32c08c83f10162 0x85410b81b50926)) (q (w 0x5ec07e85570236 0xd2065c081013a 0x4a01ac0d10452 0x4742d140138196) (w 0xc7417f83208197 0xbe017833281fb 0xd208cc093018d 0x176c161411b8102))) (q (q (w 0xf4426681290bb2 0x476220843709ce 0x71a026c04d0431 0x111401241298432) (w 0xe442c0402587ca 0xe841b485908257 0x61e001808282cb 0xe920e7c279069d)) (q (w 0x4ae0ff83a30256 0xcca0e7c1cf0741 0x15402e83710052 0x42c18481cd06f6) (w 0x9fc13c81290432 0xd3c0a581ff04ca 0xc1a014c3a10746 0xe92094c2fd053e))))) (q (q (q (q (w 0x7960ff8137069a 0x9ac0f2810b0201 0xdb41c783910252 0xbbc06940298052) (w 0x2c409283cd05e2 0x4c25780290126 0xd41ca82bf0086 0xc11c80fc8027)) (q (w 0x14c41ad834704a6 0x4c4085840302ca 0xc441bf81d70256 0xafc1578013066a) (w 0xd240a284f28027 0xd601a84bc8053 0xbac1fc82ef0645 0x7b422882b3019e))) (q (q (w 0x8ac00083b5023a 0x151c04d8097044a 0x90c021814f0196 0xd41ca84bf0256) (w 0xebc25480810026 0xb841564013895a 0xeec0f4803580e2 0x137c0cb40718316)) (q (w 0x44a065c17b0422 0x158c11d40cf82ba 0x3f6087855c81a7 0x68a080c0430a2d) (w 0xc6c1d24113840a 0x44a08ec20508fa 0xebc29381d1066a 0x44c08e833c8227)))) (q (q (q (w 0x12cc1d781d10a4e 0x157c0f882b48227 0x139c26884cd013e 0x4941e683cb05de) (w 0x44c108809d0202 0xd1c2d3409f8086 0x81424083a5060e 0x4c04f84a88227)) (q (w 0xa4c2ee409f8016 0x138c1b284ea823b 0x3341f64125813a 0x742444129876a) (w 0x27c03a83af040a 0x744259401d8026 0x159c102836d034a 0x90c092412b80ea))) (q (q (w 0xbb4089414581ee 0xebc04e82110862 0x74009809f0256 0x760af81e08027) (w 0x27c04080370025 0x27e1ad82528027 0x4da089c2f70609 0x9aa095c20308ba)) (q (w 0x44c18481390b06 0x12dc089c2db075e 0xa7c18141398026 0x21e043857e82bf) (w 0x8340b2c01f0579 0x16a402e418b846e 0x155205fc0b7017e 0x5d60ff804f02ea)))))) (q (q (q (q (q (w 0x6f410c80df0b15 0x37e05480a30012 0x8ea05fc04b017d 0xce40eb41a384ee) (w 0xda41c285e0837b 0x796118826a83c3 0x17204fc09f0665 0x14b40cd405d80a6)) (q (w 0x8ec15b41e98826 0x7c626f85cc83db 0xeb20ffc2a50571 0x7b2103c41b08d2) (w 0x3dc09241ed8ac6 0x82e29285b6824b 0x73c2c1836b03d9 0x83e12180c283db))) (q (q (w 0x8b2067c0cf0399 0xebc18242138082 0x3ce07980f4843f 0x3a07ac2fd02bd) (w 0x442007c21701f6 0x446198832f0066 0x10c1d68151023d 0x8a41fa411f81a2)) (q (w 0x7dc0f785a482a3 0xc4419a832e82bf 0x8960f282b6842f 0x16ba116c3350641) (w 0x4c408581c702d2 0x8de00d850e838f 0xc0a105c17b0415 0x10a4179426f8542)))) (q (q (q (w 0xa0c120825884e3 0x96614582548483 0x66619a81990a61 0xc2213cc5390665) (w 0xddc18241ed83da 0x7b616a81ec84ff 0x603c807f0001 0xccc197816706bd)) (q (w 0xa0e02185bc82cf 0xada080c13d0201 0xbd42b8413d85b6 0x59601181648563) (w 0xa8c011801f0575 0xa4c14b82d2803f 0xbe01785508047 0x8b215ac2490a65))) (q (q (w 0xbec174422d8622 0x11ec29784588577 0x1164238840d01ee 0x71c29c85ae8583) (w 0x11b419541c78592 0xebc0f642c3881a 0xc8413d823683db 0x127a11bc0e7063e)) (q (w 0xb0e1d584a30586 0xc4410b84ed0661 0xec1da42c5866a 0x93c168403b8082) (w 0x15a403480088083 0x14c03042d18ae6 0x158c168854c85c3 0xd7a168c2a305ae))))) (q (q (q (q (w 0x2d409342d782d2 0x6940df8072816b 0x5a40e64073830a 0xcca093c10b0806) (w 0xaac00383110b36 0x76c0dd81a485d3 0x67c2e441a5830a 0x141888071098a)) (q (w 0x1b415582a706d6 0x694174833080db 0x1ae188806b00da 0x73414980a704a5) (w 0x78c00383330662 0xc440c2806b06ea 0x13140d081a680db 0x1b4039808900d2))) (q (q (w 0xdd40f381df03c6 0x1ae0c2831100d6 0x52c0d48089034d 0x42c09b80e9063e) (w 0x1b603581850622 0x61403482d70399 0x1b419883330526 0x52c0d440698622)) (q (w 0x49a036c0e9063e 0x1a403681370146 0x1a60c2831100d6 0xc4126812706bd) (w 0x43c199833100d7 0x1a40048311030a 0x42c04f840280e3 0x3ac0d381a90406)))) (q (q (q (w 0x61418880710006 0xd440fe813680e3 0x69c11a806d0352 0x240758321063e) (w 0xc441988403021e 0x1b2039c069030a 0x61418880e9034e 0xc44087827880db)) (q (w 0x226034800900e6 0xc8418f823506a1 0x1c4188808901d6 0x1774199407180da) (w 0x1c4085835b024e 0x1c603981850622 0x24075820d0011 0xc44198810f00e7))) (q (q (w 0x22044c07100d2 0x1ac199409f81d6 0x6141888073021e 0x1ae044807100d2) (w 0x1c6188806900e5 0xd42044c24f0751 0x8d40d4831f03fa 0xc4400480210922)) (q (w 0x8404f83208043 0xccc085806d026e 0x2240388069030a 0xd42010c31100d6) (w 0x9ac1548375073e 0xc7c0d382350352 0x1b400480eb0642 0x2240388069030a))))))) (q (q (q (q (q (q (w 0x1ac01082490622 0xbdc0604021866a 0x9a41af4069816e 0x4c253406b8726) (w 0xdcc15b406d894a 0x14e409a839280e3 0x6cc07f81b4813f 0x1e403f83b4814f)) (q (w 0x4ec1cd40b78772 0x6da060c1f70442 0xac2074c09d077e 0xc440cc40ff8552) (w 0xcdc07285b0824f 0x84416140e58622 0x4ee0ea8586826b 0xfe01f807f0161))) (q (q (w 0xd8c0d780c101e5 0x14a2058c1830302 0x5a41ae40f38b52 0x2ac12580c50536) (w 0x6cc05881b68297 0x13842d140b18422 0x15dc1b780408307 0x168c26a82828083)) (q (w 0x696277820e8333 0x45a0d3c25302cd 0x42208bc40d0832 0x59c2a882650006) (w 0x7441c141a98622 0xb941738432835f 0xd0417385ca839b 0x77e17685c683b7)))) (q (q (q (w 0xdd20f1c2330579 0x56a037c03500de 0x8020adc38b05ba 0x79e1c68181042a) (w 0x144209ec2a50279 0xaca08bc3c7022e 0x1c2e040bd817a 0xc7c118835083fb)) (q (w 0x80e19a8311045a 0x8361ac83fd0335 0x8e418f80eb0b21 0x94c132850d06a2) (w 0xcc41978131021a 0x312075c3110222 0xb5c2e0816b0062 0x392086c2930a72))) (q (q (w 0xc440c540e5866a 0xc442908009066a 0x48e091817e8223 0x48a0b5c3510b21) (w 0x41c2d58159038e 0x56619a831103a6 0x15820bfc1bf0045 0x224248818d0556)) (q (w 0x69a0c5c3350622 0x52407682650006 0xc4424d822d0a1a 0xe1c106418d866a) (w 0x12b425b83a703ea 0x524076801f0982 0x126c19f822d0192 0xb8c135401f8042))))) (q (q (q (q (w 0x7c124849b068e 0xb640bf847e803f 0x7c199832f02ce 0x9aa00fc3350622) (w 0xebc1c940c9846a 0x9ec1ba85910266 0x32400482390556 0x11fc0dc851d03ca)) (q (w 0x7c01080890ade 0xcbc1248331015a 0x22616c8311066a 0x62c09885390789) (w 0xcd4188831f0b22 0x4c429c40c98042 0x9ec1d7816b02ce 0xb642b780230192))) (q (q (w 0xc4400f80ad0112 0x7e2598021066a 0x4441ba8035018d 0x6e40dd82970532) (w 0x49c1af806b0ab2 0x8e09881330a72 0x11fc18883af02d6 0x9ec2b78021066a)) (q (w 0xd40118590806b 0x11fc2b78311075e 0xd62011c021066a 0x474298403586c6) (w 0x8e23f8023037e 0x422044c0210319 0xdd408882ad000a 0x9a40b581330726)))) (q (q (q (w 0x43c0dc825304ca 0x2240118331065e 0xc442b7847f075e 0x312011c021066a) (w 0xdd4044c1c30382 0x1409982ad0726 0xa54148823902d6 0x17040c6826504d2)) (q (w 0x43c197802105b6 0x8c18883350662 0xab40448560818b 0x424099800500d6) (w 0x9a414b829902d6 0xccc0b3810b04ca 0xb6c01083350622 0x164413d816a800b))) (q (q (w 0x63400285390262 0x31401083350622 0x16259801f0046 0x7c00281390975) (w 0x48a002c4b302b2 0x72c1b8842d0592 0x167c08381d3038a 0x11c004401f8672)) (q (w 0x163405480a301be 0xce400f81d306e2 0x5a429c842d0043 0xcc200fc339003e) (w 0xce4083801f0042 0xdbc017401f8966 0x92417c82b505a6 0x8e0fb83f08043)))))) (q (q (q (q (q (w 0x12d2017c035032d 0xd603684b90236 0x12ec08d81ed096d 0x11e25684bd0272) (w 0x12a425e811b0959 0xc640a6406b896e 0xa1c066821d02b6 0x13641d98467092e)) (q (w 0xfe41ff83c7099a 0x9408f812880db 0xaf4111841307ca 0x66c03a807d00ee) (w 0xabc068806d02fa 0x10c15184bb03ea 0x3441fd81e8804b 0xb6c192802480db))) (q (q (w 0x1940298048804b 0x8ec13b827d00c2 0x5b416d82b70ac6 0x12f406883e50b86) (w 0x130403580250952 0x12f425684a9008e 0x1ac16d81f500da 0x12f425680470982)) (q (w 0x3f400440258952 0x148c0fd81470872 0x1401281d1030a 0xa72002c4b3003e) (w 0x8fc245843504da 0x1254061825f007a 0x10f427e842308ce 0x961d7837c803f)))) (q (q (q (w 0x39201ec1e304d5 0x11e19c8311046e 0x4b40b781f10689 0xa241f5847908ee) (w 0x11541d582dd04ea 0x125c251821d0736 0x7d40bd8387022e 0x186295822c8093)) (q (w 0x103401fc03f0161 0x113420a848d0796 0x19604e855f0aca 0x1ae15c837301dd) (w 0x1f615e81a10459 0x4c415c81a10405 0xcc0f28127054a 0x15241888073049a))) (q (q (w 0xcd4012847f00fa 0x15d4147830280fb 0x1cc03e8167042e 0x1ce2a48311066a) (w 0xcc198816100bd 0xddc1428167005a 0x99413b827d0612 0xae415e836f0476)) (q (w 0x12b40018073011e 0xa3c13f832e8067 0xc0a02fc28b051a 0x17c25d800503be) (w 0xa9415181e304d6 0x24230809106de 0xce25685490066 0x118404881650a75))))) (q (q (q (q (w 0x17c047806a80bf 0x12b409d80730066 0xee400f851e8067 0x133c11f8245076a) (w 0x8a400fc07f00f2 0x4c26084bd0202 0x12dc0218005066a 0x150c135406b8066)) (q (w 0x159c1d2836b056a 0x1ce1d782e3040a 0x10341e8848f007d 0x974212841f0832) (w 0x14d42c4823d0126 0x1304079804305ea 0x12f4002822900e6 0x1ac19a84b70976))) (q (q (w 0x4ec25484ad0066 0x61c084403f895a 0x12da035c31101d6 0x5e408040738066) (w 0x9140d484bd03b6 0x171c1778065047a 0x12a400281ad0142 0x130425683870276)) (q (w 0x1cc019803f004a 0x12c05d40258976 0x177c13780338a26 0x140d6802105f6) (w 0x24032c0030276 0xfc01285a10156 0x19415d4073895a 0x140d680210082)))) (q (q (q (w 0x12b401f80730276 0xa241384021804a 0xcd41888060804b 0x158404f81a8807f) (w 0x99c156803f033a 0x754041800700d6 0x140d683350622 0xd1c0cf83a4800f)) (q (w 0xd6c06e40418a2a 0x8b40cf812b0746 0x1c2c980410472 0x140d680830006) (w 0xb140ea83350622 0xe256802106f2 0x11c0d4810d01d5 0xc2ad83af0602))) (q (q (w 0x842568005035a 0xe01082d9066a 0x402003c2d90041 0x7e1148043003e) (w 0x8fc29b80b70a3d 0xd9406b4041848a 0xf741f0801f014e 0x274192807f0002)) (q (w 0x110420682450452 0x14020843d08ce 0x40400584a88003 0x15b2000c0050002) (w 0xe1c2e382f108f2 0x12a40ea8063029e 0x1d42568005064a 0x12842ea85370186))))))))) (q (q (q (q (q (q (q (w 0xef427381890846 0x416384450892 0x12ec0028229013a 0x130400984ba8003) (w 0x1c00184bd0002 0x601082db096e 0x14640da82090231 0x5d41a7400382f6)) (q (w 0x12740f083a3039e 0x12d411480350b8a 0x3c410881390972 0xb6c01a83390a0a) (w 0x409c817b075e 0x174c25a4007800a 0x409c84b905b6 0x63a003c007080e))) (q (q (w 0x15840b381dd03fa 0x9ac1c782df0746 0x140d682c5052e 0x1c1d783350622) (w 0x31a005c0010322 0xc42dd802d05ae 0xe3c03781670b82 0xc4400281ad04d6)) (q (w 0x40c88007066a 0x16e4001401f8016 0xa010c2950526 0x14c419780f10532) (w 0x132c1fc84d10042 0x6b403783a303d6 0x12d419a8311000a 0xe00081910272)))) (q (q (q (w 0xd6c198810303ad 0x7c0018391026e 0x156c00281ad0016 0xcd418883af0052) (w 0xe0008191000e 0x115c108849d03c1 0x126c1d081210446 0xc1a3803f0b22)) (q (w 0xcd418880050052 0x64409c84b50102 0x1c1d7855b0002 0x10aa001c2d905b6) (w 0xe02003c3b5044e 0x140d6837d037a 0xebc00180010322 0x5ec06a84f88007))) (q (q (w 0xe1c204857a8017 0x8617d82d0803f 0x95c005809906c1 0x8a42bd845b02a6) (w 0x12426884d9092e 0x32c1fc83c7097a 0xe1c19280810996 0x1425b821103ea)) (q (w 0x8400080030982 0x15dc2d080088017 0xa619a82d90622 0xe6c078857d092d) (w 0xc7c00d833f016a 0xa4073822d007e 0xc002817b03ea 0xcd41c383110002))))) (q (q (q (q (w 0x2c16c847f03ae 0x64400281ad0982 0x2e25d80030002 0xe6a001c0030981) (w 0x87200dc1f9032a 0x123c23c835904ea 0x101c17782f102aa 0x153c2c285c7003e)) (q (w 0xc941c3809d03ea 0x2c00180050002 0xe0ea84ac8003 0x1615580a5059d) (w 0x12b2005c08f0959 0x74425640298932 0xc60d584ac805b 0x12b201ac08b0959))) (q (q (w 0x38c256403f810a 0x11e0c284ac8083 0x12b2024c4050959 0x7ec256406182ee) (w 0x5e00b84ac80c7 0x12b2032c1630959 0x6bc256406b8bbe 0x17e02f84ac80df)) (q (w 0xe1c1d580250991 0xb541518224804b 0x8e0f7802280e7 0xbe1fd848f005d) (w 0x14040d8836508bd 0x4e00984c080eb 0xe741ac82750689 0x3dc09a407983ea)))) (q (q (q (w 0x1fe152826a80fb 0xb6429a80ff04a9 0xec2041c00104d2 0x117a042c0950132) (w 0x12ac25440898a96 0x5c05f80b88117 0xa8401940178096 0x15401a8015053e)) (q (w 0x28c054815d0012 0xce023821b038a 0x18c0048035002d 0x5e01980a30152) (w 0x4140a0804d00b5 0xd400480270056 0x1940318049007e 0x11c01480610392))) (q (q (w 0x9841794017802e 0x5e0168016804f 0x4a015c08d0079 0xd5c007403384e6) (w 0xbe0fa802e801f 0x64a01ac0590295 0xc341a18151072e 0x108c2c784a9006e)) (q (w 0x7cc0c1844908de 0x4c2d1844508ca 0x74c25440378452 0xfe02284a8807b) (w 0x12a2020c0410951 0xc2544045820a 0x12608a833c8007 0x173a025c35509b5)))))) (q (q (q (q (q (w 0x1360b884f50286 0x26c12383e708a5 0x3641ed847480ab 0x604100405980f2) (w 0xf5409780b30712 0x36a02dc17307e6 0x3404280af07b2 0xfc0228010801b)) (q (w 0xb4c02282588023 0xf405685030606 0x1661158058807f 0xb6418180830b51) (w 0x401f406385f6 0x1ca01fc2d905f6 0x722032c2f505f2 0xf40454045808a))) (q (q (w 0x19603282d0807b 0x146028834b0501 0x123c03b801b00b5 0x101c105815507f6) (w 0x1614108854f003e 0xe1c0fa817b013a 0x66c09f80588037 0x123c01784570ba6)) (q (w 0x130200fc1f507f6 0x12ec00984b70226 0xbbc00d402f80c6 0x34c09e401b8b8e) (w 0xc0c13785a900fe 0x2a4008405985b6 0x16417b802b0012 0x12cc01e80f504a2)))) (q (q (q (w 0x416d80870036 0x4601780630976 0xb8402e8219019d 0x794027807100a2) (w 0x14c034826b0b52 0x51425980a901ea 0x2200dc4bd097e 0x6e25e801b0876)) (q (w 0x13dc2eb804b000d 0x11ac07c820f0426 0x1b4103841f088a 0xb6c04380430036) (w 0x440fa8001097e 0x425f802f0032 0x96a003c0630976 0x26c21581570076))) (q (q (w 0x13dc2d18287039a 0x7c20f8445093a 0xb9417383870032 0x7d425d8081076e) (w 0x1c25b8001097e 0x130a008c02f00c6 0x55c17885ad0896 0x2040cc81a5012e)) (q (w 0xedc172801100aa 0x20400084bf070e 0x12ec00384b703ea 0x5c003c02f00c6) (w 0x1c001808a8023 0x6e2d48302802f 0x12ea00fc4d100e9 0x7fc00d402b80ca))))) (q (q (q (q (w 0x1c2e382ed0016 0x44259802b05b6 0xae00380308037 0x11a005c0070015) (w 0x1c014402f800e 0xc600380608053 0xb201dc00700dd 0x1c02f402d800e)) (q (w 0x10e003806a807b 0x102001c0070005 0x1c0064041800e 0x3607b801e800f) (w 0x6dc0c080070179 0x13411040078362 0x942518419081a 0xd541f582630046))) (q (q (w 0xb9410880f706ae 0x304003401f85ce 0x105424683e3086e 0xf2426b800c800f) (w 0x3dc0db8093000e 0x1f41aa83570422 0xf4c2394007870e 0x9a006c34500ce)) (q (w 0xe641f780e1084e 0x340ec40238182 0x6040f780390366 0x120c0118454801b) (w 0x103424784150946 0x1692011c40709a2 0x103401980c1001a 0x111c07d8415091a)))) (q (q (q (w 0x3a42b2844d088a 0xe1c10882430b46 0x362e382ef013a 0x8a00bc2d9002d) (w 0x1c2d68357003e 0x87c260838700fa 0xc9400b82fb05b2 0xafc00d84b70626)) (q (w 0x425f40078422 0xc4c0064007800e 0x12dc0098001097e 0x12cc00384bb0036) (w 0xf5c0338578800f 0x98c0c081ef03ce 0x44003400d89e2 0x24020802a800f))) (q (q (w 0x90400640178086 0x123c210846d04ae 0x128c24e849f081a 0xc3417282e7004a) (w 0xe1c00782110452 0x8f404481b6801b 0x3dc16782cd0126 0x3c403d84c88037)) (q (w 0x24c01481c90412 0x1364280802d005e 0x8e00384bc803f 0x5a008c0110965) (w 0x9ac2ce803503d6 0x20c00685a904de 0x8c001803f0966 0x12dc0028001097e))))))) (q (q (q (q (w 0x87c26083870042 0x3625d82fb05b2 0xa6c00a82cb0039 0x9ac01a80570012) (w 0xd4c15485a904de 0x12cc10882c10036 0x8c00084bf061a 0x12ec17d82d9000a)) (q (w 0x12401d4005801a 0xb64000800d000a 0x121a002c0070976 0x13642b281b7064e) (w 0xfdc0b9400989a2 0x8bc0af83eb0442 0x123421b846304ae 0xc340078009082a))) (q (q (w 0xe1c108809d0046 0x142e382ef05e2 0x3602280428013 0xdc107801f0839) (w 0x8a40028013061a 0x51425f400f8046 0x10c200ac0050002 0xf40d1830305da)) (q (w 0x54001800b057a 0xb6c002809d0422 0x492001c011000e 0x12fc15f80090032) (w 0xc25b80130002 0x340184007800a 0x8c00780370126 0xb40178001097e)))) (w 0xc25b80070966 0xa 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2678354 : (runProg 5 (evenMask 217) (s2678354,get4 s2678354 0) p2678354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h16 h28 h32 h36 h41 h44 h52 h56 h58 h59 h64 h79 h100 h110 h112 h120 h122 h123 h127 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u72 := (R (R (R Z3914 u8 8) u56 56) u120 120)
  have u78 := (R (R (R Z3957 u14 14) u56 56) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u124 := (R (R (R Z4162 u56 56) u60 60) u120 120)
  have u63 := (R (R (R Z4164 u56 56) u120 120) u127 127)
  have good : Claims4 f s2678354 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u78 Z1543 78),Z3569,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u12 Z475 12),(R Z1957 u110 110),Z3833,(R u12 Z475 12)⟩,⟨Z967,(R u112 Z2467 112),Z967,Z967⟩,⟨(R u57 Z1248 57),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z70 65),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3654,(R u65 Z70 65)⟩,⟨Z532,(R u112 (R u72 Z2052 72) 112),Z3885,Z532⟩,⟨Z1017,(R Z2591 u122 122),Z1017,Z1017⟩,⟨Z1328,(R (R Z3205 u110 110) u122 122),Z1328,Z1328⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u36 Z1771 36),Z3715,(R u36 (R u12 Z156 12) 36)⟩,⟨(R (R u79 Z772 79) u80 80),Z2188,(R (R Z4163 u56 56) u120 120),(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 Z1103 85),Z2770,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1378,Z3333,Z1378,Z1378⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),(R u37 Z1875 37),Z3774,(R (R u72 Z403 72) u80 80)⟩,⟨Z922,(R u101 Z2320 101),Z922,Z922⟩,⟨(R u85 Z1159 85),(R u57 Z2923 57),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u85 Z1487 85),Z3505,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1553,Z3575,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z495,(R u37 Z1972 37),Z3866,Z495⟩,⟨Z972,(R u112 (R (R Z2487 u80 80) u110 110) 112),Z972,Z972⟩,⟨(R u121 Z1271 121),(R u57 Z3112 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z118 65),(R u36 Z1726 36),Z3663,(R u65 Z118 65)⟩,⟨(R u79 Z555 79),(R u121 Z2102 121),(R (R Z4030 u56 56) u120 120),(R u79 Z555 79)⟩,⟨Z1039,(R (R Z2615 u52 52) u59 59),Z1039,Z1039⟩,⟨(R Z1339 u122 122),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1808,Z3721,(R (R Z191 u76 76) u100 100)⟩,⟨Z883,Z2205,Z883,Z883⟩,⟨(R u85 Z1109 85),Z2797,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R Z1391 u123 123),Z3341,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1895 101),Z3784,(R u65 Z434 65)⟩,⟨Z927,(R (R Z2351 u14 14) u48 48),Z927,Z927⟩,⟨(R u85 Z1170 85),(R u121 Z2939 121),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1496,Z3517,Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 (R u32 Z1560 32) 63),Z3593,(R u1 Z43 1)⟩,⟨Z505,(R u101 Z1995 101),Z3875,Z505⟩,⟨(R Z983 u81 81),(R u121 Z2516 121),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1288,(R u121 Z3138 121),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z129 65),Z1755,Z3670,(R u65 Z129 65)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R Z2138 u41 41) u44 44) u58 58),Z4058,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u85 Z1060 85),(R Z2642 u123 123),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R (R Z1363 u28 28) u59 59),Z3317,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z1812 u97 97) u100 100),Z3745,(R u78 Z293 78)⟩,⟨Z898,(R Z2220 u123 123),Z898,Z898⟩,⟨(R u21 Z1130 21),(R (R Z2803 u117 117) u120 120),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨(R u124 Z1424 124),Z3439,(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩,⟨⟨(R u65 Z450 65),(R u37 Z1910 37),Z3792,(R u65 Z450 65)⟩,⟨Z936,(R u63 Z2399 63),Z936,Z936⟩,⟨(R u32 Z1193 32),(R u121 Z2943 121),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1507,Z3525,Z1507,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u79 Z1591 79),Z3619,(R u65 Z64 65)⟩,⟨(R u12 Z520 12),(R u101 Z2000 101),Z3880,(R u12 Z520 12)⟩,⟨Z992,(R (R Z2567 u52 52) u58 58),Z992,Z992⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z3179 u58 58) u64 64),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1760 u97 97) u100 100),Z3708,(R u12 Z149 12)⟩,⟨(R (R u78 Z718 78) u80 80),(R (R Z2166 u110 110) u122 122),Z4125,(R (R u78 Z718 78) u80 80)⟩,⟨(R u21 Z1077 21),(R u124 Z2682 124),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨Z1369,Z3325,Z1369,Z1369⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R u36 Z1839 36) u44 44) u52 52),Z3756,(R u79 Z344 79)⟩,⟨(R Z906 u17 17),(R u124 (R u112 Z2255 112) 124),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u21 Z1142 21),(R (R Z2829 u53 53) u56 56),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨Z1470,Z3488,Z1470,Z1470⟩⟩,⟨⟨(R u12 Z463 12),(R u101 Z1934 101),Z3820,(R u12 Z463 12)⟩,⟨Z946,(R u112 Z2413 112),Z946,Z946⟩,⟨Z1235,(R u124 Z3097 124),Z1235,Z1235⟩,⟨Z1518,Z3563,Z1518,Z1518⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1544,Z3570,(R u65 Z19 65)⟩,⟨Z479,(R u37 Z1959 37),Z3835,Z479⟩,⟨Z969,(R u112 (R (R Z2483 u80 80) u110 110) 112),Z969,Z969⟩,⟨(R u57 Z1251 57),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z71 65),Z1712,Z3656,(R u65 Z71 65)⟩,⟨(R u79 Z550 79),(R u121 Z2093 121),Z3886,(R u79 Z550 79)⟩,⟨Z1021,(R Z2593 u122 122),Z1021,Z1021⟩,⟨(R Z1336 u122 122),(R (R Z3207 u110 110) u122 122),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u36 Z1773 36),Z3716,(R u36 (R u12 Z161 12) 36)⟩,⟨(R (R u79 Z773 79) u80 80),(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R u79 Z773 79) u80 80),(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1106 85),Z2771,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1381,Z3335,Z1381,Z1381⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3775,(R (R u72 Z404 72) u80 80)⟩,⟨Z923,(R Z2325 u110 110),Z923,Z923⟩,⟨(R u85 Z1166 85),(R u57 Z2925 57),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u85 Z1488 85),Z3508,(R u85 Z1488 85),(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1554 32),Z3578,Z35⟩,⟨(R u78 Z502 78),(R u101 Z1985 101),Z3868,(R u78 Z502 78)⟩,⟨Z980,Z2488,Z980,Z980⟩,⟨(R u121 Z1274 121),(R u63 (R u57 Z3117 57) 63),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z126 65),(R u36 Z1727 36),Z3665,(R u65 Z126 65)⟩,⟨(R u79 Z556 79),(R u121 Z2106 121),Z4034,(R u79 Z556 79)⟩,⟨Z1041,(R (R Z2616 u52 52) u59 59),Z1041,Z1041⟩,⟨(R Z1340 u122 122),(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z1809,Z3722,(R u78 (R u72 Z284 72) 78)⟩,⟨Z894,Z2211,Z894,Z894⟩,⟨(R u85 Z1111 85),Z2798,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R Z1392 u123 123),Z3432,(R Z1392 u123 123),(R Z1392 u123 123)⟩⟩,⟨⟨(R u65 Z441 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3786,(R u65 Z441 65)⟩,⟨Z929,(R (R Z2353 u14 14) u48 48),Z929,Z929⟩,⟨(R u85 Z1171 85),(R u121 Z2940 121),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1500,Z3519,Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 (R u32 Z1562 32) 63),Z3613,(R u1 Z45 1)⟩,⟨Z512,(R u101 Z1996 101),Z3876,Z512⟩,⟨(R Z985 u81 81),Z2541,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1296,(R (R Z3155 u117 117) u127 127),Z1296,Z1296⟩⟩,⟨⟨(R u65 Z130 65),Z1756,Z3689,(R u65 Z130 65)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z4061 u56 56) u120 120),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1062 85),(R Z2644 u123 123),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R Z1364 u28 28) u59 59),Z3318,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),(R (R Z1813 u97 97) u100 100),Z3746,(R u79 (R u72 Z331 72) 79)⟩,⟨Z901,(R Z2221 u123 123),Z901,Z901⟩,⟨(R u21 Z1131 21),Z2806,(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u124 Z1429 124),Z3441,(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨Z455,(R u37 Z1911 37),Z3810,Z455⟩,⟨Z941,(R (R Z2404 u15 15) u48 48),Z941,Z941⟩,⟨(R (R Z1205 u8 8) u56 56),(R u121 Z2944 121),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u32 Z1511 32),Z3546,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u79 Z1596 79),Z3620,(R u65 Z65 65)⟩,⟨(R u12 Z521 12),Z2009,Z3881,(R u12 Z521 12)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2580,(R (R Z1013 u28 28) u52 52),(R (R Z1013 u28 28) u52 52)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z3180 u58 58) u64 64),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z1761 u97 97) u100 100),Z3710,(R u36 (R u12 Z150 12) 36)⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R Z2167 u122 122),(R (R Z4129 u56 56) u120 120),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R u21 Z1080 21),(R u124 Z2688 124),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨Z1372,Z3327,Z1372,Z1372⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),(R (R u36 Z1840 36) u44 44),Z3763,(R (R u72 Z400 72) u80 80)⟩,⟨(R Z908 u17 17),(R u124 (R u112 Z2261 112) 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u21 Z1144 21),Z2851,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u85 Z1475 85),Z3491,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨Z469,(R u101 Z1937 101),Z3823,Z469⟩,⟨Z954,(R u112 (R u79 Z2415 79) 112),Z954,Z954⟩,⟨(R u57 Z1239 57),(R u124 Z3098 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u78 Z1532 78),Z3564,(R u78 Z1532 78),(R u78 Z1532 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u78 Z1545 78),Z3572,(R u65 Z21 65)⟩,⟨(R u78 Z491 78),(R u37 Z1961 37),Z3854,(R u78 Z491 78)⟩,⟨Z970,(R u112 (R (R Z2484 u80 80) u110 110) 112),Z970,Z970⟩,⟨(R u121 Z1265 121),Z3105,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z104 1),(R u36 Z1723 36),Z3660,(R u1 Z104 1)⟩,⟨(R u79 Z551 79),(R u121 Z2096 121),Z4023,(R u79 Z551 79)⟩,⟨Z1037,Z2594,Z1037,Z1037⟩,⟨(R Z1337 u122 122),(R (R Z3210 u110 110) u122 122),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R u72 Z173 72),(R u36 Z1774 36),Z3718,(R u72 Z173 72)⟩,⟨(R (R u79 Z775 79) u80 80),(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R u79 Z775 79) u80 80),(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1107 85),(R (R Z2776 u53 53) u56 56),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R Z1389 u123 123),Z3337,(R Z1389 u123 123),(R Z1389 u123 123)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R u101 Z1889 101),Z3776,(R (R u72 Z405 72) u80 80)⟩,⟨Z924,Z2335,Z924,Z924⟩,⟨(R u85 Z1167 85),(R u57 Z2927 57),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u85 Z1490 85),Z3509,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 (R u32 Z1557 32) 63),Z3579,(R u1 Z37 1)⟩,⟨(R u78 Z503 78),(R u101 Z1986 101),Z3873,(R u78 Z503 78)⟩,⟨Z981,(R u57 Z2490 57),Z981,Z981⟩,⟨(R u121 Z1277 121),(R u63 (R u57 Z3118 57) 63),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z127 65),(R u36 Z1728 36),Z3666,(R u65 Z127 65)⟩,⟨(R u79 Z557 79),(R Z2112 u97 97),(R (R Z4046 u56 56) u120 120),(R u79 Z557 79)⟩,⟨(R u21 Z1044 21),(R (R Z2618 u52 52) u59 59),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1341,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z1341,Z1341⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z1810,Z3724,(R u78 (R u72 Z287 72) 78)⟩,⟨Z896,(R Z2217 u123 123),Z896,Z896⟩,⟨(R u85 Z1112 85),Z2799,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R Z1393 u123 123),Z3433,(R Z1393 u123 123),(R Z1393 u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R u37 Z1906 37),Z3787,(R u65 Z447 65)⟩,⟨(R Z930 u81 81),Z2382,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1182,(R u121 Z2941 121),Z1182,Z1182⟩,⟨(R u32 Z1501 32),Z3521,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z1566 63),Z3614,(R u65 Z62 65)⟩,⟨(R u12 Z515 12),(R u101 Z1997 101),Z3878,(R u12 Z515 12)⟩,⟨Z989,(R (R Z2562 u52 52) u58 58),Z989,Z989⟩,⟨(R (R Z1310 u28 28) u58 58),Z3158,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z139,Z1757,Z3696,Z139⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R Z2141 u41 41) u44 44) u58 58),Z4114,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1066 85),(R u124 Z2675 124),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R Z1365 u28 28) u59 59),Z3321,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),(R (R Z1814 u97 97) u100 100),Z3752,(R u79 (R u72 Z334 72) 79)⟩,⟨Z903,(R u112 Z2250 112),Z903,Z903⟩,⟨(R u21 Z1133 21),(R u63 Z2823 63),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨(R u124 Z1435 124),Z3443,(R u124 Z1435 124),(R u124 Z1435 124)⟩⟩,⟨⟨Z459,(R u37 Z1913 37),Z3813,Z459⟩,⟨Z944,(R u112 Z2409 112),Z944,Z944⟩,⟨(R u72 Z1214 72),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u72 Z1214 72),(R u72 Z1214 72)⟩,⟨(R u32 Z1513 32),Z3547,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1601 u96 96) u127 127),Z3652,(R u65 Z67 65)⟩,⟨(R u12 Z522 12),(R (R (R Z2035 u8 8) u48 48) u56 56),Z3882,(R u12 Z522 12)⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2588 u122 122),(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨Z1316,(R (R Z3181 u58 58) u64 64),Z1316,Z1316⟩⟩,⟨⟨(R u36 Z151 36),Z1765,Z3712,(R u36 Z151 36)⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R (R Z2169 u110 110) u122 122),(R (R Z4144 u56 56) u120 120),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨(R u21 Z1081 21),(R (R Z2696 u100 100) u120 120),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨Z1373,Z3328,Z1373,Z1373⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3769,(R (R u72 Z401 72) u80 80)⟩,⟨Z920,(R u37 Z2278 37),Z920,Z920⟩,⟨(R u85 Z1156 85),(R (R (R Z2854 u117 117) u120 120) u127 127),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u85 Z1478 85),Z3495,(R u85 Z1478 85),(R u85 Z1478 85)⟩⟩,⟨⟨(R u12 Z473 12),(R u101 Z1938 101),Z3825,(R u12 Z473 12)⟩,⟨(R Z957 u17 17),(R u112 (R u79 Z2417 79) 112),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u57 Z1242 57),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1533,Z3566,Z1533,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u78 Z1546 78),Z3574,(R u65 Z25 65)⟩,⟨(R u78 Z492 78),(R u37 Z1970 37),Z3861,(R u78 Z492 78)⟩,⟨Z971,(R u112 (R (R Z2485 u80 80) u110 110) 112),Z971,Z971⟩,⟨(R u121 Z1268 121),(R u63 (R u57 Z3106 57) 63),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z117 65),(R u36 Z1724 36),Z3661,(R u65 Z117 65)⟩,⟨Z554,(R u121 Z2100 121),Z4024,Z554⟩,⟨Z1038,Z2613,Z1038,Z1038⟩,⟨(R Z1338 u122 122),(R u63 Z3227 63),(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R u72 Z179 72),Z1785,Z3719,(R u72 Z179 72)⟩,⟨(R u79 Z776 79),(R (R (R Z2194 u41 41) u44 44) u59 59),(R u79 Z776 79),(R u79 Z776 79)⟩,⟨(R u85 Z1108 85),Z2796,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R Z1390 u123 123),Z3339,(R Z1390 u123 123),(R Z1390 u123 123)⟩⟩,⟨⟨(R u1 Z417 1),(R u101 Z1891 101),Z3780,(R u1 Z417 1)⟩,⟨Z925,Z2346,Z925,Z925⟩,⟨(R u85 Z1168 85),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u85 Z1493 85),Z3512,(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1558 32),Z3591,(R u1 Z38 1)⟩,⟨(R u78 Z504 78),(R u101 Z1987 101),Z3874,(R u78 Z504 78)⟩,⟨Z982,(R (R (R Z2511 u17 17) u33 33) u53 53),Z982,Z982⟩,⟨(R Z1282 u81 81),(R u121 Z3137 121),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1729,Z3668,(R u65 Z128 65)⟩,⟨(R u12 Z567 12),Z2117,Z4057,(R u12 Z567 12)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2641 u123 123),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1352,(R u124 (R u112 Z3302 112) 124),Z1352,Z1352⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z1811,Z3742,(R u78 (R u72 Z288 72) 78)⟩,⟨Z897,(R Z2219 u123 123),Z897,Z897⟩,⟨Z1129,(R (R Z2802 u117 117) u120 120),Z1129,Z1129⟩,⟨Z1422,Z3437,Z1422,Z1422⟩⟩,⟨⟨(R u65 Z449 65),(R u37 Z1907 37),Z3789,(R u65 Z449 65)⟩,⟨(R Z932 u81 81),(R u63 Z2394 63),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u32 Z1187 32),(R u121 Z2942 121),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u32 Z1504 32),Z3524,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z1571 63),Z3615,(R u65 Z63 65)⟩,⟨(R u12 Z516 12),(R u101 Z1998 101),Z3879,(R u12 Z516 12)⟩,⟨Z990,(R (R Z2565 u52 52) u58 58),Z990,Z990⟩,⟨(R (R Z1311 u28 28) u58 58),Z3166,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z141,Z1758,Z3707,Z141⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z2164 u110 110) u122 122),(R (R Z4120 u56 56) u120 120),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2677,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1366 u28 28) u59 59),Z3322,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),(R u36 Z1822 36),Z3755,(R u79 (R u72 Z335 72) 79)⟩,⟨(R Z904 u17 17),(R u124 Z2252 124),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u21 Z1140 21),(R u63 Z2824 63),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R (R Z1441 u76 76) u96 96),Z3449,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u12 Z462 12),(R u101 Z1932 101),Z3816,(R u12 Z462 12)⟩,⟨Z945,(R u112 (R u79 Z2412 79) 112),Z945,Z945⟩,⟨(R (R Z1230 u96 96) u120 120),(R u124 Z3096 124),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u32 Z1515 32),Z3550,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u32 (R u16 Z1609 16) 32),Z3653,(R u65 Z69 65)⟩,⟨Z528,(R u112 (R u72 Z2046 72) 112),Z3883,Z528⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2589 u122 122),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1325,Z3193,Z1325,Z1325⟩⟩,⟨⟨(R u12 Z155 12),(R u36 Z1770 36),Z3713,(R u12 Z155 12)⟩,⟨(R u79 Z761 79),Z2170,(R (R Z4150 u56 56) u120 120),(R u79 Z761 79)⟩,⟨(R u21 Z1083 21),Z2753,(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨Z1375,Z3331,Z1375,Z1375⟩⟩,⟨⟨(R u72 Z402 72),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3773,(R u72 Z402 72)⟩,⟨Z921,(R u101 Z2313 101),Z921,Z921⟩,⟨(R u85 Z1157 85),(R (R (R Z2856 u117 117) u120 120) u127 127),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u85 Z1482 85),Z3501,(R u85 Z1482 85),(R u85 Z1482 85)⟩⟩,⟨⟨(R u12 Z474 12),(R u101 Z1941 101),Z3830,(R u12 Z474 12)⟩,⟨(R Z959 u17 17),(R u79 Z2421 79),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u57 Z1245 57),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u78 Z1536 78),Z3568,(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2678354 ok2678354)
