import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s2715843 : Store4 := (node (node (node (node (node (lf 57349) (lf 828761849185206420) (lf 55531914428452) (lf 3211615)) (node (lf 1543675923) (lf 17181425848) (lf 13503584176538181550126) (lf 1543675923)) (node (lf 29139809902597) (lf 14027448519) (lf 8523833403) (lf 29139809902597)) (node (lf 7315365933) (lf 9224371956933029675162) (lf 3227927) (lf 7315365933))) (node (node (lf 11074183301) (lf 9076653869361651925142) (lf 60480052314150) (lf 3260783)) (node (lf 3691175955) (lf 6912794631) (lf 62129722499121) (lf 3691175955)) (node (lf 1026915284316102788) (lf 6510223437) (lf 1153060609606910172) (lf 1026915284316102788)) (node (lf 11879702695) (lf 53332690001999) (lf 3162407) (lf 11879702695))) (node (node (lf 1122313) (lf 1126004372998078618) (lf 68727060930661) (lf 1474612)) (node (lf 1543675913) (lf 647245) (lf 811059) (lf 1543675913)) (node (lf 127005875364007) (lf 6107619411) (lf 9445881518900173848766) (lf 127005875364007)) (node (lf 11879702697) (lf 140202699612375) (lf 3326257) (lf 11879702697))) (node (node (lf 1207006484530044932) (lf 17114325175) (lf 139104127590605) (lf 131955757547606)) (node (lf 14765211788) (lf 14027432077) (lf 1859763) (lf 14765211788)) (node (lf 128105521160329) (lf 9076798002144061472918) (lf 3227907) (lf 128105521160329)) (node (lf 3691405331) (lf 1013431976714764496) (lf 3211591) (lf 3691405331)))) (node (node (node (lf 9798992004) (lf 1098979476296204436) (lf 8707908163813707907236) (lf 3162467)) (node (lf 5570224147) (lf 1613893) (lf 140203907735759) (lf 5570224147)) (node (lf 55528894275589) (lf 14966972615) (lf 16980598971) (lf 55528894275589)) (node (lf 15906218149) (lf 1567305453124927564) (lf 3195163) (lf 15906218149))) (node (node (lf 4764803079) (lf 12416639157) (lf 8781695141208057757862) (lf 3252619)) (node (lf 5838921751) (lf 127008023109831) (lf 62129789599792) (lf 5838921751)) (node (lf 56628003282983) (lf 7584096337) (lf 69827243663455) (lf 56628003282983)) (node (lf 16040452263) (lf 69825364418639) (lf 3326247) (lf 16040452263))) (node (node (lf 2751537159) (lf 1423205656064114732) (lf 68727060930605) (lf 131953610063926)) (node (lf 1476558856) (lf 1695949) (lf 2056437) (lf 1476558856)) (node (lf 1384489) (lf 14698602707) (lf 17249067261) (lf 1384489)) (node (lf 11879686289) (lf 14967038159) (lf 3277117) (lf 11879686289))) (node (node (lf 1216014783430647814) (lf 12819325111) (lf 1135037413527748780) (lf 139653010145376)) (node (lf 12819062927) (lf 15906611405) (lf 16443547829) (lf 12819062927)) (node (lf 483373) (lf 1794139) (lf 3318163) (lf 483373)) (node (lf 12148170899) (lf 1153045214430691536) (lf 3162443) (lf 12148170899)))) (node (node (node (lf 4630585349) (lf 30239992635415) (lf 1892455) (lf 3342691)) (node (lf 1220629) (lf 1459221259950268420) (lf 131407143362735) (lf 1220629)) (node (lf 125905692598437) (lf 14966972559) (lf 68727732019293) (lf 125905692598437)) (node (lf 4228259887) (lf 16980353243) (lf 3211553) (lf 4228259887))) (node (node (lf 4765048839) (lf 101717040857256) (lf 132506789404901) (lf 1179664)) (node (lf 12282159251) (lf 117661570228358) (lf 8892402629997261095088) (lf 12282159251)) (node (lf 56628540203047) (lf 123709085573265) (lf 69827176546398) (lf 56628540203047)) (node (lf 1450033) (lf 140202833862875) (lf 3260715) (lf 1450033))) (node (node (lf 2751537157) (lf 69823216672815) (lf 13429734148748914294828) (lf 1835104)) (node (lf 155037179789339) (lf 6241787981) (lf 2056439) (lf 155037179789339)) (node (lf 26940786647049) (lf 51682885648454) (lf 141304224686305) (lf 26940786647049)) (node (lf 132503030800529) (lf 53332690051153) (lf 3309887) (lf 132503030800529))) (node (node (lf 13892706439) (lf 140200551833775) (lf 62129856897071) (lf 138554572243056)) (node (lf 122058542629014) (lf 6376005711) (lf 16577781975) (lf 122058542629014)) (node (lf 1532077) (lf 6241869851) (lf 3195149) (lf 1532077)) (node (lf 1482805) (lf 15504023779) (lf 3293515) (lf 1482805)))) (node (node (node (lf 2508919334607006007301) (lf 30239925518358) (lf 61029808136231) (lf 3342701)) (node (lf 12147925139) (lf 5839118407) (lf 1974385) (lf 12147925139)) (node (lf 125906229502117) (lf 6510223439) (lf 68727664771132) (lf 125906229502117)) (node (lf 7449468967) (lf 16980353229) (lf 3178789) (lf 7449468967))) (node (node (lf 11208417415) (lf 4094124059) (lf 128108541542568) (lf 1376296)) (node (lf 14429642887) (lf 43985163288584) (lf 1007715) (lf 14429642887)) (node (lf 10847144912193109417990) (lf 132505178579089) (lf 9445881521099734106334) (lf 10847144912193109417990)) (node (lf 62125695672361) (lf 15101321431) (lf 3211569) (lf 62125695672361))) (node (node (lf 335881) (lf 1564859) (lf 132507057823917) (lf 2064508)) (node (lf 12550627475) (lf 7315628109) (lf 2056419) (lf 12550627475)) (node (lf 26391030824968) (lf 9076798002144061571270) (lf 1157564759124345056) (lf 26391030824968)) (node (lf 3691421747) (lf 53332622934096) (lf 3227973) (lf 3691421747))) (node (node (lf 936828446616682632) (lf 17248542897) (lf 69826438291503) (lf 936828446616682632)) (node (lf 158336117121040) (lf 5302181903) (lf 8523849851) (lf 158336117121040)) (node (lf 4094042157) (lf 4501428942933745877018) (lf 3195157) (lf 4094042157)) (node (lf 32988906012708) (lf 55531981545509) (lf 3178845) (lf 32988906012708))))) (node (node (node (node (lf 155653) (lf 1098979476296319140) (lf 59380406452260) (lf 3244383)) (node (lf 1812111379) (lf 17181425840) (lf 140203907735783) (lf 1812111379)) (node (lf 55528894308389) (lf 14966989007) (lf 8255135803) (lf 55528894308389)) (node (lf 11879686309) (lf 1810525) (lf 3277079) (lf 11879686309))) (node (node (lf 13221666949) (lf 9076626847213796245654) (lf 131407143297191) (lf 3285391)) (node (lf 5838659603) (lf 56630687948871) (lf 62129789829200) (lf 5838659603)) (node (lf 1368103) (lf 7583965261) (lf 1139548161054703836) (lf 1368103)) (node (lf 12819243183) (lf 69825498701911) (lf 3211559) (lf 12819243183))) (node (node (lf 1140924423) (lf 68723570860085) (lf 62129722662989) (lf 1490998)) (node (lf 2214780937) (lf 745549) (lf 679987) (lf 2214780937)) (node (lf 127005875298439) (lf 5839151123) (lf 9408965512754617893054) (lf 127005875298439)) (node (lf 11879702673) (lf 14967070935) (lf 3227955) (lf 11879702673))) (node (node (lf 9731940485) (lf 1564847) (lf 139104127590573) (lf 139652339056726)) (node (lf 14765162636) (lf 14832738501) (lf 1728691) (lf 14765162636)) (node (lf 8560118009301034123428) (lf 9076798001593970114710) (lf 3252619) (lf 8560118009301034123428)) (node (lf 11289668611578937106450) (lf 1153045214564942040) (lf 3227975) (lf 11289668611578937106450)))) (node (node (node (lf 1089541) (lf 1499191) (lf 9003056068993060733092) (lf 3195235)) (node (lf 3025491222364862709779) (lf 6778626117) (lf 140203907735727) (lf 3025491222364862709779)) (node (lf 10773348923201055662084) (lf 16040714439) (lf 17114816731) (lf 10773348923201055662084)) (node (lf 15906218125) (lf 1567320846287716428) (lf 3244315) (lf 15906218125))) (node (node (lf 1543626759) (lf 101717107974313) (lf 9076843046387410583718) (lf 3187075)) (node (lf 47832446984211) (lf 118211393151111) (lf 62129655382064) (lf 47832446984211)) (node (lf 30239321546759) (lf 6510223377) (lf 69827243663423) (lf 30239321546759)) (node (lf 16040583343) (lf 12913153249393756520526) (lf 3162411) (lf 16040583343))) (node (node (lf 1140924421) (lf 1423205656064065580) (lf 62129722466349) (lf 138550679928886)) (node (lf 2147663880) (lf 14631420108) (lf 2007267) (lf 2147663880)) (node (lf 26940786663461) (lf 14430134419) (lf 141304358904033) (lf 26940786663461)) (node (lf 16174686381) (lf 17114587351) (lf 3309885) (lf 16174686381))) (node (node (lf 9731956871) (lf 140200551866551) (lf 1957999) (lf 131956831289446)) (node (lf 14966841499) (lf 15906480269) (lf 17114783975) (lf 14966841499)) (node (lf 483375) (lf 6376104027) (lf 3326211) (lf 483375)) (node (lf 12550856883) (lf 1859683) (lf 3195211) (lf 12550856883)))) (node (node (node (lf 2483200005) (lf 34638307581975) (lf 61029808365639) (lf 3178861)) (node (lf 3556941843) (lf 125907840311429) (lf 1080995317645164718) (lf 3556941843)) (node (lf 99517145063557) (lf 16040714383) (lf 68726792364093) (lf 99517145063557)) (node (lf 7449485359) (lf 139103322218701) (lf 3244321) (lf 7449485359))) (node (node (lf 11208302727) (lf 1531963) (lf 128108608659625) (lf 138548129792016)) (node (lf 14429642899) (lf 126457663250566) (lf 9445818464107209818288) (lf 14429642899)) (node (lf 56628540137479) (lf 132505178595473) (lf 69827176546366) (lf 56628540137479)) (node (lf 26941189333009) (lf 15101321435) (lf 3309867) (lf 26941189333009))) (node (node (lf 2751602697) (lf 1432179320012849198) (lf 13429788193594314162220) (lf 1867876)) (node (lf 1269907) (lf 7315529805) (lf 2023651) (lf 1269907)) (node (lf 26391030841380) (lf 51682885648406) (lf 17249050865) (lf 26391030841380)) (node (lf 16174686353) (lf 53332690051105) (lf 3326271) (lf 16174686353))) (node (node (lf 44533509529617) (lf 17114325175) (lf 69826572574799) (lf 139654083887216)) (node (lf 122058542629006) (lf 7449747535) (lf 16577781943) (lf 122058542629006)) (node (lf 1532079) (lf 6376087635) (lf 3260685) (lf 1532079)) (node (lf 33538661834773) (lf 1876069) (lf 3342667) (lf 33538661834773)))) (node (node (node (lf 10000343173) (lf 34088551759894) (lf 60480052543558) (lf 3162479)) (node (lf 12147925125) (lf 6912860231) (lf 62129856946257) (lf 12147925125)) (node (lf 125905692565637) (lf 7583965263) (lf 68726725247036) (lf 125905692565637)) (node (lf 4228243471) (lf 1826911) (lf 3195173) (lf 4228243471))) (node (node (lf 13355901063) (lf 8254890043) (lf 131957033582760) (lf 117659019165736)) (node (lf 14429905047) (lf 4698177544) (lf 1007699) (lf 14429905047)) (node (lf 127005338443943) (lf 132506252353681) (lf 9445881521099734106302) (lf 127005338443943)) (node (lf 62125695639569) (lf 140202833862863) (lf 3244337) (lf 62125695639569))) (node (node (lf 92918464454791) (lf 17114325179) (lf 139104396091597) (lf 2080894)) (node (lf 10403094669) (lf 6241755149) (lf 2056403) (lf 10403094669)) (node (lf 101716705222823) (lf 8191327264458147414166) (lf 3162371) (lf 101716705222823)) (node (lf 3959857203) (lf 53332622934048) (lf 3293509) (lf 3959857203))) (node (node (lf 936845489248256140) (lf 17248493745) (lf 69826438094895) (lf 936845489248256140)) (node (lf 1351717) (lf 7449862223) (lf 8389615707) (lf 1351717)) (node (lf 7315267629) (lf 14967087323) (lf 3227925) (lf 7315267629)) (node (lf 32988906012692) (lf 59930162274341) (lf 3195229) (lf 32988906012692))))) (node (node (node (node (lf 141838207991812) (lf 1098979476296319124) (lf 9003074085041039229124) (lf 3293535)) (node (lf 5570207763) (lf 140750240546992) (lf 132507192058063) (lf 5570207763)) (node (lf 55528088969221) (lf 16040730831) (lf 17114833147) (lf 55528088969221)) (node (lf 15906250925) (lf 68725987057755) (lf 3293463) (lf 15906250925))) (node (node (lf 1105927) (lf 9076653869361651826838) (lf 9076870068535266394310) (lf 3309935)) (node (lf 3691175943) (lf 56630687883271) (lf 62129789829168) (lf 3691175943)) (node (lf 30239724216359) (lf 5436448785) (lf 1153060609204256988) (lf 30239724216359)) (node (lf 16040468655) (lf 69825498701903) (lf 3227943) (lf 16040468655))) (node (node (lf 2751537159) (lf 68723570810925) (lf 62129722662957) (lf 117659958689846)) (node (lf 2214764553) (lf 745551) (lf 67076786634802) (lf 2214764553)) (node (lf 819750800968704134) (lf 6107586579) (lf 141304359002353) (lf 819750800968704134)) (node (lf 16174686383) (lf 17114587355) (lf 3178813) (lf 16174686383))) (node (node (lf 11611021453) (lf 17114325167) (lf 130307497500845) (lf 131956428636256)) (node (lf 10403111055) (lf 15906480325) (lf 16980549861) (lf 10403111055)) (node (lf 8560118009301034107016) (lf 1777878) (lf 3260675) (lf 8560118009301034107016)) (node (lf 12282405043) (lf 1153045214564942032) (lf 3293511) (lf 12282405043)))) (node (node (node (lf 1409359877) (lf 34638307680295) (lf 9003074083391570215076) (lf 3228003)) (node (lf 10134659219) (lf 5167947781) (lf 140203773452495) (lf 10134659219)) (node (lf 10773348927599370608644) (lf 13893165199) (lf 17114816699) (lf 10773348927599370608644)) (node (lf 1062946280693858444) (lf 139103322218715) (lf 3277083) (lf 1062946280693858444))) (node (node (lf 2617434119) (lf 12416639145) (lf 9076870068535266164902) (lf 3219847)) (node (lf 47832446984199) (lf 127007486173319) (lf 9445818464107210014928) (lf 47832446984199)) (node (lf 56628540153895) (lf 7583965201) (lf 69827243532351) (lf 56628540153895)) (node (lf 16040452239) (lf 12913288357932669026382) (lf 3195179) (lf 16040452239))) (node (node (lf 2751537157) (lf 1564735) (lf 68726792429645) (lf 139650191573046)) (node (lf 2147647496) (lf 1679437) (lf 2007251) (lf 2147647496)) (node (lf 22542605918217) (lf 1761367) (lf 17249067249) (lf 22542605918217)) (node (lf 11879653521) (lf 17114587343) (lf 3211583) (lf 11879653521))) (node (node (lf 11745239183) (lf 17114325179) (lf 69826572574823) (lf 138553901154406)) (node (lf 104463940632718) (lf 1695823) (lf 17114783959) (lf 104463940632718)) (node (lf 163831125229612) (lf 6241869907) (lf 3350935) (lf 163831125229612)) (node (lf 12282388627) (lf 6913040483) (lf 3244363) (lf 12282388627)))) (node (node (node (lf 4630683653) (lf 34088551858214) (lf 61029808365607) (lf 3195245)) (node (lf 3556941829) (lf 13691822212) (lf 1144046262788145326) (lf 3556941829)) (node (lf 125906229469349) (lf 8781650092566125265038) (lf 68727664902236) (lf 125906229469349)) (node (lf 4228243495) (lf 15101305037) (lf 3293473) (lf 4228243495))) (node (node (lf 13355786375) (lf 4228358203) (lf 132506789404841) (lf 98967321215016)) (node (lf 118209782145171) (lf 5436399625) (lf 9445818464106941382832) (lf 118209782145171)) (node (lf 10846928735012546469894) (lf 132506252353741) (lf 69827176415294) (lf 10846928735012546469894)) (node (lf 62125695688745) (lf 123710025162959) (lf 3326251) (lf 62125695688745))) (node (node (lf 139273) (lf 1432213954964701230) (lf 13429788191944442740780) (lf 1884262)) (node (lf 1532059) (lf 6241755205) (lf 2023635) (lf 1532059)) (node (lf 22542538801160) (lf 47834259308566) (lf 17249050849) (lf 22542538801160)) (node (lf 8855234388183685070992) (lf 53332689952801) (lf 3350935) (lf 8855234388183685070992))) (node (node (lf 2951623176328392572936) (lf 12819308721) (lf 69826572574767) (lf 139654889193596)) (node (lf 122058542596238) (lf 6375989319) (lf 16577650871) (lf 122058542596238)) (node (lf 12483674284) (lf 8255168603) (lf 3211535) (lf 12483674284)) (node (lf 29140480991253) (lf 59930162520133) (lf 3162451) (lf 29140480991253)))) (node (node (node (lf 11074117765) (lf 7010591510958326464662) (lf 60480052543526) (lf 3211631)) (node (lf 98966046916740) (lf 6912925767) (lf 62129856946225) (lf 98966046916740)) (node (lf 125906229436549) (lf 62128917192783) (lf 1153060609606975724) (lf 125906229436549)) (node (lf 7449600047) (lf 53332690034775) (lf 3227941) (lf 7449600047))) (node (node (lf 13356032135) (lf 4228341811) (lf 131957033566376) (lf 131952670539816)) (node (lf 118209782145159) (lf 5369282568) (lf 1007667) (lf 118209782145159)) (node (lf 127005875314855) (lf 1080987069898670284) (lf 9445881521099733975230) (lf 127005875314855)) (node (lf 11215841098488869093392) (lf 15101321423) (lf 3260721) (lf 11215841098488869093392))) (node (node (lf 92918464454789) (lf 12819292335) (lf 139104396091565) (lf 125358687682646)) (node (lf 10335977612) (lf 14832771277) (lf 2056371) (lf 10335977612)) (node (lf 101716168319113) (lf 9076798002144061571222) (lf 3187075) (lf 101716168319113)) (node (lf 3557187603) (lf 53332622835744) (lf 3342661) (lf 3557187603))) (node (node (lf 936845489248256136) (lf 12752191664) (lf 13503521126143398363182) (lf 936845489248256136)) (node (lf 29140078370853) (lf 7449731087) (lf 8389615675) (lf 29140078370853)) (node (lf 4094009381) (lf 14967070931) (lf 3277077) (lf 4094009381)) (node (lf 29140413874196) (lf 59380406698052) (lf 3293533) (lf 29140413874196))))) (node (node (node (node (lf 1204359) (lf 1098977826827436180) (lf 9003074085041039229092) (lf 3318163)) (node (lf 1812127763) (lf 17181376688) (lf 132507192058031) (lf 1812127763)) (node (lf 55528894341157) (lf 14027448463) (lf 16980599003) (lf 55528894341157)) (node (lf 11611185293) (lf 68725987057741) (lf 3326231) (lf 11611185293))) (node (node (lf 2617319431) (lf 9076653868811560468630) (lf 9076870068535266394278) (lf 3342703)) (node (lf 5838659591) (lf 12027736550504854511622) (lf 508967238280806448) (lf 5838659591)) (node (lf 25841275035655) (lf 62128917192781) (lf 2089087) (lf 25841275035655)) (node (lf 12819226791) (lf 69825364451415) (lf 3309863) (lf 12819226791))) (node (node (lf 73735) (lf 1423171021246464044) (lf 68727060930637) (lf 126456051843126)) (node (lf 2147663892) (lf 181425459019852) (lf 2023669) (lf 2147663892)) (node (lf 1035923583082487942) (lf 1522266157846519826) (lf 141304359002337) (lf 1035923583082487942)) (node (lf 11879686313) (lf 140202699579599) (lf 3244349) (lf 11879686313))) (node (node (lf 13758505101) (lf 2089151) (lf 1080994217999302828) (lf 138553498501216)) (node (lf 14966546583) (lf 13758931085) (lf 16980549813) (lf 14966546583)) (node (lf 385069) (lf 1835225) (lf 3293443) (lf 385069)) (node (lf 12550840499) (lf 1153045214564909264) (lf 3342663) (lf 12550840499)))) (node (node (node (lf 2483101701) (lf 34638307680279) (lf 9003074085041038983332) (lf 3309923)) (node (lf 7748434236364146507923) (lf 6778560517) (lf 140203773452463) (lf 7748434236364146507923)) (node (lf 99517413531813) (lf 16040845519) (lf 2072701) (lf 99517413531813)) (node (lf 3288719399) (lf 15101305051) (lf 3178785) (lf 3288719399))) (node (node (lf 4764917767) (lf 12416622761) (lf 9076870067985174806694) (lf 100065222246416)) (node (lf 10256777044238822162438) (lf 127008023044231) (lf 9445818464107210014896) (lf 10256777044238822162438)) (node (lf 56627600613383) (lf 132506252353743) (lf 69826438225983) (lf 56627600613383)) (node (lf 8781505959783715618958) (lf 12913288357382577635406) (lf 3244331) (lf 8781505959783715618958))) (node (node (lf 73733) (lf 69823216705591) (lf 68726792429613) (lf 1753174)) (node (lf 155037179535378) (lf 5436448837) (lf 2007219) (lf 155037179535378)) (node (lf 26940786663433) (lf 52232641470535) (lf 17249067233) (lf 26940786663433)) (node (lf 16174686377) (lf 1843297) (lf 3277119) (lf 16174686377))) (node (node (lf 13892722831) (lf 12819292335) (lf 62129856897103) (lf 139653412798566)) (node (lf 122056126677134) (lf 5436465223) (lf 17114783927) (lf 122056126677134)) (node (lf 1433773) (lf 8255152219) (lf 3178765) (lf 1433773)) (node (lf 12550824083) (lf 194620404039779) (lf 3260747) (lf 12550824083)))) (node (node (node (lf 4630814725) (lf 34088551858198) (lf 56631493189671) (lf 3309933)) (node (lf 1243022085866012676) (lf 1630279) (lf 1144045712428351662) (lf 1243022085866012676)) (node (lf 99517413499013) (lf 1712209) (lf 68727664902204) (lf 99517413499013)) (node (lf 3154436111) (lf 16980386013) (lf 3326241) (lf 3154436111))) (node (node (lf 13355835527) (lf 4094124083) (lf 132506789388457) (lf 100066832859176)) (node (lf 12282159239) (lf 5369282628) (lf 9445818463007429755056) (lf 12282159239)) (node (lf 10847144907794660253702) (lf 123709085556881) (lf 69826371108926) (lf 10847144907794660253702)) (node (lf 26941055115281) (lf 140202833862871) (lf 3178801) (lf 26941055115281))) (node (node (lf 2751602697) (lf 12819325111) (lf 139104396091621) (lf 1966192)) (node (lf 1794203) (lf 7315497029) (lf 2023603) (lf 1794203)) (node (lf 26391030841352) (lf 51682885550102) (lf 17248952545) (lf 26391030841352)) (node (lf 1466419) (lf 53332555735073) (lf 3178821) (lf 1466419))) (node (node (lf 792713258540826760) (lf 17248542905) (lf 69826438291535) (lf 792713258540826760)) (node (lf 6509830161) (lf 7449731143) (lf 2056315) (lf 6509830161)) (node (lf 3288703013) (lf 6376087579) (lf 3178773) (lf 3288703013)) (node (lf 33538661720085) (lf 59930162520101) (lf 3277139) (lf 33538661720085)))) (node (node (node (lf 13221601413) (lf 9076653869361651925158) (lf 56631426072614) (lf 3244399)) (node (lf 1237015) (lf 5839052807) (lf 62129856716849) (lf 1237015)) (node (lf 810742502202318980) (lf 53331750412305) (lf 1153060609606975708) (lf 810742502202318980)) (node (lf 4058562945784431820814) (lf 69825498701915) (lf 3309861) (lf 4058562945784431820814))) (node (node (lf 7305658333200028598407) (lf 4501284810151336230938) (lf 1941613) (lf 139649252048936)) (node (lf 2214780949) (lf 5369266184) (lf 811091) (lf 2214780949)) (node (lf 127004935774343) (lf 1728595) (lf 9445881521099197104318) (lf 127004935774343)) (node (lf 11216124826914795126800) (lf 17114603743) (lf 3309873) (lf 11216124826914795126800))) (node (node (lf 1207006484530069517) (lf 1564855) (lf 132507057627309) (lf 126458199326806)) (node (lf 14765211796) (lf 15906513101) (lf 1859795) (lf 14765211796)) (node (lf 128105521225897) (lf 9076770979996205891734) (lf 3195139) (lf 128105521225897)) (node (lf 3959873587) (lf 53332488618016) (lf 3162439) (lf 3959873587))) (node (node (lf 936845489248239752) (lf 140750240546992) (lf 13503584177088541343790) (lf 936845489248239752)) (node (lf 55528357437477) (lf 4058707078566841466894) (lf 8523833435) (lf 55528357437477)) (node (lf 7315234853) (lf 14967070875) (lf 3162391) (lf 7315234853)) (node (lf 32988905898004) (lf 59380406698020) (lf 3342685) (lf 32988905898004))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x89233bc29d06a1 0x82210ec21d09ae 0x45c100c201099e 0x79411042258136) (w 0x19ee27c85348cf3 0x96e12d826502e9 0x1482132c4bb0a69 0xd5a290c5250992)) (q (w 0x132c2074525853a 0x49410a44098812 0x16bc085816d04a2 0x15842ae85630b32) (w 0x109a207c0050ab6 0x31a33ec4d709c2 0x11b4299467f8152 0x1a0e25e82168d03))) (q (q (w 0x130c1a946858a6a 0x1a260ec82168d0f 0x372345c4f90a31 0xd8206ec0d30132) (w 0x194a1adc35b09aa 0xd8632b865908ae 0x1a3612c826302e9 0x147a347c3ed0835)) (q (w 0x17aa348c5050a92 0x139c34846938c5a 0x1a5627c85308d23 0x14c234bc1d903f9) (w 0x1a6e1a886998976 0x147234ec4f90a65 0x18b42c4469f8a0a 0x1a860e381748b13)))) (q (q (q (w 0x3e007800d0d2d 0x65e0cd81970429 0x14820cdc1cf050d 0x15a42c246a388ae) (w 0x161627386408ad3 0x17c2352c46d0951 0x5b416385b30c0e 0xbe417e869a8d4f)) (q (w 0xbf6273851e85f3 0x16d60b6856d0b69 0x5d234dc4c10801 0x18a42c046a98a12) (w 0x161e2b685868b03 0x1482355c18302e9 0x23a22dc39908b6 0x5d20f6c1ed01a6))) (q (q (w 0x97c110426b84d6 0x1abe21f85208d5b 0xe02358c4ff0a69 0x16cc0b646b38a0e) (w 0x1ad623685368b67 0x1ade1f6846d0835 0x11f416386930c39 0x1aee28285388d73)) (q (w 0x16bc35ec6290ac1 0x1af42f646bf800a 0x7e235ec2c7000a 0x12e41ff46c183b2) (w 0x1b161d183508d87 0x1b1e06b83910701 0x15aa364c1d90429 0x18ac2f4456b8ada))))) (q (q (q (q (w 0x15b603082c70ade 0x5d2365c10302a5 0x13e428a46cd83d6 0x1b4612b82808d9f) (w 0xb2a369c32907bd 0x12d4257830108be 0x12d40c284ac8dab 0x512234c4ad08d2)) (q (w 0x5d20a2c1a102b6 0x2a41ab44ad8a1a 0x158c2b080048daf 0x69c0d0827e8ac3) (w 0x69c0d082828ac7 0x1b6606a80f0834f 0xaea36dc0530195 0x16d431346dd80b2))) (q (q (w 0x1b8616b85148dbf 0x1b8e0a086cd0441 0x5d2372c1e50405 0xca415e413b8276) (w 0x382374c0590dcf 0x1afc0b646eb81aa 0x16be2d7816c8d7f 0xff2376c4c10429)) (q (w 0x17b416346ef8972 0x1bc6032818c8bdb 0x101a379c1d7040d 0x12f429a46f588c6) (w 0x15742ad80048def 0x157606980f08ab7 0x9f237cc25f04f9 0x27c1ab46fb8362)))) (q (q (q (w 0x1bfe05280ca8dfb 0x14ea380c1eb0481 0x76410c47038a0a 0x1c1e22085148e0b) (w 0x552384c0950199 0x19403d470b8206 0x1c3e02c870a8e1b 0x18ee31d83a30c7d)) (q (w 0x18fe22482450a2d 0x1a4e16386930c01 0x13041ff43af875e 0xb7c257471183fa) (w 0x1640ab44af896a 0x1c4e25f841a896b 0x60c101471586aa 0x1c5e0c2851d09ba))) (q (q (w 0x14c238cc32d0579 0x194071471b88da 0x9841db853c8e3b 0xefc29e471f89ea) (w 0x1c8e1f6841c8e43 0x5c40f381210405 0x1c96185849482e3 0x1a9a393c18701c5)) (q (w 0x107a394c47708f2 0x1b440ba472b897e 0x1b4614381cb038a 0xa0414381cb0d19) (w 0x1cbe22085168e5b 0x11ac398c297085d 0x1cd619682be8e67 0x724346473780ae)))))) (q (q (q (q (q (w 0x107a39cc281050e 0xd5239dc3ed053a 0xe5c28f473d8e56 0x5d23a0c5550e7f) (w 0x354120474384ae 0x13bc130821e8e8b 0x1c7e2a7871e8e8f 0xa74395c72b06a1)) (q (w 0x1d2e22b851c8e93 0x1d3632b846d0ca9 0x1aaa3a7c29d06a9 0x81410481e70346) (w 0x11b434a4209850e 0x1d46217843a8d57 0x1d4e26584e10405 0x123aac2df07d1))) (q (q (w 0x13c4215456b8ad6 0xafa3abc3f10862 0xcb4255475980ae 0x1d760a182228eb7) (w 0x9aa3afc06d01e9 0xcb4352426b84e2 0x1a96279867884e3 0x1d86091824d0439)) (q (w 0x107a3b1c46d0949 0x13dc28e476587da 0x13bc33c4767887e 0x12b429d476984c2) (w 0x18c40dd86568ed7 0x1dbe1f884248edb 0x12b23b8c46b085d 0x1dce2a0853d0916)))) (q (q (q (w 0xa023bac4d90819 0x13442a042098412 0x61c090453f8a7e 0x8a43b44187803a) (w 0x1bd627286f48a83 0xbe2371c4f30dc5 0x159c00242f98752 0x157e2af80048acf)) (q (w 0x5b2002c5650009 0x16b40b645658b56 0x5b62d8816c8b57 0xb1a0f1c5c303c5) (w 0x17ac16345ad8bd2 0x170e2f782c68b63 0xb1a2f4c5f1058d 0x17dc1a342c78be6))) (q (q (w 0xd1e2fa83468bd7 0xfba2f7c60d07dd 0x182c1f745f18c22 0x17d630783ee8be7) (w 0x15fa1f7c60907dd 0x18ac2d0457f8c56 0x177e31585de8b43 0x15922fbc62b0c35)) (q (w 0x18ac2d645658c56 0xd1e31583468b5b 0x15c21f7c62b07dd 0x18b42bc45718c5a) (w 0x166e316859a8af3 0x18522fdc62d0bf5 0x18b42af46098c5a 0x16ae31685aa8abf))))) (q (q (q (q (w 0x17ca2d8c62d0b61 0x18a42bd45f38c5a 0x1676314859c8af7 0x17622d2c6290b49) (w 0x18a42f145d98c52 0x78e31481e28bc7 0x18822f7c6290bdd 0x188c2b9460b8c46)) (q (w 0x16f631185bc8ae7 0x5b2002c6230009 0x188c2e1416d8c46 0x165630385948b87) (w 0x17922edc6070bb5 0x181c2fe45e58c0e 0x181630386048bfb 0x17a22b3c6070acd))) (q (q (w 0x17542e945e98c0e 0x16a62ea85a88ba7 0x17022cbc5d50b2d 0x139c38b45c18baa) (w 0x181e371821c8bab 0x1afa306c1030e21 0x404307c1dd03b6 0x7ea308c1ff03f6)) (q (w 0xb5c353461583b2 0x186e1ff840102f6 0xd0c310c29f0ac1 0x562311c35306ae) (w 0x99c140462980a6 0x18a60dd86288c57 0x1d0a316c10303f1 0xa1c14081c30392)))) (q (q (q (w 0x1c4623585328dc7 0x79c38bc0210405 0x68c0ba817182e2 0x82414382810baa) (w 0xffc25c85148413 0x1da619482be8e87 0x8d4353477780b2 0x147c0c286a88ef3)) (q (w 0x12f40fd46a98a42 0x4bc35f477b8a32 0x141429e477d8252 0x82627382088eff) (w 0x81401081890241 0x148428f84dd0406 0x1e0e0a482088f03 0x5c60f381710409))) (q (q (w 0x1e160e481c302e9 0x9f23c3c0a10ac1 0x85c3c28789849a 0x190c02980c10c62) (w 0x3ec0eb81e502b2 0x1e2e0488201040a 0x1e2c3c6c0590199 0x1e2e0a484e702e2)) (q (w 0x1ac1ef831700f5 0x45c29180090706 0x13740f4868d0312 0x139c1008205030e) (w 0x1b0c299418984fa 0x186a3c7c49f0942 0x190c10a84c103be 0xf741b583a504be))))))) (q (q (q (q (q (q (w 0x5440a7878f07be 0x9340c48091019a 0x6c40da876d04fa 0x194c24c81490f16) (w 0xb2c1cc80e08313 0xd6c1be830301d6 0x1ec01a836706be 0x2403580b900ee)) (q (w 0x1a34032822501ba 0x3dc318878504fa 0x152432d83cf0312 0x524273878302e2) (w 0x11b4096841c81bb 0x190c0b8c65507da 0x196c06e84f509e2 0x37632987830a92))) (q (q (w 0x14cc235843d0cf9 0x81c32a85af0a02 0x4b410981250ac2 0x3ec07f81050246) (w 0x5640ab80a50102 0x52404880590196 0x62632d84990ca6 0x93c0a980ff0b65)) (q (w 0x1ac21bec2510426 0xc9c16346b1873e 0x110c1634783863a 0x1e0c1ee84ab074a) (w 0x15ac2b3837d0d62 0x31c02680450142 0x196c3298189019a 0x1e0c27f83788313)))) (q (q (q (w 0x13121bec3d707aa 0x12ac25483f70a56 0x159c041808506fa 0x85c12785b50b66) (w 0x4ac092820703ae 0x55c07d80ff020a 0x24406280bf02b2 0x55c10980c886fb)) (q (w 0xdc40f0808a8a57 0xf64163856706da 0x16cc02680450186 0x93c295852f0b6a) (w 0x85c04380ce86e3 0x92c28081df047e 0x170c2e285b30b1a 0xdc435885ad0bd2))) (q (q (w 0x1114221847308ea 0xdf419484ab0952 0x139c28781f10312 0x8a4321865b0ca6) (w 0x13fc298408781ba 0xf5424f87830313 0x119c26e85228497 0x61c0328067040e)) (q (w 0x128a0c3c4e701c6 0x14bc2f483718886 0x92c1ec83a5073e 0x92e12785b50b66) (w 0x52c29a83a50c35 0x86c25e84c103be 0xe0c12586b1042e 0x52404880bf030e))))) (q (q (q (q (w 0xdf60dc81b50932 0x148c295c4db06bd 0xb2c01a82df06ce 0x36c1e4807b00ee) (w 0x2e407680f506fe 0x26c04c800900d6 0x14da06dc4e7030e 0x86a0c3c3d5093e)) (q (w 0xb2a2c6c0c9029e 0x27c07a878b80de 0x61c1ec839b0b1a 0xe0c1c883990496) (w 0x5241e7837d01b6 0x1db40dc81b50ca6 0xe7c0c441878932 0xb1a0c4c49f0f06))) (q (q (w 0xe941cf852f06e2 0x93c2da818907ba 0x14cc28085b48313 0x92e358849f0f06) (w 0x92c1ef838301b5 0x6e43b681870312 0x5241e78087036a 0x190c32d84990ca6)) (q (w 0x1c8a06dc0dd0452 0x13c40b84187825a 0x9ec321865b01b6 0x194c11482770a92) (w 0x160c05740db81ba 0x36c3274171800a 0x6260f3874481b7 0xa0c3c282778a12)))) (q (q (q (w 0xdf4133808686fb 0x1af224fc0f70c62 0xe6c29c458d8142 0x12941ed878f88d6) (w 0x1a7c28f843f0706 0x127c04384ed0a0a 0x13dc28f408789ce 0x127e1ec85350706)) (q (w 0xffc1f5843d084d 0xfae0a481230296 0x85408281df0d7d 0x12741f5479182aa) (w 0x14ca1f5c49908d6 0xfaa3b3c4a30ece 0x194c096865509e2 0x1e440a883fe87d7))) (q (q (w 0x85405280a10982 0x194c24e83eb0436 0x1d9a1f5c1b9036a 0x99c32d424b8496) (w 0xa0c12683eb0496 0x21c0dc81b50362 0x37427382290c86 0x1312043c64f01b6)) (q (w 0xd2436340db8bea 0x23a06ec5070786 0x34c0f4834b0166 0x1e14317408f8132) (w 0x92e1fd82be83d3 0xf0e2f4861708a9 0x115602680450ad5 0x15ac0ef80a1042d)))))) (q (q (q (q (q (w 0x3fc09581250b6a 0x1b1e0ac8157020a 0x1d9e05081e1042d 0x11563b384550d8d) (w 0x79411480bb0d59 0x9dc0f446ad89ea 0x3dc14082830452 0x9de276877e83d3)) (q (w 0x1932363c3f90989 0x1b923c8c25f04ce 0x130c10b47938452 0x1e5e284851e8f2b) (w 0x15241e5826704ed 0x16b42fc838a8f33 0x107a3cec36b0f37 0x1640ac479f825a))) (q (q (w 0xe6c04f86848f43 0x12aa342c35906be 0xafc0ac87a387f6 0x8523d2c0590652) (w 0x4ac10c47a7897a 0x1eae2a4877e8f53 0x1be23d6c2670505 0xd9c1ad47af8452)) (q (w 0x1e1e05287868f63 0x25c06447b38432 0x4143d9820f03c2 0x32a107c57b02aa) (w 0x11b4251457b80b2 0x19641f5869c8f6b 0xa0c114824d0c86 0x149c2ac81b1050e)))) (q (q (q (w 0x1cba3dbc3cf0932 0x196432987b989f2 0x15942e282468f77 0x146c28a823b0f7b) (w 0x8ec2da87828f7f 0x146c28a83df09f6 0x9f413085588f83 0x190c11487c3850e)) (q (w 0x21c0d88499079e 0x1f1e11a87bc8f8b 0x52c2d7820f0429 0x12f411d87c982a2) (w 0x1f2e28d85150e86 0x150c27b87c70e5d 0xf5c251846b07d6 0x6d41e582670f96))) (q (q (w 0x13b432984410372 0x13f43e483fe8f8f 0x1de23e4c4bd0972 0xf7425183eb05f6) (w 0x15821f5c1b9036a 0x4ac20180cd002a 0x1d9c10a814b029e 0x17b42da81df046a)) (q (w 0x1cbc1f5831d0f06 0x1f041c383850f92 0x194c32d84410f8e 0x6d40f887c50cb2) (w 0x21e04387b70372 0x5b612a816d0b9d 0xca42544255846a 0x21c3d28652863b))))) (q (q (q (q (w 0xfae1268282810f 0x1a2c28c84fb075d 0x16cc11a85328ef3 0x13123d2c5e9075e) (w 0x13f428c47b783be 0x1f1627685428f83 0x14ca043c0870c9d 0x14da3e3c1910326)) (q (w 0x1a7a3e5c1910326 0x13dc388469f8a92 0x14cc23584b28e23 0x117412d82768f9b) (w 0x55213bc5530d3e 0x1f3e02280cb005a 0x16e23d6c54d0f59 0x18260df84530c12))) (q (q (w 0x114a3e8c17b05a6 0xa0a3e9c5ad0c26 0xb2a3eac45d0d1a 0x45c34280090556) (w 0x63426884db0732 0x1174032851d0a42 0x934133868d0cb6 0xa0c318864306ce)) (q (w 0x23c35680dd0aa6 0xf3c08bc4e70cae 0x1f4a1ccc0f70362 0x1e9c3e3468582f6) (w 0xa9a3d3c191031e 0x186c0aa83ed0062 0x1e9c0df816902ee 0xe7c2d885b90bc2)))) (q (q (q (w 0xaf414587d785ea 0x14c23ecc3d5057e 0x12e41f687db88fa 0x6fc0b481770c36) (w 0x1f762d885b90c3a 0x6fc3efc5650b6d 0x157c00a84028fc3 0x3241bc861d0106)) (q (w 0x4ac10984bf08fa 0x5dc0aa83ff025a 0x1ac4298824f0fc2 0xc643e887dd09fe) (w 0x1e9c3ec83d90642 0x1ab432587ad0cea 0x3dc1cc867100b2 0x12ca041c1b1010e))) (q (q (w 0x1a3422e851d0e22 0x19242a98283049a 0x77c127821486f3 0x79411482048733) (w 0x156c2bb80968e23 0x1f8e139877e8fb3 0x1f96065814f0431 0xde23f3c0150199)) (q (w 0xa3c36e437989ce 0x29416387d70ad6 0x16406680cb0102 0x1f5e190839f05e2) (w 0x1ab418b81b106f2 0x9dc32443798656 0x139c1cd86ad0c9a 0x554082856a84ef)))))))) (q (q (q (q (q (q (q (w 0x1f44229818f0c32 0x3ec379445382f6 0x1f62379c3ff098a 0x15ac2f347e9851e) (w 0x1b7408287eb854e 0x1bcc1f687e90806 0x114c1d7837306ea 0x32c0488081014a)) (q (w 0xbc40f88059019a 0xcac13b832109ce 0x9de1ed83df06f2 0x1f3c0578587058d) (w 0x8f40f185ae86f3 0x114e147855e83c7 0x9de041808704ed 0x1ab4325832b0fad))) (q (q (w 0x1bce23e85328b0f 0x19c433a81b10f59 0xf7c1ed82770b0e 0xb1a041c0870106) (w 0x11340df82778b82 0xe9428a87c702f2 0x161e27c868b073e 0x8a432687ad0c91)) (q (w 0x86a3ebc79104fa 0x15823f4c191031e 0x30c05f80a50032 0x85c02f83f507ee) (w 0x16ec11b8571098a 0x6fc3f087670b72 0x5523f6c17b04aa 0x30c0528005020a)))) (q (q (q (w 0x91c3b3821b0b92 0x1fb40b58191031e 0xebc3bc84fb06e6 0x8523bcc17b089a) (w 0x12f43e4814b0322 0x146c28a874302f2 0x9543b383468e87 0x16dc27e85190fda)) (q (w 0x11340bd81bf0fc2 0x91c2b085c68f93 0x12f40aa8519020a 0x86c10a80c3014a) (w 0x5ac0c8818f0ece 0x1de416287c90b8f 0x161c3eb874302f6 0x1d0e0d881f101ee))) (q (q (w 0x160c0578001012d 0x2042d685c30aee 0x161c02980cd0196 0xe7c1ef82f103e2) (w 0x160e27c8515089a 0x1de623e83ed0989 0x189435387a503be 0x2042e185eb0bd2)) (q (w 0x161c02980cd0196 0x1f1c0bc844d0b06 0x13e4345839f0a2a 0x160e1ef82f1010e) (w 0x161e22781790a35 0x2bc36e8187054d 0x20404b8001051e 0x11fc02c80cd0196))))) (q (q (q (q (w 0x15e42bf85df0bee 0x161c0df85b90b6e 0x1b722bcc3df05e2 0x4141fd8171005e) (w 0x33406581550102 0x179c15386dc8f4b 0xfec05281870ad6 0x5543d280a1020a)) (q (w 0x13ec28a80590196 0xebe1ef82f1075e 0x113416786ef0a29 0x64c0c783ae8ddf) (w 0xf7c37781f10af2 0x176c2df43af8e86 0x195c3d6865a8af3 0x160c19583ae8f4b))) (q (q (w 0x20c043874307be 0x1f2c11a87e0875f 0x171a2c1c68b0cf6 0x114c20045c78b0e) (w 0xd1410a814b0256 0x1fb42d88255097e 0x13f40ef83190a32 0x6fc3df87e10b72)) (q (w 0x1bbc07b85870b8e 0xf6407b85830fae 0x20c2c383af07b6 0x20e0d8808703e2) (w 0xffa1d7c02f083d 0x8a4100445387da 0xbd417d841a8b07 0x171e15382bc8b0f)))) (q (q (q (w 0x1f9a3a1c05902a9 0x139c38847c9809a 0xebe01683ae8fcf 0xffa3f6c4c1042d) (w 0x1fa40a884c10fa2 0x8523f7c0cb0fca 0xfb41fe47f1849a 0x1fd609c87428fe7)) (q (w 0x1fde11484e70dc9 0x160e06680910b05 0x1fe632585530c91 0x1fee07d81510b05) (w 0xffc0b482d90fa5 0xb64201461b8c36 0x94c29947d385aa 0x6fc23e81690ffb))) (q (q (w 0x173c2e086250f8e 0x170c16385e90972 0x1f4c342845307fe 0xe941b583d30ff6) (w 0x1d416d856c8ff7 0x20408281710056 0x15b43e983788adb 0x6dc06580cd0102)) (q (w 0xdac1d287fb00a6 0xd1a1bcc3d307a2 0xe2a2b6c36d010a 0xfb423e82c1058a) (w 0x17dc064856d098a 0x27c11486788583 0x14c4126823d0582 0x16dc28085fb0a6a)))))) (q (q (q (q (q (w 0x5440df87e10b72 0xb063e584f502ee 0x89a162c17b0c11 0x17ee0f284f50176) (w 0x9342fd81230e85 0xb141ff84b90a6a 0x21c07b82c10fa6 0xbcc3bc42c18f96)) (q (w 0x15b429a853103c6 0x16dc28080810bee 0x6fc3f080cb019a 0x1f2c0f8817702a2) (w 0x189c2d487f483c7 0x12e429882f308fa 0x78c3e7845307fe 0x78e1ee87cb0fa2))) (q (q (w 0x186a2c1c0530b05 0x93435885350972 0x3ec0aa8123044e 0xc7c065809f0b06) (w 0xb041ee81e300a6 0x13d40f283790f96 0x160e04380830ff2 0x182605280a10abd)) (q (w 0x4140df80cb0b72 0x1f9230dc17702a2 0x100c26087c90b1a 0x1f3c3e9868507fe) (w 0x1d416d80608b1b 0x156c2ba856f00d2 0x32c05280a10abe 0x5dc0a881050c36)))) (q (q (q (w 0xf441b583a50b1a 0x83c10d406987a6 0x6fc2dd814b02a2 0x6fc2dc860902ee) (w 0x171a107c177020a 0xb6e23e86250bca 0x4ac16d82f70579 0x5522b7c219029e)) (q (w 0x14c42b780c30426 0xffc26084b90a6a 0x83c3e982c508a6 0x83e3d380f707ae) (w 0x14c430f82f308f9 0x28425c87c90ac2 0x114c1ff84030f9e 0x1e9c3e8861b0fde))) (q (q (w 0x83c1ee832b058b 0x7c42c187a700d2 0x7a22b7c083010e 0x192c273849f049a) (w 0x21c0f8820f0582 0x20c1e983d70ade 0x83e22e868c83d3 0x192c32487d50a41)) (q (w 0xb061c181b106f2 0x1a616087a700d1 0x78e1ee82c503c5 0x81c160c4dd0a3d) (w 0xcac0f142c589ce 0x20c043806907ba 0x1862034c1e90ade 0x140429a41e38b6a))))) (q (q (q (q (w 0x15242a9867283d3 0x16e4304821886f3 0x127e3f081bf03be 0xde4338854d0ce9) (w 0x8640a780c886f3 0x1a40d887a48adf 0xfb41d74069810e 0x15b404480c88aeb)) (q (w 0x145c1fb84c5068e 0x16dc3f0823d046a 0x3dc1e981bf0cf6 0x5dc27c87c7070a) (w 0xf4418f87da847b 0x16f403081bf00ea 0x15dc2be85f70ae6 0x1f6404b802b0aea))) (q (q (w 0x8f406580cd0102 0xe1c0bb8151020a 0xaf2015c4f90f8e 0x1f7417b806180b2) (w 0x3dc1eb83d30a62 0x13e43e38385070e 0x169c2b480ae80eb 0x1f2420083ed0272)) (q (w 0x32c06680810fb2 0x1f3c27c87c702aa 0xf741798530847b 0x5e428b431f874a) (w 0x84c3794569889e 0x554065823d025a 0x16dc30e81bf00a6 0x1d418f85ad0b62)))) (q (q (q (w 0xe141c381f10056 0xae27c85690f8e 0x1724123824b0a2d 0x8540528005097a) (w 0x5ac0c887e90ece 0x3dc1eb87d7093e 0x5dc01581b103e2 0x1d6082814b02a2)) (q (w 0x5ae28883f70989 0x16b411ec3190579 0x25c3ec8577005e 0x1d406580cd0102) (w 0x5441c2838703e2 0x2043ec4075820a 0x1f5a123c78d012f 0x1624067424b8362))) (q (q (w 0x1f840df823f0b72 0x84c25c817b0a26 0x1004201818f0422 0x91c02687c902aa) (w 0xcac15f42478142 0x33404b87c907ef 0x1f3c2bd824700a6 0x15a2123c38503e2)) (q (w 0x6224fc44f0d86 0x15c42af805f051e 0x5540c781bf0b72 0x30c05f80a1014a) (w 0x145c1fa82be8033 0x15b40628255098a 0x77c2db856f042e 0x1fa43f081bf09fa))))))) (q (q (q (q (q (q (w 0x3dc1eb849f0032 0xac03a824b048e 0x21c0418069070e 0x11437f40198ca6) (w 0x17e00981548057 0x1a6082804d02b1 0x25a03ac14d0431 0x55c06580cd005a)) (q (w 0x53627386588107 0x7c403480590105 0xbdc16d40698032 0x1e9432c84f90a62) (w 0x74c092812d022e 0x1e4c32b86310c86 0xf4c1e782bd0062 0x1640ab815901f6))) (q (q (w 0x6404380f707ae 0x32404880de8107 0xd7c1ac809f01ce 0x20c26384cd06ce) (w 0xf3c02c82bd052e 0x20e03483d70706 0x115428182550a31 0x17842f385b10b56)) (q (w 0xaec15f8319054e 0x4ac3df83fb089a 0x3fc0ab812d024a 0x18ba073c05902b2) (w 0x1e442fd864903a6 0x3dc0f880e70fae 0x39e02c81570246 0x106423e82350dbd)))) (q (q (q (w 0xc642988535033a 0xfec15d82bf07aa 0x39c34584f90a2a 0x1640ac80ff02ae) (w 0x91e30f847c81cf 0x14ca125c3a50a69 0x74c08b42db8a02 0x39c32b86310cb2)) (q (w 0xf3c041806901ee 0xa0a00cc019010e 0x153413387730396 0x17a430b845080d3) (w 0x21e313847c8107 0x39e032845d0319 0x109a00cc0190ca5 0x193a08bc4870282))) (q (q (w 0x9443de40198032 0x13642a14141849e 0x71412d876a86bf 0xaea22ac54d0396) (w 0x74c14144c7851e 0x144614b835a8a07 0x17a2289c5090a39 0x17b22b4c3a5073e)) (q (w 0x196a2b7c3a5073e 0x120425245718796 0x15de22084aa8ae7 0x5d22bec30b0a85) (w 0xf720e2c1cb038a 0xa5c1b145838656 0x13ec28a458d813e 0x81638b82048b7b))))) (q (q (q (q (w 0x1da2e3c34b0011 0x1541fb45c980d6 0x179602380ca87ef 0x17de145844d07f9) (w 0x8622fdc5db0c2d 0x16bc2b387870266 0xbbc20d46098b66 0x187423f461b85e6)) (q (w 0x19ce18582b28ce3 0x12922c1c0f70b05 0x13cc3ae46798882 0x13ac24184548d0b) (w 0x1c5e2a487028de7 0xf723aec5530da1 0xa6c20d476b8652 0xa7415b477988de))) (q (q (w 0x1efe23185228f4b 0x27c10e81230e55 0x19ec395c525049a 0xca41ec47c9853a) (w 0x1f461f884068f9f 0x15aa3e9c4730a61 0x188c3eac0a3014e 0xbfa3ebc5ed058e)) (q (w 0x11cc14c82f985f2 0x1f6e3c2827c85ff 0x51a3eec0550e69 0x2a41aa41478342) (w 0x1f96117819a8343 0x14fa3f4c3170571 0x120c29c448b8916 0xeec29f47ef89d6)))) (q (q (q (w 0x8023fac4890777 0x14fa3fcc115045e 0xf3429f47fb877e 0x118429143cd8912) (w 0xd6401d835c8913 0x2e4155835a8fff 0x200605c83628557 0x86a401c0550195)) (q (w 0x1a3413e48058246 0x134426d87fe900f 0x1d563aa85208fff 0xf92404c46d0d39) (w 0x14c066480b877e 0x144e22b8512901b 0x3823a5c4e50e95 0xe541f0480f80ce))) (q (q (w 0x204e19684a89023 0xce619c806700fd 0x11fa40ac1490871 0x36412048178332) (w 0x2066343821881b3 0x171a0c4c26d0311 0x13c41ad835d055e 0x171e0d2849484db)) (q (w 0x206e08a81e70405 0x87a350c1c10d41 0x13ac212481d89e6 0xb641b582c6903f) (w 0x120c275842c9043 0x93c12886a69047 0x107c0cc8134904b 0x30c1ee48278836)))))) (q (q (q (q (q (w 0x153c3154829857a 0x20ae2a985208c57 0x9bc13487bf02e9 0x2a4343821684d3) (w 0x4c2b5882084df 0x7e428c81fb0a2e 0x183e30781fa8d0f 0x10323dfc2450a31)) (q (w 0x136428e482d88ca 0x5fc28d482f8996 0x6b418984928a37 0x91428d81f88627) (w 0x86401883548a37 0x1a641a94831815a 0xe4c233851c8d33 0x120c27587029067))) (q (q (w 0x20de16b82b6906b 0x14fa41cc5c30bd5 0xa5241dc46b0736 0x136c1b142e585ca) (w 0x20fe26d835c907b 0x210627c83a30a61 0x206e11784e91035 0x119a421c1eb043d)) (q (w 0xfa2422c2eb0316 0x12ec36243e98606 0x1c5a423c31f05de 0x1a6238bc4ef04c2) (w 0x27c27083570e66 0xe8c279821d043e 0x212e0d882869093 0x1daa3aac3930ea9)))) (q (q (q (w 0x151441a484d8736 0x213e2a9845a906b 0x144a0e9c1d30f59 0x8a4368451389ca) (w 0x1e06273878090a3 0x127a371c5550dc5 0xea417f449f82ee 0x10a4269842c85ff)) (q (w 0x10b616886ee8853 0x1a5a17fc31b05fd 0x211407146ef8206 0x215608481fc90a7) (w 0x215e097804502a9 0xd5242cc12d0431 0xa7442dc3430146 0x217e1b283e290bb))) (q (q (w 0x10723f1c4ef0fc5 0x6460c981910dda 0xfb4376c29d0835 0x218e05480c890c3) (w 0xeb2432c45d0a41 0xff2433c5b10c02 0x21a625f828b0886 0x21ae05581e10431)) (q (w 0x2062086c1770219 0x1b0c397486d8152 0xfa41f146c38882 0x13b41db836287d3) (w 0xcd41ca83e48e5f 0xdb41b983d890df 0x63c0cc84a890e3 0x1f4e25d87d290e7))))) (q (q (q (q (w 0x17aa390c2670e41 0xe9c298487586e6 0x1a0c299487789fe 0xe9c1d486a68d07) (w 0xcdc19882ca90f3 0x1f8e2a387e290f7 0x21f61ee82d107b5 0xff6353828b07f9)) (q (w 0x21fe2b385a7026d 0x220608585670b3d 0x4d62d785a50269 0x220e10c84c10839) (w 0x40c0fe4885825a 0x62e0c580e2910f 0x22262d685f90711 0x7e40fd80131101))) (q (q (w 0x6160c282829103 0x11cc29882f10945 0x8ae11586e49117 0x1b961d0839d0bd9) (w 0x902446c19308f9 0x1cc2120c4d909c2 0x2a410b47318246 0xe5c290488f83b2)) (q (w 0x224e1d1867a9123 0x56244ac0350561 0x16443148978206 0x200615788009133) (w 0x55a10ac12d0429 0x76410a489b825a 0x227622486a6842b 0x55a44fc12d10d9)))) (q (q (q (w 0x13ac29d405380a6 0x228e14b84289143 0x1bf611382970df9 0x682452c0230529) (w 0x2a4453c2190986 0x22ae1a184c49153 0x682456c0ab06a5 0x1bb23cac0a90f2a)) (q (w 0x1a0623686810972 0xffa457c09f0e9d 0x872458c17d0302 0x7743be48b38176) (w 0x2b439e48b583b6 0x16742d7473d854a 0x22de1a784c48b3b 0x22e6220810308a5))) (q (q (w 0xd5a45dc4f90a2d 0x20a6194829d1052 0x169e41385670b4d 0x22ca45ec3850e51) (w 0xe8c1ec48b384be 0xdc15948bf8652 0x2540498608806f 0x1b5e1d186d69183)) (q (w 0x1f22461c38507b1 0x24c35e47c98746 0x231e0ed81f8918b 0x14c21ccc3990fc1) (w 0x25a464c3a508ee 0x127c35f48cb802a 0xd041d38350893f 0xb541ef48cd853a))))))))) (q (q (q (q (q (q (q (q (w 0x3e2467c321057e 0x234e2d988d18b2a 0x1d8c391814b08a5 0x164064472388da) (w 0x1d0e096874291ab 0x55a46bc059057d 0x4ac2b048d9832a 0xdac28a48db8b5e)) (q (w 0xe143c148dd89f6 0x145a46fc3db07ba 0xa0a470c4fd0486 0x11d42d748e38aaa) (w 0x239e0bc86a691cb 0x23a6254817b0945 0xada2f2c0a70bc9 0x9c45348eb8516))) (q (q (w 0x168a476c0a90052 0xb4425148ef8b56 0x4da478c4470a2a 0xcb443948ef91de) (w 0x23d62aa889091e7 0x19da3c4c7890cf5 0x12e420e48f784ca 0x23ee236871b11f3)) (q (w 0x23f62b285c50491 0xf7a44fc39b113d 0x1cf247fc3870642 0x67420e473d8266) (w 0x604255441d832a 0x11405380c89203 0x1f8e1df87e2808b 0xd52481c01702b1)))) (q (q (q (w 0x24163ea856b054a 0x1a521b7c36f0989 0x9cc41a490785ee 0x5640c781389213) (w 0x1204251490b82aa 0x15541cb885e921b 0x244627e8516921f 0x55a489c1790955)) (q (w 0x3b2086c155021a 0x5e447e491581aa 0x8d40ce8252922f 0x89a48cc6950cf6) (w 0xa0c26886a9034e 0x246e27285550a3e 0xa1a48ec5530d45 0x8ec262491f8aaa))) (q (q (w 0x240e00889029243 0x1ad647d87610d69 0x97612b825d02e9 0x3402f42218442) (w 0x34009815880bf 0x248e2d1890a8ec3 0x128a388c4e90e21 0xb1a492c2ef05ee)) (q (w 0x5ec0ac492789fe 0x246c27282c09253 0x7a612781e88583 0x103e0ec80fd081d) (w 0x103a48dc4630819 0x1ac01f440f8206 0x140411a8534807f 0x55c0cc84a69257))))) (q (q (q (q (w 0x17a42fa44a7836a 0x6e40da85ae925b 0x231e12188c6925f 0xa7416385a90271) (w 0x153c40541398532 0x202e417840c8b53 0x1e0c16382d70955 0x24c616b83c2905f)) (q (w 0x24ce27782610f55 0x2282055c0ab0115 0x98429e49358906 0x4b4210493789de) (w 0x14a423680da9273 0x14a62ed859e81b7 0x14fa202c4310809 0x107c23584c10fe2))) (q (q (w 0x101249dc12d1272 0xb4415b440587e2 0x24fe10684c4927b 0x2506056829f06a9) (w 0x21423dbc4fd0f6d 0x65434e49438aae 0x209443349458332 0x20c60ec8830928f)) (q (w 0xa020cdc5570335 0x252614381c704b6 0xaf24a5c1cf0f59 0x142441940438086) (w 0x175435086a91036 0x139c48f87e50382 0xa0412b86a08fcb 0x12f40fc4257850e)))) (q (q (q (w 0x2536235853e9067 0x1944a7c0d502e9 0x8aa4a8c0e301be 0x209a115c4e9022a) (w 0x8b412b482787da 0x254e267874484af 0x12a2413c5a3104d 0x65409b447188e2)) (q (w 0x1f962aa87e492ab 0x1a324abc55504ad 0x11d42994959838e 0xb4616882be92b7) (w 0x25762a8832f07c9 0x5d2368c5570da1 0x12924afc25d0db2 0x1734129496188ea))) (q (q (w 0x5f408549638b56 0xa0a4b2c1fd03f6 0x1c942134967838a 0x25a60c087bc8e4b) (w 0x44437a496b833a 0x5d425681888deb 0x25b61de895c8313 0x5d24b7c2df07c9)) (q (w 0x1f1c4b0497188c6 0x101c01182e492c3 0x111c44e40238816 0xe3c1ca82ca85cb) (w 0x101e439887e872b 0x8a205c39707c5 0x3223fcc7f90ea6 0x11ac214489d808e)))))) (q (q (q (q (q (w 0x1ade14e86b692e7 0x25d607a83130a85 0x11424bbc19504a9 0x9e442141e383c6) (w 0xefc1f142798d42 0xa9415186bc9087 0x1afe09986be8d7b 0x42a4b9c29712e5)) (q (w 0x5f447e459d8b3a 0xaf24bdc23512f3 0xa9438a497d8656 0x2564140497f814e) (w 0x4042074959850e 0x68e0d186a8881f 0x1aa61a9809f0d69 0x141429d830f0efd))) (q (q (w 0xa042ea868c861f 0x3dc36d453b923e 0x1ad63c282828bab 0x24ba36dc0f71019) (w 0x1dfe48581590b4a 0x5d2357c6af0c19 0x83c13f47458e8a 0x4ec0b1420f8a3a)) (q (w 0x206c08a86f50d42 0x1424380413b87e2 0x1c9421546f581aa 0x8b409e88488e03) (w 0x144c0e2472584be 0x8bc08a87f8901b 0x206e22e81748ff3 0xe4628383910a45)))) (q (q (q (w 0x1f42424c12312e5 0x14244b847d18862 0x247e1cb851f0a42 0x55a4b8c0fd03f1) (w 0x153c39049738092 0x45e27981168e43 0x2522055c1e10155 0x8bc3f24949845e)) (q (w 0x247e272891e8fcb 0x9e20cdc22f0335 0x10cc09d427984f6 0x1fe627487f88277) (w 0x642134c4e504d1 0x152412b41918262 0x4e614f81389303 0x2562055c3430155))) (q (q (w 0x8bc09d49598aaa 0x1e061cb87808277 0x147c29085091035 0x260e02a80cc9037) (w 0x261626884dd044d 0x257a4c3c1810949 0x12023afc25d0ebe 0x4040fe44818dbe)) (q (w 0x1476265851c8dbf 0x11ac113824d0a6d 0x27c215842909c2 0x13cc3628353052e) (w 0x115c448495f8746 0x1e5c0ba48918aa2 0x132c28f44e789ce 0x7740fe479789b2))))) (q (q (q (q (w 0x262e05383529313 0xc3a4c6c33107c1 0x24cc31d430f84c2 0x242432d463b8736) (w 0x1e3431c49098cae 0x18be39c862e931f 0x18c414186f50f09 0x264607b86f584be)) (q (w 0x3dc4c882310c5d 0x1dac31e462f931e 0xd342a9878d0c76 0x1e3431b463b8c5e) (w 0x24ac3bf46378c76 0xb54148463b83fe 0x156c2eb88bf0ed2 0xe8c31d81010206))) (q (q (w 0x154c32086570cb6 0x104406180a3008a 0x18be31b862f0a92 0x235231bc1db03f9) (w 0xc72317c6390c5e 0x18ee141846b0362 0x168431ec1011215 0x16862c8858f0abe)) (q (w 0xef43bfc06f01e9 0xe341c982ca931f 0x183416086529323 0x97c1cb88f5087e) (w 0x155431c8641013e 0xb0631c865111aa 0x12aa2d0c5a101f1 0xb0246ac17f02ee)))) (q (q (q (w 0x68c14342c18c5e 0x190a0d1c5550502 0x19f437e42c18582 0x14c4126846b0852) (w 0xe8c4af84bb04ca 0xa3c34d462f89e6 0x17b2084c10910aa 0xd4c311834110d2)) (q (w 0x1bf61d182ff0d37 0x8b412b82790df1 0x190c160813d09e6 0xddc2c480d084f3) (w 0x76c0fd40d186a6 0x10bc270881c8583 0x99414b846b049a 0x13cc1a983570d32))) (q (q (w 0x11ac45187948b13 0x2a440280a90d06 0x2ac06885a2900b 0x8d443f81370686) (w 0x18540ca8047009e 0x764447821910c6 0xd0c43f40ab8152 0x1044055864081a3)) (q (w 0x1a6209bc14904f2 0x1b5c40c88a39092 0x1a5c03a80aa92bf 0x18d203ac0a903b2) (w 0x4dc43180751132 0x34203ac2790822 0x9bc40c835304a2 0x2a44af40d18152))))))) (q (q (q (q (q (q (w 0x253c07941378746 0x6be1828303035e 0x86413cc03106ad 0x27c2c44303815a) (w 0x188c17b82468c6b 0x242a123c3570d32 0x157c49146238206 0xb2c1b283e89217)) (q (w 0x37c071837f05d6 0xfa61cb88f5121e 0x19441d185830de9 0x2441a6864307d2) (w 0x155432843e980ea 0x31415f46f587d2 0x253e2eb82909247 0x235c2ad86fd05aa))) (q (q (w 0xca445f829f017e 0x24c04a86e90ed6 0x34c00446fd8746 0x257e06f80e300c6) (w 0x195c39286fd0c71 0x154c03a86f50c86 0xb3c15d43e987d2 0xd4c0ce82648deb)) (q (w 0x1902123c2470d32 0x4ac3ec43e987d2 0xe6c48786508e4b 0x21fc01886d706ae) (w 0x2a410c834d0292 0x243e447825103b2 0x264e32885550501 0xc0c06886fd048d)))) (q (q (q (w 0x243c11889930746 0x82c054888f049a 0x1044049809503b2 0x3421f4c07507d2) (w 0x346054881904f2 0x210a13cc3e90c81 0x19441b28547072e 0xfa613c834d0cb6)) (q (w 0x21fa22dc45b0595 0x129c48646fd832a 0x1874311829105ae 0x156c2af85d70b46) (w 0x1ba446b8299053e 0xca44c0863900b2 0x254105865b0822 0xe6c3d546238126))) (q (q (w 0x152439c47ab8606 0x5242ea82310c62 0x9340ca87ab10fe 0x2a40ec888f0432) (w 0x195c27586230c86 0x25413c84110cb6 0x1d61f480750126 0xe6c13789090c85)) (q (w 0x151441a87ef049a 0x1d424c865b0a0a 0x10a03ac64104f2 0xd041a94043865a) (w 0x23921f4c3a704f3 0xc8c25584a90896 0x54a225c5ed125e 0xd0c456454581fa))))) (q (q (q (q (w 0x94409286c88c47 0x14dc39983508f57 0x1ac03c473384ca 0x1ea605687a880f3) (w 0x1f42043c5b5010d 0x13bc18747d189ca 0x210e0ec8858861f 0x210a42cc4bf06a1)) (q (w 0xc8447548ad8152 0x73c117827e91cb 0x242605485d491d7 0x1374117810f0405) (w 0x8bc475820f0d1a 0x130c33b420f839e 0x4141478400921b 0xf3613383cc851f))) (q (q (w 0x100633b84bf0dd9 0x22a2487c12d1151 0x25324c0c12d053a 0x2a43ca8715049a) (w 0x264e04880c8929b 0x139a4cac45d0965 0xe6c1ab44e790ca 0x16ca4a6c0a9129a)) (q (w 0x93441d4997849e 0x6160c284669077 0x119e38d84bb0d51 0x1aa638d84bb0ced) (w 0x1f5247dc12d11f5 0x1343844999809a 0x211e42383dc9337 0x211a306c0910c19)))) (q (q (q (w 0x67423e48478746 0xfc421d499d8a62 0x10fc07d840d0812 0x1d6425581590512) (w 0x128a21dc1bb00ae 0xa6434d4759862e 0x16c40cc86708d37 0xa42338c8610e76)) (q (w 0x218615e82b70022 0x15aa4cfc29d1299 0x83a4d0c0950126 0x21f43cd420f8aa6) (w 0xa7436e49a387b6 0x1f563ea85dc934b 0x24fa05bc0b7044d 0x1d8a296c6830a5a))) (q (q (w 0x13c263468382ee 0x29c1528356898f 0xa7442e85a6854b 0x149429787148b4f) (w 0xaea49fc0a90f2a 0x18042af828d009e 0xd0417d83ad10ce 0x1cf40d0871506ae)) (q (w 0xeb642e829d0152 0x2da300c69b06ad 0xc2c24940b78286 0x26141b181a90846) (w 0x13bc29e853f09b6 0x109436a81748353 0x1364285850d022e 0x153424186f31142)))))) (q (q (q (q (q (w 0x12143b7411784c2 0x108e2ab83e48617 0x15821b1c2b306c5 0x49446d469b812a) (w 0x1dbe1de898c8dab 0x2162450c2d708a1 0x1eca30dc61b05e2 0x76404980950daa)) (q (w 0x216626489528f67 0x1636065858d0579 0x217e1c680dd10bd 0x89a46dc4ed0e41) (w 0xec449b403d807a 0x261602a863092a7 0x18e24c6c3b310bd 0xdfc12b80df0c1a))) (q (q (w 0x1904272885f0ca6 0xbf447a851f087e 0xdfe2aa8507071a 0x40c229843f11e9) (w 0x1d4320838d8caa 0x82217ec55505fa 0xbf2104c2570452 0x95c31c8653072e)) (q (w 0x139439f42fd8aaa 0xa0217ec55505fa 0x1fdc114811904ba 0x195c13886308a3f) (w 0xa0c0d8880d0f0a 0x19543a68533049a 0x147c03a865b1122 0x142428284f70aaa)))) (q (q (q (w 0xe34329427185fa 0x190403a82570c72 0x8262aa82710412 0x158c10f84d10e81) (w 0x97413f880d03aa 0x1fdc0f285550232 0x8a43c082290dc6 0x7562aa850f029a)) (q (w 0xbac16583b512b9 0x24447a80e310a6 0x95e32985550d5e 0x164385818f02b1) (w 0xe5c12b42718206 0x75432786390c82 0x18c20eac37f0412 0x195c18b83310876))) (q (q (w 0x18e4272895d07ca 0x118447a4257876a 0x15541cb82570596 0x754104864f06fe) (w 0x11ac3a841d592ae 0x137c2174209852e 0xbae268852a84af 0xbf61d284730a6d)) (q (w 0xdfe24682a9103d 0x36065800d018d 0x25c206cc50901b1 0xe14163438d848a) (w 0x9c014841e876b 0xd62013c5750196 0x10ea26bc4d709c6 0xc9c1b8443b865a))))) (q (q (q (q (w 0x13f427d82e4864f 0x1c543c7835686e3 0x13de22b87d089c7 0x24f228fc3371021) (w 0x1a4c1d5452b85aa 0x15d614d82b68ac7 0x1082306c2f50d4d 0xaca099c1330542)) (q (w 0x12e446442b38602 0xc0623b829b0836 0xb6a20dc7df0379 0xe142de4693849e) (w 0xd041d3898a8d5f 0x25404983890ace 0x1ecc2d746e38bfa 0x2ec12f82268e17))) (q (q (w 0x2ec3af422789ea 0x1d0622385148e7f 0x20ca383c4f90e0d 0x41e31f8245020e) (w 0x62e0c587270819 0xd42206c46d0dd9 0xd52393c34111ba 0x11cc34a43558976)) (q (w 0x150401c87468ea3 0x157a2a0c1e50452 0x11c2d3475f8126 0xe1c1ef45a7809e) (w 0xc2e154830a8f03 0x1e3e03f830700ed 0x32a110c6cd0441 0x1a6a366c047005a)))) (q (q (q (w 0x11c37f469b8126 0x1f4612186d48dff 0x1b041c68093012a 0x1f7e0ec82190d2e) (w 0x7fa3fbc2cf0521 0x22408c17902ee 0x9b613680b90166 0x220c1a784170a59)) (q (w 0xde1868036869f 0x14a186c1df0da9 0xca425140538376 0x207e0dc84aa8a5b) (w 0x1582185c4f10615 0x3c2419c04f008e 0x168c4aa48538176 0x1fba42fc219042e))) (q (q (w 0x154c40647ef8a9a 0x220e0ef823e901b 0x1324267868d0e89 0x154c415881b08ba) (w 0xc2e218830a899f 0xada3a2c99d0a69 0xe9418c853105ee 0xafc01482a69037)) (q (w 0xc641ec42b7856e 0x25ac34a4891874a 0x19ec34582350a2a 0x21441c468b89f2) (w 0x153424b408586e6 0x100a24bc4b1096e 0x174448c440382fa 0x3dc40145d18bd2)))))))) (q (q (q (q (q (q (q (w 0x1bae37587849007 0x125248cc8330bd9 0xb9c14a41ab8356 0x2543af401f803e) (w 0xbbe177861a85cf 0x245230dc00f0e11 0x1fda3afc78504b2 0x5fc1fd88a10bf6)) (q (w 0xc242be45fb802e 0xecc07743098562 0x13cc05b457d81ae 0x13a408c882c816f) (w 0x97408c8792905b 0x79405b891589d2 0x8a448a86a4816f 0x23410280088d4b))) (q (q (w 0x8a438880b70d4a 0x22046c4e903ca 0x246a05bc0990136 0x25a2352c4e90232) (w 0x14ea388c519046a 0x130c4a0453b8aaa 0x1d9440b868e9237 0x85c4aa82188ecb)) (q (w 0x1b3c1698836902f 0x67434a48378a56 0x1524187493d8cf6 0xf362a683cc861f) (w 0x3624a9c50b12a5 0xe5c0d140d984b2 0x45e27781168347 0x262212cc25f10a5)))) (q (q (q (w 0xc1c0d748538126 0xc1e02c85a6835f 0xf9221dc1490875 0x1dca2d3c38f0766) (w 0xc52135c4ef04d6 0x35c1654315865e 0x24b649684c48ee7 0x189c16383a70e89)) (q (w 0x5fc3604927924e 0x1b3a4aac2451176 0x16b42fc82e50712 0x13ec1b5851892af) (w 0x1c05a836289f7 0xe5c071400789ea 0x8dc11a8216816b 0x115c3ba874a86c7))) (q (q (w 0x3824aec4e50aa6 0x191a4b4c68d00ca 0xbd4483496b89ea 0xbcc1788694920f) (w 0x6540ce842085e3 0xaf43fb82ba85e7 0x262624784ac92e3 0x1a624c5c0f70c65)) (q (w 0x24fc1d1899d8832 0xf1429e49a78152 0x1cac47b43c58a16 0x332395c29d0746) (w 0x1e024ccc0c71332 0xe841ce82c70f06 0x22c445d478191be 0xe8c49e4783889e))))) (q (q (q (q (w 0x20cc37a82bc91bf 0x11fc30e861f0b62 0xa2c21682be88ff 0x8f614c823c885b) (w 0x1b3a14cc5e50ad5 0xa0a2f2c4f90e22 0x153c4a9445588aa 0x6e00d80e28deb)) (q (w 0x6320d4c0bb0351 0x64c2104711803e 0xb4c28a4421831e 0x259a4a9c38707b2) (w 0x6c43d049678aa6 0x26ae37d84a89353 0x220e280824f1105 0x20944d6c449103d))) (q (q (w 0x20624d7c32908e6 0x244c45d49a7934e 0x2272489c2e5104a 0x5ec20d489d814a) (w 0x1b8220dc4a30952 0x3040aa46e185aa 0x26ce27f87449363 0x26d6275850b0a79)) (q (w 0x1a9a3d4c91b0f51 0x1f4c412491b8dc2 0x784186426584ca 0x103c4d88696861b) (w 0x210c12780a1014a 0x20923e9c12d0d92 0x13e44aa867b12a6 0x4c40c8819e9363)))) (q (q (q (w 0x646128819708f2 0x1f020cbc61b0f0d 0x40c3ef419f8486 0xd8c0ca89788f83) (w 0x1afa3efc219042e 0x7643448219032a 0x3c418880ec8d7f 0x8a6114864081db)) (q (w 0x9aa188c1dd1155 0x2144320426b876e 0x1ab6356864090a3 0x1a52455c8e10d4d) (w 0x7fa23dc3a508f6 0x26de12288bb02fe 0x9fc47586f3028d 0x9fe1c388bc828f))) (q (q (w 0x231245ec9630cf5 0x24c44048c5812a 0xc1419e488183f6 0xec61d889b4860b) (w 0xa6604a80930531 0x2662170c2e10609 0x15ac3c042998532 0x6600c8640860b)) (q (w 0xd5a13cc39d04f1 0x9b2056c0ad053e 0x18fc45547818796 0x85c186821a9157) (w 0xeee24683ba91d7 0x1f421fec8b107f9 0xf723e8c1f9048a 0x6b403d479d8f3a)))))) (q (q (q (q (q (w 0x139a03dc5c7092a 0x6b624284871322 0x121e24683c70d75 0x130c0f089410fb1) (w 0x12361ce88c283c3 0xb2a24ac47305c9 0x1f4410c437b86f6 0x2444af44e783b2)) (q (w 0x1aee09188228b8f 0x4942d787b31131 0x1ece0ec80a90432 0x1eca3e8c5ad129d) (w 0x18523d9c1d9071a 0x1c2e0ec838d0e16 0x1572458c4ed00d1 0x157613383cb0166))) (q (q (w 0x322102c2050c81 0x1c1a4a0c04f012a 0xd3c49f494f9112 0xd3e054846d0e36) (w 0x23c41d4825112ad 0x21dc34a869d0d26 0x1f2c254487789f2 0xd415947cb88ea)) (q (w 0xdc032870d00ee 0xde27e8310806b 0x1dca188c85d1231 0x147e4c780f10a3e) (w 0xf123b9c4c90ee9 0x1f1c254477584e6 0x1ee4440491988ea 0x13e431f824303b6)))) (q (q (q (w 0x1c0c31d86569323 0x18ee2758549106a 0x99c31d87210ca1 0x102a282c50509d6) (w 0xd943aa82cb077a 0xd343288555131a 0x91c14786528817 0xa3e20884990862)) (q (w 0xa3448181b904c9 0x112c2b080510ed2 0x48c214828f0cae 0x12fc14b82f708d6) (w 0xd5c13c86991032 0x7a431180ad06a6 0x196c20580a90746 0x1f9403a40ad8a0a))) (q (q (w 0x252431c42658ca2 0xa3603a8549015a 0xd4c13c88690f35 0x195c17f88bf0152) (w 0x53409d820f0ca6 0xa3432d83a300ea 0x143c056863904ca 0x4ee2a98864815b)) (q (w 0x1d8a0a6c29d127d 0x169c22d420f82fe 0xe5c19d855112da 0x1c34074896884cb) (w 0xb2a074c68d0392 0xf841d980eb101e 0x1a0432a40eb8ede 0xb2c06e864f00ea))))) (q (q (q (q (w 0x9343b780eb066e 0x3ae1cb865b0cae 0x37443d855507c9 0xa361b283970772) (w 0x190a19bc0b712bd 0x10a421e808d10c6 0x10402d88950066 0x2d419b809100f2)) (q (w 0x1ec354865500ea 0x21ec165864f00ce 0xefc1d983b90cb6 0x1dbc13286570736) (w 0x195203cc397051a 0x6ac321842f029a 0x3cc134803b0072 0xe4403588450afa))) (q (q (w 0x994320833701c2 0x151c32d85070ede 0x135406e864f07c6 0x35c35984df099a) (w 0xe5c14683e110f6 0x22bc28f403980f2 0x7c403a80eb0caa 0x1acc327833f0072)) (q (w 0x21ec2a380d701ba 0xa3403c83e107c6 0x218201cc39704ca 0x176411b849b116e) (w 0x17b42fa85190a2a 0x21e44a785e91112 0x11d423682ff074e 0x20cc15f407989f2)))) (q (q (q (w 0x22ac2d786e10646 0xb941a184f90c7e 0x1ee17f892b0682 0x255a05ac4330ff1) (w 0x502075c475135e 0x18e40758323103e 0x19040468643016a 0xb941fe865300f6)) (q (w 0x1d3417f84bf0682 0x24ac33d84750932 0x255c19489ac80f7 0xc8c15f408d8d4e) (w 0x5a403c40b58dc2 0xe8c17f8475011a 0x43c3204079874e 0x3ce1018640811b))) (q (q (w 0x1902087c2250c81 0x80432041ab840e 0x2760f8809c8403 0x190204dc09b0c81) (w 0x13a432040998132 0x81e11786408407 0x1902089c1130c81 0x79c32041e583ca)) (q (w 0x45608a864083cf 0x190208cc1190c81 0x7c4118411d823a 0x47e0f8811e844b) (w 0x1902117c7530c81 0xdf4320408f811e 0x9963f386408463 0x1902134c7930c81))))))) (q (q (q (q (q (q (w 0x1a44320428d8f5e 0xb16162864085cb 0x19020c4c1890c81 0x1f94320422b8456) (w 0xcde4a186408647 0x1d20cdc19b0c81 0x1504320407583e2 0xcee48a864083e3)) (q (w 0x19021bec53b0c81 0x2dc3204391905a 0xece3528640816f 0x19020a3c1470c81) (w 0xedc45841ad835a 0x102e0dd815887c3 0x14cc33d82fb0ac5 0x241c15e442989f2))) (q (q (w 0x1e1c064443185e2 0x48c10484088897 0x10fc25482bd0996 0x10ec0ab828901f6) (w 0x1cd4205875b065a 0x52424c81bb00ae 0x55c39882bc8413 0x116e07e81fe8817)) (q (w 0x1b7a207c24f081d 0x1f1c47344cb812a 0x222c25288dd046a 0x23c434a869d1176) (w 0x10d409b44a589f2 0x252c32d814d0caa 0x4da266c6390c9e 0x4b425f8655051e)))) (q (q (q (w 0xe8c054881906a6 0xd5a09bc4cd0c9e 0xa3a266c8191146 0xa3e1a984cd097e) (w 0xe3c26ac32f0595 0x155c1f1886f07ce 0xd9432a828f0736 0x194432780a91302)) (q (w 0x14bc266428f826e 0xff21c7c0a9100a 0xd8c1d3852f0fda 0xf8c03d835287c7) (w 0x10cc32987bb0882 0x143c23a8473071e 0x210443b407b8152 0x7a41a080ea871f))) (q (q (w 0x2d403c826f06a6 0x11cc05484f900b2 0xe3c03d8639071e 0x193c27c834f0caa) (w 0x1b8414f87e880f3 0x251c47783e71066 0x24c2ab82190b5e 0xe9c0ec80ab12aa)) (q (w 0x944127839b0752 0x10d440284cd0336 0x18e41b2814d0caa 0x195c09b828f0ca2) (w 0x13e432780a900f2 0x1ee056865480f3 0x2b632a80ad0c9d 0x14e2075c8250d39))))) (q (q (q (q (w 0x4de276850b0782 0x66e32d857100d1 0x9140a9817b1175 0x22940d5417b81fa) (w 0x1d2c4ae82e309ba 0xa3e10185530d46 0x2fc2b0887d0bd9 0x754321434f812a)) (q (w 0x94432c865103ab 0x15842c980f886cb 0xf0607e8928871f 0x1cb21f1c2d908a1) (w 0x67436443e78aa6 0x6d425483fd8332 0x238408183e2899b 0x1eb21f1c169118e))) (q (q (w 0x6d423844df8de6 0xf601d803c88e3 0x21b436b899d01a1 0x34604a83a30152) (w 0x17421afc4d306bd 0x1c4c1a844d392a6 0xd461d0846f0546 0x1582182c00d0609)) (q (w 0xe142d843a18126 0x13a62a587f488df 0x174c1a980a904a5 0xd4e35c89270682) (w 0x38a282c3fd0a65 0xada04dc0630136 0x21cc47c45078bc2 0x23e2285c46d1232)))) (q (q (q (w 0x23f20c7c7c7031e 0x4740d5451f846a 0x1b2401686888357 0x141e2d885068a73) (w 0x202a201c1810805 0x1a342c284630232 0x1a8229dc80d0506 0xef447180f101aa)) (q (w 0x195c3a6875881e3 0x23d426783e5087e 0x27c0788263072e 0x196c20883bd0aaa) (w 0x204c31840f18f32 0x73c0e686570e9a 0x1a2412688e30362 0x10443cc865b01e2))) (q (q (w 0xa744a6865a81e3 0x3c432784cf829a 0x1c6431840f18aaa 0x73c0e68657130a) (w 0x14dc1ba83aa8a83 0x21fc30183fd0a66 0x1a243b385390f0e 0x1504471824d0d92)) (q (w 0x52417683cf098e 0x1554243865b00f6 0x3c4056865509e2 0xb9c42a855e86eb) (w 0x1d9c29c82a70bc2 0x142428e448783b2 0x56c35081850856 0x155447181cf02be)))))) (q (q (q (q (q (w 0xaa427889590592 0x934243837482b7 0x1954056807b02b6 0x3c61f982ed01e2) (w 0x89402c884b112d 0x155410580f10c72 0x89435081ae81e3 0x118c0b98263034e)) (q (w 0x23d448f81a307ca 0x194c27283bd072e 0x3c62aa820b01e2 0x213c0adc98d0595) (w 0x14820afc0f10aaa 0xee40c2c39312de 0x3c6078855502b6 0x3c432784cf0159))) (q (q (w 0xc8c31c40f18aaa 0x3c432780ad1302 0x195c314863082b7 0xf944b680fb0662) (w 0x26340c282cb058a 0x2441dc83970aaa 0xc8c31c80590192 0xa520d1c0f102b6)) (q (w 0x476147853b023a 0xa0c0d689950d19 0x1e843a181b10caa 0xb2c19783230c72) (w 0x15544c683b9030a 0x10e20d3c0f102b6 0x117425b84b3035a 0xdf42aa868d04ea)))) (q (q (q (w 0x1b540ab41ad8646 0xa0c4b381b10466 0x69c08280ff035a 0x284197811d0ca6) (w 0x18e402c898d0596 0x68c1dc81850646 0x4162aa80f102b6 0xcb431487a30ca5)) (q (w 0x18c43b6843b0e6e 0x41401c811d8cae 0x3c42c283230c72 0x3c612885048073) (w 0xbc423b83a905f1 0x56e41b8568820b 0x156a0c2c22b0c71 0x265a050c0a1014a))) (q (q (w 0x5c2052c25112aa 0x59431c41a3805e 0xb94174869e82cb 0x45431c41a78b0a) (w 0x195c3a6831c822b 0x13643f741ad8cb6 0x229a0d7c3c706fe 0x109421382970246)) (q (w 0xa5c35d422b8152 0xd7c12687950436 0x13ac24180a90456 0xb1611a82da852b) (w 0x21a164c1cb0319 0xd944ad408785f6 0xba622387b485b7 0xbb622686e10fe5))))) (q (q (q (q (w 0x266069809901bd 0x18e206fc7730a45 0x7bc06c4207840e 0x7be1e482aa81b3) (w 0x7b2155c4ef0ee9 0xd2c00340b18162 0x7b62a5826a800f 0x12520c7c193031d)) (q (w 0xa8c082426b88ea 0x9e1f68026820b 0x18e20e3c1c70c71 0x70431c408d811a) (w 0x7360e686388383 0x18e20e7c1cf0c71 0x10cc31c42a3886e 0xc8e21a863885f3))) (q (q (w 0x18e2116c22d0c71 0x17431c41d183a2 0x16e02d863880bb 0x18e2089c1130c71) (w 0x4fc31c416182c2 0x4f609e8638827f 0x18e2088c1110c71 0x58c31c415d82ba)) (q (w 0x4860a4812082c7 0x10f208fc149023d 0x52411243318292 0x89624c843a8293) (w 0xd7e12283c11175 0xd96279813d0855 0x225c463802d093d 0x164081870f04e2)))) (q (q (q (w 0x4f4116821c86eb 0x1bbc05f87c086fb 0xe4e11686f886ff 0xe5e0e7822d0509) (w 0x189a1e3c9b712c5 0x19c43b28341120a 0x86a212c85d053a 0xbdc1a9442b9076)) (q (w 0x210436b895303d2 0x13e41d1889311be 0x1d84392815686a7 0x1e603c86588867) (w 0xc414e894110fd 0xf4448c86a6886b 0x10de27c8387074a 0x181a21cc3b90c9d))) (q (q (w 0x97411682b10076 0x17744b8403b86ca 0x177418d88608563 0x11c419856b0bda) (w 0x262429e431b809e 0x7408f43658a7e 0x68420b8704803b 0x36a08fc4bf0152)) (q (w 0x18444c840db83be 0x61218001012a 0x1cca21dc0750ca9 0x874111824d09c2) (w 0x13cc09e8589013e 0x10f61c289b08447 0x77445a802d1215 0x40c44381090192)))))))))) (q (q (q (q (q (w 0x18222ec70f00b2 0xffc48584a10062 0x1c3c02c84c1116a 0x6e422e80950126) (w 0x322243c1030f42 0x1f12014c029005e 0x1e7c23584c10fe2 0x1dfa24ac12d1272)) (q (w 0x7040ba449f8792 0x12ce0e6827c8943 0x6d433c81990d95 0x5c00a8696896f) (w 0xb0612182c0899f 0x12064d684810945 0x1452270c5d90521 0x14164a384470a56))) (q (q (w 0x20ca284c05b0b91 0x1074306451d90ba 0x1ca4299868f0d2a 0xa92290c4f907da) (w 0x93422a42a58746 0x4b4442821b08d6 0x7c40a3821e88ab 0x51e130822903ca)) (q (w 0x14ae32a88850c85 0x14ee14e889f1275 0x10922a0c03903a9 0x17dc26382bd05de) (w 0x131e1f6829d060e 0x143424781c702e9 0x123e29e853f0506 0x119408d82930ee5)))) (q (q (q (w 0xeec1d882ca8237 0x102400f82c88527 0x138a088c11108b2 0xf439742c9813e) (w 0x205408d8009017a 0x13740f6845f092e 0x1c7c245800709b6 0xb2c19a84ef076e)) (q (w 0x1e37a826109d2 0x1b4205ec4ef028d 0x132c3eb411b845a 0x51e33b84c30682) (w 0x1da19ac1cf0505 0x12a40d8807d05c2 0x6a2170c46b0626 0x24020d4c3cb04e6))) (q (q (w 0xd412d431382f2 0xf2c276835b12ea 0x1ffc3398358806b 0x13b429e853f09b6) (w 0xdbe1b6836e84b7 0xe6c04f851112f9 0xec62c1880300aa 0x152c27483c50595)) (q (w 0xf1605b82008777 0x62209ac1990269 0x99c13e81c70382 0xf2c12d4189840e) (w 0x96e2a6836704ce 0x12821e5c2070c55 0xa0c2868409838e 0x12c39a44598a7a))))) (q (q (q (w 0x116613384588097 0x3e267800f0ed1 0xd6276883f0069 0x150c15984db06b1) (w 0x17403182e100fe 0x157401a80b90012 0x18c40e6857104ce 0x195c19483670762)) (q (w 0x96c32884ed0a4e 0x6a62a781a8806b 0xedc2a784ed08b1 0x3144084035806a) (w 0xb5421086d3037a 0x15ac2dd86e5105e 0x15428e8047073a 0xaf4008882910b6))) (w 0x194419483510f4a 0x11853a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,314474553079579449162606149637),(2,220453289377796),(3,5192928280801130319954134993076265),(6,2147663877),(7,508960087898234885),(8,8264650308410459725864),(12,1026874047126208553),(13,120955675418757),(14,774709855079800873),(15,1613965),(17,9003056068993060470933),(19,56631627087879),(20,4764893191),(21,30239321489415),(26,140203169341480),(27,4612127419023585878035),(28,16980385847),(29,574474002033391397286987530280),(30,9076694405056833142919),(31,7305658333200229924999),(33,62127104729095),(34,47831507435527),(37,62126970511365),(41,62125158744081),(45,79723788034088),(46,79723788017704),(47,22542538678277),(48,5369282601),(52,140204243296478),(58,139103723774005),(60,138552827437111),(61,139095066730551),(65,33853944789827131569438764),(66,3505268729207736336405),(67,33854018585813373099032620),(70,95118829191208),(71,14429610036),(75,234199826416320516),(76,14765154356),(77,120956010930228),(78,81923415244853),(80,213858702778372),(82,14905541237433698803765),(85,3763527634444456624148),(86,139102583046199),(88,115461003051155),(90,563017031214538760),(91,10000318516),(94,1153061708514123828),(104,38386973832958183658029077),(108,16980074643),(109,8194407950801503369574346645790775),(110,16980336855),(111,76473561164708686467727524),(115,9335137965575863828625),(116,120960239263889),(117,314474552969038610054706028588),(118,113812205420694),(120,572024226576769071),(121,1098979476094877748),(130,572025879065714767),(131,563012082606710829),(132,55528894136325),(134,88255274414892394825711620),(135,101166680678452),(136,1085495068914458664),(137,90718635196456),(138,125905154768936),(139,1148550411701772471),(140,125905692565556),(141,132506252140584),(142,134156525895721),(143,463925193283657781),(144,1026915284114505769),(153,60480052191239),(154,33549831559837081724575750),(155,1153061708313092311),(156,27204041017110589860069415),(157,139104395952301),(158,127005875298344),(159,127004801294376),(160,4685756755037546512428),(162,833265998501306502),(163,31133308234818612279812137),(164,101717039816745),(166,69825901289527),(173,14942434725583399936070),(174,101715899654184),(175,1139543211975827509),(176,128105520898088),(177,8560118009300832780328),(178,8560118009300698333224),(181,37782953708079925550268453),(182,567488191557648428),(184,3173083187703512612868),(189,4686035973815725793318),(194,125906362728488),(195,495452590638030889),(196,17113186344),(197,73752924623212613851259028),(199,69825900978223),(200,572013781216280623),(203,1787959292192882711),(205,135256105214078),(207,68725651234869),(208,47834259308599),(209,3173159765939943784452),(211,140204712763444),(212,1148549861476065463),(213,9003042530151397105716),(214,1144046262183272496),(215,9408924972660920344783),(224,11879702568),(226,16174760113),(227,11879686184),(230,11879456808),(231,16174686248),(232,132503030603816),(233,17114734737),(234,16980385846),(240,3209981195395692404740),(241,33853944789819433645621292),(242,12282388532),(243,12550823988),(244,69825297080375),(246,9408924968811555643564),(247,118761685901447),(248,140200014569524),(256,101166076821556),(257,16443547700),(258,1098979476094623796),(259,12415565864),(260,1108011409998159889),(263,4685981958108189401125),(266,463904850171043881),(270,855785096552431766),(272,9076626847213527859350),(273,69822255308792517060386856),(274,1099004210743418897),(275,118209782366374),(276,12416639028),(277,74357719601440902301278263),(278,12416639016),(279,124806919127092),(280,1153060605579632692),(286,53332153065480),(288,124807321968794),(291,38387527302855832113430532),(293,572024229395554366),(298,567488191758975020),(299,9076870067984168173734),(300,122060220588186),(302,12819292332),(306,139100503048244),(308,134152700854324),(309,38388006967750691788636218),(310,1040453574210543748),(311,51682885484599),(312,55528894357545),(315,167681563672652),(316,53332421566486),(319,314474553005990655443782287404),(326,12282363956),(327,1139543212245155892),(329,9445881510652964077758),(330,77077913376038259933241399),(332,1842020079907446816),(337,132506789388328),(338,572013784035155975),(341,140754602909879),(344,1837523628246237188),(347,12027736550504988786756),(352,68723436593172),(354,69826370838587),(355,224306412503116),(356,633902378359595138741388894278),(360,51132458631176),(365,4686031508153813434415),(370,140204712886324),(371,216057591799814),(372,4686036006804967260237),(373,1130522268155822230),(374,563017030543646797),(375,56630687965263),(376,69827377635407),(377,56629546967087),(380,128108608659496),(382,572019281593229374),(383,69826572378191),(384,69825901371471),(385,423386197420032007),(386,309519165554809363059863339014),(387,463924643527835657),(388,77078245480472634096861318),(389,1085494519158989007),(390,2029371555881054167044),(391,140204712779959),(392,3800434650984621899785),(393,62127776178221),(394,72846562295392469364818062),(397,34155844158293768698740745),(398,62129789739056),(399,572024229395554336),(401,132506789404712),(403,508967237811183693),(408,131957033566249),(410,140753663148072),(411,132506252140596),(412,1085480221950484616),(413,125906900672564),(419,1751949738842415122),(423,1967626491485306554722645574828038),(424,508963389251969103),(425,38388006963242143553609783),(426,67625804152854),(429,999917878962077846),(431,4686035973815725793288),(432,130300450308196),(433,33539064520726),(434,77380661402826375878394028),(439,53882311630898),(440,4612240023311276949550),(442,37782658343973372821651460),(444,141295700902000),(445,122610379243724),(446,1040435979809374248),(447,4612140912229879193633),(454,562979093835259945),(455,3541923490836615577604),(456,8449626711987856973876),(457,12282363944),(458,15101305038),(459,1153054008510177320),(460,314470621930798349222781698064),(464,1787958190533558276),(470,567510184340676663),(471,56631425687559),(472,118761685000209),(473,9335083949869669654580),(474,15053106167432971141196),(477,9408947495606456778942),(480,490921499461754888),(481,37480722248671019093557292),(482,101166076706868),(483,314474551234900538742249209876),(485,140202832461864),(486,17114734799),(496,140203907621079),(497,110016861775403971802210345),(499,16980517048),(500,69825095983126),(501,17181311039),(503,213861857525859),(507,6510116881),(510,61026586763311),(512,60480052510807),(513,55529901105197),(514,9003096605238333579460),(515,279805279438555332391464910852),(516,12483698728),(517,609138438938087785239549386760),(518,572019281996038231),(519,314455812589526081664652034054),(525,34156213048129349400985616),(526,56631426015279),(529,1085491220154384592),(530,311994743623349229471994052612),(532,38388006891177951707627582),(533,77380660794765648184262678),(534,68726255362056),(536,69827377618952),(537,16624648697280140457164808),(538,215423027224516386889220145170),(539,2576175538829316989266697464004652),(540,15101321302),(541,139095066730549),(542,314474552489441286783238594613),(549,1787959289978093572),(553,59380540940324),(554,633902378211998641762074959894),(557,270245117720600596),(558,3726485526409218695188),(563,55617339782623201728381015),(564,633901471333153050184327495884),(567,14499703845221684592716),(568,508963388110790697),(573,572025878662996015),(575,311994743918447590107106361362),(576,20937876514619975096159613612529664041),(579,4169419053911094222889),(580,9335178535359664062669),(582,563003285842878544),(583,77380661402826375878393896),(586,631424986090592553798444965929),(591,968387732090044561),(594,572025879736991852),(595,4169450593401734242312),(598,140204578291884),(599,9445818464106941358256),(601,104465953857576),(602,3221561382),(603,4612194980714175127593),(611,38085775508339036284182582),(613,29140413915141),(614,4169324478868675223593),(615,37936842579973),(617,2576175541549400078894363406999606),(618,1085491219885859020),(619,999917878962077875),(623,17114734823),(624,1787984032748314628),(627,309501634506904309066553769988),(628,1148550411231813822),(635,1139543212379906212),(637,68725852823612),(641,140753663148177),(642,170161456479554950114239618792342096896044),(643,30830929201459865328386116),(644,792713258406567976),(645,572019281995890735),(648,999917878961684551),(649,1153060609002873019),(653,563000534513369133),(654,218259971039241),(655,558480992504234028),(656,314474552710833739215743172652),(658,56631157776406),(660,2662693),(661,1035927977235652630),(662,62129789829217),(668,34088551882759),(669,9445881440274957656105),(672,2072801),(674,238717171549937702),(685,213856219611140),(687,216055242866692),(688,218254266122244),(689,3542202753600629358668),(690,213858904293420),(691,222652312633348),(692,1824027674583752780),(693,224851335888900),(694,1751951388109856789),(695,1783495277937418316),(696,14967038078),(697,906210194089666827543604756526),(698,56630218186820),(699,563012082606932016),(700,2662705),(701,2751725590),(703,3186967),(704,3252503),(705,6510329873),(707,56631426277455),(710,74357129229057795259891720),(714,3318049),(715,3350817),(717,3219749),(718,30225285519868054475153412),(720,16949604191293171962596845208933040134),(722,3252519),(724,140202833838288),(725,216057927548972),(726,213861052039244),(727,217707194990636),(729,222105241501740),(730,224854020571180),(734,68726725247067),(736,3350833),(737,220458121805900),(739,120956010938389),(746,53329065590801),(748,3252549),(749,3318085),(751,3187015),(753,3252551),(754,4686035995257410584622),(756,222657145061452),(757,1801489334743490578),(758,217709342736460),(759,218259904036963),(760,224307217989731),(761,216060880781411),(762,222108194734179),(763,68726255534157),(765,504463087085592613),(766,3318109),(768,4169419075903608242180),(770,3318111),(772,255033179546539802133392408580),(773,3285359),(775,18135842856281024290144260),(776,18135842856281025699545094),(778,32989040254996),(781,30240126795781),(784,1787976885586771972),(789,17114603704),(790,454896551270432809),(791,70126220757660545743331415),(794,571983915489803971482922762327),(795,32439150084116),(798,727939572700690847966047551493),(799,563017031214342189),(828,563012083211083824),(829,69827377741886),(830,1071984270166614182),(831,47832447057940),(833,4685981960860659458085),(834,8523224525002509566087),(835,2535603286540910613948541442342918),(836,34088551882774),(837,572025878461775924),(838,1564844),(841,69826370822199),(842,69827377872990),(843,30240126828564),(845,218256615055366),(846,69827377872958),(851,3320765255823988736044),(853,572025879736934494),(854,14429904948),(855,68726725288027),(856,69825498669118),(858,140750240563345),(859,572019281996062807),(860,33854018585810625662386222),(862,31133160660864922755940356),(863,255033179546553311831286497284),(864,32989040255012),(865,563012082606768164),(866,572010484829143110),(867,4501460462632102674469),(868,34088551882790),(869,454892702644117542),(870,2617507847),(871,69827377856604),(873,62128917282848),(876,122058542899350),(877,53329065574417),(878,4698177577),(880,68727664648261),(881,1002769818758124531896023425045),(883,62128917102600),(884,62128917102633),(885,120958158512268),(886,60480052543575),(888,1062946280693858449),(890,140202833830071),(891,69825297104947),(893,12752191537),(894,30829932870091758138081284),(895,3691249671),(896,628947897750361596845895303334),(898,30240126844950),(899,572025879736918108),(900,29139205685253),(901,37781145733485025370161193),(903,55528894308390),(904,1062957825767350436),(906,495452589698629654),(907,140204713033911),(909,572024230469492830),(910,120957890101393),(912,140204511772897),(913,4685981960860659916841),(915,563009333156831302),(916,38387490413869084560539692),(917,6789226047682825166935),(918,17181843640),(924,17181376657),(925,56631627538470),(926,56630687752199),(927,999917327058567313),(928,563017031214661709),(929,56628540153892),(930,110621398517234025747955790),(931,1148519072331612326),(932,56631157776422),(934,131956831412335),(935,56630687973398),(936,572025879736860751),(939,8892371100950437871782),(942,139104395657399),(943,97316846575758),(944,26391030702085),(945,572019282331623472),(947,4161200147),(948,62128917086216),(949,62128917299232),(952,9076838540037124833391),(955,62128917086249),(956,62129319985231),(957,563000534983155732),(958,31131979875570177766735876),(960,1148544913069760644),(961,572025878931587117),(962,12483698833),(963,218256749289476),(964,828759096983265374),(965,119860458823823),(966,2751725588),(967,932341889620869256),(968,12818825270),(970,47833453936695),(971,140754468757724),(972,17114833111),(973,558497487125069900),(974,37480279495282555114586144),(976,3221561380),(977,4169419068205819101221),(978,56630687957060),(979,69822679752751),(980,47832447131655),(981,571987392802971689),(984,1008928376751702166),(985,4612077863484497764393),(987,563003834994483255),(988,572025879736918076),(990,274751466596843564),(991,563017029805056045),(992,4612140912229879193622),(993,9298240000217834774704),(995,69827176046639),(996,55617339782629798798172247),(997,572019281391910959),(998,633898146602546530435076145214),(999,62128917299292),(1000,3689754181594427990020),(1001,572013781216305193),(1002,178676478173188),(1003,3468393257657849970692),(1004,234198726703366148),(1005,104466088394897),(1006,7583858705),(1007,4575067280097163911190),(1008,4132331908230449299472),(1009,140204712927415),(1013,30830781591473526803578884),(1019,1459221260285812740),(1021,1153061708313141438),(1022,96114288681857373186736174),(1024,9076838537839242788999),(1025,6509740049),(1027,12349472940),(1028,572025879736934462),(1030,139104396026033),(1032,29140346839060),(1034,128108541542441),(1035,88859811125191751070040070),(1037,572024229395554372),(1038,8523251547150365376678),(1039,508966136889843753),(1040,1837528577726980174),(1041,9408924972660920205478),(1042,38386715538020300621275180),(1043,118478530806414892184436742),(1045,139104396083420),(1047,123314603001751481291939888),(1048,391858251249393671),(1049,26642366473),(1051,69827377602630),(1052,3320801288470640820242),(1054,9261373532570748764310),(1057,463901001746030614),(1059,572010484829118496),(1060,1044962114592628775),(1062,122603130593312),(1063,16980517069),(1064,140753663090740),(1065,3557064723),(1066,454892702778163205),(1067,56627600588807),(1068,16443228347),(1070,6912925715),(1071,118478493705750165850341382),(1073,47832446959624),(1075,4649011904371877331020),(1076,62129185644621),(1077,47832447107091),(1078,51682885427238),(1079,1153054010859307213),(1080,53332421533776),(1081,62127776063527),(1082,1801492083522560018),(1084,38386900045993434027507756),(1085,123709689569425),(1087,30829305680793252013326340),(1088,30225359338372845508296710),(1089,571990141984759834),(1091,454892702778335252),(1092,432396697558696012),(1093,572024230469533775),(1094,13503521126143398363185),(1095,47832917008437),(1096,69825498677327),(1097,572025878663061566),(1099,454892702644117512),(1100,47832447131668),(1101,463901001410486280),(1102,3691151367),(1104,13429734148748914237484),(1108,47833453879334),(1109,2535603291982183741980529763196974),(1110,463918594066391081),(1113,118209849516198),(1116,4612194981816908029993),(1117,69827377856572),(1118,38388006882153158119112748),(1119,572019281593335895),(1120,255033179546553315131432206357),(1121,563003286044237904),(1122,3320765255823652986886),(1123,68723436593188),(1124,572024229798355023),(1125,310776963134562310),(1126,69825901322327),(1127,53331481591816),(1128,222657547345936),(1129,3542036096222341898256),(1130,62127776047141),(1131,5369266217),(1132,283753167957860360),(1133,140204511600855),(1134,68726725271643),(1136,68726724976693),(1138,55531847393350),(1140,62129789599789),(1141,2287643987311497232388),(1142,47832446869511),(1143,30829748429675369062522886),(1144,563017031214809165),(1145,62125561405457),(1147,572013783833829438),(1149,4685981958111276490793),(1150,558479892791279660),(1151,68725986926624),(1154,15089900570890291265540),(1155,69827377619015),(1156,436896996302069777),(1158,56631157776435),(1159,463918595073040425),(1160,68726724984891),(1161,172884213875406017351012975592468742856750),(1163,558479892791304238),(1164,572024230469304367),(1165,309521885379608566890307633196),(1166,139104396026076),(1168,441397847553171506),(1169,43985028784149),(1170,62129655373895),(1173,69825297096763),(1174,302088200883787143912926838834),(1175,1783487578738401321),(1176,37480722248671019093499948),(1177,140204712902839),(1178,9445881521099398504638),(1179,1153061709118423223),(1181,77380661294669605875671081),(1182,69827377741871),(1184,3556950021),(1186,69827377356839),(1187,237713202851774116047855476780),(1190,9445881440274957778999),(1191,314474553079768623989408776268),(1192,120957957210257),(1194,572025875844210733),(1195,2576175538829280073252304631316526),(1197,572024230469156911),(1199,120956212355206),(1200,572024230469533743),(1201,283758665985802284),(1202,88255274419400942389723140),(1203,139104395706554),(1205,1112515566226948150),(1208,1459221259547115524),(1209,26391030841351),(1211,567488191758958631),(1212,558479892791279653),(1213,558480992504234021),(1215,60480052453383),(1216,56630687752233),(1217,2147647505),(1218,1179657),(1219,508967235126427693),(1221,1134986279256858657),(1223,1013423728363749521),(1224,38388006967722100727808006),(1225,9999400968),(1229,29139809861637),(1231,1153061699252314167),(1232,224853684822022),(1233,4575229431126910681120),(1234,56630687858729),(1235,38387195238944507204919318),(1236,11878604836),(1237,855785091854352464),(1238,563012081197359145),(1240,314474552489441285133971152949),(1241,110621398472192531379216462),(1243,572025875709927444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715843,get4 s2715843 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715843 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2534321822d050d 0x4432b81cf0a9a 0xd432a864f053a 0x88425682c88023) (w 0x98414281c70382 0x2534321822d09de 0x1954327829d0a9e 0x194a008c0350022)) (q (w 0x1d1c0c281230e76 0xc4212dc20703ca 0xd443d282bd0dc2 0x11fa142c29d0652) (w 0xd5c32c828505f6 0x152442e827906aa 0x22a4098899f0e2a 0xa7412d86430152))) (q (q (w 0x149c32a864f0ca2 0x441e58011006a 0xd60cb80c68023 0x1a5c16082450b39) (w 0xb7c19e41318c2a 0x19403f878f031a 0x3c194840680cb 0x4dc0d782ca831b)) (q (w 0x80209bc4830a9a 0xbe408a82030046 0x4da011c20707e2 0x15342418323095e) (w 0x2e401f4137839e 0xfe157813f00b6 0x41c25181930379 0xadc14884410aee)))) (q (q (q (w 0x17a42ec85e30b7e 0x18c2083c3290bda 0x87404f88030966 0x44116813d04c2) (w 0x35403281748327 0xb744af80e10042 0x1fc03b833d00da 0x1e04031805d0f1e)) (q (w 0xec431881cd007e 0x86328801106ce 0xf4c28c87bf12ed 0x20c418180cb0976) (w 0x1c140ca887f11da 0x223c32c80950126 0x193c03a80ab0152 0x64c32181d90042))) (q (q (w 0x194400884110a4e 0x19600881370043 0x440108323022d 0x1c1418186fc80db) (w 0x223c1cd80950126 0x76414a80ab0152 0x194327806d0c86 0x4401083230822)) (q (w 0x19601c86428043 0x13ac1df8267091d 0x62401080110a9e 0x8609789728023) (w 0x27c14b883d0a79 0x854421893b049a 0xa5c24a406d89da 0x13b41ae835b09b6))))) (q (q (q (q (w 0x3860a4862a80ef 0x1de421809f00ed 0x1eda08bc31304a9 0x6d418e412f8be2) (w 0x6260d887c2826f 0x21220c9c26706c9 0x12d403084a90662 0x65e0dd832d0412)) (q (w 0x6be08c84630de1 0x19441b385110dd1 0x149c2b880bb042b 0x87632180110cae) (w 0x6a610e81a90c85 0x4ac2b5833f025d 0x1c14049835902da 0x32414b87c10d12))) (q (q (w 0x1ba403b809f099a 0xd9c10a832900b2 0x764265838d09da 0x1e6432c85710352) (w 0x149c00886570ca2 0x24426b81aa80ef 0x2cc06482970012 0x164374809f0172)) (q (w 0x15c41018367042a 0x19441a680770032 0x1de29380110cae 0x28406085990219) (w 0x1ad408e405f80be 0x236c13384c90a1a 0x1de00880770a9e 0x12dc22089251155)))) (q (q (q (w 0x124c0d282828167 0x1d438b830f0a92 0x190c03b864f04c2 0x21cc2468138825f) (w 0xdc2ad41398652 0xa442eb856507de 0x12d40aa81b50202 0x26b402c81390e1e)) (q (w 0xde14f829d0652 0x111c47084a70901 0x235c11e829d006e 0x196419480590dd2) (w 0x194432b8527025e 0xde03b864f0022 0xe340b682330fb5 0x10ec31881250cb2))) (q (q (w 0x22b4484824d0e0a 0x7640a4888f0152 0x4429380370416 0xde03b86510c9e) (w 0xc3c0d3837b05c9 0x4be32c80371266 0x18c42a482670461 0x196409786431212)) (q (w 0x1dc01b86510c9e 0x8a4100412f8022 0x3ec0c481528273 0x87c09180b70272) (w 0x794130822903e2 0xdc097850f09de 0xf4c3a041398022 0x13418286bd097a)))))) (q (q (q (q (q (w 0x243c436886b0432 0x9e4096873d1136 0xd0c49641898152 0x49418682d706e2) (w 0x12ac3b087d9047a 0x12d446b89ad0aee 0xca444c80590f52 0x62401b80a904f2)) (q (w 0x194409781390c86 0x4432b80770c9e 0x8640ef816c8313 0x111c49641a58436) (w 0xd0c361891109fa 0x23ac3ec811702da 0x8f415f801503c2 0x4ac09682790652))) (q (q (w 0x52c0a78863034a 0x6240da81b9034a 0x4bc09c86430152 0x195c2938651006e) (w 0xde03b864f0022 0x196401b80650fc6 0x24dc28686b480cb 0x47413080370a9e)) (q (w 0x13bc1df87210992 0x45e00880370c86 0xdc08b820b01c1 0x1d8443140e18022) (w 0xb8c1c8411d809a 0xa4c1f885a90326 0x14ac329831709d6 0x1fec23586790952)))) (q (q (q (w 0x2a410580e1077e 0x193c03281170a9e 0xdc008865700ee 0x18742b940e1849a) (w 0x157c0b38449025a 0x23ac10d82f50062 0x3843ca826f0ece 0x195c0328527023a)) (q (w 0x193c08b80a90022 0x153c1f5406580ee 0x38601b80650362 0x23ac0ef88d30019) (w 0x6ec0dc80e1042e 0x45c0548065036a 0x1dc3278037079e 0xeea006c0110cae))) (q (q (w 0x72c003403790de 0x196139864a800f 0x1de28c81810a29 0xda070c44b0b5d) (w 0xde277854b04e6 0x13bc00685270335 0x16411e8146822f 0x195400680690736)) (q (w 0x2144166864f0022 0x45c1e682ab0596 0x1944006854d09de 0x149c2b8806c80d3) (w 0x1b6c0e9863080db 0x641f9845500be 0x15341a684ed00da 0x1b6008812d001a))))) (q (q (q (q (w 0x190c036853b0c9d 0x342a6865500d2 0x3426f86510022 0x1b61f0800c80d3) (w 0x2a4436842b0a55 0x190c096806d0c9e 0x4432a800d0a9a 0x1c0f6406d80d2)) (q (w 0xe6c43740078a9a 0xa7403082ef028e 0xb3405e80070c9e 0x98437a84e90596) (w 0x342a6865500da 0x1fea003c0690022 0x1c241854d04ce 0x260a003c069001a))) (q (q (w 0x14e40c6401181ee 0xaea034c7670d92 0x1e741ef406d9066 0x45e3c38704817b) (w 0x4760b4808311c1 0x196a097c13d1045 0x11c4c84139800e 0x18fc26884370b1a)) (q (w 0x35c32c838109f2 0xe0c194834901ba 0x1b4c3b5836b0736 0x17041d881bc8297) (w 0x63c29688e91042 0x1c0d686550e9a 0x1dac1d286d30652 0x11c0c68704829f)))) (q (q (q (w 0x31c06586430126 0xaa41ad809f0176 0x52c165814f0822 0xf3c1b3876b0736) (w 0x41a0a5c6570272 0x2f413683b10016 0x4e40a783a50822 0x1dac369839b06d6)) (q (w 0x52c166834d0652 0x2e32b83cf06ce 0x1852083c3690595 0x1f20a5c69712f2) (w 0x74403e414f8f16 0x1044c2806f0666 0x37416688cf0596 0xd2037c6590f36))) (q (q (w 0x190c37f861b0742 0x23fc2b781cf0726 0x53a03ec0070cb6 0x2c4321414f8672) (w 0x2404887870696 0x17406680cb0e12 0x7440a7804100b6 0xcac19086310ade)) (q (w 0x1bc06e83df062e 0xe941cf807d0cb2 0x106003800b0cb6 0x196202ec5530a05) (w 0x3a4321805d087a 0x18c41c181d10726 0x160c1ed83170632 0x1c32d804107ba))))))) (q (q (q (q (q (q (w 0xccc165400b8016 0x1060e88339029e 0x1be12883fd0a6d 0x71c0e080bb0441) (w 0x1f627a825f04fa 0x2c6126852f1355 0x10f4074c5c70295 0x106c3a68473007e)) (q (w 0x7a41c186310cae 0xfe003865b00de 0x3a406e805b0081 0x7341c986430cb2) (w 0x1e1c023881681d3 0xbdc2d184cf057a 0x26c42d585af1036 0xe144aa869504fe))) (q (q (w 0x1bc01f80e909f2 0xe0c1eb83d303d2 0x190c0ec80070cb6 0x3dc31881cd0726) (w 0x1a62368068807f 0x1a2037c693049e 0x1e9c20d40698a5e 0x1a603780690952)) (q (w 0x1040ae80e70d19 0x73406e83e700ba 0x13c062813080df 0x1a9c370844d057e) (w 0x1b3c0cf895501e2 0x195c037865909f2 0x190c1ea839f00d2 0x3dc31881cd0726)))) (q (q (q (w 0x1c32d803f1122 0x12c40b0804080d3 0x26c421f846b06d2 0x196436787890d2a) (w 0xc5c194865700de 0xfc448806907b2 0x18c40e683930c86 0x2c003865b01ee)) (q (w 0xfe09e88b28017 0x37416583c90e7d 0x23f2034c46108c6 0x7406f406f858a) (w 0x38c26c801f0316 0x3b200ec4e50a46 0x213c4b382cb01aa 0x11d409b401f81ba))) (q (q (w 0x7ec4bd81fc81ab 0x48c0dc854481bf 0x75c0ed822712c6 0x196c06a864301be) (w 0x23f2071c00b000e 0x14430781510c6e 0x1da440f84ab0092 0xbf43cd82d505b2)) (q (w 0xca428780e30d62 0x2c003865b01aa 0x10dc3a886a68093 0x26dc1c383850582) (w 0x196c06a80490cb2 0x18c2024c00b000e 0x13d4104801d00d2 0xc4c28f401d8cae))))) (q (q (q (q (w 0x7432984870c5a 0x195c06a83290c86 0x143c00580070cb6 0x1ac417e879a803b) (w 0x1c32d850f003a 0x2443bb82d50706 0x7600586570092 0x175c37489070b59)) (q (w 0x258c47084410522 0x19ec1cd821480a3 0xe144d680bb00a2 0xb5400a801d0cb2) (w 0xca406a80490eee 0x196c00583cf0cae 0xb1200ac643000e 0x6dc14b88fd0ee2))) (q (q (w 0xaf40fc81230366 0x1954260815502b2 0x114c1ff80570656 0x1e5c02e81030c62) (w 0x154c12e843f06c2 0x1264287813b1056 0x12616083c6803b 0x1240ca87c70969)) (q (w 0xf4c3c6404989f2 0x206a024c0490cf6 0x40404185db0522 0xf8c463862d0c2e) (w 0x5a40ed88e10486 0x1461c2838709f2 0x5ec0eb8123044d 0x7dc28b4057871a)))) (q (q (q (w 0x1f1c36581530106 0x15c4b1847b032a 0x196c27c86430016 0x1d84148405d800e) (w 0x22340cc82b70d96 0x16cc2ec85e30e52 0x15a42b780570c4a 0x19ec34e824b07a2)) (q (w 0xe14024805100ba 0x7432c84f9070e 0x2c1a680150932 0x190c27a80070cb6) (w 0x91435340158706 0x116a00ec6150582 0xa844624049848a 0x98c14140578536))) (q (q (w 0x1a600b829080bb 0x1bac4a880630139 0x1f6c13e817301b2 0x3662788800813b) (w 0xa44034809503f9 0xfe116803e80d3 0x70c0e4827b0441 0x18c1f2801b00fe)) (q (w 0x18e116807c8037 0x1f612182450b5d 0x7a03fc7e102ad 0x15d200fc25f0176) (w 0x1a3414040e38632 0x55a073c287038e 0xea074c129031e 0x1c04213816f0922)))))) (q (q (q (q (q (w 0xfc417c84f3027a 0x3b607c82988077 0x25430a82c104a5 0x173c49e867b0fae) (w 0x24f44b141298b86 0x1a3209bc3a70cf6 0x9d436c413b8e3a 0xefc01b414f838a)) (q (w 0x18fc02b8610806f 0xca423884f9073e 0xe8c4d341518542 0x5760cc841e82a7) (w 0x25c2068c0d10155 0x23bc08b41618062 0x34432741178b5e 0x59e328865b0016))) (q (q (w 0x1a2406787870b15 0x7a4127823f073e 0x24c36080130a02 0x15ba067c1d903f6) (w 0x193a0b6c787119e 0x196c0a6816f8016 0x18240bf868282e7 0x1b040fd80130126)) (q (w 0x6440a5417b83b2 0x5fe236869303b2 0x23c422080690fb9 0x5fc27c84a501f2) (w 0x16542d785d9006a 0x64423686930b66 0x6442d7869b03b2 0x11b4349813303b2)))) (q (q (q (w 0x5fe0bc89868267 0x644349817b0266 0x5cc332866908da 0x2ba0b3c16703b2) (w 0xe8c06482bd0052 0x7ec0ee86f71066 0x20ba0b9c5810652 0x233c3b480f7037a)) (q (w 0x17a40b980931066 0x258c2db86b105fa 0x16bc2d985b50aca 0x200c0de84aa82e7) (w 0xca415b817107f6 0x5ee2af85e10b72 0x192c336822d0445 0x22020c0c43b0746))) (q (q (w 0x24c0fc801302f6 0x21c41a3418983f6 0x42c2cc83ef098a 0x6f443882768317) (w 0xfec1fc84ab098a 0xaf401788030516 0x62c0c480470ed2 0x7e40fd80130126)) (q (w 0xca40b9850103b6 0x11cc1d28530805f 0x230c1c381288313 0xbc1d188bf0302) (w 0xca40b985010312 0x220419382c6805f 0x24c0fc80130ad6 0xfec498401383f6))))) (q (q (q (q (w 0x7e400980470ed2 0xe7c1d284bd09f2 0x11d43e589190a5a 0x1972017c329005e) (w 0x2c32f86450076 0x2c22283fe8017 0x12f4260863f0302 0xca401788d503f2)) (q (w 0x13c00b8768805f 0x6f42e085e68077 0x110c47284ab054e 0x11d41948983017a) (w 0x224363412988e6 0xada0c5c0c90ed2 0x16fc2f181bd0f46 0x22c43485e90bda))) (q (q (w 0x4a407b818b0186 0x11cc23a832902f6 0xaf2045c1fd0076 0x2a014c0470052) (w 0x8dc11c86b10116 0x60447e8501046a 0xca4014802f0626 0x246c15b402988ea)) (q (w 0x258c2f186b11126 0xa427c824300fa 0xbc189847508e6 0x177c15b40298652) (w 0xf0c08582d70b32 0xc9c1fd85068117 0x12f40fe803b0116 0x1f2c48c839f074a)))) (q (q (q (w 0xca4189818111fa 0x258a01dc2c50a5a 0x22e27c869d1232 0xc4c01482c50076) (w 0x6f2014c329005e 0x15441984ab0b76 0x1b4c05e88cf05b2 0xfd4255403b8652)) (q (w 0x2142df84c5037a 0x2c3b4828b0bd2 0x1ac401d80c501ee 0x23f428082351256) (w 0x24c19483130302 0x11d4017802903e6 0x2d4353400b88e6 0x1f44b188330d62))) (q (q (w 0x11cc00584f90486 0xca4017831308ea 0xada005c0290126 0xe942b485df05ae) (w 0x9243e585c50b96 0xca4189818111fa 0x2c29682c50116 0x2e194802f0626)) (q (w 0x143c014c55901cd 0x198201dc22d005f 0x192401d8181007e 0x2e0b3800b0cd6) (w 0x19d403a803f0cc5 0x1934337822d005e 0xaf2005c00b02ce 0x4a017c2a1008e)))))))) (q (q (q (q (q (q (q (w 0x76c38d88c9073e 0x23a428581730a02 0x4e194802f08da 0xb1447e89631011) (w 0x11b428588e90026 0x18c33040138652 0x4c324822d0e56 0x19440b3800b0cb6)) (q (w 0x15ec0b6876a8017 0x3dc318401380b2 0x1faa017c00f0026 0xe9405885390ece) (w 0x2544131809c8077 0x7a41c1814b0122 0x1ba4017803b0f9e 0x1ec00780d50652))) (q (q (w 0x156439c898a805f 0x2c0078013005e 0xee067870a805f 0xdfc01d84e100f9) (w 0x4c01784f9016a 0x35402c8769001e 0x2c0a486430016 0x4e05d87b0801f)) (q (w 0x4c1cd80150f9d 0x4e10586e9052e 0x193a00ac92b11f9 0x2c32c843b0026) (w 0x43e84013801e 0xe144b180b30003 0x3543b487cf0cf6 0x16405a8329135a)))) (q (q (q (w 0xbe374890709f2 0xe7c05980010d4d 0x26b405a8907005e 0x3c105801309f2) (w 0x1643b483290dd2 0x632d800b01aa 0xf741c583191365 0x17fc313856f07b6)) (q (w 0x1bfc46789a10f0e 0x132c02c878d0af6 0x432b400f83b2 0x1f3c27f879a8003) (w 0xb5c374829b0e36 0x1643b4846d0a5a 0x76c162862c8027 0x4c1cf86a70786))) (q (q (w 0x11b429688e905ae 0x16419484710ed2 0x4e32d86e90536 0xba44b1823502a1) (w 0x1ba43e988090d56 0x196c19489ad08e2 0x195c00580010026 0x5840aa40018ca2)) (q (w 0x16cc0fb85db0ace 0x256a005c19f0a32 0x2502009c1b511b2 0x217a001c003015e) (w 0x2ac05486ff05ce 0x18fc282402f83b2 0x14941aa87790682 0x2a4447811f0342))))) (q (q (q (q (w 0x34000403b853a 0x1d6278896a8003 0x1f632c85410001 0x186c0788991022d) (w 0x21627c863f0dfe 0x1654267804b01f1 0xb0444e85b3022e 0x12e27c80f112aa)) (q (w 0x294018804311a1 0x2fc382821710fe 0x3c402580950126 0x45a021c1d909f2) (w 0x12e30a889d048a 0x190a031c0630c8d 0x21401fc063007e 0xfa031c65b00fa))) (q (q (w 0x41e780630086 0xfe327865b00fa 0x17e42f8836f0711 0x76437f80a11342) (w 0x5c4012895e80c7 0x18c4005838300c6 0x824009863f016a 0x195432984f909e2)) (q (w 0x24404983750cb6 0xf3c4cd878d0196 0xb04070406380b2 0x139c095840e810b) (w 0x24c05f8705042e 0x2160ec84cb010a 0x1ac004887b0035 0x3d406980d7072a)))) (q (q (q (w 0x97c12c8631131e 0x190c21c81970176 0x21400080750caa 0x16427c80130c7e) (w 0x5540fa836e8037 0x17f44b880310712 0x16cc2ec85ef0ac2 0x2c04980590b5e)) (q (w 0x24c02c80b50c7e 0x18c00d865a8063 0x193c01f807d0002 0xfe2a086588037) (w 0x5fc408820f03fd 0x142c15a82f280c7 0xb04066813312c6 0x1d627c863f1012))) (q (q (w 0x15c178831b0579 0x13e447886ab0ac6 0x24c23684a50882 0xad40b880ca8117) (w 0x258c28582f30542 0x4cc04584fb0486 0x202403a80950126 0x1d627c863f0d56)) (q (w 0x166c2bf80030215 0x3e40fe85910b1e 0xbcc19684c10542 0x4cc4b1850b083a) (w 0x110427c863f1012 0xb0403a846d094a 0xcb4150838e8007 0x90c4b1850b05e6)))))) (q (q (q (q (q (w 0x254049808b09f6 0x18fc03a81330006 0x196c40486ab09f2 0x6c00083cf00fa) (w 0x18e23680628007 0x2a03ac2c112c5 0x254049808b06d6 0x13e431f801300ea)) (q (w 0x16440486ab0fa6 0xc03e865b1172 0x3400d8001079e 0x1543ed86328007) (w 0x207404f81eb0192 0x4f4116825f06fa 0x10ec32a80ab0c96 0x18f42b0401b8006))) (q (q (w 0x65c2d040558b4a 0x32432580a309e6 0x1643c68899008a 0xf3c21d86550036) (w 0x19d200dc0030002 0x258a03ac039029a 0x7ec16d8533058a 0x103403184c10972)) (q (w 0x6c03a865b08da 0x6e0018001079e 0x87c13e81eb0811 0x13cc09e822d04be) (w 0x2ac32a864300c7 0x3e447984b480eb 0x1542c985af125e 0x226402280c90146)))) (q (q (q (w 0x1d402c878d0092 0x258a022c2c1079e 0xb0440489b705e6 0x11401d829d0cb6) (w 0xc000801b079e 0xee21d86588037 0x30415840458006 0x1adc4bf87151342)) (q (w 0x196c022829d08da 0x11600d80950006 0xaea017c043005d 0x10e3e885ed0c42) (w 0xfa409b80a71321 0x10a02ac4f90c7e 0x111c4b04075816a 0x20cc4c885ed0b5e))) (q (q (w 0x1f627c863f008e 0x1f405a894f00e9 0xbfc27c802f00aa 0x76c2fa836e805f) (w 0x2c03a80310dc6 0x18fc17f8093012a 0x13e402c80b50026 0x180446e88aa8063)) (q (w 0x2d4018844106ea 0x25401780590026 0x196c17f84f90126 0xf3c001801b008a) (w 0xc6c03a40018002 0xbfc35b88cd106e 0x25c2017c29d09f2 0xbc32d40318faa))))) (q (q (q (q (w 0x25404980450002 0x600680030036 0x195a001c0c10061 0x1eac04240018002) (w 0x19ec043869c801b 0xc9415c401b92c6 0xf8a017c6e101f2 0x1ecc4d0819f0c32)) (q (w 0x1a1a018c8990f52 0x55c0fb81f5024e 0x24f43e383a90f42 0x11627c809300b2) (w 0xf8c16c86e30c2d 0x164005801b11c2 0x13e404980950062 0x21e4123400b808a))) (q (q (w 0x40c1ba842d118e 0x164022835f0016 0x1a72005c093012a 0x26dc39486a705e6) (w 0xa7408288cd106e 0x146c29040458582 0x222402184c3033e 0xb1c04a851d120a)) (q (w 0x233441b80450bda 0x10e42e829d020a 0xfc02ac16f0ca1 0x1f6003866e80eb) (w 0x21606581a30575 0x344325813d0c5d 0x93419a40878caa 0x192c447808b8aae)))) (q (q (q (w 0x195419180870cce 0x10ec04386670236 0x1d400086550646 0x13641bc8934810f) (w 0x1264447822b049a 0x195424184eb0646 0x19401e8308813b 0x4bc213867d09b2)) (q (w 0x120c04e864b027a 0x1954191867509d6 0x1d421d8087069a 0xa5c3ab403d8002) (w 0xa240aa86dd0246 0x115c27b840501f6 0x245a032c05909ca 0x18b444b80bf06c6))) (q (q (w 0x1eac0078653110e 0x16424c864303b2 0x3e01e80010ca2 0x194007801f0001) (w 0x193c32a803d0002 0x3c0af81d4801f 0x1cb2007c6590002 0xf60a4801f8aae)) (q (w 0x91a007c00f0271 0xf400040659282 0x3e01d800e807b 0x1d1423e839f01d5) (w 0xee27c88ff063e 0x187430f82e70069 0x3c44aa803b0dfe 0xdac214403b89f2))))))) (q (q (q (q (q (q (w 0x67c12781e9089a 0x424025408791c2 0x27641c816a8097 0x286122844f1175) (w 0x1641af800d0075 0x9c4463801a801b 0xee02c835f0206 0x424c800d0c85)) (q (w 0x363288055001e 0x13e43e3894502ad 0x6c028819e8147 0x194402c80a306be) (w 0x3c10580518932 0x3602a800d0002 0x194c19a81110d19 0x3432a85570646))) (q (q (w 0x22c34440af8002 0x12c2d780950f0e 0x25541e780af010e 0x3c00684f901e2) (w 0x2025c6430002 0x12e025800d0236 0x36025803d0019 0x184c1f7856d0989)) (q (w 0x76c160819f07c6 0xd7c27c803b0036 0x424c80590146 0x34105804b001e) (w 0x1654023802e801b 0x1b3421a83a9128e 0x1c1403280a50ace 0x3c404a809307d2)))) (q (q (q (w 0x2ac4aa80a9111e 0x126432184f901a2 0xbe006800f0002 0x6e4db82c10035) (w 0xbc00081cf0725 0x12640188050805f 0x28c005801a8077 0xec1e7803100b2)) (q (w 0x1264006800f005e 0x2e003865b0002 0x1482006c1d91181 0xfb42fb84c5068a) (w 0x344a086bf0262 0x7640c8895509f2 0x1a54209836e801b 0x17a40f188dd0d9e))) (q (q (w 0xaec15f829b064a 0x30c07c84cf10aa 0x342ca80350f0e 0x64416085b30b5e) (w 0x56a006c95503b2 0x258c2b3867b0542 0x1b84491400f8b66 0x15a00dc32111fe)) (q (w 0x1a7434a82f3073e 0xbe27c801b08f2 0x67c1c2809d0239 0xc60ed88c711c2) (w 0x15c2f687d100d9 0x232405087bf070a 0x13e400d8093012a 0x23240178031001e))))) (q (q (q (q (w 0x13e400d8093012a 0xb641bb8428801f 0x67c127888303d2 0x24c304824311c2) (w 0x6444aa800d012a 0x361e7849903b2 0x154006811b0c85 0x3603a800b0002)) (q (w 0xf5c00e84510b79 0x186407182bf0642 0x186c267804f10aa 0x76416086090b6a) (w 0x6e30a869702fa 0x25c2006c00d0271 0x159c41982a1004e 0x25c200ec5af0bb6))) (q (q (w 0x176c2b3802f8542 0x7600e85b28063 0x23dc261819501bd 0x1141d186c50e92) (w 0xfc3284035853a 0xd602280350077 0x10042928477069d 0x233442e83a3054a)) (q (w 0x10e021803a807b 0x259201ac035007a 0x159c26083ed0b3e 0x334053804f060e) (w 0xf642e867f018e 0x2a434b87df0c29 0x1e441cb404583b2 0x12641bc80450c86)))) (q (q (q (w 0x223c179801a808b 0x243200dc29d10ba 0x12e3bd81fb07a6 0x5c1ea890d03f9) (w 0xa7402782bb057a 0x176c0238970809f 0x11e2cc859f0ab6 0x107c3a7802d0269)) (q (w 0x7f426084c30dda 0x11c122829d0216 0x6c263804b009e 0x217424c80450582) (w 0x6e01e8035053a 0xeb432d80370c85 0x6e01a801b0ca2 0xbcc1a0858708fd))) (q (q (w 0x47c0d085250e2a 0x217414e80a9111e 0xbec0ae847e805b 0x1d3c38a84bf0682) (w 0xde42e829d0a4a 0x29c00182e7104d 0x6c04a802d006e 0x3414e8499006a)) (q (w 0x23f2006c00b0002 0x7fc0ed818f1022 0x6e08084cb0f42 0x1bc47e84131241) (w 0x214c04481fb01fa 0x32400d817103ba 0xa8402c80e90fa6 0x55c20c869c8037)))))) (q (q (q (q (q (w 0xb0402487e112c6 0x16407487d30036 0x24ac0fd402d8022 0x841d787e10982) (w 0xd400a8610806b 0x3f440887a0802b 0x5416088bc806b 0x44016806107aa)) (q (w 0x1f4c01a80c90f1a 0xeba00ac05901d2 0xb630881fb0982 0x105407c807302ad) (w 0xdcc2ee84c50b2e 0x24ac26585630fee 0x23f423b81db0476 0x5422e878d00de))) (q (q (w 0xd43e980e9005a 0x18416780590192 0x237200dc01b0dba 0x11dc1d582c303c6) (w 0x258c29a85330c0a 0x6c12184f90b66 0x3a422e8015005a 0xd402c80c90fa6)) (q (w 0x2c00084990272 0x15e40df4015801a 0xcac010802700d2 0x76c05e8171010a) (w 0x3a42bd801d119e 0x6e18087d300b2 0x131200ec77d00fd 0x105c298802790ea)))) (q (q (q (w 0x16e40df81570832 0x76c15082e7000a 0x24c074801d0a02 0x82002c059012a) (w 0x17742ad85c1037e 0x24ac31689710bae 0x76c002806107aa 0x3c00d80f7003a)) (q (w 0x1640748093012a 0x1c3c01840058fa6 0x25402c877d0b66 0x1401d400f8126) (w 0x176c01740058932 0xf8c30986170ab6 0x14121819f0c5a 0x25424c800f03b6))) (q (q (w 0x1602c80e90126 0x12f44b884190ff9 0xb9c0fc85dd0b9a 0x55422981791342) (w 0x3f41e087a110ae 0x1f4c04a800502d2 0x5409c805901d2 0x16006800b0002)) (q (w 0xb3c0a383a30085 0xa7403082ef134a 0x165c0d980ec801f 0x18643d082c103c6) (w 0xec39388a10bf6 0x219c01a82cf0932 0x1e3401a83d508ba 0x269416781471302))))) (q (q (q (q (w 0x3c14e806105de 0x2542128002802b 0xb3c0078037002a 0xa744d2806105de) (w 0x1264005800d000a 0x10dc36740018002 0x1a7433d86b104d6 0x161c383b48007)) (q (w 0x43c6805f0af5 0x200c46580108017 0xd4a006c00107ee 0x9a007c0a902a6) (w 0x11f430e860b0be6 0x13e4218869d0cf6 0x4b4092807d002b 0x20402f82130422))) (q (q (w 0x402c878d0196 0x3a40bb83988037 0x16409687431136 0x4342948290803b) (w 0x1cc46b80170dc2 0x4b43a1889b003a 0x5e00084f900b2 0x84400a401b8036)) (q (w 0x20402f81250426 0x402c878d0196 0x237424e8432802b 0x84c34e867b0852) (w 0x1e34065808100be 0x402c84f9016a 0x222437082d0803b 0xb4c37088d68043)))) (q (q (q (w 0x13e436780770106 0x9a016c021004f 0x164218868b073e 0x16401640278002) (w 0x419b402d89f2 0x1c1e78028805f 0xcc00083c48053 0x81c0e7816302ca)) (q (w 0xc600081150546 0xfcc005812d0029 0x1c32d80310932 0x5c21886b88017) (w 0x19ec34a825100b2 0xe1c1c2800b07a6 0x196c24c83f30cb2 0xe0c48e8031000e))) (q (q (w 0x12641f980268017 0x5601880070cb6 0x144c08c805d02e9 0x4147880d0aa6) (w 0x3c0058014802f 0x1c32d80170cb2 0xa2005c6430932 0x9f200ac001040e)) (q (w 0x79c34681750382 0x81c101811501e6 0x1c441d940178002 0x8bc00b8463038e) (w 0x408a8207002a 0x17543b08096802f 0x9e00081bb0db6 0x2442b5804d0199))))))))) (q (q (q (q (q (q (w 0xa0c126813b0ece 0x2405c806b0ebe 0xac01386310136 0x244a014c001011e) (w 0xf5c33d81e90f96 0xe14002802907a6 0x13e40c48383070e 0x36a002c0070cb6)) (q (w 0x1d9c34e80030bd6 0xe7c2b485c3104a 0x1b3c03b868b088e 0x13e41a68189000a) (w 0xfcc32c80790ab2 0x5c003865b079e 0x852001c0010cae 0x195c1e780b9109a))) (q (q (w 0x211c1f489a2800b 0x1432780a90746 0x9c318809b0012 0x26428786570056) (w 0x1600080070cb6 0x127c17584890595 0x1d7c0d7868d06ce 0x80c06e80b9055e)) (q (w 0x26404d800900d6 0x23ec32a80ad0002 0x1407b83d30c62 0x5c003865b079e) (w 0x2c1c180030cae 0x264c0d580088007 0x85426b809f0172 0x1f3c373839b052e)))) (q (q (q (w 0x80c047836700b2 0x160008657079e 0x9e00388bf0cb5 0xc01380050c9d) (w 0x190c0058657002e 0x1600080f28007 0x8a2005c001021d 0x410040178002)) (q (w 0xa60008202804f 0x23a015c00103c9 0x413240338002 0xde0008268806b) (w 0x6201ec0010519 0x410240198002 0x11600087bc8087 0xcea023c0010281))) (q (q (w 0x434540498002 0x13600085e48097 0x1ab2027c001016d 0x410340518002) (w 0x15e000811280ab 0x61202ec0010119 0x4011405f8002 0x1c415683148003)) (q (w 0x1942011c3bd090a 0x15400f40618006 0xee001803a80cb 0xd3420883f30035) (w 0x41a00dc03b0062 0xc1f9802d10de 0x16421880610aae 0x18432a830b0872))))) (q (q (q (q (w 0x6c01d8031069a 0xe403c401b8272 0x6c003865b005b 0x1e321865700c2) (w 0x1342fc84fb0711 0x12942248565008e 0x23c434a86930006 0x2024128846d09f2)) (q (w 0x6e32a803b000e 0x6d42d940018002 0x127420540318372 0x10a423588dd0936) (w 0x13e405a869d0cf6 0x131410681568073 0x16442ca85f30062 0x4c02680f906da))) (q (q (w 0x93c4ab824f09f2 0x4c05a84310072 0xfcc1128059003a 0x13e41a680030052) (w 0xfc420880010076 0x6003801b09e2 0x4e4000802d00c1 0xe02f80018c86)) (q (w 0xdc13e80fb1351 0xc00b80490052 0x35c02040018002 0x2e4035805b01de) (w 0x2402b80268007 0x19c0e68508800f 0x7bc00682cb0c62 0x13c003400d804a)))) (q (q (q (w 0x3741b3800d000f 0x3632c80550066 0xe6c00180110c61 0x9c00485350122) (w 0x9f402e800b049a 0x73c02a8033100e 0x3428784f9002a 0x194400080190ca2)) (q (w 0x60c09040038c9e 0x2a4292807a8013 0x5c3ae400b8cb2 0x196432b800b0c86) (w 0x1952006c0030746 0x5c3e483a30446 0x1874216846e8023 0x194c0ce847d0096))) (q (q (w 0x16433d86950862 0x190c00b87c90022 0x3400780010746 0x1abc269400d8006) (w 0x13e41d1888b0f72 0x18d4342400f8882 0x1954027802b0286 0x190c00b803508ce)) (q (w 0xc32c83a30016 0xd3403c400b801a 0x4e00086528023 0x2c2878011001e) (w 0x112001c003001a 0x2e4ab86e10806 0x194001c0030ca1 0x3e01f8002801b)))))) (q (q (q (q (w 0xf3c214824f0a41 0x1e0c27c82ed0006 0x1354234401187da 0x4440a846b06d2) (w 0x143c0018411030e 0xda426a40118002 0xf3c1c180210846 0x394120842e802b)) (q (w 0x7140a7814504ea 0x8c15487cd062a 0xda423582cb065e 0x82c1e784290d3a) (w 0x21bc00f800f09f2 0x13c400185570772 0x6403b80468033 0x1b3c28c843f089a))) (q (q (w 0x21bc0088655002a 0x16421884f90aae 0x4c007800d0772 0x144321400d8006) (w 0x3632b864f001a 0x143c03c802f0c85 0x341a68003001e 0x1bec3b1400d8cae)) (q (w 0x93402a80130882 0x46007800d1012 0x1e02a8033000d 0x36409f82af04ad) (w 0x13c400183b9000e 0x110432a84a508d6 0x3c0088013001a 0x3fc0dc8158800f)))) (q (q (q (w 0x8446e867b008e 0x1ee400183cf00b2 0x1c1c27c84411116 0x3400780070026) (w 0x1e32780510c86 0x222c00183cf0015 0x3c22084f912c2 0x2a41f48363001a)) (q (w 0x3c00684411176 0xe0098643000e 0x129423680630ca9 0x3c00680130882) (w 0x2401e40078006 0x5c0158043000a 0x14c31840018002 0x207442c87850246))) (q (w 0x5c12f8001007a 0x1c8c001802b0caa 0x3c00380130882 0x139001a) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h28 h33 h36 h42 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h94 h96 h100 h106 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u130 := (R Z3330 u207 207)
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
  have good : Claims4 f s2715843 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1335 u94 94),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3752⟩,⟨(R u1 Z408 1),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R Z2832 u53 53),(R u1 Z408 1)⟩,⟨Z897,(R u101 Z1985 101),(R u57 Z3118 57),Z897⟩,⟨(R u21 Z1085 21),Z2325,Z3425,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z69 65),Z1390,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3822⟩,⟨(R u12 Z515 12),(R u36 Z1775 36),Z2875,(R u12 Z515 12)⟩,⟨(R Z932 u81 81),(R u36 Z2022 36),(R Z3208 u94 94),(R Z932 u81 81)⟩,⟨(R u85 Z1156 85),Z2387,Z3498,(R u85 Z1156 85)⟩⟩,⟨⟨Z141,(R Z1496 u94 94),Z2764,(R (R Z4039 u42 42) u106 106)⟩,⟨(R u12 Z567 12),(R u37 Z1873 37),(R u57 Z2927 57),(R u12 Z567 12)⟩,⟨Z980,(R u57 Z2076 57),Z3262,Z980⟩,⟨(R u96 Z1213 96),Z2420,Z3551,(R u96 Z1213 96)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u96 Z1586 96),Z2796,Z4129⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R u101 Z1935 101),(R u121 Z2943 121),(R (R (R u78 Z721 78) u80 80) u94 94)⟩,⟨Z1035,Z2221,Z3321,Z1035⟩,⟨(R u57 Z1251 57),(R Z2483 u80 80),Z3644,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1340 u94 94),Z2590,Z3765⟩,⟨(R u1 Z421 1),Z1712,Z2840,(R u1 Z421 1)⟩,⟨Z903,(R u101 Z1995 101),(R u121 Z3138 121),Z903⟩,⟨(R u85 Z1109 85),(R (R Z2351 u14 14) u42 42),Z3443,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1421 96),Z2643,Z3854⟩,⟨(R u12 Z522 12),Z1808,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u12 Z522 12)⟩,⟨Z943,(R u36 Z2028 36),Z3225,Z943⟩,⟨(R u85 Z1168 85),Z2399,Z3506,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1524 u14 14) u32 32),Z2768,Z4061⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 Z1889 101),(R u121 Z2931 121),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z989,(R u121 Z2102 121),(R u96 Z3294 96),Z989⟩,⟨(R u96 Z1222 96),(R u79 Z2426 79),Z3602,(R u96 Z1222 96)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u79 Z1591 79),(R Z2804 u117 117),Z4140⟩,⟨(R u79 Z764 79),(R u101 Z1939 101),(R u121 Z2981 121),(R u79 Z764 79)⟩,⟨(R u21 Z1046 21),Z2276,Z3326,(R u21 Z1046 21)⟩,⟨(R u121 Z1271 121),(R Z2487 u80 80),Z3661,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1355,Z2594,Z3774⟩,⟨Z459,(R (R Z1737 u33 33) u42 42),Z2851,Z459⟩,⟨Z922,(R u101 Z1999 101),Z3166,Z922⟩,⟨(R u21 Z1131 21),(R u78 Z2365 78),Z3470,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1444 u76 76) u124 124),Z2674,(R (R Z3907 u42 42) u106 106)⟩,⟨(R u79 Z550 79),(R (R Z1813 u97 97) u100 100),Z2908,(R u79 Z550 79)⟩,⟨Z954,Z2046,(R (R (R Z3232 u59 59) u64 64) u191 191),Z954⟩,⟨Z1182,Z2411,Z3522,Z1182⟩⟩,⟨⟨(R u36 Z157 36),Z1571,(R Z2776 u53 53),(R (R Z4115 u42 42) u106 106)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1907 37),(R u121 Z2935 121),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z1001,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3304,Z1001⟩,⟨Z1227,Z2437,Z3611,Z1227⟩⟩,⟨⟨(R u79 Z344 79),Z1597,Z2813,Z4163⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1960 37),(R u121 Z3039 121),(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1062 85),(R u37 Z2285 37),Z3373,(R u85 Z1062 85)⟩,⟨Z1288,(R u121 Z2516 121),Z3668,Z1288⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2613,Z3817⟩,⟨(R u78 Z491 78),(R u36 Z1770 36),Z2859,(R u78 Z491 78)⟩,⟨Z927,(R u36 Z2016 36),(R (R (R Z3181 u58 58) u64 64) u190 190),Z927⟩,⟨(R u21 Z1142 21),(R u78 Z2375 78),Z3488,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1455 21),(R (R Z2697 u100 100) u124 124),(R (R Z4023 u42 42) u106 106)⟩,⟨(R u79 Z556 79),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u57 Z2923 57),(R u79 Z556 79)⟩,⟨(R Z962 u17 17),Z2053,Z3258,(R Z962 u17 17)⟩,⟨Z1195,(R u79 Z2415 79),Z3546,Z1195⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u96 (R u79 Z1582 79) 96),Z2792,(R (R Z4122 u42 42) u106 106)⟩,⟨(R u79 Z656 79),(R u37 Z1913 37),(R u121 Z2939 121),(R u79 Z656 79)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2217,(R Z3311 u124 124),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u57 Z1239 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z401 u80 80),(R u96 Z1641 96),Z2824,(R Z401 u80 80)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u37 Z1971 37),(R u57 Z3106 57),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u21 Z1078 21),(R Z2299 u173 173),Z3413,(R u21 Z1078 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2551,Z3742,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1336 u94 94),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3753⟩,⟨(R u1 Z411 1),(R u96 (R (R Z1656 u80 80) u94 94) 96),Z2837,(R u1 Z411 1)⟩,⟨Z898,(R u101 Z1986 101),(R u57 Z3124 57),Z898⟩,⟨(R u85 Z1103 85),Z2329,Z3427,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1391,Z2639,Z3823⟩,⟨(R u12 Z516 12),Z1782,(R (R (R Z2880 u52 52) u64 64) u184 184),(R u12 Z516 12)⟩,⟨Z936,(R u36 Z2023 36),(R Z3209 u94 94),Z936⟩,⟨(R u85 Z1157 85),Z2388,Z3500,(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 Z148 36),Z1507,Z2765,(R (R Z4054 u42 42) u106 106)⟩,⟨(R u12 Z570 12),(R u37 Z1875 37),(R u57 Z2928 57),(R u12 Z570 12)⟩,⟨Z982,(R u57 Z2080 57),Z3263,Z982⟩,⟨(R u96 Z1216 96),(R u79 Z2421 79),Z3557,(R u96 Z1216 96)⟩⟩,⟨⟨(R u78 Z284 78),(R u96 (R u79 Z1587 79) 96),Z2797,Z4132⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R u101 Z1936 101),(R u121 Z2944 121),(R (R (R u78 Z723 78) u80 80) u94 94)⟩,⟨Z1037,Z2222,Z3322,Z1037⟩,⟨(R Z1256 u17 17),(R Z2484 u80 80),Z3645,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨Z35,Z1341,Z2591,Z3767⟩,⟨(R Z429 u137 137),(R u36 Z1724 36),Z2841,(R Z429 u137 137)⟩,⟨(R Z906 u17 17),(R u101 Z1996 101),(R u121 Z3143 121),(R Z906 u17 17)⟩,⟨(R u85 Z1112 85),(R (R Z2354 u14 14) u42 42),Z3445,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z99 1),Z1422,Z2644,Z3866⟩,⟨Z528,Z1809,(R (R (R Z2885 u52 52) u64 64) u184 184),Z528⟩,⟨Z944,(R u36 Z2029 36),Z3226,Z944⟩,⟨(R u85 Z1170 85),(R Z2404 u15 15),Z3517,(R u85 Z1170 85)⟩⟩,⟨⟨(R u36 Z154 36),(R (R Z1526 u14 14) u32 32),Z2769,Z4063⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2932 121),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨Z990,(R u121 Z2106 121),Z3298,Z990⟩,⟨(R u96 Z1223 96),(R u79 Z2427 79),Z3603,(R u96 Z1223 96)⟩⟩,⟨⟨(R u79 Z331 79),Z1592,Z2806,Z4150⟩,⟨(R u79 Z766 79),(R u101 Z1941 101),(R u121 Z3036 121),(R u79 Z766 79)⟩,⟨(R u21 Z1050 21),(R u37 Z2278 37),Z3327,(R u21 Z1050 21)⟩,⟨(R u121 Z1274 121),Z2488,Z3663,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1358,Z2606,Z3810⟩,⟨(R u12 Z462 12),Z1757,(R Z2855 u117 117),(R u12 Z462 12)⟩,⟨Z923,(R u101 Z2000 101),Z3178,Z923⟩,⟨(R u21 Z1133 21),Z2369,Z3471,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1447,Z2677,Z3916⟩,⟨(R u79 Z551 79),(R (R Z1814 u97 97) u100 100),Z2909,(R u79 Z551 79)⟩,⟨Z956,Z2047,(R (R (R Z3233 u59 59) u64 64) u191 191),Z956⟩,⟨Z1188,(R u79 Z2412 79),Z3524,Z1188⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1574 u15 15) u32 32),(R Z2777 u53 53),(R (R Z4116 u42 42) u106 106)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1908 37),(R u121 Z2936 121),(R u79 (R u78 Z645 78) 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u96 Z3305 96),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u96 Z1228 96),Z2439,Z3612,(R u96 Z1228 96)⟩⟩,⟨⟨Z373,(R u79 Z1598 79),Z2814,Z4164⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1961 37),(R u121 Z3040 121),(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1066 85),(R u37 Z2287 37),Z3376,(R u85 Z1066 85)⟩,⟨Z1294,Z2541,Z3670,Z1294⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3818⟩,⟨(R u78 Z502 78),(R u36 Z1771 36),Z2862,(R u78 Z502 78)⟩,⟨Z928,(R u36 Z2017 36),(R (R (R Z3184 u58 58) u64 64) u190 190),Z928⟩,⟨(R u21 Z1143 21),Z2382,Z3489,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1456 21),(R (R Z2698 u100 100) u124 124),Z4024⟩,⟨(R u79 Z557 79),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u57 Z2924 57),(R u79 Z557 79)⟩,⟨Z969,Z2057,Z3259,Z969⟩,⟨Z1201,Z2416,Z3547,Z1201⟩⟩,⟨⟨Z173,(R u96 Z1583 96),Z2793,(R (R Z4123 u42 42) u106 106)⟩,⟨(R u78 Z702 78),(R u37 Z1914 37),(R u121 Z2940 121),(R u78 Z702 78)⟩,⟨Z1020,Z2218,Z3317,Z1020⟩,⟨(R u57 Z1242 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3639,(R u57 Z1242 57)⟩⟩,⟨⟨(R Z403 u80 80),(R u96 Z1650 96),Z2826,(R Z403 u80 80)⟩,⟨Z883,(R u37 Z1972 37),(R u57 Z3111 57),Z883⟩,⟨(R u21 Z1080 21),(R u101 Z2304 101),Z3415,(R u21 Z1080 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2560,Z3743,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1337 u94 94),Z2588,Z3755⟩,⟨(R u1 Z415 1),(R u96 (R Z1657 u80 80) 96),Z2838,(R u1 Z415 1)⟩,⟨Z899,(R u101 Z1987 101),(R u121 Z3132 121),Z899⟩,⟨(R u85 Z1106 85),Z2332,Z3428,(R u85 Z1106 85)⟩⟩,⟨⟨Z88,Z1392,Z2641,Z3824⟩,⟨(R u12 Z520 12),Z1785,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u12 Z520 12)⟩,⟨Z941,(R u36 Z2024 36),(R Z3210 u94 94),Z941⟩,⟨(R u85 Z1159 85),Z2390,Z3501,(R u85 Z1159 85)⟩⟩,⟨⟨(R u12 Z149 12),Z1518,Z2766,Z4055⟩,⟨(R u12 Z576 12),(R u37 Z1879 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u12 Z576 12)⟩,⟨(R Z983 u81 81),(R u57 Z2083 57),Z3292,(R Z983 u81 81)⟩,⟨(R u96 Z1217 96),(R u79 Z2424 79),Z3598,(R u96 Z1217 96)⟩⟩,⟨⟨(R u78 Z287 78),(R u96 Z1588 96),Z2798,Z4137⟩,⟨(R u79 Z761 79),(R u101 Z1937 101),(R u121 Z2977 121),(R u79 Z761 79)⟩,⟨Z1041,(R (R (R (R Z2273 u76 76) u100 100) u106 106) u124 124),Z3323,Z1041⟩,⟨(R u121 Z1265 121),(R Z2485 u80 80),Z3649,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1352,Z2592,Z3769⟩,⟨(R u65 Z434 65),(R u36 Z1725 36),Z2849,(R u65 Z434 65)⟩,⟨(R Z908 u17 17),(R u101 Z1997 101),(R u121 Z3144 121),(R Z908 u17 17)⟩,⟨(R Z1128 u94 94),Z2358,Z3446,(R Z1128 u94 94)⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1425 96),Z2645,Z3868⟩,⟨Z532,Z1810,Z2906,Z532⟩,⟨Z945,(R u36 Z2030 36),Z3227,Z945⟩,⟨(R u85 Z1171 85),(R Z2406 u15 15),Z3519,(R u85 Z1171 85)⟩⟩,⟨⟨(R u12 Z155 12),Z1553,Z2770,Z4064⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1905,(R u121 Z2933 121),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z992,Z2170,(R u96 Z3299 96),Z992⟩,⟨(R u96 Z1225 96),(R u79 Z2428 79),Z3608,(R u96 Z1225 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1595 79),Z2811,Z4152⟩,⟨(R (R u79 Z771 79) u80 80),Z1958,(R u121 Z3037 121),(R (R u79 Z771 79) u80 80)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2281 37),Z3328,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1277 121),(R u57 Z2490 57),Z3665,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2607,Z3811⟩,⟨(R u12 Z473 12),(R (R (R Z1760 u97 97) u100 100) u106 106),(R Z2856 u117 117),(R u12 Z473 12)⟩,⟨Z924,Z2009,(R (R (R Z3179 u58 58) u64 64) u190 190),Z924⟩,⟨(R u21 Z1140 21),(R u78 Z2370 78),Z3473,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1449 21),Z2680,Z4017⟩,⟨Z554,(R u36 Z1825 36),Z2910,Z554⟩,⟨(R Z957 u17 17),Z2051,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z957 u17 17)⟩,⟨Z1189,Z2413,Z3525,Z1189⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1577 u15 15) u32 32),(R Z2778 u53 53),(R (R Z4117 u42 42) u106 106)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 Z1910 37),(R u121 Z2937 121),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u96 Z3306 96),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1231,Z2444,Z3613,Z1231⟩⟩,⟨⟨(R Z375 u136 136),(R u96 Z1637 96),Z2815,Z4167⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 Z1969 37),(R u121 Z3041 121),(R (R u79 Z775 79) u80 80)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2290 37),Z3384,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1296,Z2547,Z3697,Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1388,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3820⟩,⟨(R (R Z509 u76 76) u106 106),(R u36 Z1773 36),Z2863,(R (R Z509 u76 76) u106 106)⟩,⟨Z929,Z2019,(R Z3206 u94 94),Z929⟩,⟨(R u21 Z1144 21),Z2383,Z3491,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1458 21),(R (R Z2699 u100 100) u124 124),Z4030⟩,⟨Z558,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u57 Z2925 57),Z558⟩,⟨Z971,(R Z2058 u100 100),Z3260,Z971⟩,⟨(R Z1203 u32 32),(R u79 Z2417 79),Z3548,(R Z1203 u32 32)⟩⟩,⟨⟨Z179,(R u96 Z1584 96),Z2794,Z4125⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),(R u101 Z1933 101),(R u121 Z2941 121),(R (R (R u78 Z718 78) u80 80) u94 94)⟩,⟨Z1029,Z2219,Z3318,Z1029⟩,⟨(R u57 Z1245 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z404 u80 80),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z2829 u53 53),(R Z404 u80 80)⟩,⟨Z894,(R u37 Z1974 37),(R u57 Z3112 57),Z894⟩,⟨(R u21 Z1081 21),(R u101 Z2313 101),Z3417,(R u21 Z1081 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3747,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1339 u94 94),Z2589,Z3756⟩,⟨(R u1 Z417 1),(R u96 (R (R Z1658 u80 80) u94 94) 96),Z2839,(R u1 Z417 1)⟩,⟨Z901,(R u101 Z1988 101),(R u121 Z3137 121),Z901⟩,⟨(R u85 Z1108 85),Z2343,Z3430,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1393,Z2642,Z3825⟩,⟨(R u12 Z521 12),(R Z1791 u33 33),(R (R Z2882 u52 52) u184 184),(R u12 Z521 12)⟩,⟨Z942,Z2025,Z3211,Z942⟩,⟨(R u85 Z1166 85),Z2394,Z3505,(R u85 Z1166 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z1521 u14 14) u32 32),Z2767,Z4058⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2930 121),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R Z985 u81 81),(R (R Z2086 u33 33) u42 42),Z3293,(R Z985 u81 81)⟩,⟨(R u96 Z1219 96),Z2425,Z3601,(R u96 Z1219 96)⟩⟩,⟨⟨(R u78 Z288 78),(R u96 (R u79 Z1589 79) 96),(R Z2802 u117 117),Z4139⟩,⟨(R u79 Z763 79),(R u101 Z1938 101),(R u121 Z2979 121),(R u79 Z763 79)⟩,⟨(R u21 Z1044 21),(R (R (R (R Z2275 u76 76) u100 100) u106 106) u124 124),Z3325,(R u21 Z1044 21)⟩,⟨(R u121 Z1268 121),(R Z2486 u80 80),Z3651,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1353,Z2593,Z3773⟩,⟨Z455,(R u36 Z1728 36),Z2850,Z455⟩,⟨Z920,(R u101 Z1998 101),Z3158,Z920⟩,⟨(R u21 Z1130 21),(R u78 Z2359 78),Z3469,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1431 96),Z2646,Z3902⟩,⟨(R Z538 u15 15),Z1811,Z2907,(R Z538 u15 15)⟩,⟨Z946,Z2045,Z3231,Z946⟩,⟨Z1180,(R Z2408 u15 15),Z3521,Z1180⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1566,Z2771,(R (R Z4114 u42 42) u106 106)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 Z1906 37),(R u121 Z2934 121),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,⟨Z995,Z2181,(R u96 Z3300 96),Z995⟩,⟨(R u96 Z1226 96),Z2435,Z3610,(R u96 Z1226 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u79 Z1596 79),Z2812,Z4153⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1959 37),(R u121 Z3038 121),(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 Z1060 85),(R u37 Z2284 37),Z3372,(R u85 Z1060 85)⟩,⟨(R u121 Z1280 121),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3666,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2610,Z3816⟩,⟨(R (R Z484 u14 14) u42 42),Z1765,(R Z2858 u117 117),(R (R Z484 u14 14) u42 42)⟩,⟨Z926,Z2011,(R (R (R Z3180 u58 58) u64 64) u190 190),Z926⟩,⟨(R u21 Z1141 21),(R u78 Z2371 78),Z3475,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1452 21),Z2686,Z4018⟩,⟨(R u79 Z555 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2911,(R u79 Z555 79)⟩,⟨(R Z959 u17 17),Z2052,(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z959 u17 17)⟩,⟨Z1194,Z2414,Z3545,Z1194⟩⟩,⟨⟨(R u36 Z160 36),(R u96 Z1580 96),Z2790,(R (R Z4120 u42 42) u106 106)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 Z1911 37),(R u121 Z2938 121),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u96 Z3310 96),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1235,Z2450,Z3632,Z1235⟩⟩,⟨⟨(R Z400 u80 80),(R u96 Z1639 96),Z2823,(R Z400 u80 80)⟩,⟨(R u12 Z795 12),(R u37 Z1970 37),Z3105,(R u12 Z795 12)⟩,⟨(R u21 Z1077 21),(R u37 Z2291 37),Z3412,(R u21 Z1077 21)⟩,⟨Z1305,Z2548,Z3703,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1389,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3821⟩,⟨Z512,(R u36 Z1774 36),Z2869,Z512⟩,⟨(R Z930 u81 81),Z2020,(R Z3207 u94 94),(R Z930 u81 81)⟩,⟨(R Z1154 u151 151),Z2385,Z3495,(R Z1154 u151 151)⟩⟩,⟨⟨Z139,(R Z1470 u157 157),Z2753,Z4033⟩,⟨(R u12 Z566 12),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u57 Z2926 57),(R u12 Z566 12)⟩,⟨Z972,Z2064,Z3261,Z972⟩,⟨(R Z1206 u32 32),(R u79 Z2418 79),Z3550,(R Z1206 u32 32)⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R u96 (R u79 Z1585 79) 96),Z2795,Z4126⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),(R u101 Z1934 101),(R u121 Z2942 121),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1033,Z2220,Z3319,Z1033⟩,⟨(R u57 Z1248 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3642,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z405 u80 80),(R u96 (R Z1654 u94 94) 96),(R Z2830 u53 53),(R Z405 u80 80)⟩,⟨Z896,(R Z1983 u167 167),(R u57 Z3117 57),Z896⟩,⟨(R u21 Z1083 21),(R u101 Z2317 101),Z3422,(R u21 Z1083 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3749,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
