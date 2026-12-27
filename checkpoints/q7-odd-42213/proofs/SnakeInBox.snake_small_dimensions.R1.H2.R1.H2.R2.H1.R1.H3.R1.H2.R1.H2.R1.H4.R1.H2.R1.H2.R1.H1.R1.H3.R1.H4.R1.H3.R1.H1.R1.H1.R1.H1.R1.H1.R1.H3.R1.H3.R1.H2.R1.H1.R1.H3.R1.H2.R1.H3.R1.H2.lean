import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (lf 1161947396767268868) (lf 5704884293) (lf 1957999) (lf 116558702215196)) (node (lf 434181) (lf 16040730831) (lf 139105067180221) (lf 876630)) (node (lf 15503581351) (lf 53332555767885) (lf 3522857) (lf 15503581351)) (node (lf 12819308711) (lf 6913040483) (lf 3375461) (lf 12819308711))) (node (node (lf 13221568645) (lf 56630687948871) (lf 202317522370640) (lf 1335382)) (node (lf 102814874558611) (lf 6510223377) (lf 140204578824383) (lf 138553766936676)) (node (lf 1532079) (lf 139103053766813) (lf 3440961) (lf 1532079)) (node (lf 16845873339) (lf 1062977070778040484) (lf 3375473) (lf 16845873339))) (node (node (lf 7305658333200028598407) (lf 1695939) (lf 2039929) (lf 13087703092)) (node (lf 999903581216882830) (lf 6241820741) (lf 3195139) (lf 999903581216882830)) (node (lf 7449600047) (lf 69825498701911) (lf 3244363) (lf 7449600047)) (node (lf 103916399665309) (lf 1071984270166999206) (lf 3506553) (lf 103916399665309))) (node (node (lf 7674566190327676371080) (lf 15906480325) (lf 8389615707) (lf 1925315)) (node (lf 6778363941) (lf 16644833497) (lf 3424537) (lf 6778363941)) (node (lf 12550840499) (lf 193520556818512) (lf 3539287) (lf 12550840499)) (node (lf 17114325179) (lf 2056427) (lf 3539327) (lf 17114325179)))) (node (node (node (lf 1597573) (lf 55531042086981) (lf 8523735119) (lf 126454307012636)) (node (lf 10182981059645553131524) (lf 13893165199) (lf 1153060609606910140) (lf 17046683734)) (node (lf 19864535076) (lf 53332555702301) (lf 3309867) (lf 19864535076)) (node (lf 12013854871) (lf 1876069) (lf 3506533) (lf 12013854871))) (node (node (lf 1105927) (lf 113263053914246) (lf 1007699) (lf 15302156388)) (node (lf 990879889489084556) (lf 114912791199888) (lf 1153061708313116862) (lf 136354877866086)) (node (lf 4094009381) (lf 123709890863261) (lf 3547567) (lf 4094009381)) (node (lf 9224227824150620029082) (lf 1892455) (lf 3482023) (lf 9224227824150620029082))) (node (node (lf 86321394720901) (lf 1925339) (lf 3080313) (lf 125356405981236)) (node (lf 123705863938193) (lf 120960776315090) (lf 3293443) (lf 123705863938193)) (node (lf 11745419407) (lf 12913288357932669026382) (lf 3359055) (lf 11745419407)) (node (lf 139100905971885) (lf 136904835916005) (lf 3375485) (lf 139100905971885))) (node (node (lf 188435) (lf 8707854109071898083468) (lf 17114833147) (lf 14227783764)) (node (lf 55528894341157) (lf 104576584825608357357961242) (lf 3178789) (lf 55528894341157)) (node (lf 1482805) (lf 123709890961617) (lf 3293533) (lf 1482805)) (node (lf 17114325167) (lf 7315693613) (lf 116557896908816) (lf 17114325167)))) (node (node (node (lf 1335443) (lf 125907840311429) (lf 140203773452463) (lf 138548935098396)) (node (lf 1252047976952643590) (lf 6510223439) (lf 2089087) (lf 15772418144)) (node (lf 385069) (lf 105181121531399715726983244) (lf 3309875) (lf 385069)) (node (lf 104465954029718) (lf 1603340847750594596) (lf 3457383) (lf 104465954029718))) (node (node (lf 9597689991) (lf 22012280900) (lf 1666398938913718322) (lf 1335403)) (node (lf 14966595735) (lf 5704933395) (lf 141304358969569) (lf 16644923512)) (node (lf 12684992677) (lf 139103053717661) (lf 3375433) (lf 12684992677)) (node (lf 8389107771) (lf 1612345298024710182) (lf 3391859) (lf 8389107771))) (node (node (lf 112711552966797) (lf 7315529805) (lf 141303956054201) (lf 136351522422836)) (node (lf 417827) (lf 52232641372183) (lf 3449251) (lf 417827)) (node (lf 8781505959783715618958) (lf 15101321423) (lf 3473749) (lf 8781505959783715618958)) (node (lf 1135011022429913260) (lf 1925227) (lf 3473789) (lf 1135011022429913260))) (node (node (lf 945853788618670227) (lf 7449747535) (lf 17114816699) (lf 14227955796)) (node (lf 125906229436549) (lf 16846119067) (lf 3211559) (lf 125906229436549)) (node (lf 103916265447589) (lf 141302345441441) (lf 3408225) (lf 103916265447589)) (node (lf 21475344444) (lf 68726792429645) (lf 126453501706256) (lf 21475344444)))) (node (node (node (lf 303109) (lf 1630279) (lf 7449976913) (lf 1597603)) (node (lf 50029725442067) (lf 663629) (lf 1720444884832075870) (lf 126459138850916)) (node (lf 1417379) (lf 139103322218715) (lf 3277119) (lf 1417379)) (node (lf 4228358203) (lf 130307766132901) (lf 3342701) (lf 4228358203))) (node (node (lf 11208351879) (lf 1695949) (lf 1859795) (lf 16912449571)) (node (lf 999887088542466190) (lf 14698586323) (lf 141304291852512) (lf 17047576702)) (node (lf 15906218125) (lf 1826911) (lf 3490121) (lf 15906218125)) (node (lf 8389107765) (lf 128108608413863) (lf 3408249) (lf 8389107765))) (node (node (lf 11745222791) (lf 14027432133) (lf 140754200232120) (lf 1597526)) (node (lf 1466531) (lf 1540282755446259734) (lf 3277077) (lf 1466531)) (node (lf 3959857203) (lf 1843297) (lf 3408215) (lf 3959857203)) (node (lf 8523341871) (lf 1007723) (lf 3383707) (lf 8523341871))) (node (node (lf 5704687635) (lf 7449731087) (lf 1711436586065690716) (lf 139652204838996)) (node (lf 6912598055) (lf 68725987057755) (lf 3408169) (lf 6912598055)) (node (lf 103366241173668) (lf 9445746397716005126304) (lf 3514795) (lf 103366241173668)) (node (lf 1630403) (lf 139104127590573) (lf 10469269532) (lf 1630403))))) (node (node (node (node (lf 1106053) (lf 6778626117) (lf 8523735143) (lf 10469687324)) (node (lf 696325) (lf 14027448463) (lf 141304224653533) (lf 1925206)) (node (lf 15503515783) (lf 68725987057749) (lf 3195179) (lf 15503515783)) (node (lf 12819308695) (lf 13060772241828668530722) (lf 3391845) (lf 12819308695))) (node (node (lf 11074117765) (lf 56630687883271) (lf 24696963152) (lf 15033172003)) (node (lf 981886983818403986) (lf 123709085573265) (lf 1153061709118554334) (lf 139653278580836)) (node (lf 1925295) (lf 123709890928845) (lf 3473729) (lf 1925295)) (node (lf 16845889723) (lf 1044961022799544484) (lf 3408241) (lf 16845889723))) (node (node (lf 9195012228) (lf 1794255) (lf 3080313) (lf 116560312827956)) (node (lf 10805813393) (lf 1531274456545771588) (lf 3227907) (lf 10805813393)) (node (lf 11879702695) (lf 69825498701903) (lf 3260747) (lf 11879702695)) (node (lf 139100906021045) (lf 1044962122311188646) (lf 3539321) (lf 139100906021045))) (node (node (lf 7674638256168252850316) (lf 13758931085) (lf 8389615675) (lf 16644595832)) (node (lf 3557072901) (lf 6376104027) (lf 3473689) (lf 3557072901)) (node (lf 12148170899) (lf 193520556802128) (lf 3359067) (lf 12148170899)) (node (lf 1564847) (lf 1941613) (lf 10939924496) (lf 1564847)))) (node (node (node (lf 1204359) (lf 11953940565911115702276) (lf 8523735087) (lf 10469859356)) (node (lf 1237015) (lf 16040845519) (lf 1153060609606779068) (lf 125359358771296)) (node (lf 19864535076) (lf 68725987057693) (lf 3326251) (lf 19864535076)) (node (lf 104465954128038) (lf 59930162520133) (lf 3539301) (lf 104465954128038))) (node (node (lf 2617434119) (lf 5436399685) (lf 1007667) (lf 15435874339)) (node (lf 990895282853224602) (lf 1728595) (lf 1148555359906676926) (lf 138553901154406)) (node (lf 7315234853) (lf 139103322218653) (lf 3178821) (lf 7315234853)) (node (lf 1548349) (lf 61029808136231) (lf 3506545) (lf 1548349))) (node (node (lf 95118293082253) (lf 1053962173398220994) (lf 3080313) (lf 126455917625396)) (node (lf 1335331) (lf 118761551708356) (lf 3326211) (lf 1335331)) (node (lf 16040452263) (lf 140202833862875) (lf 3375445) (lf 16040452263)) (node (lf 139100905971869) (lf 15638249700) (lf 3391869) (lf 139100905971869))) (node (node (lf 417811) (lf 1695823) (lf 16980599003) (lf 123159530176596)) (node (lf 88255274414894044026257412) (lf 14967087323) (lf 3227941) (lf 88255274414894044026257412)) (node (lf 3557187621) (lf 141302345474257) (lf 3211615) (lf 3557187621)) (node (lf 21475344444) (lf 8389501005) (lf 9664380944) (lf 21475344444)))) (node (node (node (lf 1597587) (lf 125908377182341) (lf 131407143362735) (lf 139648446742556)) (node (lf 1237139) (lf 663631) (lf 69827243663455) (lf 136354475212896)) (node (lf 876603) (lf 105180088500219139439820828) (lf 3391797) (lf 876603)) (node (lf 104465551376534) (lf 1603336999258325028) (lf 3506535) (lf 104465551376534))) (node (node (lf 10134560903) (lf 22012362822) (lf 2056419) (lf 1925283)) (node (lf 14966841505) (lf 6107619411) (lf 141304224751841) (lf 16912449643)) (node (lf 11611185293) (lf 139103053652125) (lf 3408201) (lf 11611185293)) (node (lf 68723570860085) (lf 1612349146650951718) (lf 3424627) (lf 68723570860085))) (node (node (lf 9731956871) (lf 6241755205) (lf 136904835801273) (lf 138550545711156)) (node (lf 811043) (lf 1540282755446358086) (lf 3514795) (lf 811043)) (node (lf 11879694480) (lf 17114603743) (lf 3490133) (lf 11879694480)) (node (lf 1135011022429847708) (lf 893035) (lf 3506557) (lf 1135011022429847708))) (node (node (lf 237587) (lf 6375989319) (lf 9372081034554964132026) (lf 15772319828)) (node (lf 810742502000967812) (lf 9224371956933029675162) (lf 3227943) (lf 810742502000967812)) (node (lf 846777897163571364) (lf 9445746397716005191888) (lf 3440993) (lf 846777897163571364)) (node (lf 2621502) (lf 68726792429613) (lf 136349106503696) (lf 2621502)))) (node (node (node (lf 565253) (lf 5839118407) (lf 202317522370640) (lf 14227767331)) (node (lf 10537361555) (lf 6510223437) (lf 1720444884832075838) (lf 15301697636)) (node (lf 1532077) (lf 123709890977949) (lf 3350935) (lf 1532077)) (node (lf 4228341811) (lf 128108474179749) (lf 3211631) (lf 4228341811))) (node (node (lf 11208417415) (lf 1679555) (lf 1859763) (lf 16912769148)) (node (lf 999903581619568790) (lf 14295916691) (lf 141304157634784) (lf 138555109113976)) (node (lf 1433647) (lf 53332690034775) (lf 3539273) (lf 1433647)) (node (lf 4094009373) (lf 127008828350631) (lf 3424633) (lf 4094009373))) (node (node (lf 13892706439) (lf 14832771277) (lf 136904768684216) (lf 15033983072)) (node (lf 1859747) (lf 136904298930389) (lf 3293461) (lf 1859747)) (node (lf 3557187603) (lf 53332690051153) (lf 3424599) (lf 3557187603)) (node (lf 1432213954964701230) (lf 1941739) (lf 3408255) (lf 1432213954964701230))) (node (node (lf 237573) (lf 100949364644900102929432590) (lf 1711436586065690684) (lf 15033172054)) (node (lf 6912532487) (lf 53332555816989) (lf 3424553) (lf 6912532487)) (node (lf 103366442524836) (lf 9445746397715736690848) (lf 3539297) (lf 103366442524836)) (node (lf 1728707) (lf 130307497500845) (lf 10940022812) (lf 1728707))))) (node (node (node (node (lf 1204357) (lf 6778691653) (lf 7449927759) (lf 123155772080156)) (node (lf 696373) (lf 14966972615) (lf 139104127525053) (lf 16643981398)) (node (lf 1035923583015338118) (lf 53332555767837) (lf 3244331) (lf 1035923583015338118)) (node (lf 12416508055) (lf 15504023779) (lf 3424613) (lf 12416508055))) (node (node (lf 13221601413) (lf 127007486173319) (lf 24696946768) (lf 15033720928)) (node (lf 1286173) (lf 123709085556881) (lf 1153061709118554302) (lf 15435915366)) (node (lf 1053944579064430754) (lf 139103322218709) (lf 3506497) (lf 1053944579064430754)) (node (lf 12550824091) (lf 1062975421309026468) (lf 3441009) (lf 12550824091))) (node (node (lf 9664798854) (lf 1925327) (lf 3080313) (lf 12080300084)) (node (lf 15100813469) (lf 119311307530437) (lf 3252619) (lf 15100813469)) (node (lf 16040468655) (lf 69825364451415) (lf 3293515) (lf 16040468655)) (node (lf 139100906021021) (lf 1071984270166769830) (lf 3187075) (lf 139100906021021))) (node (node (lf 7674638256168252850312) (lf 15906611405) (lf 8523833435) (lf 16913031292)) (node (lf 6778429477) (lf 6241869907) (lf 3490073) (lf 6778429477)) (node (lf 1532083) (lf 141302345490649) (lf 3178845) (lf 1532083)) (node (lf 17114325167) (lf 8389501029) (lf 98965710602256) (lf 17114325167)))) (node (node (node (lf 1335431) (lf 125908377247941) (lf 110621361574202983892762670) (lf 15771861020)) (node (lf 5838659603) (lf 16040714383) (lf 1139548160517701820) (lf 126458870415456)) (node (lf 2424870) (lf 68725718556749) (lf 3227955) (lf 2424870)) (node (lf 104465954128022) (lf 59930162274341) (lf 3359079) (lf 104465954128022))) (node (node (lf 4764917767) (lf 180325276237892) (lf 811091) (lf 15436374118)) (node (lf 8117414157133615939724) (lf 5839167571) (lf 141304359002361) (lf 139653412798566)) (node (lf 7315365933) (lf 139103053717709) (lf 3227973) (lf 7315365933)) (node (lf 4094124085) (lf 1612349146651181126) (lf 3539313) (lf 4094124085))) (node (node (lf 112710479126669) (lf 5436448837) (lf 141303956185305) (lf 12080472116)) (node (lf 303139) (lf 120960574963908) (lf 3350935) (lf 303139)) (node (lf 16040583343) (lf 15101321435) (lf 3391829) (lf 16040583343)) (node (lf 139100905906333) (lf 16644907238) (lf 3416479) (lf 139100905906333))) (node (node (lf 14161207443) (lf 5436465223) (lf 16980598971) (lf 125358553464916)) (node (lf 99517413499013) (lf 16846135515) (lf 3309861) (lf 99517413499013)) (node (lf 4094074917) (lf 123709890896033) (lf 3318163) (lf 4094074917)) (node (lf 21475344444) (lf 8389500973) (lf 123154966773776) (lf 21475344444)))) (node (node (node (lf 873787397950718084) (lf 954875284410613892) (lf 1076488969238724782) (lf 12080021539)) (node (lf 1237127) (lf 6510223439) (lf 69827243663423) (lf 138553498501216)) (node (lf 10994736881380318609442) (lf 105181121517887267174711324) (lf 3522869) (lf 10994736881380318609442)) (node (lf 16711622837) (lf 1603340847750348836) (lf 3539303) (lf 16711622837))) (node (node (lf 11208302727) (lf 22012362820) (lf 2056403) (lf 16643981347)) (node (lf 14966546583) (lf 5839151123) (lf 141304291885304) (lf 16913358972)) (node (lf 15906218149) (lf 9298167940976811344076) (lf 3424585) (lf 15906218149)) (node (lf 4094074925) (lf 131407277777095) (lf 3252619) (lf 4094074925))) (node (node (lf 11745239183) (lf 7315497029) (lf 140754200363224) (lf 139650057355316)) (node (lf 1351843) (lf 1540282755446358038) (lf 3547567) (lf 1351843)) (node (lf 11879678096) (lf 17114587355) (lf 3539285) (lf 11879678096)) (node (lf 1564735) (lf 909419) (lf 3539325) (lf 1564735))) (node (node (lf 434195) (lf 5302181903) (lf 2072701) (lf 136353669906516)) (node (lf 1026915284114751620) (lf 1810525) (lf 3309863) (lf 1026915284114751620)) (node (lf 103366442524850) (lf 8302034753247350751392) (lf 3473761) (lf 103366442524850)) (node (lf 2621500) (lf 110016824868412175078228012) (lf 138548129792016) (lf 2621500)))) (node (node (node (lf 4630814725) (lf 6912925767) (lf 24696963180) (lf 14228414548)) (node (lf 12550643867) (lf 794705) (lf 1720444884831944766) (lf 15772450916)) (node (lf 1925293) (lf 139103053766869) (lf 3375425) (lf 1925293)) (node (lf 12819341499) (lf 130307497435301) (lf 3285391) (lf 12819341499))) (node (node (lf 13355901063) (lf 1794253) (lf 1728691) (lf 17046683683)) (node (lf 999903581619568782) (lf 981901281160872082) (lf 3162371) (lf 139654620758136)) (node (lf 4228243495) (lf 69825498701915) (lf 3162443) (lf 4228243495)) (node (lf 8389107757) (lf 131407143297191) (lf 3449251) (lf 8389107757))) (node (node (lf 13892968591) (lf 15906513101) (lf 2056315) (lf 15302418532)) (node (lf 1351717) (lf 15034163412) (lf 3277079) (lf 1351717)) (node (lf 11289668610479358230546) (lf 1585320401457348688) (lf 3473751) (lf 11289668610479358230546)) (node (lf 1564859) (lf 1958123) (lf 3441023) (lf 1564859))) (node (node (lf 434205) (lf 14027448519) (lf 1711436586065559612) (lf 15301640278)) (node (lf 10847144907794593103878) (lf 68725718605909) (lf 3457321) (lf 10847144907794593103878)) (node (lf 12819308723) (lf 9445746396616225063072) (lf 3309923) (lf 12819308723)) (node (lf 1859779) (lf 1067481769849749676) (lf 98966515908636) (lf 1859779))))) (node (node (node (node (lf 1335429) (lf 6778560517) (lf 7449927727) (lf 125354795368476)) (node (lf 5704687621) (lf 16040714439) (lf 1153060609606910172) (lf 16912449622)) (node (lf 19864535076) (lf 68725987057741) (lf 3260715) (lf 19864535076)) (node (lf 12819259559) (lf 8634112179769926238370) (lf 3457381) (lf 12819259559))) (node (node (lf 13221798021) (lf 126457663250626) (lf 1007715) (lf 15301640227)) (node (lf 6241624093) (lf 123159329751244) (lf 1153061709118423230) (lf 15772467302)) (node (lf 1417261) (lf 123709890928797) (lf 3522881) (lf 1417261)) (node (lf 16845856923) (lf 1062977070777794724) (lf 3457393) (lf 16845856923))) (node (node (lf 9664798852) (lf 1794243) (lf 3080313) (lf 123157382692916)) (node (lf 15100813457) (lf 990910679573217476) (lf 3260675) (lf 15100813457)) (node (lf 12819226791) (lf 69825364418639) (lf 3342667) (lf 12819226791)) (node (lf 103915996946589) (lf 1071983720075411622) (lf 3219847) (lf 103915996946589))) (node (node (lf 7674638256168252833928) (lf 15906480269) (lf 8523833403) (lf 17047249022)) (node (lf 6778298373) (lf 8255168603) (lf 3522841) (lf 6778298373)) (node (lf 1466515) (lf 123710025179297) (lf 3277149) (lf 1466515)) (node (lf 2089151) (lf 7315693645) (lf 13087408144) (lf 2089151)))) (node (node (node (lf 1597575) (lf 117111747289221) (lf 140203773452495) (lf 136349911810076)) (node (lf 5838659591) (lf 1712209) (lf 1153060608667254972) (lf 15033262176)) (node (lf 2424868) (lf 68725718556701) (lf 3277107) (lf 2424868)) (node (lf 101167016493206) (lf 1603340847750594628) (lf 3424615) (lf 101167016493206))) (node (node (lf 4765048839) (lf 180325276237892) (lf 811059) (lf 1925155)) (node (lf 990895282853224588) (lf 6107603027) (lf 141304359002337) (lf 16643981419)) (node (lf 11879686309) (lf 121510330736797) (lf 3342661) (lf 11879686309)) (node (lf 4094124061) (lf 1612349146651181094) (lf 3359091) (lf 4094124061))) (node (node (lf 95118293049477) (lf 6241787981) (lf 141303956185273) (lf 15772057652)) (node (lf 319523) (lf 120960776315076) (lf 3416479) (lf 319523)) (node (lf 16040452239) (lf 140202833862863) (lf 3424597) (lf 16040452239)) (node (lf 851282596235411612) (lf 16644907236) (lf 3441021) (lf 851282596235411612))) (node (node (lf 14161240211) (lf 6376005711) (lf 17114816731) (lf 126458065109076)) (node (lf 125906229502117) (lf 14698569883) (lf 3326245) (lf 125906229502117)) (node (lf 1387141674136125476) (lf 141302345441489) (lf 3375457) (lf 1387141674136125476)) (node (lf 21475344444) (lf 7315497005) (lf 125353990062096) (lf 21475344444)))) (node (node (node (lf 1089541) (lf 1026932878448541828) (lf 1144045712696787118) (lf 12080930868)) (node (lf 2293782) (lf 6510223437) (lf 69826438225983) (lf 139653010145376)) (node (lf 1433773) (lf 123709890978005) (lf 3211583) (lf 1433773)) (node (lf 16644513972) (lf 130307766132933) (lf 3309933) (lf 16644513972))) (node (node (lf 13355786375) (lf 1486246157188972620) (lf 2056371) (lf 16644333688)) (node (lf 14966841499) (lf 6107586579) (lf 141304291885280) (lf 17046683755)) (node (lf 15906349229) (lf 9298167940976811278492) (lf 3457353) (lf 15906349229)) (node (lf 4094074909) (lf 131407277777063) (lf 3375481) (lf 4094074909))) (node (node (lf 13892722831) (lf 7315628109) (lf 140754200363192) (lf 14228676692)) (node (lf 1368227) (lf 1540278906820018198) (lf 3383707) (lf 1368227)) (node (lf 1466419) (lf 17114587343) (lf 3359063) (lf 1466419)) (node (lf 8523341883) (lf 876643) (lf 3359103) (lf 8523341883))) (node (node (lf 696339) (lf 7449862223) (lf 68726792364093) (lf 138552693194836)) (node (lf 1368103) (lf 53332555817045) (lf 3375401) (lf 1368103)) (node (lf 101167217918116) (lf 9445746397716005191840) (lf 3490145) (lf 101167217918116)) (node (lf 1614019) (lf 139104127590605) (lf 139647641436176) (lf 1614019)))) (node (node (node (lf 11074084997) (lf 5839052807) (lf 202317522370640) (lf 704547)) (node (lf 14698127515) (lf 663569) (lf 1720444884026638398) (lf 136354743648356)) (node (lf 1433763) (lf 121510733455517) (lf 3408193) (lf 1433763)) (node (lf 12685107355) (lf 1062977070778040516) (lf 3342703) (lf 12685107355))) (node (node (lf 13356032135) (lf 1925325) (lf 137454121795762) (lf 17046986878)) (node (lf 999903581619536014) (lf 1744981) (lf 3187075) (lf 139654889193596)) (node (lf 7449468967) (lf 53332690001999) (lf 3195211) (lf 7449468967)) (node (lf 8389107741) (lf 1071984270166999238) (lf 3473785) (lf 8389107741))) (node (node (lf 927837190414786694) (lf 14832738501) (lf 8523849851) (lf 15436636262)) (node (lf 3557138469) (lf 16644776148) (lf 3375385) (lf 3557138469)) (node (lf 1482931) (lf 193520556818524) (lf 3490135) (lf 1482931)) (node (lf 17114325179) (lf 1925347) (lf 3473791) (lf 17114325179))) (node (node (lf 696349) (lf 14966989007) (lf 1711436585126035516) (lf 15435874390)) (node (lf 11745419399) (lf 68725718605853) (lf 3506473) (lf 11745419399)) (node (lf 12416606375) (lf 1859683) (lf 3342691) (lf 12416606375)) (node (lf 1613893) (lf 1135037413930401964) (lf 13087506460) (lf 1613893))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15ca360c21d05a5 0x5ea361c4e10b7a 0x632076c0ed038e 0x117c24e46c582be) (w 0x1b2615682d48d8f 0x1b2e23c84290585 0x160a366c4290939 0x1b462d186cf8b9a)) (q (w 0x137c26b855705b1 0x17642ab46d3812e 0x172a36bc5310dab 0x1b6e2b886d98b9a) (w 0xc1c36ec35f08f2 0x10ec1e046df87e2 0x1b8e201849a8dc3 0x1b961a8834d0495))) (q (q (w 0x1b9e24384350591 0x175a374c469090d 0x1b642d146eb8bb2 0x1bbe20d84790ddb) (w 0x1954378c4ad0dd1 0x16da379c6510ca6 0x111c37ac5d70bb2 0x1be62e6851e8def)) (q (w 0x15ba37dc4690915 0xd842eb86fd8bb2 0x135c2d784308dff 0x1c0625684548b5f) (w 0x1c0e2c885a90ab9 0x632382c1e70321 0x17342a6470783ce 0x13442dd84468e13)))) (q (q (q (w 0x1bf637e85568e17 0x1494386c5790aed 0x144a388c3610e1f 0x153a0f5c1eb0df2) (w 0x10a424c454f8b7a 0x122238ac2d30e27 0x176428e471788d2 0x1c6e25786fa8e33)) (q (w 0x1c7617a83e30919 0x163438fc5d90b41 0x1c8e36884248e43 0x15dc22384d30b81) (w 0x14242b685448e4b 0x5d2393c115046e 0x9e438a472982c6 0x1334285427584ea))) (q (q (w 0x10bc1c94279822a 0x1c560e5848a8a17 0xb22395c1d503e5 0x57c0ba472d8662) (w 0xd8438781f28e5f 0x1cce2e685128e63 0x198e31b86630029 0x1cd62c385a90aa1)) (q (w 0x49239bc1cb02e9 0x1c642eb41df83be 0x154a39cc1f30e33 0x12b422b45538af2) (w 0x14842de85ba8e77 0x1cfe0f9873d888a 0x16043a0c5d90b19 0x1d16232849c8e87))))) (q (q (q (q (w 0x4523a3c43d031d 0xc9438d45098a12 0x175e38f85d68e93 0x175c24d471f8846) (w 0x1d3619587148e97 0x63a3a7c7190dc5 0x1cda3a8c0d701b2 0x16f42e7473782be)) (q (w 0x1be637c85ca8ea7 0x42428985cd09f1 0x1482289c0e502de 0x7d43aac4fb0b7a) (w 0x1d6606e81088eaf 0x17742adc5bd0ab5 0x16f429a475b85a6 0x8cc3afc5730ebb))) (q (q (w 0x11a4251476186c2 0x1d962da84c28ec7 0xffa3b3c0010a0a 0x1da61cf83a3026a) (w 0x13ea3b5c1c90249 0x1db62d284fb8b7a 0x1daa3b7c2f50599 0x1dc60ba876b8386)) (q (w 0x8dc00087650a81 0x1dce36d847c8ecb 0xe423bac2130ed1 0x57c0bb4777884e) (w 0x1dee1a082d28ef3 0x1df62a685cd0a65 0x5d23bfc3f70741 0x73409247818356)))) (q (q (q (w 0x3941c941c5838a 0x132e26684ca8f07 0xe3a266c16300e1 0x15342c182c3085a) (w 0x4c4092454d899e 0x1b140bb817503ba 0x59421f458382be 0x157e2bc855e8f0b)) (q (w 0x4923c3c0e50211 0x15bc1af478982ca 0x135e169855709ae 0xd823c5c45f08f1) (w 0x1b6c1b1478d853a 0x1e3e14e83628db7 0x133e2e584cf0ae2 0x12922e5c77306bd))) (q (q (w 0x604254477383ce 0x7e422b8229050a 0x1e461dc83bd007e 0x4923c9c2850451) (w 0x1be423d479588e2 0x1e660dc81f50f2f 0x1d5e0dc87570219 0x14e426984ff0219)) (q (w 0x14ea3cdc29d0466 0xfb423d479d89aa 0x14e23d0c1b90f3f 0x1e9627f87a38af2) (w 0x1e9e07b82190f35 0x1e62273c4d509cd 0x22c04b47a987ca 0xa8615083608f57)))))) (q (q (q (q (q (w 0x17f23d6c2050585 0x153c2e747af80fe 0x131426180008a9f 0x13161f284788987) (w 0x19223d8c09d0175 0x95423c47b3840a 0x4043c4818c8f6b 0x14d4116478981ae)) (q (w 0x5ca268c57309a2 0x57c32747b782be 0x1eee26a85008f73 0x14523dec29d0465) (w 0x1d9c08a451589aa 0x1de60ca87788ecf 0xe8a3dfc75f06c5 0x4523e0c0dd03fe))) (q (q (w 0x75425545058a0a 0x1f16213838e8f87 0x4922a0c541046d 0x11fa3e3c1c70382) (w 0x16a42d347c98df2 0x10943e5c5750b4f 0x1efc3de47cd86c6 0x1a8a3e8c29d0f9f)) (q (w 0xbca3e9c6a1095a 0xbce2378355013e 0x13e23eac6cf0a65 0x13542d647d78d9e) (w 0x10a26ac527084a 0x4c40ba401f803e 0x14de2d485368087 0x2143d747d989c6)))) (q (q (q (w 0x1ede0ca87b68f5f 0x6a23edc52103e5 0x65436247dd813a 0x1f861fc83a08fbf) (w 0xb0a3f1c42b0939 0x12f400047e58602 0x1f1c0ba44bd897e 0x1f9e0af8195097f)) (q (w 0x138c3f4c5a909f9 0x1fb60f384aa8fd7 0x6540ba47ef8672 0x1e523f9c15f0fe3) (w 0x1fc309479587c2 0x35c08087e68feb 0x1fde04f824a8fcf 0x1484270c5bd09c1))) (q (q (w 0x1fee23484a48ff3 0x1e323fec1f90451 0xa743b047ff8ade 0xa7426883609003) (w 0x35c0af877089a3 0x200e10983a28ee3 0x74a3fcc7f9012d 0x1e3a402c1370342)) (q (w 0x134e29284d30aee 0x2aa403c1b908f5 0xfc3fe48098136 0xb6437e83609017) (w 0x1f663ec8096901b 0x1e3a407c213059d 0x204e166881185ea 0x205615d8167087d))))) (q (q (q (q (w 0x12aa40bc09b00e1 0x1c3c1b1481983c2 0x20762ec84f69037 0x10fa40fc09f0155) (w 0x1e4a0d2c1a7034a 0x1bf41ae41a783f2 0x67e0cf81d08dfb 0x17a0e8c4711031)) (q (w 0x14940fa405f8292 0x15de1b185770af2 0x13f423d85a90ba1 0x6e428987870856) (w 0x4c40e944fd87ca 0x1de43f981d10a27 0xaf20e8c3bd0fce 0x175c20e479380da))) (q (q (w 0x1f9e20585d78932 0x115a40cc3530945 0x21433c4821832a 0x208432a845505b6) (w 0x1e9c1dc87910d2e 0x7fc11c87688f23 0x7e410c82310452 0x2ec14487f68453)) (q (w 0x1fde0fc86e5017e 0x1afa411c52103e9 0x1a5c25980f70eae 0xe823abc7910f4e) (w 0x8c2412c3a304c2 0x209e102810d0f4a 0x1072414c1ff059d 0x65422d482b87c6)))) (q (q (q (w 0xee43ab8655105b 0x14043ce82288eaf 0x864413810d0d46 0x1d5c16d86790d72) (w 0xeec1dc803f01ee 0x1e443d386970966 0x13f43b4868a8453 0xeec1dc81d10c8e)) (q (w 0x8e425686950d22 0x14e411881ff050a 0x86408684ff0af2 0x8a425887a701ee) (w 0x7d20e8c80b0f22 0x17642c04229837e 0x10be21783908777 0x10fa27ec74b0839))) (q (q (w 0x9241ef86610f26 0x10b41d6450187c2 0x1162330c2d70a73 0xa7c119474b85b6) (w 0x1e4620184988eaf 0x177238fc71f0931 0xe141e147938b7a 0x1044092479d8792)) (q (w 0x1df63be82349017 0x155a2c2c7530b09 0xd4c2534827903a 0x20c60ff83a4905f) (w 0x20ce01e803f031d 0x8c241ac287082d 0x4cc05747d58faa 0x107439083ac906f))))))) (q (q (q (q (q (q (w 0x20e61c283c08e43 0x108a41dc5bd0b49 0x1b4420e483d8b42 0x210621383ac907f) (w 0x163a421c3e30911 0x117c38f47938f26 0x190432786e48e3f 0x16462d485908dcb)) (q (w 0x11ea2c6c81d0b19 0x8641e3481d87ca 0x211e07b8401108b 0x212607b808b031d) (w 0xb3a2c3c5a90b0d 0xf2422d45a985ea 0x5d40ce85129097 0x20ec29a451382ee))) (q (q (w 0x8d4426c4250a6b 0x10dc0ba484f853e 0xbd4429c48b10a3 0x210c1ca48558586) (w 0x5ec0ba80dd086e 0x215e080818a9087 0x11f43a9c7530b75 0x16da42cc45f0886)) (q (w 0x110c16c885b8daa 0x216c16a485d843a 0x2aa42dc2ad0886 0x100c337485f813a) (w 0xe4c1dd855690c3 0xe0410e820505ae 0x155e01b83c28777 0x218e23c86ed0849)))) (q (q (q (w 0x8d2432c1ff0469 0x132c0004867853e 0x21a622f88628997 0x77a435c055017d) (w 0x4840e941df83ca 0x21be078817690db 0x1294438c14b0315 0x63a439c46903ca)) (q (w 0x51e0af86c5028e 0x8ca43ac719093d 0x21e621188778a6a 0xeba43dc29f0806) (w 0x10c0bb487d8702 0x16ee41d85ba8087 0x20ee07b81d50321 0x1e5a43fc4030839))) (q (q (w 0x14a4293488187ca 0x17840f8c1f10a4f 0x220e0ea818a8a53 0x78c0c88149017d) (w 0x221e14f8424910b 0xec2444c023015d 0x223610e888b8702 0x160a447c45d0919)) (q (w 0x117c23e4583828e 0x57c439876a9123 0x224e01d818a90e7 0xb222c7c5bd0b1d) (w 0x117c24d4895864a 0x1aac0df8608912f 0x4940f084a69133 0x4cc07a489b8f2a))))) (q (q (q (q (w 0xe402f489d8046 0x17e06a889c8073 0x1052239c3e108e5 0x7e4113441587ba) (w 0xe1e0fe8386844f 0x85215ec1fb0579 0x7dc10b421583ee 0x41606b8104842f)) (q (w 0xff220bc3dd082d 0xf6c1ff43fd87b6 0x3d606a80f487ff 0x2012079c0d501e5) (w 0xf7441a48058902 0xfd61e983f4906b 0x57207ec0cf01f9 0xf54206415d81a2))) (q (q (w 0xe0e1eb8382881b 0x1d2a075c0cd01d5 0x3143fb489d8966 0x9d61a382748fef) (w 0x2264c4c90001 0x131c00044c18982 0x131e28181148003 0x57208ac5070229)) (q (w 0x143c0ae45038a1a 0x576288815c8a0f 0x8da286c53d046d 0x150c11b450f8a7e) (w 0x14f62a282368a23 0x9ea11bc547046d 0x158c174427b8a92 0x14fe2bf838285d3)))) (q (q (q (w 0x10c21c1c57d0705 0x16cc21845438b62 0x9ee2ec827a8863 0x150a174c5d905d1) (w 0x16f421845438b9a 0x13962bc84e48863 0x1302286c5c50a19 0x171c26344c18b8e)) (q (w 0x143e2e3850e898f 0x13ca275c5b509d5 0x16d429644f38b6a 0x140e2da85028a5b) (w 0x452000c59d0001 0x167428841158b3a 0x136e2b684da8a23 0x13222a2c56d0ad1))) (q (q (w 0x15b429e44c98ada 0x13be28d84ee8a7b 0x52120c2410029 0x7dc00a41fb83f6) (w 0x7e60fc801483ef 0x520fec1fd0029 0x91c00a423b8476 0x146e32e8014848f)) (q (w 0x522a3c6570029 0x199c00a45498cca 0x15a632c80148ac7 0x522b6c65f0029) (w 0x190400a45798cb6 0x15fe2f380148afb 0x92a00ac5ff0029 0x186412540138026)))))) (q (q (q (q (q (w 0x26004824a8b3b 0x1672007c00f0495 0x36c1c3424b8c66 0x7f606d81fc870f) (w 0xe0a29fc0d30a7d 0x18a428d438381a6 0x151e30e85468a37 0x158a2a4c63b0a91)) (q (w 0x18842b445638c7e 0x15b6316856c8ad3 0x15f22bcc6250af1 0x178c2bf457d8c2e) (w 0x562fd80148aff 0xe922cec7890321 0xbd421c847f07c6 0x7d22d8c2cf0596))) (q (q (w 0x3941ca45b38e7a 0x394285816e8b6b 0x198a285c7330d9e 0x1ac4004800f0026) (w 0x171636783908b7b 0x1ea40fa84270a3e 0x122a2e3c0e507ca 0x17661fe85cd826e)) (q (w 0xb3c2f1c261086a 0x179e19286e70592 0x11c402181d302e9 0x6dc2d945ff886e) (w 0x18b61f288868c33 0x130a319c21d0c95 0xb5416c82b5043e 0x195e201864a8c83)))) (q (q (q (w 0x17f232cc2050d45 0x121a32dc1b9037e 0x1db421245d98bb2 0x197e0ff82cc8cbb) (w 0x7d22e3c1b90b8d 0xa7421246658356 0xf940fa85230b4e 0x17e02f80ae8ccf)) (q (w 0xac615882af0ec9 0x11fa39ec29d0469 0x1efc11a44cf899e 0x1db609a83fc8ecb) (w 0x1d9e07c80fb0ecd 0x10723c4c469094d 0x1efe1f187a98802 0x1d12443c16102e9))) (q (q (w 0xa6c11b4745867a 0x1374048489f852a 0x1c7421240918002 0x1c7614e84dd86c6) (w 0x128a0b0c1610fb9 0xd82450c4010672 0x5e2451c423092e 0xf5420e48a581ba)) (q (w 0x33408448a787a6 0x16b445148a9819e 0x165c1fa48a38af6 0x1fa42df45978a7a) (w 0x16ee2dd844a9157 0xbdc456c33d06bd 0x22c602980be915f 0x22b226cc00109b1))))) (q (q (q (q (w 0x9c10b48ad85f6 0x99424548b384c2 0x22de03984c8916b 0x22e61c084030759) (w 0x8d4087838d0849 0x149c0fa48bb853a 0x22fe0d585b2917b 0xd8a460c2050469)) (q (w 0x117c40e48c38536 0x98c0128216918b 0x22ea463c0af059a 0x170c3dd85c10f46) (w 0x232622585bf0b4e 0x19f2465c46308f9 0xa743e648c99192 0x23264648684919b))) (q (q (w 0xe52467c15f02f1 0x79c3c448d18036 0x66c281850491a7 0xfc4104854c8337) (w 0x140e0d888ca8413 0x934465c7c508f1 0x136404448d587e2 0x235e06e88ce89b3)) (q (w 0xe4446cc5870b7d 0x170a46dc3810892 0x2376224809709ce 0x234246fc381071d) (w 0xa442a048d181ce 0x1dc039831491c3 0x150428884c30ace 0x5e421b848a91c7)))) (q (q (q (w 0xf641ea849891cb 0x75c233849c91cf 0x23ae273809691d3 0x1262476c1ab03dd) (w 0x23be1a1836104e2 0x11ea478c1d703dd 0x1a426c47c58f8a 0x23d601381f691e7)) (q (w 0x42a47bc1010325 0x1fc30348f98032 0x4c007851a91f7 0x39c08748fd8012) (w 0x24063d185c091ff 0x23d202fc05f119d 0x9442a648f581aa 0xf5c1c74903849a))) (q (q (w 0x119c24d490587a6 0x22c07b8192920f 0x242e36180969213 0x233a478c1b111e1) (w 0x3c2b4490d8396 0x243e34180130012 0x1d7e1b0875f0469 0x244628e86eb0939)) (q (w 0x43228cc51903b5 0x7ba489c1f30eaa 0x24560d789119222 0xb0a48bc8e90e4d) (w 0x21d40f942af855e 0xccc19085bc90eb 0x246e236848c9233 0x8d248ec58d0219)))))))) (q (q (q (q (q (q (q (w 0x8c248fc4e30a6e 0x1f5c0854921840e 0x11cc0d088868faf 0xb2c12f82169247) (w 0x148447649258592 0x22c04b84e10fe6 0x249e0ff823091db 0x7ba494c009042d)) (q (w 0xcf429e492b8f2e 0x1c3c1af433d8686 0x24b625687168687 0x4343f5c7eb012d) (w 0x24c607b808b125f 0x24ce0af818b0d8a 0x23b448980f7031d 0x57c0ca893303aa))) (q (q (w 0x13843d5818e91db 0x7cc489852101ee 0x232647688c88f57 0x22ea49ac4ad0f11) (w 0x148c27d875d0b4e 0xc0c1af49378a42 0x24ee185835e9273 0x24f61f084a30d71)) (q (w 0x5ce06c80d502e5 0x11e249ec3dd1279 0x1f240fa493f88c2 0x250e37c81f49283) (w 0xe1a4a2c4e10fb5 0x13ec3ac438787be 0x251e0a684148eb3 0x7ca45ac8b51259)))) (q (q (q (w 0x11ca3a7c45f0e9e 0x169c20e494985da 0x253622f84989297 0x24ca4a7c04d015d) (w 0x24ce49b81f303aa 0x24de0ca88730fe5 0x180a4a8c1e310ad 0x12b449b495380fe)) (q (w 0x25561408416926f 0xe3a392c72506c5 0x85a4abc20307e2 0x9b41d6495984c2) (w 0x7441e0495b84e2 0x257624883bf03a3 0xaf20d3c03d034d 0x1c342e0495f80da))) (q (q (w 0x100c22f85d692c3 0x258e25984588baf 0x13f24b2c4b108b1 0xb3a27ec3e508be) (w 0x87443d4967864a 0x25ae1f183a692d3 0x1d822abc0350aad 0x25841b0496d843a)) (q (w 0xef408249618886 0x25821dec03f0296 0x1f2c1b14961853a 0x1b6c23f496f8846) (w 0xefc3d383c08db7 0xf241c2839e8f4f 0x21c60a6887092e3 0x1f7a4b9c1030f39))))) (q (q (q (q (w 0x122a449c15f1126 0x25d623484ad10e6 0x4124bbc21d05b1 0xe143d3403b8076) (w 0xf2422b49798792 0x23404784ca92f7 0x25f62a082370c82 0x102410d827504f5)) (q (w 0xeb213ac6eb0daa 0x21c43ca427b8e06 0x25fe0ef84a9094e 0x198636a87410cc1) (w 0x123a4c0c5310465 0x2540c74983864a 0x261e1c08390930b 0x2c605880b50151))) (q (q (w 0x133e18383eb099d 0x126a4c4c1bd03e9 0x110a37bc45f0dee 0xe1421f48d991b2) (w 0x5d40b188f49317 0x2fa0b1c2cd02f6 0x240411848f580ba 0xa0c05f4901888e)) (q (w 0x263e09a80f2931b 0xb324c8c40f078d 0xd4447a4993873a 0x26561a984a891eb) (w 0x14ea4cbc3310919 0x7a44174999917a 0x1d324cdc4b308d2 0x97c165499d8966)))) (q (q (q (w 0x1e8c118499f8592 0xf2422a49a18b26 0x269629381f29347 0x11524d3c323059d) (w 0x31c1bd49a98962 0xe3c368841a9357 0x26b61fd80f28da3 0x11524d7c0c506ed)) (q (w 0x259e3738967072e 0x128e2518947094d 0xb224a3c3e3132d 0xaec16449b1864e) (w 0x26d609c83fe9367 0xa0613f82810951 0xdd23cfc1bd0f3d 0x26aa194c329018a))) (q (q (w 0xa7c21149ab86a6 0x26e609b83fe936f 0x11fa4ddc75d0a41 0x6e40b749bd8372) (w 0x270607b810c937f 0x10e41d1898f073d 0x27160f381929387 0x7b2395c72b0325)) (q (w 0xa3c1bc49c783aa 0x272e19282c69393 0x3f24e6c4af0dd1 0x4cc07949cf89e6) (w 0x274e0e5817893a3 0x3c00480130a8d 0x7840b049d58ce6 0x7860a2841682c3)))))) (q (q (q (q (q (w 0x8da4ebc21d0461 0x11524ecc25705c6 0x9c07949db85b6 0x4940e2891a93bb) (w 0x1e404384ca9237 0x278615d84cc93bf 0x4924f1c1df0ff5 0x122c2438137033a)) (q (w 0x279e1fd83a493cb 0x27a60a7828d0829 0x8741d8858d1151 0x34c06783c90c56) (w 0x27ae1028392819f 0x26fe06680d1137d 0x27b631780cb0b05 0x22a21ddc2ad0775))) (q (q (w 0x22c4f649ef8f76 0x22a24f6c195012e 0x27b64f684e30fd2 0x1e4242cc1bf10b1) (w 0x170a4f8c4430dea 0x18d631a844513de 0x40441c49ed93da 0x1c4e38982d49073)) (q (w 0x8524f7c43d02ed 0x3bc3f049f381e2 0x27d60d5848c8fc3 0x27de20083390951) (w 0x8524fcc29d0845 0x12c422b49fb84c2 0x17162e284f893fb 0x27fe22f83410931)))) (q (q (q (w 0xf04500c2870ff9 0x185439989be9407 0x13e445449bf93da 0x21430a49bf937e) (w 0x4e41fe4a0593da 0xc044614a0784ce 0x282625989da9187 0x26fc31c8a050c36)) (q (w 0x283610e87bc9417 0x122c0e284110c56 0x17e40f38331094a 0x18bc06587a300fa) (w 0x281430d89ed0c2a 0x32e4df863908d2 0x32e06584ff1151 0x22a427f870d0f19))) (q (q (w 0x32c315c63d0682 0xb32317ca0b0c46 0xcc44cb88a9886a 0xf8c0d581b70bf2) (w 0xe4c1c8816f03fe 0x185406980cd01a2 0x1b3c2bd851513da 0x12b431540cd8ae2)) (q (w 0x188c4df86390c5e 0x1e32067c0cf1416 0x33c31380cd0682 0x26fc31c8a050c36) (w 0xce40f38934819b 0x18f425680ca81a3 0x32e4df8639019a 0x12cc066c2db0bcd))))) (q (q (q (q (w 0x18e406780cb0c46 0x32e502861b137e 0xd7a067c27f06f9 0x32c31a40d38682) (w 0x9b4214877a8197 0x5943ee45f991de 0x186e45181f28c2b 0x852065c0cb0c3d)) (q (w 0x1e4c3c8461f804e 0x189e13389b48c47 0x2762315c1951125 0x11a42ff462f87a6) (w 0x82618682088bff 0x165a31ac4691169 0x6544ba459787a6 0x9d61a382748c73))) (q (q (w 0x1160228003008d 0x11e0a9811702a9 0x240a0a9c4ad0c69 0x93c46a4155849e) (w 0x9d614982748c6b 0xbde17b8301046d 0x22da180c3810f05 0x264a31ec0cb00f6)) (q (w 0x122c24788e5086a 0xb323c1c1cb0662 0x239424784351166 0x1e4e19881cb0e2a) (w 0x123c449ca07015d 0x1df63be82c29167 0x1c5245ac4af0ec5 0x123a38ac46b0642)))) (q (q (q (w 0x65422c48b784c2 0xad404682d691ab 0xb7c1bb4903843a 0x264e0f384a692eb) (w 0x1b6e14e83e50db5 0xe041d6c21d0759 0x8b4155865e936b 0x1e8c2db86d505a6)) (q (w 0x1a7447e49bf8b82 0x2766234843e91fb 0xd224f6c08d05a9 0xb5a1a4c50f0ad6) (w 0xf9c1c7450f843a 0x7d22b5c42d0406 0x1ed416148819102 0x1ed636c8709061a))) (q (q (w 0x2072502c4110955 0xf7440547778eee 0x33c1bb480b878e 0x281e2568762819f) (w 0x108a505c32b0919 0x1bfc3c84a0f827e 0x11941a284988dff 0x2e606380b89423)) (q (w 0x32c1a283470e4d 0x7c60f885d49427 0x285615282a30011 0x121a50bc4af11a5) (w 0xb3250cc5d907f2 0x93c1af4a1b8872 0x32c3b34a1d86c2 0x12f606584bc8ecf))))))) (q (q (q (q (q (q (w 0x1302000c0cb0001 0x32c15844c18196 0x132e06584ca8563 0x1322261c0cb0985) (w 0x32c28444c98196 0x9e606582788a13 0x131a282c0cb0a09 0x32c08a44c78196)) (q (w 0x19060658640822b 0x245a048c0cb0121 0x32c39349178196 0x66e065819a8e4f) (w 0x1362471c0cb11c5 0x32c47944d98196 0x25f6065897c91e7 0x159a065c0cb13bd))) (q (q (w 0x39433e45118a22 0x2400785788acf 0x8da4efc6910026 0x86c1164a1f8996) (w 0x97c45b4a218522 0x288e03e8600916f 0x4e609c8137015d 0xc4a3eac7d5071d)) (q (w 0x106a2b2c50d0aca 0x1bac204849904de 0x28962df85a70b6e 0x150208ac1150a31) (w 0x12aa28cc33f0676 0x3dc4224a2783be 0xf6c1f08488908b 0xe7c30f83a09453)))) (q (q (q (w 0x8fe1ef83db047e 0x43230fc0f7078d 0xf7c1ee8233108a 0xde01b87fc908b) (w 0xefa515c0e5021d 0xf7c1ee83c1007e 0x1124455810c807f 0x28b651486b49157)) (q (w 0x13f2517c45f0dc5 0x3744184a318806 0xea41e6823e9063 0xfb43934a338d3a) (w 0x100c48e83b2946b 0x28de082818a923b 0xee0c5803b0319 0x28de315815f146d))) (q (q (w 0x8b251cc7030d81 0x1d744224a3b843a 0x10942d685a50f76 0x3943dc818a947b) (w 0x1ee6086810f01ee 0xf741e080f71155 0xf9420e48ab87be 0xe844ee839e947f)) (q (w 0xf7c1ed811d13bb 0x290e155843e9483 0x29161ee83e10fdd 0x28b2523ca410d39) (w 0xde2516c1ab0372 0x109c1d64a49864e 0x7643714a4b8dc6 0x293e1a984aa949b))))) (q (q (q (q (w 0x2062387c70f0f19 0x1e361ee83e10962 0x14060af8501031d 0x56e0ac815b0ecd) (w 0x1412528c1bd0e4d 0xbf423c44eb89d6 0x6e42d94a5388c2 0x295e0f3882e94ab)) (q (w 0x26964fc89a50b59 0x143a52cc0dd021d 0xd40824a5b8daa 0x297e203872694bb) (w 0x193a530c16d03e9 0xf6c1d04a63810a 0x163443e4a6587be 0x299434e8a678f0e))) (q (q (w 0x414201800301e6 0x193c091811d0d4e 0x1ff41df411d81ee 0x1ae408e810314cb) (w 0x9141f08181094a 0x4761ee882107be 0xc0445c822b0845 0x1eec36787410b5a)) (q (w 0x43c20184f909ee 0x1dcc35c430181ca 0x208432783e10602 0xf7c08e83c10d4e) (w 0x4764108a4707ba 0xc061ee83e11031 0x115a3b9c45f08f5 0x1d041d6411d823a)))) (q (q (q (w 0xd8437f856f084e 0x1bfe1a08403053a 0xf7c1ee87a70d4e 0x12cc34884ad0d72) (w 0x1fca3d3c683023a 0x29143b048198356 0x2574353821d053a 0x12c434883df07ba)) (q (w 0x12da522c683023a 0x4763d3811d05b6 0x9141ee803f14c9 0x1d0c1c7403f87be) (w 0x1a9c2018381136a 0x1a0c1f28205007e 0x1e9c35a811d0ce6 0xfe22d8a450d72))) (q (q (w 0xfc34e811d047d 0xfe0ca845b148a 0x1ad401f85c70c9d 0xfc520411d8f4e) (w 0x19ca01fc11d0d3a 0x1a4416d811d80fe 0x8fe306870d1022 0xaf222dc94b0ba1)) (q (w 0x140421f81050016 0x92409183e102be 0x92601f83c907be 0x1a42280c2ad0585) (w 0x168420e43018602 0x1d0e20183e50e82 0x1cc21a1c34303e9 0x1fec50381d50672)))))) (q (q (q (q (q (w 0xf9451e47a7895a 0x29624a5c3890796 0x7fc2bd83a50f76 0xf7c1ed875f06c2) (w 0x8cc1d589f88ebf 0x1484291875d0b4e 0x12ac0ea891303e6 0xf24353875f0672)) (q (w 0x1e9c35a894b0d3a 0xa7401f83dd07c2 0x228c3dd87b88ebf 0xa741a0873103aa) (w 0x1eec291861a8f4f 0x1e9c464461b8fd2 0x43c1c480e50c9e 0x27e23d3c29d0c36))) (q (q (w 0x7fc20182350a6a 0x1a741e483a50d4e 0x186c08780dd0f4e 0xf7c1ed875f0d72) (w 0x1c9a30dc29d007e 0x1a423afc3e907ce 0x193a3d3c61b12ca 0x117c2e388811032)) (q (w 0x258c35c87b98d6a 0x1a7430d86910f4e 0xc0630d83008f4f 0xcac0fa823f0a49) (w 0xf8451484870356 0x113430d869107b6 0xc0435c87b9007e 0xfc34e87a7089a)))) (q (q (q (w 0x7d438c8790847f 0x193c35a81b908be 0x21d40ea8a3712c6 0x48c4b286b90806) (w 0x48e353861b0d22 0x100c48e883b10e9 0xc0436986b90116 0x48c2268683043a)) (q (w 0xfc11f83c90d4e 0xf8425884a28247 0x91630d8691048a 0x22c04b866109bd) (w 0x1ad43a781d50322 0x87448e80f712c6 0x1ae4201861b0d22 0x8fc1e486a7048a))) (q (q (w 0x1a0c01f81230672 0x19cc1248a628247 0x1a4411f812305b6 0xcac24341238c36) (w 0x1eb211fc3db07c2 0x1e42122c4790a9e 0x1e3434842498eb6 0x10b42c783ac8603)) (q (w 0x100c3c882490bba 0xa743984249843a 0x12940ea893d0672 0xfc091844f0d72) (w 0x1ae418083dd07c2 0x1136072816e8603 0x476192811d0c19 0xf6c1f08487047e))))) (q (q (q (q (w 0x8fe01f8123089e 0x7d22a7c755021d 0xbd451481ab09a6 0x113c1f083db090e) (w 0x1a42269c03f0246 0x193a11fc4d3047e 0xf2434e85c7032a 0x8fc35a803f0246)) (q (w 0x14a62948a2e89a7 0x224421182930c5d 0x1bac36c85a70f22 0x147428f852304f2) (w 0xf443cc81f507da 0x7640eb840308be 0x6543278a2d0a52 0x134c353803f089e))) (q (q (w 0xc04091823f0d6a 0x48e03a8a1e807f 0x23ca11fc15902dd 0x14bc10543018036) (w 0xbf415744d38996 0x38408742af840a 0x59c04988168b1f 0x88c445461b8576)) (q (w 0x75c483422381f6 0x282c08e848c8ce7 0x7d40d583db07c2 0x112c2e185270d22) (w 0x28ca08ec03f0d62 0x108c19c828f1492 0x22aa341c4030f22 0xf9443f86a7079e)))) (q (q (q (w 0x112c2df85a70712 0x66a34ec03f0d62 0x150a0cdc3d100d6 0xf7c1f0853f1486) (w 0x57c34e819b0d06 0x193c3068279018a 0x23c40dc81bf03b2 0x117c3cf81f503e6)) (q (w 0xf4408e86b5096a 0x170c29386910922 0x16dc37585b90db2 0x1ac422585bf0b4e) (w 0x4f4086411d807e 0x100c42286a68337 0x1e8c2e187bb0846 0x112c2df85a70b82))) (q (q (w 0x47414e803f0d62 0xf741f08a4e823b 0x1a4408e86b903aa 0x112c2e1852703e6) (w 0x1f0a1e8c03f0d62 0x47435c83dd07c2 0xb8c23c43df8672 0xbd44fa453f88c2)) (q (w 0xf6c1f0835f03ea 0x170438685c30a4e 0xfc35883d10896 0xf8425d84a487b7) (w 0xd6408e86b907ba 0xf6c0ea803f07a2 0xd8417c889e823b 0x23c26543d186be))))))))) (q (q (q (q (q (q (q (q (w 0x4740f943db811a 0x1ac422585c30a4e 0x149c0f983df007e 0xfc358844b0b86) (w 0x4762058504807f 0x1e421eec03d0ff9 0x80c11643df88be 0x11e4127841a8407)) (q (w 0x169c2dc86d907d6 0x75c28443e18b7e 0x2104371460d83b2 0x1a0e15687b48c9f) (w 0x1e44348c427075d 0x5041d7469d8806 0xbd41b143af827a 0x14f407085088d4f))) (q (q (w 0x1ac6017810c81c3 0x9de13b826f0845 0x142235ac353142d 0x132409e81990252) (w 0x16cc086810f0d73 0x432398c08f0e7e 0x141c2d7475b81f6 0x23a2089c3d90226)) (q (w 0xb5a283c237068a 0x1e361ed84cb0d62 0x439883d70225 0xb8c4714001811e) (w 0x1eb410f8155120a 0x1c2415688c1040a 0x17043d185b90d9e 0x44e16b82730106)))) (q (q (q (w 0x1eec2db82ad0001 0x112403b80830b86 0x72c195805e82ab 0xfcc23d405f818a) (w 0xb5c017810a87e7 0x103420d4791811e 0x123422e84988f33 0x118e231847a8933)) (q (w 0x4343d3c11101f9 0x23dcc10f01d6 0x1eec2db82ad02d2 0x1dc04184490b86) (w 0x13c427687b88003 0x87410f84c10992 0x1b54041807705ae 0x11242e187bb0b6e))) (q (q (w 0x447544f1855a 0x43a000c4490b86 0x1ad432a41298252 0x1cc23dcc6530c8e) (w 0x1eec04280830c9a 0x112442d808d0b86 0x1eec39847c38002 0x193403b84490b86)) (q (w 0x1b541568113010a 0x552089c4490b6e 0x13240ae4155810a 0xe2c1c685af0f22) (w 0xb9c29f82c30a06 0x57636a82ad05c6 0x9cc0ae878d046d 0x44c104815505ae))))) (q (q (q (q (w 0x1c242e187bb055a 0x16dc36a85b90db2 0x21432680770892 0xafc06289748227) (w 0x21439884f082ab 0x1dc22485c30f76 0x43e1864d0226 0xfca000c083010a)) (q (w 0x7a43fd4113837a 0x3ac084415d8822 0xe2e0d8846285cf 0x14121c6c0f90e4d) (w 0x6408743f3939e 0x119c0cc849c89e3 0x43409f841e8b5f 0x1a2c35a86a28e63))) (q (q (w 0xc3417e85408f1b 0x6ce0d9823e8f23 0x271a11fc4850749 0x8c4e844858356) (w 0x36406b818a8f87 0x211610f8230902f 0x3ca42dc4111169 0xfc092488187f2)) (q (w 0x1dd601f8774824b 0x160a2cec03f0b39 0xfc0e24583807e 0x1f1e01f87c6838b) (w 0x1fda3b4c03f0ed1 0xfc3b847f7807e 0x77e01f81de8ee3 0x226a3b5c03f0ed5)))) (q (q (q (w 0xfc439488b807e 0x2601f800890e7 0x4a007c03f001d 0xfc4944013807e) (w 0x12fe01f84be9137 0x18e2455c03f126d 0xfc4bf4639807e 0x23a601f89e4916b)) (q (w 0x246a482c03f13c5 0xfc50a4907807e 0xfe01f8a269237 0x15f248ec12b01d5) (w 0x3c2b649298012 0x1c9249bc0090026 0x3c4944725853a 0x3540bb49298026))) (q (q (w 0x95420d493d81b2 0x10ae215816e9297 0x258e0d681b50a11 0x11f24bac0850ca5) (w 0xe041c9442b8856 0x974062837892ff 0x28124e3c4870bb2 0x71437d49cf83d2)) (q (w 0xe561f283948df7 0xd2237dc4af0df5 0x77409249d185c6 0x4e424649e383c6) (w 0x4c007801493cb 0x10dc41749f58012 0xd541ab89de940b 0x1fc39b8612942b)))))) (q (q (q (q (q (w 0x101e2038422942f 0x217e0e2885f0249 0x28741ed826d046d 0xd040418361115e) (w 0x287e21d818a915f 0x132a513c1a90249 0x2542bc4017802e 0x20c26545798126)) (q (w 0x93c1164a2980ee 0x28ce205849a945b 0x28de2e087a31089 0x6e43d0860d03d9) (w 0x1ec409247a188be 0x102c20e47b193c6 0x278c0e289e4947b 0x10cc21d819303c6))) (q (q (w 0x185c3bc863693cb 0x24c3314a4181aa 0x1c0c4464a43812a 0x280c1e147038a1e) (w 0xf0c41a83c09407 0x291e03f860e948b 0x108a527c07f0c09 0x23c2644a638f96)) (q (w 0x29a600d873c94cb 0x1c3436488af05a5 0x144a457c2ad0abe 0x2072289c1750ed6) (w 0x1e540b04a6b8dda 0x2840924161824a 0x29b61a885bc8143 0x29be13a821b1301)))) (q (q (q (w 0x582538c3f90249 0x174c46541618f8e 0xf942a885530b0e 0x27ec1d048cb8f5a) (w 0x130c28c49fb8746 0x29ce29385ac8a33 0x1cd6421873510a9 0x18223bfc77f0429)) (q (w 0x1cd603f87350396 0x181c4ce81cb10a1 0x764363484380fe 0x21561f58a3490a3) (w 0x25a465c2051195 0x247c04b4945928a 0x28d610a8768923f 0x29d61a5834f0b79))) (q (q (w 0x25aa53bc21d1171 0x27a4255496b83fe 0x20cc0fc49e9817e 0x24c04a854894f3) (w 0x874330898094f7 0xbf439349818806 0x1bf43604a7d861a 0x109c13d46fd853a)) (q (w 0x9ee124821d0d82 0x64a53fc4030682 0xd4c4d74a8183c6 0x2a0e16e8458935f) (w 0x2a161a284650491 0x2a1e24683f70b79 0x106a249c4930835 0x71445945358a6a))))) (q (q (q (q (w 0x2a2e35a86929513 0x1bea065c0cb05ed 0x234c35e42f78656 0x9ea37dc3390682) (w 0x1f2c1b0427b8806 0x25ec34547cb8836 0x25ec3034a8d8d1a 0xa2c3c44a8f8c12)) (q (w 0x1e72548c469094a 0x2a4e20b87fd0296 0x2a5610c80f70f39 0x23ae36488eb0ac1) (w 0x1f740924a978682 0x55c44187e28fbb 0x1f8e02c812482af 0x22061cf88810745))) (q (q (w 0x1a763a086eb0d39 0x1820a2c1451071 0x4043ee4a9980ae 0xc8424547dd8326) (w 0x1f764f187dc8643 0x2bc04f80510b79 0x49254dc9190156 0x4bc1d046158c2a)) (q (w 0x2cc054412f93ba 0x2ce3fd8a07016e 0xbda54ec4111209 0x10543fd499b9336) (w 0x20fe41f8986882b 0x49420b804b1531 0x16724aac0c312aa 0x11b4538459d93c6)))) (q (q (q (w 0x285650a88d294e3 0x12341fc89e30c29 0xfdc19984868c2b 0x2a6612885968667) (w 0x7d426481290c19 0x149427f808f03e6 0x22bc03b8083152e 0x25e432441298682)) (q (w 0x12143fd48af8802 0x12161f18401125a 0x176254fc2dd1345 0x21dc20f4aa184ba) (w 0x1e7420083e30432 0x45c080883913ba 0x19220fc3850792 0x8544e140658192))) (q (q (w 0xf2406c80071316 0x122c538848e90ef 0x2a4420a49c3838a 0x29c65508486882b) (w 0x1fda550c3e30849 0x104c3ce8a93007a 0x2a060808a809547 0x278c0808aa31071)) (q (w 0x122c43b8a19038a 0x21de1e4832b0666 0x64c20980951525 0xf2408081e31072) (w 0x3543bf88809527 0xa4c537477f800e 0x2a8e0ff888094df 0x169c21184850849))))))) (q (q (q (q (q (q (w 0x12b42aa85510a4e 0xd642568a9e890b 0x169c55086f2953f 0xb4c37e855d05ea) (w 0x3443258633053a 0x2ca37ec65508ea 0x17f413381c50822 0xc14379848b0bb2)) (q (w 0x2a7c32487ad05ea 0x185c23a82bf090a 0xa7432a84ad08d2 0x1eba059c2ad0dfa) (w 0x2cc32386171336 0x1cf2059c0850caa 0x121627883058f4a 0x270a37ec64d0251))) (q (q (w 0x10dc54947a58656 0x230243bc8770f4a 0x27941e3499b9332 0x18c01b81e10286) (w 0x15402680b100c2 0xde42f286e506a2 0x7144cd828f053e 0x185c06288b30356)) (q (w 0x1ebc19583890922 0x1bf432384b30c8e 0x179401b806480ab 0xa7c3ce8413029e) (w 0x40441c8145051e 0xf243d787a5083e 0x12cc30b80550c92 0xde04286fd0c8e)))) (q (q (q (w 0xcac1bc828f10f1 0x25a42f287af018e 0x192c319827b0672 0x191c25980370cae) (w 0xab404280b30dfa 0x1562088838806f 0x297a032c40f0fd9 0xeac21140b3880a)) (q (w 0x53e38881f4828b 0x7864f188f7120d 0x1be03782ef0579 0x6a60b287850352) (w 0xbbe01b80850ca1 0x28520a1c14314b9 0x24f42c1441f8d6a 0x21561e988548dfb))) (q (q (w 0x2ca3afc3d30ebd 0x24f428940b387aa 0x58c00189588a27 0x123421e82cd073a) (w 0x5ec1988175086e 0x1e0c3c941638396 0x18560e2861482f7 0x23a23c1c1031309)) (q (w 0x2a0a3c9c78910b6 0x3bc4f14879832a 0x72c195885291ef 0x261654c842290a7) (w 0x29b24cdc4370325 0xa1c1ee49e5869a 0x297630681f2942b 0x1ec252fc12d0839))))) (q (q (q (q (w 0x1caa3d8c9e310d6 0xa64509472b81ee 0x2a5c50b486b8846 0x1cdc37e808b149e) (w 0x4a250bc037032a 0x285c34986bd0d5e 0x285e03f85fa8253 0x12b443c4a4f9156)) (q (w 0x4a4536c2ef057e 0x221e0e188869507 0x814182c305021d 0x72c46780dd0d3e) (w 0x2a4e54182ef148e 0x64c1e381a7007d 0x6a409281010822 0x1e6a01fc1df070a))) (q (q (w 0x290c4e280f7043a 0xafc0af803f0d52 0x3c40e5863708d2 0x72c4678a9301de) (w 0x2a0c09482ef148e 0xf24207895c807f 0x29b43494a83870a 0x1cd201fc129007e)) (q (w 0x210a094c699040a 0x62c07b81290e06 0x22c09289e312a2 0x29042c188870086) (w 0x12cc156819502be 0x4a601b8169007e 0x26740e584370fe1 0x198427b810e8e07)))) (q (q (q (w 0x1fc547821d0806 0x1de42c180dd0116 0x1c0c50b87f5032a 0xdc01f83890966) (w 0x267452741298252 0xfc01b812908d2 0x4a62058874806f 0x291c177805f007d)) (q (w 0x290c05f4583806e 0x3144f189e500ba 0x123c07883f70b7a 0x45c0e5871511ca) (w 0x21419587a50ca2 0xdc31b803f148e 0xce413d405d8b06 0x278c54080bf0d52))) (q (q (w 0x16431b815f1486 0x26c04e8663024a 0x3bc07880c50156 0x291c19581cb119e) (w 0x1af42c18637055a 0xdc01f805d095e 0x1a44371403785de 0x2a6c4498906807f)) (q (w 0x17631b81c51232 0xda177c4130ff9 0x75424f40378002 0xf1421d84010326) (w 0xb5410c808b0786 0xd0436a86eb0ef6 0x160e04a8562893f 0x1422348c08b1501)))))) (q (q (q (q (q (w 0xb52094c60d0252 0x7140a94703811e 0x1894302815d083e 0x864493441f895a) (w 0x180435a88768e2b 0xe14335877f0966 0xf741e147358792 0x217c21e895087bb)) (q (w 0x16745218213059a 0xa8c1ba477b8c6e 0x1fc653183608eff 0x173623485cd0dd1) (w 0x18523fac1010249 0x3dc3c6818f086e 0x45c087810d01ca 0x210e3a886130b3a))) (q (q (w 0x167243bc1d91465 0x12405747518ea2 0xd4402b80be910f 0xfdc10683a480af) (w 0xc7419685bc91cb 0xc9406288b2920f 0x106e14c841a9233 0x2bc24680251151)) (q (w 0x249e19280c51126 0xcc430280d30c25 0xd54494499d85ea 0x293e1a089609483) (w 0x298e192832b0c01 0x12bc17b85cd1539 0x6ec28442f7864a 0xf9c20d4a6d835e)))) (q (q (q (w 0x150220dca11046e 0xb5432082b30ad6 0x15ae36a834104ea 0x11a425783530f25) (w 0x7d408889628f27 0x2a4e2648a8f94ba 0xd1429e82990405 0x287c1e3420385a2)) (q (w 0x1b3410c840103aa 0x1bac16a82d90e26 0xc55146cd8daa 0x86414387fd0462) (w 0xe141e4879d0782 0x178c37342878d16 0x178e198872d059e 0x125c29e82990845))) (q (q (w 0x5b406f81ed0c1a 0x149c3dd85a7021e 0x182c22385c30b7e 0xd1c1a2807d0c1e) (w 0x24640d5850a952f 0x25440628a889233 0xb340ff89190c52 0x16e44e38435086e)) (q (w 0x25424e3c325088e 0xde40e28a71086e 0x271c31b80c51166 0xa3c11a49c7864a) (w 0xb340ff80c506f2 0x150a538c325086a 0xe0c087816b0926 0xaac119821f0992))))) (q (q (q (q (w 0xe2403a80810752 0x124c43282cc8927 0xa3c538848707c6 0xc9419c80c506f2) (w 0x16fc3dd87a30b4e 0x111c2e185b90b82 0x31408b877a8927 0x271c24986370f4a)) (q (w 0x124e19c8325152e 0x10d4235889b0599 0x124e0cb849294e3 0x1eec530ca61021d) (w 0x111c2e18a898a4e 0x2a6603e860f152f 0x2464058862903c1 0x120416681ff04c6))) (q (q (w 0x73421a843714e2 0xc942f383671166 0x2c43a841e186a2 0x78424385d904ce) (w 0x179c1b388b3039a 0x16e454c89c7064a 0x55c0b741e1888e 0x22cc02e81ab0202)) (q (w 0x1bac4e3836706a2 0x43c27c84f70e66 0x179c0f0869f01ca 0x4a202eca99064a) (w 0x5ac06f854308ce 0xb341c182ab021e 0x8d410f81ff0992 0x1d404083a9137e)))) (q (q (q (w 0x1e8c2e187bb0b72 0x16dc37588e70b82 0xc940628379051e 0x4c0fb41578712) (w 0x84c106824b001e 0x92c045859c82d7 0xaac1998a1905aa 0xd340b582cd086a)) (q (w 0x1b540ab832506a2 0x1dea0abc4470b6e 0x1e9408b8325018a 0x2a6402e81570c6e) (w 0x4c0fd82cc80bb 0x92c00780091136 0x65c249805c82af 0x3dc2bc874680bb))) (q (q (w 0x43439685e3101e 0x1f4302833105c2 0x1a4c22385c30f76 0x19d202ec19700ba) (w 0x17601b805d152e 0x18520b7ca4f0c1d 0xe5c4a8849f01ae 0x1b9c21a843d0556)) (q (w 0x178c198872d059e 0x25a0f0c35905c2 0x147426f8a8f14ca 0x1abc0f080750102) (w 0x65c03e816f149e 0x293c33a416f80ba 0x17601b805d02de 0x1d4040808f1525)))))))) (q (q (q (q (q (q (q (w 0x282c10b88a882df 0x249c44980af00a2 0x78606281c510be 0x21aa10bc21f0da5) (w 0x99e0ec81d7092e 0x43c0b680df03da 0x1eec293807d0c16 0xd9e2df85a70b86)) (q (w 0x254177c2ef0785 0x2544442843b0dc2 0x25402043838202 0x114112805b0206) (w 0x13c025816b03ee 0x11ac0578809059a 0x18540e2885f086a 0xb3410981f6809f))) (q (q (w 0x221421e8167012a 0x7b2027c04f12a2 0x205c0ea810f02da 0x78202dc7bb0a4e) (w 0x31402783cf0706 0x298c1b3805b009f 0xce42e1803700fa 0x43407b86cc80b7)) (q (w 0x170c3dd852702de 0x111c2db86eb11ce 0x5ac4a881e086cf 0xd3439682cf087a) (w 0x13e027836506a2 0x124425c805b06cd 0x16e02e8197088e 0x18dc01b8a63009d)))) (q (q (q (w 0x65c02d807d0c1e 0x13e02e84910972 0x3dc0f682670d99 0x43c086816d01be) (w 0x1eec2d3816f032e 0x170c2db85bf0a4e 0x13c3388675088e 0xb84414404f806e)) (q (w 0x22c41d405b8e7a 0x1eec04b81f3021a 0x170c02ec52709ce 0x13c3288197088e) (w 0x5b60478096809f 0x6ec0f0c60d0c7a 0x149c27381f503e6 0x85a133c4470b86))) (q (q (w 0xd043874217811e 0x268c2f3436582de 0x43a1b3c4b305b6 0x149453043838fd6) (w 0x25c27184e50fd2 0x3dc07282868903 0x1d7427d810d021e 0x1a3c027816f0a42)) (q (w 0xa1e02783670902 0xd0437588e706c9 0xd043ff44938902 0x28aa143c2870926) (w 0x1cd4290866d09f6 0xdc338807d02de 0xd94240416f8902 0xa1c01b867102de))))) (q (q (q (q (w 0xc844ea416f809e 0xad453484d8850f 0x1b5440682d5043e 0xd842b9875d0ade) (w 0x8d2190c341053a 0xc8404788f30036 0xa741b085730eba 0x190c1b386470682)) (q (w 0x22bc3894321806e 0x1b541a0864d0ad6 0x6bc09443658dd6 0x18f4094c1f50376) (w 0x149c3678365011e 0xd842bd85710ade 0x1ec1a0864d053a 0x190c1b386470642))) (q (q (w 0x13e0b7804f006e 0x5be30986b50c09 0x170c24585270cc9 0x111c2348325095e) (w 0xc8630786130c0a 0xbde31b82f70d79 0x2374349436591ba 0x1f4027832106ca)) (q (w 0xcc40cb88428643 0x170c3dd86b502de 0xbde0b782f70886 0x10f41b2c1970319) (w 0x1a5c170872d03ce 0xc84045816f05ee 0x1e4a17bc07d009e 0x298c4d74321864a)))) (q (q (q (w 0x180433582df095e 0x13c01b82f70cf2 0x50441542f780fa 0x127e31784248927) (w 0x1e8c198835900b5 0x184c2b5c4470b82 0xbdc02786bd00fa 0x28dc265849e8b3b)) (q (w 0xb8419f82cf03fe 0xd6414e878f12c2 0x16fc2d385c10e1a 0x111c03a8081093f) (w 0x1fb22f1c07d0c1e 0xcb44fa840f06ae 0x11a403e85e3063a 0xbdc2ce856b0bc7))) (q (q (w 0x2c403281568ad7 0x290c012880f041e 0x15ac0f38365059e 0x1cb415c843d08d2) (w 0x178c198835905c2 0x5aa032c2f70b3a 0x1cc43cc4157881e 0x166c515820b04aa)) (q (w 0x87c25e84c10a56 0xa743de82350436 0x170c3dd80370752 0x16fc2d385c10f46) (w 0x19d403a8081088e 0xbdc027803700ca 0x1ef4168836080cb 0x1204544853b0af6)))))) (q (q (q (q (q (w 0xd9c34b82d1853a 0x107a17bc04f00ca 0xd961b3807d05a2 0x107e2078357140d) (w 0xbde032836505ed 0x107c0e28153050d 0x12b4234861d02ba 0xdc17b86790c02)) (q (w 0x196032807d009e 0x1ec039849f0885 0x13c32a83210c8e 0x194401b86430c2e) (w 0xbd439241c580ca 0x19541908647038a 0xdc3218617009e 0x24a20e2c0650ca2))) (q (q (w 0x1e8c02d4287865a 0xc8432384430b82 0x17f432883310c2e 0x195401b8643038a) (w 0x1f2a0e2c065009e 0x222c3fd83390802 0x1bcc2e688e907c6 0x1954234861708ea)) (q (w 0xc7414342f7853a 0x107c0ae82f7050f 0x191c32a84ad0882 0x19432181c506ce) (w 0x165a027c037009e 0xfbc08e40658256 0x150414c84250846 0xd8445688e0823b)))) (q (q (q (w 0xac3cd415d943a 0x12120e2c21f05b2 0xa740a7401b8036 0xacc320811c829f) (w 0x14c03042d585aa 0xc86217844c85ef 0xb220f5c1eb0899 0x39446d43658572)) (q (w 0xfbe32f85b486cf 0x23a220fc2b9087d 0x1e1a0f4c46903d2 0x8ca217c88d0b1a) (w 0xd9c34644818fb2 0xd9e32386930d16 0xe4a242c08b1335 0x22321c9c0e7040e))) (q (q (w 0x1b543a082d91092 0xcb44ef449f843a 0x1b3c190431d863a 0x39408784f90e66) (w 0x1a2c31286390c8e 0x54c0d586e907c6 0x15ae21a89ca8983 0x166e16d832512cd)) (q (w 0x260c24583970ad5 0x92c0fd4397864a 0xa5c18483628497 0x25c03d83da8ad7) (w 0x29b42d9459d846e 0x6ac1f183208bc7 0x11a4072848b0dd2 0x182e0ec81f28643))))) (q (q (q (q (w 0x275a30ac0f71335 0x1b3c1f7462f83fe 0xd5e1ab88d287df 0x19542f1817b0c25) (w 0xa6c0a083ef0a7a 0x11a4212841d0d46 0x123c24583e3086a 0x234c32a43ef914e)) (q (w 0x122421b81788bc7 0x42420e80dd07c6 0x1eec393813d0282 0xa6c30c85e30b86) (w 0x229c19c833f0676 0x178e22585bf0b4e 0x165c39381410839 0x6640dd85e28c33))) (q (q (w 0x1c5c3df84a88bc7 0xcc41b185e30c26 0xcfc19d83ef05ea 0x7cc0ea89610672) (w 0x170c29385b90b66 0x16fc2d385c10e1a 0x22b429e43ef8896 0xfba2f1ca1d0252)) (q (w 0x9ea1f7c8bf149e 0x185a124c2490852 0x27dc1af417382e6 0x122c1f182f5083a) (w 0x186213dc4690e2e 0xd8c19f833b0536 0x45230cc2f506be 0xf8c20e86398282)))) (q (q (q (w 0x11d40dd8619091e 0x16cc0cc88a70712 0x169c2e1852703e6 0x112c2e0870d0b7e) (w 0x4ec0da81148c33 0x184c0bd89c30caa 0x9ec31f8619133a 0x16cc0f9819903aa)) (q (w 0x170438685c30a4e 0x112c2df85a7114e 0x9ee52788bf07de 0x2a421f7c04f0d19) (w 0x170c29381f303aa 0x11a4245831d088a 0x9ec34b827b117e 0xf8c43f83ee863b))) (q (q (w 0x16fc2d38169063a 0x99a1f7c27b088a 0xc7613d831d0d1e 0x5ec24783ef0c8d) (w 0x9ec18e86050662 0x144418a427b917e 0xc76103873c862b 0xfbe1988893132d)) (q (w 0x1bac36a85f906c1 0x8dc1ed80968bf3 0xa4422385c309ce 0x17043868a1d00f6) (w 0xd7c1b082fb088e 0x169c45385c10e1a 0x167230cc4470b7e 0x167622385c309ce))))))) (q (q (q (q (q (q (w 0x167232fc1ab0e39 0x111c2df85a7114e 0x15ac30c833b067e 0x167622385c10e1a) (w 0x374072890d0ca9 0x1c3418a878e8c33 0x169c453833f0b82 0xcec2ce84470b7e)) (q (w 0x167623a803712c2 0xd8a366c1bb03e9 0x167414d842504ae 0x17042df870d0b4e) (w 0x12f4295459d8896 0x50e0a181928da7 0x7ea373c30911c5 0xbec44f46e9801e))) (q (q (w 0x2842387c36106be 0x26d435247138806 0xacc18a43d587aa 0x20403a84ca8e2f) (w 0x160e04985828e3b 0x141a392c09503f5 0x81c4ad87670996 0x88c44683d50b1e)) (q (w 0x1b4a111c24d0702 0x1ec04b820b011e 0x8cc12682230c0e 0x139c10e890313ae) (w 0x1d0436a85c30f76 0x17043d185b70dd6 0x265c30242238896 0x56c22681ab036e)))) (q (q (q (w 0xe041f183e90726 0x1a3c34583670f0e 0xe8a0adc6470d1a 0x7fc06e81e7143e) (w 0x275c0cb810f01ee 0x12e4234815b021a 0x170c28a87bb04f6 0x17043d185b90d9e)) (q (w 0xf342ce868d0896 0x1fbc360415b8882 0x10040af89d90556 0x1a341c3868b136a) (w 0x120c1d341b788d2 0x43c0ff80dd059e 0x56c0db89d705c2 0x1eec36a87410f46))) (q (q (w 0x112c2e185b70b82 0x1674346827b0972 0x22020adc441079a 0xdfc07d8237002e) (w 0x9d41d683b307ae 0x240c11981ff049a 0x1d0436a821d13ae 0x100c50885c10f46)) (q (w 0x5e22585b70dd6 0x82c53b80e50f71 0x3ec00e84cb0a5e 0x8cc126810d021e) (w 0x11d410e890313ae 0x170c3dd859d006e 0x1e8c2db87410daa 0x16ca0dbc4450b82))))) (q (q (q (q (w 0x163c1038767035e 0x275c0b7878d111a 0x1eec01b82231206 0x16dc3a086d50b86) (w 0x81e22585c10f46 0x112c2df85a7114e 0x6de2ce81b702f6 0x1ee407d80e309a5)) (q (w 0x93400b810d021e 0x87448189d70466 0xf342ce803708ea 0x170c3dd84410712) (w 0x17043d185b70daa 0x14ba00bc1b70896 0x1ec04b820b07b6 0x43c50880648447))) (q (q (w 0x5bc149840310fe 0x275c119824d0446 0x1eec37587a30b4e 0x16dc2e085bf09ce) (w 0x11d410e844b0b86 0x5ec1c4859d006e 0x43a00bc1b7002e 0x167435182070c32)) (q (w 0x169c45385c30f76 0x5c257844b0b7e 0x4ac087401782b6 0x108c50882510b2e) (w 0x100c53b827510fe 0x1d0437585a7002e 0x170c2db85bf0f76 0x134a00bc4750896)))) (q (q (q (w 0x43c14c80fb003a 0x275c032c233021a 0x1b543d1821d1206 0x170c2db85c10f76) (w 0xe2401b812b8896 0x199438d4017802e 0x149c19286ad02df 0x80c53641b78b86)) (q (w 0x99c02f86088407 0x6dc08780e50c96 0x170c3dd86a50d32 0x6de0ad80170896) (w 0x8d20b7c32502dd 0xb52103c42512d6 0x7640c88a130116 0x7cc53781d503ae))) (q (q (w 0x65c32580e301be 0x18f453640df8d4a 0x7d4305884504cf 0x37c48686090446) (w 0x3dc06e82070532 0x5bc356810d021e 0x1e8c2d381b70712 0x149c27387bb0daa)) (q (w 0x170c2db85c10b7e 0x56c00b86a50896 0x5e2208037079a 0x64a06fc2b905e5) (w 0x125c4da415b812a 0x6de15a89ec82df 0x100c3a086eb1495 0x4444c28a3c840f)))))) (q (q (q (q (q (w 0x9d631e84f48223 0x11142e187bb021d 0x13c45f88d704f7 0x124425c4017802e) (w 0xff445b82cc85ab 0x7a179c135086a 0x7e03380630062 0x56a018c8d7021d)) (q (w 0xe740bc40678206 0x3c410983a482b7 0xe1e06e827a86cf 0x149c1c9c66502f1) (w 0x36406a844b0b86 0xe9e1e5873a873b 0x181419884c10bb1 0x11a4168869300fa))) (q (q (w 0x163408743d5802e 0xff607283d794ee 0xb44346868b0d2e 0xf5c34b43d587aa) (w 0x1a2c34980e5095a 0x5c1ea82d10d1a 0x1d84068865487ab 0x191c319829d0dfe)) (q (w 0x5c1ea86510c96 0xc8445c86bc81a3 0x13dc39986cf0e82 0x1a7c072810f09f2) (w 0x276c10e8325002e 0x1a7c1fe86bc8643 0xf2c19084b3095e 0x2822190c0d1002e)))) (q (q (q (w 0xc8435483d58796 0x1942190c0d1002e 0x5c068832107aa 0xa7437d876081a3) (w 0x208410e80170d26 0x2422190c0d10796 0x57c3cd848103ce 0x34434984b9053a)) (q (w 0xf5600b8321043a 0x1ec3e780fb0dcd 0x1adc309829d0f36 0x11d41a0833f0676) (w 0x6540b18801043a 0x80c04b43d7843a 0x139c3d1860b03ea 0x16542c986050a4e))) (q (q (w 0x29dc1248a6f02c6 0x1a3c3458697032a 0xc841ea84ad07ae 0xf2c410416381a2) (w 0x5c35480d10407 0x20640a7432182c6 0xc8425686ad0682 0x5c0b186a90d1a)) (q (w 0x5bc0f940d181a2 0x14ec29885270e82 0x8cc06389c882c7 0x25a419c81630be6) (w 0x87435a86bd0492 0xc9400b869f0d52 0x33606880cd01a2 0x7b424d81ab111d))))) (q (q (q (q (w 0xf8c1f4853d0c1a 0x107450882990526 0x149c2d085df0846 0x29dc2ca87410b22) (w 0x1a7c35486bd0806 0x33425984af0d5e 0x33600b80d1064a 0xad404c82fb05d1)) (q (w 0x109426184950ebe 0x14140f981c5063a 0x149c36a875d0b4e 0x15d420581bb035e) (w 0x53c2bd856f0ae6 0xd0414e83610fe2 0xce43f8409994de 0x11a425287890802))) (q (q (w 0x7cc17a881a81a3 0x18dc06881d503d2 0x5ec02740d1802e 0x34435e80990c1e) (w 0x5c14e869f0d5e 0x26600b8693019a 0x167c483826b0819 0xf8c0a08279091a)) (q (w 0x108c0d581bb035e 0x169c0f981f5084a 0x1abc2bd85750a4e 0x29b2068c6bd08d2) (w 0x1eec0f981f50336 0x1dac26e85ad0a4e 0xcfc19d853d139e 0x3441b0856b0672)))) (q (q (q (w 0xa7431b86af0752 0x34600b86bd08d2 0x10942d2875d00b5 0xcc40e5899707c6) (w 0x11a400b8693053a 0x16c068860e80b7 0xb5400b86930d7a 0x16e04c80cd009e)) (q (w 0x22ea04cc169009d 0x3462d385370fd2 0x62c080876b0fe5 0x6540af87ab03aa) (w 0x62c080877082c7 0x754027819502be 0x6543d5416f819a 0x334027816f02be))) (q (q (w 0x8b442389f882df 0x13e429985a30f0e 0x5bc02d41c5853a 0x122c17988ce80b7) (w 0x3f20f4c3251306 0x25c086808f04ea 0x4ec29084fb09c2 0x7a40d5876b03ea)) (q (w 0x183c31b805b0752 0x5c066804f02f6 0x1dac39741e982de 0x1eac0ea818b0202) (w 0x25a116c15f0c6e 0x7d429084e10d22 0x18dc0d5876b04eb 0x1fa401842d582be)))))))))) (q (q (q (q (w 0xc6045809709c6 0x1fa4292872b0219 0x4a2174c4e309ca 0x16b420d81f3092e) (w 0x1fa43dd86eb0a46 0x18f406e810f09ee 0x25c04783db119e 0xb5401882e900f6)) (q (w 0x5c0af8a6f0d5e 0x17c3074031809e 0x12bc35e869f0062 0x16c0b781e9002e) (w 0x1112018c0cd009e 0xe643b6405b8ea6 0x21cc3db892d02a6 0x27040c940cd9042))) (q (q (w 0x7a61a8877e8253 0xb561a8898d06e9 0x256c137842d05a5 0xba618586da84df) (w 0x261c4da80e90165 0x15642ae86cf0b22 0x118c214846105ae 0x255c10e83e508f6)) (q (w 0xaa2179c5c90b02 0x31c1b9823d0486 0x108218cc31906ee 0xdc322431d94e6) (w 0xdc2a343218c86 0x1b3c46f43d5802e 0x103610288de87af 0x11361d0813313b9)))) (q (q (w 0xe141e380d70fe9 0x125601b861c8907 0x1296487803713a9 0x64a06fc31f01bd) (w 0x284a260c15f1486 0xefa269c1bd0362 0x175a26ec3850792 0xc8c163450787ca)) (q (w 0x10f44cf451582d6 0x287417c82368ab3 0x117c477834101a6 0x9e4263851703b6) (w 0x1a7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,139102516093015),(13,794629),(15,7674638258918038577292),(24,139103523479639),(27,16979255381),(28,113260906021007),(29,1035932380249342126),(31,115465624213971494951698470),(33,101167217918125),(34,1179785),(35,1450128),(39,139103724535895),(42,1148545463832322223),(43,8301967182756507205777),(45,3121273),(46,3547320),(47,1139536065151279261),(50,812178130082340628223844982802),(51,127006345150599),(55,14228807835),(72,387322213545590788),(76,139103723774005),(80,6420241645857810899091),(88,1004423673720004748),(89,4095641104608263618604),(92,8302034716959037333646),(101,32040113307019472607289350),(102,77380661434361466324426914),(103,9445746396616225054880),(104,28522094689),(105,63477776516427268253771071064493113388),(111,140202431127709),(112,262473817026211143489264402469),(117,10773348927599370608644),(118,828761848849604741),(121,98967590576260),(122,125355869642884),(126,1324114368627269638),(130,126455515504774),(136,911162256884100628022653730863),(137,1711436586065633325),(138,4649056922773817245740),(142,119697233517501971358662714),(145,32039854985043496782577668),(146,102266259734690),(148,162740473053334),(149,544992186472259668),(151,8707908163813707776177),(156,1067474069577007261),(161,8486358055704008507529),(162,1657381293090463783),(163,101167217893526),(167,6510329916),(169,1148557009912176828),(170,77380403053828803833077845),(171,77077839584557265688633541),(173,8744788123567508594866),(174,119696643221691613122904093),(176,9408654724793481052317),(177,1139547610426024098),(181,1031444175731146949),(182,18791194631),(183,1139547610224959575),(185,103366442377268),(189,1153060607123431581),(205,19864739887),(207,1135011022027194523),(210,124258908332187),(211,14966907031),(212,9224389966931546308795),(217,1387177408666705956),(219,188022797295635),(226,125736808653552535615340597),(232,75264413966151874183225470),(239,140200551743650),(240,84629493323448157940842525),(244,8302025743848468381841),(245,454897651251847218),(248,25568985148),(251,887298196832829572),(252,896305396087570564),(253,950348591616016516),(254,124804368744580),(257,1153058409241411765),(259,1860056472005304382),(260,1878069770868924493),(266,116561924366468),(267,6308945927),(273,84628497113698136310194205),(275,15436726471),(276,21475860509),(278,9335169521010563522680),(283,1837526928123871308),(285,923326993851793540),(287,76473007717346079250292900),(288,932334193106534532),(290,37783433354955438108090450),(291,986377388634980484),(292,69825901346903),(293,65894242622850078675615876),(307,477415098693165062),(311,108211478892374324280942662),(314,127005539819580),(315,24696840271),(316,1842030525603495980),(317,991268),(320,1153061706366836926),(323,9335047913926496256052),(336,193520556818449),(343,1531292599561445461),(344,32039670540121858879045636),(350,119860996235410),(360,6510272565),(362,68010194893606654997430422),(371,89471284000410158298873860),(372,563005485268566045),(375,72241878051680064902578310),(377,8356662272847876098515179154087958),(379,7674566190327542120583),(384,3099363781346674794502),(386,6510116900),(394,307041169708493863709275947036),(396,9445872500154973249752),(398,176478999117904),(400,139102449467444),(404,8302034751047790600349),(409,9445872513899338244253),(414,14942434715138039472204),(417,53332622934076),(420,38085074460002242498510924),(427,140754603188431),(434,120960977666261),(435,8707894651364685815941),(449,294934),(451,1351801),(453,208915598770235),(454,262474421489120950803851739175),(457,175934008606884),(458,1603350193599184932),(459,633901773269419512416526049468),(462,12148039801),(467,9408979025202230624440),(470,1612349146651181143),(471,1612345298024652847),(477,3800484190580992409622),(478,16040648871),(488,15054128499942419603550),(490,9334710100518767632471),(491,1878060425154437188),(493,224855966539780),(494,8560329705973794259095),(495,1720444885033345118),(496,1697925787183595597),(503,76473782489599975722582173),(505,32040297616812779986280454),(506,13429788191944442740780),(510,572013784303591477),(511,138554371571884),(515,202317052379183),(518,1603340847884836949),(522,9445881522747927412910),(523,139654017433774),(525,8276169015705756936495347660415054),(527,1126024166355148978),(533,114859316620739711664037924),(535,463926292795269158),(536,1896082519909613618),(550,8707908163813707776141),(557,25569378412),(561,1711436585125773371),(569,1144052860663316666),(576,5369282582),(577,8781690636507039613100),(578,138001461329943),(585,202326044827695),(586,139102449328215),(588,945862663279975253389777682526),(591,124828380078726952702951511),(593,9445881521098660233422),(594,1139530566720929996),(606,213856219611140),(607,6789217068525882196125),(608,9150440844006081462392),(609,218254266122244),(610,1711436586065633372),(612,222652312633348),(613,224851335888900),(614,945855437886111891),(615,68725986926652),(616,53332622753860),(617,314474552821487180410968842286),(618,21542830160),(619,3579091739247999860806),(620,3099287206958198734852),(621,3318037),(622,1121527164602982598),(624,3449113),(626,3514649),(627,3547417),(629,1319612968828518444),(631,3350821),(632,2424837),(633,3252519),(637,3449129),(638,572025879535591486),(640,1531274456680013892),(641,208915598639163),(642,1783483730447679532),(643,572025879065829470),(644,1819512527466643500),(645,1878056574514593845),(646,1751958535203831884),(647,1540287703248683030),(648,1571814550109012044),(649,7047484998006234005660),(650,567044548113810799563835556045),(652,262472608284899501991146864644),(653,1026900988382969956),(659,3547457),(660,572025879065509948),(662,3252549),(666,180877045629008),(667,3481929),(668,1612349146651058246),(670,1824016129241759820),(671,1711436585126060123),(672,1783483732595425356),(673,1878068121400131634),(674,3318109),(675,954843394345042004),(676,1134987379439861884),(678,15385071001765033975876),(679,2629668),(681,3514709),(683,1044962122310688903),(684,118761551667379),(685,3449175),(687,3514711),(689,1143994578694602878),(690,262472305979671137239970709532),(691,125350097362981),(692,80273342496854),(694,1035908187637710950),(699,53332488618044),(700,123155436830816),(702,810728206269186100),(703,657604719426961424),(705,139648111247486),(706,3121509),(707,3481957),(711,19865051181),(712,3481959),(717,9445872513349582594261),(723,3481969),(724,118761551593565),(727,1720444882952626235),(728,940903648830014760769888952380),(729,991292),(730,1603340847750348853),(733,3022969),(734,1117012568181407864),(738,1337628469735735332),(739,8389435445),(741,4612235510914550038588),(742,1153061709319733421),(753,871606506408427313478310150173),(755,9445872501804441993429),(764,124834577955048839111696463),(767,1148555906038276252),(773,21475876911),(774,1819524075560099884),(778,138001461198887),(781,14295474323),(783,1071983720075411495),(785,1616862093402497118),(787,16913375373),(789,136901949825159),(790,202318528946193),(791,180333128245335),(793,1035926876180766772),(794,14021128846212858519629),(796,4649079464411789738028),(798,27179327494),(800,14648255077280829849604),(807,115465624213971494951764030),(811,1035926878865449012),(812,1144039658134085701),(813,98966516506685),(814,19932217424),(815,13578389044424063328317),(816,15237506057473788264470),(817,1116972980930379896),(818,2621629),(819,68726255525948),(825,210015244632123),(833,15385147574503235821645),(846,1860056472005361702),(851,193528878342224),(856,19864805383),(858,17114833121),(860,262462331160837986408321826820),(864,1540287703718486098),(865,2892057),(866,104465954152598),(867,1720444885033271358),(868,1540282755446382614),(869,114860497212369227316109380),(870,21475205149),(871,3416421),(872,4058770140507771895876),(874,3383639),(875,2810185),(876,3416445),(878,4612235516962065334364),(879,4612235513113774637133),(880,1071984270166614182),(881,1720444884832018494),(882,1013432525396541492),(883,2515281263461018258607054600060932),(884,65894242622850079749456004),(885,3383679),(886,3121521),(887,4612235518062315143248),(888,1148557009912430812),(889,71334740735372763992096820),(890,3137913),(891,572025880273862718),(892,3121473),(894,12349513878),(895,69825901371479),(896,1148557009912398040),(897,1540282755446358023),(898,140200081932438),(899,140200082030742),(900,3416405),(901,3448953),(902,3514721),(903,15054128489496455135261),(904,176478126587984),(905,1720444883556851799),(906,22013337797),(907,2515281262251871051044695214489628),(908,3137857),(910,27447959558),(911,572025879535534160),(912,495455339551670342),(913,23958749264),(914,950348591951659140),(915,32039854985043497118449708),(916,103366442524819),(918,1139529467276443805),(919,12617973941),(921,3416373),(923,139100570427549),(924,3137598),(927,991294),(928,3383655),(929,1616862093603823717),(930,1720444883154198590),(931,116010826121366),(932,1148557008301629628),(933,1153058408905744568),(934,9445872513899069612189),(935,69827377815614),(938,2629929),(939,22012280849),(940,28254183462),(941,19865067527),(942,3449161),(944,53332622835782),(945,1153061709319880926),(946,53332488618052),(947,32040334510299827558039556),(948,9298203974172413624516),(949,1139514621721690274),(951,117112082825309),(953,1711437685778645052),(954,76170886956420413016080517),(955,114861087508179586625536036),(956,16711590052),(958,414377900465848388),(960,101167217918013),(961,127005942497415),(962,137454121795771),(963,162734499340326),(964,1153061709319749822),(965,1711437685778645084),(967,23623114844),(968,14610384314611744284750),(970,1148555905367113890),(971,1445724208050831420),(973,6510133286),(974,1121523316177813670),(975,208915598884909),(976,122115528747795274040950837),(977,3514697),(978,77380587539285585618550941),(979,1324114368560160774),(980,24698019948),(982,1531279404817883218),(983,12080873557),(984,67101729398244386383511697),(985,1026919676791791668),(986,15385147574503101579341),(987,136901815607460),(989,3547433),(990,22012502086),(992,1044961022798503973),(993,12080947341),(994,114861087508179586625601596),(995,851279847053607069),(996,1445724207111176252),(998,59380138213456),(999,53332488618054),(1000,6510313542),(1001,9482747975546707083364),(1002,486444291670458436),(1003,23958175780),(1005,3440702),(1006,619039842045550389301737660566),(1007,136901949825174),(1008,9335097462319832539309),(1009,837764099563708551),(1010,12544222866021097775172),(1011,572024230133874735),(1012,3481897),(1014,140204511707358),(1016,60479649857616),(1017,16711647413),(1019,8301953676907440742550),(1020,2629654),(1021,1153061709319880894),(1022,13826056326),(1025,8560320698775009263749),(1026,138004615635100),(1027,1711436586065690677),(1028,990895282853224595),(1029,631419243840446821342454792354),(1031,1031445275444158597),(1032,23624130657),(1033,1585384180917239905),(1034,137454121820307),(1035,12752191651),(1036,16711589949),(1038,1711436586065633340),(1039,990912327162527901),(1040,140754200363189),(1041,3440700),(1042,1044961022799618212),(1043,2810153),(1045,24698003566),(1046,136904768684213),(1047,1153061709118447806),(1048,1062975421307985957),(1049,109413756452999),(1050,139654017376430),(1051,8117414164280978440349),(1052,1071984270167023791),(1054,27649753168),(1055,495455339551694884),(1056,1612356293946564678),(1058,180325745983495),(1060,101167015452695),(1061,1121523316177961144),(1062,22079701072),(1063,7248314385),(1064,1720444885033271343),(1065,9445872500152422801565),(1066,4612176960270029504558),(1067,1040435979876712623),(1068,572025880273715229),(1069,9408979015306290380975),(1070,544992186069606422),(1072,1035944471051493460),(1073,563017030879117392),(1074,22013321296),(1075,22012264465),(1076,572025879401300048),(1078,1135011021691650204),(1079,1031425481885761669),(1080,131403989008559),(1082,69826371108926),(1083,210015244730415),(1084,1153058408838627509),(1085,69825901150225),(1086,1612349146651205670),(1087,202318663221351),(1089,101167016493119),(1090,999900284091367574),(1091,8117414157133615865989),(1092,8117414159882596360325),(1096,1711437685778513980),(1098,1139534415280120018),(1099,1720444885033402430),(1100,1135033560404377661),(1102,1139547610023633080),(1103,1837526928593731665),(1104,1153061709117513823),(1105,1945624864522633279),(1106,103366241173541),(1107,3014763),(1108,138003474981060),(1109,1148557009911980194),(1110,1585336894333083677),(1112,8191210140627239051399),(1114,77380661294714143345311906),(1116,1612358492500041798),(1118,3547196),(1120,180326685646928),(1121,193520556744781),(1122,1711437685778587708),(1123,68916889244808477129572509),(1124,125356473065558),(1125,563005484933226578),(1126,7248552028),(1127,12617949348),(1128,195720318328837),(1130,140754200232117),(1132,2924665),(1134,991254),(1138,9335083949870810767524),(1139,210015244607582),(1140,77380587633858430155210914),(1141,51682885672982),(1142,2039989),(1143,14094897809210108289103),(1144,175930384293947),(1145,3099287206958534279172),(1146,8301967182757513920662),(1147,1031429330176352418),(1148,19864535045),(1149,125354795368533),(1150,1026940575633997924),(1151,19865051141),(1152,8120746052),(1153,188023401275411),(1154,9445881522748464136354),(1155,9335169515514951745656),(1156,104465550336023),(1157,2891798),(1159,119860593524822),(1160,572024229194088508),(1161,507942),(1162,4686022485557973049373),(1163,7748194937404919201578057411706924),(1165,1013429776952729733),(1166,10773389486384832880644),(1167,5369266198),(1168,180326685523973),(1169,9372081034553890111669),(1170,1026939476592181380),(1172,981897982156111924),(1173,563017030878871612),(1174,1148557009912430780),(1175,311318),(1176,1368215),(1177,101167217287265),(1178,1148557009912316094),(1179,1035947774888738918),(1180,1585335794821480533),(1181,1585335794821480477),(1182,12349513891),(1183,1711436585126035547),(1184,68726725247036),(1185,3121212),(1186,507926),(1187,9335178518314481852525),(1188,1144052860663341242),(1189,1657385141381210181),(1190,1720444885033402462),(1191,8117490733720645378193),(1192,127005942497455),(1193,10469687381),(1194,628945780137667664568038596744),(1195,1603350193599430733),(1196,130307430326404),(1198,9408961004756541432034),(1199,119860996235415),(1200,8120967262),(1201,1819512527668027438),(1202,1148554809278398648),(1204,69825901289489),(1206,463924094242054224),(1207,60479649841232),(1208,1121526065091354820),(1209,1121523316177813639),(1210,138550545711189),(1211,1540287703718486038),(1212,1121527164602982497),(1213,1153058409308528824),(1214,846783026873813153361980653572),(1215,1603338098971279396),(1216,572013783364010006),(1218,911161349673222579387277885484),(1219,1603340847884836900),(1220,21475860525),(1221,1126026915805282482),(1223,130304208838788),(1224,9408879933364501004454),(1225,140754603163870),(1226,1153061708313141438),(1227,9335178530960543547549),(1228,2695228),(1229,138001461330070),(1232,24092655684),(1233,1153058409308528856),(1234,7382769726),(1235,1013428677710028996),(1236,1148554809748234456),(1237,9445881507353825247377),(1238,8744788127965018103940),(1239,9445881507354093748381),(1240,1013428677710069917),(1241,120960776315027),(1242,1612349146651205719),(1243,24696963089),(1244,138554371571901),(1245,2695489),(1246,1711436585126035509),(1248,2424999),(1250,140199679279254),(1253,9335065929974743187652),(1254,1148557009039925468),(1256,38085074460002242699837516),(1257,1139510223473770653),(1259,180326819881028),(1260,1148557008368713906),(1261,1153058409375604949),(1262,8707908163813707776172),(1263,1008926177124515936),(1264,959366236768223379),(1265,12819202210),(1266,1117016417612955768),(1267,8449626711987856973988),(1268,77078245408419437501218966),(1269,1603336999258464292),(1271,116010826244260),(1272,572024231006363742),(1273,8449563661043385147557),(1274,981897982155915292),(1276,24696963169),(1277,8560320698774942154884),(1278,1148554809748234424),(1279,14093884498193632993367),(1280,16040648838),(1281,1044962122310926470),(1282,1153061707440439475),(1283,1148557009912447198),(1286,180326819962967),(1287,202315508604967),(1289,314468810017979606455237853228),(1290,16040648855),(1291,10940022869),(1293,124809335447748),(1294,193520556818509),(1296,1477234009930588228),(1297,116558702215221),(1298,1697926886695206991),(1299,619027450555899340452879679642),(1300,27448221702),(1301,19865051189),(1302,1477231810236170308),(1303,1720444885033345086),(1304,572025879065829438),(1305,1720444884831682607),(1306,76170886956420412948971652),(1308,1616848897383784530),(1309,1477237308465479748),(1310,202318663221295),(1311,202318529020005),(1312,9408843893572164288564),(1313,136349576364152),(1314,9371990951566763212966),(1315,136349911810133),(1316,77379554490085665703985309),(1318,1720444884832018479),(1320,309517049676330112222100930606),(1321,1711436585126027349),(1322,8389599285),(1323,140754603163873),(1324,2424997),(1325,1860043276791988246),(1326,1819630179841818668),(1327,202317521985581),(1331,495452590638014502),(1333,1661896990164557884),(1335,8523538511),(1338,9408956494009484279928),(1339,1612358492500041815),(1340,7342632901535245418628),(1341,138548599619708),(1342,309517049787042102961060036652),(1343,572013784035156050),(1344,127005539819670),(1345,1148554809681158351),(1346,69825901322327),(1347,5132068674705365723200650558799992),(1348,3547189),(1349,1148557009844371552),(1350,77380439942792452984569952),(1351,1819630179841818677),(1352,1153061709319626942),(1354,1121523316176773159),(1355,991285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2c2e788d90f89 0x9e42cc83f483b7 0x145e1e483a2898f 0x7b22b5c5c70ced) (w 0xe04179458d8372 0x19dc20081b90cc2 0x79c1a986b50952 0x190a179c21d0962)) (q (w 0x12c433682f30406 0x228416c42038752 0x295a16cc6d50cc2 0x10bc32142f38962) (w 0x20bc4cd87df01ee 0x19b4101808b03ce 0x13c2b542038962 0x26522b5c169085f))) (q (q (w 0x6540af818b076e 0x165e0f384b11042 0x80c337856b0c86 0x10bc32142038cda) (w 0x199c40c8642885f 0x15ae25686770b8e 0x15ac46a82d10c85 0x80c16e866d0cd6)) (q (w 0x1f447686428407 0x62c08084be8ad7 0x167630e815f032a 0x3b439487830a8d) (w 0x16744a889e30f8e 0x1804217815f032a 0x3b6336861d0ad6 0x25c217c08b0df9)))) (q (q (q (w 0x26d424b81ee8ad7 0x13943a0849f0a4a 0x1fcc0d5856b09be 0xff4321815f032a) (w 0x19e433680ed0cde 0x1e8c49040ed8406 0x5c33542038b26 0x1ecc11a43fd806e)) (q (w 0x36c1e1449f8c86 0x5c190459d81ae 0x12b420a459f8c8a 0x175e2588994882b) (w 0x280a194c2a50651 0x176606d80d7001a 0x1592309c2531459 0x16ec51f461984ae))) (q (q (w 0x199e1fb83a48b77 0x5ce0d581b902e5 0xffc06d80d51049 0x11a425546918742) (w 0x125c31f84a90976 0x27e40ea83390802 0x16fc2d3896106b2 0x4400386630896)) (q (w 0xb442b446b7801a 0x1b4e0068011000e 0x35436987790c2d 0x205a369c73f0c6e) (w 0x7541688617032a 0x1c2b486d30d6e 0x125235bc00d0022 0x464348449582de))))) (q (q (q (q (w 0x185a08cc0db01aa 0xfac365469182f2 0x274c30b46cb8402 0x35406c8085142e) (w 0x1b6e17c893e8da7 0x1e741e089a91069 0x6ac0bc46fb8792 0x1872385c0d501b2)) (q (w 0x3142fd46d38da6 0x28fa2fdc1f5037e 0x113c0b9881d0dda 0x20d431d845f0b3a) (w 0x47c25884b30c7e 0x5ce20086b70c4a 0x171c22c81950c2d 0x189437d851b02e6))) (q (q (w 0x35c06d811f0d6e 0x5ce00680070022 0x1bec0b984950c75 0x189408f80db01ae) (w 0x185a08fc6210d6e 0x146c31d85c702ee 0x18741e48453006e 0x36408f82db0bb2)) (q (w 0x4435b862501aa 0x47e310800d000e 0x35406c845302ed 0x125431d85c70c2e) (w 0xf041e4851b0c42 0x1c06b80db023e 0x185a0b9c011001a 0x1f242fd4459927a)))) (q (q (q (w 0x113c1b9837b05ea 0x185c385817308b2 0xa1431d83e50b8e 0x1ff413e851b092a) (w 0x47c1e083c70792 0x189406d80d70c42 0x3400380110d6e 0x47e0df894081b7)) (q (w 0x5ce17a8327002a 0x11660b4819508b1 0x100c22f8a6b0839 0x171c2be449587ca) (w 0x1c008863b08b2 0x2142be459d801a 0x34003861d0bf7 0x1a4222cc4590022))) (q (q (w 0x35406c81ab0372 0xb6c19389ae81b3 0x1adc31284b108b2 0x1a4603e80148c3b) (w 0x440ca857d0c3a 0x11643a5800d000e 0x187635b86250962 0x31c227817306ed)) (q (w 0xce41a28855102e 0x75c0ec857f14de 0x14a44b4824903aa 0x36430e863f0c42) (w 0x18a408c845905b6 0x1adc312863b0b3a 0x1c00880db0ada 0x166c2f340d9801a)))))) (q (q (q (q (q (w 0x166a06dc2db0966 0x189406c81198966 0x36425985e70d6e 0x1b4c35b862505b6) (w 0x8140ed40d981b2 0xe74331417387ca 0x34003801101b2 0x76c0cb881683b7)) (q (w 0x1c0a1cec1e701b2 0xc4c26482b3068a 0x204042807d00ea 0x117c23d83eb0a8a) (w 0x224431885270f42 0xe7431f85b90db2 0x6e435b85b70daa 0xf5431d84470b86))) (q (q (w 0x36433181db0afa 0x15a40068011000e 0x1e0068011000e 0x2762006c3eb08f1) (w 0xc3436540d982be 0x1dc04184c883b7 0xefc0a584168627 0x12c44d7414b8786)) (q (w 0x116616d82ca873b 0x57c4b28923087d 0x7f416d89cb032a 0x1c12381f703f6) (w 0x21c424180f48a8b 0x1de425f80430242 0x15fe0af819513ea 0x29423a83370599)))) (q (q (q (w 0x3641e4814a8b37 0x166c2a440d98062 0x7e40fe857f01b2 0x151448781f703f6) (w 0x1c123823b0482 0x14dc2ba881281b3 0x3642b6821d0466 0x7dc2a289df053a)) (q (w 0x8ec120890f03f6 0x143a06cc007048e 0x1c1c04587bd0dae 0x57c1568a7f0ac6) (w 0x8ec120890f043a 0xea2a2c007048e 0x22d22bfc1210346 0x12c4021815f06a6))) (q (q (w 0x15144ef857f08e6 0x36425285470ada 0x654120823b048e 0x1c0fd815f087e) (w 0x15b62cb854583fa 0xf8c1f2897111f9 0x10c4bc80f48aff 0xa7437784010ef2)) (q (w 0x165e0af81950606 0x165c4ef856d1245 0x10fc22e85450afe 0x7dc0fe819502be) (w 0x12942a4854703f6 0x90411d824701b2 0x4c441b40d9800e 0x17ea098c139074a))))) (q (q (q (q (w 0x11642a341fd81b2 0x1c0fb81fb03fa 0x7f416889de83fb 0x8ec06c857d121e) (w 0x36600382470482 0x277c1708811058d 0x42a381fb03ee 0x243c22185c10e1a)) (q (w 0x1c123823b0482 0x1a420fec0d90cc6 0x2372163c2cd064e 0x79c0c984598116) (w 0x170c3dd810d01ee 0x57c06c86630886 0x1174163857c88bb 0x42a381fb03ee))) (q (q (w 0x91c11d8241121e 0x7f406c8663000e 0x7dc19382cc858f 0x243c000854703f6) (w 0x1c123823b0482 0x216222ec0d90cc6 0x117400a82cd05ea 0x42a381fb03ee)) (q (w 0x1524163856303fa 0x243c06c866307aa 0x1c123823b0482 0xacc29f82d2802b) (w 0x7f621482d681b3 0x233a11dc301012d 0xe1407883671372 0x5c440283a4848f)))) (q (q (q (w 0x10d415c8a86858f 0x19d40b88907059a 0x692180c037009e 0xc021eac9e10576) (w 0x494241841302d6 0x117631b846d08d6 0x122420783250971 0xe6c1cc8301091a)) (q (w 0x198c08183c70786 0x3c41c2845d102a 0x1302180c17101de 0x40c1ccc63713c6) (w 0x1176078839b8cc6 0x3aa20fc46f083d 0x132427484f50f4e 0xac00c808d097a))) (q (q (w 0x1296086810f012e 0xebe1c083af03e5 0x10ae39986d90855 0x25c27285250cc9) (w 0x13061838362897b 0x1afa013c027059d 0xac04b44e98b8e 0x151609685b289eb)) (q (w 0x2a6054819f015d 0x145a0cfc24d0415 0x74426e420b870a 0x3dc3a341d1870a) (w 0x145e32d8940849b 0xbac13f825b1251 0x158e485836084ff 0x24a22b6c20d134d))))))) (q (q (q (q (q (q (w 0x29f22bfc2a50546 0x13c32545978812 0x19140b786528b37 0x12b41ab828682df) (w 0x24d45488a40850f 0x1bcc2e683f703be 0x185c220816f050e 0xc8432984ad0922)) (q (w 0x1bfc2cd416f8ca6 0x1914329816f0caa 0xd5e14e896e850f 0x43416084f50475) (w 0x1eec273829d046a 0x13d62d2875d0b5a 0x166e1c089a10761 0x16762bf89690bc9))) (q (q (w 0x92419c831906e6 0x191419082db064a 0x194c259816f0caa 0x19120b7c2870c8e) (w 0x194c0b7864b009e 0x196c3cb822882df 0x26ac2f242878bfa 0x39c2e288fe8633)) (q (w 0x16e02d878a81cf 0x22c05f81d50e7d 0xc5c4948283012e 0x190c12d827f06da) (w 0x110c2e184e70002 0x1e3c32342838c8a 0x110c2e0870d0506 0xf94431428385ea)))) (q (q (q (w 0x25a432589a30c92 0xbd4147857f0bca 0x5bc22f836906d6 0x190a1b4c2830ca2) (w 0xda418b831b0f5e 0xbb44c9431b8c8a 0xc6c32a836b04fe 0x79c140427f8c8e)) (q (w 0xdac12d827f1252 0x9fe323831b0caa 0x9fc1ac825b054d 0x8ec11a42818486) (w 0xbb63ae823b82da 0xd8c2bd857309ce 0xcdc15f80a50c8a 0xbd41478281066a))) (q (q (w 0x9fc1ac847504b6 0x96e141865102de 0x139c29382290475 0xd8c2b9875d0af6) (w 0x9fe16d82c88477 0x8ca140c6330c89 0x110c141c5c10f46 0xc6e14783a90502)) (q (w 0xa9c12d82db06c9 0x8f4121831b0ca2 0x1bac32742a78c86 0x194218dc4030e82) (w 0xcd6329816f0b3e 0xcde0d588870cb5 0x1f9200cc01901d5 0x96c1bb40eb8402))))) (q (q (q (q (w 0xf5c2d1425b86f6 0xda622f84c486c7 0x25340a085af14a1 0x18a1b5c45f093a) (w 0x11bc251406380a6 0x23a40a6876286db 0x105a1b9c469094e 0xd8c20e437b829a)) (q (w 0x98c10a43638806 0xa4c3934025804a 0x43411a841d027e 0x9be136826e84c7) (w 0x187a1ebc3410bf1 0x1276211810d0802 0x128e322807d0c05 0x57c0ba81850999))) (q (q (w 0x13360a68192898b 0xf0a2b9c1011072 0x16be00583851402 0x57c0ce818102e9) (w 0x1b140b889fa8b8b 0x10d400283850352 0xf02036c06d0576 0xe1403685c50b5e)) (q (w 0xe140058a0280db 0x10fc0d281a1098a 0x1b60af838500da 0x3bc1d0813702f1) (w 0x4940498572834b 0xe14008806d034a 0x15cc20b401182be 0xf0c1e0803d044a)))) (q (q (q (w 0x1b61c2815f0206 0x1b42a380370ad1 0x1bd44ff406d8022 0x435e41a9888e) (w 0xbbc41c44c58cf2 0x3c40bc876b0202 0x57c1c2806d0006 0xffc0e1812480db)) (q (w 0xe8410881a502f2 0x40c0fc80f10746 0xf041df883901ae 0x35e008815f070a) (w 0x77c037876b144d 0x1b44ec84690822 0x35c0af83850fc2 0x1da44f983a080db))) (q (q (w 0x10fc15e823d07fe 0x440af83850f2a 0xe140d242ef80da 0x20d41e1454782be) (w 0x16be06b83850206 0x16bc0fc82410295 0x151c1778011070a 0xe8410883fe85df)) (q (w 0xe1417780f10746 0x15ca036c54700da 0x1b4080841307ba 0x1c06b815f070a) (w 0xe8c40181f680db 0xf76078801485df 0x6940ef42ef85de 0xf42b98193106a)))))) (q (q (q (q (q (w 0xe1417781030786 0x1b42ec801102be 0x844333401181ae 0xe92036c0f10012) (w 0x1fe40fa40d79372 0xf6c15982d6834b 0xa4c295852f0a1a 0x8cc00e819f0532)) (q (w 0x1eec36a87a3021e 0x112c2e185b70b82 0x19c410c82119202 0xf241c486750cd2) (w 0xdc4a942d78022 0x10c0ef84730e6e 0x10fc0d1800702be 0x63c3fe824312be))) (q (q (w 0x57c1c2818b1066 0x254a177c0110772 0x182286ca470002 0x12ec0128021018e) (w 0x54425483a5008e 0x72c3e384731372 0x3c40bc81a10a1a 0x8e40d3800703f2)) (q (w 0x1ff413e82890486 0x72c06b4021807a 0x24c010402582e2 0x1ff4121895f087e) (w 0x57c1c28183007a 0x441dc83b50792 0x2e2010c2d705de 0x278a030c09f069a)))) (q (q (q (w 0xf242868179038e 0x840c982d7000e 0x23dc0af80110772 0xee40af80210326) (w 0x7e2010c011000e 0x64c01e80b98126 0x57c07880ef13c6 0x2f406382e081af)) (q (w 0x9411f80a3059e 0x24c0fc8213048e 0x90c1448151008e 0x69c01e87fd0472) (w 0x78c0c5819302e2 0xf240af83850242 0x1c1dc8021076a 0x91c05c40258022))) (q (q (w 0x64c01e87fd0472 0x1dac1dc802102be 0x860088007004a 0x7fc0f689bb0461) (w 0x4940778137074a 0x9401081d5033a 0x1c10c83850356 0x57c06b81788043)) (q (w 0x8400880070772 0x3bc0e481788043 0x120c08084cc804b 0x84003815f024a) (w 0x4343aa8228808f 0x3dc2d986bb0c1e 0x11cc0d581c7138a 0x11c077802502f2))))) (q (q (q (q (w 0x57c4f083d505e2 0xe1440a80110792 0x49443884828147 0x24c05140b98342) (w 0x2f6238880a8147 0x35e2398243082d 0xf1c06b846f02ad 0xb1c1b381f70206)) (q (w 0x3bc0bc81c7026e 0x57c1c281170236 0x4de0518021000e 0xb34123809503ed) (w 0x11c2398949047a 0x57c21f80a3000e 0x2541204151870a 0x105c0bc819301e2))) (q (q (w 0x54409081a10346 0x8400383c7017a 0xe140af843f0146 0x6841ee8178817b) (w 0x2f41db81030906 0x28c0108011026e 0x2f61c2815f087e 0x5ac487832d0599)) (q (w 0x5c24181250826 0x2f4235846d004a 0x57c21f8021000e 0x104c2de40bd870a) (w 0xc04241812511ca 0xe14235846d004a 0x1a14010800702be 0xe62012c0110792)))) (q (q (q (w 0x1044239823d048e 0x1c2418125076e 0x54600883c90042 0x5440d0845d02f1) (w 0xf2405e8025026e 0x57c21f80a30022 0x2e40ba4025870a 0xe1421f80250086)) (q (w 0x96010800702be 0xb8405880c51491 0x189c197825d059e 0x2c60e984b51372) (w 0x2c403688e50dd1 0x5ac0038171074a 0x3c4392406d8572 0x21c4209806d02f2))) (q (q (w 0x120c02381250822 0x1c1e4815f070a 0x9405180210022 0x13ec27084a480db) (w 0x183c11480b18a42 0xe2422e81790382 0xf240af81690752 0xc0447240b98022)) (q (w 0xe1434280b90d76 0x28c01080110792 0x1eec09440b980da 0x2f60af844b0b86) (w 0x19a09bc0ef13cd 0x40c1e3841703be 0x8e4010800702be 0x83409b806d0242)))))))) (q (q (q (q (q (q (q (w 0x116405e4151870a 0x7ec43780b913c6 0x1c0af802502a2 0xe1410681370146) (w 0x3c20f837a804b 0x139c25286888173 0x2f622585c30f76 0x44427980fd0219)) (q (w 0x126c1ec8465023a 0x169c05e86f70ce6 0x16dc2df87bb0dd6 0x5e205ec44b0b86) (w 0x57c11683010ed6 0xf2434280070042 0x1ce424d411d8022 0x1af408e86bb08be))) (q (q (w 0x2e4135840f017a 0xea41c481d5029a 0xa4012815f02d2 0xe1408183c70802) (w 0x19c00883c90042 0x70c03640b982be 0xd9c123817907f2 0x9405c801501e2)) (q (w 0x96051815f070a 0xf1c0c9814d0f8d 0x37407b860302f2 0x1a1c13d810d0452) (w 0x1eec293800102be 0xe1404984430b86 0x5da010c021000e 0xe4a036c15f070e)))) (q (q (q (w 0x60c033801501e2 0x170c293815f00da 0x4a2010c0210886 0x5e40d581ed03aa) (w 0x71c023406d82be 0x296403640478382 0x170c29387bb0042 0x11c0bc40218886)) (q (w 0x8a4087860101ba 0x110c2e185270f76 0x57c010867708b2 0x10d43ee4021804a) (w 0x26c0bc807101de 0x1b6003815f008e 0x94036850d0ce9 0x1b600883c90042))) (q (q (w 0xf2407880ef0735 0x11c52340718022 0x57c036807102f2 0xf2401080250cea) (w 0x12f40bc40478022 0x1b6023808b02be 0x11c03680f11485 0x8600883c90042)) (q (w 0x11e33a80370d09 0x8401280110792 0x43c0e588a48023 0x1b601b807f0c06) (w 0xe2403684a50cd1 0x1eec273815f02d2 0x941d4844b0b86 0x2812008c0110042))))) (q (q (q (q (w 0x9a41b789c503ce 0x40c3ce82e10646 0x441c283a50f86 0x10fc25081928043) (w 0x3c0b58020804b 0x1a52010c015012a 0x8416f406d93f2 0x8600a81030f3a)) (q (w 0x77c0b281970315 0x104401083fb024a 0x441c2879d078e 0x1c00a800f0206) (w 0x1c60b5839e8043 0xf400881970e09 0x5f441740a38206 0xaf44bd8025086e))) (q (q (w 0xb6c25883c912ba 0xf408183850146 0x25c2010c0150042 0x5ac012c20b131e) (w 0x4401082e105ba 0x194400086448043 0x1c1205cc6430147 0x65a05ec03d0206)) (q (w 0x9600880bd004a 0x190c05ec2d10cd5 0xc0c14e8764823b 0x47404286530c8e) (w 0x19a40428644823b 0x26a4256811d0253 0x440cb89a30792 0x40c012870503fe)))) (q (q (q (w 0x9600a803d0042 0x77c0cb83fb12e1 0x5ac2ac819314f2 0x40c0038011004a) (w 0x5401e8021001e 0x40c11289908043 0x1c44d6820a804b 0x4761e4838502d6)) (q (w 0x130a09bc4b111a9 0x7420a6c07b02da 0x3b433441518792 0x5c6257837282af) (w 0xeac32583850939 0x8cc211849f0432 0x16f20bbc419021a 0x15a0c1c3170646))) (q (q (w 0x12b40664057818e 0x6761e984c6819b 0x1bea0d0c0c30f61 0x1c4aa41a3870a) (w 0x706473836a834f 0x4e631381390151 0x26c0e1c0090029 0x45c436409f813e)) (q (w 0x1dcc43b88548393 0x1b6422f8347068a 0x7462db86eb0b72 0x74e23082e308f9) (w 0xdf406782a511f9 0xc9c16d839c83bf 0xdc00b866e83ef 0x7e406d86a883f3)))))) (q (q (q (q (q (w 0x89633f80370cde 0x1e3a006c2530019 0x5041d9422d9216 0x67c118423f827a) (w 0x18543f6419f8466 0x1aea120c4010762 0x213446042478002 0x9ee413810c84bb)) (q (w 0x22c1dd89510d55 0x184406e87c70dfa 0x18ec03f877902ea 0x5bc0af81950d0e) (w 0xb6c33b827d8d42 0x13dc52c8778858f 0x1aac217850f0daa 0x5bc0ca82c70022))) (q (q (w 0xb6c33b8687055a 0xb1e16d8677010a 0xe0a13ec08504f9 0xbbe06e82d78116) (w 0x9b40fb841b0d7d 0x8d411884cb0832 0x1a1c0ff88450b6a 0x1bac3d185ad059e)) (q (w 0x13fc3dd83270d9e 0x28ac30884f909ee 0x194c03a807d0102 0x1a8416386b311da) (w 0x28aa136c27d0cee 0x13dc086427d8f76 0x75407b820705e3 0x29ec362818f831e)))) (q (q (q (w 0x1afc43786ab0d0e 0x4dc0ca815f0022 0x63209bc2c704da 0x9540ce418d831e) (w 0x275c20e8111035a 0x147429885a103da 0x49c05f81d5040e 0x5942a4812500a6)) (q (w 0x31c442818d02ce 0x9242fa8339068a 0x1aac4b48a6f0806 0x18ec4b2884b0d7e) (w 0x194c163826d0712 0x22c2088ca7b026e 0x21ec19c85f5018e 0xe8a0b2c21d0492))) (q (q (w 0x277407983ff041a 0x1aac1e481a3022e 0x5f40bf854902ca 0x29ec09b843b02ce) (w 0x446163826d0222 0x68a0b3c07d0c21 0x5f61e485730206 0xdd4103828f1079)) (q (w 0x9240b2833903aa 0x15240be86ab0806 0x59c193861b018a 0x194c163826d0222) (w 0x59a088ca7b026e 0x194c08886bf03ee 0xc9c4074111826e 0xb1c136811102ce))))) (q (q (q (q (w 0x44634381370ca6 0x19dc4ba81950df9 0x1ff40a541378222 0x6540af886e82cb) (w 0x19dc09b8a7b12ea 0xf5a088c26d0222 0x4de26f84e70af6 0x1eb20b3c111048d)) (q (w 0xafc43c40cb8196 0x11bc1aa84a682fb 0x38e07184ca831b 0x63e422827d0a75) (w 0x161c0e2837f13d5 0x81407285510e12 0x258c09f806c81cb 0x1eec28585ab0f0e))) (q (q (w 0x288429d85330f46 0x63c26480e50196 0x8141e5808700f2 0x59c34a82ad0d66) (w 0xb4434a406d8d42 0x24c40c5407982ce 0x65435f81e70e0e 0x91c03c816f02be)) (q (w 0x12dc0be816e80f3 0x91c0b380790922 0xf2437f86aa810f 0x1a5403c808700da) (w 0x25d2036c24702ce 0x59c15f82dd105a 0x24ba036c06d048e 0x25fa03cc0fb011e)))) (q (q (q (w 0x62c33f80f70fae 0x3743e389e312a2 0x57c3bc81750086 0x98a021c621032a) (w 0x8141f281db08c6 0x174436785a30f46 0x16242a982af0b0e 0x10c0b98684810f)) (q (w 0x180c0428645040a 0x16ec34240cb80fe 0x1414086813f0086 0x1a0426180cb0362) (w 0x163c0428645040a 0x180c04180770f76 0x1ac448040cb80fe 0x1a12072c7bb040a))) (q (q (w 0x32c07280438086 0x1914102807f0c06 0x17c30140cb810a 0x19ec065868700fe) (w 0xe2404286451192 0x1914224804280bf 0x170c03f8603010a 0x230a021c20500be)) (q (w 0x3ac384805f8ae2 0x32e3218645055a 0x4f43d68019020d 0xc4c276850903e6) (w 0x139c3dd898902da 0x140c156864d0a4e 0x1914190864300da 0x8dc1ed822c8033))))))) (q (q (q (q (q (q (w 0x15ec49c833f0676 0x20c065864d0032 0x190c322832100da 0x5b428c89388033) (w 0x17542e984e70e1a 0x193403b80830032 0x190c322832100da 0x28a411b40198196)) (q (w 0x24e419f80e58676 0x1c24273857102da 0x1b406580190aaa 0x191432686430642) (w 0x8dc44f84c08033 0x32e1e8833f0676 0x2532075c34110a1 0x1ed437581131426))) (q (q (w 0x16840ec81d70db2 0x117c51f84fd0b46 0x7c423140fb855a 0x163a083c1b103ae) (w 0x59e3cf85d50f76 0x3841c8417388be 0x7b421384610282 0x170c2938463103a)) (q (w 0x109431a8a3f04e2 0x1b641f285bf0b4e 0xf12070c5b90d9e 0x4320bec2191382) (w 0x5f406c8727027e 0x3840d881bd079e 0x109420082710c6a 0x1b6436a85a7147e)))) (q (q (q (w 0x16dc2df87bb0d9e 0x191422285c30b72 0x192c1f283890c9a 0x1b8206cc441066a) (w 0x19c0818191089e 0x2b42be80b7016a 0x3f2056c1ab066e 0x43432082d3005a)) (q (w 0x17243dd86d511fe 0x13405688c50baa 0x159450986e505ca 0x93c2f2837d06ea) (w 0x192c212862d051e 0xb6c4d98359014a 0x36432880c505ea 0x1004321864514de))) (q (q (w 0x1934205850509e6 0xcd41f2810702e6 0x190404780fc815b 0x87c07e40b589e6) (w 0x231405a84d30c26 0x1b543ae88ff021a 0x16842d287bb0db2 0x13cc05685ad0b46)) (q (w 0x5cc326840b0a0a 0x191419a83e5020e 0x13cc0b680fc815b 0x139c3dd8505021a) (w 0x28fc27e85ad03b2 0x41c0b9864d015a 0x2b6322833507ca 0xd043f38a6f0e4d))))) (q (q (q (q (w 0x193432382f9060e 0x2d6322865508be 0x117c05a80ad050d 0xf9432a810702e6) (w 0x13d421240ad866a 0xcd41f2830b053a 0x2de0fb85fc816b 0xc6207ec5270452)) (q (w 0x16b4212862d051e 0x191c25882db01fa 0xcd41f280ad016a 0x2b632180d90ca2) (w 0xf94328811f016d 0x6dc04440b5866a 0x14241ba84db0672 0x169c47f8a3d018a))) (q (q (w 0x17242e887bb0daa 0xda4322828f0baa 0x19540b9810710d2 0x47c2fe8327016a) (w 0xcd41f2864d05b6 0x191a044c6430ca2 0xf940568089119a 0x972044c0d9066a)) (q (w 0x15f2056c33507ca 0x124025813b0142 0x2ac05782790052 0x6ac0d881bd0986) (w 0x1dc17a8791046e 0x153415787c511a2 0x185c38486cf0db2 0xa619a83e50c9a)))) (q (q (q (w 0x154c0d88a7d0585 0xdfc1c78589010e 0x100409f83c70562 0x28fc07b8219005e) (w 0x23fc086858f0462 0xf9427c85330b46 0x1ebc0648028805f 0xa7c32385e5005e)) (q (w 0x2b414e82990526 0xcd41c4864d0f66 0xafc18180188053 0x192c01480888033) (w 0x17f418585168053 0x9cc006853c805f 0x141c22d860d0a7e 0x5cc45c86571462))) (q (q (w 0xea41f2864d08be 0x13d2024c3350052 0xbc21287cd014a 0xcd41f2802f853a) (w 0x8743d987d48097 0x12c44ed86450c86 0x122043c3810712 0xcd41f283630e86)) (q (w 0x21c32a40498052 0xcd41f281970092 0xe2401483a90796 0x255a025c04b0c8e) (w 0x21e1f282990e46 0x2261c0806b0861 0x3f4046885d0ca1 0x294c29f86430c8a)))))) (q (q (q (q (q (w 0x1d9c15b80890b9e 0x195432687bb021a 0x118401786470092 0xe0407380870166) (w 0x21e19a83e50052 0x190c32884b113b5 0x162c2e1840d0886 0x110c4fe86508113)) (q (w 0x191c025864d01c2 0xe241d483cb005e 0xcd41f280490caa 0x240c322404b8052) (w 0x1d9c51f85a10daa 0x163c02581b1010e 0x191c04487bb021a 0x39c32a802f0796))) (q (q (w 0xa41d483810092 0xe24326833507ca 0xfc41868244805f 0xdd41b2857e8093) (w 0xb3a025c32705b6 0x1d3c0584087841e 0x2260b7802f03e6 0x7414c822311e5)) (q (w 0x43c0b68233012e 0x1d7427d84e113ae 0x268c290864b0c66 0x12c4017864903e6) (w 0xafc16d80890caa 0x4340ed838c803b 0x172427b854b068a 0xc6c12481b1037a)))) (q (q (q (w 0x193432586330a52 0xb4a044c16f14de 0x1eec2ad810d152a 0x28636385e10bba) (w 0x169c24d817708f5 0x1bac36c875d09f6 0x147428f85210a46 0x2b60b7845f03da)) (q (w 0x3743ce87150415 0x13ec086810f01ee 0x8043be40b18eba 0x28cc2698a7d0532) (w 0x6c40de80b10bba 0x29bc04480a1015a 0xab40b7864d08be 0x22601786490c86))) (q (q (w 0x143c17981e70909 0x2c4086864b01ee 0x19543ed855b09f6 0x7432182ad0112) (w 0x7a00ec02f0c92 0xe84097844d0192 0x108c1f185e5051e 0xbc324841d136e)) (q (w 0x3dc13d82d2803f 0x13741e084970432 0x17f400f840102a2 0x2c429085a50452) (w 0x192400e83850792 0x190c156816f005e 0x7542eb408985b6 0x1e7c50940a1803a))))) (q (q (q (q (w 0x7c2d186d90d06 0x7640eb86570492 0x190c00e864d08be 0x224325816f05b6) (w 0x43c3e089d6815b 0x16b42d287bb0eba 0x195420080a08167 0x192c05980ad003e)) (q (w 0x1ebc01786490112 0x284a056c2db0c86 0x195c124872107da 0x5bc32681d903ae) (w 0x10cc17940b38c96 0x2cc1f58720816b 0xdfc05a86550cae 0x192c319816f003a))) (q (q (w 0x134c23d40b38112 0x10742d186d90d06 0x29bc124834510aa 0x2d622f81d903ae) (w 0xbca01dc8710075 0x1954050803b086e 0x740ea864d016a 0xb6c32180890c96)) (q (w 0x2cc056845302de 0x195c05086548077 0xee044803b0802 0x31c0258855050d) (w 0x17943218339068a 0x29bc4b480b50492 0x7640b7845f0c9a 0x192c32b801d03ae)))) (q (q (q (w 0x1d7431782ca8097 0x1ebc11486430a42 0x96c21a80c50bfa 0x19542588353094e) (w 0x740ea864b0096 0x1fda025c03b02de 0x40c0c287fd0472 0x7c20084dd0782)) (q (w 0x14842d282290bfa 0xf241c2816f0162 0x212c0ea802f0c92 0xec01786490096) (w 0x191a00ec645003a 0x8ea00fc01d0fa2 0x74323816f0456 0x5bc00c8645003e))) (q (q (w 0x7fc2d4801d0c8e 0x191c0b780190c86 0x11dc45e4019803a 0x13d411a84250a76) (w 0xa7400c816f0616 0x8d200fc01d0c8e 0x7c3b2403b8eba 0x74323829d0032)) (q (w 0x149438683d68033 0x6fc174401f8a3a 0x6fc18585768097 0x28618185008113) (w 0x100421180b10b49 0x1922056c29d12f2 0xea432380ad0052 0x86c3b040b3803a))))))))) (q (q (q (q (q (q (q (q (w 0x82402f40b58522 0xcec15984d680bf 0x36600d88f2816f 0xa74240808900f2) (w 0xafc00e864702de 0x7400c863305ba 0x6632280b30c96 0xbe40e085450ee5)) (q (w 0x1b1c1af8a1d01a6 0x1c3447880eb11de 0x170429386d90dd6 0x111c2e185b90b6e) (w 0x194c326834108be 0x195400c8651009e 0x194432d85b2803b 0xce452440798032))) (q (q (w 0x1274200828f129a 0x43410c80f7078e 0x1e410884b5018a 0x1eec00086430c9a) (w 0x169c2db86eb0b86 0x13c32984430b7e 0xe1400c86510caa 0x191c1d480290c92)) (q (w 0x24a200ec645003a 0x1e12014c16b13ce 0xa403cc1250f2a 0x37c208840f087a) (w 0x3dc06e83c70316 0x844086810f0432 0xe1400e864d0c2e 0x2e400087bb032e)))) (q (q (q (w 0x8a42fe802f0c92 0x191422385c30a4e 0x64328859f0ca6 0x150a00ec01d03ce) (w 0x64051402980d6 0xde4153859c805f 0x190c3228327018a 0x7440eb820680d7)) (q (w 0x196c22182490b6e 0x167c329864500d6 0x27c2035c0190ca2 0x117c325806b0672) (w 0x19442cf84b50ca6 0x1942035c4910032 0x28e32b80190352 0x1914051806b0c8d))) (q (q (w 0x64328859f0ca6 0x1912035c01d005e 0x112c2e087a3141a 0x192c00c86510c8e) (w 0x9bc14140a3803a 0xd64035864d13a2 0x16dc3a086d50146 0x1e8c322821d0c26)) (q (w 0x64328844b0b82 0x5c2059c01d0c96 0x193408a40b9864a 0x34c140823e81a7) (w 0x262428185b70e82 0x28c19c80b90ca6 0xbc321806b0caa 0x1b642e185270c2e))))) (q (q (q (q (w 0x74325844b0b72 0x1cfc05980190ca2 0xeb2017c0190ca2 0x10b404581e70482) (w 0x192c10e86c110ba 0x195400c8651003a 0x1b54322802f00d6 0x194422385b70e82)) (q (w 0x1ac32a83530032 0x94423c40198146 0xdb200ec30706ba 0x23e426c402f8486) (w 0x28e23784a680d7 0x2ce00b80010cd9 0x2e61a6835111f9 0x19b2069c31f103d))) (q (q (w 0xc8c04340e1810a 0x1a1c0368676810f 0x643d78a2281cf 0x180c000860081d7) (w 0xd4019819081fb 0x26cc01381fa8067 0x287418a40278592 0x4be0fc867e806b)) (q (w 0x19f209fc3fd0cf5 0x8341ff40b38166 0xf241c2820b0742 0xc740fa415181e6) (w 0x48e040812282df 0x1dd4109826512e1 0x5c61e48385101e 0x5ce1c28815002a)))) (q (q (q (w 0x11bc541811d0025 0x45c1c2881501ae 0x47600881510236 0x1c141aa84510145) (w 0xffc4ee415183ce 0x1e602a807882ef 0x5bc0d586a70915 0x5be21085ab0e1a)) (q (w 0x3cc11c800302c9 0x25c41058769026a 0x3020b2c3c9070a 0xa340b9843f00de) (w 0x25cc0bf81810516 0x20d40d1841701ae 0x5dc037c1170236 0xf2442583850966))) (q (q (w 0x12da060c9a30022 0x3020bec67b009e 0x1bc4ee40c184c2 0xe140be84b30182) (w 0x441e4884b1346 0x6e4058882280df 0x1bc38084b10d2a 0x268c00880190792)) (q (w 0x61450a879c80df 0x592037c84b00de 0x5c411e82bd00f2 0x1c1e483850ed2) (w 0x25c409a80f3000a 0x19ea03cc20b0022 0x28d2060c04f0966 0x10fc0b982bd000a)))))) (q (q (q (q (q (w 0x90c0bb811b08e6 0x40c0bf87fd0472 0x1bc1e083bf12ba 0x268c42580c100f2) (w 0x1be00883c9070a 0x61c4bd8371017d 0x10fc03cc17f0312 0x1408d82bd08e6)) (q (w 0xa24142821502ee 0x1ff40b282390486 0x40c1df801105b6 0x3061c283c90782) (w 0x5dc4c5811b08e5 0x59411c8243058a 0xb741e483850ffa 0x30425b8a8d02fe))) (q (q (w 0x4403783890752 0xf241e08103077e 0x44434a40c1870a 0xaf403c898a82e3) (w 0x28d408d800501ae 0x90c145828d02ee 0xf0c0a581010472 0xb6c00883c9070a)) (q (w 0x27741308176800b 0x5940028835022e 0x1600883c9070a 0x27740bb826102c9) (w 0xf241c28835022e 0x19ac162843e80f3 0x5dc08d808501ae 0x4040bf82390ed2)))) (q (q (q (w 0x2a3403c83c30296 0xea40608005096e 0x1bc1e483850712 0x52002c0110032) (w 0x19ac1068775023a 0x641e48385010a 0x169420e40798022 0x1e44b883e30162)) (q (w 0x1ff2058c40112e6 0x82c09a80f30006 0x306541801112e2 0xb7401e815102d5) (w 0x2c41de80c100f2 0x144ae8a8300de 0x8201ec3c9070a 0x2c0018a35047a))) (q (q (w 0xe144ae8a831402 0x28a005c2db0792 0x2451a40218696 0x3ac06485e880f3) (w 0x13fc3d18867010a 0x3741bc80190216 0xe840ff825f04b2 0x129c3ca83fb073e)) (q (w 0xd4c25882db000e 0x3dc0c0802100f2 0x27f4258800b0786 0x2a0c02a803d05b6) (w 0x1bc1e48385000a 0x19a2002c011015a 0x19ec16d800b810a 0x640378005009e))))) (q (q (q (q (w 0x52002c0ad0022 0x2a3a010c8871012 0xbb42d2403d867a 0x12c068842509c6) (w 0x5a41f288c9053a 0x15632e810e8097 0xdf2037c1b70299 0xcec36e4079854a)) (q (w 0x59c39340a388c2 0x3ec08384090816 0xbf418683e508be 0x62056c03700da) (w 0x6f413c40b18b8e 0x35e06e87788183 0xf0207dc32704fd 0x7742278557034e))) (q (q (w 0x25403387471502 0x40621c843d0206 0x21c48d80b906e9 0x26cc0ef81010a36) (w 0x7dc062832705b6 0x1d7443282ce8173 0x4060fa829f0a42 0x40415c80b90bdd)) (q (w 0x6e416d832701f6 0x2e600285c701c2 0x215c0ea854f03d9 0x5d406e81ab0f8e) (w 0x654003815f0ef2 0x181a05cc0b90032 0x2e4002807d0b8e 0x4a205cc8ed0032)))) (q (q (q (w 0x38605c8111009e 0x3ee30080370c05 0x12cc070819510a6 0x3aa070c0b90222) (w 0x1c0708163014a 0x44406d80b90222 0x79442b40b98172 0x171c168867c81c3)) (q (w 0x3ac168868681d7 0x6ac21a894681d7 0xcc40fa82cd084a 0x128c29181ff0b5a) (w 0xa7406883051512 0x13c2b3800b0cfa 0x654075c01901d6 0x232400c410b800a))) (q (q (w 0x47637e80188237 0x3ae002816901d5 0x5640d681d703d5 0x52e3c0814e8253) (w 0xd04351804b0d7d 0xc415f815f0296 0xdc076414b9192 0x232416e88d5096e)) (q (w 0x28fa076c0190296 0x1b2419c84ab0802 0x1bf428985ff0116 0x17242e886d50b4e) (w 0x1cbc0d587c708fe 0x52e181815f07ca 0x52c0ba87c711f5 0x1b4003815f01c2))))))) (q (q (q (q (q (q (w 0x181c14e80888297 0x57c07084bf0096 0x12e00388ab0296 0x22ac02589330d41) (w 0x6407688c9000e 0x2e4002810b01d6 0x1b3c36c87768097 0x12fc302408987ca)) (q (w 0x43c27c8089037e 0x1a2c4a880d702be 0x19aa044c00702be 0x22434a80370062) (w 0x1a2c05880898cf6 0x2c602580b9000a 0x19ea06bc07d0c09 0x2c4027c695009e))) (q (q (w 0x2e402580050112 0x642e3804e8113 0x12c3458089032a 0x1b1a002c0050172) (w 0x12cc22a404b8e32 0x1a8c01884e8809f 0x2260df81a48063 0x92a058c4ad06e5)) (q (w 0x10f40ad40098012 0x3860df86028173 0x4e009800f0385 0x15203cc0c900f1) (w 0x19742c74055853e 0x26007800881d7 0x54c24582eb0025 0x4a007c469095a)))) (q (q (q (w 0x1e41bb80cf0696 0x33e19389b280f3 0x3a61f480e9107d 0xbe002834b005d) (w 0x2da076c1750031 0x1f7c00c40b785f2 0x118417c85ca8217 0x5463f980188297)) (q (w 0x2fc1948053013d 0x19c204fc0570176 0x620a9c6b3002e 0x65400c4159838e) (w 0x58e0bc801882b7 0x73a0afc15f0031 0x3bc00c416582d2 0x3c6078801881df))) (q (q (w 0x3ca0b9c169032d 0x72c00c40f382d2 0x5de3db801882eb 0x620bcc7c70031) (w 0x208400c417d8ef2 0x6063b5801882ff 0x620a3c1470031 0x1d3400c418590de)) (q (w 0x6263158018830f 0x620bdc17b0031 0x15ac00c416182c2 0x3360668018831f) (w 0x62054c1690151 0x5a409c40118022 0x5a64f780188273 0x620cac82d0031))))) (q (q (q (q (w 0x24c2b440198172 0x149c01e40b9812a 0x3060d880c0807b 0xf941f684eb1239) (w 0x1b54270806e832f 0x1832037c51d0a42 0x150403781ef0d9a 0xc2417d83410a7a)) (q (w 0x7bc36681e08347 0x68e0d1801f026e 0x15ec4568a1d122d 0x137c27381370dd6) (w 0x9e209bc60b0d9a 0x6ac0d7848d0926 0xbd40fa870f03e6 0x1aec23486cd06be))) (q (q (w 0x169c2bd86bd1276 0x53427184e7026e 0x1be03986af00de 0x183a036c03700d9) (w 0x3742d840fd81fa 0x69e15d8924826f 0xfe40a781ab1259 0x12b450389050672)) (q (w 0x12b40f387fa8353 0x70e10982cc835f 0x2615d82b90011 0x210200ec01d0381) (w 0x70623f847d0832 0xb4a0e2c16d0e39 0x88436a87410a72 0x3320e3c33f080a)))) (q (q (q (w 0xd4c1ba40cd82b6 0x73e07781628397 0x5da0e8c32f129d 0x51c0c0812501de) (w 0x25dc34240ef82b6 0x16f40028936828f 0x77e31188b883b7 0xf8433981d91425)) (q (w 0x1bac2018a2f07be 0x16e436c879f0b6e 0x1bac01f41e188be 0x1a2201fc4030e82) (w 0x3ea01bc679006e 0x19a40a8817500fe 0xfe01f84f680ff 0x642048c02d0121))) (q (q (w 0xcf443a81d505ae 0x3dc07c83e70a12 0x4a40748a67107e 0x1a22094c6810806) (w 0x46c2b38129074e 0x4a6002867f0cfa 0x25bc19c82f50161 0x6a414e84010fe2)) (q (w 0x228a094c1290c42 0x17614e89a500ba 0x108c3f8803d0b59 0x1a24201805c807b) (w 0x176002867f0252 0x1433f840306ad 0x100c14e87f08253 0xea0d4c0050cfe)))))) (q (q (q (q (q (w 0x108c01e85a504a6 0x1a0409481a906b6 0xf6002867f0806 0x25bc1f182f50de1) (w 0xa740d7840102de 0xf434484ad08d2 0x19a201ec05d02b6 0xf433d808501b6)) (q (w 0x56c44e807e80bb 0xf602e803d0cf6 0x3c009833302c9 0x24d40c681170242) (w 0x11a400284151522 0x284036400f895a 0x1a344b485ec80bb 0x14540ed407f8d2e))) (q (q (w 0x486128819c8143 0x122c1758265121d 0x11a43c48a910912 0x4a60d580e10d0e) (w 0x17a20b2c0050cfd 0x5be2f585f30002 0x19f20c6c639147d 0xdfc41840438086)) (q (w 0x6a629989d6833b 0x54a0a5c1d30295 0x12c4017415380da 0x6be06381e8805f) (w 0x1b20edc93900d9 0x35401341e58d06 0x860618020804f 0x1e205ac33f0169)))) (q (q (q (w 0xf4c0cb40798192 0x28e17c80a281ab 0x275a075c3e901d5 0xab4287855d0a6e) (w 0x4d40794197840a 0x10aa079c39f0746 0x1dbc4de41358ede 0x4d406e83a507c6)) (q (w 0x21242cd41358db2 0x1abc00286a483d3 0x7b63ab85f283d7 0x8e41e68a1b00e1) (w 0xb6c191820d047a 0x13ec481806480e3 0x1964eb821d0ab6 0x1af41a988a90fd9))) (q (q (w 0x1aa420e887f0802 0x1963ae806483df 0xf8c03285a503dd 0x1aa41c482bf00e2) (w 0xb6c191820d0d0a 0x7b64cc81ec80e3 0x13ec09a824d0219 0x69428f85210116)) (q (w 0x26435d81b903ea 0x1a14008838502e6 0x1c616d8071041a 0x4da09ac09903f1) (w 0x13ec117810f03fe 0x1a7417841378eba 0xfe01f810c83df 0x26c04e87e30029))))) (q (q (q (q (w 0x21fa04dc0bb017e 0x8da05dc403130a 0x21541f581b301c6 0x9e40fe8a4c81c7) (w 0x177c20d867307b6 0x1d042c8855f0b42 0x87453b80e90b26 0x3a612483470806)) (q (w 0x1b04159808112f9 0x7c61a780128367 0x7e615282a30025 0x8da0c3c469030d) (w 0xfdc4e641fb8526 0x82644481628403 0x61a0acc159039d 0xb0411a4187895e))) (q (q (w 0x1e8c386829d0f1e 0x433d84430b82 0x6f40cd8114839f 0x61c094420b8332) (w 0x75410580e7095e 0x149c3dd81f503e6 0x1a04248844b0b86 0x4a60e780850002)) (q (w 0x1b5436081c70e2d 0x107414d83f4830f 0x4d40a083af080e 0x6b433b8599022a) (w 0x16cc52a81c5036a 0x139c293867103e6 0x169c2db87410b86 0x19ac24884470b7e)))) (q (q (q (w 0x16ca09ac1290cd2 0x1c3433b84690cbe 0x112c2df85a70b82 0xb9a0d6c1290cd6) (w 0x13c40a0813d147e 0x32c0de84ef0182 0x1eec29381f30b66 0x169c2e0870d0b86)) (q (w 0x6b4060c44b0b7e 0x19a4338866b026a 0x4a433b86b50252 0x19b209aca550197) (w 0x5040b08a3f02b2 0x6f40d881150276 0x8a430081f503e6 0x149c33880070922))) (q (q (w 0x11142df85a70b86 0x4d4094815f0196 0x170c29389888197 0x7cc27886b8822b) (w 0x4a60fa810d021e 0xb4507807501c5 0x1ef4086842504ee 0x1ccc3ae84fb0b4e)) (q (w 0x53c28f85210a46 0x6e414e81a503ea 0x1d6544857a805b 0x1a32071c0850ce9) (w 0x102c2cb4135844a 0x1d603a878e8277 0x5e2092c0070249 0x1c0c0413d800e)))))))) (q (q (q (q (q (q (w 0x53e00389048283 0x5820bcc00713c5 0x1c3d24161800e 0x68600381a08303) (w 0x2c2066c0070199 0x1c07740b1800e 0x1e003809a81df 0x184a04dc0850cdd)) (q (w 0x6b612b824f0a6a 0x6d6129824f0da1 0x117c110834703bd 0xd1c2888310838b) (w 0x87412481ad05c6 0x1a1403686af0dfe 0x95c0da41c78806 0x2640e386a8836b))) (q (q (w 0x71e35e86850d76 0x1f430781550ac9 0x1a4c0d6833905c6 0x100c37f821d0492) (w 0x1a1417a86af0d52 0x73e03e856482ab 0x93c403803b0b9d 0x73c01dc25704a6)) (q (w 0x117c35782e30682 0x2a3a0efc6850d7a 0x14f40e7829d0e22 0xee22f803a839f) (w 0xe9409880230151 0x8e00a81390426 0x6440ea804b0b19 0xe140118103012a)))) (q (q (q (w 0x186c0b985c70d3e 0xbfc349860f018a 0x77c01d81cf05f2 0x55417a86af0cea) (w 0x1af40e38475096a 0xa4c119403b810a 0x17743ae86850436 0xec2048347129a)) (q (w 0xee34286bd038e 0x1abc0328521151d 0x1aec04c86a900da 0xd1c357853d0d0a) (w 0x1aec04c86a90492 0x28ea025c6bd0d0a 0x1d043d185a11296 0x1692054c2990b26))) (q (q (w 0xa64098c42300ca 0x1aa4201806d0096 0x1a1435e86bb0132 0x26d410180e88097) (w 0x100c357821d0096 0x1a1435d80990d52 0x2643548a850d7a 0x12e34286bd0d76)) (q (w 0x1af40dc89431121 0xfac14c842481d3 0x5562e3869e8273 0xee025803b01d1) (w 0x9a2025c0710ad9 0xb2028c05107f6 0x1aec03a86af05f2 0x1d635486850132))))) (q (q (q (q (w 0x1fb418a84010359 0x26619c833b067e 0x13442b78253030d 0x1abc03e809906c2) (w 0x1a1410e829d057e 0xa743e786bb08d2 0x120204cc685043a 0xcfc09140e9843a)) (q (w 0x23c3b0821d016e 0x2640dc84cf01d2 0x1a14357829d043a 0x1d601d807501c6) (w 0x16f204cc03b1516 0xe140258023004a 0x31406f8155064e 0xec03e860f0c36))) (q (q (w 0x26435d80750d26 0x184c1a440238d52 0x51c0fe847d03a6 0x148436a86d90eba) (w 0x874357851d0a3e 0x16f413581f50d0a 0x37c0dc86930096 0x1aec248807d0c1e)) (q (w 0x16f40388374804b 0x27a40c1846f03f2 0x22c1a980c700ae 0x7b401d81e7004a) (w 0x8c1d48685043a 0x1a4c04c86bb0372 0x26435d815500ea 0x9626a81f48047)))) (q (q (q (w 0x23d2011c02301c5 0x186423d403b83c6 0x1afa02bc45f1122 0x1434386ab0dfe) (w 0x1f4168860280e3 0xd1c42a407581ae 0x31e44e81568133 0x1b64290829f026d)) (q (w 0x19441140d78a3e 0xe5c1c481ab01bf 0xb6c259804f0796 0x1b407d80050c12) (w 0x8c301835902e2 0x1802027c07d00ea 0x1c4c02b4075810a 0x37c304405794de))) (q (q (w 0x171c0dc82bf000a 0x8c03e804f0c06 0x1a1a027c07d00ea 0x8c168803d807a) (w 0x28ac296819e80eb 0x13dc29885410102 0x260433083450532 0x874201824914de)) (q (w 0x53c2d087a880fb 0x1bc42e682d907c6 0x1f434b8469095a 0x14346868f043a) (w 0x5c4198803d00da 0x28ac05d40818046 0x75410384f70b42 0x7340108053017e)))))) (q (q (q (w 0xd1406181a1024e 0x924537807f0672 0x1fe198868d0922 0x100434583810e41) (w 0x79c1f187fb001e 0x1fc34b84ad0de2 0xcc4002868d043a 0x1d4040808b02e2)) (q (w 0x3e011803d009e 0x2f201ac03506bd 0x8c01e806d001e 0x3c06d8110801f) (w 0x8040f840758046 0xbe01b802f0162 0x22c19c81a10bd1 0x19c403e824912d2))) (q (q (w 0x55c0c08117005e 0x141ac81350656 0x3c08884b3009e 0x8c01e806d00ea) (w 0x2a242ea814a801f 0x1a0400781b9005a 0x4e41a4402d85a2 0x17740e9827700ae)) (w 0x171c03285cf0b4a 0x1a3c15f80a50372 0x17c0050d1a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(2,2040039),(3,67102393526067036201074820),(4,117112150016204),(5,14227783733),(6,1711436586065436741),(7,8322482229),(8,15504023604),(9,14631420108),(10,9798992004),(11,139102516093015),(12,8744788131264694026292),(13,794629),(14,520014602124716410714799112222355755745341),(15,1445725305884565583),(16,990895282651799686),(17,16643981365),(18,7248412732),(19,990910679572848774),(20,1878068121400131603),(22,8053858357),(23,5050874652827958521046905085681717),(24,9371972927265937481781),(25,104465953792135),(26,7139715221655244075063428852072476),(28,113260906021007),(29,1013423727357198486),(30,16711123030),(31,69825901084710),(33,15301525589),(34,1179785),(35,139104865648760),(36,4612235513112969232461),(37,1031448024021835896),(39,10469965877),(40,69219120677191388044304541),(42,7248052241),(45,572025880273846364),(46,1531277205459083332),(47,563005485268770893),(48,8302021207809422663822),(49,7674638256168252833927),(50,1896072074683408468),(51,127006345150599),(53,89463609938695015356317702),(54,8322211925),(55,119995037722297793434542109),(56,1144052860528328801),(60,77380661308244735986737297),(67,1013428677710028933),(68,8388845590),(72,387348602160300036),(76,314474552932167646503231766574),(77,126458065109045),(79,557140121031258947366996328593),(80,4645228938148338070026940874424422),(81,563009333559517271),(84,1616852746278461517),(86,4685950431814306422869),(89,139103522725988),(90,6510272591),(91,563003285842878534),(92,10134519894),(93,911162256884069102825262137388),(96,4612231012262926278708),(99,9335174022963674939476),(101,17114497145),(102,140204713123892),(103,1013428677709635731),(104,28522094689),(105,986405429000274077),(106,37782953514402599168942084),(107,794826724194339849292820742161),(108,3579046681257533693958),(111,463925743039709244),(112,85770296279101),(114,262472608284899506942976294918),(115,16913170556),(117,6778650669),(118,103366442500148),(119,9335174023510813229108),(120,125905155432500),(121,8560320698773868150837),(122,125355869642884),(125,139102449270812),(126,136353670201372),(128,990910679571988497),(130,126455515504774),(131,69827377856571),(133,136901949571124),(137,1711436586065633325),(138,25301065773),(140,1139547610292166869),(141,125350835830836),(142,12349259828),(143,68726725247005),(144,37480722248666069948809260),(146,12483674284),(148,1441314615593156614),(149,544992186472259668),(151,139103656943718),(152,4058747621959141064784),(157,314474553006004164043104272428),(158,103915527053364),(159,139103254290528),(160,139100905914420),(161,8486358055704008507529),(162,1657381293090463783),(166,1788082989532684306),(168,16711647284),(169,68177841971287),(171,136904500215892),(172,1031422182813835316),(173,16711622708),(174,119696643221691613122904093),(175,1466420),(176,1148513574035103796),(177,103366039732276),(178,16710942806),(179,68727664844845),(180,116010826104884),(181,1031444175731146949),(182,18791194631),(183,136353670103056),(184,138555176222816),(186,139100905775156),(187,136901815468084),(188,1564844),(189,1153060607123234868),(190,16711450676),(191,140754200363060),(194,1031425481684066356),(196,136901949448244),(198,911161954689521198662213386284),(199,18791989300),(202,136904768684084),(203,463926292795531286),(205,19864739887),(206,1062975412785160229),(209,38387305919408399706456093),(210,491542),(211,1026939476591665284),(212,228705331503172),(215,1013430876934627473),(217,846783027205872561087262064693),(218,495451490925387853),(219,188022797295635),(224,940942633329894458006448947260),(225,1031445275242807429),(226,4686036001307274960975),(228,138551150108828),(229,9408852908468805959840),(232,7859236316688711655569),(237,1585320401457307733),(240,13909417057456269090903),(242,1878068120661958733),(244,55617155207089474291400727),(245,8053940326),(246,1116971880478720060),(247,69825901346854),(251,1148554809278374045),(252,123709689569425),(253,1837526928123895884),(256,9408979014206778736845),(260,66497856856305024539598900),(267,6308945927),(275,15436726471),(276,21475860509),(283,1837526928123871308),(292,69825901346903),(302,59380406591568),(307,477415098693165062),(314,127005539819580),(336,193520556818449),(362,68010194893606654997430422),(375,1351831),(379,7674566190327542120583),(393,27179786246),(417,53332622934076),(436,1711437685778587740),(449,294934),(451,1351801),(453,208915598770235),(458,1603350193599184932),(470,1612349146651181143),(491,15238595941778422685775),(493,224855966539780),(495,1720444885033345118),(503,76473782489599975722582173),(505,32040297616812779986280454),(510,1139533859148005463),(557,25569378412),(576,5369282582),(586,572025879065829436),(588,945862663279975253389777682526),(610,1144050659022061655),(612,222652312633348),(617,314474552821487180410968842286),(620,3099287206958198734852),(624,3449113),(626,3514649),(627,3547417),(632,2424837),(637,3449129),(642,1783483730447679532),(643,572025879065829470),(644,1819512527466643500),(659,3547457),(660,572025879065509948),(667,3481929),(670,1824016129241759820),(672,1783483732595425356),(684,118761551667379),(689,53332622835734),(690,262472305979671137239970709532),(700,123155436830816),(705,139648111247486),(706,3121509),(710,175930249560117),(711,19865051181),(712,3481959),(723,3481969),(729,991292),(739,8389435445),(753,871606506408427313478310150173),(773,21475876911),(774,1819524075560099884),(781,14295474323),(798,27179327494),(812,1144039658134085701),(817,1116972980930379896),(818,2621629),(825,210015244632123),(858,17114833121),(864,1540287703718486098),(865,2892057),(870,21475205149),(874,3383639),(876,3416445),(877,1711436585126076507),(879,4612235513113774637133),(881,1720444884832018494),(883,2515281263461018258607054600060932),(885,3383679),(892,3121473),(899,140200082030742),(900,3416405),(902,3514721),(905,1720444883556851799),(911,572025879535534160),(912,495455339551670342),(915,32039854985043497118449708),(918,1139529467276443805),(927,991294),(928,3383655),(930,1720444883154198590),(932,1148557008301629628),(935,69827377815614),(938,2629929),(940,28254183462),(941,19865067527),(947,32040334510299827558039556),(967,23623114844),(973,6510133286),(975,208915598884909),(977,3514697),(989,3547433),(990,22012502086),(999,53332488618054),(1000,6510313542),(1001,9482747975546707083364),(1011,572024230133874735),(1012,3481897),(1027,1711436586065690677),(1028,990895282853224595),(1031,1031445275444158597),(1045,24698003566),(1058,180325745983495),(1063,7248314385),(1066,4612176960270029504558),(1069,9408979015306290380975),(1072,1035944471051493460),(1075,22012264465),(1086,1612349146651205670),(1087,202318663221351),(1089,101167016493119),(1098,1139534415280120018),(1099,1720444885033402430),(1100,1135033560404377661),(1107,3014763),(1108,138003474981060),(1122,1711437685778587708),(1123,68916889244808477129572509),(1125,563005484933226578),(1134,991254),(1141,51682885672982),(1144,175930384293947),(1145,3099287206958534279172),(1146,8301967182757513920662),(1151,19865051141),(1156,104465550336023),(1160,572024229194088508),(1161,507942),(1162,4686022485557973049373),(1167,5369266198),(1173,563017030878871612),(1184,68726725247036),(1186,507926),(1196,130307430326404),(1200,8120967262),(1206,463924094242054224),(1219,1603340847884836900),(1227,9335178530960543547549),(1240,1013428677710069917),(1250,140199679279254),(1259,180326819881028),(1266,1117016417612955768),(1278,1148554809748234424),(1289,314468810017979606455237853228),(1294,193520556818509),(1296,1477234009930588228),(1298,1697926886695206991),(1303,1720444885033345086),(1305,1720444884831682607),(1308,1616848897383784530),(1310,202318663221295),(1313,136349576364152),(1314,9371990951566763212966),(1315,136349911810133),(1324,2424997),(1325,1860043276791988246),(1326,1819630179841818668),(1327,202317521985581),(1335,8523538511),(1338,9408956494009484279928),(1339,1612358492500041815),(1341,138548599619708),(1344,127005539819670),(1355,991285)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x10141f586d50365 0x8cc09884250a62 0x171c03285a5043a 0x275c0ce83ac806f) (w 0x1eec29b8591021e 0xf8c20c85610aba 0x118415988070d82 0x7042148a3880af)) (q (w 0xa6402b856508fa 0x1a2c2e780370526 0xbc0dc85c700ca 0x1a3c15f80a5043a) (w 0xb433d80050d1a 0xb6011804f001e 0xbe18382970f9d 0x3dc01bc5590325))) (q (q (w 0xce41a681ef0026 0xe401b82a880af 0x15c05f809f06ea 0x75406280b905aa) (w 0x19f440781b90a52 0x43201bc3270b8e 0x35c27d85a7028a 0xa7c0fa85210a46)) (q (w 0x1a2425880790bd6 0xc9c33f867d006e 0x14016804f05b6 0x3c2e381b90046) (w 0x5e42278032806f 0x13402880f305ee 0x4c0b5843906fa 0x14c03080a103f2)))) (q (q (q (w 0x25408085f1035e 0x1a644078015018a 0x13c16d80cf064e 0x6e40118005005a) (w 0x4c2019c00f0b8e 0x92419c8375051e 0x50c17b40398806 0x4c026855900c6)) (q (w 0x163403081d503f2 0x160c00a852100a6 0x17dc4078065035e 0x40406280390062) (w 0xafc19385c70372 0x1416d80cf03ee 0x13c00780370066 0x2c016c023005a))) (q (q (w 0xc6002809a8017 0x2c018808501bd 0x3c2e381b9005a 0x26443f400b8046) (w 0x1bac2d383df0e26 0x52007c5c90ba2 0x2a5c0054023834e 0xb60cd8a328017)) (q (w 0x1a1a018c12f0d55 0x24411840338d6a 0xff434a4037812e 0x6ac41584988073) (w 0x13e0a98680809b 0x52028c0cb0cf1 0x744009405380ce 0x5d44cb401381a6))))) (q (q (q (q (w 0x61453d40578016 0x186005815f0e0e 0x1a1c008812b0061 0x18e00582bf0712) (w 0x2c0ba838702c5 0x1eec3ad812880cf 0x112c2e180730a4e 0x57c01880670c06)) (q (w 0x18c00b804f0022 0x4435440318016 0x18342338910809f 0x182c31e850504ce) (w 0x5742bd85270d9a 0x1abc1a0821700de 0x85c06c856280c7 0x2c14e834100c6))) (q (q (w 0x15c00c82ce80c7 0x2c19881750e5a 0x1ec01586e68033 0x1e6c3e884810676) (w 0x2d414e821d12da 0x11a400c860f009e 0xd6417080630d7a 0x1aec34286af057e)) (q (w 0x7d200cc00b0062 0x169420e80bb025a 0x19420183450a42 0xe2400886a90492) (w 0x1a1415f800b14de 0x194354404f8062 0x29d40fa885b0a42 0x1d2410081ab0282)))) (q (q (q (w 0x1a4c192804f0d7a 0x1a1415f83890032 0x6600580310d76 0x640b8849100e1) (w 0x640ad80608063 0xc435f404f8016 0x1b0c0c74031809e 0xd0414e815b06c2)) (q (w 0x774077404f8016 0x56c0c285790216 0x46401e804f02be 0x15e00580310032) (w 0x56c29d84e7031d 0xf410e800b0f7a 0x33434b40618032 0xc402b811900c2))) (q (q (w 0x1ab2030c00b0032 0xc402b8061019a 0x660058019000a 0x1d9a018c00b00d5) (w 0x43427881b100d2 0x19fc08a81f511ba 0x112c2e185270f76 0x2c34080110032)) (q (w 0x4c022804080af 0xec07f8059044e 0xc9c055809d024a 0x4a2009c095018a) (w 0x25c095808d0d4a 0x1eec273852702da 0xe2402b84450b86 0xee0058011057e)))))) (q (q (q (q (q (w 0xf6c24040418d0a 0xbc11b829d0036 0x64017c0b7016a 0x1aa4020821d0d5e) (w 0x116005803b0022 0x57c00982090cc5 0x2c062861b064e 0x1c00481c28027)) (q (w 0x12c062832711ea 0x137c1558a5a800f 0x290c04b8213059a 0x4c09e80070116) (w 0xc9c025817913ca 0x44354815f02b2 0xec02286930082 0x1484114860f0016))) (q (q (w 0x6415f838900ca 0xec02080110d52 0x87401740078016 0x5f4177811c8027) (w 0xbe005801982b6 0x1a01dc0f71105 0xf2003c00b0032 0x2c076401980da)) (q (w 0x11600581628083 0x3c2025c00b02bd 0x2c0ba40578016 0x186005817680b3) (w 0x4f2031c00b0239 0x2c0be40658016 0x1a6005815080cf 0x502035c00b02fd)))) (q (q (q (w 0x2c0c240718016 0x1e600584d880eb 0x46a03ec00b11e5 0x2c0c4407f8016) (w 0x216005817a8103 0x63a048c00b02c1 0x2c06640998016 0x4600580108137)) (q (w 0x65204ec00b02d1 0x2c0ad409f8016 0x29600580d48143 0x822055c00b02b1) (w 0x2c06040b18016 0x79400681a88017 0x2d60b886ba801b 0x660738019008d))) (q (q (w 0x19d2023c1650d09 0x32c344405180a2 0x20c05240b78d0a 0x43c016867310fe) (w 0x16fc3dd86eb0b4e 0x117c20185c30b6e 0x3e40f28a12805b 0xfc2ed81bd0362)) (q (w 0xfe22f86e30a52 0x3c23d800d09a5 0xfc0ec81d710aa 0x117c1248a6f068a) (w 0x21fc52f8120801b 0x7d430586730846 0x16fc29386eb0b4e 0x100c1c485c30b6e))))) (q (q (q (q (w 0x12c0558090801f 0x15e02b8044807f 0x182048c0070989 0x102030c1ab01ba) (w 0x28403140a58356 0x15e025805680c7 0x3a055c1c90209 0x1a1405b8447005a)) (q (w 0x4400386690cfe 0x112c0f0800e805b 0x19c4337867500a2 0x1e0168011000e) (w 0x1aa4357800d00d9 0x4401680070002 0x1aa4009806c801b 0x1c00086af0022))) (q (q (w 0x52401f400f805a 0x79c0258193017e 0x6940d580568023 0x314008808b1486) (w 0x3c3498353148e 0x1c000800d0122 0x1d400a4007805a 0x28403180950126)) (q (w 0x231a003c04b000e 0x3600380590662 0x19ea007ca8100e1 0x1502008c00700fe) (w 0x28740368035029a 0x6ec0d183428027 0x75c28240158682 0x119c48a402d83b2)))) (q (q (q (w 0x1c343a28012806b 0x149400f86eb09c2 0x1414305851d0a42 0x541a08073006a) (w 0xd040378015005a 0x2cc35040138d5e 0x1aea00ac0070d3e 0x183a00fc34112c2)) (q (w 0x7c00b80850026 0x4e00884910972 0x30c40480b100a5 0x13407d81d510c2) (w 0x16cc2f1873f0356 0xf5c1af85e905ea 0x1bac38685a70542 0x16dc2e085bf0a4e))) (q (q (w 0x39c338844b0b86 0x1b402580130cea 0x72009c0110682 0x1bac38688c50db6) (w 0x16dc2e08a250db2 0x117c1a0844b0b72 0x2c34f401787ca 0x1c7a00ec0070d36)) (q (w 0x41c3938409052a 0x1abc36f80a302ce 0x741f280170fce 0x4c22f80110682) (w 0x4c02780108027 0x5e1e5806a8027 0x4401c802f0d25 0x23fc264401d8026))))))) (q (q (q (q (q (q (w 0x7c15a8028803f 0x139c0b687bb0702 0x1b64089860b0a12 0x1a3c345845f0b72) (w 0x111c2e1852711e2 0x7e00380110026 0xfca014c08d012d 0x41c06e810902da)) (q (w 0x12c022801f022a 0x169c4628a3d0356 0x16fc27387bb0db2 0x4422185c30b72) (w 0x1a2c00e83e50d1e 0x28ba00fc0070026 0x1d04375887d0076 0x143468403003a))) (q (q (w 0x1a4c050804b0d16 0xb60038013003e 0x16044628061130d 0x14346802d0b92) (w 0x741f2801f0d26 0x4e00380130d16 0x20c1028077006d 0xfcc0148030803b)) (q (w 0x170c273816d0f76 0x4cc07a401f888a 0x1c05780b1008a 0x244c48489448053) (w 0x1832016c1e30096 0x1d5436640318c7a 0x23c18940358b1e 0x62c0558040806f)))) (q (q (q (w 0x28402580050102 0xda41c5813a8073 0x1bac36c88970f3e 0xf9422f851d0a3e) (w 0x1eec52c80448077 0x16cc0d584450b86 0x12c01e8685007f 0xbd40628028807b)) (q (w 0x16cc02d81ab01c2 0x19f41f2804b0026 0x1a2026c007007a 0x1a1402384950356) (w 0x1c33e803d009a 0x125c0db8128807b 0x16dc36a8153083a 0x5b43dd85bf0b4e))) (q (q (w 0x170c273852703e6 0x1322023c03d088a 0xf9c3068a13036e 0x23fc0b6804707d2) (w 0x182c0fa81f30332 0x1eec273852702a6 0x11142db86d50b86 0x11e220803d002a)) (q (w 0x182c45381e1003d 0x149c2d381bf0362 0x170c2df81150b66 0x11c01e8001088a) (w 0xe542c288c4803f 0x7fc02080dd0356 0x26c4167843d013a 0x10600982db064e))))) (q (q (q (q (w 0x14f429383e914b9 0xd142ca80a90e42 0xe041248a77043a 0x29bc34f86af0806) (w 0x11e003803d003e 0x10e424689590599 0x2a040388a450866 0x124400180950206)) (q (w 0x1c00983250096 0x6bc08085f28007 0x21c02280090356 0x12c0118027112a) (w 0xf3c02386a90006 0x4c1ac80b5064a 0x7c01e806d0cea 0x182c1334009800e))) (q (q (w 0x23c307852703ea 0x219c48f800d0a76 0x2d435781ff058a 0x1b433a801306b2) (w 0x7c14f8009007a 0x1c02c83ee801b 0x3741f180548047 0xc940258045091a)) (q (w 0x87c01840278026 0x6ac03881ed005a 0x22a4011860f004e 0xa7c07586af001a) (w 0x2d4192869f0be6 0xf4036867506b2 0x36003801f0026 0xf8c045800f091d)))) (q (q (q (w 0xa7c025884f123e 0x6ac1f18024801f 0x7fc454848b090e 0xa7c0068371001e) (w 0xc9402386a90be6 0x19d40098359016a 0x2400f803d00da 0x6ac13a80708013)) (q (w 0x148c52e400d8096 0x43c04787e90c7a 0x183c06e80350706 0x240068021008a) (w 0xf3c02386a90006 0x1b405a8675064a 0x12c01e801306b2 0x1c00f869f0d5e))) (q (q (w 0x6d40df85648007 0x116c1a288c506d2 0x100c28381c50702 0x1abc01e801306b2) (w 0x7c34f800307ca 0x2312004c007057e 0x1a7c0df82290df2 0x360038003003e)) (q (w 0xa40d5827500c9 0x343078327018a 0x12c00f80090d52 0xec0f940098026) (w 0x19d4001869f0d5e 0x36003801f0012 0x23ac02484d31281 0x76430680ad006e)))))) (q (q (q (q (q (w 0x117c3578167001a 0xab434f800307ca 0x7c01e80090cea 0x31c05a4003800e) (w 0xf4009835900da 0x1c00180a1003e 0x14843ac80668013 0x3dc03481ab03ea)) (q (w 0x12c3a781d50316 0x3600480030142 0xe444c81d51255 0x117c23a80a10082) (w 0x14006869907ca 0x3e00380090006 0x19bc05680a51281 0x7ac34c83e5001e))) (q (q (w 0x12c00f803d001a 0x2400180a1000a 0x263448003800e 0x1c35189fd0d15) (w 0x634345400d8006 0x169c453800b022a 0x7d40f981990b7e 0x4422585c30a4e)) (q (w 0x112005c0070006 0x139406e85250cca 0x19f2007c0970706 0x29c03c4013800e) (w 0x25c3c7808d0036 0x138c2ba81f502da 0x1a4a00dc0d10a46 0x5400d8695027e)))) (q (q (q (w 0x138c04c40158022 0x26c34a401f81a2 0x115c3e9801f0d2e 0x5400280a10796) (w 0x1a7a00ac0070006 0x1c00886930036 0x2e01780150016 0x1f2004c0330011)) (q (w 0x8a408688ff0056 0x170c29387bb001e 0x24009804b0886 0x1aea004c6850016) (w 0x12c01f86bd0d6a 0x12c01f40138006 0xa40a48064802b 0xd4c06289c5017e))) (q (q (w 0xc9c007808b03ce 0x3e00186bd0096 0xbfc12783db03f5 0x47c044807b004a) (w 0xf94007860f037e 0x4c00a86af0d3e 0x1c00580510012 0xb6c04f40098006)) (q (w 0x55c00380050796 0x26003800b0012 0x1e8c00e400b857e 0x112c2e185c109ce) (w 0x2435186bd0002 0x76a000c0070006 0x15c4510884501ca 0x17c2a887090a6e))))) (q (q (q (w 0x1abc008806d00ba 0x32c349869f040a 0x1c00580090002 0x97414781ca801f) (w 0xbd40b780c905be 0x3c1f288cb109e 0x32c00c869f040a 0x2405b82ad0002)) (q (w 0x3e00380030016 0x3c07e830f1195 0x1a7c05b8019055a 0x2c00480010196) (w 0x27a000c0070006 0x400283cb05ba 0x22005c0070016 0x7a2007c0070086))) (q (q (w 0x12c0508197043a 0x1c00180090cb2 0x4050800c8013 0x1aa006c00b06b2) (w 0xf2c00680090962 0x3c0058001000a 0x12c400b4009800e 0x400280090d5a)) (w 0x180070016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h10 h12 h16 h20 h27 h28 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h91 h100 h107 h122 h123
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u36 Z1723 36),Z2806,Z3950⟩,⟨(R u12 (R u10 Z473 10) 12),(R u101 Z1987 101),Z3193,(R Z4127 u107 107)⟩,⟨(R u91 Z980 91),Z2340,Z3515,(R u91 Z980 91)⟩,⟨(R u91 Z1372 91),(R u57 Z2490 57),Z3775,(R u91 Z1372 91)⟩⟩,⟨⟨(R u65 Z65 65),Z1782,(R (R u56 (R Z2883 u24 24) 56) u64 64),(R Z3998 u107 107)⟩,⟨Z650,(R u56 Z2031 56),Z3252,Z4146⟩,⟨(R u85 Z1066 85),Z2365,Z3616,(R u85 Z1066 85)⟩,⟨(R u85 Z1482 85),(R Z2589 u122 122),Z3826,(R u85 Z1482 85)⟩⟩,⟨⟨Z139,(R u101 Z1894 101),Z3052,Z4037⟩,⟨(R u79 Z776 79),(R u10 Z2135 10),Z3319,(R u79 Z776 79)⟩,⟨(R u21 Z1144 21),Z2388,Z3665,(R u21 Z1144 21)⟩,⟨Z1532,(R Z2642 u123 123),Z3863,Z1532⟩⟩,⟨⟨Z401,(R u101 Z1937 101),(R u57 Z3111 57),Z4094⟩,⟨(R u20 Z896 20),(R (R (R Z2274 u76 76) u100 100) u107 107),Z3434,(R u20 Z896 20)⟩,⟨(R u121 Z1268 121),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3724,(R u121 Z1268 121)⟩,⟨(R u79 Z1595 79),(R u101 (R u85 Z2746 85) 101),Z3886,(R u79 Z1595 79)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1729,(R u56 Z2814 56),Z3954⟩,⟨(R u10 Z484 10),(R u101 Z1997 101),(R Z3206 u122 122),(R Z4132 u107 107)⟩,⟨(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52),Z2344,Z3524,(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52)⟩,⟨(R u91 Z1381 91),Z2541,Z3782,(R u91 Z1381 91)⟩⟩,⟨⟨Z88,(R (R Z1813 u100 100) u107 107),(R u57 Z2924 57),Z4002⟩,⟨(R Z719 u74 74),(R (R Z2060 u100 100) u120 120),(R Z3262 u123 123),Z4151⟩,⟨(R u21 Z1081 21),Z2370,Z3620,(R u21 Z1081 21)⟩,⟨Z1496,Z2594,Z3830,Z1496⟩⟩,⟨⟨Z284,(R u101 Z1901 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4042⟩,⟨Z818,(R (R Z2166 u74 74) u122 122),Z3325,Z818⟩,⟨(R u85 Z1167 85),(R Z2406 u15 15),Z3680,(R u85 Z1167 85)⟩,⟨Z1544,Z2675,Z3873,Z1544⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z1957,(R u121 Z3132 121),(R Z4114 u107 107)⟩,⟨Z901,Z2299,Z3488,Z901⟩,⟨Z1288,Z2472,Z3747,Z1288⟩,⟨(R u79 Z1599 79),(R u56 Z2766 56),Z3907,(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1757,Z2850,Z3959⟩,⟨(R (R Z538 u15 15) u27 27),(R u36 Z2016 36),Z3211,Z4136⟩,⟨(R u21 Z1044 21),Z2350,Z3560,(R u21 Z1044 21)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R Z2563 u52 52) u58 58),Z3789,(R (R u91 Z1392 91) u123 123)⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4007⟩,⟨(R u79 Z757 79),(R u57 Z2074 57),Z3296,Z4157⟩,⟨(R u85 Z1107 85),Z2374,Z3652,(R u85 Z1107 85)⟩,⟨(R u32 Z1504 32),(R (R Z2618 u52 52) u59 59),Z3835,(R u32 Z1504 32)⟩⟩,⟨⟨Z293,(R u37 Z1908 37),Z3097,Z4047⟩,⟨(R u21 (R u1 Z847 1) 21),Z2188,Z3333,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1180,(R u79 Z2417 79),Z3712,Z1180⟩,⟨(R Z1548 u96 96),Z2700,Z3877,(R Z1548 u96 96)⟩⟩,⟨⟨(R Z455 u74 74),(R u37 Z1961 37),(R u121 Z3144 121),Z4118⟩,⟨Z929,(R u101 Z2322 101),Z3500,Z929⟩,⟨Z1325,Z2480,Z3759,Z1325⟩,⟨(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),Z2770,Z3911,(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1765,(R u56 Z2862 56),Z3992⟩,⟨Z625,(R u56 (R u36 Z2023 36) 56),(R (R Z3232 u59 59) u64 64),Z4141⟩,⟨(R u85 Z1061 85),Z2358,Z3610,(R u85 Z1061 85)⟩,⟨(R u21 Z1449 21),Z2580,Z3817,(R u21 Z1449 21)⟩⟩,⟨⟨(R u65 Z126 65),(R u101 Z1889 101),(R u121 Z2942 121),Z4013⟩,⟨(R u79 Z772 79),(R u121 Z2096 121),(R (R Z3315 u96 96) u120 120),Z4161⟩,⟨(R u85 Z1112 85),Z2382,Z3658,(R u85 Z1112 85)⟩,⟨(R u32 Z1513 32),Z2630,Z3859,(R u32 Z1513 32)⟩⟩,⟨⟨(R u79 Z343 79),(R u101 Z1932 101),(R (R Z3101 u122 122) u123 123),(R Z4084 u107 107)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z2195 u44 44) u59 59),Z3417,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u57 Z1242 57),Z2435,Z3718,(R u57 Z1242 57)⟩,⟨(R u32 Z1562 32),(R u37 (R u21 Z2720 21) 37),Z3881,(R u32 Z1562 32)⟩⟩,⟨⟨(R u10 Z469 10),(R u37 Z1974 37),(R (R Z3179 u58 58) u64 64),Z4123⟩,⟨(R u20 Z943 20),Z2332,Z3509,(R u20 Z943 20)⟩,⟨(R (R Z1339 u74 74) u122 122),Z2485,Z3763,(R (R Z1339 u74 74) u122 122)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2797,Z3941,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u36 Z1724 36),(R u56 Z2811 56),(R Z3951 u107 107)⟩,⟨(R u12 (R u10 Z474 10) 12),(R u101 Z1988 101),Z3198,(R Z4128 u107 107)⟩,⟨(R u91 Z982 91),Z2341,Z3519,(R u91 Z982 91)⟩,⟨(R u91 Z1373 91),(R Z2511 u33 33),Z3776,(R u91 Z1373 91)⟩⟩,⟨⟨(R u65 Z67 65),Z1785,(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3999⟩,⟨(R Z669 u69 69),Z2046,(R Z3258 u123 123),Z4147⟩,⟨(R u85 Z1068 85),Z2366,Z3617,(R u85 Z1068 85)⟩,⟨(R u85 Z1488 85),(R Z2591 u122 122),Z3827,(R u85 Z1488 85)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R u101 Z1895 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4039⟩,⟨(R u79 Z805 79),(R (R Z2138 u44 44) u58 58),Z3321,(R u79 Z805 79)⟩,⟨(R u85 Z1156 85),Z2390,Z3666,(R u85 Z1156 85)⟩,⟨Z1533,(R Z2644 u123 123),Z3864,Z1533⟩⟩,⟨⟨Z403,(R u101 Z1938 101),(R u57 Z3112 57),Z4098⟩,⟨(R u20 Z897 20),(R u37 Z2278 37),Z3436,(R u20 Z897 20)⟩,⟨(R u121 Z1271 121),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3733,(R u121 Z1271 121)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z2753,Z3899,(R u91 (R u79 Z1596 79) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1737 u33 33),(R u56 Z2815 56),Z3955⟩,⟨Z512,(R u101 Z1998 101),(R Z3207 u122 122),Z4133⟩,⟨(R (R (R u20 (R Z1013 u4 4) 20) u28 28) u52 52),Z2345,Z3525,(R (R (R u20 (R Z1013 u4 4) 20) u28 28) u52 52)⟩,⟨(R (R u91 Z1389 91) u123 123),Z2547,Z3783,(R (R u91 Z1389 91) u123 123)⟩⟩,⟨⟨(R u1 Z102 1),(R u36 Z1819 36),(R u57 Z2925 57),Z4003⟩,⟨(R Z720 u74 74),Z2064,(R Z3263 u123 123),Z4152⟩,⟨(R u21 Z1083 21),Z2371,Z3632,(R u21 Z1083 21)⟩,⟨Z1500,Z2613,Z3831,Z1500⟩⟩,⟨⟨Z287,(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4043⟩,⟨Z830,(R (R Z2167 u74 74) u122 122),Z3327,Z830⟩,⟨(R u85 Z1168 85),Z2411,Z3707,(R u85 Z1168 85)⟩,⟨Z1545,(R (R (R Z2696 u84 84) u100 100) u120 120),Z3874,Z1545⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z1958,(R u121 Z3137 121),Z4115⟩,⟨Z908,(R u101 Z2304 101),Z3491,Z908⟩,⟨(R u10 Z1296 10),Z2475,Z3752,(R u10 Z1296 10)⟩,⟨(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32),(R u56 Z2767 56),(R Z3908 u107 107),(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1758,Z2851,Z3960⟩,⟨(R u91 (R u79 Z550 79) 91),(R u56 (R u36 Z2017 36) 56),Z3225,Z4138⟩,⟨(R u21 Z1057 21),Z2351,Z3564,(R u21 Z1057 21)⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z2565 u52 52) u58 58),Z3791,(R (R u91 Z1393 91) u123 123)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52),(R u121 Z2939 121),Z4008⟩,⟨(R u79 Z760 79),(R u57 Z2076 57),Z3302,Z4158⟩,⟨(R u85 Z1108 85),Z2375,Z3653,(R u85 Z1108 85)⟩,⟨Z1507,(R (R Z2619 u52 52) u59 59),Z3837,Z1507⟩⟩,⟨⟨(R u79 Z331 79),(R u37 Z1910 37),Z3098,Z4048⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z2191 u44 44) u59 59),Z3337,(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R u79 Z2418 79),Z3713,(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R Z1550 u96 96),(R u37 (R u21 Z2710 21) 37),Z3878,(R Z1550 u96 96)⟩⟩,⟨⟨(R u12 (R u10 Z460 10) 12),(R u37 Z1969 37),Z3155,Z4119⟩,⟨(R Z930 u84 84),Z2325,Z3501,(R Z930 u84 84)⟩,⟨(R Z1336 u122 122),Z2482,Z3760,(R Z1336 u122 122)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),Z2771,Z3915,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u36 Z1770 36),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3995⟩,⟨(R u79 Z645 79),(R u56 Z2025 56),(R (R Z3233 u59 59) u64 64),Z4142⟩,⟨(R u85 Z1062 85),Z2359,Z3613,(R u85 Z1062 85)⟩,⟨(R u21 Z1458 21),Z2583,Z3820,(R u21 Z1458 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1890 101),(R u121 Z2943 121),Z4014⟩,⟨(R u79 Z773 79),(R u121 Z2100 121),(R (R Z3316 u96 96) u120 120),Z4165⟩,⟨Z1129,Z2383,Z3660,Z1129⟩,⟨(R u32 Z1514 32),Z2636,Z3860,(R u32 Z1514 32)⟩⟩,⟨⟨(R u79 Z344 79),(R u101 Z1933 101),(R (R Z3102 u122 122) u123 123),Z4086⟩,⟨(R u85 (R u65 Z875 65) 85),Z2261,Z3418,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u57 Z1245 57),Z2437,Z3719,(R u57 Z1245 57)⟩,⟨(R (R Z1579 u15 15) u27 27),(R u101 (R u85 Z2736 85) 101),Z3882,(R (R Z1579 u15 15) u27 27)⟩⟩,⟨⟨(R u12 (R u10 Z470 10) 12),Z1983,(R (R Z3180 u58 58) u64 64),(R Z4124 u107 107)⟩,⟨(R u20 Z946 20),Z2333,Z3510,(R u20 Z946 20)⟩,⟨(R (R Z1340 u74 74) u122 122),Z2486,Z3764,(R (R Z1340 u74 74) u122 122)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z2798,Z3942,(R u101 (R u65 Z1703 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u36 Z1726 36),(R u56 Z2812 56),Z3952⟩,⟨(R u12 (R u10 Z475 10) 12),(R u101 Z1995 101),Z3204,(R Z4130 u107 107)⟩,⟨(R Z985 u84 84),Z2342,Z3521,(R Z985 u84 84)⟩,⟨(R u91 Z1375 91),(R u121 Z2516 121),Z3778,(R u91 Z1375 91)⟩⟩,⟨⟨(R u65 Z68 65),Z1810,(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z4000⟩,⟨Z671,Z2052,(R Z3259 u123 123),Z4148⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2367,Z3618,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u85 Z1490 85),(R Z2592 u122 122),Z3828,(R u85 Z1490 85)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R u101 Z1896 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4040 u107 107)⟩,⟨(R u79 Z807 79),Z2145,Z3322,(R u79 Z807 79)⟩,⟨(R u85 Z1159 85),Z2394,Z3668,(R u85 Z1159 85)⟩,⟨Z1536,(R Z2645 u123 123),Z3866,Z1536⟩⟩,⟨⟨Z404,(R u101 Z1939 101),(R u57 Z3117 57),Z4100⟩,⟨(R u20 Z898 20),(R u37 Z2281 37),Z3437,(R u20 Z898 20)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2467,Z3742,(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u91 Z1597 91),(R u56 Z2764 56),Z3901,(R u91 Z1597 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1755,Z2832,Z3956⟩,⟨(R u12 Z516 12),(R u101 Z2000 101),(R Z3209 u122 122),Z4134⟩,⟨(R (R (R (R u20 (R Z1014 u4 4) 20) u24 24) u28 28) u52 52),Z2346,Z3557,(R (R (R (R u20 (R Z1014 u4 4) 20) u24 24) u28 28) u52 52)⟩,⟨(R (R u91 Z1390 91) u123 123),Z2560,Z3784,(R (R u91 Z1390 91) u123 123)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u57 Z2926 57),Z4004⟩,⟨Z721,(R u57 Z2067 57),Z3291,Z4153⟩,⟨(R u21 Z1085 21),Z2372,Z3635,(R u21 Z1085 21)⟩,⟨(R u32 Z1501 32),(R (R Z2615 u52 52) u59 59),Z3832,(R u32 Z1501 32)⟩⟩,⟨⟨Z288,(R u37 Z1906 37),Z3095,Z4044⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2168 u74 74) u122 122),Z3328,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1170 85),(R u79 Z2412 79),Z3708,(R u85 Z1170 85)⟩,⟨Z1546,(R (R (R Z2698 u84 84) u100 100) u120 120),Z3875,Z1546⟩⟩,⟨⟨(R u65 Z447 65),(R u37 Z1959 37),(R u121 Z3138 121),Z4116⟩,⟨Z926,(R u101 Z2310 101),Z3495,Z926⟩,⟨(R u10 Z1305 10),Z2476,Z3756,(R u10 Z1305 10)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R u56 Z2768 56),Z3909,(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1760 u100 100),(R Z2855 u120 120),Z3983⟩,⟨(R u91 (R u79 Z555 79) 91),(R u56 Z2019 56),Z3226,Z4139⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2354,Z3570,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u91 Z1424 91),(R (R Z2567 u52 52) u58 58),Z3792,(R u91 Z1424 91)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52),(R u121 Z2940 121),Z4011⟩,⟨(R u79 Z763 79),(R u57 Z2080 57),(R (R Z3312 u96 96) u120 120),Z4159⟩,⟨(R u85 Z1109 85),Z2376,Z3654,(R u85 Z1109 85)⟩,⟨(R u32 Z1511 32),Z2626,Z3854,(R u32 Z1511 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1911 37),(R (R Z3099 u122 122) u123 123),Z4049⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z2193 u44 44) u59 59),Z3339,(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R u79 Z2424 79),Z3715,(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z1553,(R u37 (R u21 Z2716 21) 37),Z3879,Z1553⟩⟩,⟨⟨(R u12 (R u10 Z462 10) 12),(R u37 Z1971 37),Z3158,Z4121⟩,⟨(R Z932 u84 84),Z2329,Z3505,(R Z932 u84 84)⟩,⟨(R (R Z1337 u74 74) u122 122),Z2483,Z3761,(R (R Z1337 u74 74) u122 122)⟩,⟨(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),Z2778,Z3916,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u36 Z1773 36),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3996⟩,⟨(R u79 Z647 79),(R u56 (R u36 Z2028 36) 56),(R (R Z3234 u59 59) u64 64),Z4143⟩,⟨(R u85 Z1064 85),Z2361,Z3614,(R u85 Z1064 85)⟩,⟨(R u85 Z1475 85),Z2586,Z3823,(R u85 Z1475 85)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1891 101),(R u121 Z2944 121),Z4015⟩,⟨(R u79 Z774 79),(R Z2112 u107 107),Z3317,Z4166⟩,⟨(R u21 Z1140 21),Z2385,Z3661,(R u21 Z1140 21)⟩,⟨(R u32 Z1515 32),Z2639,Z3861,(R u32 Z1515 32)⟩⟩,⟨⟨(R u79 Z346 79),(R u101 Z1934 101),Z3105,Z4088⟩,⟨Z883,(R (R (R Z2271 u76 76) u100 100) u107 107),Z3427,Z883⟩,⟨(R Z1256 u27 27),(R (R Z2456 u44 44) u64 64),Z3721,(R Z1256 u27 27)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R u101 (R u85 Z2742 85) 101),Z3883,(R u91 (R u79 Z1591 79) 91)⟩⟩,⟨⟨(R u12 (R u10 Z471 10) 12),(R u101 Z1985 101),(R (R Z3181 u58 58) u64 64),(R Z4125 u107 107)⟩,⟨(R Z962 u27 27),Z2335,Z3512,(R Z962 u27 27)⟩,⟨(R u91 Z1368 91),Z2487,Z3773,(R u91 Z1368 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z2802 u120 120),Z3944,(R u101 (R u65 Z1704 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u36 Z1728 36),(R u56 Z2813 56),Z3953⟩,⟨(R u10 Z479 10),(R u101 Z1996 101),(R Z3205 u122 122),(R Z4131 u107 107)⟩,⟨(R (R (R u20 (R Z1010 u4 4) 20) u24 24) u28 28),Z2343,Z3522,(R (R (R u20 (R Z1010 u4 4) 20) u24 24) u28 28)⟩,⟨(R u91 Z1378 91),Z2537,Z3780,(R u91 Z1378 91)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1812 u100 100) u107 107),(R u57 Z2923 57),Z4001⟩,⟨(R u10 Z690 10),(R (R Z2058 u100 100) u120 120),(R Z3260 u123 123),Z4149⟩,⟨Z1076,Z2368,Z3619,Z1076⟩,⟨(R u85 Z1493 85),(R Z2593 u122 122),Z3829,(R u85 Z1493 85)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R u101 Z1898 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4041⟩,⟨(R u79 Z812 79),(R Z2164 u122 122),Z3323,(R u79 Z812 79)⟩,⟨(R u85 Z1166 85),Z2399,Z3670,(R u85 Z1166 85)⟩,⟨Z1543,(R Z2646 u123 123),Z3868,Z1543⟩⟩,⟨⟨Z405,(R u101 Z1941 101),(R u57 Z3118 57),Z4102⟩,⟨(R u20 Z899 20),(R u37 Z2290 37),Z3439,(R u20 Z899 20)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2468,Z3746,(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R u56 Z2765 56),Z3905,(R u91 (R u79 Z1598 79) 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1756,Z2849,Z3958⟩,⟨(R u12 Z521 12),Z2011,(R Z3210 u122 122),Z4135⟩,⟨(R (R (R (R u20 (R Z1015 u4 4) 20) u24 24) u28 28) u52 52),Z2348,Z3559,(R (R (R (R u20 (R Z1015 u4 4) 20) u24 24) u28 28) u52 52)⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z2562 u52 52) u58 58),Z3787,(R (R u91 Z1391 91) u123 123)⟩⟩,⟨⟨(R u1 Z104 1),(R (R u36 (R Z1841 u4 4) 36) u52 52),(R u57 Z2927 57),Z4006⟩,⟨(R Z723 u74 74),(R u57 Z2070 57),Z3293,Z4156⟩,⟨(R u85 Z1103 85),Z2373,Z3641,(R u85 Z1103 85)⟩,⟨(R u32 Z1503 32),(R (R Z2616 u52 52) u59 59),Z3833,(R u32 Z1503 32)⟩⟩,⟨⟨Z290,(R u37 Z1907 37),Z3096,Z4045⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2169 u74 74) u122 122),Z3331,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1171 85),Z2416,Z3710,(R u85 Z1171 85)⟩,⟨(R Z1547 u96 96),(R (R (R Z2699 u84 84) u100 100) u120 120),Z3876,(R Z1547 u96 96)⟩⟩,⟨⟨(R u65 Z450 65),(R u37 Z1960 37),(R u121 Z3143 121),Z4117⟩,⟨Z927,(R u101 Z2320 101),Z3496,Z927⟩,⟨(R (R Z1310 u28 28) u58 58),Z2478,Z3758,(R (R Z1310 u28 28) u58 58)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u56 Z2769 56),Z3910,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩⟩⟩,⟨⟨⟨Z35,(R Z1761 u100 100),(R Z2856 u120 120),Z3984⟩,⟨(R (R (R (R u12 (R Z590 u4 4) 12) u16 16) u28 28) u44 44),(R u36 Z2022 36),Z3231,Z4140⟩,⟨(R u85 Z1060 85),Z2356,Z3608,(R u85 Z1060 85)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z2579,Z3816,(R (R (R Z1446 u76 76) u84 84) u96 96)⟩⟩,⟨⟨(R u65 Z118 65),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u121 Z2941 121),Z4012⟩,⟨(R u79 Z766 79),(R u57 Z2083 57),(R (R Z3314 u96 96) u120 120),Z4160⟩,⟨(R u85 Z1111 85),Z2379,Z3656,(R u85 Z1111 85)⟩,⟨(R u32 Z1512 32),Z2627,Z3858,(R u32 Z1512 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1913 37),(R (R Z3100 u122 122) u123 123),Z4082⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z2194 u44 44) u59 59),Z3341,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1235,(R u79 Z2428 79),Z3716,Z1235⟩,⟨(R u32 Z1557 32),(R u37 (R u21 Z2719 21) 37),Z3880,(R u32 Z1557 32)⟩⟩,⟨⟨(R u12 (R u10 Z463 10) 12),(R u37 Z1972 37),Z3178,Z4122⟩,⟨Z936,Z2330,Z3508,Z936⟩,⟨(R (R Z1338 u74 74) u122 122),Z2484,Z3762,(R (R Z1338 u74 74) u122 122)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2796,Z3917,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u36 Z1774 36),(R u56 (R (R Z2882 u24 24) u52 52) 56),(R Z3997 u107 107)⟩,⟨(R u79 Z648 79),(R u56 (R u36 Z2030 36) 56),(R (R Z3236 u59 59) u64 64),Z4145⟩,⟨(R u85 Z1065 85),Z2362,Z3615,(R u85 Z1065 85)⟩,⟨(R u85 Z1481 85),(R Z2588 u122 122),Z3825,(R u85 Z1481 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1892 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4016⟩,⟨(R u79 Z775 79),Z2117,Z3318,Z4167⟩,⟨(R u21 Z1142 21),Z2387,Z3663,(R u21 Z1142 21)⟩,⟨(R u32 Z1516 32),(R Z2641 u123 123),Z3862,(R u32 Z1516 32)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1936 101),(R u57 Z3106 57),Z4090⟩,⟨(R u20 Z894 20),(R (R (R Z2273 u76 76) u100 100) u107 107),Z3432,(R u20 Z894 20)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3722,(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u91 Z1592 91),(R u101 (R u85 Z2745 85) 101),Z3884,(R u91 Z1592 91)⟩⟩,⟨⟨(R u12 (R u10 Z472 10) 12),(R u101 Z1986 101),(R (R Z3184 u58 58) u64 64),(R Z4126 u107 107)⟩,⟨(R u91 Z979 91),Z2339,Z3514,(R u91 Z979 91)⟩,⟨(R u91 Z1369 91),Z2488,Z3774,(R u91 Z1369 91)⟩,⟨Z1712,(R Z2803 u120 120),Z3948,Z1712⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
