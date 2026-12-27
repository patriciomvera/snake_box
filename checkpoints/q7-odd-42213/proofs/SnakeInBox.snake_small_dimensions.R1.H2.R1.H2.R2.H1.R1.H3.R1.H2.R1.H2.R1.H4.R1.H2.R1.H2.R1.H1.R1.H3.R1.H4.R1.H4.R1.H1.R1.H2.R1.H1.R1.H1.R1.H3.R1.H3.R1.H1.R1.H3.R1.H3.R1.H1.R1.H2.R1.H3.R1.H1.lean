import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2741805 : Store4 := (node (node (node (node (node (lf 57349) (lf 97318524493969) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 97316511015053) (lf 1126004372998078618) (lf 141302345441489) (lf 3309875)) (node (lf 104463940632718) (lf 655428) (lf 68727060930637) (lf 138548129792016)) (node (lf 128104984289447) (lf 7584096337) (lf 9445818463007429755056) (lf 123159664394326))) (node (node (lf 2483200005) (lf 1466419) (lf 1843421) (lf 3252619)) (node (lf 7748434236364146507923) (lf 12819325111) (lf 59930162274341) (lf 3227975)) (node (lf 1351717) (lf 5436448837) (lf 130307497500845) (lf 15435874339)) (node (lf 385059) (lf 5839151123) (lf 1859763) (lf 138553766936676))) (node (node (lf 10134560903) (lf 32988906012692) (lf 12913153249393756520526) (lf 3293463)) (node (lf 12282159251) (lf 17181376688) (lf 61029808365639) (lf 3293535)) (node (lf 125906229502117) (lf 15906480269) (lf 132507192058063) (lf 126455112319016)) (node (lf 7315365933) (lf 120960776175764) (lf 16980599003) (lf 7315365933))) (node (node (lf 11611021453) (lf 9076653869361651826838) (lf 14967038159) (lf 3260711)) (node (lf 1794203) (lf 6912925767) (lf 9076870067985174806694) (lf 3342703)) (node (lf 100616656707719) (lf 14966972615) (lf 62129789829200) (lf 14362787926)) (node (lf 16040468655) (lf 9076770979996205891734) (lf 140754468946140) (lf 16040468655)))) (node (node (node (lf 1106053) (lf 132503030849681) (lf 1567305453124927564) (lf 141304358904033)) (node (lf 936845489248256136) (lf 1423205656064114732) (lf 1153045214564942032) (lf 3211583)) (node (lf 122058542596238) (lf 181425459019852) (lf 68726792429613) (lf 12080021539)) (node (lf 101716168319113) (lf 132506252353743) (lf 811091) (lf 131955757547606))) (node (node (lf 11074084997) (lf 12282405043) (lf 16980353229) (lf 3326211)) (node (lf 1243022085866012676) (lf 140200551833775) (lf 486444291670442020) (lf 3244363)) (node (lf 55528894308389) (lf 7315497029) (lf 1957999) (lf 16107044899)) (node (lf 1532077) (lf 1728659) (lf 17114783959) (lf 138553901154406))) (node (node (lf 11208351879) (lf 101167217918116) (lf 140202833862875) (lf 3211553)) (node (lf 14429642887) (lf 1859779) (lf 60480052543558) (lf 3228003)) (node (lf 8412526040113757855906) (lf 6376005711) (lf 132507191861423) (lf 139649252048936)) (node (lf 15906218149) (lf 52232641372183) (lf 16846119099) (lf 15906218149))) (node (node (lf 918828891648401540) (lf 12416639145) (lf 1843297) (lf 3195179)) (node (lf 10403094669) (lf 56630687883271) (lf 132506789388457) (lf 9663963152)) (node (lf 127005875364007) (lf 14966972559) (lf 62129655382064) (lf 1925302)) (node (lf 16040583343) (lf 15034163414) (lf 69827176546398) (lf 16040583343)))) (node (node (node (lf 1204359) (lf 11879686289) (lf 15101305051) (lf 17249050865)) (node (lf 3422724115) (lf 1564859) (lf 6913040483) (lf 3350935)) (node (lf 303139) (lf 1925325) (lf 139104396091621) (lf 1597475)) (node (lf 6789194545579406164104) (lf 123709085556881) (lf 2056439) (lf 126458870415456))) (node (node (lf 11074183301) (lf 12282388627) (lf 1826911) (lf 3178773)) (node (lf 12147925125) (lf 17248542905) (lf 128108474179749) (lf 3162451)) (node (lf 88255274378863047984037892) (lf 14832771277) (lf 69826572574799) (lf 17046683683)) (node (lf 1925295) (lf 14161584277) (lf 16577650871) (lf 17047576702))) (node (node (lf 13356032135) (lf 101167217803412) (lf 15101321431) (lf 3178789)) (node (lf 2214780949) (lf 1459221259950268420) (lf 131407277777095) (lf 3195245)) (node (lf 1368103) (lf 5302181903) (lf 8855513644349823500462) (lf 123157382692916)) (node (lf 3288719399) (lf 51682885550102) (lf 68726792364093) (lf 3288719399))) (node (node (lf 113809185431687) (lf 4228358203) (lf 53332555735073) (lf 3326251)) (node (lf 120956615032972) (lf 127007486173319) (lf 1941739) (lf 12214992912)) (node (lf 1384489) (lf 6510223439) (lf 132507057856721) (lf 14362894422)) (node (lf 26941189333009) (lf 8255152219) (lf 141304358887647) (lf 26941189333009)))) (node (node (node (lf 1597587) (lf 16174686377) (lf 1810651) (lf 3162371)) (node (lf 12013707411) (lf 17114325175) (lf 1876069) (lf 3293509)) (node (lf 1351843) (lf 1794243) (lf 139104396091565) (lf 15033172003)) (node (lf 8560118009301034123400) (lf 1080987069898670224) (lf 2056419) (lf 139653010145376))) (node (node (lf 1543626759) (lf 33538661834773) (lf 69825498701911) (lf 3326229)) (node (lf 1237015) (lf 140750240546992) (lf 1044961022799544484) (lf 3195229)) (node (lf 125905692598437) (lf 15906480325) (lf 13503521126143398363182) (lf 13087604776)) (node (lf 4094042157) (lf 120960776290500) (lf 8389615675) (lf 4094042157))) (node (node (lf 79174032212100) (lf 7010591510958326464662) (lf 140202699612375) (lf 3326245)) (node (lf 262164) (lf 1026932878448541828) (lf 9076870068535266394278) (lf 3211631)) (node (lf 10846892702916925472774) (lf 14027448519) (lf 62129856946257) (lf 131953475846196)) (node (lf 7449468967) (lf 135804250415255) (lf 68726725247036) (lf 7449468967))) (node (node (lf 927837190414786694) (lf 8254906427) (lf 53332622835744) (lf 3260721)) (node (lf 10403111055) (lf 5436399685) (lf 1941613) (lf 125353990062096)) (node (lf 3221561382) (lf 6510223437) (lf 9445818464107210014896) (lf 1925315)) (node (lf 62125695639569) (lf 16846135515) (lf 9445881521099734106302) (lf 62125695639569))))) (node (node (node (node (lf 155653) (lf 132503030849705) (lf 1810525) (lf 141304359002353)) (node (lf 792713258540826760) (lf 68723570860085) (lf 9445746397716005191888) (lf 3178813)) (node (lf 122056126677134) (lf 647245) (lf 68727060930605) (lf 139647641436176)) (node (lf 101716168335497) (lf 6510223377) (lf 1007715) (lf 125358687682646))) (node (node (lf 4630683653) (lf 3959857203) (lf 139103322218701) (lf 3260675)) (node (lf 1220629) (lf 140200551866551) (lf 59380406698052) (lf 3342663)) (node (lf 29140078370853) (lf 6241787981) (lf 139104127393965) (lf 15436374118)) (node (lf 483363) (lf 1522266157846519826) (lf 1728691) (lf 139653278580836))) (node (node (lf 11208302727) (lf 29140413874196) (lf 12913288357932669026382) (lf 3326231)) (node (lf 14429642899) (lf 1614019) (lf 61029808365607) (lf 3318163)) (node (lf 125905692565637) (lf 8707854109071898083468) (lf 132507192058031) (lf 15771959336)) (node (lf 11879686309) (lf 1761367) (lf 16980598971) (lf 11879686309))) (node (node (lf 13758505101) (lf 9076653868811560468630) (lf 17114587351) (lf 3309863)) (node (lf 12550627475) (lf 5839052807) (lf 132506789404901) (lf 3252619)) (node (lf 127005875314855) (lf 16040714439) (lf 62129789829168) (lf 15033876576)) (node (lf 12819226791) (lf 9076798002144061472918) (lf 139105000063196) (lf 12819226791)))) (node (node (node (lf 1204357) (lf 11879686313) (lf 1567320846489067610) (lf 17249067249)) (node (lf 936845489248239752) (lf 1564735) (lf 1153045214564909264) (lf 3277119)) (node (lf 6509830161) (lf 1695949) (lf 13429734148748914294828) (lf 12080930868)) (node (lf 128104447385737) (lf 123709085573265) (lf 811059) (lf 138552827412566))) (node (node (lf 13221568645) (lf 12550840499) (lf 1810637) (lf 3350935)) (node (lf 12147925139) (lf 17114325175) (lf 59380406452260) (lf 3260747)) (node (lf 55528088969221) (lf 7315628109) (lf 69826572574823) (lf 16107462768)) (node (lf 1925293) (lf 14698602707) (lf 17114783927) (lf 139653412798566))) (node (node (lf 13355835527) (lf 101167217918100) (lf 15101321435) (lf 3244321)) (node (lf 14429905047) (lf 1613893) (lf 60480052543526) (lf 3309923)) (node (lf 8412490009117514285188) (lf 7449747535) (lf 140203773452495) (lf 12215287860)) (node (lf 15906218125) (lf 51682885648454) (lf 2072701) (lf 15906218125))) (node (node (lf 1171471) (lf 12416622761) (lf 53332690051153) (lf 3244331)) (node (lf 14832328853) (lf 12027736550504854511622) (lf 128108541542568) (lf 10939924496)) (node (lf 127005875298439) (lf 16040714383) (lf 141303419363565) (lf 16107618416)) (node (lf 16040452239) (lf 1794139) (lf 69827176546366) (lf 16040452239)))) (node (node (node (lf 1335431) (lf 16174686381) (lf 139103322218715) (lf 17249050849)) (node (lf 5570207763) (lf 17114325179) (lf 1594330349893869602) (lf 3178821)) (node (lf 319523) (lf 1695939) (lf 132507057823949) (lf 1597603)) (node (lf 8560118009301034123428) (lf 132505178579089) (lf 2023651) (lf 15772418144))) (node (node (lf 13221666949) (lf 12550824083) (lf 53332690034775) (lf 3195157)) (node (lf 1220741) (lf 17248542897) (lf 130307497435301) (lf 3227987)) (node (lf 88255274414894044026257412) (lf 15906513101) (lf 69826572574767) (lf 17046986878)) (node (lf 1053944579064430754) (lf 14832836805) (lf 2056315) (lf 138554572243056))) (node (node (lf 7305658333200028598407) (lf 101717107957927) (lf 140202833862863) (lf 3195173)) (node (lf 2147663892) (lf 15369609413) (lf 131407277777063) (lf 3309933)) (node (lf 25841275035655) (lf 7449862223) (lf 9372026984762365821102) (lf 125356405981236)) (node (lf 4228259887) (lf 122610110881991) (lf 68727664902236) (lf 4228259887))) (node (node (lf 11745239183) (lf 4094124083) (lf 53332622934096) (lf 3178801)) (node (lf 14765211796) (lf 127008023044231) (lf 1958123) (lf 13087408144)) (node (lf 26940786663461) (lf 7583965263) (lf 132507057856689) (lf 15033983072)) (node (lf 62125695688745) (lf 6376087635) (lf 140204578824383) (lf 62125695688745)))) (node (node (node (lf 873787397950718084) (lf 132503030800529) (lf 16980353243) (lf 3187075)) (node (lf 14161191059) (lf 1564847) (lf 59930162520133) (lf 3342661)) (node (lf 1368227) (lf 1925339) (lf 132507057627309) (lf 15033720928)) (node (lf 385069) (lf 1080987069898653840) (lf 2056403) (lf 126459138850916))) (node (node (lf 2617434119) (lf 29140480991253) (lf 69825498701903) (lf 3162391)) (node (lf 5838659603) (lf 17181425848) (lf 1062975421309026468) (lf 3244381)) (node (lf 99517145063557) (lf 13758931085) (lf 13503584177088541343790) (lf 117659019165736)) (node (lf 7315267629) (lf 120960776290452) (lf 8523833435) (lf 7315267629))) (node (node (lf 92368171745412) (lf 9076653869361651925158) (lf 14967070935) (lf 3162407)) (node (lf 155035032051730) (lf 1630279) (lf 8781695141208057757862) (lf 3244399)) (node (lf 10847144907794593103878) (lf 14966989007) (lf 62129856946225) (lf 138550545711156)) (node (lf 7449600047) (lf 9076798002144061571270) (lf 141304224653533) (lf 7449600047))) (node (node (lf 1187857) (lf 16845889723) (lf 53332488618016) (lf 3309873)) (node (lf 12819062927) (lf 5369282628) (lf 68727060930661) (lf 126453501706256)) (node (lf 3221561380) (lf 7583965261) (lf 8892402629997261095088) (lf 16107724912)) (node (lf 11215841098488869093392) (lf 14832853147) (lf 9445881521099733975230) (lf 11215841098488869093392))))) (node (node (node (node (lf 286739) (lf 11879702673) (lf 68725987057755) (lf 141304359002337)) (node (lf 936828446616682632) (lf 68723570810925) (lf 1013431976714764496) (lf 3309885)) (node (lf 122058542629014) (lf 745549) (lf 62129722466349) (lf 11274616867)) (node (lf 128105521160359) (lf 7583965201) (lf 1007699) (lf 126458199326806))) (node (node (lf 4630814725) (lf 3557187603) (lf 15101305037) (lf 3293443)) (node (lf 3556941843) (lf 17114325179) (lf 59380406698020) (lf 3162443)) (node (lf 55528357437477) (lf 7315529805) (lf 8855504637150434525356) (lf 1925155)) (node (lf 1342104577880981538) (lf 1761491) (lf 1126035161941164210) (lf 15772467302))) (node (node (lf 13355786375) (lf 32988905898004) (lf 12913288357382577635406) (lf 3244315)) (node (lf 118209782145171) (lf 1630403) (lf 56631493189671) (lf 3342687)) (node (lf 125906229436549) (lf 1695823) (lf 140203907735759) (lf 131952670539816)) (node (lf 15906250925) (lf 52232641470535) (lf 17114816731) (lf 15906250925))) (node (node (lf 11610988677) (lf 12416639157) (lf 17114587343) (lf 3326247)) (node (lf 14698111123) (lf 6912794631) (lf 128108608659625) (lf 3187075)) (node (lf 127004935774343) (lf 13893165199) (lf 508967238280806448) (lf 15302312036)) (node (lf 11745419407) (lf 9076798001593970114710) (lf 140754468831452) (lf 11745419407)))) (node (node (node (lf 1335429) (lf 97318390276241) (lf 1567320846287716428) (lf 17249067233)) (node (lf 1204243) (lf 174826577149998) (lf 1153045214430691536) (lf 3309887)) (node (lf 158336117121040) (lf 1679555) (lf 13429788193594314162220) (lf 1490979)) (node (lf 128105521225897) (lf 132505178595473) (lf 679987) (lf 139652339056726))) (node (node (lf 11074117765) (lf 12148170899) (lf 2072797) (lf 3178765)) (node (lf 1220755) (lf 17114325167) (lf 125909316706469) (lf 3293515)) (node (lf 55528894341157) (lf 6241755149) (lf 62129856897103) (lf 16912449571)) (node (lf 1433763) (lf 14430134419) (lf 16577781975) (lf 16108052592))) (node (node (lf 11208417415) (lf 828761849185206420) (lf 123710025162959) (lf 3293473)) (node (lf 118209782145159) (lf 6778626117) (lf 56631426072614) (lf 3342691)) (node (lf 8412526037914533249156) (lf 6375989319) (lf 140203773452463) (lf 13087703092)) (node (lf 1062946280693858444) (lf 51682885648406) (lf 68727732019293) (lf 1062946280693858444))) (node (node (lf 9731956871) (lf 101717040857256) (lf 53332690051105) (lf 3260715)) (node (lf 14832328845) (lf 127008023109831) (lf 131957033582760) (lf 92368640737296)) (node (lf 6715398561535624495238) (lf 8781650092566125265038) (lf 141303419363537) (lf 16912924796)) (node (lf 8781505959783715618958) (lf 6376104027) (lf 69827176415294) (lf 8781505959783715618958)))) (node (node (node (lf 1597575) (lf 132503030833297) (lf 15101305051) (lf 17248952545)) (node (lf 5570224147) (lf 12819292335) (lf 15504023779) (lf 3195205)) (node (lf 417827) (lf 1794255) (lf 132507057823917) (lf 14362001443)) (node (lf 8560081976655523119240) (lf 1080987069898670284) (lf 2023635) (lf 131956428636256))) (node (node (lf 13221798021) (lf 6863008549520194945170) (lf 69825498701915) (lf 3227925)) (node (lf 1482901) (lf 17248493745) (lf 1062977070778040516) (lf 3277139)) (node (lf 99517413531813) (lf 14027432077) (lf 69826438291535) (lf 98967321215016)) (node (lf 1417261) (lf 14832836757) (lf 8523849851) (lf 139654083887216))) (node (node (lf 92918464454791) (lf 101717107859607) (lf 15101321423) (lf 3227941)) (node (lf 180244) (lf 13758931077) (lf 131407143297191) (lf 3342701)) (node (lf 56628003282983) (lf 7449731087) (lf 9372022478413690945710) (lf 126455917625396)) (node (lf 7449485359) (lf 122610110881943) (lf 68727664902204) (lf 7449485359))) (node (node (lf 13892722831) (lf 8254890043) (lf 436900847076114464) (lf 3211569)) (node (lf 14765211788) (lf 963883583311200390) (lf 1925347) (lf 117657408552976)) (node (lf 26391030841380) (lf 62128917192783) (lf 141303419347153) (lf 15302418532)) (node (lf 26941055115281) (lf 4501428942933745877018) (lf 140203773386943) (lf 26941055115281)))) (node (node (node (lf 1089541) (lf 16174686353) (lf 15101305037) (lf 3195139)) (node (lf 10403111059) (lf 17114325167) (lf 59930162520101) (lf 3162439)) (node (lf 1466531) (lf 1053962173398220994) (lf 139104127590605) (lf 15301640227)) (node (lf 368675) (lf 1728595) (lf 2056371) (lf 15772450916))) (node (node (lf 4764917767) (lf 33538661720085) (lf 69825364451415) (lf 3211543)) (node (lf 5838659591) (lf 17181425840) (lf 1062977070777794724) (lf 3293533)) (node (lf 125906229469349) (lf 15906611405) (lf 13503584176538181550126) (lf 123156577386536)) (node (lf 4094009381) (lf 118761350267028) (lf 8523833403) (lf 4094009381))) (node (node (lf 1207006484530044932) (lf 9076653869361651925142) (lf 17114587355) (lf 3211559)) (node (lf 1269907) (lf 5839118407) (lf 9076843046387410583718) (lf 3285391)) (node (lf 100617059377319) (lf 16040730831) (lf 62129856716849) (lf 139650057355316)) (node (lf 11879702695) (lf 8191327264458147414166) (lf 1153060609606910172) (lf 11879702695))) (node (node (lf 44533509529617) (lf 12550824091) (lf 123709890961617) (lf 3326257)) (node (lf 14966546575) (lf 573508) (lf 62129722662989) (lf 15771762704)) (node (lf 97318121824421) (lf 62128917192781) (lf 9445818464107209818288) (lf 16913031292)) (node (lf 11216124826914795126800) (lf 16846151899) (lf 9445881521099197104318) (lf 11216124826914795126800))))) (node (node (node (node (lf 1161947396767268868) (lf 16174686383) (lf 68725987057741) (lf 17249067261)) (node (lf 936845489248256140) (lf 1423171021246464044) (lf 1153045214564942040) (lf 3162431)) (node (lf 122058542629006) (lf 745551) (lf 68726792429645) (lf 11275624488)) (node (lf 128104984289445) (lf 62128917192721) (lf 1007667) (lf 15772336214))) (node (node (lf 10000343173) (lf 11289668610479358230546) (lf 16980386013) (lf 3318163)) (node (lf 3556941829) (lf 12819292335) (lf 55531914428452) (lf 3195211)) (node (lf 29139809902597) (lf 6241755205) (lf 9298240007368015970476) (lf 1925283)) (node (lf 1433773) (lf 1794259) (lf 17114783975) (lf 131956831289446))) (node (node (lf 10134610055) (lf 101716973625493) (lf 123710025195735) (lf 3178785)) (node (lf 12282159239) (lf 1728707) (lf 61029808136231) (lf 3162467)) (node (lf 6641602578041397330052) (lf 5436465223) (lf 140203907735727) (lf 138549740404776)) (node (lf 11611185293) (lf 47834326425623) (lf 17114816699) (lf 11611185293))) (node (node (lf 13758472325) (lf 101717107974313) (lf 9371954918371161194702) (lf 3162411)) (node (lf 14698373275) (lf 56630687948871) (lf 132506789404841) (lf 3219847)) (node (lf 100617059360903) (lf 16040845519) (lf 62129789599792) (lf 15436529766)) (node (lf 16040452263) (lf 15101272279) (lf 2089087) (lf 16040452263)))) (node (node (node (lf 1597573) (lf 132503030833321) (lf 1567320846489067596) (lf 141304224686305)) (node (lf 1543675923) (lf 12819325111) (lf 1859683) (lf 3326271)) (node (lf 1335331) (lf 1794253) (lf 13429788191944442740780) (lf 1491107)) (node (lf 128105521160329) (lf 132506252353741) (lf 67076786634802) (lf 125359358771296))) (node (node (lf 13221601413) (lf 12550856883) (lf 16980353229) (lf 3260685)) (node (lf 12147925139) (lf 12819308721) (lf 130307766132933) (lf 3342667)) (node (lf 55528894275589) (lf 14027432133) (lf 62129856897071) (lf 16912769148)) (node (lf 1532079) (lf 14698569875) (lf 16577781943) (lf 16913358972))) (node (node (lf 13355901063) (lf 99517749035156) (lf 140202833862871) (lf 3326241)) (node (lf 963870385950048390) (lf 6778560517) (lf 60480052314150) (lf 3178861)) (node (lf 8412526040113556504708) (lf 7449731143) (lf 131407143362735) (lf 117659824472116)) (node (lf 1433647) (lf 47834259308566) (lf 68727732019261) (lf 1433647))) (node (node (lf 96216999387271) (lf 1531963) (lf 53332689952801) (lf 3309867)) (node (lf 10335977612) (lf 118211393151111) (lf 131957033566376) (lf 98965710602256)) (node (lf 8486285992611741450374) (lf 1712209) (lf 141303419347177) (lf 17047142526)) (node (lf 1450033) (lf 6241869907) (lf 69826371108926) (lf 1450033)))) (node (node (node (lf 1335443) (lf 11879653521) (lf 16980353243) (lf 1157564759124345056)) (node (lf 10134659219) (lf 1564855) (lf 8634112179769926238370) (lf 3227973)) (node (lf 811043) (lf 1925327) (lf 139104396091597) (lf 14362632278)) (node (lf 8560118005452542083208) (lf 1008921229322190992) (lf 2023603) (lf 138553498501216))) (node (node (lf 1105927) (lf 1482805) (lf 53332690001999) (lf 3277077)) (node (lf 12147925125) (lf 12752191664) (lf 1062977070778040484) (lf 3178845)) (node (lf 95119098552453) (lf 14832738501) (lf 69826438291503) (lf 12215189544)) (node (lf 3288703013) (lf 14564237461) (lf 8389615707) (lf 139654889193596))) (node (node (lf 92918464454789) (lf 100617327796375) (lf 17114603743) (lf 3309861)) (node (lf 262166) (lf 15369543813) (lf 9076870068535266394310) (lf 3162479)) (node (lf 56627600613383) (lf 4058707078566841466894) (lf 1974385) (lf 15772057652)) (node (lf 4228243495) (lf 119311441649815) (lf 68727664771132) (lf 4228243495))) (node (node (lf 13892968591) (lf 4228341811) (lf 53332622934048) (lf 3244337)) (node (lf 14765162636) (lf 1035941177349128326) (lf 2056427) (lf 123154966773776)) (node (lf 2751774756) (lf 53331750412305) (lf 9445818464107210014928) (lf 15436636262)) (node (lf 62125695672361) (lf 14967087323) (lf 9445881521099734106334) (lf 62125695672361)))) (node (node (node (lf 1409392645) (lf 8855234388183685070992) (lf 16980386013) (lf 3227907)) (node (lf 12013723795) (lf 2089151) (lf 55531981545509) (lf 3211591)) (node (lf 1859747) (lf 1679437) (lf 139104127590573) (lf 15302156388)) (node (lf 483373) (lf 6107619411) (lf 1859795) (lf 131956697071716))) (node (node (lf 4765048839) (lf 32988906012708) (lf 69825364418639) (lf 3277079)) (node (lf 1252047976952643590) (lf 140750240546992) (lf 1892455) (lf 3211615)) (node (lf 125905424130181) (lf 14832738445) (lf 140203907735783) (lf 125355600674856)) (node (lf 7315234853) (lf 120960373522580) (lf 17114833147) (lf 7315234853))) (node (node (lf 9731940485) (lf 9076626847213796245654) (lf 140202699579599) (lf 3227943)) (node (lf 1532059) (lf 6912860231) (lf 9076870068535266164902) (lf 3309935)) (node (lf 127005338443943) (lf 14027448463) (lf 62129722499121) (lf 1597622)) (node (lf 12819243183) (lf 9076798002144061571222) (lf 140754468946156) (lf 12819243183))) (node (node (lf 360305563516649484) (lf 16845856923) (lf 141302345474257) (lf 3227955)) (node (lf 14966841499) (lf 655430) (lf 62129722662957) (lf 131951059927056)) (node (lf 92919941079177) (lf 53331750395921) (lf 9445818464106941382832) (lf 17047249022)) (node (lf 11879702697) (lf 14967070875) (lf 9445881518900173848766) (lf 11879702697))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9823dcc2e10795 0x97212cc2590b2e 0x4ec12842618452 0x16d42f647bb8162) (w 0x1efe0e380ee8f7b 0xa76149829d0365 0x1a23e0c5850bd9 0x117c1ed47c38676)) (q (w 0xb841e847c58b52 0x1f260f580788f8f 0x1f2e2cb85a109b1 0x1f362ca859b0bed) (w 0x1f3e22a844b0639 0x175a3e8c58d0799 0x16541f147d38b6a 0x1b7433043dd87ba))) (q (q (w 0x1d6c288875287c7 0xa6c0d946618eb2 0x124426447d58522 0x16fc30385e08faf) (w 0x1f6e37386a68fb3 0x121a3eec5bf0bc1 0x1f723efc4570c1a 0xaac12c47dd8c0a)) (q (w 0x16ac155825c8fc3 0x1f962d8825c8fc7 0xf7a3f3c5b50bd1 0x16142f447e988a2) (w 0x17aa3f6c3cb0fd7 0x16fc2ef47ef8b6a 0x1fce10581b28fe3 0x19023fac5110bc9)))) (q (q (q (w 0x14ac2b346278c4e 0x19bc36186ac8c83 0x97a3fbc1a50612 0x8b412547f982c2) (w 0xd543f647fb815e 0x4d4128435186a2 0x694315867086ab 0x1fb61d283ba8ce3)) (q (w 0x9623fec5ab04b9 0x4223ffc29702c2 0x162c2534801853e 0x20162e181b29007) (w 0x190a403c42d0775 0x70c0d946438c56 0x10bc28b85e49013 0x203606e801a9017))) (q (q (w 0x8c4407c0dd0141 0x57412c4811815a 0x2d4114824a82bb 0xa8e15181b29027) (w 0x129a40ac29704b9 0x13e42f248178922 0x86430882c09033 0x20762dd85ec9037)) (q (w 0x692211c4230905 0x107c3ee466f8cde 0x207e29585ee8fbb 0x1002410c4270bc1) (w 0x13221d7c3af01ca 0x2002411c4910a56 0x1f041e6480188ae 0x209e2d8825e904b))))) (q (q (q (q (w 0x4041b083ff08cd 0x1f6c36c48298212 0x20b629c882b8612 0x17da417c2cb05f5) (w 0x1b8c30f48318b7e 0x149a419c0070cd6 0x20d625a84b90392 0x180241bc403077d)) (q (w 0xb5c41a48398b3a 0x20f62c184a49077 0x100241fc4390795 0x18a2420c0e10836) (w 0x8b405046298c56 0x18b437286a48c57 0x1692316c05d0612 0x4a40ba4843845e))) (q (q (w 0x211e11781b2908b 0x129a424c5b50ba5 0xa3c15d484b8252 0x213e1c0847a909b) (w 0x15e41ac851b0639 0x6ca28dc2c50afe 0x2e406b48518b8e 0x21561c3847890a7)) (q (w 0x187e310861f000d 0x18860f181dd0571 0x7760f181dd0579 0x4120f1c36f0afd) (w 0x19c4370485781be 0x216e19485d290b3 0x97242ec36f0af5 0x211e08d8169108e)))) (q (q (q (w 0x1d5a42fc2290491 0x57c0d948618452 0x21961c082fe90c7 0xada433c0df01e9) (w 0x20cc0d24869842e 0x21ae1c1847a9067 0x21b609082cb0971 0x8ce2e382330b49)) (q (w 0x128a335c66b0349 0x1aa4184486f8b06 0x21c62ce824e8d53 0x1174439c0e10801) (w 0x1840e648758b8a 0x21e628f84b690ef 0x1a43dc5870bd9 0x41230cc61b0c32))) (q (q (w 0xa5c15b461b81ba 0x21fe0f782b690fb 0x2142440c0b907a1 0x1174300485189ee) (w 0x38418e48838b8a 0x221e1178280910b 0xeea444c5bf0bf1 0xb5c25c488b8806)) (q (w 0x223e27d85d2911b 0x362448c2ab0c01 0x4a40bb4893814e 0x225e06e80f2912b) (w 0x175a44cc061010d 0x17c406489b8b0e 0xedc1d980f701e6 0x227610a8086901b)))))) (q (q (q (q (q (w 0xefa44fc2d70781 0x1d22450c2410146 0x1692451c73b0872 0x203a452c3a90462) (w 0xea440848a7815a 0x22a615286009023 0x20c04480630729 0x22b607080f29157)) (q (w 0x1692457c3a507bd 0x175213ec27f04fa 0x1afa13fc503050a 0x11143edc3090fb6) (w 0x22a62e388a89163 0x2212459c1e500f1 0x1f3c084810506ca 0xb2c1e04885858a))) (q (q (w 0x90c2c584a4916b 0xf3c2c484c8916f 0xb04108829c9173 0x70c12448bb8576) (w 0x22f60e285df0b3a 0x17a245fc38505fd 0x15340d948c18a56 0x231622683da9187)) (q (w 0x16c406283ad07c1 0x232622b85fa918f 0x132a465c2cb0975 0x1b9c34a48cd8922) (w 0x233e1b185528d2b 0x234629a85370fed 0x1362469c5890999 0x14ac46648d5892a)))) (q (q (q (w 0x236629584ca91af 0x84c103884d0365 0x160c264484d8582 0x1d343ab87ce91b7) (w 0xb0410987d48f9f 0x114424548dd8576 0xe24226848a91bf 0x238e27d85d491c3)) (q (w 0x14a4472c2db09c1 0x23a620183c091cf 0x1f52475c3850601 0x23b615d82c10422) (w 0x1244477c2e10999 0x23ce29485e891e3 0x6ca410c6131041 0x37c14048f5851e))) (q (q (w 0x16ac14c825a91ef 0x22be1f388ae91f3 0x23ee013802904a1 0xf2a47ec0df01e5) (w 0x23fe17088d391a6 0xf3a480c2e10f11 0x77c404490385c2 0x241602284dc9013)) (q (w 0x1384483c2db05fd 0x242e29587e69213 0x17e2486c49509c1 0x243e2d384e10b32) (w 0x1232488c2cb0601 0x18a400349138666 0x138c2d684dc8c53 0x71425d4915892a))))) (q (q (q (q (w 0x24661c28568922f 0x246e3da81f90e05 0x42248ec2e1099d 0xaa4151491f80e6) (w 0x19061c286408547 0x962490c5af04c1 0x158a491c1510516 0x14a430049258a56)) (q (w 0x24a601680f6924f 0x178a495c4910999 0x17e2496c4f90b66 0x7e437d492f90a2) (w 0x12404149318f4e 0x14ac26749338086 0x107c1dd493585c2 0x24e62ce85f8926f))) (q (q (w 0x214249dc49509ad 0x151e2ff85fb0a8e 0x17f62fe85910bfd 0x17fe01681c70295) (w 0x1f0a3e4c36b0f91 0x12445947c3805e 0x17fe08c85fe9167 0x155211ac11d0469)) (q (w 0x13cc2a8455589e6 0xbde16282f68aa3 0xbd224bc2c9092d 0xb0c16c42f5858a) (w 0x5b608d816c85b3 0x154a0b7c11b02dd 0x13c4292455389e6 0x149e27885268a4b)))) (q (q (q (w 0x51a0a5c1190295 0x4640a641478232 0x53e08c814e829b 0x20220a4c1190291) (w 0x13cc46748098232 0x5660898158919f 0x89a0adc11302b5 0x4440984227822a)) (q (w 0x4ce08881328263 0x211a3ffc0c70ffd 0x6ac28d48478b5e 0xd4621f83508a37) (w 0x1f52406c2c31019 0x1894003493d8ed2 0x187630e80068c4b 0x692003c623000d))) (q (q (w 0x19a40d246238cce 0x69633681a48ccf 0x89a334c67f044d 0x1a9418442278d02) (w 0x19fe35383088cdb 0xc22340c6ab0611 0x1abc18446a58d5a 0x1a9e35983a28613)) (q (w 0xe8a355c6b50745 0x1b2424943a38d62 0x1abe36684928d5b 0x124a358c6cb0925) (w 0x1b9434344938d8e 0x18ee372863a8d0f 0x1a7232dc6e50cb5 0x1b9436b469d8dca))))))) (q (q (q (q (q (q (w 0x188e37286228d67 0xe8a336c6e50cd9 0x1b9424943a38dca 0x18ce37386328927) (w 0x1ae2329c6e70ca5 0x1b9c36846b58dce 0x1876373861c8d73 0x19fa333c6e70ccd)) (q (w 0x1b8c31a467f8dce 0x195637186548c6b 0x1a5a32fc6e30cbd 0x1b8c35046978dc6) (w 0x19a637186688d43 0x1ab2353c6e30d4d 0x1b7431746ad8dc6 0x19e636e86788c5f))) (q (q (w 0x692003c6dd000d 0x1b7434041a58dba 0x1936361864c8d03 0x1af234cc6c30d31) (w 0x1b0c36046bd8d86 0x189636186248d83 0x1a3a352c6c30d49 0x1a4432c468f8d22)) (q (w 0x199634886648cb3 0x193a31cc6910c71 0x1a4433e464f8d22 0x1a463bc801a8cfb) (w 0x6a189c3130035 0xb0c00d42c7858e 0x1b0e388801a8587 0x6a162c2c50035)))) (q (q (q (w 0xc3400d42c98592 0xc6618c801a861b 0x6a363c7390035 0x1df400d46c98eea) (w 0x1b363bf801a8d97 0x6a368c77b0035 0x1d7c00d46d78ee2 0x1b8e3bb801a8dbb)) (q (w 0x6a372c7730035 0x1bcc00d46e78e9a 0x6600c831c8037 0xc72379c7130639) (w 0x5418e400f801e 0xc7639386f2802b 0x125a348c7270d21 0x43c3614497823e))) (q (q (w 0xb2608f82c88d87 0x1aba379c2690ffd 0x45c35846af822e 0x124e08b84928d63) (w 0x1b1a356c1170d59 0x1c7c36446c78e0e 0x1b2e39786ca8d93 0x1b42366c7330d99)) (q (w 0x1c5c36b46d18e56 0x1b7638786dc8daf 0x1b92371c7230dc5 0x1c2c37346e58e36) (w 0x6e375801a8dcf 0x24f2375c84704b1 0x4a445b47118e1e 0x1ce627c84ba8e27))))) (q (q (q (q (w 0x8fa3a6c1290955 0x20ca3afc1291006 0x49c3b8c2250446 0x13723b9c2450482) (w 0x1dde0b187758b5e 0x129c0dd83290fed 0xb843aa4779894a 0xe84171861e8ef7)) (q (w 0x1d523bec3cd07a2 0x120a3bfc7590a56 0xa7c15d47ff8712 0x22de0fc817a908f) (w 0x23d249ec129047d 0xb0415d82050422 0x24fe16583be91eb 0x250647185871279))) (q (q (w 0x16cc27085290bd5 0xc412449438b32 0x12942c185d2928b 0x25261c08300928f) (w 0x17942f081c51009 0x175c2c38240900b 0x5540ab88329297 0x25362df85fa9067)) (q (w 0x92c01881c90295 0x17942f0859d0492 0x84410281b2929f 0x254e14582b692a3) (w 0xc2240ec4351039 0xfd24aac37506fa 0x16742f143f58b76 0x18c127852512af)))) (q (q (q (w 0x256607b85ff00c2 0x2fa4adc4fd0ac1 0x23da4aec0070c7e 0x25862e1895f8456) (w 0x17b420185b30bc1 0x4440ba496388e6 0xeac42041758226 0x282420c5c108b6)) (q (w 0x37411683ad0186 0x1c3c4a849658156 0xc024b3c6f10ed2 0x1b4c28749698942) (w 0x32c40a450f8d4a 0x20562d8822904ca 0x259a4b5c49b0b1d 0xaec15e826512c2))) (q (q (w 0x16a44a649618216 0x25b624f858e92cf 0x25be14b829f0edd 0x18024b8c26510bd) (w 0x1b4084497388c6 0x25640e587c292eb 0x2d42f180f7077e 0x5c42ce8977885a)) (q (w 0x93a4bcc3a50aae 0x10b405a80f70bfe 0x25e60b8897912f7 0x256621680b512b1) (w 0x25de4bb859d12f5 0x25ee4bc89590de9 0x10324bbc3a512ed 0xfb44bec66d0d6e)))))) (q (q (q (q (q (w 0x93c01a82d892ff 0x17941df859d0672 0xe9421680b50bc2 0x260e21685e29303) (w 0x217c4c2c12102f5 0x1d8413289790ec2 0x2d41dd485f92f2 0x5ec250856892f3)) (q (w 0x17a24c3c3810602 0x26262b0892d925a 0x262e089811102ed 0x1ec400780150d99) (w 0x263e303894c931b 0xaf24c8c4f90ac1 0x1840414993853e 0x20543b2499580da))) (q (q (w 0x45c252871c932f 0x28c41b49998222 0x36423d82cb106f 0x15824cdc3810602) (w 0x5c44bd499d8a56 0x217e42f81f90aae 0x238a4bdc297057d 0x1a0c143499f8b6a)) (q (w 0x174c13a8623050f 0xa6430b49a18bb2 0x3ba4d1c2c1056e 0x159a4d2c08301f2) (w 0xb6c43249a78702 0x26ae40a876c9353 0xe9405a8911077d 0x26be14582bc935b)))) (q (q (q (w 0xefc19d802f05b1 0x26b24d8c0b501ee 0x26844d6c40308e2 0x7cc0fb84fb1332) (w 0xe944cd89ab046e 0x175a4cdc85f132e 0x16a430049b38b72 0x266c4c38996936b)) (q (w 0x93c2d189b09337 0x100c05a80f70bfe 0x8dc0f981f71342 0x1e0c27d871502e2) (w 0x266c3c1878b130e 0x554265485f90be 0x7542f549878a5e 0x7542f7499b83a6))) (q (q (w 0x28c06c49b783a6 0x35c01d81769373 0x26f630589929377 0x7f428686b90ce9) (w 0x26fe0dd83250d73 0x270633686cf0a19 0x14644e1c7d50579 0x25dc3088980938b)) (q (w 0x6ec4e0497782e2 0x272629c85e8938f 0x6dc3bc85830922 0x19d436c81fd033e) (w 0x188c33949cb8cfe 0x25dc4d549cd83fa 0x26ae0dd850c92ef 0x273e11482650495))))) (q (q (q (q (w 0x274630c86310151 0x3624e9c2ab1299 0xb3c17e49d58046 0x2fc321830893af) (w 0x19a433549d99376 0x19f418449db84ee 0x6e428381fd13bb 0x10d421d85d31336)) (q (w 0x1daa4efc5b50fa6 0xadc132876f137a 0x42c4ef89e192de 0x405449df83de) (w 0x18c431f89e3817e 0x35c047866d0d02 0x11ec1a4823701b2 0x16d42e98507086a))) (q (q (w 0x14e4248858e8c7f 0x14240dc85d893cb 0x35c04789e293cf 0x19cc319863b01b2) (w 0x18ce4f381fd0cea 0x12844ae803d05f9 0x35c0bb808f0256 0x22c42db85d301b2)) (q (w 0x174a4f1c47b0692 0x21be283832110de 0x8dc31981d113c5 0x18ce4ef847b10de) (w 0x18ca4f1c6990cf5 0x11ec31f83831316 0x18ce4bb885f13be 0x26dc138898b1399)))) (q (q (q (w 0x42c4f087d30f7a 0x25dc4f3863308ee 0x1332319c1ef10be 0x1244252463f807a) (w 0x277e132825092ef 0x279e1a683530991 0x18fa4f4c2eb05fd 0x26043db463f8076)) (q (w 0x270a4f5c2bd053e 0x26624e1c7330f62 0x128a4f6c1a1137e 0x56c0bb49ef8922) (w 0x36405189de93e3 0x1db4308876a93bf 0x27d609089de93e7 0x12940cf832b1381))) (q (q (w 0xcac25547798ef2 0xa342f549f7864e 0x7f429c819f13f3 0x1a2c33e86df1336) (w 0x1a0418486a50b06 0x27dc4e38977094a 0x10ec1f6846d13ea 0x1fc196862c93eb)) (q (w 0x23c095895d0072 0xcb44fb89d8865b 0x35c06c898b011e 0xfb421d89f503ea) (w 0xe8a0fac46d08d6 0x1032196c3ef0126 0x124429c8303060e 0x1acc06a832d0b1e)))))))) (q (q (q (q (q (q (q (w 0x98613282608607 0xa2c13b83030172 0x16f435a85ed0bd2 0x7f44e686750ce6) (w 0x26dc2d88111036e 0xc1e0dd86b88607 0x18b62d880cb04c5 0x5440bb46b58452)) (q (w 0x17b414586b50d73 0x27dc18384a50b06 0x26dc42f810b0606 0x276c1a589e48607) (w 0x1acc19685ed0bd2 0x36433985bd011e 0x6dc0fe89cd01ae 0x27c2183c9b7046e))) (q (q (w 0xd2c29c86e10cca 0x25dc25285830bd2 0x26fc4f683071376 0x1de2183c479136e) (w 0xa2c40e85ed0b06 0x4840bb815104c6 0x35c4c580b913be 0xc0c23c830706ee)) (q (w 0x16c411481f5136e 0x1de642f863313e6 0x25824dfc34f05fd 0xc0c3b689630516) (w 0x18cc23684710ef2 0x1dac4e285e48607 0x7d43b687690e1e 0x17820fac40303de)))) (q (q (q (w 0xc1a4b0c24f0b3a 0x217c0fa84790706 0x7d618187790c66 0xc0e4d586710da9) (w 0xc1e30386110f69 0xc1c3d9860b0f6d 0xc1c0f789ea860f 0x128a0fac85f03ea)) (q (w 0x14fc2fe47798656 0x26ae248863e92c7 0x3524e2c3a5077d 0x163c1d1832d012a) (w 0x9dc13885d5093a 0x7f43de8673139a 0x266c202810b08da 0x2722196c1b70b6a))) (q (q (w 0x7f403f846b06ee 0x1acc317867900ba 0xe44d586310c6e 0x36404789d10152) (w 0x6dc095832d01ae 0xe62da899b080e 0x11b42f489bf1395 0x1014203810b08e2)) (q (w 0x2fa02ec5b51336 0x12440ad86630c4e 0x23c4e889d5094e 0x266c0bb80d701b2) (w 0x17a2196c9bb0b6a 0xdde21d84790696 0x18be28481b90ba9 0x8dc01c805d0659))))) (q (q (q (q (w 0xe9405a893e8073 0x1760888117094e 0x17401c81ef13c1 0x173424e858e8073) (w 0xcb61b882fe80bb 0xb0a24ec08f13a1 0xe0c18045cd806a 0x142441e862e8c63)) (q (w 0x100c01c81f48c5f 0x5da01cc85f0c66 0x5436441f58042 0x265a319c00f0032) (w 0x142c2e940398072 0x19e60eb81788c6f 0x5ea41ec2cb1389 0xec24e49bb8256))) (q (q (w 0x5d40bc80d701b2 0x27260a88178937f 0xe411b89bb137d 0x272e1b88478937f) (w 0xe944eac0b5077d 0x26b64d689be93b3 0x17324edc28b0bd9 0x10c41ee45cd8232)) (q (w 0x279630585fa93bf 0x1bc24efc2db13bd 0x25bc35a876b043a 0x5e40a8810b13c2) (w 0x14e413888588d6b 0x17a42f681db098e 0xbf4180846f06e2 0x1f4c2da85d30942)))) (q (q (q (w 0x4940bc81750d6a 0x1b6c29c412582f6 0x1c0c10e87b48d6b 0x1db44f9898090b3) (w 0x27862de85ea9303 0x27ae03a838d010d 0xe342a082ed06d9 0x26024f6c46100ea)) (q (w 0x5ec092812112e2 0xe442f89ad137e 0x4960a882628073 0xa7c2a382130579) (w 0x1b4c28545478c16 0x1b8429c485f8d4a 0xe601c89969303 0x265e2a1816909b1))) (q (q (w 0x6400780150dad 0x2d44e749ad8f0e 0xe601c8761137f 0x84c103829d125d) (w 0x48435c492f8c16 0x27d610e82bc93e3 0xb624fdc05f010d 0x27f61dd83bd066e)) (q (w 0x177a4ffc00b015e 0xb2c17e4a018b86 0x281600a85cc9407 0x1a92503c00f05b1) (w 0x1aa2504c43b086a 0x2632505c43b086a 0x1f8a4c6c7b10032 0xd8c3004a0d8196)))))) (q (q (q (q (q (w 0x28461ac8394941f 0x6ca1bfc37f08f5 0x11e2509c213040e 0x4641244a158706) (w 0xb6c1f24a17823a 0x8741604a198172 0x28762db85d29437 0x125a50fc46107b5)) (q (w 0x2514125449789ea 0x20c40f48550928b 0xeb4163496792ce 0x288e03180f69443) (w 0x28961048073010d 0x154a513c06d0105 0xd3423c4a2986ba 0x28b61b882fb1457))) (q (q (w 0x128a517c0b5049d 0xb62518c2cd0a0e 0x279c23c4a338672 0x28de34c86d2946b) (w 0x28e61a583470991 0x1b6429d4a35946a 0x28f61b182f69477 0x96250ac10b1429)) (q (w 0x13ec2b14a3f8172 0x290e28885dc9483 0x29162d3853f125d 0xf32482c0431209) (w 0xe0423c4a478172 0x292e1c385689493 0xbda526c43108e5 0x293e1f083df06c2)))) (q (q (q (w 0x294629682df0991 0x234a49ac9350e81 0xa2c05c825902a2 0xb843de88d38f8e) (w 0x14540a084b694a7 0x295e1c0847294ab 0xf3252cc495096d 0x31c3634a5b873a)) (q (w 0xe941f04a5d8182 0x153449c88f894bf 0x10b43ec493982d2 0x2ec05e862894c3) (w 0x298e35483090efa 0xd5a532c1c50571 0x14c416e835186a2 0x299e16583b886af))) (q (q (w 0x1fb2534c951056d 0x107c2f24a6b87ce 0x964024810894db 0x297e0668a5e94df) (w 0x29c6294828b0fdd 0xce1dc80330775 0x944125822d0b99 0xdbc242422d877e)) (q (w 0x29d622985fc94e7 0x16b41f04a778a8a 0x29ee0e4814694f3 0xefa53ec54b09c1) (w 0x115c2fe4a7f8966 0x2a0e23285fc9503 0x147c3f845458a8a 0x1fa605c87e8950b))))) (q (q (q (q (w 0x2a1e1dd83370779 0xf7a544c9510579 0xf72545c3db009e 0x3241f24a8d85de) (w 0x2a4602683e0951f 0xf9242ac10b10a9 0x1f5415b4a9385de 0x2a5e0b284d8952b)) (q (w 0x2a662c8859b1515 0x1fba489c9130bc9 0x115c2444a9b8a56 0x2a7e10c8580953b) (w 0x149a500c5111401 0x125425c4aa18396 0x2a9654582c49547 0x22a553c3850acd))) (q (q (w 0x15e2554c39300c6 0x15242bc4aab86ba 0x12e453d84b48a93 0xaac1314a7b8b3e) (w 0x2abe1b78488955b 0x14ea558c5b104c5 0x16ac4484ab383b2 0x2ad620f83b89123)) (q (w 0x17da532ca650fe1 0x71c0a34ab7889e 0x2aee2d58aac9573 0x13240a885291072) (w 0xa944af4abd899a 0xf7c1798a20854b 0x154a4afc5ad07ba 0x7fc3f94a2183c2)))) (q (q (q (w 0x2afe2d7825a8fe7 0xc22560c5a709ad 0x210a561c32b07da 0x169c26f48438b5e) (w 0xd40a34ac58a7e 0x13340ec8158958f 0x12543bb4ac98992 0x211e30688469597)) (q (w 0x175401086291585 0x2b0e11f85d70482 0x175a3b8c7710481 0xda41f24acd850a) (w 0x11ca03cc07905da 0x148425d4acf85f2 0x2b2e2728aca95a3 0x1542569c1bf0bb1))) (q (q (w 0x8fa0f5c1eb06d6 0xaea569c28515a6 0x96a56ac2990c1a 0x23ba56bc72102c6) (w 0x2662477c1170226 0x1fe256cc71d09f6 0x262c38247f9819a 0x204e133881295b7)) (q (w 0x10c41e64add95b6 0x5a446a4adf8c02 0x2b86477872091ab 0x1b0a3f5c7eb0799) (w 0x2b8e00780150032 0x2222572c1ef0579 0xbea444c53f0b4e 0x1a043554ae78652))))))) (q (q (q (q (q (q (w 0x1c1443f817495d3 0x14a421885fc82eb 0x18042cd83e495d7 0x45c08988d895db) (w 0x16d421c85e891b3 0x2bc62d385fa95df 0x1c32579cad90e51 0xd8c17a4add95ba)) (q (w 0x10645714af589b2 0x280a57bc7250856 0x2b2c1df8a0385b6 0x1dde57a877695f3) (w 0x2be438e893f094d 0x2bca57cc1170222 0xef257dc4e709ca 0x44438e84a70596))) (q (q (w 0xd8c26c4afd822e 0xfa457e84951596 0x2bec57c842115ee 0x23bc382872102c6) (w 0x163c1ce83c31316 0x45412180a3022e 0x23be56e87090222 0x23be47785af15c1)) (q (w 0x1c32570c26915b5 0x2b8438648ef91de 0x1c84565817495c3 0x2b7c16d85290996) (w 0x16ac08b8113079e 0x1fcc15b41758532 0x1ff44c5822f0e0a 0x1c3414c81750172)))) (q (q (q (w 0x45411f85cf1332 0x1c240888725021e 0x1cc42c285b315ba 0x5d657088ef0b6a) (w 0x1fca2e7c22f04b5 0x72c29248ef8b8e 0x4541214adf8682 0x2b8656e87090222)) (q (w 0x10b42f04af98146 0x2c062cd83be95ff 0x123245ac0a31169 0x16ec2c74b0386b6) (w 0x2c1608b8115073e 0x1c82583c3230819 0x31c0844b0991b2 0xefc54487c29617))) (q (q (w 0x1c342cd81cb052e 0x3cc2f085e501be 0x43c57080a301ee 0x1cb420f86130e4a) (w 0xa343e04a8982ea 0x34434183cd0d0e 0x2b8411f84770512 0x45454487190872)) (q (w 0x68c0d0819d0222 0x2c3656e870902ea 0x11e4068828d1049 0x1a1434386bd160e) (w 0x6840ce82890d06 0x67621c81750346 0xddc1a38585107d 0x2c140ce823e8343))))) (q (q (q (q (w 0x1c24088811515c2 0x23520cecb0d15ba 0x2a2438c41a38b5e 0x8bc47b419d833a) (w 0x67453087308d0f 0x2b8a0bac1750e5a 0xd742aa419d8e4a 0x2b922aac5790b02)) (q (w 0x153c26b45798516 0x14740d9819d05da 0x236439085e50a3e 0x16fc2e185c10e62) (w 0x1c9408785910b32 0x1fd439481750e2a 0x209621685e1085a 0xe941df82cb0951))) (q (q (w 0x45c0888ae10146 0x179427c81750e2a 0x12a621688250e3a 0x209628b838f0b01) (w 0x1c1425384e50e39 0x10b44e282cb1316 0x45c0888ae10146 0x12a625481750e2a)) (q (w 0xcf422c845f0339 0x14a42f087f10bee 0x16a408b81130996 0x1cc42df81750e2a) (w 0x1ca4254872111b2 0xe941f38936833b 0x1fd427c89988953 0x1cb40ce842d0bca)))) (q (q (q (w 0xb04134870c833b 0x17de4c587050432 0x2bdc4e28381105d 0x1c5456582db05da) (w 0x23bc2fc482f82ea 0x14a439882990572 0x20bc39084cb11b2 0x43c08985b104d2)) (q (w 0x5d438a81170e4a 0x2b84051898b0e0a 0x6742fb872915b2 0x10843f6419d8e1a) (w 0x5d438a8ae10146 0x1c641f3819d0e32 0x6760ba8715033a 0xa436145f78c22))) (q (q (w 0x97c0cc81930462 0x2b2c0b182f307ae 0x5d438a85ad04d2 0x1a9c505482f8e1a) (w 0x1a9e0ba8005086a 0x17a4239852910b9 0x28c427c85d10d4e 0x2bec417871d1332)) (q (w 0x86438c8111047e 0x163c0ba871507ce 0x45c08a872d0b6a 0x2b74384898b0e0a) (w 0x1744567482f8e62 0x28c44bb84a70d4e 0xc0242ec1170222 0x11cc35388d58652)))))) (q (q (q (q (q (w 0x174c27c857b06de 0x101457446a78b6a 0x1c7427486a7080e 0x132c1a7852910ba) (w 0x163c4178721099a 0x44c39685b50432 0x45411f8117000a 0x1c141f387190222)) (q (w 0x1c5456e87091316 0x182c2fb873102ea 0x9a415b4005833a 0x1c1414f870d0bef) (w 0x42c427482f9316 0x15a437485d111df 0x20bc1c081ef042e 0x262c382823f0e5a))) (q (q (w 0x2b743848111022a 0x67430387290e32 0x1c1648889c48dd3 0xe043748617085a) (w 0xf9c38c80050e52 0x44408a82430146 0x2b7438481750e2a 0x126457e4005833a)) (q (w 0x5d438a83a5000a 0xeec1768af6905f 0x14417871d1596 0x20be0ba8715074a) (w 0x1a9c36184030065 0xb6c29488c714be 0x20bc39084cd0996 0x2b84051858f074a)))) (q (q (q (w 0x45408986150e32 0x16c4002819d022e 0x1a9e2da81750e2a 0x185c361c4210775) (w 0x179c002872d0d4e 0x28c0ba8715074a 0x28c403819d15c2 0x5d438a83a515c2)) (q (w 0x1440346a7800a 0x2be40ba8715074a 0x8fc42e84cc800b 0x13a4390871d0b1e) (w 0x44c234861709ce 0x1c2408b8111022a 0x16d42f3819d15ba 0x2bca088c0050e5a))) (q (q (w 0x2c22089c19d0c2a 0x14396811309ca 0x44438c86150e52 0x236456b4005833a) (w 0xacc3f98729045e 0x9a400286a70432 0x1c54392810f0b62 0x16386819d02ea)) (q (w 0x2922087c60d0339 0x182c37441118862 0x43c0028731033a 0x1656d80050e62) (w 0x2a12087c3411541 0x180c44441138c0e 0x45e308880a822b 0x297a0bac21d1379))))) (q (q (q (q (w 0x16c43fc419d8b62 0x1ba62d489668d4f 0x23d2384c5af1271 0x16b403c470d8c26) (w 0x1c562c8894280f3 0xd5a317c1b70c5d 0xc2c1cc4357887e 0x164c26f43998736)) (q (w 0xea44ff439b89b6 0x137e154870889b7 0xd5a384c32310dd 0x1244425435786e6) (w 0xa0c14289cc8e33 0x166c53f471d800a 0x10b42f085e512c2 0x645024721816a))) (q (q (w 0xefc01a8a328e4b 0x17844b085e50b36 0x3da394c42d016a 0x1cc62f2872d95be) (w 0x5da3fcc12f0485 0x8542c0480b82ae 0xce42f2482f8a32 0x212e1b782fe8673)) (q (w 0xf3a0f1c52903c5 0x217617083a10176 0xb62437c5ab13a5 0x222654380350962) (w 0x124446cc2e10991 0xbec1ce893e91eb 0x181c57849378796 0x1e7431949398b7e)))) (q (q (q (w 0x250e2d585a48c67 0xf324b0c5190bc9 0x1afc22149678176 0x13f425144438cfe) (w 0x14f2251c589059a 0x6dc099498b83b2 0x26661c186fe8267 0x25da4e9c47b0702)) (q (w 0x100c4e949ff89f6 0x138427988c293a7 0x6400d48c38b4e 0x281637e8015001e) (w 0x122252fcb03090d 0x96253fc38f084a 0x11ca542c29704d2 0x159a544c3ef07e6))) (q (q (w 0x2ad2550c1d103b2 0xa7c4644acf87ce 0x1aae1f986aa95af 0x2b662dd843d0bd1) (w 0x1421e843f0fed 0x1816302886e95b7 0x11da56ec59f077d 0x234256fc4790646)) (q (w 0x143b948d1800a 0x20ce00288328ee7 0x1a30cc0050c31 0x1430e4007800a) (w 0x18a600286288c3b 0x189230fc0050c3d 0x143374625800a 0x19c600286708cdf))))))))) (q (q (q (q (q (q (q (q (w 0x188a335c0050cd5 0x143334623800a 0x69600281a48ccf 0x26823bec0050ef9) (w 0x144ae49a1800a 0x1fde00287f692bb 0x27424e6c0051399 0x1424e49d1800a)) (q (w 0xc0e0028302893b 0x1dc2531c00514c5 0x145614771800a 0x14c429a87a6800b) (w 0x2b86312866e9587 0x12540b184e509b1 0x1e0c094873a95c7 0x2bce1c1870095e3))) (q (q (w 0x4c457bc6250cad 0x19ac32f815895f3 0x3c00a86e495f7 0xc2257ec7930032) (w 0x3141ef4b038c52 0xce21d6c3ad0b62 0x4a41214339866e 0x72e0e580f6960b)) (q (w 0x1022431c11b10c5 0x2be2583c66d0d6e 0x2be611f82410042 0x1582584c1c50579) (w 0x2c3629885e90692 0x16b40b282f309b9 0x10dc21986a8961f 0x2c4e15186009623)))) (q (q (q (w 0xa062cc85a10501 0x138258ac16309c1 0xa0c3fb4b1782a2 0x2c6e21c87bc9633) (w 0x177a58ec2970ed1 0x13622efc4f109ee 0x4a40bd4b1f89c6 0x2c8e05180d49643)) (q (w 0x2c9626c805109ad 0x11ea547c2f3151d 0x4844654b278216 0x13c40bd83011653) (w 0x2cb61c18b2b89ea 0x13c40f789850975 0x231c3484b2f89ea 0x1da44d683e7033a))) (q (q (w 0xc4417e82db05c2 0xb5c3c9831b062e 0x7bc59782cb165a 0xc5c10e8a050e86) (w 0x13b2348c3110636 0x5ec09084b7097e 0x1a4427a84f103de 0x12da348c7430f3a)) (q (w 0x231e27a84f109da 0x1da2596c5030fed 0x2cc62fc8b2f8b56 0x2cce27b84f3163a) (w 0x2cd6063816f04b5 0x1d5a59bc4f114d9 0x1da459cc12904ca 0x1a443a181ef02f6))))) (q (q (q (q (w 0x2cf60f7817a9677 0x4841244b3f8e86 0x8a459a82608493 0x2cfc1148248966b) (w 0x4a459e42498ed2 0x9243ab87430d22 0x181c2ef42499676 0x13cc59845df8f5e)) (q (w 0x16a44b9469189ee 0x18024b9c4f309ee 0x11e42188b2f965e 0x183457e83870216) (w 0xc5c10b8a050d22 0x8643d683110636 0x13dc2798b1d0492 0x28140f78aa68d23))) (q (q (w 0xc4418d8317042e 0x92410c87ad0a56 0x1692124c6910f62 0x13d427b83a50b62) (w 0x4a44308abe8d23 0x21860bc817b02a2 0x1d0a553c5a70bf1 0x5440b18b3182f2)) (q (w 0x13d427985af09b2 0x1e940f787691677 0x16bc3b44b3f8492 0x5440c08b309683) (w 0x2ca417e4b3183de 0x2202594c4ef02f6 0x1384440c26305b6 0x7bc5944b438b5e)))) (q (q (q (w 0x2cc427082db09e2 0x9243d285af09ea 0x21825a2c74309e6 0x138c319817b1672) (w 0x2c740f78743168a 0xc5c18d82490f4a 0x21863b48b3f0622 0x86450288bf0f59)) (q (w 0x138416d8861042e 0xc5c18d8b3f1662 0x16bc27a84f30622 0x92612487a50ed2) (w 0x1d0c27a84f11651 0x12dc56384b48637 0x13d427881ab10c3 0x2b1e24c84ee940b))) (q (q (w 0x169258ec3a10b1d 0x2ca627a84f7073a 0x2b3a598c4210911 0xe940194acf874a) (w 0x7042524b39883e 0x32c12c4b3f837a 0x88c1128832968b 0x16ac15588c8968f)) (q (w 0x28fe1458a3e9193 0x1b82548c0511521 0x4a44bb4b498ce2 0x17525a6c4fb1697) (w 0xb8417f4b4f8b6a 0x23425a9c38116a3 0xa5c5a24b55880a 0x2d5e21c8472968b)))))) (q (q (q (q (q (w 0x16dc3fb4b598702 0x2d7602582f696b7 0x25ea5afc60b1665 0xa5c15e497b84d2) (w 0x2d8e124876916c3 0x11ca5b2c031028d 0x282c3548b67880a 0x16bc48384d696d3)) (q (w 0x294a5b5c4f509e6 0x2941224a538872 0x2db616784a10c3e 0x17de14b82490bed) (w 0x5545b4871d16d9 0x2254166897702f6 0xb7c17283010252 0x1eb45af87b105fe))) (q (q (w 0x2da4502879c96d3 0x17dc3a1807b0eae 0x1e941888317072e 0x9242bd836f16d6) (w 0x1ebc3b484f109e6 0x1eb430a87930c22 0xc441328b348623 0xbfc17087870b62)) (q (w 0x2dac3d282970bee 0x13cc2bd836f0ed2 0x1eb412484f10362 0xc5e2fb87688623) (w 0x29414182851065 0x5dc121823f003a 0x1d0c0d58121028e 0x29458141ab8eae)))) (q (q (q (w 0x1a461108690872f 0x1e1c34881ab0975 0xbfc18082e10596 0x17a20d5c4f509e2) (w 0x16d4235840511a2 0x282429b85e88d23 0x142c36786d30c46 0xa0c14286910ba6)) (q (w 0xdc40646918b6a 0xe9431489c50776 0xc2404780a30f0e 0x224c06b80d914c6) (w 0x100c2358471080a 0xe0c37e86910fa6 0x1c9c0d5837906e2 0x1ec430887af0eae))) (q (q (w 0x1eb430a879316be 0x12fc27587690932 0x88c11f41ab862e 0x1bf638e89cd0d23) (w 0x282c01e86a105d5 0xddc06b82cd0872 0x42c3188a1505fe 0x266c31786fd0706)) (q (w 0x138c3ce812902f6 0x16d43ab81ab0f4a 0x2d7c3d886110f5e 0xc5c3a186150f26) (w 0x1e1a0d5c7ad0622 0x99459a8a530b62 0x1da425f81b1052e 0x6c63d68b5f0f62))))) (q (q (q (q (w 0x16bc12e8b29148d 0xa2c3b482650452 0x138c01c84390f7a 0x1d0c0d581b10f4a) (w 0x18443d78311062e 0x18543c98b5f0f62 0x14d42f441ab8f5a 0x6ac5b141b18876)) (q (w 0xc46011849c8357 0xc5e314869b05a1 0x1bf622883e70909 0x1bf238ec62f15c1) (w 0x10f41e547278842 0x203617087ad873e 0x1f4a502c6230d9d 0x3044534a47960e))) (q (q (w 0x24aa453c3a90462 0x11ea529c15705d2 0x2b861bc8301064e 0xde4166877908f5) (w 0x2ca63098b368ef3 0x8dc5638b3b04d9 0x1da2563c1ab0aae 0x2b1c59ac757137e)) (q (w 0x9243de828b056e 0x2b1e3c98b290f5e 0x2b1c59bc3ed160d 0x174c58685690e12) (w 0x2ca43d785b509f6 0x432563c1ab0f26 0x2d7e3378b3b8c9a 0x238c3de8b6384e2)))) (q (q (q (w 0x1e4c59487af0b6a 0x2b1c0fb81f303f2 0x4325b4c1ab0e86 0x2cd25b5c3090c9e) (w 0x2c345b583270e9a 0x13ec2e983ed03f2 0x1e4c59487af0b6a 0x1d0c5638b690356)) (q (w 0x23340b98976958f 0x2cd6295892502e7 0x1ebc27d8ac70f4a 0x1d0c0d587931652) (w 0x2d065a084e0958f 0x48425b831b05b6 0x1e940bc815102f6 0x155c27a84f109e6))) (q (q (w 0x2b1c3ce87430356 0x12fc4c288c68637 0x1d0c0d585570636 0xbfa18dcac70f3a) (w 0x5445a048c7869a 0xb2c25d812102ee 0x1e9417f830105b6 0x1e7427a84f109e6)) (q (w 0x2d0659b87d2930b 0x2da633386890519 0x231c5a08b6b84e2 0x230454d85610a02) (w 0x1ebc2da89850a56 0x7cc56387931652 0x6ac3a1831b03ee 0x1fbc5b185d4930b))))))) (q (q (q (q (q (q (w 0x7dc4c2855d0abe 0x16d418d81f903e6 0x6ac3c98b290f5e 0x14c42b3431b8e86) (w 0x2cac3ce49858692 0x2b1e0d584fb0ab2 0xec010823d0939 0x5e406b80d902f6)) (q (w 0x16d42f48ac70baa 0x12763a18b290f5e 0x1f4c138867916d1 0x140456387ef166e) (w 0x261459487af0a06 0x1d0c3c9831b093a 0xc8c5834b378356 0x2cdc2e9856907da))) (q (q (w 0x1ebc2da849d130a 0xc6c0d587931652 0x163c1e282fe8637 0x9dc2208b510d62) (w 0x1a9433f87f70d7e 0x7dc0f987d307da 0x1fbc27d85010abe 0x16d418d855b0bd2)) (q (w 0x1d0c3c98b290f5e 0x7dc0f98b6b0356 0x1ebc18d855b0fde 0x1d0c0d587931652) (w 0x156c2af85e9118e 0x1e4c59487af0b6a 0x175224ec31b0356 0x2ca43d785b516d6)))) (q (q (q (w 0x1ebc0fb81f30f7a 0x231e3a181ab1652 0xc9c4c2c3230601 0x174c46383ed160e) (w 0x16d418d849d161a 0x1e4c0d58b290f5e 0x13c427b89828637 0x27c425d449d8f5e)) (q (w 0xc0416d82cb09c2 0x14ac3d285ad05fe 0x13d427884f30ac2 0x26bc3f744f18356) (w 0x17a42ad8ac689eb 0x269a2adc5b50356 0xf923d2c1ab158e 0x16c406587af920e))) (q (q (w 0xe943d2855f0ed2 0x156c21884390f0e 0x26bc3de455b8356 0x179c2e586170492) (w 0x9260d5855708d2 0xa0c3ab84f11361 0xe940f981f70fee 0x10e423587870ad2)) (q (w 0x100c20284070492 0x156c2e98b0d0baa 0x6ac18d849d0b6a 0x183459942498e86) (w 0xc6e3c982490f62 0x174a24ec60d0bf9 0x2caa278c5b707da 0x5ec094879d0702))))) (q (q (q (q (w 0x1d0c18d89bf0eae 0x1ec22adc7690356 0x18a22efc2490bbe 0x25ca3c9c0bb017a) (w 0x2cba3c3c787053e 0x10c427984f7053e 0x13de13885d489e7 0x90405183e90775)) (q (w 0x100c18d84690ba2 0x17541a78b188f3b 0x16141ce879d0ac2 0x7cc1e683d10fa2) (w 0x101c20283c303ee 0x1d0c2ad85df08e6 0x5da3cec31b0356 0x187c296815b024e))) (q (q (w 0x199c33587f70cba 0x1dcc2e882830ac2 0x1e7405d80bd01a2 0x7cc2398405080e) (w 0x177c4df875703ee 0xc6c3a187690ab6 0x16e45ad479d8356 0xdd42af84710ba6)) (q (w 0x7cc18d879d06fa 0x1d0c2ad85df03ee 0xa0c3ab479d8356 0x1fdc2dc89bf0baa) (w 0x2b7c20283750abe 0x1da43ce847708f2 0x177c0fb81f30636 0x6ae0d587430ab6)))) (q (q (q (w 0xc6e2dc82830ba9 0x9243d881ab0f0d 0x6ac27987b08357 0x14cc33541ab8492) (w 0x13ce0dc87f68493 0x2e42adc1511509 0x159c0dd85608bbf 0x1d5e30b82bc8e87)) (q (w 0x35a3c3c2e30c3d 0xfa4403479d817a 0x6ae2fb81aa8f4b 0x14042e983230ac1) (w 0x6ae0d587688bef 0x1da61a4834d05f5 0xeea3d8c0cb115d 0x16c43d848c78146))) (q (q (w 0x25ce1c28aa08f63 0x227a4d7c61314d9 0x544267489f8166 0x2b1e21083c093e3) (w 0x1ef258cc02f01ed 0x1f043dc495392a6 0x2cae2c184ca9653 0xa22597c52b1182)) (q (w 0x11ea599c6230d06 0xdfa59bc40706f2 0x10cc184437f880e 0x75c0ed84ca9683) (w 0x49611081248997 0x3525adc1c10ad1 0xd242b34b63817a 0x115c3024b6d86a6)))))) (q (q (q (q (q (w 0x2dbe012817a8c0b 0x1e4c31482e9079d 0xfc61f8858e96e3 0x4525b9c34f0fcd) (w 0x9dc1134b758556 0x5ec0e8815a844f 0xfc0bb4b7782ee 0x24e21e7c0bd079e)) (q (w 0x16cc2f44939853e 0x16e42ea4b798bc6 0x2df63328b7696f7 0x4ce0bb813302f1) (w 0x18a25bfc0df0201 0x1eaa5c0c30905c6 0x2e0e12f85af0b56 0xa325c2c2dd0611))) (q (q (w 0x1f9c3de827103b6 0x2b5c2ce8aba970f 0x2e163c98b849713 0x2e2e08581750ddd) (w 0x164440281dd04c5 0x6ac30985e1057a 0x2e3630982c083bb 0x207a5c7c2750b1d)) (q (w 0x1372491cb2f1246 0x46c0d94b9182d6 0x97412f828f052a 0x840bd4b938356) (w 0x2e5e32e8b76972b 0x2e661a3834f0ac1 0xd3c5cdc5bb0611 0x5ea5cec5ef0bda)))) (q (q (q (w 0x1b40294b9f8376 0x16f413885ec80a7 0x5e40ec85649743 0x1254560456583e6) (w 0x1ac25d1c4e30a7e 0x16ac1314ba58d4a 0x7dc0f9866a974f 0x1a4614186909753)) (q (w 0xb84184866502b5 0x183454e4bab85ba 0x2eb61948568953b 0x12ec55cc02d1571) (w 0x25545d68308975f 0x2ec6194850e975b 0x2ece2d58299131d 0x96a5dac6130f31))) (q (q (w 0x2ed25dbc11d0236 0x8943144bb58c0e 0x2eee29f8aa69773 0x169c24a853f163d) (w 0x16ac14c85fa963f 0x2efe17182fc977b 0x2f063b189710ea1 0x12d25e1c5990969)) (q (w 0x2c7c3ac4bc589c6 0x2f1e3a9875d0eaa 0x2f125e4c51f028d 0x19843ac8bc5892a) (w 0xa72330c7530eaa 0x6ac0d9429d8356 0x1f560d587d48367 0x1baa41dc1ab1075))))) (q (q (q (q (w 0x6ac41a46eb8356 0x22160d58884906b 0x202246ec1ab11b9 0x6ac15148098356) (w 0x23b60d588ec8547 0x22ea007c1ab001d 0x6ac40248bb8356 0x25460d58950900b)) (q (w 0x6200ac1ab0029 0x6ac49740198356 0x281e0d58a06925f 0x2912509c1ab1425) (w 0x6ac4264a458356 0x29a60d58a68909b 0x1fca386c1ab0e19 0x6ac54a47f38356))) (q (q (w 0x1c960d58724952b 0x218a589c1ab1625 0xc8c17d41ab8356 0x1d7449c87548647) (w 0x15842b2853c90c7 0x2f2e00786e69273 0x1fba5e6c0c704b1 0xa1a5e7c1d903ae)) (q (w 0x25ac42442878c46 0x2f462c385d492d7 0x2f4e00780190db9 0x3c00c80150dc5) (w 0x25ee10c897a97ab 0x2f2a5ebc5290afd 0x2f6600c8bcb802a 0x2f6e09c8515096d)))) (q (q (q (w 0x1f545eec7f3056d 0x3c00c86c697bf 0xaec14787f297c3 0x18fc5644be38582) (w 0x2f9e2c3823e97cb 0x175a551c4e51545 0x3436e4be997ce 0x19436e4beb802e)) (q (w 0x3cc06f80dd0366 0x2a8a032cbeb01ee 0x2e43f14aa3827a 0x2fae03980828fc7) (w 0x80e101820f0365 0x1cda107c0df0365 0xa840d946058c0a 0x124456442a7854e))) (q (q (w 0x2f8e1348be297db 0x2fb25eec0df17b9 0x545f04bed8cba 0x2f4e00a8bd297c3) (w 0x3ca297c52f0acd 0x37c5ef4bdd97ba 0x1a25f7c0f317bf 0x3bc15b833f042e)) (q (w 0x1a65ef87d517de 0x25c25f7c9cf0ec5 0x184c5f14bf18232 0x2fd610587d497e7) (w 0x1b925fbc01d0c51 0x17aa5fcc0c1018e 0x233c5714bfb8a66 0x8fa571c5af1596)))))))) (q (q (q (q (q (q (q (w 0xe242444bfd837e 0x18544264bff8c1e 0xa9c42b81b2909b 0x13a42888bc290af) (w 0x18544bd4bc39486 0xa32600c7b312f7 0xaf2601c68f0446 0x2bd426e4c059426)) (q (w 0x301e46784d895eb 0x76c604c1c1050d 0x249e21889269817 0x1a243cc13910f1) (w 0x13621aac7bb06aa 0x214415247bb8a86 0x11545ff42a58366 0x265602a8994981b))) (q (q (w 0x236a607c60f1485 0x13a425b48db8a56 0x147c0d94c118a22 0x2c4630f8b109827) (w 0x2cb24cac20d1329 0x42c3814b2d8a02 0x10542128018982b 0x63c0c68088884b)) (q (w 0x10542128bca831f 0x2f2e294839a884b 0xbd260bc2e11045 0x7ac3004c198a96) (w 0x28142854c1b8212 0x1fcc15985ce940b 0x173e1c7848c8567 0x2f2a60ec0e101e1)))) (q (q (q (w 0x85c43e4bcb85b6 0x30860ff8804983f 0x168411787bb0365 0x308e2d782a704c6) (w 0x6f613881bd1665 0x22e2612c38305fd 0x2f4a613c0bd05d2 0x1caa614c45d08ca)) (q (w 0xaea608c1191822 0x20125fac2c117ea 0xd6424441df83be 0x12c17a4c2b86c2) (w 0xf3405c8922985b 0x44e089829c985f 0x16fc2fc83671299 0xaec45e87d4929b))) (q (q (w 0x42c06b48bd971a 0x30c608580d8971b 0x2ddc0bd865f1751 0x30d60f382589867) (w 0x1c4a61bc0dd0f7d 0x14643ea48199032 0x12d45e484b89873 0x30ee2a684d89793)) (q (w 0xaf2603cc0709b9 0x2fcc3c74c219842 0x2ede14b8bb6987b 0x30fe387826911f1) (w 0x30ea500ca011425 0x30ee2d381b30356 0x6ca28bc5170b01 0x39c2004c418a32))))) (q (q (q (q (w 0x1a1e34381b28803 0x310e43081c3096d 0x4225e5c1511795 0x138c52c4c45854e) (w 0x304e2e18c1294b3 0x178c28f82a70d0d 0x147421785dc8d0f 0x17742cc8860988f)) (q (w 0x178460985e48bbb 0x6cc29185e49827 0x312628f85e48a47 0x2ce2625c54b1121) (w 0x183456b4b3987ce 0x2096307882495af 0x265a608c11f1821 0x6ec18149978b5e))) (q (q (w 0xc0e2d58b128377 0xd52330c5cb0cc1 0xad4159435584d6 0xad638f8c3c8567) (w 0x28ca589c2e31755 0xefc259822d0012 0x92c2ce85e30b46 0x8b605a8251085a)) (q (w 0x2fd2390c7210e51 0x109c4a747298c26 0x17942e18c40929f 0x16741314bab8bc2) (w 0x7042b14c3d8b22 0xa9c48f88569883 0x31360b582c6923f 0x41229ecb490a79)))) (q (q (q (w 0x49c1214b4981c2 0x31463e180f6989f 0x14a4131828b0bdd 0x2e426e839b0b42) (w 0x16bc41f83cd05b6 0x14445364c538872 0x31c3664c558c1e 0x31662cc85e098af)) (q (w 0x90a0ddc2230375 0xea44074c5b844a 0x98c0b586c7015a 0xf32407ca5d0b5e) (w 0x17042f04c5d817a 0x105c2148be098bf 0x2b41d4880698c3 0x10c421c886298c7))) (q (q (w 0xf3e1e78c3290c7 0xf02632c42d0bc9 0xb5c4468c678062 0x31ae25783b898d3) (w 0x81615e82051009 0xaf2636c8ed0de1 0x31c65d58c6f840e 0x5a42ce84391685)) (q (w 0x20142f0870303c2 0x1f6462c8205057a 0x31ce05c80d483c3 0x78408e811b04c6) (w 0x42c21685af052e 0x1c3c1368c6c83c3 0x78606c810b03c2 0x31b608e811b04bd)))))) (q (q (q (q (q (w 0x31d63ac87130f3d 0x31de1228ba11865 0x2d644a4832705a1 0x30cc111824298f3) (w 0x178c63584dc9867 0x98c61e88290b46 0x227c368816b00da 0x31ae40885af092a)) (q (w 0x4a444a81250485 0x1d6437f8c6b0f3e 0x46c62641258b5e 0xee405985a304c6) (w 0x4944a482cb0782 0x2e4216881107d2 0x16bc08584690786 0x36414b86070c22))) (q (q (w 0x31e2092c0d503c2 0x49c09487930d36 0x204606a843918ee 0xee405985a3101d) (w 0xfa418082cb0782 0x10b41e184690702 0x4943088745052e 0x2d8c408412583c2)) (q (w 0x1d2c4f986070ede 0x172c0f081250e6e 0x76c3114125897e 0xa2443d8b790d06) (w 0x90c27c84ff1742 0x172c0948713048a 0x1a0e0f789a683c3 0x196c407c12716ed)))) (q (q (q (w 0x204632486470c3a 0x21ee02f80b301ed 0x1154626c0750211 0x4241ad808898ef) (w 0x20440864c7980ea 0x1d4439e84bf1023 0x20140b48c3c98f7 0x1a1a402c2bd0bc2)) (q (w 0x197461e815b039e 0x5e430e878f02a2 0x30cc0fc81270252 0x10b440286110f2a) (w 0x2ec14b80d918f6 0x1cf45b1871b0172 0x3540928751097e 0x201408d8c3c8d0f))) (q (q (w 0x107c05c82970bc2 0x15a2402c0d50c26 0x1a1a63dc1bf036e 0x77c1604687900a) (w 0x107c30981df8576 0x1a1c387826d0ec6 0x16bc3bb4125824a 0x2cc398468782c6)) (q (w 0xdec2b04777883e 0x178c0178b00900b 0x107c059872d01ee 0x125409f888c8bc7) (w 0xe6c3e5888098fb 0x1f042f4828b0a52 0x16bc21c8c530b0a 0x1c5417880149103))))) (q (q (q (q (w 0x148e2f085230b82 0xfd621e839f07e9 0x2b6418484fd1009 0x1fe4167880289fb) (w 0x14cc27e4715825e 0x89409686290ee2 0x1aa23b8c241048a 0xf343be839f0946)) (q (w 0x1fe621c83570947 0x21f2401c32f05b1 0x20161348be30566 0x9a45db81630b5e) (w 0x1b72629c1250b5e 0xa6c14880ad0a46 0x178c15e87310516 0x107c3ec876f0c26))) (q (q (w 0x1ca40c2818d0e1e 0x63627284e70e1e 0x148e3fc8a610edd 0x252414682cd1739) (w 0xbfc3b885331742 0xe0421c835709fa 0x2ec30e86890f26 0x30a22f1c0bd0e2a)) (q (w 0x169c3ec898f0852 0x148c2f1876f12de 0x1d9438a818d0ec6 0x63627384e50ed6) (w 0x16440568a970db9 0x17843bb87310a52 0x1c543c984fd18b2 0x148e3b5841f0eca)))) (q (q (q (w 0x1c3c60981ff0579 0x148c24a88790faa 0x1dbc309818d06ae 0x354387841f0fb2) (w 0x317c5e945238ed6 0x148c10c8c0d104a 0x148e0c68613083e 0x594394c90500a5)) (q (w 0xee436e84950b2a 0xb2c63182db0eca 0x25241f482ff0bc6 0x1d8c0c683c30702) (w 0x21ec3b7842d0172 0x42c3788a61085a 0x1dac291876301aa 0x319461c8c70831b))) (q (q (w 0x18442f1c42d0a47 0x364387818d0ee3 0x4960928c530e96 0x9020c6c22f04c5) (w 0x168455f47778446 0xb6c294828b09c2 0xf341e887eb0f82 0x2b437347f98b5e)) (q (w 0x225e0568896920b 0xd6c0f6820f020d 0x31242ee420f86ba 0x2e7616d82fc952f) (w 0x2f4e08d815f1755 0x281c00982031049 0x13741df854105ea 0x166c2e185c109b2))))))) (q (q (q (q (q (q (w 0x139c20f85910b32 0xd8c00a82f4981b 0x6ac16984dd09b2 0x166c2e185c1077e) (w 0x6ae27284950b22 0x16742d988f31685 0x23ce2d989db0b32 0xc020d5c41f0355)) (q (w 0x276e20f848906de 0x166c2e08a07077d 0x5400c82c29873 0xb5c1698c49863a) (w 0x6416383be98a7 0xc7400a800f140e 0x46c0b48baa940f 0xbfc1668b8098bf))) (q (q (w 0xd3c35a4b818602 0x1ad61e887eb0efa 0x2dda63fc2db06d9 0x2edc5f14c818252) (w 0x6aa641c5af04d2 0x26bc2f087310a3e 0xf0c6418763085a 0xefc1bd89108357)) (q (w 0x1df41ce839f0d52 0xd9c26b4c85879a 0x314c25789db06c2 0x201c16583e90e62) (w 0x31642cd85c1077e 0xf0c2168c650bc2 0x10b40ef49db8b5e 0x276c0efc70f04da)))) (q (q (q (w 0x6ae09280a30356 0x31542f08bd31819 0xf0c6418763085a 0x2e5e30e8b9693b7) (w 0x201c2188bff07d1 0x178461c859b11e6 0x10b462f81170fea 0x49405181ab0786)) (q (w 0x28c0d589db03be 0x166c3d241ab824a 0x32120efc42d0bc2 0xd5c5ac80d10806) (w 0x1e9621c80a31492 0x11a405183c303bd 0x8120d5c1250356 0x3dc0e587c3054e))) (q (q (w 0x12bc0b5872883bf 0xb1c5fc86f705b6 0x260c47582fd05b2 0x167c165833b005e) (w 0xfa440383c10b36 0x3dc21685af0e36 0x1d8c2168795112e 0x184c09280a30786)) (q (w 0x2442257c1ab0c22 0xfa41e0859f8702 0x1e9605387a48e53 0x2e439682a718d5) (w 0x1bfc4c183cd0396 0x201c50a859b073a 0x10e42f383c307d2 0x28c3d2872b085a))))) (q (q (q (q (w 0x296a0e5c6110c26 0xfa4524880701a2 0x72c3b580a30786 0x72e21c86110c26) (w 0x12ba3e1c69305a1 0x6ae0d581250396 0x2c020e5c32105f9 0x184c4d785e103be)) (q (w 0x1ca43a841df885a 0xf0c3ac842d03be 0x1d2c38581250146 0x76c3e044af8356) (w 0x1ad635a87eb079a 0x1c2c3f5c0a303bd 0x178462f88f28feb 0x1fd43a88863085a))) (q (q (w 0x6ac3a584af0c22 0x21ca0d5c125097e 0x12be21685c1074e 0xabe15788990fa9) (w 0x1dba3fac29b0409 0x1e64399880783be 0x4940d580a314c2 0x23ce2df8afe90c7)) (q (w 0xf0c39449118f32 0x1ed421684690146 0x298443181250356 0x18444b78c7090c7) (w 0x6ac5ba8733085a 0x6ac3b749db90c6 0xa7c08a41ab93b6 0x135a08ac8630356)))) (q (q (q (w 0x16442cc84e1030a 0x10f41cf83cc8357 0x159c282824890c7 0x1aa45d4837b0ad2) (w 0x17bc47383ca8493 0x28c49f45058f82 0x1d7c45a82448f83 0x19c44c048b58252)) (q (w 0x184438d85e291cf 0x260616c8ab4927f 0x232a398c0a30e61 0x168c12d48cb89f2) (w 0x16241e549db8b2a 0x2dd639985e294b7 0x1d723e0c7c10e99 0xe9c2d24bd38e42))) (q (q (w 0x303608e811f063a 0x273261cc58d0f71 0x17046294c5983a2 0x1e42521ca431786) (w 0x1d4439e878f1696 0x1d36165874c9697 0x2f0e2cd84f9077e 0x206405185e10bca)) (q (w 0x2eac14a8c7098bf 0x31ae383841f04da 0x28c5368bc30bc1 0x30125e1c41f1032) (w 0x178428c85c3054e 0x107c5e1871f14da 0x23d40f182fe8a33 0x1d4c27587550ef6)))))) (q (q (q (q (q (w 0x12ec5b283be83c7 0x2f0e18e852296cb 0x31c609582cf094d 0x2bf22a2c29f0a89) (w 0x290c214c4170852 0x80c2a481b29907 0x14442cc85c310f2 0x107c291420389d2)) (q (w 0x2edc2c88afe8a47 0xcc4c0454984d2 0x80c5214879883e 0x260653087988407) (w 0x290e3dc858911b1 0x22e2541c5291505 0x1cc440c4aeb95d6 0x28c40347318f3e))) (q (q (w 0x201e399841f1032 0x7725dbc51d14d9 0xa9c3f580d50172 0x147c395876b03bb) (w 0x107c2f0859d14da 0x1ccc0ee876e990b 0x2bfc536851f0b3a 0x2fcc3b541dd883e)) (q (w 0x47408d8c3e94db 0x321e5f9876e987f 0x17842cd891310f1 0xc741634879883e) (w 0x227c2cd8c47002a 0x107c6298ab518c6 0xb3459f89c09227 0x4a438c893d12ee)))) (q (q (q (w 0x115424549c18922 0x1c8c2f14ab58712 0x14d44e04b3f822a 0x1ee447a858d073e) (w 0xbfc1bc867e988f 0xe7c29a865d18c7 0x1f1c3dc88f517ca 0xf0c3a488a305c2)) (q (w 0x13e46324c898922 0x2cfc644812912ee 0x2ee44e04b3f846e 0xca4167843d0612) (w 0x2d2c38c8a53188e 0x1e6408a83450f22 0x2cfc39e8c5f0852 0x8dc53085570b96))) (q (q (w 0x10a438f85e28853 0x4041ff81088853 0x1c8438585e29383 0x144463244298852) (w 0x8240d944298852 0x14940e289928413 0x7163f887d9067a 0x23043a087210229)) (q (w 0x1d243a285e10b66 0x10b41e181c51146 0x178e3e08818838b 0x1e8c27c859b17a6) (w 0x10b43ec85e50bc2 0x23043cd47c1838a 0x4943bf85e318ea 0x149419c83bf0146))))) (q (q (q (q (w 0x17b42f4828b1612 0x166c2f284f90872 0x71439085e10b66 0x49621684290f82) (w 0x264c0f78a830ac5 0x1fc43ec84f918c2 0x1c1c3a287490226 0x246c5258702838b)) (q (w 0x147c3ea82050f6a 0x10b439985e509f2 0x49421481c511e6 0x230413c828c838b) (w 0x16146174525903e 0x16143dc47c19182 0x8144cc47f19182 0x17842d985ed0516))) (q (q (w 0x1cac23b84790806 0x292421481c50872 0x2afa479c1c50872 0x1fd4609491b82d6) (w 0x1cac08586ff085a 0x15a42bc85ec8feb 0x17942f084f90b66 0x10e41c08b590806)) (q (w 0x255434785249333 0x10a44cc87f49497 0x49647981c5024a 0x17720e2ca170e15) (w 0x12fc49284f909da 0x1fd609289108bbb 0x14ac2ee85790bd5 0x147c2d981150f22)))) (q (q (q (w 0x4943ca85e50bc2 0x178c3c787f50852 0x2bfc27c87510b36 0x1cf42168c650e42) (w 0xf8c3454125824a 0xba40eb852502b2 0x14ac41188cd103e 0x17fc438898287c7)) (q (w 0x177605a80f70e5a 0x10b41f18741022a 0x18443a488a30e8a 0x11a409283c30c0e) (w 0x27dc4be43e38e7e 0x179630881248bc7 0x181c3d1472d88d2 0x208e16789488feb))) (q (q (w 0x1eaa438c2e70fad 0x1dbc4df811516a6 0x49430385cb060e 0x271c25548cd88d2) (w 0x298c167812b1376 0x6860d0847891e7 0x4543d38ac310e1 0x68408586ff12b2)) (q (w 0x1c6419489768343 0x4543ac87a70252 0x2b7c08586ff12b2 0x2112438c72d07c6) (w 0x25dc263858f0376 0x1d643d381290922 0x76c3b589bf022a 0x16ec40e8ad9107e)))))))))) (q (q (q (q (q (w 0x68443888f3073e 0x1cb446683e30b96 0x6ee21685dc8343 0x6842e5897d16b1) (w 0x188c35b45dd919a 0x10340f981f70b7a 0x14c423985670bd2 0xf8c2e585dd06ea)) (q (w 0x782206c1a1119a 0x4543bf842d0f4a 0x23340d081bb15b2 0xc020f0c3e30e5a) (w 0x10341be8473064e 0x292a0d0c1a103c2 0x2cbc56c898902aa 0x1e8c08a879b0a56))) (q (q (w 0x1e7c303842d0376 0x4941f1872d0342 0x1b458541a188d2 0x1c0c43d86cd03c3) (w 0x178c3b7896f11de 0x6ec44b875d0252 0x10c42e58607085a 0x1cb421984370872)) (q (w 0x68421c830707c6 0x1fd423481250b96 0x11a409281a10872 0x6ee05187128343) (w 0x2cbc40f81d70a49 0x17a40ed853887c7 0x12f424a84ec881b 0xb2c27c81210976)))) (q (q (q (w 0x7e4180856902f6 0xe7453382fc8bbb 0x1daa2f1c7b905c2 0x178c3d38115137e) (w 0x172c1838439085a 0x49430883c307d2 0x2d408a45e388d2 0x227c05a8a7a8d6f)) (q (w 0xb2c1dc86b709da 0x11cc20183010e52 0xfa409283810c22 0x1ca235bc4690786) (w 0x219421683c91646 0xf0c0d085e30d6e 0x2f941e841a188d2 0x178e3dc82e10b12))) (q (q (w 0xe7c32f81b10d51 0x16163dc85e30b0a 0x2a7a251c2dd0945 0x76451d45e38c22) (w 0x1ade47a88f10cfe 0x1ca62b0832b12f9 0x1cb605380a50c51 0x2dd2394c72908f5)) (q (w 0x2d41aa47a5860e 0x13221aac7330eba 0x1dba3fac589078a 0x21c656f81710b0a) (w 0x5c42e585850f49 0x16165308adf0342 0x225c5ee80b30da1 0x1cac13486f3052e))))) (q (q (w 0x100c0d088710b0a 0x19fa2c2ca6108ee 0xf8c295868915b2 0x1c0c134886887c7) (w 0xf8c3b786f392de 0x2b7c2c28375070e 0xdd653081a108f2 0x2eac14a885302b9)) (q (w 0x68413487230c22 0x45423b84030ece 0x29243d343e386ea 0xdd608a837507c6) (w 0xf8e21984370e51 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2535603286540910613948541442342918),(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(25,120960776290437),(28,1026920227353051177),(41,7305658333200229924999),(46,37782953708079925550268453),(50,990891985257791622),(52,6789176531180628115588),(60,571993285661066193087746924678),(135,138554573168781),(136,122603130593312),(137,1148557008569884834),(138,139103724535895),(139,16980517069),(146,1153060607861522519),(152,10773348923201055662084),(153,10773348927599169290244),(163,810742502202318980),(164,1026919682631073957),(165,1026915284316102788),(166,1026919682362613892),(167,1026919682631049348),(172,1324083581899038726),(173,1324114368627269638),(174,7010591510958125162646),(182,819750800968704134),(183,1035923583082487942),(185,4058770141607484596265),(186,17114734737),(198,9076653871010919268502),(199,8597119588787312271502),(206,972895730301067399),(208,139099495997527),(209,8781695141208258961583),(210,220455974060076),(213,9261337508720391168169),(216,572024229798355023),(217,102266259734690),(221,671095724884533289),(222,558480992504234021),(226,12349366324),(229,5436448838),(238,9445877019148233220222),(239,1139534413065109652),(240,999903583162998919),(241,5192893615155410335706488033173556),(245,131957436235919),(250,22542538678277),(257,633901773933556344464889684130),(258,9445872497404046229649),(260,8892168410377017901201),(263,517521505343009488080813179022),(275,1819488887564034066),(278,16980050101),(281,9408947487359112798355),(282,837769598330101906),(292,119688342123799251673104425),(300,855785096552431766),(304,1107989974220185750),(318,1108009767241474203),(319,563017031214342189),(320,124807321968794),(323,274751466596843564),(334,140200551743650),(337,1148522920622260386),(338,1148517422460141730),(339,105015642783906),(343,7674705823907699630222),(345,77682560532580239504883874),(346,9335079422628729749600),(353,887298196832829572),(354,896305396087570564),(355,950348591616016516),(356,124804368744580),(364,125358017388676),(378,117661570228358),(379,126457663250566),(385,77078245444448234050519202),(387,141295700902000),(388,224306412503116),(390,923326993851793540),(392,310776963134562310),(393,932334193106534532),(395,3689691126247949647876),(396,986377388634980484),(397,68726724976693),(398,119860593524899),(401,51132458647620),(406,6510207046),(412,140754468577477),(424,38387453479846891496267846),(426,139649319157812),(427,69826572378191),(442,9334863202562582700064),(443,572024229395554336),(447,563003284902903825),(459,27203708975707365268570116),(460,131956429430928),(461,1071984270166769830),(465,1751949738842415122),(470,999917878961954963),(471,1126021967399051411),(487,34155917931762562384601124),(494,999917878962077846),(497,307043285955899019061765996576),(504,441403896880578610),(506,572007736318550042),(512,9224371956933029675195),(518,906210496653181138927253831743),(529,77380587521269540660576461),(530,8302030241950336450612),(532,9445872508951200071767),(545,4649011904371877331020),(585,213861857525859),(587,15436906723),(590,1148548761964495038),(593,34155881069802362008420356),(596,139103322169492),(599,16980361435),(613,56631426015279),(621,125358822563987),(623,9445881510650212442287),(632,68726725271643),(633,27203708975711765798461486),(634,1153018270153941102),(635,563017030878879803),(638,123315119582654135857242190),(642,609136323133165828765366542398),(647,37480722248671019093557292),(651,77380587593332631719747760),(652,633901773564562913994035601449),(653,633898146676441616215547707565),(657,1153060609002840226),(658,11732701250161270833198),(659,1135039063399170220),(663,508963388110798895),(670,38085258954455229361668140),(674,140754603090127),(675,1148553161084747938),(676,1153060605110067363),(680,1080995317645164718),(681,1144046262788145326),(682,633902075796053850299794063534),(685,100616656568359),(690,508966136889860137),(700,17180385329),(719,13221372001),(742,108312969494662),(743,9445818456959310561485),(750,72543998542330374631268369),(751,100616655659031),(753,9335137998565172445353),(754,1139543211909644375),(763,563017031214809165),(766,1153061708313116862),(767,125355601207437),(770,1148557008301260840),(780,213856219611140),(781,122058542596243),(782,216055242866692),(783,218254266122244),(784,140749837820071),(785,213858904293420),(786,222652312633348),(787,3318039),(788,224851335888900),(789,7748447747163028619411),(790,968378385771675814),(791,68726255132717),(792,6510116881),(793,1026940575633997924),(794,3252501),(795,901258132033129809413424119852),(796,3350805),(797,3186967),(799,56631425687559),(800,572019281995628561),(801,3350807),(806,3318049),(807,3350817),(809,3219749),(810,3252517),(812,3350821),(813,3186983),(815,3252519),(816,76471790025011701868167220),(818,3350823),(819,216057927548972),(820,1787960941393371154),(821,217707194990636),(822,213861052039244),(823,222105241501740),(824,224854020571180),(828,34637837885481),(830,3350833),(831,216060075294796),(832,220458121805900),(833,97314363261025),(835,70126220951341721758015622),(839,3350847),(840,68723436593188),(842,3219781),(843,3252549),(844,3318085),(846,3187015),(848,3252551),(850,222657145061452),(851,7932928714643804070023),(852,217709342736460),(853,1801492083522560018),(854,218259904036963),(855,224307217989731),(856,222108194734179),(857,3187055),(858,38387527302855832113430532),(859,311994743623349231121865490508),(860,11207516196),(862,3318109),(864,3318111),(865,123709555359892),(867,756685010740740136),(868,1026900988382969956),(869,1134987379439861884),(870,1143994578694602878),(872,1080944183911415920),(875,963850593599782998),(878,100065357119620),(881,1035908187637710950),(882,1008886589873487968),(883,810728206269186100),(884,633902378470248625024578281678),(885,8523251547150365327510),(889,1144014922008477712),(894,123709823836368),(898,120960708673616),(900,68726255394893),(902,9335065912380543484049),(904,12819284140),(905,486444288650321940),(906,55528894136325),(908,463926291520200745),(910,309515537338333352333466976260),(912,17181941941),(914,981897982156251301),(915,15101255888),(916,307043285955899016312517148704),(918,224853684822022),(920,633901773527669423093072699433),(924,1031448572636463213),(929,62129789599789),(934,887268506998317097),(939,9372081028506978861232),(943,454900949786730537),(948,6375989316),(952,16980517026),(953,18135842856281025699545094),(954,8560329705973257527462),(955,32989308690452),(956,454917444944371744),(957,1035926876180766772),(958,1787980734951243780),(959,8855473082259450224692),(963,1787976885586771972),(969,224855966539780),(974,5838733319),(982,69825095983174),(983,9076798001593969721424),(984,123709958054071),(988,56631157776466),(989,74357830281905344559308966),(990,69827377741886),(991,95118830026900),(992,55617339782623201728381015),(993,1747451636101980164),(994,9408812373322977894598),(995,56631157776406),(996,131401304367238),(997,1071984270166614182),(998,1153061708313116883),(999,1013432525396541492),(1000,51682885394454),(1001,69827377725500),(1002,12819202210),(1003,60480052568134),(1004,17114833116),(1005,192970331111500),(1006,17114833121),(1007,140202833838296),(1008,1148519072331514006),(1009,1148519072331612183),(1010,7932955736791659724950),(1011,69827377872990),(1012,9076811512942943682583),(1013,1139534413065109525),(1014,120960776331412),(1015,69827377872958),(1016,572019281996005463),(1017,102266461036706),(1018,495452590235639891),(1019,3320765255823988736044),(1020,571983915489803958286568579094),(1021,12349513875),(1022,9408695262688423854230),(1023,77380144799411771899838671),(1024,140202833264782),(1025,125358352932996),(1026,1107986124989841570),(1027,633902076238726110190147903529),(1028,105015844151461),(1029,56627600588807),(1030,69825901322327),(1031,10847144911643017789445),(1032,252568784189427864720698900486),(1033,12282405033),(1034,14429905077),(1035,56631627382820),(1036,77380587498685011130130452),(1037,139104395657385),(1038,69825498669118),(1039,572019281996005438),(1040,16980590817),(1041,62129185759237),(1042,9335137996365679403184),(1043,7932928714643804045462),(1044,76775054650753708889129102),(1045,201766424133708),(1046,33854018585810625662386222),(1047,77380587593332631719485585),(1048,9445881522749001547998),(1049,31131979875570177766735876),(1050,76171182117838041390874820),(1051,115461875015701),(1052,9408947493956987895987),(1053,76171182117838041390874757),(1054,120960708673605),(1055,572010484829143110),(1056,16980336855),(1057,9224412492627606724791),(1058,454892702644117542),(1059,17114603704),(1060,69827377856604),(1061,1712198),(1062,1085491217603944610),(1063,62128917282848),(1064,1148555905367113890),(1065,1237024),(1066,62128917299217),(1067,8191178623127905386646),(1068,1144011620587798544),(1069,563017029805252677),(1070,6912925715),(1071,33853944789827131569438764),(1072,71335183677961894102401192),(1073,69825095983126),(1074,7584096326),(1075,14765482124),(1076,104465954054289),(1077,53332488224785),(1078,1044961022798503973),(1079,1153061709319749815),(1081,1126021967399051474),(1082,140202498285778),(1083,1062946280693858449),(1084,1153060608130425048),(1085,14765138053),(1086,12349530288),(1087,12752191537),(1088,70126220757660545743331415),(1089,1148553160883396798),(1090,1013422079700615318),(1091,1126004372998119578),(1092,8597155631330105794708),(1093,118761349873757),(1094,1044961022799282309),(1095,563017031214735452),(1096,1148555359906676919),(1097,3557031941),(1098,55528894308390),(1099,1802387),(1100,936845491127328910),(1101,68725651243059),(1102,8892267487367984693388),(1103,125908847100037),(1104,8117513256110117003314),(1105,9371909852130196578344),(1106,1126035161940942995),(1107,1499283),(1108,1148553160883421371),(1109,72543814246061062355009672),(1110,14765744276),(1111,1108009218291196054),(1112,4649007398023202455628),(1113,113260906021007),(1114,8117540225481078906921),(1115,62125158727697),(1116,495452589698629654),(1117,1153061704688746641),(1118,9445872500152422801570),(1119,7583875089),(1120,572024230469492830),(1121,631419243840446821342454792354),(1122,74357239914028594649227462),(1123,120960776290325),(1124,1153061709118447799),(1125,1031448570488528965),(1127,1144046262788087982),(1128,38387490413869084560539692),(1129,55617339674526364237086783),(1130,7315521613),(1131,572019281996062758),(1132,60480052543575),(1133,572024780225306694),(1134,140753663099042),(1135,1153045214162247888),(1136,9445818456959042117839),(1137,563017031214735420),(1138,9076870067985174544455),(1139,33854018585804027250196524),(1140,118760410349661),(1141,7583858705),(1142,140749837713553),(1143,62128917282833),(1146,60480052568151),(1147,137451705688242),(1148,1148519072331612326),(1149,101167217582213),(1150,14765482132),(1151,56631157776422),(1152,1080981565830127687),(1153,56630687973398),(1154,810729855536627764),(1155,1630288),(1156,9076870067985174544464),(1157,572025879736934494),(1158,9076870067985376133286),(1159,77380661366797577248817318),(1161,77380587539285588571783374),(1162,8892371100950437871782),(1163,8449626707038779580580),(1164,62129655119889),(1165,8523251547150365376647),(1166,60480052453414),(1167,8191178622027722571921),(1168,8523251547150365401238),(1169,55617339886213690410459230),(1170,572019282331623472),(1171,9408965512751395758175),(1172,120957353230469),(1173,56631627399206),(1174,9335043363041425858654),(1175,9408947495607328972962),(1176,8855473062466562695209),(1177,792725353370058887),(1178,69519433305869224876769318),(1179,8117233976859939176518),(1180,906210194089666827543739220009),(1181,9076870068535266418886),(1182,454896551270432809),(1183,139104395984992),(1184,4612194980714644938793),(1185,9408965501757622247602),(1186,101167217918085),(1187,563009333827960868),(1188,7584096324),(1189,563000534983155732),(1190,9445881522749001294014),(1191,77380587534781986662424744),(1192,102266460979345),(1193,828759096983265374),(1194,1837530776884428881),(1195,139104060407987),(1197,508967237811044429),(1198,387322213545590788),(1199,69823657410009289765077124),(1200,1153060609002799277),(1201,9445881516150925017278),(1202,14429888659),(1203,51682885648403),(1204,59930162364453),(1205,314474553411810015116620505138),(1206,4501460462632102674469),(1207,1564798),(1208,12282405028),(1209,62125561405457),(1210,999903580948406407),(1211,59380540940324),(1212,120960776290485),(1213,132506252140713),(1214,558497487125069900),(1215,558498586838024268),(1216,139103254331488),(1217,16980590828),(1218,6241755204),(1219,508963389318750249),(1220,76472675230037009968644176),(1221,13503584176538181550119),(1222,1144034165945630846),(1223,1148557009710989502),(1224,130299712094288),(1225,17181958320),(1226,95119098388615),(1227,8892375605650314944687),(1229,69827176046639),(1230,572019282331623504),(1231,572025879736918076),(1232,4612172457768168833068),(1233,9298240000217834774704),(1234,6493934038863087501448),(1235,62129789739056),(1236,13355589729),(1237,56631627014151),(1238,981902380337037398),(1239,16980476129),(1240,125359091237045),(1241,68725651243067),(1242,9408965508355497582782),(1243,69825296998447),(1244,1220640),(1245,55528558764037),(1246,17114734768),(1247,1499317),(1248,120409275154574),(1249,1153061154396143742),(1250,120960709066900),(1252,11207573545),(1253,53332622827552),(1254,4132331908230449299472),(1255,12282405012),(1256,234198726703366148),(1257,1080985416268259360),(1258,120960373522613),(1259,6778568709),(1260,120960709066933),(1261,950363987329343654),(1262,167681563672652),(1263,972895727079120967),(1264,69826370846779),(1265,2662705),(1266,9408965512754819219646),(1267,56631426277455),(1268,12027736550504988786694),(1269,1085481321462112396),(1270,1085494518219399313),(1271,59380540940356),(1272,91816603738182),(1273,141299458998384),(1274,140753663148177),(1276,11732701255109542625326),(1277,936845489248256133),(1278,1026939476390346884),(1279,563012082741321764),(1280,9445872508951535689890),(1281,1630405),(1282,33853944789819433645621292),(1283,8412706209390170570900),(1284,1824027674583752780),(1285,1783495277937418316),(1286,1148536114828992690),(1287,77078245480477032680317118),(1288,1080987069898653895),(1289,132503634845858),(1290,6510329873),(1292,9076798001593969074199),(1293,140753663099025),(1294,68726725247067),(1295,9076770979996205965510),(1296,1144046262788145329),(1297,120960037585041),(1298,1085481871150817420),(1299,792713258406576263),(1300,1144046262788169902),(1301,436893149622231072),(1302,53331616104480),(1303,12148162724),(1304,68726255534157),(1305,130307430326404),(1306,463924644199129120),(1307,2990405),(1308,56631426162767),(1310,131407076188294),(1311,828762947890700311),(1312,563012083211083824),(1313,60480052510807),(1314,1148550411634221218),(1315,38388006891177951170756668),(1316,62128917299232),(1318,122602056810576),(1319,74357424381469331744276614),(1320,62129319985231),(1321,463926292795170823),(1322,8892375604550803300525),(1323,62128917299292),(1324,1085497268072390820),(1325,54432134520902),(1326,824251100920053800),(1327,1153045214430691535),(1328,2089213),(1329,3468393257657849970692),(1330,9445881522745243009197),(1332,855786196131135633),(1333,123709823836308),(1334,9335133488914002886768),(1335,8191210153823593218183),(1336,131404458352765),(1337,1013431976714764369),(1338,9445881514501254799550),(1339,9445881516150522241214),(1340,8523368657784919343254),(1342,77078097838972647616594086),(1343,1153054010859307213),(1344,1153061708313141438),(1346,100616656699542),(1347,118761350340756),(1348,53332421533776),(1349,9076798002144061571207),(1350,8191327264457945694343),(1351,9076838537839242788999),(1352,9076770979996205637767),(1353,74357129229057803783684231),(1354,101166882324642),(1355,633901773380113489856956891304),(1356,1130525566757953671),(1357,572025879736934462),(1358,140202833838288),(1360,62127776063527),(1361,1040457421158785193),(1362,4990022473165680938140083596443780),(1363,9445881521099197178046),(1364,1085480221950484616),(1365,77380144848956864620781744),(1366,9408947463717465145494),(1367,1153045214564941905),(1368,7932955736241568268438),(1369,13503584177088541343783),(1370,1153054010859258063),(1371,77380661420849021799112919),(1372,98967322140813),(1373,1148518522240155798),(1374,5172623582532897940802930366758982),(1375,8523251547150365376678),(1376,9408911461862038323398),(1378,9408924972660920205478),(1379,123709555245204),(1380,10847149439983603220486),(1381,1040457421293019305),(1382,563017029805056045),(1383,139103322169540),(1384,8449626711987856973988),(1385,563000534513369133),(1386,140202833543351),(1387,140204511772897),(1388,69826371084375),(1389,38386900045993434027507756),(1390,124809335308436),(1391,53332622811168),(1392,6510190624),(1393,76775645023141753464930473),(1394,17181425713),(1395,59928753053766),(1396,3320801288470640820242),(1397,633902376145341804362129260566),(1398,631423777755100336306609701014),(1399,572025879535558743),(1400,8412679160296561352741),(1401,1134986279256858705),(1402,74357498236005668575559814),(1403,161079661477892),(1404,247606143699950350403966746630),(1405,2140029502325107515398),(1406,1008926177124515936),(1407,17181942010),(1408,138003474841748),(1409,3320765255821304053764),(1410,454892702778335252),(1411,432396697558696012),(1412,140753394712749),(1414,572024230469533775),(1415,8560329705974398263431),(1416,29319956398883712532529156),(1417,3320805788221507485735),(1418,74357719596934552016576681),(1419,9076870067985174806567),(1420,120959500714117),(1421,572025878663061566),(1422,549493036447842323),(1423,1148550411634647206),(1424,55528894365737),(1425,1220630),(1426,9076870068535266394247),(1427,53332488618001),(1428,572013783833829438),(1429,67627347927078),(1430,37783101318059662709833774),(1431,572019281996005414),(1432,140752589668560),(1433,558479892791279660),(1434,4685981960860659916841),(1435,68725986926624),(1436,139103322169477),(1437,222657547345936),(1438,11878604836),(1440,15052980065543490486348),(1441,4827785482278566801817606686490711),(1442,118209849516198),(1443,31131795439656287464644612),(1444,122060489080982),(1446,4612194981816908029993),(1447,69827377856572),(1448,6912925776),(1449,62129319977047),(1450,2576175538225075449395465706487852),(1451,572010485164728400),(1452,572019281593335895),(1453,508950742452011053),(1454,126457663250575),(1455,3542036096222341898256),(1456,17181368496),(1457,5838635015),(1458,4787215711312213245700121644335272),(1459,563003286044237904),(1460,34638508965932),(1461,34638710292524),(1462,62128782958640),(1463,37936372719621),(1464,15089900570890291265540),(1465,572025878461669447),(1467,1324114368291700742),(1468,9335115471763895337054),(1469,68726724984891),(1470,1842028325439307782),(1471,104466155225230),(1472,30528697751059807661604868),(1473,55617340012335922936791142),(1474,3320805788221507297284),(1475,1432214508881559613),(1476,77380661402823074726068374),(1477,9408924944064624099361),(1478,6509740049),(1479,441397847553171506),(1480,74357498236005667501957255),(1481,9076626847213796294806),(1482,26391030702085),(1483,3763320458413888028676),(1484,62129655373895),(1485,1837538475210555468),(1486,1630276),(1487,59926403948580),(1488,69825297096763),(1489,1148550411634647238),(1490,3763586205431351590988),(1491,9408695262138332397718),(1492,1783487578738401321),(1493,9445872508950931685538),(1494,123314603001751481291939888),(1495,71335072983970160288530573),(1496,37480722248671019093499948),(1497,140204712902839),(1498,141304223744096),(1499,1153060608197533901),(1501,9445881521099398504638),(1502,1153061709118423223),(1503,5839028231),(1504,123156308951092),(1505,77380587593326035321077964),(1506,1085497268072390852),(1507,54407786769205916978675764),(1508,626467786025566774630070681732),(1509,1044962114592628775),(1510,855785096552431751),(1511,69827377356839),(1512,68726724984883),(1514,1035947774888738918),(1515,9445818460806795624559),(1516,981897982156111924),(1517,8892375604550803234985),(1519,828756900778885275),(1520,981897982156013608),(1521,140749770662050),(1523,67623992074276),(1524,563000534983155748),(1525,792729751416569992),(1526,14462711280079942778886),(1527,123157450227808),(1528,12282405027),(1529,1139534413065167010),(1530,140749837770914),(1531,224859053506566),(1532,1008906931979452512),(1533,572024230469156911),(1534,490925348289396781),(1535,9335137992517187502287),(1536,9298172423682428731504),(1537,1842006885767995438),(1538,1153054008510202018),(1539,628947897750361596845895303334),(1540,490925898380771374),(1541,4095668111361614233652),(1542,1126035160598937763),(1543,9335178533710396661980),(1544,1139536611148849264),(1546,1143993478645817377),(1547,572019281996062807),(1548,9408915964910768808070),(1549,631424986976148929156377723030),(1550,120960977109132),(1551,101167352062097),(1552,9445872497404046287010),(1553,596757225156310956348273868950),(1554,6510133265),(1555,60480052453383),(1556,140202699489462),(1557,1153045214430617799),(1558,117661570228367),(1560,6509723665),(1561,34155917778617633589067782),(1562,8818399452329718177942),(1563,95118829977747),(1564,56631157776435),(1565,631419546256495266526410383522),(1566,1130507972356915350),(1567,17114144931),(1568,508967235126427693),(1569,71335183677961894102442152),(1570,8191178622027722571918),(1572,981897982156251268),(1573,9408965504507206820023),(1574,999912929481638033),(1575,238718270792957957),(1576,990900231460782224),(1577,125908712800453),(1578,139104396026081),(1579,9371770231199187894398),(1580,4132331908230315040784),(1581,29139474219027),(1582,51682885648391),(1584,1139532215585407016),(1585,1769967985910988870),(1586,17181941996),(1587,990910678431998085),(1588,8560320698775479451781),(1589,633901773564549381204720549928),(1590,1107986675685154966),(1591,140753663148207),(1592,55531914207237),(1593,1237012),(1595,1013423728363749521),(1596,7637807827212045525128),(1597,62127776047141),(1598,1044962122512277637),(1599,8781650092566124806215),(1600,10847144938032102449158),(1601,633901773564567417045451612256),(1602,9445872508401780269168),(1603,9372085523856577806462)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2741805,get4 s2741805 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2741805 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36405380a516e1 0x1fd455984cc8b0b 0x16142c483c50f4b 0x161633f83090db2) (w 0x10e42c2837916a1 0x2d4c1ba8433086e 0x1d641c083e28b0b 0x16fc30086030a52)) (q (w 0x1d742d582ab10de 0x10c42e585850e96 0x1ca21f1c3750872 0x180c29487a70702) (w 0xaac43785bf0c02 0xf8c3b387ab0b56 0x10c421c84370866 0xdd62e5811506ea))) (q (q (w 0x8b21f1c2db099d 0x30462b458584d6 0xdd42c281a08c07 0x1d9c295898886eb) (w 0xdbc13589f3022a 0x1f5404482b71842 0x10e44ca805500da 0x225c10b876f0dba)) (q (w 0x1bc42168a6110f6 0x42c0d085cb0e1e 0x307c37f458586ea 0x684134881b04d2) (w 0x1ca62c283750216 0x1f04381896f10d1 0x684530872904d2 0x1ca62c283750216)))) (q (q (q (w 0x10c421c8bb30de5 0x1bec1348c1e8de7 0x68408a86f30e52 0x204c2c283750216) (w 0x31920d0c1a10b0a 0xe245e143758c22 0x209415e81e90afe 0x107c2f082070b82)) (q (w 0x1844214841f1756 0x10a63078720840f 0x3154275870f040d 0xb8417e42078bca) (w 0x1c1c635884c89d7 0x284c0f145858c1e 0x17842e185190e16 0x17942c2860f083e))) (q (q (w 0x10a42f28c55040e 0x176c63441e38bca 0x13ac16584b51792 0x23643c7848f07d2) (w 0x2ed429583c3182e 0x1b92103c1a1024a 0x2dc0578bf914de 0x1d8c5f7829704ca)) (q (w 0x2ed43f88431040e 0x1e443ca81a1024a 0x2de0f184ed0342 0x1cfc5308c170e91) (w 0x264454b41258e8a 0x14ac218848906de 0x49430287490fe2 0x13b43a087450c26))))) (q (q (q (q (w 0x49605b841f03c6 0x1e8a103c7310eb1 0x1222214c75d100e 0x81c21487f10862) (w 0xb8453082ff06de 0x77c3b34207883e 0x1d543cd88190146 0x107c0f182070e46)) (q (w 0x2f220efc125016e 0x123c0ab830917ee 0xc841ab88d9099e 0x13ac42e82ff0596) (w 0x32142958ad905c2 0x2f520eeca6103ba 0x81e22a844b176e 0xdbc2ee82050df5))) (q (q (w 0x81c3d387230912 0x7743b3841f052e 0x2dc0f184ed03be 0x1c8405b8613024a) (w 0x1a6a05bc0b70c26 0x9418b41258f26 0x5e40bd837b02ae 0xb8442e84eb05fe)) (q (w 0x77e1d3887483bb 0x26020f1c0c704c5 0x6843ca878f182e 0x81e0d0893e840b) (w 0x1c3a214c733190d 0x81c05b85230a92 0x305c3b542078c22 0x1cca28ccc8717e6)))) (q (q (q (w 0x298428c872b182e 0xad43b24205840a 0x81c05b81a1040a 0x2f417483d0840b) (w 0xad61d08966840f 0x304420f8203181d 0x6844c042038aae 0x14662ef84ce85d3)) (q (w 0x320a101c6110405 0x184410c85e31556 0x240a291c4e90a22 0x1f043fa82e10a32) (w 0x1d8c13482e90a56 0xba60d085230f2a 0x10a61748a610851 0xbfa28cc72b14d9))) (q (q (w 0x197433f852386f6 0x160c2f581d702b2 0x309c56c88d9099e 0x10a428c852b06ae) (w 0xba4101817105c2 0x110a0acc0b7040a 0x1f1c481839f0a46 0xb8445c852d05c2)) (q (w 0x1c8c5f987668407 0x5640d08791016e 0xc448d86e4816f 0x2fbc114829704ca) (w 0x2bc11b87631782 0xa3c443415997de 0xba625183d0840b 0x56a214c115016d)))))) (q (q (q (q (q (w 0x5ac0f1415b83b2 0x10a40ac80b683c7 0x1c8421440b78342 0x154205bc0b70c26) (w 0x146c0d9415986c6 0x17142e3899709ae 0x14fc5228aa70b32 0xf6a0d0c2990c16)) (q (w 0x24ea214c3a507ce 0x185424444a38a82 0x112c20884848a33 0x148e194850a8a37) (w 0x152651c834914b5 0x23da2a8c2150365 0x20d22c2c5910b2e 0x104c24345c38b26))) (q (q (w 0x35c50c82fe8827 0x47408f85a48bb7 0x178602882628bbf 0x1c5a2f1c4491779) (w 0x112c25745e5816e 0x181627c89ae895f 0x188412d85911041 0xa9c15c8a01043e)) (q (w 0x25c411486130282 0x253c5f882650e1a 0xc7210fc61304ca 0x2b3c20f833914be) (w 0x1886309871707ce 0x184c379c3e710f1 0x1e0c3f588188e1b 0x107c386874f0e76)))) (q (q (q (w 0x7440bd470d8c26 0x1c32394c129112a 0x12bc05b821f0c42 0x10a41d68aa4843f) (w 0xf9c59c8913089a 0x1bd21d6c5b1074a 0x1e241b7838b0bba 0x1cec20f8bff0912)) (q (w 0x184c25783ad08aa 0x1c345db89ac8e1b 0x184c310821f075a 0x2fca10fc0b7095e) (w 0x87c05b84af0c42 0xeb64598c3c843f 0x12be1ac801505ed 0x17ba209c4470825))) (q (q (w 0xe52310c43b0a62 0x18042fd835d0ada 0x77e20c81de8adb 0x1c3606680c50585) (w 0x1cc628184fb15f1 0x2c7a3e0c2970fc9 0xee23f2cba300a2 0xc223f5cc53083a)) (q (w 0x26ac06b4807880a 0x206605a8a6a9027 0x206e16282c707b5 0x1772410c40313b1) (w 0xdf44ad4825870a 0x1fc621c87f086fb 0x21be08d811f09b9 0x116622f845917b1))))) (q (q (q (q (w 0x177a22fc0b70e9d 0x4c57a45df874a 0x1212438c11f0236 0x10841dc48758842) (w 0xe7c1f683ca90f3 0xc8e1938322910f 0x177a466c55f05fd 0x1f6c22045df8b7e)) (q (w 0x23c62e28c0c8fb7 0x23ce08f8119096d 0x12ea2efc5a90bbd 0x244608f81190a22) (w 0x2bb2489c34d0fed 0x4242d4836506d6 0x24ee1ac82f686d7 0x14ac54d8a3f1171))) (q (q (w 0x13242c181b0927f 0x18b24a7c53505be 0x12ea316c11b023a 0x138427785291322) (w 0xb2c39185af10e2 0x219418082db05c2 0x46c08c855704d2 0x256638b8381023e)) (q (w 0x23e437187f10e65 0x3408e8017157e 0x18b438b811b0026 0x1b7414b862d12b2) (w 0x18b6009800d002e 0x12ea382c0a30e09 0x15842a584f918a6 0xc5418788f08fe3)))) (q (q (q (w 0x46429487f0862b 0x177c2f247f1823e 0x23c62028a1c8bbf 0x237a4acc44f115d) (w 0x121a4adc3db1276 0x104424349678662 0x206621088189303 0x262608c811d145d)) (q (w 0x18941cf843d18b9 0x1af405380a50812 0x2b640eb8b129323 0x15640bc82fd0fde) (w 0x2b8c36383010abe 0xb2c28081ad0aae 0x13e408f81190976 0x2dc39787330dba))) (q (q (w 0x26660098017001a 0x13b41708269127d 0x23cc36e89990dc6 0x238c2ea871f09f2) (w 0x1ccc2da811b0aae 0x5c00680b70e5e 0x7cc5af48f38026 0x35411e817b116e)) (q (w 0x2624373862d01ae 0x1b1c00b800d0026 0x2afc13182690172 0x46c08e82970b5e) (w 0x1b9c4798283050a 0x3405b872f1312 0x4c36e8013002e 0x2666391800d002e))))))) (q (q (q (q (q (q (w 0x17dc56d81d71239 0x26be2958a9b1216 0x23cc14282831332 0x262437387330b6a) (w 0x5c00680b70e5e 0x157445c48f38026 0x2e45a681dd05fe 0x1b7461f8abb0d8e)) (q (w 0x1b9c08d811d05c2 0x4c05b872f1312 0x2626479800d002e 0x1fc24cccc2b05e9) (w 0x158427d871f062a 0x138429480b70e5e 0xf0c30684211332 0x1c6c4c487230b4e))) (q (q (w 0x47c47980130c5a 0x115c59843158236 0x23cc306831506de 0xc7218ac62d0e36) (w 0x256a3f8c41d0822 0x23ce306844f0b52 0x23cc17687f10fbd 0x113c21483a507ce)) (q (w 0x3418a86d70b52 0x18b438d8013002e 0x314c2c888728fbf 0x6c16d838b0852) (w 0xee416588eb05f6 0x10841d283e708a2 0xc5436b872706de 0x1c6c0098017001a)))) (q (q (q (w 0x16b448447f18c5a 0x13ec2b0852b0e46 0x47c08d87f10d92 0x1c6c3938a2906de) (w 0xc5436b87330c5a 0x6b40098017001a 0x1bca08fc7df0aae 0x1fc438f41ad8932)) (q (w 0x47c3978613035a 0xc5436b862d0e36 0x47e0098017001a 0x98a0d6c10f01ed) (w 0xc562d880cb052e 0x1b72316c0cb123d 0xb14379c3e50196 0x1fc608f87df858e))) (q (q (w 0xb1c162811107c9 0x14042e94111823e 0x1b8c2948b1491e7 0xb14164881f0bde) (w 0x16c436e4909823e 0x2e6434e82ea92b7 0x12ec16884f90d26 0xc9c6198121004a)) (q (w 0x1b9c088847301a2 0xf41f282610862 0xb1416182c90172 0x126408f83c3058e) (w 0xf92088c6dd0702 0x1c140658403149a 0x252436e811101aa 0xb1c162838110ca))))) (q (q (q (q (w 0x4464ad828b023e 0x98605183e70779 0x35405c845107c9 0x1b1c0888afd04c2) (w 0xb1c16282c309ca 0x47c18683190626 0x154a088c4bf12b6 0x79e26e84d703ce)) (q (w 0x79c088815f09dd 0xb1418985e712b6 0x9862ab82c9023e 0x5b40c28181056d) (w 0x179c4ad81e70516 0xb2408f82c50626 0x1b9a0c0c2610aae 0x4442774185902a))) (q (q (w 0xc4c2f3895b03ce 0x155c164811f058a 0x6060c081630223 0x44413480cb02b9) (w 0x60427085530516 0x179c164895b058a 0x1b742ab811f0626 0x6062da888e8223)) (q (w 0xb143f384310de5 0x14ac4ad811f058e 0x1b72130c1110dc6 0x984365869d843e) (w 0x47c4ad87de84c3 0x25540fb85668fbf 0x1a2434786c70cce 0x14ac0658525150a)))) (q (q (q (w 0x9e436e88c10b76 0x2cbc460815103ae 0x98457e87df0862 0x47c18683130632) (w 0x18ca088c1110dc6 0x147c4c142618e72 0x94c37584ef04f3 0x1b7448480cb052e)) (q (w 0x14a42d284d709c2 0x207c2f785b30dc6 0x10c43de86cb0bda 0xb1c16282c90aae) (w 0x1fc408f811112b6 0x118c366411192b6 0xb1c16286f30222 0x44436685a9023e))) (q (q (w 0x94e03080ee8223 0x1c4a292c0a311d1 0x4b45f345ef89f6 0x2752096c27f050a) (w 0x8a44a146f38806 0x51c29384ba8e73 0x1f7e0e189168a4f 0x10c414f8c730209)) (q (w 0x28c5ac84730d9a 0xee41de840301d6 0xb0c57e83e90702 0xc4c08889ad058e) (w 0x1fc608f8319061a 0x1b1c3068be30db9 0x1754090826091d3 0x2362130c24511c6)))))) (q (q (q (q (q (w 0xa5415b49098a56 0x16bc27082b30aa6 0x1b745f1826902c6 0xb1416485570dc6) (w 0x47c18988e90d8e 0x9fc1308283135e 0x28c47486cd0b6a 0xb0c1648421077e)) (q (w 0x26b405b86cb058e 0xc6418683130222 0x962130c7f1023e 0x54414586dd04ce) (w 0x240c2678a9b0172 0xb8429588c10fea 0x26b405b86cb0b6a 0xc6418683130222))) (q (q (w 0x1bcc4474295823e 0x1b8c55186c90de7 0xb1c16185b5052a 0x4444d680b70d96) (w 0x47c18c830d0626 0x1b2c16386f2852b 0xc4c08889ad016e 0x2a8c3648319061a)) (q (w 0x1b72379c11f0586 0x1b8c37985b30e72 0x1b3408f82c70592 0x80a379c6c7052a) (w 0xc4c08889ad0fc6 0x1b3408f8319061a 0x1b7411482670dba 0x98437382950de6)))) (q (q (q (w 0x80e3f884690d8e 0xaf403084810115 0x149c41287df0036 0x1b9c2f78633052e) (w 0xee41df80a3016a 0xb0c16485570842 0x26b405b86cb058e 0xc6418683130222)) (q (w 0x16c3f88171023e 0x44636e820302e2 0x80e1cf84f10795 0x9861c0843308e5) (w 0x99e06b831101b1 0x204c14ac0a50c39 0xf2e44d893c8623 0x149e1c583911319))) (q (q (w 0x1552251c2ed0945 0x15560d381c30392 0x319a2f7c8890779 0xd7c04146f3806a) (w 0x144c25a47398116 0x1b340568c368fc7 0x32436647f1932a 0x69c2a947f58186)) (q (w 0x2e4c11781b29113 0x23a605686cc9137 0x67248bc0b50eb9 0x1064366898d05de) (w 0xed61da80ad0856 0xbbc2d283fd1319 0x2a2c0ce84ad05a6 0x12b62d883a50772))))) (q (q (q (q (w 0x1444a1c96f1561 0x250a028c76f019a 0x51c0e181c71266 0x250e3b780cd0062) (w 0x1c0c4a182690d4d 0x1441f28431142a 0x1e643b780cd0b62 0xe9436684ad07ce)) (q (w 0x884018876f076a 0x484051875d0486 0x314a028c0b5015a 0x257c1f083f706c2) (w 0x1ed21dac5ad074a 0xd43fa44ad9492 0x250e02883a5077a 0x15ee2ab88590af5))) (q (q (w 0x26261b1836707b9 0x2656381838d0af5 0x266617d89df08e5 0x15ec4c484190e49) (w 0x26641b783810f6a 0x12cc1658a870c62 0xeec4a185ef0806 0x15ee02883a5077a)) (q (w 0xeec2bd84210f31 0x1dba2bdc051074a 0x2e741f285ef8b62 0x26524a1c3a50596) (w 0x116c392498986ce 0x25243da47259312 0xb2c31884b30e4a 0xb4c1f389430f32)))) (q (q (q (w 0x167405044b38af6 0x11ca072c3af01ca 0x1fdc3628379088a 0x5ec0e881b90ce2) (w 0x15ac63f43af82ee 0x1c0c17f80750aea 0x10c4085846f1386 0x11ec1bc88b08ad7)) (q (w 0x4222b5c3450ad6 0x1c0c23080750faa 0x1d2410c856b142a 0x10644c68345075e) (w 0x174c2ec85b70b72 0x13e40e485110f6e 0x100c1e181210e66 0x1e642598051138a))) (q (q (w 0x31e21d7c57b07ce 0x1f5410e898d0312 0x42c381841900d2 0xec06b40698e66) (w 0x1b843328ac90313 0x133426481d90a76 0x10c44f383e505b6 0x4fc09c806908ee)) (q (w 0x155c20183a502e2 0xa9c158855480d3 0x5443b78ab104be 0x1eac034874902ee) (w 0x2f142c985a1091e 0x48439983af096a 0x1e642598051138a 0x2714215857b07ce)))))))) (q (q (q (q (q (q (q (w 0x422034c4b300a2 0xf9403a8359055e 0x185c2e1898d11da 0x10c4216842b0832) (w 0xe0447784730e06 0x271420180690f6a 0x1441d287330966 0x1a62bd83e70f32)) (q (w 0x118403a896f0211 0x1c0c2158419131a 0x15ec1f387990216 0x14403484b1138a) (w 0x8c0478316855f 0x36440582fd01ae 0x13a41f2874905b6 0x11dc1bc87b50862))) (q (q (w 0xe94090847b109e 0x15ec1f387990932 0x1a425889c50806 0x1462f782af00a2) (w 0xe041d7c4310bb5 0x12b627187b5095a 0x17bc25680510f55 0x1e641d28069055e)) (q (w 0x1dba028c57b07ce 0x3a028c0510196 0x1a621584190e72 0xabe2158419001d) (w 0x12b65c680830e05 0xe9408583830bb5 0x12c44d287028963 0x16b417688c48963)))) (q (q (q (w 0x1fd421086f28967 0x1ce4381455587ce 0x10ac20c898d171a 0x10b43db456b8172) (w 0x5240e1856a8aeb 0xa42aa87990bfe 0x15ee1e180388ad7 0x1bcc1ec83d50961)) (q (w 0x15ec0a4856b0386 0x1d242ff80290062 0x532258c5550f32 0x1e64258856b8072) (w 0x12c63a483c30aaa 0x15aa2aac8170f55 0x15ae02887490786 0xa0c4e6810b10d5))) (q (q (w 0x2fa40bd872909f6 0x27142ba8403128e 0x15ec3ae8149036a 0x4842b580350062) (w 0x15ae02887490f46 0xf9c1d280310779 0x1b342268a8c8aeb 0x107420880af131a)) (q (w 0x15d40a683b9077a 0x15522bac3e7074a 0x484228873312be 0xd416583e70f46) (w 0x12c42b587990aea 0xe944fe44b180a2 0x86c0f3456b806a 0x5fc26e4187830e))))) (q (q (q (q (w 0x2e740c3808b0316 0x124438187ab0b5a 0x4842538631091e 0xcec19787990596) (w 0x15ac1f382d90616 0x1e8a0bfc0350f46 0xbcc47441878aaa 0x4840c385ad07c2)) (q (w 0xedc01a82cb074a 0x1fd402884b102fe 0x27fc3db4035806a 0x1a9c366417f8f6a) (w 0x1dbc11080ad04d2 0xc448b80a30486 0xe941de84b10242 0x10742e7418b806a))) (q (q (w 0x58c0658a8483cf 0x2b2417c847a894f 0xc444e2865d0806 0x8a43ae82430146) (w 0x124440982cf0442 0x2924202850c8623 0x1aa4369843108ea 0xb7c312861f07ca)) (q (w 0x133404682db05f2 0x2e4c0a886cd036a 0x204c188825f0d4e 0x9a42d88171074a) (w 0xb3c16689770922 0x1c0c3f8814e811b 0x2341aa810b046e 0x6ca046c7a30242)))) (q (q (q (w 0x2e4c153822f02ba 0x16c4399808d026e 0x1eac0c380cb04d2 0xf9c3cc8121094e) (w 0x14425880350316 0x58436640358ede 0x12543ba40518ff6 0x3e42568798811b)) (q (w 0x70c07b80ef0842 0x3ba0a4c0b90292 0x7b20a7c097013a 0x5a42a7870312a2) (w 0x1e644c681b3171a 0x10ac20c80df01f2 0x2e407b80ef0842 0x5220aec733054e))) (q (q (w 0xefa09bc143026e 0x185c2ca842118a2 0x85c0be82190566 0x9a41538be3056e) (w 0xb401481368293 0x57440587aa826f 0x1d241348bde82bb 0x73c335861f02ba)) (q (w 0xa1414181370366 0x3bc20180df17d2 0x29c301802d01ee 0x1ccc63980a3014a) (w 0x1e3405b87b70242 0x4de01a89bf0eba 0x9a410c896f056d 0x11a430b8bf482bb)))))) (q (q (q (q (q (w 0x5220bec2690e66 0x1e8a0a4c0f7038e 0x2e0c153813902fe 0x1b34110816104b2) (w 0x28c01880ad0486 0x5f43cc84210292 0x2dc3ae873302ba 0x52613481210f1a)) (q (w 0xd6c23b80851829 0x6cc03b81090862 0x10ac3cc898d01be 0x3dc1fd84030842) (w 0x51c014803101de 0x1de55c8733054e 0x224c3c98b4108ed 0x1c0c5c6810b06fe))) (q (q (w 0x25bc15e861713d6 0x10ac3cc898d068a 0x3dc1fd84030842 0x70c05b87b70f7e) (w 0x185445b87b4810b 0x30c43cc896f057a 0x149c233415d8e92 0x40404383ff06b6)) (q (w 0x1c0c4b7806d0212 0xc405686cd02ba 0x1dc0e180850146 0x4843ae81491572) (w 0x1ae412c40778f1a 0x1dc132812112de 0x14412c40858e92 0x21409a813b054e)))) (q (q (q (w 0x1ccc09b807704ca 0xb4201ac76f006a 0x116c62940518642 0x21620c83ba80ef) (w 0x4de0dc81b70489 0xfdc1ad833117b1 0x5761c985168293 0x257c06480c31035)) (q (w 0xe241c78bd882fb 0x29fc212848682ff 0x111c0bf418791c2 0x122a0c5c487091a) (w 0x13e410141b586de 0xdbc30f85770d52 0xbfc63885290a6a 0x1dec42e8a3111ea))) (q (q (w 0x1d4c52987550922 0x117c3ad87550e6a 0x13ec59a41c38786 0x1d4c0e187590567) (w 0x117c3ad87550e6a 0x100c55741c38786 0x77217cc8490ac2 0xbe43aa877b119a)) (q (w 0x1d643bf890b0862 0xf0c22f875b0eaa 0xc463bd82fe85f3 0x14a446c435586de) (w 0x16042bb8c43091e 0x100c3e7848886ff 0xdfc27c85131092 0x70c24c82f906aa))))) (q (q (q (q (w 0x117c3ad87550e6a 0x14a427a41c38786 0xf0c22f875b0afe 0xbe61aa81c30432) (w 0x117c3ad8a9b0ea9 0x9a43a5437f8786 0xdfc14582bb07ef 0x70e0e182f90eb2)) (q (w 0xbe62678151127d 0x21a40f786410ddd 0xfdc2f5828b056e 0x117c3ad85b50eaa) (w 0x18543bf87590786 0x13dc146437f8386 0x1dec0ee81f3119a 0xc2434787ef0932))) (q (q (w 0x17dc56c890b087e 0x117c3ad85b50eaa 0x1cd415987530786 0x18543ac877f06fe) (w 0xf0c22f875b0386 0xd945ae41c38eaa 0x23840f3842483bb 0x62e30a83e70316)) (q (w 0x13fc49281b712ed 0xdfe179819c836f 0x151a1fbc82b1271 0x16dc53143fb88c6) (w 0x119e1c0856087ff 0x2f6223ac0e1020d 0x7dc2b4448d81c2 0x16c4147818c894f)))) (q (q (q (w 0xa3e3f58bd8831b 0x2641ef83fd0b49 0x27c2d24099812e 0xeec1de83f9076a) (w 0x12542d683a50132 0xed62d684a28133 0xf7e62985131789 0x3921fcc41917b1)) (q (w 0xedc1d98c5308b6 0x2b41df40e5874a 0x13e42da85d30806 0xece33084b50eb6) (w 0x262119c2331875 0x6bc11a44a38016 0x13840ce85a50aa6 0x2a2c17983fd08b2))) (q (q (w 0xc3c2d683a51522 0x1b9c20c8032833b 0xe9438584a3033a 0x10ac1dc4033892a) (w 0xcc5ec8c53033b 0xbb450f4033874a 0xce2d683a50066 0x152c14f88a914d1)) (q (w 0x10ac2168bd90c2e 0x9b438288ed0832 0x2e41ea80cb01aa 0x1d642d683810e16) (w 0x2d921fec3e70ea2 0x24cc19984e11112 0x5e222cc495010e 0x11640f78a21162e))))))) (q (q (q (q (q (q (w 0x2b405986e700da 0x2f642018063077e 0x116c230846308e6 0xb2c1fe83e50862) (w 0x21944a486ef05b6 0x16b41d287350bba 0xf9c3a88381092a 0x154a22cc7590066)) (q (w 0x135c0af836708c6 0x12542d683d309ba 0x21943ac43d389ca 0xe942d683e505b6) (w 0xf9c3a883d30186 0xcc5878c7d0dce 0xce22c84e5092a 0xecc072c0c301c9))) (q (q (w 0xed42ab84bf0932 0xe942d682330eba 0x2f6c5878c7d0dce 0x1c2c24a803309c6) (w 0x26462983b287a7 0x155c25f849907a6 0x16b4119875d076a 0x2c3c63e86e7074a)) (q (w 0x125401984e317b6 0x39425140998e16 0x144c25c8bd901cb 0x12543858861028e) (w 0x26401984e3076a 0x394629400b8016 0x1c2c0058515096a 0xcc27183b5092a)))) (q (q (q (w 0x5dc43682fc8017 0x2f1c5d1815105b6 0x125425f84990eba 0xefa072c4e30aae) (w 0x51c20180318062 0x1d6c27c85151092 0x12643308bc50972 0x138c2ab8495097e)) (q (w 0x24540b5874a8467 0x8cc16b86e705e6 0x1cd4072800b074a 0x1d2a005c0330132) (w 0xb6c1ee870b0e1a 0xf92019c2cb05fa 0x1d4204cc0cb0b62 0x32c08240e5884e))) (q (q (w 0x2e8c3f282f48767 0x109e20a817e87a7 0x85c02f80570e71 0x32406183fd0626) (w 0xe641d283db07ca 0x52438583951422 0x10921fec5ad0662 0xff423e83a50966)) (q (w 0xac02d43fd8662 0x1ce427083bd1266 0x166c07580ed0356 0x41c53489510b32) (w 0x169c14f88a90ada 0x2d641ae835f0eba 0xe54508839907d2 0xff43a784210ea2))))) (q (q (q (q (w 0xcc40a484030e16 0x254404140eb8eb2 0xe6621380ea8357 0xdbc1c68b270ddd) (w 0x3ac1cc87510806 0xfe2075c33107f2 0xcc408586ef071a 0xe66201836f08f6)) (q (w 0x1d4423f847d030d 0x1f120c3c1490732 0x15e42b343998f9a 0xe643ae877f1536) (w 0x10545ec84af06ba 0xcc40a4836f08fe 0x3ac3aa81870eb2 0x1d2a1ccc42d0eb6))) (q (q (w 0x28441d283db0b62 0x61c19881490732 0xfe604c874a8733 0x11f450883fd874a) (w 0xcc40a481870732 0x1bbc02081aa830f 0x1d44385810b019e 0x20ec13484ec8357)) (q (w 0x223c377875314d2 0x16642d983130216 0x3b40d58891018e 0x424083809d01be) (w 0x11ec1ae835f053e 0x108420c875117b2 0x524201836f0e16 0x1d6c2ab81870662)))) (q (q (q (w 0x1d4204ec0eb085a 0x2e2c23d40eb8842 0x2743ac84270ea2 0x3aa04ec40306de) (w 0x1d3c04e875d16ae 0x276201836f030e 0x7e03f801f01b1 0x1fe22d846117b1)) (q (w 0x2802075c0c30dcd 0x44c4a640ed8c22 0xf92089c6070b52 0x19ba0a4c5a304ae) (w 0x10ec4be41878a66 0x95e27183b48357 0xbea198c40d0bd9 0x10ec1b885e9069e))) (q (q (w 0x10ec1b88472869f 0x174c60587e68733 0x16d43de87d304e2 0x122c04e8486876b) (w 0xfcc0498ae8881b 0x32414f89748127 0x105608586ef08c6 0x222212c2f314f1)) (q (w 0xe0c3ac86ef043a 0xb6c17f886506de 0x97a213c0450096 0x11662d88231018a) (w 0x1036227860d0819 0x2412227c21d0115 0x10ac03f447d8166 0x122e20e8bd888ff)))))) (q (q (q (q (q (w 0x1fb2075c0c901d5 0x10b43ad447f88fe 0xce16b80328947 0x1bbc015802f089d) (w 0x1d64165863105b2 0x128c3a985b5111e 0x1d44201809d0066 0xef41d283bb08fe)) (q (w 0x132c2f5402f874a 0xbe210802e8067 0xeea17dca7305f5 0xe9454383a5005e) (w 0x1a943468b86805f 0xf84213847c88ff 0xbc1d2874b0b62 0xcbc39343e18ea2))) (q (q (w 0x79a213c3e1159e 0xfb43ed41e78c2a 0x1d64485888f14a2 0x11a418f83c303ce) (w 0x1d4c21287550922 0xa3c213875b0b6a 0xc3c1d2830b07c2 0x11f2147c02f08fa)) (q (w 0xa3e017828f0192 0x2f64187c41910e5 0xf7454c82ef07c3 0xe9423e807f0192) (w 0x3072017c28f005e 0xb6c1fc428f8832 0x27aa212c3a505fe 0x37c50987d500c2)))) (q (q (q (w 0x1d41ec81030212 0x27ec512855087b3 0xbbc373842780be 0x40c1f280dd01be) (w 0x1c2c03a83d918e6 0x40a251c02f074a 0x18414744ad98e6 0x1b4039847d0366)) (q (w 0x38418785c9095a 0xe9438584a317b2 0x1bbc1c0875906de 0xf9c3a884250706) (w 0x37c534430f805e 0xe941eb83f8884b 0x1d424643f9805e 0x21a246c109020a))) (q (q (w 0x3bc07b80fb013a 0xa443ea895100c2 0x1bbc251c70b091a 0x1d4405183f9171a) (w 0x12b6187802f07ce 0x18c417f803d04cd 0x207435444b18706 0x18d424683710516)) (q (w 0x401e80a905fe 0xf641f044f5811e 0xb6c3ac83e50b22 0x13d413382fd1292) (w 0x34457084b10dde 0x1c2c18783f9095a 0xbc1f38751074a 0x18c21580f684cf))))) (q (q (q (q (w 0x99c179847d061f 0x40c06f895087b3 0xbdc02580450106 0xbc38583d707b2) (w 0x40e13380630616 0xff2133c47d1445 0x20f431841038206 0x364051847b0806)) (q (w 0x40c377810b0706 0x40e01783e70ea2 0xf5e16589b91389 0x99c1ecc06d010d) (w 0x100c10e806304cf 0x1fc2188a150dde 0xe043ac836f0206 0xf8601783e70ea2))) (q (q (w 0xf841da81170eb5 0xf9c3a883810eb2 0x40c03f8431005e 0xe4c10e826687c3) (w 0x11f4079426780c6 0x25421fcc06d01fa 0x30f44c143fd90ce 0x154499826d0c2e)) (q (w 0x3fc23e82b7057a 0xfe404180f501ee 0x21c199870b07fa 0x18c13383f907fa) (w 0x1fc1f084730806 0x10c41ea8a150dde 0xbc1f387510206 0x3da017c70b0bce)))) (q (q (q (w 0xf9c206407f88fa 0x1fa081c02f0eba 0x1d44017875d082a 0x3ac251407f8206) (w 0x118c03f806300be 0x40c3a8841508fa 0x42c377802f0eba 0x271203fc1030ea2)) (q (w 0xf5c17e426785ae 0x182c4b143d580fe 0xf5616d83d487af 0xe941ea885307c9) (w 0xbc3ae807f0b52 0x100c017875d08c6 0xf860ef8bd887ab 0x122a1fcc0c91525))) (q (q (w 0x7a42a9440d8822 0xa560538294882b 0x16ac300859d04b5 0x122e1a3854888fb) (w 0xa464a8829116fd 0xe6c270849509dd 0x157416d817902a2 0x128e0b8830105fa)) (q (w 0x37c13188b30201 0x2ebc1a144ad845e 0x21241018b068963 0x1a4c101866c89eb) (w 0x9425e805109f2 0x14227bc2cb0242 0x6fc2508523146e 0xd84507450d804a))))))))) (q (q (q (q (q (q (q (q (w 0xc14205451785ea 0x11b406b440b881e 0x18aa207c0bb056a 0x956114824b04aa) (w 0x5a40d181e904c5 0x31417a41a38b5e 0x1dd426c826306c6 0xea42d2827b0022)) (q (w 0x7a62d784950452 0x9f40f480af04a9 0x2be24a85af0752 0x6cc0a080ab049d) (w 0x2bc00b822902d2 0x12dc28a841483d3 0x16940d982470be6 0x26c0d1826304be))) (q (q (w 0x2bc00b8229012e 0x7a426c877506c6 0x93a04dc5af092a 0x3040d141e98282) (w 0x2bc04d81e90366 0x5204dc229002e 0x16941d38c530fc6 0xbd4027826304f6)) (q (w 0x29540d9822909aa 0x16bc4388495132e 0x5dc36340af8a82 0x5ac0a88121028a) (w 0x12e444682c2848f 0x954565824684ab 0x26c05784dd02d6 0x2be2d78871092a)))) (q (q (q (w 0x5ac162814504a9 0x26c24a84d909ae 0x1b42123c5af10e2 0x9540a2827b8222) (w 0x7a41d884b884fb 0x17cc15185a50282 0x13c0d18263119e 0x125413e816b0eea)) (q (w 0x16bc438809b0452 0x2be12380af048e 0x1b1c16286b91229 0x9f4090813d028a) (w 0x1254057809b04aa 0x21bc50184b88137 0x16bc24a809b0232 0x16bc1798b908137))) (q (q (w 0x1254057809b0347 0x2be08f872a8137 0xb44000802516ed 0x19fc336865d0d26) (w 0x7a62e388c2823f 0x25c20f1c5af03c5 0x2bc123c2a70282 0x8a40f1809b09c6)) (q (w 0x2bc123892084ab 0x9f6132809b09c6 0x9f404b894504f5 0x8a413289cf04aa) (w 0x2e2204bc09b09c6 0x26e20e83430902 0xf942fa85f10579 0x138404d83e9074a))))) (q (q (q (q (w 0x12ec55c816b0b5e 0x26e5658097092a 0x9562d285f304c5 0x12ec0a387df0135) (w 0x2b2c00a809718a6 0x25e13d80c7092a 0x6cc151822f03c5 0x13842a680970a42)) (q (w 0x540b584950b5e 0x12d204bc0af04f6 0x6cc290809b98a6 0x17e411784d10a9a) (w 0xa643068c3d04c6 0x5402784950b5e 0x9ec04b80af02d6 0x9ec04b82f307d2))) (q (q (w 0xcec19a84b0812f 0x67213ec33f0682 0x314c556819d8b46 0x25c00a816b0b5e) (w 0x29f2151c27b009e 0xcfe0b585af05e2 0xd06208841d17c1 0x30221d8c22f1011)) (q (w 0x22f220ac5d704e2 0x2acc3eb44818c26 0x16a44ac44b19256 0x149e24788e48a43) (w 0x2b9a2a0c34b05fd 0x15261918849064a 0x1ef42a8c1db0fcd 0x155606f81068aa7)))) (q (q (q (w 0x1512057c911015d 0x11443d845458c16 0x15ae2e285e28abb 0x30022b6c0cb0f81) (w 0x18445d54575843e 0x6862d581a08aef 0x5f21b5c46506d5 0xa5c1d9417d8b5a)) (q (w 0x7a62cc81e88767 0x83a2bcc0a518b5 0x5c4412420f86be 0x1724073820486bf) (w 0x816306848881cf 0xfd22bdc00f04f5 0x2e942c740db81b6 0xc2421e833087eb))) (q (q (w 0x175a2c0cb9b0dc2 0x96a2c9c5b707da 0x3d22cac265054e 0x237a2e1c7d500c2) (w 0x1d9a2e7c45112ce 0x113424245e38b62 0x2dc3c244858716 0x17ce1a68b728bdf)) (q (w 0x1f9a2fac32711e5 0x1d1a1a4c34b0692 0x76c26745f9816e 0x14417e45ff83ae) (w 0x11745a4462b85fe 0x190622589808c6b 0x1c0232ec54d10a1 0x1f1c35a46618216)))))) (q (q (q (q (q (w 0x171422e85fa8d1b 0x1ae609386288d4f 0x2ca21a6c34d12fd 0x1b16170843911a6) (w 0x2762368c229104d 0x10141da46f3885a 0x10e42a9470d8872 0x124446880328e4b)) (q (w 0x15544a889fa8e57 0x2f64246807501d6 0x10643778463053e 0x1fc085809d0856) (w 0x1fe017875d0e16 0x1d742d4870b0a8d 0x118c4278759005e 0xf5403f802f0eba))) (q (q (w 0x1b7c258885e80ff 0x249c2b3409d8d4a 0x11c3e440eb88e6 0x161408381051152) (w 0x10e43ae80df053e 0xe1c08584790862 0x2d8a023c74f0dde 0x255431486390152)) (q (w 0x13ec47889bb0ad2 0x15a409088ca8153 0x12541c0817b0602 0x10c415a80a90ea6) (w 0x171c14e85a70c02 0x6a422f875b0e16 0x2e5431440a98e9e 0x11c44aa879d01b2)))) (q (q (q (w 0x2cb41da82b50ad2 0x14cc298870d0872 0x1a0c29480a90eba 0x9bc02382170e6a) (w 0x7bc22f875b0e9e 0x2ec5ca89d0808f 0x1bbc5c68c31017a 0x11c3f989510e6a)) (q (w 0x11e0f7874f0e16 0x1b62054c5890f49 0x10cc21b838798c6 0x11ac04e85d2891b) (w 0x160c04ec31106f2 0x14ec0cd81d9099a 0x10dc21c82e1091a 0x1d6a188c7550866))) (q (q (w 0x10e41e1845f013a 0xb8425f8433086e 0x236204ec5830336 0x27422f875b0622) (w 0x279204ec4bf0786 0x14a42678151187a 0xaac48180b90862 0x1d74170874b0b56)) (q (w 0x27c461e419b8872 0x66c24688910a76 0x1d2c05c82ab013a 0x10c417087591206) (w 0x27621c875d086e 0x10cc04e83870151 0x2761708439086e 0x14ec06c84710769))))) (q (q (q (q (w 0x298c17e86df0046 0x122c1bc81d90d4a 0x16241cf82ff0992 0xb8404e87b911fe) (w 0x8e1e1845f0eb6 0x152429a847f148d 0xe7c1e1845f0eb6 0x2762c482e10992)) (q (w 0x1b6433f81cb05fd 0x2742a080a98a76 0x133426481d9073e 0x1d4204ec58905c2) (w 0x3943ec419b80fe 0x117c017875d00fe 0x27241cd40e58eb6 0x40c3a841cb85b6))) (q (q (w 0x103c5c0410380fe 0x129c2b282dd1342 0x23c41c088651046 0x40c3a780e509f6) (w 0xe1e1ff888e8623 0x18940bc866302b5 0xfbc10183cd007a 0x1c241a58387160e)) (q (w 0x13ec4dd8a410ad2 0x1d3c07282b50622 0xa64136415b8206 0xd2e30682bd1176) (w 0x2e8414343878e16 0x1bbc1c3875d133e 0x7bc0fc81f303ee 0x1d44072817102b6)))) (q (q (q (w 0x17d4180415b8622 0x212421f8b070e12 0x39427d84f10b6a 0xa1c1a5875c850f) (w 0x1c2c0f781f90dde 0x1d44081874f02e2 0x13d2143c15b0622 0x5e4277898b0396)) (q (w 0x14a42ab81710932 0x13ec2b487091482 0x2db438486a50dbe 0x56c27882870ad2) (w 0x13ec081874f0622 0x2902081c0e50eaa 0x2c0a0adc4fb02e6 0x294c170885d0406))) (q (q (w 0x16cc3068ab682e7 0xf5403f888f0ea2 0xb340b9874f0b52 0x4ac159875d13de) (w 0x14b429484fb12ee 0x39608180e502b6 0x160418287091701 0x1c24180412b8c52)) (q (w 0x2c1c4b5415b859a 0xe8406a843d0122 0xb3c0958793056a 0x16d417f830105c6) (w 0xcb2095c15b0b02 0xb541e0417385ba 0x82610a82088397 0x2d3a143c79d0c51))))))) (q (q (q (q (q (q (w 0x2bbc23f83310ab2 0x101c20284390b6a 0x11e41bb86a50dbe 0x101421c85b5097e) (w 0xed408a875b080e 0xace21c81150eb6 0xb3e2da84151091 0xb3c23885f305fd)) (q (w 0xacc21c87250f7a 0x1d5a159c1150eb6 0x11a41e18557008e 0x20b2188c115052e) (w 0x101420383110566 0x2bbc39287bd059e 0x4543ad84bf0872 0xd2417f42b38eba))) (q (q (w 0x1d6c1a5c5f30623 0x25ec3ac4387822a 0x20b41f5817e8743 0x1f4c27c832b0afa) (w 0x9bc1388b7b1426 0x1b84294868f051a 0x1c2c19885530fce 0xf363ac86150b6a)) (q (w 0xe9c3a982cb0465 0xdbc0bf812b0602 0x1d6c3a88759097e 0xf343de412b822a) (w 0x185409584890862 0x1d6c3a88759097e 0x18444e412b822a 0xe1c1d0812a82ff)))) (q (q (q (w 0x4ae3a884210ea2 0x58c2d7870b1009 0x9dc04886688467 0xf2435483f501aa) (w 0x2b642f585f7078a 0xb6c27085290fce 0x4543ad85b5097e 0x47a048c753092a)) (q (w 0x47e17e85490f5a 0x128c0128af70265 0x155c15a87e70a52 0x1d6c0bb84bf0206) (w 0x2cec32b4277822a 0x35c06a81f50266 0x2440a882770792 0x1d4c1af811f05c6))) (q (q (w 0xd5c11987350206 0x4543ad85af097e 0x1d74159812b0aae 0x244017874e8123) (w 0x2e8447340918eba 0xaf2081c3990fa6 0x1d6429f860b125e 0x2442d7870b01ca)) (q (w 0x68208fc2330e6a 0xdec27b412b89c6 0xbfc17e817706e6 0x2b0426c82db02a2) (w 0x125439a80910b5e 0x1d4c22f875b0eb2 0x686119874f023e 0xa8c0fac60d0ad5))))) (q (q (q (q (w 0x219400880090ea2 0x4ac3ac82db05ea 0x2292004c70b0122 0x223462986e70b8a) (w 0x5ac0bb81210972 0x152c004808d02a2 0x125439a85af0342 0x1d4c38580910256)) (q (w 0x9520d0c233023e 0x1b9c11883a90182 0x95604884950b5e 0x314c5ec819d03c5) (w 0x460088091012e 0x954008845d03c1 0xd7c37784d30a96 0x24409587590342))) (q (q (w 0x1cd408f87530e16 0x2b445ec40118466 0x43c39c409798a6 0x18342298b3083c3) (w 0xc044a4836f0ea2 0x25c0f084bb0596 0x7bc45285c510a2 0x5e4373805b0242)) (q (w 0x5440b4816b02ee 0x12542d7801109c2 0x117c3ac835f0dde 0x1d4c38580910256) (w 0x461198735023e 0x784201802701ed 0x13e408785b90ba6 0x7dc32884bb0c46)))) (q (q (q (w 0x4cc09081ef03e6 0x13840a8817702f2 0x1d6c3ac84950a96 0x25e3a982d7003a) (w 0xefc1f4859b15ad 0x9c04541338782 0x183448740278266 0x158c3a881510a52)) (q (w 0x9c0f7804702f2 0x9e27c833d0666 0x210c137839d079d 0x5dc0a881e91186) (w 0x125425f81210286 0x43c01383e0808f 0xb5c04b80470976 0x1bbc24a85af0022))) (q (q (w 0x1d3c22f875906be 0x1d4c38580910256 0x461198735023e 0x21941b0849d0ea1) (w 0x4416d84d10012 0x1d4c09587590342 0x263858091023e 0x460d988511085)) (q (w 0x3943ac818b0335 0x2439a800b0ea6 0x135430040098466 0xaac004400b87ca) (w 0x10a43a740098122 0x2af2013c2db0ef6 0x28c56340478b56 0x11cc19285d28117)))))) (q (q (q (q (q (w 0x18446024091880e 0x39603f874e812f 0x3940048b530ea9 0x1fc011874e81cb) (w 0x8e004875501ca 0x1fe011897b0ea1 0x115c2a2840d0911 0x1d4400483550c2a)) (q (w 0x143459e40e58046 0x122420185d3057a 0x2743dc410f8b6a 0x13ac17f810f0862) (w 0x1d741aa855705c2 0x1d6c3aa829701ca 0x185403f8735043e 0x1fe00480230ea2))) (q (q (w 0x284c0bc81510319 0x32c39a82bd03de 0x1854385829712f6 0x8c03f874f0ea2) (w 0x1d3c1f381b480ff 0x98c05c890305fe 0x1324267858902a2 0x2ef401385290b3a)) (q (w 0x1d542d582990bfa 0x9e01187510012 0x133c05c855b09d9 0x1d3c3bd88b90386) (w 0x1d5403f802f0efe 0x2601187510012 0x1d7422b860d004d 0x2601187510012)))) (q (q (q (w 0xf4a011c503094d 0x243a540278a8a 0xbe21a8b2c8013 0x122203fc3c70b1d) (w 0x185404ec38908a6 0x3be21280ee81cb 0x216a087cb0115fd 0x26fc3b6411f864e)) (q (w 0x50e1ae88388267 0x62e2d385c50bf5 0x1b220c6c60f0845 0x22b20cdc8a7018e) (w 0x66c3b241a18832 0x6d606f819b8202 0x10c36488a70ec9 0x6cc4a8808903da))) (q (q (w 0x17c1b3835b036a 0x18c0d0863300ea 0x6d638f80610faa 0x104026820f0111) (w 0x4244a880dd0d92 0x1f540da8555020e 0x1c7c0d0863300ea 0x10602f806300c2)) (q (w 0x1b2403680e90335 0x1f5402f8041015a 0xa42020c0610e3e 0x47c3fb419b8102) (w 0x8443ea8554836b 0x236c46041c392a2 0x2cc056827a83c3 0x83e14189b283d3))))) (q (q (q (q (w 0xf2a119c421090d 0x1d341e042558806 0x1eca131c4030ba2 0x118404c4277816e) (w 0x4141b481008547 0xcf613280088567 0x9ea1aac2251639 0x237a062c0cd018a)) (q (w 0x161425640cd8c2a 0xd8640a800886b7 0x20ca1b3c9bf0011 0xc6c3fb436996de) (w 0x59c03781ec870f 0x59e0df824480df 0x284a1d0c285169e 0x2dc3c043c591fa))) (q (q (w 0xf362038b54878f 0xe5a1e7cb690f79 0x29457c4397814e 0xd741ca43d58482) (w 0x62e224818a86bb 0xe5643d88970221 0xa1e05380a5050d 0x251c38980a304c5)) (q (w 0xcd41ae42638252 0x95612a88b4866b 0xc241f0c28701b1 0x11e456f840506e2) (w 0xa6453243ff88ee 0xe601c8008881b 0x2e5a207c2971799 0xabc0e544158312)))) (q (q (q (w 0x118c0be41cb801e 0xe1e13f83868847 0x212212c54b14e9 0x25fc23c4085874e) (w 0x1cc1568106874f 0x41c12982a4820f 0x15ea055c0ab01ba 0x1f6a06ec019002a)) (q (w 0x10cc5b341078b76 0xa962988b2c84a7 0x106e20d842f01b9 0x1752217c66d0f85) (w 0x1e0a224c28517fa 0xe245f0445388a2 0x117e0318be088bb 0x100223ccc250dd9))) (q (q (w 0x2f82200c3ab08b6 0x79e32081e7156a 0x186a243cc530771 0x123614f84630186) (w 0x100c05982d51389 0x1b1c215887a893b 0x129e50a86ec8947 0x1ac036801f0dd9)) (q (w 0x743638a5d0212 0x1e4c14380d2803f 0x10dc18488a7003e 0xfb4236846b0532) (w 0x1d1c4df8009080e 0x7e39b84311766 0x2f84025849d0d8d 0x77c04c836b0212)))))))) (q (q (q (q (q (q (w 0xe9414c80cb091a 0x10c400f873b00d7 0x66c1fe401f8e6e 0x1c1c1ca8993018e) (w 0x119422f419b8e6e 0x1b40848291010e 0xa643838395018e 0x24340a6428783be)) (q (w 0x7344998741008a 0xccc0d98b530106 0x37c5f0806f00c6 0x40414884650be2) (w 0x21ec063806d0212 0xa642d58707072a 0x66c14381df137e 0x1cdc20181750e8a))) (q (q (w 0x1aa00fc01f094e 0x1cdc00f873b08c6 0x1bb403684a2803f 0x18d43a28be111de) (w 0x151c246810906d6 0x16ac38384630196 0x1ae00f87370532 0x22037ca610e8d)) (q (w 0x24cc1ca419b928a 0x313222fc42b00c6 0x27d4376446b88ca 0x151c21884770216) (w 0xa1a24ec7070c16 0x29744ba42878856 0xfa41e080b30d8e 0x11cc2188287065e)))) (q (q (q (w 0xa64234842b0702 0x166c1de4287914e 0xd740158601077b 0x17c4fd808307d2) (w 0x11ac0e18a5d0166 0xa1c5f0846500ea 0x12743a288ef0dda 0xa6400f806b03be)) (q (w 0x1c1c23487370b56 0x2b942b3401f8e92 0x1ae05380d48057 0xa7c2fe85290055) (w 0x7c39e84570c1a 0xdbc598402b8e92 0x1cf430684570056 0x212a015c749003e))) (q (q (w 0xd043a0848905c2 0x115c14f854507ae 0xac3a287490c1a 0x7c39e83e70e76) (w 0x7c39e860d03ce 0x7e01587450e92 0x1c940488ba10fed 0x7042f3873b1146)) (q (w 0x7c2da85d30bae 0x79e45386c68057 0x1d02143cb070301 0xd763a2801f1536) (w 0x122629989b70acd 0x14a42958b250e81 0x260c5bc85910b32 0x7c42a86ed072a))))) (q (q (q (q (w 0x12761c084730806 0x18b436381a9084d 0xd9423c8707114e 0x26416d82ef06b2) (w 0x16a0d4c3a508c2 0x24ea177c08913f6 0x18444c8083008a 0x24ec177408383ba)) (q (w 0x1f544e042ef83ba 0x13c0448393095e 0x87404182ef008a 0xb6c38381dd08f2) (w 0x42402782ee86b3 0x11e44d381dd03de 0x17ac14581e10862 0x14ac16d84c90b06))) (q (q (w 0x7c3a083590e8a 0x1f9c0ed810283c3 0x21ea081c435103a 0x1cdc45386c7055e) (w 0x78416d847905e6 0x12fc081802b05da 0x1f4c0e081e10732 0xb6c432801f1092)) (q (w 0x6bc14d80968057 0xe5404bc7450aee 0x1cec17682f318c2 0x1c1c01587470bf2) (w 0xae16d81e108f2 0x1d1c2018707012d 0x17e439d82f3072a 0x100c16d81e108f2)))) (q (q (q (w 0xc4441640978056 0x40e39d8aef0e4a 0x6be43d88970d8d 0x10144d4810305e6) (w 0xac2018323012e 0x7c0f084bf08f2 0xa3c503402b85b6 0x17c4e2826705aa)) (q (w 0x16e41aa4097855e 0x78640c80088207 0x63205ac0b50011 0x10dc4e5418d871e) (w 0xa6e2308be0851f 0x822157c40508ed 0x1b1c036808710ce 0x1c1c51180b3015a))) (q (q (w 0xaac353420980c6 0x146453f845c85ab 0x10f414342ef8c2a 0x1a321aac35705d2) (w 0x7c3a282ef0862 0xd5418b43598842 0x23ac17f85f505c6 0x18aa18bc5b5070a)) (q (w 0xb8c21e8549050e 0x192c34a82950efa 0xd5c18b810d0c92 0x35405380a506b2) (w 0x61a18bc01f08d2 0x9fc47184fd0506 0x17dc18441878b6a 0x19bc2a98533087a)))))) (q (q (q (q (q (w 0x195c0c381310d22 0x2f405d87930c4a 0x4320c3c5b504fe 0x19fc1c283558c92) (w 0x266c21e85f70ace 0x16d41ab85530a66 0xf242a48ada86b3 0x694345828d0f7a)) (q (w 0x2dec1118730834b 0x3641ac81a50506 0x2f405d85b504fe 0x24840a88934834b) (w 0x99600f826504b2 0x240c380a70349 0x2e439b829704ca 0x159a0c3c01f06ae))) (q (q (w 0xf520d2c5331336 0x9fc1418223133e 0x18444b042658b6a 0x6fe0df892486b3) (w 0x84444c80fb0b85 0xdec18040fb8faa 0x4d40044211823e 0x8d611b8234826b)) (q (w 0x22126c24d0011 0x93c004424b8496 0x9461288008849f 0x22058c0b10011) (w 0x4ec004426b84d6 0x8a611480088277 0x22115c22b0011 0x504004413d827a)))) (q (q (q (w 0x5160a280088283 0x51a136c23704d9 0x8dc0a64147846e 0x109e47d8008829b) (w 0x2221bc9650011 0x25c4004445d93b2 0x128e4d8800888f3 0x22253c4db0011)) (q (w 0x8b400444af8e42 0x13264108008845b 0x2208ac2370229 0x91c00444cf8ff6) (w 0x12062408008848f 0x2211bc23704f9 0x1b44004427d8b2a 0x134e379800889a3))) (q (q (w 0x22099c1330011 0x25e400440ab8156 0x13562e388f68013 0x91226dc55706bd) (w 0x30436b44f58246 0x115c53f40c1818e 0x10842b5809d135a 0x8dc578409d8c2a)) (q (w 0x37c0bd80f50502 0xa5c15e81ef1426 0x1c5c5f1873b0842 0x131c31542378c2a) (w 0xd1434d86e10a72 0x49c09189ad0ce2 0x5e4590826f01ce 0xaf40f78a1302f6))))) (q (w 0x1ef43f3828b03b6 0x87c3c585190862 0x18545f1873b0842 0x1c5c04e82370f1a) (w 0xe78f12 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2535603286540910613948541442342918),(3,220453289377796),(4,120960776290356),(5,42374213577181429352227435052864430230),(7,119860593524869),(8,631419243840500862888850063522),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,11275321384),(17,563012081197359145),(19,1148550411634647254),(21,109412682047528),(23,2576175538829759720132764454305838),(24,990907379897114757),(25,4686022494356817854511),(26,17047003262),(28,1026874047126208553),(32,125354057506916),(35,631416522429119541329473060934),(40,1459221260285812740),(41,7305658333200229924999),(46,37782953708079925550268453),(50,990891985257791622),(52,8154253593838028390533),(53,3556950021),(55,140199007846440),(59,1031446924644434117),(60,571993285661066193087746924678),(63,4501446954582133850135),(65,1035937327514755217),(66,14698610836),(69,123709555245077),(70,8560329707622524969126),(72,563017030140936269),(73,3505268729207736336405),(75,968387179515617413),(76,999917328870719671),(77,8707908163813708087502),(78,9408924968811488534614),(84,38085295888482371839246382),(85,9408839365779455615028),(87,139103590449315),(88,10000310324),(90,1220660),(91,2072663),(96,963870935705747542),(98,1080982120351064196),(102,1085491219751690448),(109,85233956170207278378991634),(110,131956026753228),(114,1148550411231920335),(115,68009973496635774089216053),(117,5172633493306766826251792895574064),(118,1139543212245262498),(119,7010591499411440935052),(125,990906280049918097),(129,4612127419023585878035),(131,38387933104204405648506956),(135,1153060607593316500),(136,80273342496881),(137,9408979014206107541666),(138,139103723774005),(139,16980517069),(143,68727664648261),(146,178676478173188),(149,9408924972111030050978),(150,563012082606710829),(152,10773348923201055662084),(153,16912449588),(154,95119098552372),(155,29140346839060),(157,92919806599220),(158,125905424130100),(160,125905692565556),(161,77078097798430905121358003),(162,125905155432500),(163,774711505958502453),(164,74357129229051205103542439),(165,1026915284316102788),(166,1026913085091250229),(167,10134642828),(172,1080995317645107374),(173,8389435469),(174,77380587593332631518183569),(179,490925348289355796),(182,819750800968704134),(183,1035923583082487942),(185,6510272591),(186,17114734737),(190,8523395679932774629508),(191,1085481871016599694),(192,572025879736918108),(194,7932924190700258492468),(195,50779496618792393015361559),(196,2617507847),(197,9445881510652964200638),(198,9335137992517187469517),(199,8597119588787312271502),(205,101167016222772),(206,118761014722739),(208,1794196),(209,8560329705974398378119),(210,572024230469304367),(212,72845713664078842337959976),(213,38387970002196153164841036),(214,1135039063399301268),(215,990884286730125352),(216,572024229798355023),(217,102266259734690),(218,309521885379608566890307633196),(219,572019281996062765),(221,671095724884533289),(222,558480992504234021),(223,4685981958108189401125),(225,999896434928132238),(226,12349366324),(229,981903479848206469),(238,15436669071),(239,2089179),(240,15101255732),(241,1040435979809603719),(243,824251099779203112),(244,16107348102),(245,131957436235919),(250,140202833830071),(257,563009333156831302),(258,1148541614937571536),(259,56631157776391),(260,72845898136035273689145384),(263,68725651234869),(264,68727664943181),(271,16980385975),(275,1819488887564034066),(276,12282388532),(277,12550823988),(278,16980049972),(281,140752589668568),(282,837769598262722613),(283,72846082630497609555034165),(291,1031429330310545460),(292,119688342123799251673104425),(293,101167016345652),(294,828760198978109492),(295,97867541938228),(296,101166076821556),(297,563003285842878544),(298,7969556445325311778857),(299,1085494519158989007),(300,855785096552431766),(304,508960090381574231),(305,65286606431652692009328681),(306,38388006967722100727808006),(307,1031445275376517253),(309,12416524340),(310,101717040758837),(315,131949717749847),(316,139105000005805),(317,131951194325124),(318,74355690216365974753656884),(319,563017031214342189),(323,314474553079768623989408776268),(327,53332153065504),(328,797226204553945230),(330,216057591799814),(333,8228229759804418359336),(334,140200551743650),(337,968389382498730167),(338,314474553079813667132507897902),(339,105015642783906),(343,563003286044237856),(345,113812205420694),(346,6308945939),(353,887298196832829572),(354,896305396087570564),(355,950348591616016516),(356,124804368744580),(359,4686035995257410584622),(362,1153061708849963191),(364,125358017388676),(372,4169419075903608242180),(375,72846082666534655260688424),(378,117661570228358),(379,126457663250566),(380,3732416491514292774937048946237510),(381,8302034753247349620804),(385,77078245444448234050519202),(387,141295700902000),(388,224306412503116),(390,923326993851793540),(391,13758529681),(392,69827377619014),(393,932334193106534532),(394,118209782366374),(395,4564081953458250772863147607072790),(396,986377388634980484),(397,68726724976693),(398,119860593524899),(401,6241755206),(406,6510207046),(408,110621398517234025747955790),(410,1080995317242536077),(412,140754468577477),(414,12416639028),(415,9408879933364500881543),(416,1013431426019033128),(420,69827377635407),(421,8523849807),(422,558498586838007879),(423,572024229395554372),(424,38387453479846891496267846),(426,215510721765392),(427,69826572378191),(428,139104395952301),(429,7600914345114155008144),(430,8855473075662245838888),(431,1080989812233936913),(432,14429904948),(435,1499188),(436,255036504203215198506912636946),(437,1148536116372553878),(442,16980517100),(443,572024229395554336),(446,508967237811183693),(447,1040450275608289415),(451,2535603291982183741980529763196974),(458,120956010938481),(459,3320765255823652986886),(460,69825498677327),(461,1071984270166769830),(464,572025875709927444),(465,1751949738842415122),(467,37480279495282555114586144),(470,75867696095160893629923471),(471,9076766473640080965664),(472,860288146155643045),(473,122060220588186),(474,572025878461775924),(478,138003206406292),(482,1085488468354941076),(483,139103255052384),(485,4612140932571314167849),(486,314474553005990655443782287404),(487,4686035996356586618924),(489,9408924972111030304974),(490,30225359338372845508296710),(491,1148550411634589886),(492,936845489248239751),(494,999917878962077846),(495,8892371100950639263949),(496,224855966785568),(497,109408789782566),(504,441403896880578610),(506,302088200883787143912926838834),(507,2555863417153749640113457493278761),(508,9076798001593970188423),(509,1148553161084690594),(510,990889235673391244),(511,4612122919274128252960),(512,1126020867820282043),(517,191323345518685),(518,9445881522744840347821),(519,101167352037511),(521,9445872500154771898583),(522,30829121208847266962620420),(525,139104328851662),(529,9408879927867479441540),(530,9445881510652964102334),(531,101164264759348),(532,1108009218291196102),(535,3689754181594427990020),(539,14429610036),(545,4649011904371877331020),(548,563017027187785773),(551,1085481869137510536),(553,1026944425064693846),(556,968375087236694163),(558,120960709066804),(559,923334691842564209),(563,62129789829217),(565,1148531717184864401),(570,122060489080974),(572,12282265652),(574,77077802650515278864507046),(575,38388006882170751916015677),(576,1139534413132218420),(578,8302025743849005637777),(579,8449599697538260811982),(580,572019281391910959),(581,56630687965263),(582,17114521747),(585,213861857525859),(587,15436906723),(590,626468995061805599287812014120),(593,125359091236916),(595,125358822285364),(596,139103322169492),(598,74356538820644808399437968),(599,17181941812),(600,110621361578704934185582662),(601,8523409190731657134287),(612,118210654085172),(613,56631426015279),(615,12349235252),(616,7932928714642998607924),(617,139102650925108),(618,140200484757682),(621,125901665017873),(623,9445881510650212442287),(629,6912925764),(632,68726725271643),(633,27203708975711765798461486),(634,270245117720600596),(642,609136323133165828765366542398),(646,504463087085592613),(647,37480722248671019093557292),(651,77078245480472634096861318),(653,123709756735696),(656,140202833797270),(657,13429734148748914237484),(658,118760409899029),(659,9076870067981147463751),(663,508963388110798895),(670,38085258954455229361668140),(674,17114734799),(676,69827377602630),(680,572025878461538351),(681,69827377741871),(682,122058542899342),(686,15101255863),(690,508966136889860137),(694,118209849516210),(698,1013410532814717040),(699,1139543211641258146),(700,3557064723),(704,123315119578146137243762764),(713,68725852823612),(719,13221372001),(737,990896932254859409),(742,108312969494662),(743,1153045214162247885),(749,9076798001593969147936),(750,72543998542330374631268369),(751,17114833059),(752,74356280566225577106915463),(753,135805122830438),(754,16980295843),(759,139103657705574),(761,69827377619015),(763,563017031214809165),(764,92367298945064),(766,1153061708313116862),(767,56629546967087),(769,1144014920800567422),(770,16980385901),(780,213856219611140),(782,216055242866692),(783,218254266122244),(784,572019281593229374),(785,213858904293420),(786,222652312633348),(787,3318039),(788,224851335888900),(789,178127595159556),(790,8191322743263783567505),(791,68726255132717),(792,6510116881),(794,140202430939286),(795,901258132033129809413424119852),(797,3186967),(799,56631425687559),(800,140752589643992),(801,3350807),(806,3318049),(807,3350817),(809,3219749),(810,3252517),(812,3350821),(813,3186983),(814,9408970012505484394658),(815,3252519),(816,1134986279256858657),(818,3350823),(819,216057927548972),(821,217707194990636),(822,213861052039244),(823,222105241501740),(824,224854020571180),(828,34637837885481),(830,3350833),(831,216060075294796),(832,220458121805900),(835,70126220951341721758015622),(839,3350847),(840,68723436593188),(842,3219781),(843,3252549),(844,3318085),(846,1139534410581852292),(848,3252551),(850,222657145061452),(851,1153061708849963198),(852,217709342736460),(853,1801492083522560018),(854,218259904036963),(855,224307217989731),(856,222108194734179),(857,3187055),(858,38387527302855832113430532),(859,311994743623349231121865490508),(860,15089675365617135403014),(862,3318109),(864,3318111),(865,123709555359892),(866,6789226047682825166935),(867,756685010740740136),(868,1026900988382969956),(869,1134987379439861884),(870,1143994578694602878),(875,963850593599782998),(878,100065357119620),(881,1035908187637710950),(882,1008886589873487968),(884,633902378470248625024578281678),(885,8523251547150365327510),(894,123709823836368),(898,120960708116501),(904,12819284140),(906,55528894136325),(908,463926291520200745),(910,309515537338333352333466976260),(914,572025878663061551),(915,15101255888),(916,55528894357545),(917,2576168108166914279373718675644460),(918,224853684822022),(924,932341889620869256),(929,62129789599789),(943,454900949786730537),(948,6375989316),(952,16980517026),(953,18135842856281025699545094),(955,32989308690452),(956,454917444944371744),(963,1787976885586771972),(974,5838733319),(983,9076798001593969721424),(988,56631157776466),(989,74357830281905344559308966),(990,69827377741886),(995,56631157776406),(997,1071984270166614182),(1000,51682885394454),(1001,69827377725500),(1002,12819202210),(1003,60480052568134),(1005,3542202753600629358668),(1006,17114833121),(1008,1148519072331514006),(1011,69827377872990),(1012,9076811512942943682583),(1015,69827377872958),(1018,1144032512986611838),(1019,3320765255823988736044),(1020,571983915489803958286568579094),(1022,9408695262688423854230),(1023,77380144799411771899838671),(1024,140202833264782),(1025,125358352932996),(1027,15053106167432971141196),(1029,56627600588807),(1030,69825901322327),(1031,10847144911643017789445),(1032,252568784189427864720698900486),(1033,56631627087879),(1038,69825498669118),(1039,572019281996005438),(1044,76775054650753708889129102),(1046,33854018585810625662386222),(1047,77380587593332631719485585),(1048,9445881522749001547998),(1049,31131979875570177766735876),(1050,76171182117838041390874820),(1051,115461875015701),(1055,572010484829143110),(1056,16980336855),(1058,454892702644117542),(1059,17114603704),(1060,69827377856604),(1062,1085491217603944610),(1063,62128917282848),(1064,1148555905367113890),(1067,8191178623127905386646),(1068,1144011620587798544),(1070,6912925715),(1071,33853944789827131569438764),(1073,69825095983126),(1074,7584096326),(1076,104465954054289),(1082,123709958062288),(1083,1062946280693858449),(1084,123709555359940),(1085,14765138053),(1086,12349530288),(1087,12752191537),(1088,70126220757660545743331415),(1089,1148553160883396798),(1090,1013422079700615318),(1091,51133398310982),(1093,118761349873757),(1094,1044961022799282309),(1096,1148555359906676919),(1097,3557031941),(1098,55528894308390),(1099,1802387),(1101,74355727132373220223893654),(1103,125908847100037),(1104,8117513256110117003314),(1107,1499283),(1109,72543814246061062355009672),(1111,1108009218291196054),(1112,4649007398023202455628),(1113,113260906021007),(1115,62125158727697),(1116,495452589698629654),(1117,1153061704688746641),(1119,7583875089),(1120,572024230469492830),(1123,120960776290325),(1124,1153061709118447799),(1128,38387490413869084560539692),(1130,7315521613),(1131,572019281996062758),(1132,60480052543575),(1134,140753663099042),(1136,9445818456959042117839),(1139,33854018585804027250196524),(1141,7583858705),(1142,140749837713553),(1143,62128917282833),(1144,68726725288027),(1148,1148519072331612326),(1151,56631157776422),(1152,1080981565830127687),(1153,56630687973398),(1155,1630288),(1156,572019281996038231),(1157,572025879736934494),(1161,28715308972093318854197292),(1162,8892371100950437871782),(1164,62129655119889),(1165,8523251547150365376647),(1166,60480052453414),(1167,8191178622027722571921),(1169,55617339886213690410459230),(1172,120957353230469),(1174,9335043363041425858654),(1176,8855473062466562695209),(1179,8117233976859939176518),(1180,906210194089666827543739220009),(1182,454896551270432809),(1184,4612194980714644938793),(1187,563009333827960868),(1188,7584096324),(1189,563000534983155732),(1191,69825901371471),(1192,102266460979345),(1193,828759096983265374),(1195,139104060407987),(1197,1112507315259490436),(1198,387322213545590788),(1204,59930162364453),(1206,4501460462632102674469),(1207,1564798),(1209,62125561405457),(1211,59380540940324),(1213,132506252140713),(1214,558497487125069900),(1218,6241755204),(1219,508963389318750249),(1223,1148557009710989502),(1224,1002769818758124531896023425045),(1225,17181958320),(1229,69827176046639),(1230,572019282331623504),(1231,572025879736918076),(1233,9298240000217834774704),(1235,62129789739056),(1237,56631627014151),(1238,981902380337037398),(1242,9408965508355497582782),(1246,17114734768),(1250,120960709066900),(1254,4132331908230449299472),(1257,1080985416268259360),(1259,6778568709),(1261,950363987329343654),(1262,167681563672652),(1264,69826370846779),(1265,2662705),(1268,12027736550504988786694),(1270,1085494518219399313),(1274,140753663148177),(1276,11732701255109542625326),(1277,936845489248256133),(1282,33853944789819433645621292),(1284,1824027674583752780),(1285,1783495277937418316),(1286,1148536114828992690),(1289,132503634845858),(1290,6510329873),(1293,140753663099025),(1296,1144046262788145329),(1299,792713258406576263),(1301,436893149622231072),(1302,53331616104480),(1304,68726255534157),(1305,130307430326404),(1306,463924644199129120),(1310,131407076188294),(1312,563012083211083824),(1313,60480052510807),(1314,1148550411634221218),(1316,62128917299232),(1319,74357424381469331744276614),(1320,62129319985231),(1321,463926292795170823),(1323,62128917299292),(1324,1085497268072390820),(1326,824251100920053800),(1327,1153045214430691535),(1328,2089213),(1329,3468393257657849970692),(1332,855786196131135633),(1336,131404458352765),(1339,9445881516150522241214),(1343,1153054010859307213),(1344,1153061708313141438),(1348,53332421533776),(1351,9076838537839242788999),(1354,101166882324642),(1356,1130525566757953671),(1357,572025879736934462),(1358,140202833838288),(1360,62127776063527),(1364,1085480221950484616),(1367,1153045214564941905),(1368,7932955736241568268438),(1373,1148518522240155798),(1375,8523251547150365376678),(1378,9408924972660920205478),(1382,563017029805056045),(1383,139103322169540),(1385,563000534513369133),(1386,140202833543351),(1387,140204511772897),(1389,38386900045993434027507756),(1390,124809335308436),(1391,53332622811168),(1392,6510190624),(1396,3320801288470640820242),(1397,633902376145341804362129260566),(1399,572025879535558743),(1401,1134986279256858705),(1405,2140029502325107515398),(1406,1008926177124515936),(1407,17181942010),(1408,138003474841748),(1409,3320765255821304053764),(1410,454892702778335252),(1411,432396697558696012),(1412,140753394712749),(1414,572024230469533775),(1416,29319956398883712532529156),(1417,3320805788221507485735),(1420,120959500714117),(1421,572025878663061566),(1424,55528894365737),(1425,1220630),(1428,572013783833829438),(1429,67627347927078),(1430,37783101318059662709833774),(1432,140752589668560),(1433,558479892791279660),(1434,4685981960860659916841),(1435,68725986926624),(1436,139103322169477),(1438,11878604836),(1441,4827785482278566801817606686490711),(1442,118209849516198),(1443,31131795439656287464644612),(1446,4612194981816908029993),(1447,69827377856572),(1448,6912925776),(1449,62129319977047),(1452,572019281593335895),(1453,508950742452011053),(1455,3542036096222341898256),(1456,17181368496),(1457,5838635015),(1459,563003286044237904),(1460,34638508965932),(1461,34638710292524),(1464,15089900570890291265540),(1467,1324114368291700742),(1469,68726724984891),(1470,1842028325439307782),(1472,30528697751059807661604868),(1474,3320805788221507297284),(1478,6509740049),(1479,441397847553171506),(1483,3763320458413888028676),(1484,62129655373895),(1486,1630276),(1487,59926403948580),(1488,69825297096763),(1491,9408695262138332397718),(1492,1783487578738401321),(1494,123314603001751481291939888),(1496,37480722248671019093499948),(1501,9445881521099398504638),(1503,5839028231),(1509,1044962114592628775),(1511,69827377356839),(1512,68726724984883),(1515,9445818460806795624559),(1520,981897982156013608),(1521,140749770662050),(1524,563000534983155748),(1525,792729751416569992),(1526,14462711280079942778886),(1533,572024230469156911),(1537,1842006885767995438),(1539,628947897750361596845895303334),(1547,572019281996062807),(1548,9408915964910768808070),(1549,631424986976148929156377723030),(1553,596757225156310956348273868950),(1554,6510133265),(1555,60480052453383),(1556,140202699489462),(1558,117661570228367),(1560,6509723665),(1562,8818399452329718177942),(1564,56631157776435),(1566,1130507972356915350),(1568,508967235126427693),(1570,8191178622027722571918),(1572,981897982156251268),(1573,9408965504507206820023),(1574,999912929481638033),(1575,238718270792957957),(1577,125908712800453),(1580,4132331908230315040784),(1586,17181941996),(1590,1107986675685154966),(1591,140753663148207),(1592,55531914207237),(1593,1237012),(1595,1013423728363749521),(1597,62127776047141),(1600,10847144938032102449158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2741805 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0c42f87290fed 0x2c1c42485d7159a 0x26b42f9811f07d6 0xdbc1c482ff0602) (w 0x1e342da823701ce 0x11a45f1873b013a 0x1e2c3c486150e2e 0x2763b08367043e)) (q (w 0x39e20c842b01b9 0x13ca11bc0a7189d 0x158c27882711336 0x1f9c3f78b4f161a) (w 0x121a140c5b50bee 0x217a243c3e7074a 0x17540d88407080a 0x1aa2279c5b50bae))) (q (q (w 0x29c068861f15be 0x1e2c2ae876c89ef 0x3122281c79709fb 0x184c2098a5f0672) (w 0x1466567841f1672 0x14e610f876107ce 0xe1413488690ded 0x14ee0bc85670e7a)) (q (w 0x1d8c29d87710f29 0x14e628185390e36 0x1c0229dc1790bf1 0x9a42b3838510d2) (w 0x14e405b876d0a76 0x15042ba853a8a83 0x14e405b876d0f2e 0xa2c0e981d703b6)))) (q (q (q (w 0x187c325810c83a7 0x1036303840c8a73 0x1e2229dc123173d 0xcac285435f86be) (w 0x11cc0d2802e8a83 0x1f4c14188490732 0xaea017c5b50702 0x15022a3c29f0c16)) (q (w 0x67c348831b0252 0x156e52289bc8a83 0x26f4509822f09a9 0x1d843c482990e2e) (w 0x14be0f9852e89ab 0x198405b810b0de9 0x15d602785e08ad7 0x6a2bdc09108fd))) (q (q (w 0x1854241457d9862 0x1c9a241c38f07ce 0x120c5f045858712 0x120e22885850682) (w 0x120c20888c701a9 0x10461f383a50172 0xbee1dc82cb05f5 0xe941ee82db0842)) (q (w 0x1144208848387ce 0xf7416d82fa8823 0xe942288b230172 0xd041dd834107ce) (w 0x1b0a17dc3e7074a 0xf721a0c3a507ce 0xa2c06a80b9110a 0x28c226830b06ba))))) (q (q (q (q (w 0xe941f384b30822 0x1bb21aec34105f6 0x107c16588eb090a 0xbec1ae8747159e) (w 0xbee1f384110e8a 0x35a1aec60914ed 0x41218bc5f9062e 0x68407080b314ba)) (q (w 0xd6c50941058896 0xbbc4fa82bd08aa 0x2e40c387450c2a 0x10841b38105062e) (w 0x1cec2fc84690e0e 0x41639b829705f6 0x61e2c0868f0519 0x1cdc146869106cd))) (q (q (w 0x298c3448949004a 0x1c945ac84050cfe 0x10e42da80910f7a 0xbbe2fc81050e7a) (w 0x61c16782830bad 0xb84177882d080a 0x2443de872515de 0x17e42f984390b6a)) (q (w 0x9020c3c1050e7a 0xd9c196847f09ee 0x1cdc2c6839f017a 0x2440c3883f07a2) (w 0x17e42da8439056a 0x61e00f81050e7a 0x82621583930411 0x12c0ee806100f1)))) (q (q (q (w 0x215c051810901ee 0x32c21880d907ca 0x76c39b87e70b62 0x1c1c0e784030516) (w 0x1cdc01580988097 0x12e02587bd0862 0xddc20383090ce2 0x79a03cc4050b6a)) (q (w 0x1cfc3148267006e 0x1cdc05180a7014a 0xc2403c83a10a12 0x175c2018407080a) (w 0x61c39d83a5169e 0x41439e85b506ee 0x12c39d4079803e 0x8244f68be08097))) (q (q (w 0x1bb405181a10e82 0x142c1c180d90e56 0x213c424847b0e8a 0x19b43fb86cf0096) (w 0xddc0c3873b074a 0xa14082873d0b6a 0x79e21a82ae8097 0x1e40f38b370095)) (q (w 0x12e082873d003e 0xde403cc11f0601 0x1cf400f85b503cf 0x154440e42ef820a) (w 0x1b4c42f86231412 0x174428583990d9e 0x42422d8be085f7 0x324036828b068a)))))) (q (q (q (q (q (w 0x11b40d787bd08fe 0x41439e8403080a 0x2f820d7c1870e76 0x254c1f5826d0352) (w 0x8740c3873b08fe 0x1cf41cc810b0dda 0x26439b4317820a 0x8240d783170862)) (q (w 0x1bb40c3873b074a 0x41439e802b0216 0x174458687f6835f 0xbc1c081a5080a) (w 0x41439e81af0e8a 0x7c17782850b6a 0x116c14d402f8096 0xe34015836c835f))) (q (q (w 0x41439e8be100ea 0xa6e0c3873b035e 0xecc177c26d056d 0x8740d7829b01c2) (w 0x76c15287450412 0x1f9c3de85290516 0x2d3c2eb840508da 0x12c08586ed005e)) (q (w 0x7c2da81870e76 0xbba017c1050e7a 0x1cda025c3b30b86 0x12c0708be10352) (w 0x41439e8209035e 0x9bc50981870e76 0xe04382404b8e0e 0x2854376804b0e8a)))) (q (q (q (w 0x88c12081870e76 0x12e082873d0506 0x24c32a805d0261 0x29c025843b1416) (w 0x175c1208403080e 0xa0c5bd82230d22 0x41439e802f033e 0x7e00f85b5030e)) (q (w 0x7c017c3670e6d 0x21ea025c06f003f 0x18c4376806f885a 0xe9405983bf0596) (w 0x1d1c21681050e7a 0x3860c3873b003e 0x9e20d4c3af1429 0x4241f287d50b22))) (q (q (w 0x9b45344209874a 0x255c06f80ff062a 0x18c22f851d01ea 0x1b41488209035e) (w 0x1cf4015842d0e0e 0x32400f8747020a 0x6aa104c1870e76 0x23bc0d5cae1086a)) (q (w 0x9be376810b142a 0x7343a084f91339 0xf943ea85ad00c2 0x73638382910212) (w 0x18c24e8333010d 0x13bc0e68431035e 0x1b41048291029a 0x225c36380c904de))))) (q (q (q (q (w 0x1c1c2ab83810056 0x10b4082873d074a 0x1d1c07081870e76 0xbc0258749003e) (w 0xac3b887448057 0x7e00f87470e0e 0x2caa015c3730ac1 0xbe29581a51542)) (q (w 0x12e4cd81d11655 0x25a070c0b70f19 0x5c42ee40978166 0x14d421f8350820b) (w 0x1524504414d8692 0x3ae42880ea830f 0x6be26c8c1909b9 0x1d820e6c03d12b9))) (q (q (w 0x4f400f41d1843e 0x10fc1a48936827b 0x246427d878e8413 0xbe2137c1f909b6) (w 0x7a13cc52b05c2 0x1c6c2ad4197832e 0xa9613889e08537 0x1bc4e2830f05b1)) (q (w 0x1bdc1e38499085a 0xaf2177c129116e 0x239a17cc60b053a 0x74c5fd431786a6) (w 0xd46280899c8693 0x1d82104c2dd0411 0x3fc07a435b816e 0xf9c06640f580c6)))) (q (q (q (w 0xb2c13d830106de 0x1994640833c819b 0xb743918581157e 0x47414b82fd09d6) (w 0x25ec00f8bbf0236 0xc7c16581110dba 0x33436b82d30d92 0x1cca07fc27b0586)) (q (w 0xcdc19780ff153a 0x13ac37140ff8586 0xe66165827b09c6 0xb6c170808d0e45) (w 0x46c165870f05fa 0x33436b83990586 0xe2066c0ff05b2 0x184419c40ff8e32))) (q (q (w 0xb0c397827b05b2 0xb245ce84dc8673 0xe66161811b0596 0x1a4439481c11399) (w 0x4a43af817b0956 0x139c00f80390c62 0x44413d85ad0732 0xce436486d70596)) (q (w 0x293a19cc0cd0dca 0x28c1db80d50172 0x3e41f243b3874a 0x21c1d980f101fa) (w 0xbdc19d8337074a 0x21e13d821b0616 0x21a078c593055d 0x6c16c880312b6))))))) (q (q (q (q (q (q (w 0x33437282cb0c62 0xce437180ff003e 0x1b2406686e50596 0x113c00d40878dae) (w 0x200c02d833b0c62 0xb2c13d817105b2 0x1b7207cc0cd0dca 0xb8439184e70d0e)) (q (w 0x7c16182c905fa 0xf0c165827b01f2 0x2e9c3874087810e 0x3e608d811d0172) (w 0x138c1cc85af0db9 0x9ea07ec08704f6 0x173412740ff82ea 0x18da0bac2c3023a))) (q (q (w 0xc2420285b7159a 0x29405386290daa 0xb7c172837902ea 0x3f437182fd0602) (w 0x1b9416581110146 0x3f60438499019a 0x212417d83250601 0xa1407f82830d9a)) (q (w 0x6c24c81111296 0x1b9416580870c62 0x11c406c40ff819a 0x11c418042af8602) (w 0xb2c15780fe85b3 0x7a066c0cd0dca 0x2d40ba40ff84d6 0xdd2066c0fd019a)))) (q (q (q (w 0x33439780fd8a22 0x21e04382c304f6 0x2f5a066c43512f9 0xc7414585eb071a) (w 0x2bfc42089f50b66 0x1794308805902ba 0x46408d8219032a 0x33423d405984f6)) (q (w 0xe0c50a8779146a 0x63a066c4910216 0x17042b8831d00ea 0x45c57f8c650582) (w 0x33400d82190c22 0x9ec02c84e70dc6 0x1b9404380af0d92 0x6ea02cc6cb0d3a))) (q (q (w 0x12bc632810f09f2 0x21c05786c9085a 0x2be00f827b0c22 0x2ba066c42d021d) (w 0x1cca02cc6cb00b2 0x1dc436580590bbe 0x100202cc6cb04f6 0x32c06040af8b92)) (q (w 0x43e2d582d48183 0x120208bc5970291 0x2cc0e54149838a 0x63e18583de82eb) (w 0x226a0cac22904f9 0x17c03441bb98da 0x2ae00b80aa80d3 0x6ba025c1d50095))))) (q (q (q (q (w 0xa8425641af8b4e 0x2e2d3800a838b 0x6b20a6c2e70299 0x98c12a41ad8b96) (w 0x756105801e8397 0x7a105c20d003d 0x7fc00f4135826a 0x83610b801e83ff)) (q (w 0x7a10bc219003d 0x139400f421989d2 0x98e273801e84ab 0x7a134c269003d) (w 0x80400f421b8436 0x15e02b801e8403 0x7a02ac055003d 0x57c00f413b8276))) (q (q (w 0x5960b2801e82bf 0x7a0b1c163003d 0x4fc00f41398272 0x60e0c1801e827f) (w 0x7a0b0c161003d 0x64400f41938326 0x7e0cc801e8323 0x5ba0b6c17102d9)) (q (w 0x5c40a5416f82e2 0x51e0b881468297 0x13b20ccc17109dd 0x5c402d426b82e2) (w 0x5c60b8826c80b7 0x21e2082c5570209 0x2dac279426d87ce 0xa1429d8b4e84fb)))) (q (q (q (w 0x1f9c0ed827d0543 0x118c21886cd0f7a 0xb1c16281110132 0x6141368afd00b2) (w 0xc6418682c7010e 0x1b8c10c84990626 0x61636e827b09c6 0x7242e981470991)) (q (w 0x26c2da84b909f2 0x1b7404c84630d9a 0xb1c16280870592 0x1640c283130632) (w 0x9b609e84b883b7 0x13e442482f90d99 0x16425c84b50272 0x9ec10b82c9010e))) (q (q (w 0x304134825c84fb 0x90c36e82210b62 0x9f420183bf0146 0x7241e182c70faa) (w 0x21c13684b90242 0xc6418982c90136 0x51a04dc1db030a 0x61625c84b50392)) (q (w 0x13720e4c217003d 0x14dc01941db82c6 0x9b610c84b88067 0x9f65f488370489) (w 0x175420185871141 0x48425d84f90bb2 0x16bc0ed427d84fa 0x1a4401d871c83b7)))))) (q (q (q (q (q (w 0x4a444a87291642 0x5dc41986e2855f 0xa14141823d09c6 0xabc364827d030a) (w 0x9ec06c80d7014a 0x224c1d282c9010e 0x9a412c42c380b2 0x1b8c14b82c582c6)) (q (w 0xc2431489ab0dba 0x28ac17f42d58172 0x8f407882d506e2 0x36406b8ae1014a) (w 0x4be09780590586 0x1292173c9bd0d99 0x90c122858b0ba2 0xbe405189c485f3))) (q (q (w 0x4bc043847b0806 0xb5406b42fb80b2 0xbe416ac0a7014a 0x2cdc09782c3080a) (w 0x4be17d837100b2 0xb9e13d843505cd 0x11dc17382d501b1 0x2cdc17d8371025e)) (q (w 0x9ec161821700b2 0x9b408c809a825f 0x9ec161812f0d92 0x286a097c2c9010e) (w 0x12ec18a856f02e2 0x46408d826d0972 0x9ec364809b023a 0x42c00d82c9010e)))) (q (q (q (w 0x18bc62c409b825e 0x1a4408cc17b02ee 0x164088811b8252 0x26e04d812f0216) (w 0x1b7408ec26910f9 0x4bc085801b043a 0x8ca00dc09b04f6 0x26e1f3861508a2)) (q (w 0x6e13d801b0dca 0x85c097c269057d 0x9b614b86dc8467 0xaf40f78b21042d) (w 0x12ea161c26d04f6 0x84c0c281470ae6 0x1b2415e8213842e 0xb24043826d0586))) (q (q (w 0x15f216ac27b0c2a 0xb9e136827b13ea 0xaf40f7817b042d 0xb9c136827b047a) (w 0x1b72173c2d50dca 0xf2c10b82bf04d2 0x48427c84bb0d92 0x9b41738be90bb2)) (q (w 0x164164808704f6 0xb1c07c8902857f 0xfa41dc86e3073a 0x1b5c043827b07a6) (w 0x1b2207cc2d50036 0x9b42a280f90586 0x9ec30582bf0806 0x2f43e8844881f3))))) (q (q (q (q (w 0xa3434482950cce 0x10e43de87250b6a 0x9b41d08b6884db 0x10e43de87250d22) (w 0xb5437280f90d9a 0x9b602c801b0dae 0x85c36e8269056d 0x10e43de828b04f6)) (q (w 0x6c36b80f90d9a 0xafe16a86e500b2 0x12ec109856f0579 0xafc09486c9030a) (w 0x1ef4145826d0242 0x9ec07c86cd0872 0x1b9402c82c9010e 0x6e00d86d705aa))) (q (q (w 0x16607f80b504a1 0x12c41cf8b710dc1 0x21e42e82e10d6e 0x3e64068c711605) (w 0x6e36e801b06cd 0x4720e4c2690391 0x9a43f04213841a 0x9a447c425182c6)) (q (w 0xb4c25e426d82c6 0x13c37542bf8a26 0x76c153826905ea 0xb0e036816e854f) (w 0x18aa163c3fd07b1 0x14b401542c98d36 0x17f432e85fa8057 0x229c163801a85ab)))) (q (q (q (w 0x71c016814685cf 0x1aa2016c4bb0686 0xc0430f837b06e6 0x2941e082cb177e) (w 0x51e03580d50146 0x1e8c0d68add0975 0x1ed42758b4d0596 0x38c00d42f5806a)) (q (w 0x38e0b4816b0366 0x4053877304c9 0xe7c2c741698506 0xf0c08a85ee85f3) (w 0xa2c2d0850485f7 0x1fe405c825904be 0x4c2185c5af02c6 0x88c34882410042))) (q (q (w 0xc3632986670506 0x72a09fc13f0325 0xec5cb41cb89f6 0x1c5406a8225168e) (w 0xc4e44a8129160a 0xe1c14584f10f79 0x13ec10882bd161a 0xbbc3cb86170b6a)) (q (w 0x7bc0fb83130146 0x1e542f3872902f6 0xf406a41f78252 0x4be14c812e85df) (w 0xb4e21582d30781 0x42218cc4611899 0x2dc3cb431d83ba 0x97c1d8801e866f)))))))) (q (q (q (q (q (q (q (w 0x83415b401f84b2 0x29040ec884484bf 0xa0c3bb433983e6 0x1a4435c83088677) (w 0x15821a1cb2d0a02 0xb421b8c0230a7a 0x1aa40008bbf0d2e 0xd0e27d85010686)) (q (w 0xdd60b182550119 0x1841ccc055144d 0x7c0cb43b18416 0x1f9c2658912803f) (w 0x124446885eb0fae 0x10e410341978b6a 0xece2d483fa840f 0x3342888b191465))) (q (q (w 0x3360518c65085a 0xede131815f0f75 0x21a1dfc44d0ffd 0x28c44eb82ff0916) (w 0x6ca1e5c49105c2 0xaf42e3854d03aa 0xc21e8c5fb0bfa 0x20d425c8185083a)) (q (w 0x372018c5990b36 0x6a0c5c4250316 0x3e00c8015001e 0xf9c2e7864111c2) (w 0x6603982c2802b 0x298a161c2691099 0x1ee42c6839f046e 0x4e428a8a5887a7)))) (q (q (q (w 0xf765b0876c8273 0x16ac23182ab1835 0xfee030873887bf 0xf6a200c1b916b5) (w 0x17f42cd8a99147a 0x3a1edc5a90bf6 0xfc2208c36b0c6a 0x1c406e43ef87de)) (q (w 0x1c61ec808900c6 0x1c41c8838b01b9 0xd74353800e87b3 0x1d4007435d8c12) (w 0x11260ec8afa87e3 0x7bc0ea81ff01d5 0xa7c18e40eb856e 0x113e1348ad4863b))) (q (q (w 0x4223bc46b001d 0x137c4ed85a1081a 0xa64134816304da 0x32402940118c0e) (w 0x14e179816500aa 0xc8c3bc85290a4d 0x82c1fd440d86fa 0x114027801e8417)) (q (w 0x125412a808d035e 0x7b200fc1630b4e 0x57c15680730402 0x30d418140458a9a) (w 0x45a039c1a70552 0x9643fe89b502b2 0x55e0ab8178811b 0x2192039c0730119))))) (q (q (q (q (w 0x1674039408d85ca 0x30f400c88b280e7 0x32c1ef836b0212 0x5c442340198556) (w 0x57e0f2816e82b3 0x5be30f820f0cd5 0x2e3f085a30015 0x2a0d7c1f3134d)) (q (w 0x2e50680cb0b3a 0x7960588929049d 0xa7c0908b3d0579 0xa7c16a42a9849e) (w 0x159c0cc8bca855b 0xe1426d817905fe 0x2e641c341f983f2 0x2c4a16ac33909f6))) (q (q (w 0x94e1c08aa104a6 0x188c24981030c31 0x7cc09382d10d26 0x94c44a817902ee) (w 0xb8c17083810046 0x94e2b283708207 0xb8408185010636 0xe04432830102e6)) (q (w 0x126024815e8207 0x57e5cc8b070ba5 0xd72181ca7f001d 0xaac3b6433994fe) (w 0x175c0e085d286e3 0x182415583388383 0x5cc1e943398b56 0x182c14f8a8087bf)))) (q (q (q (w 0x15c13d43fb8a7e 0x18c1cc405580aa 0x34009801a80af 0x181c374400d802e) (w 0x5e02f87388027 0x13e17b804f0639 0x2e3437880c90729 0xbde07380b90ec6)) (q (w 0x2cc033c06701ed 0x3240ef827b01ba 0x13c1f280e70186 0x8d2027c5a9074a) (w 0xd8c2d283e5013e 0x263c41884970526 0x16a42df81130c0e 0x5a04fc00d074a))) (q (q (w 0x2e34378820d00aa 0x12341b5827b0172 0x179c3b1896f07f2 0x13c00bc3a50b52) (w 0x18344b783da809f 0x13e2f3804f07ce 0x342d4807304b9 0x13c14c82690196)) (q (w 0x5c17b87ae809f 0xe942d4876b0702 0x77c0ba40178ec6 0xf9c259800d0846) (w 0x5e00b804f074a 0x2a039c3a708f5 0x5c027829904d2 0x99a005c00d0766)))))) (q (q (q (q (q (w 0x217c18d40178166 0x27c009404f833e 0x100c0b740138eda 0x1ac06a8705014a) (w 0x8c29783e50172 0x2194046838105b6 0x16a41d2876b0ece 0x4e00987630016)) (q (w 0x1bc4059805f01dd 0x2a3c246810b04f6 0x1dac1c0896f0bb6 0x5c41d285a90bce) (w 0x1d8c00680130016 0x9ec21580668027 0x2a3c453841103d2 0x16a414c80190196))) (q (q (w 0x4e0058013074a 0x26200cc00d0765 0x64009405f8106 0x93c0a189fa8027) (w 0x44403a81450386 0x2d406480c301ce 0xb2c1f2845d12de 0x136c4a482db0de2)) (q (w 0x16a42f3876b10ca 0x2c1e18039074a 0x341d98013001a 0xd9c3b1801306c2) (w 0x22c06a400b8026 0x2e41f382fd0596 0x2c21482db0a42 0x2712005c4630b52)))) (q (q (q (w 0x58c562401398a6 0x2aa41f880888033 0x20e1c6800e80cf 0x19e10d8aa900ce) (w 0x7540ff80cb0375 0x22e2d88297056e 0x18b204fc1631689 0x147c42080dd08c2)) (q (w 0x2cca061c00d0a3a 0x24b423340dd854a 0x5fc2308c4481df 0x34065838d00ea) (w 0x44e29981ae8223 0x50e12081bd0485 0x217c34c82d1069d 0x1a4449e86d3024e))) (q (q (w 0x88c18d82830a82 0x101420385b5033e 0x5be31f80be828b 0x5fe17582950d3d) (w 0x18b203bc46100ed 0x341d5845b00be 0xe2c1c8800e80bf 0x3943048302835f)) (q (w 0x104c1df800e81cb 0x2faa0c6c60f031a 0x84c33041bb8402 0x84e14284f4837b) (w 0x86e16f82e5072d 0x8d60f482670035 0x7a400d8b191389 0x9ee01282d084cf))))) (q (q (q (q (w 0xb1a149c5ad151d 0xbde006839300c6 0xb4413d80a70485 0x111c22684868607) (w 0x27e134809e863b 0xbb400d8a21027d 0x76c0d1845909b2 0x9542d8849502c6)) (q (w 0x68e00682c2827f 0x6a045c2690115 0x106400741db912e 0xccc4ab42c38856) (w 0x1d407383fc85db 0x20600682910102 0x2ac2148c9cd02f1 0x77404c85a30092))) (q (q (w 0x6ce00681b28093 0x21421a7c00d0fa9 0x3446e4363801a 0xe3600688ec86d7) (w 0x25421c8c00d1175 0x345094397801a 0xeae0068a94874f 0x247a1d9c00d1845)) (q (w 0x342bb43bf801a 0xf96006877087b7 0x91a0bec00d02f9 0x3414e4247801a) (w 0x3b600680ec853b 0xf120cac00d0329 0x340e143c5801a 0x3ee00680fa8387)))) (q (q (q (w 0xa9a095c00d0255 0x3407542a7801a 0xf4600683d081d7 0xb9a071c00d01c5) (w 0x3400842e7801a 0xb1e00682c68023 0x632006c00d0559 0x6361f3841f063a)) (q (w 0xaea024c0490211 0xab616081d5069e 0x5e215dc0cb0091 0x3a0aac1550096) (w 0x67400742c1883a 0x17c10a83be87f3 0x15743b3421588b6 0x153c15343bf8f22))) (q (q (w 0x58c60384d9034e 0x69e24a82550b5e 0xf8212ac06305cd 0xcec14642a7821a) (w 0x154c3de8a63014e 0x352146c6810d16 0x154c5b443fd8792 0xf42208c43d0f7a)) (q (w 0x2c021e8c5a70c1a 0x167419781e303d2 0x62c2d38ad7153a 0x97a197c60d0532) (w 0x7a12fc29904d2 0x67455d401f84d2 0x37c15981c4833b 0x71614b821d074e))))))) (q (q (q (q (q (q (w 0x185415e421d857a 0x9a40b181928567 0x10840ef80e4874f 0x20a41b28c2c81cb) (w 0x104e0ea81b286cb 0xd641ed834f18dd 0x151416183c486b3 0x10941d643db937a)) (q (w 0xce21d6c2ab1192 0xcd40f6433988ae 0x6cc10081bb00e2 0xec4036829d0aaa) (w 0x6c0b0840e80e3 0x1a20ddc8a702c3 0x1a6106887b00aa 0x6ea0f6c87b0375))) (q (q (w 0x1dca034c8a700d2 0x16d421a827f0436 0x80617283810a5e 0x25bc40081eb1501) (w 0xdc00d41eb8ede 0x7660ec84cc853b 0x18aa19ac42d0e09 0x6e462043b1807e)) (q (w 0x107e0fd8bac881f 0x1a9457089490216 0x2da4339881d0c42 0x108e33786710c46) (w 0x12845c681fb0ad1 0x19d41c0830112ba 0x9a4185442b8c3a 0xbec21c876d0f52)))) (q (q (q (w 0x8421583d4888f 0x113612080a5047e 0x124c2c78a890745 0x27721d1c1310ca2) (w 0x15a42c781fb1512 0x2e3416684a1093e 0x11344a482ff007a 0x90401080a50746)) (q (w 0x108c2de8223047e 0x10ec2f443a38702 0x101c146444d8a62 0x10e45ac844716ce) (w 0x108c2de844d0746 0xdf4184428d8702 0x8fc010862907aa 0x2ec2010c241014a))) (q (q (w 0x16d411f89490942 0x119c21a843b0b0e 0xa342998489034a 0x1a7c4f4428d8702) (w 0x1db21bec3810c3a 0x1e0a0dec335037a 0xcd63c28761034e 0x13fc25241bd837a)) (q (w 0xbfc01e80d7037a 0x29c13f844706fa 0x8fc12285870b16 0x1d0c2988c7b0af2) (w 0x2522146c381051a 0x107c180437d804a 0x195406c86770216 0x14cc1c081310cb2))))) (q (q (q (q (w 0xe8e121837d0a62 0x3544a4809512d9 0x90c1be85330856 0xbbe17782fe86fb) (w 0x9cc40e837d0745 0x111c59985bd04e2 0xe04177828d0802 0x6d418042738a66)) (q (w 0x16d41418b69103a 0x1004299853104e6 0x143a0dac381051a 0x161c121896911aa) (w 0x12240d284350876 0x119c1c084011666 0x6945b44273854a 0x9cc1bec5b50fde))) (q (q (w 0xa3420081b5054a 0x2b8403941b58702 0x126c2b442738702 0x24c33d858f03f6) (w 0x6f44a482cd0d4a 0x2e8440e82730216 0x111c59985bd04e2 0x6d411c83810802)) (q (w 0x24e2988533051a 0x2da440e82110fed 0x14c404985b50506 0xe0414684010a66) (w 0x1a1446a8a088127 0x100459982890912 0x119c152837d0702 0xe0414684010126)))) (q (q (q (w 0x6d630b82ac8127 0x7ee13481bd8b96 0x7ec223809f0f11 0x24e04987a70ed6) (w 0x4fe0d38269027d 0x1edc08a809f0f19 0x1dbc3d58269037a 0xb9417f40938126)) (q (w 0x6c421a8020822b 0x108c2de82231182 0x4542958743005e 0x2da454d40218702) (w 0x1d0c01082a51666 0x861c0852b005e 0x9a4362808b0f11 0x382010c0210ed6))) (q (q (w 0x9a40de87b70116 0x8604980210ede 0x9a40da809f078d 0x24e01087630f22) (w 0x10c40a883e3022d 0x15b4065892304b2 0xf1c070c52b052e 0x1e020d3c2690f2a)) (q (w 0x1e5a070c27901c2 0x1e5413480e1034e 0x843b187990126 0x3c07a82b68043) (w 0xa4c06484610102 0x1bc42168841072a 0x24e1ad83a503f2 0x185c1c681f90de1)))))) (q (q (q (q (q (w 0x840b887670126 0x29240d5884e8127 0x2661d2809881c3 0x20743518c030285) (w 0xbbc298897d05d6 0x106c193870501de 0x264218846114ae 0xe0443282db1292)) (q (w 0x2cca077c2fb0226 0x168c0f140f59742 0x1bc00d83b9034f 0x1bd414b88a7085a) (w 0xbec07783e90f0a 0x38408589490596 0x6ae04082bc81df 0x50a0dac2970196))) (q (q (w 0x7a440e81e30442 0xc9c1e0897d0146 0x1e2c1ab8b590806 0x198414b81b507d2) (w 0x38407786170f52 0x8408989490596 0x5a421740938126 0x10145b482d501c3)) (q (w 0x44c4a48a570f7a 0x16d410883810046 0x1fda077c8650be6 0x3bc21a82d501c2) (w 0x16d401182110be6 0x25241c088650126 0xd32049c0210226 0x2194524884f15c2)))) (q (q (q (w 0x3be049876e81c3 0x18c4ab8333058d 0x10b41ca800f03c6 0x1c0c04c884108c2) (w 0xbec085878d12de 0x219416d87b701c2 0x6d438141138f56 0xb6c04c8431142a)) (q (w 0x40c3c6416990ca 0x44c2e5861702d2 0x24e010809301de 0x28b4077c03d02fd) (w 0x10b44e282cb05fa 0x1e2406c80d70146 0x30c0cc4113816e 0x5ac2d0895709ba))) (q (q (w 0x225c13382f303c6 0x42c37f842d052e 0x1e242d6876b0226 0x44e3d387b3016e) (w 0x5dc16b823d04f9 0x257401b81890036 0x29444983c3074a 0x10e41ff416981b2)) (q (w 0x12540b4817f8f12 0x35c05282af0f3e 0x1ad20c4c89301b2 0x32c09387890872) (w 0x7bc040817b0172 0x62408586ff16c2 0x172c30b876b114e 0x24c3d387b50226))))) (q (q (q (q (w 0x16ec4be40938042 0x219416f88c114ae 0x252429584670652 0x88c152893c8227) (w 0x44c21a87f70a1e 0x14ac23387430652 0xb7c1c0852f1292 0xbb418a411390ca)) (q (w 0x3a422f82e70313 0x25bc1518101001e 0x2714040806d0ede 0x225c1d287f50036) (w 0x1c0c420806f085a 0x42c089878d0f6e 0x219417082db01c2 0x802037c9490596))) (q (q (w 0x242c1a88b6904e2 0x8c29788651536 0xc7c13d40e98702 0x17c34b8177001e) (w 0x2ea426381ef0546 0xc6c2b0856902e2 0xd425e84f9071a 0x1e8c08283a50e06)) (q (w 0x2d3430b80e90f1a 0xb84165806f0b96 0x21941c0894905b6 0x8404984bf04d6) (w 0xbf4172895c80df 0x28c05289c50596 0x3a644980d901ae 0x18c0218189058d)))) (q (q (q (w 0x1184036800f1156 0xa5c040804904ce 0x229c0658841085a 0x3a408586ff0087) (w 0x12fc05b8789085a 0x118407340638ed6 0x12fc1e1804901d2 0xa5c0bf80d70172)) (q (w 0x6d43b540498ed6 0x10e42a483d28103 0x1bfc04087891202 0x185c3d980490216) (w 0x1bc3da894f00c6 0x78a024c0210126 0xe54061829712ae 0x1d8c0fb878f085a))) (q (q (w 0x1e441e381f90dee 0x1e6401087970f2a 0x12fc02140638092 0xf1c3b184db0dee) (w 0x1e5c03181f70f1e 0x8402487950f32 0x125445381688087 0x36405282af0f1e)) (q (w 0x1d8c3c880d71126 0xc2411d82f880c7 0x1e741f08b970d5e 0xabc031878106ae) (w 0x224c06c80d7014a 0x6aa031c5b50422 0x1bda037c6f7052e 0x1e543b1826f036a))))))))) (q (q (q (q (q (q (q (q (w 0x18941d881768103 0x175c337823d0d32 0x19e45fd4093841e 0xcec5af40c383e6) (w 0x35405c806e81d3 0x24c4318b0680df 0x1bc05380a501a2 0x9bc040878106ae)) (q (w 0x9fc031876303ee 0x1e542da80c30422 0x2174406834280c7 0x10c415d878106ae) (w 0x242c3b182810516 0x18c25f852b1536 0x172c2da86170186 0x1243ca87990086))) (q (q (w 0x29843b640218042 0x2c00885ee8087 0xdd43d040118086 0x1cc191840d05b6) (w 0x58c1c0884f051e 0x12412f856a8093 0x16ac00887a90f16 0x46010800b0086)) (q (w 0x3092021c00b0ec1 0x1c2024cb8d0792 0x225c1ca805502ca 0x77c02486f100c7) (w 0x10c401080430ece 0x10e42784031492 0x152031c1df00c5 0xd8c1058061029e)))) (q (q (q (w 0x39c2a5846b0c02 0xa7c2d3804500c6 0x42c21887670de2 0x30a2022c0210086) (w 0x834031839500ae 0x295c20187670de2 0x10c0858021008a 0xb2c060819c8087)) (q (w 0xd143b48175001e 0x1e14458816303be 0x7b2022c00b0bce 0xeea02bc6fb04d2) (w 0x31c2d1806383d2 0x15c037c25104da 0x2c1f480450092 0x292459b80430042))) (q (q (w 0x4442784050806 0x11613480688023 0x9a407540498df6 0x15e23682ab0b56) (w 0x15c52b840300dd 0x8400583e90092 0x4408580430702 0x97c4e9806e8023)) (q (w 0x1dac010800b07d2 0x42c12f86fe8087 0x443d3876b0086 0x17bc3d440118042) (w 0x152c1de88908087 0x51c06a80e70146 0x219421884330792 0xfe202bc9490596))))) (q (q (q (q (w 0x7a406381e308d6 0x15c52b84030782 0x1e2c3b682ab03be 0x3842b5804314c2) (w 0xb2c010800b07d2 0x149410740579292 0x40c3b040698676 0xee40d381e880df)) (q (w 0x7a41de40718782 0x11942a5833f1122 0xaac24a807101ce 0x1bc08187850f06) (w 0x252416580570396 0x8400583e90bce 0x29458840578022 0x36459b879d07fe))) (q (q (w 0x49c5be406f9126 0xbfc531830905c6 0x11b42388407080a 0x39a040c06f02e6) (w 0x28c1e083bd1896 0xbfc16583c901aa 0x306218846f0602 0x70c4fd805b0111)) (q (w 0x11942358075018e 0x954007405b853e 0xdbc02d82c302ea 0x1dac04080c108e6) (w 0x77c037810b0dfe 0x1e9c3c482fb0f66 0x2c1f4801100ae 0x29843c540118042)))) (q (q (q (w 0xe045a880578016 0x1e22044c0110042 0x84005808904ee 0x162c2e883d48113) (w 0x294401587430fae 0x101445882df0a5a 0x45459b8a49109e 0x1143b0402b8702)) (q (w 0x1e24015810b0dea 0x1bfc022876a8057 0xac1708c2516a6 0x8400585e70112) (w 0x21943d9402b8022 0x15e02b80b705c2 0xe00180bf00d5 0xc14203844514ad))) (q (q (w 0x1afc34d800305a2 0x1a433386710c7a 0x252429782df0596 0x219401181cb011a) (w 0xf7a011c7890702 0x1bc17f837908de 0xac02b802305c2 0x2c1f485e70022)) (q (w 0x21fc2b140118042 0xba4218847d0a52 0x1e3c05c84fb00d6 0x9a400f829904b2) (w 0x2c1e387970f02 0x843ca876302c6 0x11da00fc0110f22 0x2e404282d3053e)))))) (q (q (q (q (q (w 0x1bdc06c80d70146 0xf1c3cb81cb0f1e 0xdcc17f40238016 0x9ec5bb402b85ba) (w 0xbfc49c82e30a02 0x196c32486950602 0x1c202bc6470d66 0xdbc02d82c318a6)) (q (w 0x179c08681df00ae 0x1bdc3c787910f2a 0x8c0e587630532 0xfa41e3879704de) (w 0x2c3c0801f0056 0x7e00887950042 0x1bdc10682691345 0xf1c3b182e1117e))) (q (q (w 0x8e3ca800b0f02 0x15e1708aeb0f8d 0x440108023003d 0x240c1cf842e8047) (w 0x5d40c2407180d6 0xa64023848f00b6 0x10c403880b903be 0x1e3c1b7837b07a6)) (q (w 0x72c01582ff0596 0x1d8c011826b09d6 0x12fc17088bf0dee 0x1e041e38797003e) (w 0x2c1f480110f2a 0x101413040118042 0x862d685e2803f 0xdcc06b80ef01b1)))) (q (q (q (w 0x1bf428d82c08047 0xf9c28c87a90966 0x28c3614047874a 0x1fa41d283e701a6) (w 0x241c214405b8042 0x14643d485ad08a2 0xdbc023408587ce 0x2160088047810a)) (q (w 0x214044c1d10f15 0x10c443a40858022 0x14cc0d287e706de 0xf9c02d408d8b6a) (w 0xb6c214405b874a 0x1ef40868431117e 0x11a43378b690c9a 0xc3447583548183))) (q (q (w 0xa0c034899f0596 0x16d413f808d0182 0xf9c234805b0042 0x16c04f876e80b7) (w 0x246202dc469077e 0xa5c27d86f510fe 0x1d8419a8269008a 0x22c3b3405b80b6)) (q (w 0x21402d801080d3 0x236051834080b7 0x28c052888b0125 0x27e1d2806b01aa) (w 0x22bc210831d08a5 0x9fc010809f0172 0xf9c0e585b50186 0x86042805b0022))))) (q (q (q (q (w 0x108444f831d02f9 0x843d587a307ce 0x21402d83e70396 0x8ec1f740218022) (w 0x18ac01f840902ee 0x1a5c356861f0d7a 0x24c052866b0cde 0xfe052821104fe)) (q (w 0xb2c17e80230601 0xc6c09084f90976 0x1e0c01f84950d22 0x36406b80a5055e) (w 0x2d7a011c7851126 0x143f3409f84fe 0x1b5c2f98559006e 0xb2c16b82fd0602))) (q (q (w 0x4843c184950976 0x88c348831b1282 0x2940d6809f0506 0x7e445380e90146) (w 0x9fc06180230ec2 0x1e3421087850b6a 0x44234805b0042 0x41c40f4021810a)) (q (w 0x74c1a4837306f6 0x6fc1224023805e 0xc7443a405b826e 0x28c25487a10842) (w 0x6dc207836f00b6 0x2161f3852b0e86 0x161c1118b690bd5 0x8c29580dd0482)))) (q (q (q (w 0x12a4281402388d2 0x21401180a308d2 0x8e01080110112 0x1dba02dc40f00b5) (w 0x4401187b7043e 0x1f6c10d83108047 0x14ac2da85f71216 0xb944ae80d6810b)) (q (w 0x164c1418b690bfe 0x36405380a5010a 0x16d413f890b1536 0xe0018130813f) (w 0x192432386530c76 0x162c172810d0486 0xbc26585ff070a 0x16d413f8a9b16d2))) (q (q (w 0x27c295828109f6 0xb9429c40c18676 0x2da401785ff070a 0x29404285930506) (w 0x9fc04f80c1014e 0xbe54d890b0b6a 0x27e05c84510905 0x96412e81dd022d)) (q (w 0x16c413480cb0212 0x114425f876f12de 0x11a4011802f0f1a 0x16a017c0210022) (w 0xcec5b4405b8a56 0x2141f680928183 0x30c06080a7014a 0x2a6c48585b504fe))))))) (q (q (q (q (q (q (w 0xaec3b74085969a 0x1e3425f896f08a2 0x11a40178023010a 0xf42010c0210022) (w 0xb2011c457053e 0x314c0d78b09083a 0x18340fa800d0316 0x1d82006c4950b4e)) (q (w 0x840058421065e 0x8400587850022 0x2c3ee878a805b 0x211c1348760805f) (w 0x6bc54e40858016 0x1e0c1af86f50183 0x10840ef8085169a 0x84016800b005e))) (q (q (w 0x31cc16240218022 0xf0c021876d052e 0x187a016c02105f6 0x2042017c65f101e) (w 0x2d8c06a80bb03f2 0x11a4021802d01b2 0xb601083c30022 0x2da2042c0b70f6d)) (q (w 0x9041a485eb054a 0x242402d858b0b06 0x11a401680850a56 0x2e12016c0210022) (w 0x22fc00e80d50422 0x9a420880490376 0x1eac3b385b50742 0x2cb40af401d8676)))) (q (q (q (w 0xe1445f81a50422 0x1c4423a40498b6a 0xe641ec80610896 0x8341ca805500da) (w 0x15621088970de2 0xadc11781ff0825 0x58c134829704b6 0x12402a805b8b5e)) (q (w 0x11a41ab83a10822 0x16c3b740498676 0x7600e804900ab 0x2ea4086897302f1) (w 0x2ec017864b0cd6 0x3641098b6301aa 0x7619d8469003a 0x2a6c1d085ff16d1))) (q (q (w 0x11438140498676 0x22fc024806d8ede 0x261a063c01d05c2 0xb2c25c8b5f091e) (w 0x84c13580350f46 0x1242758b4d01b2 0x12fc17088bf018e 0x11a4016833b003a)) (q (w 0x2e0200ec0210022 0x1c041858385087a 0x4fc02282690f42 0xd5c05280a70eda) (w 0xe52016c3c30086 0x116052802f006e 0x12632280db0491 0x4a431586af00fd))))) (q (q (q (q (w 0x16f41118b970d36 0x1243ce83e101ae 0x192c35d810d0816 0xb40fc8701008a) (w 0x10c1ab80a5014e 0x11a417d84210786 0x840088085003a 0x309c39682c8805b)) (q (w 0xb4170852b182e 0x740538021010a 0x1aa43c382fc805b 0x2f41324045885e) (w 0x16d413f88630822 0x1fe10880448093 0x16d40248211050e 0x1ac41f7404986ae))) (q (q (w 0x1fc01f89910446 0xd5c05280a70126 0x16d410880c304fe 0xba42788386807f) (w 0x84401f84fb055e 0x29405380490186 0x1eaa01fc3570b6a 0x94a024c03f00aa)) (q (w 0x1142dc837b0a02 0xada02ac02b00fe 0x115430181c302e2 0xb5c6298c7700ea) (w 0x6bc0d680fb0976 0x136c381805507d6 0x29c05187a3092a 0x10843d58035014a)))) (q (q (q (w 0x74016803f0092 0xfe00884690042 0x251c3fb83ed05d1 0x4b4157815b0506) (w 0x250409484fb0e52 0x29c024802b007e 0x11a4010802d014a 0x1fa01fc01d0022)) (q (w 0x16d41ab8c17101a 0xb8445f806d0093 0x1b6092862a80ab 0x12421082f500a9) (w 0x29c052802d007e 0x84008801d0146 0xb638a8b96803b 0xfe05b844f0ed9))) (q (q (w 0x44210832f0ed9 0x7405b83c30086 0x10c410240498042 0xbfc1b7837b07a6) (w 0x124170803f0056 0x8400e80110842 0x113c0118766807f 0x1265e882408047)) (q (w 0x8e00e80230021 0x7401181590021 0x136c590879a80ab 0x15419786fb1262) (w 0x4400e80230842 0x1d9c0fa80c080ab 0x5c41c8407f8842 0x107454e40c18c1a)))))) (q (q (q (q (q (w 0x7d414c81af0316 0x183402a807f0182 0x8e008801d0046 0x15a02ac44f0de1) (w 0x179c14f81eb0172 0x18340108023097e 0x8340978011003a 0x4400e860d00aa)) (q (w 0x8401182e1117e 0x83c1b4891c80ab 0x221c13f85590abe 0xf4c22185b70406) (w 0x13ac01582ff06f6 0x8c170885d00aa 0x8400e85e7007e 0x1daa00ec01108d2))) (q (q (w 0xdfc0314021843e 0x1dac1f383a50842 0x8e00e80110f4e 0x2da43de83170fdd) (w 0x1e9c02d876a807f 0x15243544055803a 0x10442a9843f0792 0x341d640578cd6)) (q (w 0x18344008457084a 0xbc14b80570f6a 0xc4c05c80bb0f3e 0x2d8c19d821301aa) (w 0x2dc3d9876b0f4e 0x8ec0a98004801b 0x10fc0bd8179047a 0x16d405285531336)))) (q (q (q (w 0xcac4c886d2800b 0x24c01f831b0a82 0x142da80a5014e 0x1a4456d86b4805f) (w 0xbc09482af02b6 0x29405380050542 0x1419787b4800b 0x1e9c234800d0842)) (q (w 0x15405b87b30ed6 0x7400880230f12 0x8e04f80d4801b 0x443c4802f811a) (w 0x17fc3f74055803a 0x15241d088d10fee 0xcec170814d101a 0x16e227876a80af))) (q (q (w 0x16341078ad3032d 0x29c5b88b07008a 0x20342a480570612 0x11642e82e1029a) (w 0x1ecc022805b0f69 0x442348055016e 0x4202ac00d003a 0x2b5a010c01d0042)) (q (w 0x1ed42d5879f0062 0x15c3b583130596 0x84c011878909d6 0x8e3d984bf04d6) (w 0x1b40384031811a 0xbfc1e5848b0642 0x1e2448084eb008a 0x11a401180a70062))))) (q (q (q (q (w 0x3402a80210f66 0x1ea2006c011003a 0xf94380401187ca 0x105c041882e803b) (w 0x18444fa8359069e 0x85c131861102ba 0x42c1c181a88043 0xe942d683ae8047)) (q (w 0x1e2c5798661142a 0xf94018c07b0f2e 0x21ec0ed4055801a 0x27b402982c300b7) (w 0x74010878b00a7 0x46006801100aa 0x155c30a80150139 0x1e12008c00d0022))) (q (q (w 0x1e3200ac7ab0016 0x2c3b7401d89aa 0x73417e40218ec2 0x63c007405581ae) (w 0xedc16181b3015e 0x18e12b84950272 0x1c63db800b0f15 0x10c3b681631101)) (q (w 0x68c3b6407b8786 0xbec03d879700ff 0x341e1804304c6 0x15d428b407b8022) (w 0x13643e5859906e2 0x14fc3b681630032 0x10c13187b70b4e 0x4417d807b0786)))) (q (q (q (w 0xf940064011801a 0x225444984148033 0x5b203dc1290af2 0xbac03b80370132) (w 0x245426b86a10a86 0xb6c1a383790d52 0x314c17e830107d6 0xb0c00b81850596)) (q (w 0x3412b849509c6 0x1e2c3cb87a90b5a 0x2e5a041c0110032 0x88411b8097053a) (w 0x1db44f688a7062a 0x225409481510af2 0xc438080830f42 0x1ea43c58011001a))) (q (q (w 0x18541b540318032 0xa5c10e408382e2 0x6427e8030811b 0xc618380cc8033) (w 0x8c405680e30141 0x6c28a80b90752 0x49c4468a590d6a 0x5440b581770242)) (q (w 0x155c24a84e31102 0x1ac35a40938872 0x2f4068802c80d7 0x1e84094807b00d6) (w 0x10e415a876d0126 0xb61e180430aae 0x23203dc0830019 0xf141ee40838172)))))))) (q (q (q (q (q (q (w 0x108404180d50146 0x16bc01687970c2a 0x1e5c03d83c30086 0x4417d800d005a) (w 0xc1c1b5402d8032 0x1ee006855702e2 0x167444a81511685 0x2eec3d084310b32)) (q (w 0xc1c1b8812b07ae 0x1ec3db853f0aae 0xf0c0218011001a 0x4600c82fb005a) (w 0x17200cc5ad00c5 0x3c4052802d95d2 0xcec348831b041e 0x16d41bb82830446))) (q (q (w 0xa142848b4e8087 0x1b6c505833080bb 0xb0c4f686f080c7 0xdc01e8065184a) (w 0x294031861f01ae 0x73c06c80a3014e 0x2cdc1bb8043007e 0x643b2805d0b6a)) (q (w 0x1bc200cc7610aae 0x1d8c00c810b00a6 0x4400687670ec2 0xf603487848033) (w 0x7240c980290375 0x58c131821704d2 0x660068019007a 0x61403b829303b5)))) (q (q (q (w 0x125427182c3002e 0xfa014c3a504ae 0xa8409487290d22 0x266c5e78178807b) (w 0x51410740438b6a 0x18e02182a1007e 0xc6c09084f914b1 0xf401f878f0d22)) (q (w 0x18c3c880430542 0x34008803d8aae 0x3404d80198032 0x342ab809c80c7) (w 0x6600c806300cb 0xaca031c09b0019 0x1a630a857f14e2 0x60c033841900b5))) (q (q (w 0xd941cd8165056e 0x14a4378828b0172 0x85c50a87bd00d6 0x1d8c131843915de) (w 0x4400685570ece 0x16e00c83c30bce 0xfe1d0833b007d 0xe241c781a1001d)) (q (w 0x85c13180a300d2 0xdbc1fe82fe80cf 0x19c01f855300d2 0x16c3b38263042e) (w 0x64008800d0aae 0x3410b811c80b7 0x1401f405b80b6 0x16c01e84690086))))) (q (q (q (q (w 0x342ab80190022 0x1e340298702800b 0xe940118217137a 0x662ab801d0b5a) (w 0x2c00c809b0f31 0x1e8a00cc557003a 0xe9401480230236 0x155c00e800b0b5a)) (q (w 0x18c3cc40198032 0x155c00e800b0032 0x1400a8011001a 0x1e040058798802b) (w 0x1dbc01a83a68033 0x1eac13182170f56 0x3410b89bc8053 0xa6002800d0052))) (q (q (w 0x6a01ec45701c9 0x229c37d803f85ee 0x43c00782c302ea 0x182c2a287670216) (w 0x10e3d5879100de 0xeca029c1290231 0x1454301801b02d6 0x12542718a59111a)) (q (w 0x83c45380530f46 0x1bc040876f0216 0x16e2ab8799006a 0xb9a031c1710a8d) (w 0x3c16181750726 0x9c2a286f90082 0x14fc2d382ab1106 0x42c1078053001a)))) (q (q (q (w 0x18c14d806f0102 0xf0c1f4804300b6 0xa42ab8005002a 0x1d9a008c00d0022) (w 0x180a00ac7ab0672 0x2d841e281c50166 0x1dbc30a85af0842 0x34008801507f6)) (q (w 0x22c3b64005800a 0x4600683e50f16 0xde428381150005 0x1ef41e68a091092) (w 0x2da431386550fde 0xe8419d866f0cd6 0x2bc1f885548007 0x145442481b30806))) (q (q (w 0x86415f84b709f2 0x124414584310eca 0xcc3f787e7091e 0x48400181cf0a6e) (w 0x5661886f10b6a 0x19bc313816f01a9 0x15e4121858b0066 0x9a400a8760804f)) (q (w 0x14dc3f7828b056e 0x85c2da80270006 0x141d0833b001a 0xb940c340038022) (w 0x19bc5b486250f7a 0x17fc21a821a802b 0x79c29b87ef0fce 0xb402740278b6a)))))) (q (q (q (q (w 0x1a4418d820f080a 0x10bc17e40298446 0x17456684050436 0x16d40f380a70362) (w 0x6c40138029002a 0x16d40f380a5014e 0x140088003002b 0x1d8a001c00d0aae)) (q (w 0xe00187810116 0x34001809b00c9 0x7404580208007 0xe00680030aae) (w 0x189417288130c55 0xb9431540118d32 0xb634c8625004f 0x50a008c0110cdd))) (q (q (w 0x23fc594858d03ae 0xb8402b8439107e 0xcdc05b807e8067 0xce02b80330083) (w 0x290c3e3853509ed 0x203442e8439040e 0x10c02280408087 0xd6c3b640338066)) (q (w 0x1044b782328083 0x10e1e18557060e 0x252c120846d1871 0x11bc61c8242809f) (w 0xb8417e82ff004a 0x195c34c862a80af 0x240c01d844880b7 0x162c2c688d9099a)))) (q (q (w 0xee17081310486 0x13c02b805b050a 0x155c021833b0796 0x10e06c803305c2) (w 0x162c46c84490999 0x941228243050a 0xcec170800105fa 0xa140b380488003)) (w 0xf2c000805b0076 0xc2e10676 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,311998672964313377541160501268),(1,5771796520),(2,835637),(3,220453289377796),(4,120960776290356),(5,2089175),(6,1966133),(7,14631420108),(8,31131979884579025819156484),(9,8449599697538193670292),(10,314474553042884143590731587605),(11,125908847091845),(12,123153758814294),(13,9798992004),(14,117656200806486),(15,563012082338586711),(16,12214845526),(17,1108003719926784017),(19,1459222910827814916),(20,2535578528344883045132975680692242),(21,7584014415),(22,1824014480644915204),(23,1843415),(24,9335137938084784373781),(25,8891902657311367667752),(26,17047003262),(28,1026874047126208553),(30,17114734817),(31,8892321548155766317188),(32,14362787964),(33,72841581097957588111523860),(34,4686036001306939416629),(35,123709487546470),(37,69825900978223),(40,1459221260285812740),(41,37783064388525124407861264),(42,387346953496838148),(44,11006279720),(47,8486488680434570231953),(54,450407796190666756),(56,138546921832534),(57,4575229423429523963936),(60,68727664672845),(66,139646433460311),(67,311994743623349229471994052612),(68,123709420437590),(72,563017030140936269),(75,118211325599877),(77,16175079639),(84,38085295888482371839246382),(85,1148539960636350516),(88,10000310324),(90,1220660),(91,2072663),(97,572024230469034025),(98,1080982120351064196),(110,4686031501553253597228),(118,139104396026033),(122,4686031492757160575020),(124,21103583771368225432713768973826670598),(126,16980517093),(127,12415565864),(136,1085485721589309585),(143,68727664648261),(153,16912449588),(154,95118829191208),(155,29140346839060),(157,90718635196456),(158,125905154768936),(160,125905692565556),(164,139103321915444),(165,1026915284114505769),(170,69825900961833),(171,56628070391815),(173,8389435469),(176,828762946549088296),(177,127005875298344),(185,6510272591),(192,572025879736918108),(198,1139543212245655767),(200,6789194543930004275240),(202,1107986125191168052),(205,101167016222772),(208,1794196),(217,12483674284),(224,68727664771117),(225,122057670140046),(234,11879686184),(236,499956190064197679),(239,2089179),(240,15101255732),(242,120958225522740),(255,11879702568),(257,563009333156831302),(260,8117233995004431229007),(263,68725651234869),(265,562979093499682836),(266,72846267120461842346066065),(267,16174686248),(269,3800434644936837996565),(271,16980385975),(275,1819488887564034066),(276,12282388532),(277,12550823988),(278,16980049972),(282,8855468600655961276550),(283,29140413915141),(291,125906900672564),(293,101167016345652),(294,828760198978109492),(295,97867541938228),(308,12416639016),(328,33852062978711942066389008),(330,216057591799814),(339,15090733741769492963344),(340,9445881481510737313833),(342,17181376552),(346,6308945939),(349,8486502191233922162729),(353,1810638),(359,4686035995257410584622),(361,125908578574484),(364,53332555628577),(385,11953940561512599298098),(387,141295700902000),(391,13758529681),(393,454892702375682068),(396,968387732090044561),(406,6510207046),(411,123153624596567),(412,140203907621047),(413,68723436593172),(414,12416639028),(421,8523849807),(423,1564844),(430,9408947495606456778942),(432,14429904948),(435,1499188),(440,140204645539964),(458,120956010938481),(459,12483698833),(469,12349472940),(474,572025878461775924),(482,132505916547220),(487,4686035996356586618924),(489,31133308234818612279812137),(493,17114734740),(498,2072817),(506,302088200883787143912926838834),(507,2555863417153749640113457493278761),(531,101164264759348),(539,14429610036),(545,4649011904371877331020),(558,120960709066804),(565,1148531717184864401),(572,12282265652),(581,56630687965263),(593,125359091236916),(595,125358822285364),(599,17181941812),(615,12349235252),(616,7932928714642998607924),(617,139102650925108),(621,125901665017873),(629,6912925764),(632,68726725271643),(641,138546787385430),(646,504463087085592613),(657,13429734148748914237484),(669,59926940852265),(672,110016861775403971802210345),(674,17114734799),(700,3557064723),(701,314474553411792001818159595581),(719,13221372001),(770,16980385901),(780,213856219611140),(789,178127595159556),(799,56631425687559),(801,3350807),(807,3350817),(823,222105241501740),(830,3350833),(844,3318085),(850,222657145061452),(853,1801492083522560018),(864,3318111),(914,572025878663061551),(918,224853684822022),(953,18135842856281025699545094),(988,56631157776466),(990,69827377741886),(995,56631157776406),(1005,3542202753600629358668),(1015,69827377872958),(1027,15053106167432971141196),(1029,56627600588807),(1030,69825901322327),(1033,56631627087879),(1046,33854018585810625662386222),(1049,31131979875570177766735876),(1060,69827377856604),(1068,1144011620587798544),(1070,6912925715),(1071,33853944789827131569438764),(1074,7584096326),(1083,1062946280693858449),(1098,55528894308390),(1107,1499283),(1116,495452589698629654),(1131,572019281996062758),(1144,68726725288027),(1153,56630687973398),(1165,8523251547150365376647),(1182,454896551270432809),(1188,7584096324),(1191,69825901371471),(1198,387322213545590788),(1207,1564798),(1211,59380540940324),(1218,6241755204),(1225,17181958320),(1231,572025879736918076),(1250,120960709066900),(1254,4132331908230449299472),(1265,2662705),(1276,11732701255109542625326),(1282,33853944789819433645621292),(1321,463926292795170823),(1357,572025879736934462),(1367,1153045214564941905),(1392,6510190624),(1399,572025879535558743),(1411,432396697558696012),(1414,572024230469533775),(1421,572025878663061566),(1432,140752589668560),(1433,558479892791279660),(1434,4685981960860659916841),(1460,34638508965932),(1479,441397847553171506),(1488,69825297096763),(1526,14462711280079942778886),(1556,140202699489462),(1560,6509723665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2741805 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xcdc04283390081 0xf0c2ab80010086 0x76405440018066 0x22e42c4839f06a6) (w 0x9617087c71206 0x2f4036829517d9 0xcc00080a7004a 0x3400182e10aae)) (q (w 0x4dc5994001800a 0x5ec12282230096 0x2e3a001c127046e 0x48c06e8b330982) (w 0x8942bc80950482 0x55406a800312ba 0x131c3f7400385ca 0x84c4e68b6902f2))) (q (q (w 0x30c40aa80030676 0x162c5d082408067 0xee0ab863f139a 0xee01d80f50ee5) (w 0x10e091813702f5 0x11bc01d833b079d 0x364618803305fe 0xce0aa804301aa)) (q (w 0x1dcc120858b0c7d 0x43403e81788077 0x1a6c2c7864f0986 0x8dc3ed805107e6) (w 0x14d411182751742 0xc4c06c80dd1666 0x10c0aa803b0066 0xbf417f832101aa)))) (q (q (q (w 0x281427840038006 0x1b0429a8441060a 0x19bc5b485ed0bd6 0xec00182830b6a) (w 0x3540aa83130066 0x25c01f40038086 0x17c45382c3001e 0x1c0c42c80210222)) (q (w 0x7400584bf1862 0xaea019c5570006 0x1e64010896f08a2 0x12fc00e800b0066) (w 0x1400685570006 0x278c0fe40038002 0xe0c0ab88130606 0x88c039895d00aa))) (q (q (w 0x55406b801115c2 0x20cc1484011929e 0x17a4355858e8067 0x7f40bc84c7098a) (w 0xb9414a80070cea 0x55401985bd0446 0x55a003c0a7014a 0x1a6c30c867d03fa)) (q (w 0x2e8449e862b0d26 0x88c00382ff08de 0x54008810b0066 0x1e0aa80a5014e) (w 0x20cc33788950059 0x140a008c0a5014e 0x1e2ab800707ca 0x1b4c30c8699004d))))) (q (q (q (q (w 0x83c49e85410d9e 0x4411180070506 0x55405280a70aae 0x18ac26389f8800f) (w 0x8fc34d86890b0e 0x25dc0dc872d052a 0x14ec0bd880b02ee 0x29c003819f0246)) (q (w 0xc4038400782aa 0x86c19640118aae 0x83c20384050052 0x4c3d14015814a) (w 0x85400a80530586 0x1c0c00880cb0222 0x1e6401085b10046 0x74005809b074a))) (q (q (w 0x1c05184bf0aae 0x4002800d0006 0xcdc30a8b308007 0x10c41b78439008a) (w 0x122c275832107a6 0xd72003c2e105fe 0x16ac05b841d06e2 0x1041838085155e)) (q (w 0x2e1e18557066e 0x281432781f1054d 0x143436a817b0676 0x155c00582030a46) (w 0xc4c22180430642 0x10c406c804308de 0x122c275832107a6 0x2e00382e105fe)))) (q (q (q (w 0x2c053808700d9 0x122c1908007004a 0xc17084eb05fe 0x342ab80050002) (w 0x1e3c10f87a08003 0x1604487808007 0x101c4034007816e 0x684187800e8017)) (q (w 0x409e8058801b 0x10841e282bc8023 0x5600081328027 0x400a80ff0459) (w 0x340648318803b 0x10b405a8437046a 0x3f400a40238002 0x134c2cf876a804b))) (q (q (w 0x54012800106ce 0xcf412382b8804f 0x6343b1861101da 0xa60008015004e) (w 0xac426d80230ded 0x78411684af0f2a 0x9c00e80150002 0x2d41e0401d8052)) (q (w 0xfa44a482cb085a 0x74012878908d2 0x140008015016e 0x1600a80b7003a) (w 0x430a80b50025 0x7600080588027 0x1841b6854f0365 0xe2c03a80df05e2)))))) (q (q (q (q (q (w 0x3cc1ca80f708aa 0x405a8421001a 0x9630689928047 0x9e583811f1309) (w 0xc9403c4029859e 0x16d442481c110be 0xc61458012805b 0xe5a013c0270059)) (q (w 0x183401282a90456 0xce0008366804b 0x190c00d8037017d 0x14201800b002e) (w 0x2e0008761086e 0xd2c1da84350059 0x23c00540178002 0x5c1a580d901ae))) (q (q (w 0xb6400284990042 0x5c20189c50596 0x1401087610932 0x21da005c001016a) (w 0x21241a784f90282 0x11840e18403057a 0xb2c006807508ba 0x136c4a486170de2)) (q (w 0x172c05a800b0aae 0x4401085e70ec2 0x2e00080050ec6 0xe7411387b907e9) (w 0x101405a83bb0d4a 0xed415a80910806 0x12642da84391636 0x1382006c001000a)))) (q (q (q (w 0x169c2a580cf009a 0x1d9c23580ab092a 0xb6c17086f112de 0x15143b5886509b6) (w 0x77c1698c29001e 0x5cc006876f016a 0x2c00883c307d2 0x1d82005c0010ec6)) (q (w 0x36005800103c2 0x1ef2007c5b5004d 0x824007843d0062 0x2d400284690932) (w 0x3e00085570842 0x3e007803d0edd 0x16d440680291535 0x8c3b340178002))) (q (q (w 0x11a42da80c3002e 0x1dac26d86f10056 0x340058011001e 0x943b74005800a) (w 0x1dac26d86f1000a 0x4400580b5001e 0x41b38001001a 0x6cc0ff82b6800b)) (q (w 0x4126400b869e 0x3e000824a801b 0x93a008c0010679 0x405a40178002) (w 0x8e00080b08043 0x8aa012c0010451 0x421340278002 0xb600084788053))))) (q (q (q (q (w 0x129a018c0010945 0x401c40378002 0xee000819a8073 0x52201ec001099d) (w 0x40ca403f8002 0x10e00084d08083 0x22022c001059d 0x411640098002)) (q (w 0x12e00083608093 0x4ea026c00101fd 0x409a404f8002 0x600081e480a3) (w 0x6e01e803b0035 0x36011804f0019 0x14400780270015 0x2e0268021003a))) (q (q (w 0x1340ea80510321 0x185c10b83aa8047 0x13400e82ad00a2 0x762f3804d0092) (w 0x72007c021001d 0x9e002801d8072 0x9e013804b0ec5 0x14013801d0f01)) (q (w 0x7405b8014803b 0x940068160804f 0xee0e38016801b 0xe7410487b91059) (w 0x10141f480210012 0x1ef404880450806 0x10e41e18aef0e4a 0x2600e80270b6a)))) (q (q (q (w 0x2c344cf88f10af5 0xf627d85b50872 0xf400280330ec9 0x260138009003a) (w 0x3e2006c0110019 0x74529849110ba 0xf600280090f1e 0xf43c8891b0035)) (q (w 0x341a5815b052e 0x9400883e9006e 0x9c00e83c30ec6 0x2600280090f1e) (w 0x168c01d400d805e 0x4c07b8031069e 0x2400284210042 0x11a400380148023))) (q (q (w 0x168c01840078786 0x5c0e3814a8027 0x1401080f70002 0x3a000c0310b46) (w 0x13400284210026 0x1daa009c009001f 0x4600880158066 0x1423480030ec9)) (q (w 0x1db4026803e8007 0x11c04440178012 0x10401480228037 0x442ab8043018a) (w 0x4200ec2690b62 0x87c3d4402391ae 0x740a881630046 0x240448003002e))))))) (q (q (q (w 0x2cd4302876c802f 0x240018011002e 0xc00d80088007 0xe00480890096) (w 0x21242018001001d 0x343c184fb0012 0xe00280030022 0xe00180070011)) (q (w 0x2003c0050ec9 0x4c00381810806 0xcc00280030022 0x1421080008007) (w 0x2601083da8003 0xd401680030edd 0x2600a80090006 0x2c00280390031))) (q (q (w 0x2dc3b640058006 0x56c1fb400d800a 0x2194170800709f6 0x24015801f0702) (w 0x343b180030016 0x2c0008033000a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h4 h12 h14 h15 h27 h28 h33 h36 h44 h52 h53 h58 h59 h60 h64 h76 h78 h79 h94 h96 h100 h106 h122 h188
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2741805 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1214,Z2325,Z3263⟩,⟨Z382,(R Z1496 u94 94),Z2478,Z3560⟩,⟨(R (R u79 Z771 79) u80 80),(R (R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52) u164 164),Z2767,Z3916⟩,⟨Z1022,(R u36 Z2028 36),Z2911,Z4124⟩⟩,⟨⟨(R u1 Z43 1),Z1235,(R u106 (R u78 Z2368 78) 106),Z3322⟩,⟨Z455,(R u79 Z1591 79),Z2560,Z3645⟩,⟨Z883,(R u37 Z1906 37),Z2798,Z4003⟩,⟨(R u21 Z1049 21),(R u57 Z2080 57),(R u121 Z2943 121),Z4146⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2404 u15 15),Z3428⟩,⟨(R u79 Z550 79),(R u96 (R (R Z1658 u80 80) u94 94) 96),Z2606,Z3755⟩,⟨Z927,(R u101 Z1941 101),Z2838,Z4027⟩,⟨(R u21 Z1085 21),(R (R u106 Z2169 106) u122 122),(R u121 Z3137 121),(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1392,(R u79 Z2426 79),Z3503⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1773 36),Z2646,Z3825⟩,⟨Z970,(R u101 Z1995 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4055 u27 27)⟩,⟨(R u85 Z1159 85),Z2220,(R (R Z3207 u94 94) u122 122),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1218,(R (R Z2351 u14 14) u42 42),Z3298⟩,⟨(R Z404 u80 80),(R (R Z1524 u14 14) u32 32),(R Z2485 u80 80),Z3608⟩,⟨(R (R u79 Z775 79) u80 80),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2771,Z3983⟩,⟨Z1029,Z2045,(R u57 Z2926 57),Z4129⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1265 121),(R u106 Z2372 106),Z3327⟩,⟨(R (R Z484 u14 14) u42 42),Z1597,(R (R Z2566 u58 58) u178 178),Z3665⟩,⟨Z898,(R u37 Z1911 37),Z2806,Z4009⟩,⟨(R u85 Z1062 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z3037 121),Z4152⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1336 u94 94) u122 122),Z2411,Z3470⟩,⟨(R u79 Z556 79),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3769⟩,⟨Z931,(R u37 Z1960 37),Z2842,Z4033⟩,⟨(R u85 Z1109 85),Z2188,(R u121 Z3150 121),(R u85 Z1109 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1425 96),Z2435,Z3519⟩,⟨(R u78 Z702 78),Z1785,Z2686,Z3898⟩,⟨Z980,(R u101 Z1999 101),(R (R (R Z2885 u52 52) u64 64) u184 184),(R Z4060 u27 27)⟩,⟨(R u85 Z1170 85),(R (R (R Z2274 u76 76) u100 100) u124 124),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1222 96),(R u106 Z2356 106),(R u96 Z3305 96)⟩,⟨(R u1 Z414 1),(R u96 (R u79 Z1582 79) 96),(R u57 Z2490 57),Z3613⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1892 101),Z2790,Z3990⟩,⟨Z1036,Z2052,(R u121 Z2935 121),Z4134⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1277 121),Z2382,Z3412⟩,⟨(R u78 Z502 78),(R u96 Z1639 96),Z2583,Z3697⟩,⟨Z906,(R u101 Z1933 101),Z2814,Z4015⟩,⟨(R u85 Z1068 85),(R u106 Z2152 106),(R u121 Z3041 121),Z4161⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1340 u94 94) u122 122),(R u79 Z2415 79),Z3488⟩,⟨(R u12 Z566 12),(R (R Z1737 u33 33) u42 42),Z2626,Z3811⟩,⟨Z936,(R u37 Z1971 37),Z2855,Z4041⟩,⟨(R u21 Z1130 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3178,(R u21 Z1130 21)⟩⟩,⟨⟨Z333,(R u21 Z1449 21),Z2450,Z3525⟩,⟨(R (R u78 Z719 78) u80 80),Z1810,(R u101 (R u85 Z2736 85) 101),(R Z3902 u27 27)⟩,⟨Z989,(R u36 Z2016 36),Z2897,Z4084⟩,⟨Z1188,(R u37 Z2284 37),Z3245,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1226 96),(R u106 (R u78 Z2362 78) 106),Z3317⟩,⟨(R u65 Z440 65),(R u96 Z1586 96),Z2541,Z3639⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1898 101),Z2794,Z3999⟩,⟨Z1040,(R Z2062 u100 100),(R u121 Z2939 121),Z4140⟩⟩,⟨⟨(R u1 Z99 1),Z1294,Z2388,Z3420⟩,⟨Z512,(R u96 (R Z1654 u94 94) 96),(R Z2591 u122 122),Z3743⟩,⟨Z922,(R u101 Z1937 101),(R Z2829 u53 53),Z4021⟩,⟨(R u21 Z1078 21),(R (R u106 Z2164 106) u122 122),(R u57 Z3112 57),(R u21 Z1078 21)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1388,Z2420,Z3496⟩,⟨(R (R (R (R u12 (R Z591 u4 4) 12) u28 28) u44 44) u140 140),(R Z1761 u100 100),Z2642,Z3820⟩,⟨(R Z957 u27 27),(R u101 Z1985 101),Z2862,Z4046⟩,⟨(R u21 Z1142 21),Z2206,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1142 21)⟩⟩,⟨⟨(R Z349 u69 69),(R u21 Z1462 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3548⟩,⟨(R u79 Z761 79),(R u36 Z1819 36),Z2753,Z3910⟩,⟨(R (R (R (R Z1014 u4 4) u28 28) u52 52) u148 148),(R u36 Z2022 36),Z2907,Z4094⟩,⟨Z1201,(R u101 Z2310 101),Z3259,Z1201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1215,Z2329,Z3292⟩,⟨(R Z400 u80 80),Z1507,Z2482,Z3598⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1873 37),Z2768,Z3917⟩,⟨Z1023,(R u36 Z2029 36),(R u57 Z2923 57),Z4125⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1242 57),Z2369,Z3323⟩,⟨Z459,Z1592,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3651⟩,⟨Z894,(R u37 Z1907 37),Z2799,Z4004⟩,⟨(R u21 Z1053 21),(R (R Z2086 u33 33) u42 42),(R u121 Z2944 121),Z4147⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2406 u15 15),Z3430⟩,⟨(R u79 Z551 79),(R u101 (R u65 Z1692 65) 101),Z2607,Z3756⟩,⟨Z928,Z1957,Z2839,Z4029⟩,⟨(R u85 Z1103 85),Z2170,(R u121 Z3138 121),(R u85 Z1103 85)⟩⟩,⟨⟨(R u78 Z288 78),Z1393,(R u79 Z2427 79),Z3505⟩,⟨(R u78 Z650 78),(R u36 Z1774 36),Z2674,Z3854⟩,⟨Z971,(R u101 Z1996 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4056 u27 27)⟩,⟨(R u85 Z1166 85),Z2221,(R (R Z3209 u94 94) u122 122),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1219 96),(R (R Z2352 u14 14) u42 42),(R u96 Z3299 96)⟩,⟨(R Z405 u80 80),Z1553,(R Z2486 u80 80),Z3610⟩,⟨(R u12 Z795 12),(R u101 Z1889 101),(R Z2776 u53 53),Z3984⟩,⟨Z1031,Z2046,(R u57 Z2927 57),Z4131⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1268 121),(R u106 (R u78 Z2373 78) 106),Z3328⟩,⟨(R u78 Z491 78),(R u79 Z1598 79),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3666⟩,⟨Z899,(R u37 Z1913 37),Z2811,Z4010⟩,⟨(R u85 Z1064 85),(R u121 Z2102 121),(R u121 Z3038 121),Z4153⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1337 u94 94) u122 122),(R u79 Z2412 79),Z3471⟩,⟨(R u79 Z557 79),Z1712,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3773⟩,⟨Z932,(R u37 Z1961 37),Z2849,(R Z4034 u27 27)⟩,⟨(R u85 Z1112 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158,(R u85 Z1112 85)⟩⟩,⟨⟨Z300,(R u96 Z1431 96),Z2437,Z3521⟩,⟨(R u78 Z704 78),(R Z1791 u33 33),(R (R Z2697 u100 100) u124 124),Z3899⟩,⟨Z982,(R u101 Z2000 101),Z2887,(R Z4061 u27 27)⟩,⟨(R u85 Z1171 85),Z2276,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1223 96),Z2358,(R u96 Z3306 96)⟩,⟨(R u1 Z415 1),(R u96 Z1583 96),(R (R Z2511 u33 33) u53 53),Z3632⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),Z2791,Z3992⟩,⟨Z1037,Z2053,(R u121 Z2936 121),Z4136⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1280 121),Z2383,Z3413⟩,⟨(R u106 (R u78 Z503 78) 106),(R u96 Z1641 96),Z2586,Z3701⟩,⟨Z908,(R u101 Z1934 101),Z2815,Z4016⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u106 Z2154 106),Z3105,Z4163⟩⟩,⟨⟨Z139,Z1369,Z2416,Z3489⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u106 Z1755 106),Z2627,Z3816⟩,⟨Z942,(R u37 Z1972 37),Z2856,Z4042⟩,⟨(R u21 Z1131 21),Z2201,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1131 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u21 Z1452 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3545⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z1811,(R u101 (R u85 Z2742 85) 101),Z3905⟩,⟨Z990,(R u36 Z2017 36),Z2898,Z4086⟩,⟨Z1189,(R u37 Z2287 37),Z3252,Z1189⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1227,(R u78 Z2365 78),Z3318⟩,⟨(R u65 Z441 65),(R u96 (R u79 Z1587 79) 96),Z2547,Z3641⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1901 101),Z2795,Z4000⟩,⟨(R u21 Z1044 21),(R Z2063 u100 100),(R u121 Z2940 121),Z4141⟩⟩,⟨⟨(R u1 Z102 1),Z1296,Z2390,Z3422⟩,⟨(R u12 Z516 12),(R u96 (R (R Z1655 u80 80) u94 94) 96),(R Z2592 u122 122),Z3745⟩,⟨Z923,(R u101 Z1938 101),(R Z2830 u53 53),Z4024⟩,⟨(R u21 Z1080 21),(R (R u106 Z2166 106) u122 122),(R u57 Z3117 57),(R u21 Z1080 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1389,(R u79 Z2421 79),Z3498⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1765,Z2643,Z3821⟩,⟨(R Z962 u27 27),(R u101 Z1986 101),Z2863,Z4048⟩,⟨(R u21 Z1144 21),Z2217,Z3198,(R u21 Z1144 21)⟩⟩,⟨⟨Z353,(R u85 Z1488 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3550⟩,⟨(R u79 Z764 79),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2764,Z3911⟩,⟨(R (R (R (R Z1015 u4 4) u28 28) u52 52) u148 148),(R u36 Z2023 36),Z2908,Z4096⟩,⟨(R Z1203 u32 32),(R u101 Z2311 101),Z3260,(R Z1203 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u96 Z1216 96),Z2332,Z3293⟩,⟨(R Z401 u80 80),Z1518,(R Z2483 u80 80),Z3603⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1875 37),Z2769,Z3981⟩,⟨Z1024,(R u36 Z2030 36),(R u57 Z2924 57),Z4126⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1245 57),(R u78 Z2370 78),Z3325⟩,⟨(R u12 Z462 12),(R u79 Z1595 79),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3661⟩,⟨Z896,(R u37 Z1908 37),Z2802,Z4006⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u121 (R u106 Z2093 106) 121),(R (R u121 Z2945 121) u122 122),Z4149⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2408 u15 15),Z3445⟩,⟨Z554,(R u101 (R u65 Z1698 65) 101),Z2610,Z3757⟩,⟨Z929,Z1958,Z2840,Z4030⟩,⟨(R u85 Z1106 85),Z2181,(R u121 Z3143 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R u78 Z290 78),(R u96 Z1421 96),(R u79 Z2428 79),Z3506⟩,⟨(R u78 Z651 78),(R u36 Z1775 36),Z2677,Z3866⟩,⟨Z972,(R u101 Z1997 101),(R (R Z2882 u52 52) u184 184),(R Z4057 u27 27)⟩,⟨(R u85 Z1167 85),Z2222,(R (R Z3210 u94 94) u122 122),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1220,(R (R Z2354 u14 14) u42 42),(R u96 Z3300 96)⟩,⟨Z406,(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z2487 u80 80),Z3611⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1890 101),(R Z2777 u53 53),(R Z3985 u27 27)⟩,⟨Z1033,Z2047,(R u57 Z2928 57),Z4132⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1271 121),(R u106 (R u78 Z2374 78) 106),Z3372⟩,⟨(R u106 (R u78 Z492 78) 106),(R u79 Z1599 79),Z2577,Z3668⟩,⟨Z901,(R u37 Z1914 37),Z2812,Z4013⟩,⟨(R u85 Z1065 85),(R u121 Z2106 121),(R u121 Z3039 121),Z4155⟩⟩,⟨⟨(R u65 Z128 65),(R Z1338 u122 122),Z2413,Z3473⟩,⟨Z558,(R u36 Z1724 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3774⟩,⟨Z933,(R u37 Z1969 37),Z2850,Z4037⟩,⟨(R Z1128 u94 94),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3166,(R Z1128 u94 94)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1444 u76 76) u124 124),Z2439,Z3522⟩,⟨(R u78 Z706 78),Z1808,(R (R Z2698 u100 100) u124 124),Z3900⟩,⟨Z983,Z2009,Z2893,(R Z4063 u27 27)⟩,⟨Z1180,(R u37 Z2278 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1224,(R u78 Z2359 78),(R u96 Z3310 96)⟩,⟨(R u1 Z421 1),(R u96 Z1584 96),(R u121 Z2516 121),Z3633⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1895 101),Z2792,Z3997⟩,⟨Z1038,(R Z2058 u100 100),(R u121 Z2937 121),Z4137⟩⟩,⟨⟨(R u65 Z71 65),Z1282,Z2385,Z3415⟩,⟨(R u106 (R u78 Z504 78) 106),(R u96 Z1650 96),(R Z2588 u122 122),Z3703⟩,⟨Z920,(R u101 Z1935 101),Z2823,Z4017⟩,⟨Z1076,(R u106 Z2156 106),(R u57 Z3106 57),Z4164⟩⟩,⟨⟨Z173,Z1375,(R u79 Z2417 79),Z3491⟩,⟨(R (R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44) u140 140),(R u106 Z1756 106),Z2639,Z3817⟩,⟨Z943,(R u37 Z1974 37),Z2858,Z4043⟩,⟨(R u21 Z1133 21),Z2203,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u21 Z1456 21),(R (R Z2457 u44 44) u176 176),Z3546⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),(R Z1813 u100 100),(R u101 (R u85 Z2745 85) 101),Z3908⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2019,Z2899,Z4088⟩,⟨Z1194,(R Z2299 u173 173),Z3257,Z1194⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1228 96),(R u106 Z2366 106),Z3319⟩,⟨(R u65 Z443 65),(R u96 Z1588 96),Z2548,Z3642⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R Z1904 u69 69) 101),Z2796,Z4001⟩,⟨(R u21 Z1045 21),Z2064,(R u121 Z2941 121),Z4143⟩⟩,⟨⟨(R u1 Z103 1),Z1305,Z2394,Z3424⟩,⟨(R u12 Z521 12),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R Z2593 u122 122),Z3747⟩,⟨Z924,(R u101 Z1939 101),(R Z2832 u53 53),Z4025⟩,⟨(R u21 Z1081 21),(R (R u106 Z2167 106) u122 122),(R u57 Z3118 57),(R u21 Z1081 21)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1390,(R u79 Z2424 79),Z3500⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1770 36),Z2644,Z3823⟩,⟨Z967,(R u101 Z1987 101),Z2869,Z4049⟩,⟨(R u85 Z1156 85),Z2218,(R Z3205 u122 122),(R u85 Z1156 85)⟩⟩,⟨⟨Z373,(R u85 Z1490 85),Z2472,Z3551⟩,⟨(R u79 Z765 79),(R (R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52) u164 164),Z2765,Z3913⟩,⟨Z1016,Z2025,Z2909,Z4100⟩,⟨(R Z1206 u32 32),(R u101 Z2316 101),Z3261,(R Z1206 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u96 Z1217 96),Z2343,(R u96 Z3294 96)⟩,⟨(R Z403 u80 80),(R (R Z1521 u14 14) u32 32),(R Z2484 u80 80),Z3606⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1879 37),Z2770,Z3982⟩,⟨Z1028,Z2031,(R u57 Z2925 57),Z4128⟩⟩,⟨⟨(R u65 Z63 65),(R Z1256 u27 27),(R u78 Z2371 78),Z3326⟩,⟨(R u12 Z473 12),(R u79 Z1596 79),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3663⟩,⟨Z897,(R u37 Z1910 37),Z2803,Z4008⟩,⟨(R u85 Z1060 85),(R u121 (R u106 Z2096 106) 121),(R u121 Z3036 121),Z4150⟩⟩,⟨⟨(R u65 Z125 65),Z1328,Z2409,Z3469⟩,⟨(R u79 Z555 79),(R u101 (R u65 Z1703 65) 101),Z2613,Z3765⟩,⟨Z930,(R u37 Z1959 37),Z2841,Z4032⟩,⟨(R u85 Z1108 85),Z2185,(R u121 Z3144 121),(R u85 Z1108 85)⟩⟩,⟨⟨(R u78 Z291 78),Z1422,Z2429,Z3517⟩,⟨(R u78 Z654 78),Z1782,Z2680,Z3868⟩,⟨Z979,(R u101 Z1998 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4058 u27 27)⟩,⟨(R u85 Z1168 85),(R u106 Z2250 106),Z3211,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1221,(R (R Z2355 u14 14) u42 42),Z3304⟩,⟨(R u1 Z408 1),(R u96 Z1580 96),Z2488,Z3612⟩,⟨Z830,(R u101 Z1891 101),(R Z2778 u53 53),(R Z3986 u27 27)⟩,⟨Z1035,Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4133⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1274 121),(R u78 Z2375 78),Z3376⟩,⟨(R u106 Z495 106),(R u96 Z1637 96),Z2579,Z3670⟩,⟨Z903,(R u101 Z1932 101),Z2813,Z4014⟩,⟨(R u85 Z1066 85),(R u121 Z2109 121),(R u121 Z3040 121),Z4159⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1339 u94 94) u122 122),Z2414,Z3475⟩,⟨(R Z562 u76 76),(R u36 Z1728 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3810⟩,⟨Z934,(R u37 Z1970 37),Z2851,Z4040⟩,⟨Z1129,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3167,Z1129⟩⟩,⟨⟨Z332,Z1447,Z2444,Z3524⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z1809,(R (R Z2699 u100 100) u124 124),Z3901⟩,⟨Z985,Z2011,Z2896,(R Z4064 u27 27)⟩,⟨Z1182,(R u37 Z2281 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1225 96),(R u106 Z2361 106),(R Z3311 u124 124)⟩,⟨(R u65 Z434 65),(R u96 (R u79 Z1585 79) 96),Z2537,Z3635⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1896 101),Z2793,Z3998⟩,⟨Z1039,(R Z2059 u100 100),(R u121 Z2938 121),Z4139⟩⟩,⟨⟨Z88,Z1288,Z2387,Z3417⟩,⟨(R u106 Z505 106),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z2589 u122 122),Z3742⟩,⟨Z921,(R u101 Z1936 101),Z2824,(R Z4018 u27 27)⟩,⟨(R u21 Z1077 21),(R u106 Z2158 106),(R u57 Z3111 57),Z4167⟩⟩,⟨⟨Z179,Z1381,(R u79 Z2418 79),Z3495⟩,⟨(R (R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44) u140 140),(R u106 Z1758 106),Z2641,Z3818⟩,⟨Z946,(R Z1983 u167 167),Z2859,Z4045⟩,⟨(R u21 Z1140 21),Z2205,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z346 79),(R u21 Z1458 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3547⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R Z1814 u100 100),(R u101 (R u85 Z2746 85) 101),Z3909⟩,⟨(R (R (R (R Z1013 u4 4) u28 28) u52 52) u148 148),Z2020,Z2906,Z4090⟩,⟨Z1195,(R u101 Z2304 101),Z3258,Z1195⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1231,(R u106 Z2367 106),Z3321⟩,⟨(R u65 Z446 65),(R u96 (R u79 Z1589 79) 96),Z2551,Z3644⟩,⟨(R u85 (R u65 Z875 65) 85),Z1905,Z2797,Z4002⟩,⟨(R u21 Z1046 21),(R u57 Z2076 57),(R u121 Z2942 121),Z4144⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2399,Z3427⟩,⟨(R (R Z538 u15 15) u27 27),(R u96 (R Z1657 u80 80) 96),Z2594,Z3752⟩,⟨Z925,(R u101 Z1940 101),Z2837,Z4026⟩,⟨(R u21 Z1083 21),(R (R u106 Z2168 106) u122 122),(R u121 Z3132 121),(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z284 78),Z1391,Z2425,Z3501⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1771 36),Z2645,Z3824⟩,⟨Z969,(R u101 Z1988 101),Z2875,(R Z4052 u27 27)⟩,⟨(R u85 Z1157 85),Z2219,(R (R Z3206 u94 94) u122 122),(R u85 Z1157 85)⟩⟩,⟨⟨(R (R Z375 u4 4) u136 136),(R u85 Z1493 85),Z2475,Z3557⟩,⟨(R u79 Z766 79),(R (R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52) u164 164),Z2766,Z3914⟩,⟨Z1018,Z2026,Z2910,Z4102⟩,⟨(R u96 Z1213 96),(R u101 Z2317 101),Z3262,(R u96 Z1213 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
