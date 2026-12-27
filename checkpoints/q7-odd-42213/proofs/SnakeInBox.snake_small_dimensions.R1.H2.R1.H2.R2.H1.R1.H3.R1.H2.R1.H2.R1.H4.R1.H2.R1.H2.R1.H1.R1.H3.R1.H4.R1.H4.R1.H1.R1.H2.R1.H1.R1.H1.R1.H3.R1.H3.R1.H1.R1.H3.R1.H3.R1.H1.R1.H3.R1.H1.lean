import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s2506950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125358687682646) (lf 57349) (lf 57349)) (lf 4094009381) (lf 1728595) (lf 9224480056518695862450)) (node (lf 9731940485) (lf 12282388627) (lf 1567303803656110156) (lf 3252619)) (node (lf 47832446984211) (lf 17114325175) (lf 8634112179769926238370) (lf 3227973)) (node (lf 125905692565637) (lf 1794243) (lf 62129856897103) (lf 15033720928))) (node (node (node (lf 1089541) (lf 139653278580836) (lf 1089541) (lf 1089541)) (lf 7449468967) (lf 46734814781461) (lf 8523833403)) (node (lf 927837190414786694) (lf 1499191) (lf 16980353229) (lf 3211543)) (node (lf 1532059) (lf 5167947781) (lf 9003074085041038983332) (lf 3211615)) (node (lf 100617059377319) (lf 13758931085) (lf 140203773452495) (lf 116559507521576))) (node (node (lf 7231862348606289805445) (lf 62125695688745) (lf 51682885648454) (lf 1139548161054703836)) (node (lf 1543675923) (lf 4094124059) (lf 123710025162959) (lf 3195173)) (node (lf 14899724442) (lf 6912860231) (lf 9076870068535266164902) (lf 3342703)) (node (lf 22542538801160) (lf 16040730831) (lf 132507192107217) (lf 15772057652))) (node (node (lf 1122313) (lf 132503030833297) (lf 123159866687700) (lf 9445881518900173848766)) (node (lf 1220755) (lf 1432179320012849198) (lf 53332689952801) (lf 3178801)) (node (lf 29139809902597) (lf 5436399625) (lf 1639371844329701452) (lf 126453501706256)) (node (lf 483373) (lf 7584096337) (lf 67076786634802) (lf 15033983072)))) (node (node (node (node (lf 286727) (lf 16913186902) (lf 286727) (lf 286727)) (lf 11879686309) (lf 6107619411) (lf 16443547861)) (node (lf 11610988677) (lf 29140480991253) (lf 139103053766869) (lf 3350935)) (node (lf 1252047979033059334) (lf 17181425840) (lf 59930162274341) (lf 3342663)) (node (lf 8412526040113556504708) (lf 5436448837) (lf 62129856700463) (lf 15436374118))) (node (node (node (lf 2483200005) (lf 139653412798566) (lf 2483200005) (lf 2483200005)) (lf 11879702695) (lf 46734747664404) (lf 16980599003)) (node (lf 2951695233922430500872) (lf 34088551858198) (lf 69825498701915) (lf 3162395)) (node (lf 14698373275) (lf 55531042086981) (lf 61029808136231) (lf 3195235)) (node (lf 127004935774343) (lf 1695823) (lf 9372026984762366017710) (lf 126455112319016))) (node (node (lf 4764803079) (lf 11215841098488869093392) (lf 122610110881991) (lf 69827243663423)) (node (lf 3422740499) (lf 8254906427) (lf 17114603743) (lf 3162407)) (node (lf 19328139297) (lf 6912794631) (lf 132506789404841) (lf 3219847)) (node (lf 97318121824393) (lf 13893165199) (lf 9445818464107210014928) (lf 13087719478))) (node (node (lf 2751537157) (lf 16174686353) (lf 8255152219) (lf 17249067261)) (node (lf 14295408787) (lf 17114325179) (lf 53332622835744) (lf 3309873)) (node (lf 55528894275589) (lf 5369282568) (lf 132507057823949) (lf 139647641436176)) (node (lf 1433773) (lf 132506252353743) (lf 2007251) (lf 16107724912)))) (node (node (node (node (lf 1335429) (lf 15772418144) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 14698586323) (lf 17114783975)) (node (lf 1216014783430647814) (lf 29140413874196) (lf 139103322218709) (lf 3326221)) (node (lf 1769620) (lf 2097328) (lf 59380406452260) (lf 3260747)) (node (lf 30239321546759) (lf 7315497029) (lf 13503521126143398363182) (lf 16107462768))) (node (node (node (lf 10000343173) (lf 16913399920) (lf 10000343173) (lf 10000343173)) (lf 11745419407) (lf 9003002018649834406036) (lf 9372081034554964132026)) (node (lf 97316510998665) (lf 1107989974220161190) (lf 69825364451415) (lf 3326235)) (node (lf 10335977612) (lf 117111747289221) (lf 60480052314150) (lf 3178861)) (node (lf 6715398561535624495238) (lf 6375989319) (lf 1974385) (lf 139649252048936))) (node (node (lf 4765048839) (lf 132503030849705) (lf 1108007568621101266) (lf 69827176546366)) (node (lf 14161191059) (lf 12550824091) (lf 140202699579599) (lf 3309863)) (node (lf 417827) (lf 127008023109831) (lf 1941739) (lf 92368640737296)) (node (lf 128104984289417) (lf 8781650092566125265038) (lf 9445818464106941382832) (lf 125356540198966))) (node (node (lf 92918464454791) (lf 3959857203) (lf 14967087323) (lf 17249050865)) (node (lf 1745045) (lf 1564847) (lf 1153045214564942040) (lf 3244349)) (node (lf 99517413531813) (lf 181425459019852) (lf 132507057627309) (lf 12080930868)) (node (lf 1433763) (lf 123709085556881) (lf 2023635) (lf 123159530176596)))) (node (node (node (node (lf 1597575) (lf 126459138850916) (lf 1597575) (lf 1597575)) (lf 4228259887) (lf 14698569875) (lf 16577781943)) (node (lf 13892722831) (lf 134152566751380) (lf 16980386013) (lf 3178773)) (node (lf 1269787) (lf 1859779) (lf 9003074085041039229092) (lf 3178845)) (node (lf 56628540137479) (lf 14832771277) (lf 132507192058063) (lf 17046986878))) (node (node (lf 13221601413) (lf 16040452239) (lf 1761367) (lf 9445872513900345131228)) (node (lf 936845489248256140) (lf 1107989974220161190) (lf 12913288357382577635406) (lf 3277089)) (node (lf 12819062927) (lf 1026932878448541828) (lf 9076870068535266394310) (lf 3211631)) (node (lf 22542605918217) (lf 7449731087) (lf 62129789829168) (lf 117659824472116))) (node (node (lf 11208351879) (lf 97318390276241) (lf 123709622509781) (lf 9445881521099734106334)) (node (lf 46732801122323) (lf 173726931255340) (lf 9371954918371161194702) (lf 3244331)) (node (lf 1466531) (lf 963883583311200390) (lf 1941613) (lf 116557896908816)) (node (lf 1044931881915957384) (lf 6510223437) (lf 1007667) (lf 16912924726))) (node (node (lf 11342585993) (lf 12282405043) (lf 1810525) (lf 3162371)) (node (lf 12147925125) (lf 140200551866551) (lf 1859683) (lf 3277119)) (node (lf 125906229469349) (lf 1925325) (lf 139104127393965) (lf 1597603)) (node (lf 1417261) (lf 1008921229322190992) (lf 2056371) (lf 131955623329876))))) (node (node (node (node (node (lf 155653) (lf 126458199326806) (lf 155653) (lf 155653)) (lf 7315234853) (lf 5839167571) (lf 16980549861)) (node (lf 95117487743109) (lf 12550824083) (lf 123709890978005) (lf 3260675)) (node (lf 47832446984199) (lf 17114325167) (lf 1876069) (lf 3211591)) (node (lf 125906229436549) (lf 1925339) (lf 62129856897071) (lf 15301640227))) (node (node (node (lf 1409359877) (lf 15772467302) (lf 1409359877) (lf 1409359877)) (lf 4228243471) (lf 51132995510293) (lf 8255135803)) (node (lf 1187857) (lf 30239992635415) (lf 9298167940976811344076) (lf 3227927)) (node (lf 1794203) (lf 6778691653) (lf 1892455) (lf 3318163)) (node (lf 127005338443943) (lf 15906611405) (lf 140203773452463) (lf 117659019165736))) (node (node (lf 1105927) (lf 62125695672361) (lf 51682885648406) (lf 1153060609204256988)) (node (lf 3422724115) (lf 8254890043) (lf 140202833862871) (lf 3227941)) (node (lf 122058542629006) (lf 5302181895) (lf 9076870067985174806694) (lf 3252619)) (node (lf 26391030841352) (lf 14027448463) (lf 132507192107185) (lf 131953475846196))) (node (node (lf 1140924423) (lf 11879653521) (lf 1794139) (lf 9408965512754617893054)) (node (lf 12147925139) (lf 1432213954964701230) (lf 53332555735073) (lf 3211569)) (node (lf 55528894308389) (lf 5436383241) (lf 1639371844329504812) (lf 15771762704)) (node (lf 483375) (lf 6510223377) (lf 2023669) (lf 15302418532)))) (node (node (node (node (lf 286739) (lf 139652339056726) (lf 286739) (lf 286739)) (lf 11879686285) (lf 5839151123) (lf 16443547829)) (node (lf 13758472325) (lf 33538661720085) (lf 14832853205) (lf 3178761)) (node (lf 14563844233) (lf 2097342) (lf 59380406698052) (lf 3162443)) (node (lf 1368103) (lf 6241787981) (lf 69826438291535) (lf 1925155))) (node (node (node (lf 4630683653) (lf 16108052592) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 50583239688212) (lf 16980598971)) (node (lf 2951695242168969052172) (lf 30239925518358) (lf 53332690001999) (lf 3195163)) (node (lf 10403094669) (lf 55531042021381) (lf 60480052543558) (lf 3228003)) (node (lf 127005875364007) (lf 5436465223) (lf 8855513644349823500462) (lf 15771959336))) (node (node (lf 4764852231) (lf 11216124826914795126800) (lf 135804653084887) (lf 69827243532351)) (node (lf 5570224147) (lf 4501284810151336230938) (lf 140202699612375) (lf 3211559)) (node (lf 1335331) (lf 56630687948871) (lf 132506789388457) (lf 3309947)) (node (lf 128104984289447) (lf 16040845519) (lf 9445818464107210014896) (lf 116560447045686))) (node (node (lf 2751602697) (lf 8855234388183685070992) (lf 6376087635) (lf 17249067249)) (node (lf 117110136283283) (lf 12819292335) (lf 53332488618016) (lf 3326257)) (node (lf 88253503491431971867082756) (lf 5369266184) (lf 132507057823917) (lf 11274616867)) (node (lf 1417379) (lf 123709085573265) (lf 2007219) (lf 2064579)))) (node (node (node (node (lf 1597573) (lf 131956428636256) (lf 1597573) (lf 1597573)) (lf 15906218125) (lf 14295916691) (lf 17114783959)) (node (lf 9731956871) (lf 32988905898004) (lf 15101305045) (lf 3211535)) (node (lf 14496727176) (lf 1614019) (lf 130307766132901) (lf 3293515)) (node (lf 56628540153895) (lf 7315628109) (lf 13503584177088541343790) (lf 2064419))) (node (node (node (lf 11074084997) (lf 139654083887216) (lf 11074084997) (lf 11074084997)) (lf 16040452263) (lf 9002984002601856041108) (lf 141304224768221)) (node (lf 114910844559497) (lf 135252682399922) (lf 69825364418639) (lf 3178785)) (node (lf 14765211796) (lf 125907840311429) (lf 135805324288167) (lf 3244397)) (node (lf 8486285992611741450374) (lf 7449731143) (lf 62129856946257) (lf 100067638165556))) (node (node (lf 9597689991) (lf 11879702673) (lf 1108004270019068102) (lf 69827176415294)) (node (lf 12013756563) (lf 1126004372998078618) (lf 14967038159) (lf 3326247)) (node (lf 811043) (lf 118211393151111) (lf 1958123) (lf 98965710602256)) (node (lf 792726454291169416) (lf 1712209) (lf 9445818463007429755056) (lf 126456051843126))) (node (node (lf 11342520455) (lf 3557187603) (lf 14832853147) (lf 17249050849)) (node (lf 12147925125) (lf 17114325167) (lf 1153045214564942032) (lf 3309885)) (node (lf 95119098552453) (lf 1695949) (lf 139104127590605) (lf 12214255651)) (node (lf 1925295) (lf 132505178579089) (lf 2023603) (lf 125358553464916)))) (node (node (node (node (lf 1335443) (lf 15772450916) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 1744981) (lf 16577650871)) (node (lf 113811198713999) (lf 1098977826827436180) (lf 139103053717709) (lf 3227925)) (node (lf 155037179535378) (lf 1613893) (lf 8707908163813707907236) (lf 3244381)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 132507192058031) (lf 98967321215016))) (node (node (lf 11074183301) (lf 8781505959783715618958) (lf 52232641470487) (lf 1153060609606975724)) (node (lf 936845489248256136) (lf 1531963) (lf 123710025195735) (lf 3293473)) (node (lf 14966841499) (lf 1026937276495052932) (lf 9076870068535266394278) (lf 3244399)) (node (lf 26940786663433) (lf 4058707078566841466894) (lf 508967238280806448) (lf 123157382692916))) (node (node (lf 13355835527) (lf 132503030833321) (lf 14564384981) (lf 9445881521099734106302)) (node (lf 46732801122309) (lf 1564735) (lf 1843297) (lf 3260715)) (node (lf 1859747) (lf 1035941177349128326) (lf 62129722662989) (lf 117657408552976)) (node (lf 1044931881915941000) (lf 7583965261) (lf 811091) (lf 139650191573046))) (node (node (lf 756683911430455428) (lf 12550840499) (lf 53332555817045) (lf 3187075)) (node (lf 14295408773) (lf 17114325179) (lf 6913040483) (lf 3326271)) (node (lf 125905424130181) (lf 1695939) (lf 8855504637150434525356) (lf 14227767331)) (node (lf 3288703013) (lf 1080978823360118928) (lf 1859795) (lf 16913170516))))) (node (node (node (node (node (lf 286725) (lf 15772336214) (lf 286725) (lf 286725)) (lf 7315365933) (lf 6107603027) (lf 16980549845)) (node (lf 11611021453) (lf 6863008549520194945170) (lf 139103322218715) (lf 3293443)) (node (lf 1252030384766599174) (lf 17248542897) (lf 59930162520101) (lf 3227975)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 69826572574799) (lf 15302156388))) (node (node (node (lf 2483101701) (lf 131956831289446) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 50583239802948) (lf 1702429936633724986)) (node (lf 26940249612297) (lf 34638307581975) (lf 1826911) (lf 3277079)) (node (lf 12550627475) (lf 5704818693) (lf 61029808365607) (lf 3342687)) (node (lf 100616656707719) (lf 14832738445) (lf 131407143362735) (lf 123156577386536))) (node (node (lf 1543577607) (lf 62125695672337) (lf 47834259308566) (lf 2089087)) (node (lf 5570207763) (lf 4228341811) (lf 15101321431) (lf 3309861)) (node (lf 14899724430) (lf 6912925767) (lf 132506789404901) (lf 3162491)) (node (lf 26391030824968) (lf 14966972615) (lf 141303419363561) (lf 16912908340))) (node (node (lf 2751537159) (lf 16174686377) (lf 6376104027) (lf 141304359002353)) (node (lf 14295408787) (lf 12819325111) (lf 53332622934096) (lf 3244337)) (node (lf 55528088969221) (lf 5369282628) (lf 1639370194458083372) (lf 131951059927056)) (node (lf 483363) (lf 7583965201) (lf 2056437) (lf 15436636262)))) (node (node (node (node (lf 1161947396767268868) (lf 125359358771296) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 15906250925) (lf 12470404365078758055954) (lf 16443416757)) (node (lf 13758734477) (lf 32988906012708) (lf 16980353243) (lf 3211529)) (node (lf 1212552) (lf 17181425840) (lf 59380406698020) (lf 3195211)) (node (lf 30239724216359) (lf 7315529805) (lf 69826438291503) (lf 1925283))) (node (node (node (lf 4630814725) (lf 2064619) (lf 4630814725) (lf 4630814725)) (lf 16040468655) (lf 9003002018649834406084) (lf 17114816731)) (node (lf 79724190736521) (lf 34088551759894) (lf 69825498701911) (lf 3244315)) (node (lf 14832328853) (lf 11953940565911115702276) (lf 60480052543526) (lf 3309923)) (node (lf 127005338427527) (lf 6376005711) (lf 9372026984762365821102) (lf 131952670539816))) (node (node (lf 2617434119) (lf 11879702697) (lf 9076798002144061571270) (lf 69826438225983)) (node (lf 3025491222364862709779) (lf 12819325083) (lf 14967070935) (lf 3227943)) (node (lf 303139) (lf 56630687883271) (lf 131957033582760) (lf 3342715)) (node (lf 128104447402121) (lf 14966972559) (lf 8892402629997261095088) (lf 117659958689846))) (node (node (lf 9740061023700435124228) (lf 1466419) (lf 8255168603) (lf 17249067233)) (node (lf 1220741) (lf 1564855) (lf 123709890961617) (lf 3178813)) (node (lf 88255274378863047984037892) (lf 647245) (lf 139104396091597) (lf 11275624488)) (node (lf 1532077) (lf 132505178595473) (lf 2056439) (lf 17047249022)))) (node (node (node (node (lf 1204359) (lf 16913268832) (lf 1204359) (lf 1204359)) (lf 1062946280693858444) (lf 14698602707) (lf 17114783927)) (node (lf 113809185431687) (lf 99517749035156) (lf 139103322218701) (lf 3244303)) (node (lf 1769608) (lf 1630403) (lf 130307497435301) (lf 3342667)) (node (lf 56627600613383) (lf 6241755149) (lf 13503584176538181550126) (lf 2064547))) (node (node (node (lf 13221568645) (lf 17047715966) (lf 13221568645) (lf 13221568645)) (lf 12819226767) (lf 9003002017000365523092) (lf 141304224719069)) (node (lf 792713258540826760) (lf 135252212596902) (lf 12913153249393756520526) (lf 3211553)) (node (lf 14765211788) (lf 125908377182341) (lf 128108608413863) (lf 3309933)) (node (lf 1384489) (lf 5302181903) (lf 62129722499121) (lf 13087703092))) (node (node (lf 11208302727) (lf 16174686383) (lf 1108007568621101254) (lf 69826371108926)) (node (lf 945853788618653843) (lf 173726931304500) (lf 17114587351) (lf 3162411)) (node (lf 1351843) (lf 127007486173319) (lf 1925347) (lf 100065222246416)) (node (lf 1044931881915957412) (lf 6510223439) (lf 1007715) (lf 15772074038))) (node (node (lf 9731907717) (lf 3959873587) (lf 14967070875) (lf 17248952545)) (node (lf 14295408773) (lf 2089151) (lf 1153045214564909264) (lf 3326269)) (node (lf 125905692598437) (lf 1679555) (lf 139104127590573) (lf 12215148598)) (node (lf 1532067) (lf 132506252353681) (lf 2056419) (lf 126458065109076)))) (node (node (node (node (lf 1597587) (lf 131956697071716) (lf 1597587) (lf 1597587)) (lf 4228243495) (lf 51132995625029) (lf 2056315)) (node (lf 13892706439) (lf 1098977826827436180) (lf 14832804045) (lf 3326229)) (node (lf 155037179789339) (lf 5704884293) (lf 9003056068993060733092) (lf 3277149)) (node (lf 88859811084653856798556166) (lf 14832738501) (lf 140203907735759) (lf 100066832859176))) (node (node (lf 13221666949) (lf 1450033) (lf 47834326425623) (lf 1153060609606975708)) (node (lf 936845489248239752) (lf 4228358203) (lf 140202833862875) (lf 3326241)) (node (lf 12751945870) (lf 1630279) (lf 8781695141208057757862) (lf 3285391)) (node (lf 26940786647049) (lf 14027448519) (lf 62129789599792) (lf 125356405981236))) (node (node (lf 13356032135) (lf 11879686289) (lf 15101272279) (lf 9445881521099733975230)) (node (lf 1243022085866012676) (lf 69823216705591) (lf 53332690051153) (lf 3309867)) (node (lf 1351717) (lf 5436399685) (lf 62129722662957) (lf 123154966773776)) (node (lf 385069) (lf 62128917192781) (lf 811059) (lf 14228676692))) (node (node (lf 1155085) (lf 12148170899) (lf 53332555767885) (lf 3195139)) (node (lf 14295670933) (lf 12819292335) (lf 1594330349893869602) (lf 3350935)) (node (lf 99517413499013) (lf 1794255) (lf 1957999) (lf 14228414548)) (node (lf 4094042157) (lf 1080987069898670224) (lf 1859763) (lf 139652204838996))))) (node (node (node (node (node (lf 155655) (lf 131955757547606) (lf 155655) (lf 155655)) (lf 3984766962290204639244) (lf 5704933395) (lf 16980549813)) (node (lf 13758505101) (lf 1482805) (lf 15101305051) (lf 3326211)) (node (lf 1252047976952643590) (lf 1556656) (lf 55531981545509) (lf 3293511)) (node (lf 8412490009117514285188) (lf 1679437) (lf 69826572574767) (lf 15435874339))) (node (node (node (lf 4630585349) (lf 16913317990) (lf 4630585349) (lf 4630585349)) (lf 4058562945784431820814) (lf 50583239802900) (lf 17114833147)) (node (lf 2951623176328392572936) (lf 34088551858214) (lf 53332690034775) (lf 3326231)) (node (lf 14698111123) (lf 6778560517) (lf 56631493189671) (lf 3162467)) (node (lf 127005875314855) (lf 15906480269) (lf 140203773255855) (lf 125355600674856))) (node (node (lf 2617319431) (lf 62125695639569) (lf 51682885550102) (lf 69827243663455)) (node (lf 1812127763) (lf 4228341787) (lf 15101321423) (lf 3326245)) (node (lf 19327623184) (lf 5839052807) (lf 128108608659625) (lf 3187075)) (node (lf 97318121824421) (lf 16040714439) (lf 141303419314385) (lf 139650057355316))) (node (node (lf 1140924421) (lf 132503030800529) (lf 6241869907) (lf 141304359002337)) (node (lf 12147925139) (lf 1564859) (lf 53332622934048) (lf 3260721)) (node (lf 55528894341157) (lf 4698177544) (lf 139104396091621) (lf 16912613392)) (node (lf 1342104577880981538) (lf 62128917192721) (lf 2007267) (lf 1925315)))) (node (node (node (node (lf 1106053) (lf 126458870415456) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 14430150867) (lf 1135041811574325428)) (node (lf 918828891648401540) (lf 32988906012692) (lf 123709890928845) (lf 3293453)) (node (lf 14496727176) (lf 17181425840) (lf 55531914428452) (lf 3244363)) (node (lf 56628003282983) (lf 6241755205) (lf 69826438094895) (lf 16107044899))) (node (node (node (lf 9463472261) (lf 17047576702) (lf 9463472261) (lf 9463472261)) (lf 12819226791) (lf 8117540287063797563540) (lf 17114816699)) (node (lf 97316511015049) (lf 104465887019174) (lf 69825498701903) (lf 3277083)) (node (lf 14832328845) (lf 125908377247941) (lf 56631426072614) (lf 3342691)) (node (lf 127005875298439) (lf 7449747535) (lf 9372022478413690945710) (lf 16912810024))) (node (node (lf 4764917767) (lf 97318524493969) (lf 999917878962176198) (lf 69827176546398)) (node (lf 12013707411) (lf 16845889723) (lf 17114587355) (lf 3260711)) (node (lf 319523) (lf 12027736550504854511622) (lf 131957033566376) (lf 10939924496)) (node (lf 128104984289445) (lf 16040714383) (lf 9445818464107209818288) (lf 123157516910646))) (node (node (lf 9731907719) (lf 3691421747) (lf 4501428942933745877018) (lf 141304224686305)) (node (lf 1482901) (lf 17114325175) (lf 1013431976714764496) (lf 3195197)) (node (lf 88255274414894044026257412) (lf 745551) (lf 139104396091565) (lf 12080021539)) (node (lf 1925293) (lf 132506252353741) (lf 2023651) (lf 117661971955796)))) (node (node (node (node (lf 1335431) (lf 139653010145376) (lf 1335431) (lf 1335431)) (lf 3288719399) (lf 14430134419) (lf 16577781975)) (node (lf 11745239183) (lf 134152566751396) (lf 15101305037) (lf 3293455)) (node (lf 14496727176) (lf 1728707) (lf 9003074085041039229124) (lf 3277139)) (node (lf 56628540203047) (lf 14027432133) (lf 140203907735783) (lf 17046683683))) (node (node (lf 11074117765) (lf 16040583343) (lf 9003002018649834291348) (lf 141304224653533)) (node (lf 936828446616682632) (lf 135252682399910) (lf 12913288357932669026382) (lf 3244321)) (node (lf 14765162636) (lf 954875284410613892) (lf 131407143297191) (lf 3342701)) (node (lf 26940786663461) (lf 7449862223) (lf 62129789829200) (lf 116560312827956))) (node (node (lf 13355786375) (lf 11879686313) (lf 1108007568553951430) (lf 141304358985919)) (node (lf 1220629) (lf 173726931304492) (lf 17114587343) (lf 3195179)) (node (lf 1368227) (lf 127008023044231) (lf 2056427) (lf 13087408144)) (node (lf 1044928033423917192) (lf 7583965263) (lf 1007699) (lf 131953610063926))) (node (node (lf 11342520453) (lf 3691405331) (lf 9224371956933029675162) (lf 1157564759124345056)) (node (lf 14295670933) (lf 12819325111) (lf 1153045214430691536) (lf 3162431)) (node (lf 99517145063557) (lf 1794253) (lf 130307497500845) (lf 1597475)) (node (lf 1053944579064430754) (lf 1080987069898670284) (lf 2056403) (lf 15772319828)))) (node (node (node (node (lf 873787397950718084) (lf 16913301604) (lf 873787397950718084) (lf 873787397950718084)) (lf 3154436111) (lf 51132995624981) (lf 8523833435)) (node (lf 13892968591) (lf 134152566636692) (lf 16980353237) (lf 3162391)) (node (lf 1269907) (lf 6778626117) (lf 9003074083391570215076) (lf 3342685)) (node (lf 88859811120685952352403462) (lf 15906480325) (lf 140203907735727) (lf 13087604776))) (node (node (lf 13221798021) (lf 26941189333009) (lf 52232641372183) (lf 1153060609606910172)) (node (lf 1204243) (lf 4094124083) (lf 15101321435) (lf 3178789)) (node (lf 14899429518) (lf 5839118407) (lf 9076843046387410583718) (lf 3309935)) (node (lf 26391030841380) (lf 14966989007) (lf 62129655382064) (lf 126455917625396))) (node (node (lf 891803995215036551) (lf 16174686381) (lf 15101272277) (lf 9445881521099197104318)) (node (lf 1243039678052057092) (lf 69823216672815) (lf 53332690051105) (lf 3326251)) (node (lf 29140078370853) (lf 4765294601) (lf 62129722466349) (lf 125353990062096)) (node (lf 368675) (lf 62127843418129) (lf 679987) (lf 14362894422))) (node (node (lf 1207006484530044932) (lf 12550856883) (lf 1567305453124927564) (lf 3227907)) (node (lf 117110136283269) (lf 140200551833775) (lf 15504023779) (lf 3178821)) (node (lf 125906229502117) (lf 1925327) (lf 69826572574823) (lf 14362632278)) (node (lf 7315267629) (lf 1080987069898653840) (lf 1728691) (lf 123159664394326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x110241bc3450881 0xada1a5c34b0956 0xa7a157c2af0be6 0xaca14ac2950bd6) (w 0x5dc14a42b784f2 0x110a41dc0f91073 0xbcc0fb483d8806 0x194a174c2e905e7)) (q (w 0x19b427b483f8bae 0x210e1d0808e9083 0x18fe32185e50c7d 0x190e30984d10899) (w 0x1482422c345088d 0xa9a28dc51b0bce 0x5b40f382df031a 0x19ec34086bf0db2))) (q (q (w 0x148600686790cfe 0x282423c1c9060d 0x17f429d48498472 0x15fc328484b8be6) (w 0x17c42fb8658909b 0x159c01e8338909f 0x18a431c842d0862 0xaa2208c4110c0a)) (q (w 0x177c22148518bb2 0x10dc2f4842e90a7 0x10de13782a8885f 0x114242ac403084d) (w 0x17c422a48578c26 0x1cf4367444f889e 0x1f142b387bc88ab 0x159c3f946cf8f86)))) (q (q (q (w 0x7da42cc7f90ff6 0x18f242dc2e705e2 0x1c3242ec6270cd2 0x189c31e485f8e92) (w 0x218e303885c90c3 0x1324432c66d09e1 0x21a6333886090cf 0x143a435c301055d)) (q (w 0xc04159486d8bb6 0x145a438c61510df 0x186c15948738ace 0x21de137829090eb) (w 0x193a43cc4c508a1 0x21f6220887b8bae 0x1aaa43fc6270c75 0x1a8408246ab8e92))) (q (q (w 0x220e35081069103 0x7da442c0ef0219 0x8c43b488784ae 0x87c1534889804a) (w 0x994188421f8446 0x22362ac86409117 0x1eda447c5670c7d 0x16f2448c6070c0a)) (q (w 0x187432948938afe 0x1b743918712912b 0xa6244bc1e706e2 0x226e075889984fa) (w 0xed61da83b910f9 0x18f21dcc1710529 0xbd4187489d8c0e 0x79c34486de913f))))) (q (q (q (q (w 0x228630a82b28dbf 0x228e17681a5055d 0xaca452c2f50289 0x177428748a78502) (w 0x22ae31581f69153 0x1a8a456c4d510ad 0x3c43db46a38e86 0x1a2435348af81de)) (q (w 0x22c610481f68d4f 0x22ce250856d0c7d 0xa6245ac11f01a9 0xbe40fb48b784f2) (w 0x22e617682b285f3 0x13ec28748bb8502 0x22fe2ac863e917b 0x230613286710621))) (q (q (w 0x194a461c4c5089d 0x17fc15a48c58c3e 0x18a423b48c78be2 0x232e2ef84289193) (w 0x195236ec6dd03cd 0x126444e48cd8afe 0x11c41ce8384919f 0x234627a84f7078a)) (q (w 0x234e27d857f0a55 0xad2452c4c91149 0x18cc30048d58c36 0x4ae09580b48c67) (w 0xd9223ac47509b1 0x189c32c48d78636 0x236e3a1867e91b3 0x1c3a46ec00d0db2)))) (q (q (q (w 0x236e1b8800d11b6 0x110246fc26f0519 0x123423b48e1895a 0x15cc28c48e38246) (w 0x239e13782a691cb 0x142a343c6890d0d 0x23a621286898bb6 0x2262475c27f0c01)) (q (w 0xb6c44a489981ce 0x23b60b181be912b 0x1102477c27f03ed 0x18a430048f18806) (w 0x23d60b1850e91e7 0xe1247bc2e50615 0x17442e583bd0ae2 0x18bc0fb4571862a))) (q (q (w 0x23ee191842491f3 0x19fe340867f0019 0x1a0614885df084d 0x1ef247ec1210281) (w 0xc8c3e848ff8646 0x6ac47782b29203 0x9e414b490382ae 0x241e0d181f6920b)) (q (w 0x4d2484c3e106d1 0x23740f3490b8242 0x24361f0836491bb 0xa9a36cc6d903cd) (w 0x1c3c1b8490f8bba 0x244619183648e1f 0xa12489c8cb0521 0x20409b40d381a6)))))) (q (q (q (q (q (w 0x24562ba8518850b 0x109248bc5d90ca5 0x19e4006491988fa 0x47c0a046798cf6) (w 0x246e17683068cf7 0x23e248ec23d060d 0x9fc16948f98aae 0x2486313865a923f)) (q (w 0x1472491c26f0555 0x47c0994925866a 0x24a604280b8924f 0x2e2354c7470d51) (w 0x12b43d8426184c2 0xa04300492b8f46 0x3a445a492d8826 0x24c617d8662925f))) (q (q (w 0x2ea499c075016d 0x127c218493580f2 0x24e6030810c926f 0x217e1b8885f0e41) (w 0x204499493b8972 0x24c631789309267 0x24d249ec2310141 0x161c327493584ce)) (q (w 0x25061de84ee927f 0x14324a1c40f0865 0x172a4a2c2910bba 0x14aa2e8c5d10736) (w 0xa5a4a3c4450bb6 0x83431d85f90412 0x252e0bf885a9293 0x193a4a6c0970175)))) (q (q (q (w 0x21b4214494f8afe 0x82414a49518646 0x132432e49538622 0x255e18d851e92ab) (w 0xa5a4acc4fb0a59 0x256e0f6827b030e 0x4da4aec3c70b59 0x176c297495f841e)) (q (w 0x258e27f853a92c3 0x7da4b2c57f0a59 0xc4412f825511ee 0x25a61ae842492cf) (w 0x216a1b0c3610b79 0x25ae185831104be 0x25b620188ff0851 0x25be1f484c109e9))) (q (q (w 0x25c625d848709e1 0x15f44b9c33d0a85 0x454018811092eb 0x25e6077829492ef) (w 0x1ac4bdc3e506d5 0xc4412e885a92fb 0x17e414c497f8616 0x13ec1a2852e9303)) (q (w 0x26164b084449307 0x7da4c3c4990c79 0x484169498985ca 0x185417782b085a7) (w 0xc401982949317 0x263e0908132931b 0xd144c8c9610881 0x26562b3863a9327))))) (q (q (q (q (w 0x265e3fc857f0fe9 0x233a4ccc3450889 0x8ac45848cf8ce6 0x266e02b853e9163) (w 0xa6414f827b1161 0x12940a2429f8622 0x267e07b8432933b 0xa5a4d0c5430a99)) (q (w 0x150a4d1c5e70bfa 0x103c4cf49a58c2e 0xe6c27b499f8c1a 0x1a1e343800c934f) (w 0x13fc2a286170a7d 0x26ae106851e9353 0xc2a4d6c06b06d5 0xf942df49af85b6))) (q (q (w 0x26ce0d782b49363 0x26d641982470ed1 0xbe24dbc0970289 0x186415b42f985fe) (w 0x215e261885685ff 0x26e60c582db055d 0x198a4ddc57f0b71 0x8c40a249bd8afa)) (q (w 0xaba4dfc2fd055e 0x13ec29742298452 0x156430e86409383 0xbbc30a82b69387) (w 0x271e47c865a938b 0x27263b382471061 0x272e3ac82470ff1 0x273602a80590169)))) (q (q (q (w 0x10c24e7c85b061d 0x13fc29c49d18922 0xbac114830e93a7 0x27562be85428453) (w 0xaba4ebc0350865 0x167c47c49d985da 0xbcc4edc6610cba 0xbce30885971262)) (q (w 0x147a498c25f0621 0x277e31c89dd8bea 0xa7c2fc85510c75 0x198214fc30b0532) (w 0x207a32fc65f0bda 0x83c0c346618646 0xf3c42449e1806e 0x210e01c88429093))) (q (q (w 0x278249ec0591279 0x155c31849e182aa 0x16be2a985ae8c63 0x16a22d5c5530b55) (w 0xc541ad45a98aa6 0x140618c850086b7 0xcda1acc31506b1 0xc4c19c43378626)) (q (w 0xcee189833a8673 0x6ca0d8c1570361 0x154c2d641b382ae 0x15ee2a8857a8b5b) (w 0x6120c3c155030d 0x5540c4418582aa 0x34e16880d28313 0x22c2168c45b133d))))))) (q (q (q (q (q (q (w 0x154c4ae48b182aa 0x267e077829892bb 0x67a0cdc14f0335 0x53c0ce419f829e) (w 0x5ae0a6816a833b 0x5ba0b6c14d02d9 0x180c472416f829a 0x2456301891491cb)) (q (w 0x277a492c6091249 0xc4c46849df8c06 0x240e30c890291a3 0x256a2b8c1ef0ae1) (w 0xe0420841f583ea 0xed625983b48823 0x32290c14d0a41 0x19f400646858d0a))) (q (q (w 0x36341800c8cfb 0x79a341c6d503cd 0x1b6c0f346d58dae 0x1b5e385837083cf) (w 0xdc236dc70d06e1 0x1c4c1b8470b8e22 0xdc638a83708e1b 0x13f2206c7170819)) (q (w 0x1cbc27e47118e56 0x1c5639484fc8e27 0x13f238bc72d09f9 0x1d3431244fd8e4e) (w 0x1ca63a586248e4f 0x1bda312c7450c49 0x1d1c34f46f78e8e 0x1b263a386c88d3f)))) (q (q (q (w 0x1b5a341c7470d05 0x1d1c27e46d78e8e 0x18963a3862489fb 0x1bba360c7490d81) (w 0x1d2433e46ef8e92 0x1b563a486d48cfb 0x1c5236dc7490db5 0x1d0c34d47158e92)) (q (w 0x1b0e3a186c28d37 0x1c02366c7430d99 0x1d0c38247018e86 0x1c463a187108e0b) (w 0x32373c73d0dcd 0x1cf40f3400d8e7a 0x1c2e39e870a83cf 0x1a5a347c7230d1d))) (q (q (w 0x1c8c35d46978e46 0x1c1e39187068d77 0x1c32342c7230d09 0x1bf437d470d8e46) (w 0x1b1e37e86c68df7 0x1b4a358c6fd0d61 0x1bf434e46d38dfa 0x1bd637e86f48d3b)) (q (w 0x1af2348c6fd0d21 0x1bf437546bd8dfa 0x1bf63f3801e8dd7 0x7a1bdc37b003d) (w 0xc4c00f4317862e 0x1c8e3bb801e8627 0x7a18ac315003d 0xdd400f43198632))))) (q (q (q (q (w 0xe061c0801e86eb 0x7a395c79f003d 0x1f7400f472d8fc6 0x1cf63f5801e8e5f) (w 0x7a3a1c7ed003d 0x1f7c00f47458fd2 0x1d263e4801e8e8f 0x7a3a5c7e5003d)) (q (w 0x1ed400f474d8fc2 0x7e3ab801e8eef 0xe1200ec01d0709 0x4c1c247578ef2) (w 0x6600c83848027 0x1bf21c2c78d0ead 0x56c28046fd8f1a 0x34e0ac80d28a03))) (q (q (w 0xc62391c14b0e45 0x54c389431982b6 0x1c5e0a987168e27 0x1c5227ec15309f9) (w 0x54c388471582a6 0x1cae3b6872a8e23 0x1cba396c7850e59 0x1e5439e472f8efa)) (q (w 0x1d0e3cc87428e7b 0x1d1a3a2c7910e89 0x1dd43a447478efe 0x1d2e3c4874a8e93) (w 0x1dda3a6c7810e99 0x1d3c00f47578ee2 0x1d3e3038948803f 0x10423bbc903055d)))) (q (q (q (w 0x1774148437786ee 0x1de60b189448823 0x14423cfc5590a3d 0x22a414647b582c6) (w 0x23723eec1630f93 0x14fa3efc27304e2 0x18f23f0c1a70c32 0x124430284310bee)) (q (w 0x1f96137828e8fc7 0x1efa3f3c2f91141 0xd1c33f47e9868a 0x1fae22184470816) (w 0x1fb63e1857f0f7d 0xc2a450c3231041 0x58c14648a985ea 0x94c12e89889207))) (q (q (w 0x10d24a2c3110616 0x15f432849498636 0x256e2fa861d0a86 0x262611582350169) (w 0x9ec4f1c03b052d 0x278409b41f583ea 0x101446d49e1852a 0xf841b548db880e)) (q (w 0x279e1ee84ea93cb 0x176c14a815d0a1d 0x27a6215842501ae 0xa3a4f5c4a508ad) (w 0x83445549ed9196 0x1972455c63f0c7a 0x8440c349ef8c4e 0x17e414b82990076)))))) (q (q (q (q (q (w 0xa624f8c63f0c7a 0x7da0fac27b03ea 0xc1a4f9c25d04a6 0x64c29649f585b6) (w 0x23124fbc4fb0afe 0x31c08d49f98952 0x27ee2ad85b6818f 0xb4a4fec19312b1)) (q (w 0x280631589ff84f6 0x1782501c30d13e6 0x5340df4a058e2e 0x10544714a07829e) (w 0x352471c629099a 0x39c08f827d082e 0x282e23d83709413 0x1cd638687350ac9))) (q (q (w 0x22e2506c2770551 0x283e30d88b984f2 0x139a508c47b0849 0x27ba509c47b0952) (w 0x11e445f4a158c26 0xbb417a87da942f 0x279e23e89e69433 0x19a426a82f51429)) (q (w 0x287610481869437 0x287e36b87190901 0x14ba510c49f0c81 0x270c3274a238326) (w 0x176415349c38b6e 0x188423e8896944b 0x195432984e50b0a 0xc8c1b54a2793f2)))) (q (q (q (w 0x28ae0c882aa9453 0x16da516c66913dd 0xbd44f74a2f8ab2 0xbb41874a318cd2) (w 0xb8c0f386f89467 0xf842de4a35857a 0x28e616d830c946f 0x28ee1d080390671)) (q (w 0x9d42f04a3d886a 0x2906269844e947f 0x14b2521c6130cc5 0x19420c7c583031e) (w 0x1952522c2190436 0x92c523c2190436 0x292e334887e9493 0x23a2526c66b113d))) (q (q (w 0x186c2294a4f8646 0x1b5c398856294a3 0x85c5128a4494a7 0xac2884a258432) (w 0x295e0ff856294ab 0x27ba52cc66511b1 0x199450a4a5b8602 0x29762ee852e942b)) (q (w 0x297e10c82170559 0x1432530c04f0a5d 0xedc295450d89f6 0x181c45b4a638762) (w 0x29860268a6094cb 0xa9a533c38d14ad 0xb241714a6985b6 0x29b627d850a94d7))))) (q (q (q (q (w 0x241252ac16514a9 0x19c43eb49058c0e 0xe4c2884a6f8fb2 0x186c15c4a71871e) (w 0x29d615289f894e7 0x181c14e85f90c79 0x295c36f873694ef 0x29ee310865294f3)) (q (w 0x29f633486711065 0x20d216cc2d90595 0x29f653e88310cd6 0x197a53fc3930a15) (w 0xebc3274a818b2e 0xc4a1d7c4af09d2 0xa40e04a83807e 0x7400c872c950b))) (q (q (w 0x186c15b4a878026 0x2a2616d8652856f 0x113a541c1551505 0xe344744a8b894a) (w 0xcf4545438d8712 0x2a3639d85909517 0xc32547c6210ca1 0x19ac17a89db04be)) (q (w 0x2a463a0859093b7 0x2a4e1a787050e1d 0x166e2cd81ab0a75 0x7400980190e8d) (w 0x3f445b4a95900a 0xba44e34a978c1a 0x271e335825f04aa 0x109254cc2690619)))) (q (q (q (w 0x18ac31d4a9b8802 0x2a7e2b7863a953b 0x1d22550c41708ad 0x12a43864aa38032) (w 0x12a43874aa5895e 0x10145084aa7895e 0x2aa626a87fc9423 0x2aae12f825503ed)) (q (w 0x2ab60ac8155052d 0x115a557c703069d 0x9a43b14ab1867a 0x7400c87449567) (w 0xe242854ab59056 0x56447983848713 0x140255bc319062a 0x278c14c45018aaa))) (q (q (w 0x2ae60c981be93c7 0x4da55dc417062d 0x3f414c4abd810e 0x2b0604980b4957f) (w 0x13a2561c3c10b59 0x2b161ea83650762 0x2b1e0a781510555 0xd92564c39f0671)) (q (w 0xb3c3184acb867a 0x8d405042cf8cae 0xba211ac141027e 0xa7a318c66d12a6) (w 0x195e339829f8c0e 0x10ba4a9c6151241 0x159c31c4acd8922 0x2b46106826a959f)))))))) (q (q (q (q (q (q (q (w 0xc2a569c2ed0615 0x2b4431f4ad585de 0xc8c4f44ad18622 0x26ce30c89b293d3) (w 0x271e3088597138d 0x266a43cc45d10f1 0x154089499b80aa 0x15642854113856a)) (q (w 0x2b663348ad495af 0x259a56dc6691241 0xf842744add8ce2 0x2b86463845295bf) (w 0x14aa1f3c3e70b7d 0x9aa571c5810682 0xba41854ae5845a 0x21243314ae79262))) (q (q (w 0x2ba606b88549093 0x1902575c5750c81 0x17e44244aed841a 0xabc0c589909093) (w 0xf84272499185b6 0x2bc6037808e95df 0x2bce07080ed0e55 0x43257ac4ff0a31)) (q (w 0x1caa57bc0ed00ea 0x127c42e4af981ce 0x2bf611e85b895f7 0xeea57fc5850c9d) (w 0xed62c2833f076a 0x143a1ddc40f0859 0x27cc1834b018646 0x2c1602c81449607)))) (q (q (q (w 0x1a242144b07855e 0x2c26191842a8d13 0x109a57cc0f915f1 0xa9a585c46508d6) (w 0x22c2586c14f02a2 0x2c3e188830b059a 0xa5414c827d1505 0x9bc2f04b11886a)) (q (w 0x197c11c81449627 0x2c5e0bc8294962b 0x2c6630885970cb1 0x22b251fc2c3147d) (w 0x13ba456c40f08b6 0x13044a04b1b87a6 0x2c760e3853a9283 0xa5258fc61708a5))) (q (q (w 0x145421a4b0f961e 0x2c8e26b865e9643 0x1814510459d8b3a 0x15d4301887e9443) (w 0x274630289d0964b 0x43a593c5730c81 0x2ca60768137005e 0xf1622883c508a5)) (q (w 0x113a595c0790219 0x3c449b4b2d86a6 0x24de207845b0c0a 0x2b3a597c85b060d) (w 0x269c31f4acf8c06 0x2cc633984f0934f 0x174a599c4c909e5 0x159c54e45d384ca))))) (q (q (q (q (w 0x2cd627f851c953b 0x18f2464c4bb1191 0x180c4ca4b378ce6 0x2bee3028afa932b) (w 0xe6c21685f70c71 0x16f259cc605072e 0x21c05e4b3b87ca 0x189c4ca4b3d87e6)) (q (w 0x2cfe34d86f0932b 0x11425a0c0ef0265 0x13342284b43882a 0xa0415a4b45882a) (w 0x21ce3018872968f 0x223a5a4c0d70219 0x199431c4b4b8cde 0x2d3630186270ace))) (q (q (w 0x10b25a7ca89055d 0xad25a8c4910c0a 0x15c5704b53834e 0xa6a570c61b00aa) (w 0x2d56305817901c6 0x49e20c812701a9 0x1cba20cc8530555 0x1fdc00c8013003a)) (q (w 0x27fe17d89fe96af 0x113c22883571575 0x3b43974abb8c2e 0x8b42d64b5981c2) (w 0x5e413d8296845b 0x221e126888696b7 0x14e25aec6190561 0x185c1ac4b5f8c22)))) (q (q (q (w 0xdc25b0c53b0a7a 0x23aa5b1c39308ca 0xb7c44b48eb8c32 0xfc0c24b6585ba) (w 0x14bc110819a96cf 0x13fc3f04b698a56 0x2db633688a896d7 0x1a1a5b7c6710c7d)) (q (w 0x23225b8c0d901b6 0x254a464c485082a 0x4c55a495385f2 0x24f41574ab59056) (w 0xec01881d296e7 0x1f7e3ef828e8063 0x115a5bac0e50865 0x2dde0508351079a))) (q (q (w 0x13925bcc4610221 0x15dc28f4b7b86ba 0x151c5b543338666 0x179c2fa863a8aef) (w 0x40c515816c96d7 0x1b7436c86850d86 0x2dfe236872696fb 0x8e611c83cf0b55)) (q (w 0x16ae177866d0615 0x40c15580510889 0x2e0e07788b69703 0x183455f4b858c16) (w 0x2e1c191877a970f 0x5345c287830a1e 0x2c023bdc27902a6 0x1e0e3c18153029a)))))) (q (q (q (q (q (w 0x258a5c1c6071705 0x21ec22149638356 0x19cc077829e90f7 0x12542bd863a970b) (w 0x2e2611e830c970f 0x2e2e2cb86111241 0x2e36320847909c9 0x221a5c7c70b0819)) (q (w 0x1e2c0a583071402 0x1dac48e8a069403 0x1dcc58682db1402 0xe7c19b477b8ef6) (w 0x281e2fb84569403 0x53c4b24b918cc6 0x184432e496582a6 0x1dac03081c09727))) (q (q (w 0x17a42ff899e972b 0x1dee3bd8792972f 0x2e6629e83bd16c1 0x17825adc60b16b5) (w 0x1cc0864b9b880a 0x1dc1408722973b 0x69c5ce810d056a 0x15240ec47238c32)) (q (w 0x1c8c5ca4b9f84ca 0x1c8e0a6814f021a 0x221a158c27f0561 0x2b3c3c148f791ee) (w 0x41443d47838cde 0x189436b85850966 0xe3c23f87190d3e 0x109c214887708d2)))) (q (q (q (w 0x7940a6800b0012 0x12643c1878f09b6 0x54c0a885e10c3a 0x1e4c201877b0ede) (w 0xe9c109857a8c4b 0x18fc09b8603172b 0x35c339863d1743 0x1e4c24c87830c4a)) (q (w 0x54c0a885e10c3a 0x10e45bc41538806 0x43a3c1c41b0c4b 0x54c3c14ba388c2) (w 0x5340a8829082a7 0x54c06b877b0ede 0x2e9624f863c82a7 0x25325d3c5f70869))) (q (q (w 0x2cfc06f494d849e 0x77c005800505ae 0xa34148815303ca 0x1dec3b7814d02a2) (w 0x54e1df84f6800b 0x120259fc61f0bc1 0x175c4704ba98716 0x258a5d5c3af0756)) (q (w 0xe2c2df49638c32 0x9fc1694bad8726 0x2ebe01f833685a7 0x254a5d8c2db1711) (w 0xc424a9c56f0b2e 0x53c0df8bb3847a 0x12544d3414f829a 0x10bc3048a3a934f))))) (q (q (q (q (w 0xc425dac431026e 0x52e3c5814b11ee 0x52c3b989af1619 0x2b1a0a5c14f0ed6) (w 0x140058009020e 0x143918772800b 0x1bb44b2869f0f0e 0x77c33482d70f2e)) (q (w 0xa4406b814b03ca 0x5340a8878f051a 0x52c338877b0ede 0x35c43b40058f26) (w 0x2e2da8a668013 0x2e2a0a5c6691649 0x19c4459414d8cca 0x5461348a4c829f))) (q (q (w 0x2a720efc3991671 0x181c59b41e58c06 0x1dae33289948e47 0x27c21bbc48906ed) (w 0x19ac573476f8c0e 0x1dee3068b108ee7 0x2dda3c3c6731289 0x17b44ad478b8c2e)) (q (w 0xed625983b48f1f 0xff61ff837307f9 0xffe29e85ef0a81 0xe3229ec27d16a9) (w 0xf5c1da438d8716 0x15060b18876876b 0x236c5b88a0b0849 0xd9c1ec83d500ca)))) (q (q (q (w 0x1e4e00280db06ca 0x1e5e23d847d06e1 0x2c8247bc4fb11e9 0x18f431f8a770bee) (w 0x2b224adc0fd093e 0x18fc2fb8435007e 0x127c07e889d14ee 0x285c3da49658c0a)) (q (w 0x2e5409b499591f6 0x23724f8c63f135f 0x86415e80c114c2 0xaac0df8291051a) (w 0x140c9826f11ce 0x6fc0fe828c91bb 0x23760c9826f11ba 0x9bc46e80230521))) (q (q (w 0x58c27d81930382 0x282e38985e091bb 0x236250bc1690521 0x64c1554a678cce) (w 0x2a761ce8bae94ef 0x23ec2148b710f2d 0x185452d4ac7800a 0x1a142c386dc94b7)) (q (w 0x176413982710c9e 0x142ae85090522 0xaf415f82a695cf 0x864487852c961b) (w 0xd14295490f8436 0xd9420089489623 0x19a45c94b258882 0x206c5434b398c4e))))))) (q (q (q (q (q (q (w 0x2d562b7863e950f 0x15fc222804d0a61 0x1c343438717068e 0x142ed83b506e2) (w 0x2e2e334863e96ef 0x20d25c9c0470335 0x2e563e287d9138a 0x2ede36d8721096d)) (q (w 0x142a5dcc47909d5 0xc7e2ed831f0ab6 0x2eee08082770555 0x3725dec2210b29) (w 0x2efe00286790d32 0xcfc47883ad06d1 0x2f0e0fd816e9783 0x20e25e2c0e30221))) (q (q (w 0x117c08b483981ee 0x2f2607b810c978f 0x2f2e1f083e30ec9 0x2ab40f9824d165d) (w 0x3dc14a81710c1a 0x7dc5ce86fc979b 0x9f45568839179a 0xa540b8829904f6)) (q (w 0x158a41cc60d01ee 0x176c287850b0406 0x4c00e801e979b 0x13c25e7c7630032) (w 0x40c5df415382a6 0x11ac2724bd18202 0x8842de446788ce 0x175c57f4bd3842e)))) (q (q (q (w 0x255617a895495ff 0x16dc2de81ff0e69 0x1036235840c97ab 0xaa4153804d020d) (w 0x2f6602b844e97af 0x2f6e30f84b10c9d 0x225a428c8510ca1 0x2f7600284b10966)) (q (w 0x2f7e1f883eb0025 0x139a5f0c66714b5 0x289a5f1c4e90716 0x1433c4a27800a) (w 0x36002800c8cf3 0x236a33ec0050cf9 0x1434348db800a 0x19fe002867e8d0f))) (q (q (w 0x1b72342c0050d09 0x1436f46dd800a 0x1b6600286d88dbf 0x1b52341c0050d05) (w 0x140f346d5800a 0x1fae00287ea83cf 0x29e244bc005112d 0x1451a4a79800a)) (q (w 0x2d960028b64946b 0x2dc23efc0050fbd 0x145be4b71800a 0x1a14368819c800b) (w 0x2ea4385871c96fb 0x2f9634286dc9753 0xd1c2c8867f0e75 0x2f9e41b88e10766))))) (q (q (q (q (w 0x13fc0d385470a75 0x20040b187a297d3 0x2fb603c81d297d7 0x17325f7c3e30ecd) (w 0x1a143624bf18b5e 0x1b340cd4bf382da 0x12b432a4bf58db2 0x2fe6039811497ef)) (q (w 0x7400980190e99 0x1a1c1b84bfb9022 0x2ffe0c9898297fb 0x300615585dd0a59) (w 0xa4257ec55915f9 0x117427b4c0382c6 0x84e1098136980b 0x43a483c157120d))) (q (q (w 0x17c41594c0797b2 0x20c05a4c098bfe 0x16da041c07513e6 0x302e2c2864f075a) (w 0xc8c214828b0a21 0x12cc19f8440981b 0xd1c5b88712981f 0x19f44404c11868a)) (q (w 0x304e0b3828c9103 0x185c0d483570a7d 0x305e0608bbe982b 0x306625584a70e1d) (w 0x23ba60dc21b0b21 0x68615787e70342 0x2d4a3f3c31d17f9 0x62c4b948ef8c32)))) (q (q (q (w 0x307624c863e96a7 0x18ea60fc1a70a85 0x30862a885570c06 0x2ebe28b8baf0a31) (w 0x308e40d8c211059 0x153c476818b0a75 0x18ec61085e3150e 0x154c2ab823d105a)) (q (w 0x15441c1837f06f2 0x30863d583050aaa 0x17242a28a29150d 0x2f3c1fc83e300d6) (w 0x154c3d58c2104d2 0xdfc5fd83050aa2 0x2b1a1fcc38306f2 0x19c1d9855b11b6))) (q (q (w 0x244451b85bf00c6 0x308c19183e306d6 0x98c1328bcf1056 0x2fec182823d07f2) (w 0xfe61c1837906fe 0x20aa2e4c61917d1 0xf8c1f0876304d2 0x2fa602b83589453)) (q (w 0x1f52610c0f10221 0xc6c5654c2385da 0x1fdc24c83f89597 0x155c31f863b0c0a) (w 0x7121fcc3050aa2 0x240864c2580d6 0x14ea613c1b90013 0x58c0e24c298a8a)))))) (q (q (q (q (q (w 0xfe61fc882c9857 0x2c72616c0f70221 0x73e2aa8553039e 0x17629d805d0a71) (w 0x20b258ec5550aa6 0x57414b8c2f8c0e 0x62c0e587ab037e 0x2212618c7c1047a)) (q (w 0x2c74618854300ae 0x30c63e085550aa6 0xa6430080d10df9 0x30bc2aa855713c6) (w 0x3461fc87c11862 0x3444f1c5e3133d 0x115a068c3f90f82 0x18ec41643f986ae))) (q (q (w 0x154418285570bd6 0x181c31d40d181a2 0x20b4617c5510aae 0xa9a619c3051863) (w 0x64c0e14c358326 0x30d61378c34986f 0x1eac41182db1846 0x224c4174c238f82)) (q (w 0x2f3c41583e505ea 0x8f4611826304ca 0x208c1c1837f06f2 0x255a068cc3301a2) (w 0xabc3ea489382ba 0x62c619c1931847 0x34411e806b0386 0xdfc1348bcf0f56)))) (q (q (q (w 0x1f5261cc3790706 0x180c4164ab99572 0x148c2a64c3b9036 0x15440df815d0a32) (w 0x1eaa61ec7ab0aaa 0x30ec61e818b1866 0x206c61c80d1047a 0x30e62bf8a369867)) (q (w 0x58c3e080ef0535 0x64c11e81bf02ba 0x178c2f986150faa 0x154c06887ab0cb6) (w 0x20b214dcc330aae 0x6ca14dc29b0cd2 0x30dc3ea82af15c2 0x1eac29181f300c2))) (q (q (w 0x2b86068823d022a 0x30dc415806b1565 0x1f0415b87d513ee 0x116c3fb832311ea) (w 0x13ec068823d15c2 0xa6c4178c330f56 0xde41bf8383152a 0x9e44f182b28537)) (q (w 0x30cc0688bff0faa 0xaba14dc29b0f56 0x8f40df89e38316 0x1eac619816301a2) (w 0x2f1a4fbc29b0f82 0x27dc55c4ab381ea 0x8f414d87c102c6 0x18ea14dc7ab1866))))) (q (q (q (q (w 0x15443348adb0bc6 0x20b42ab855301a2 0x178c2f9899e93ef 0x20b43348c2e9573) (w 0x30be078810c95c3 0x98c5e7823d1675 0x15fc1bc838306fe 0x20bc14d82651056)) (q (w 0x184432d429b93ee 0x145c2f181ce93ef 0x73e2aa85510a36 0x2a1c59dc06b1855) (w 0xe0c1bf83790a8a 0x30ee2f185189867 0x5740b1853b1036 0x30f60e181c50316))) (q (q (w 0x2f3c2a8823d00d6 0x208c13287ab04d2 0xdfc1c185550536 0x30f261fc55306f2) (w 0x30f62aa85510aa6 0x2d9e28c8b670a2d 0x31062aa855103de 0xffc29c81c71875)) (q (w 0xc6c1f28365067a 0x15542a88553039e 0x98c5e7829b1046 0x73e1bc838306fe) (w 0x1a1408680d7142d 0x2eec08182dd0dba 0x185c3088805105e 0x30ee13782ab054e)))) (q (q (q (w 0x35c22d86051285 0x19c18d8ae70fee 0xd94488864d00c6 0xcf41ac882f06d2) (w 0x89461d853915b6 0x6a43ea826f054e 0x3440c581a70392 0x154c2aa829b1046)) (q (w 0x16fc416855d0b7a 0x8f41318bcf07ca 0x30fc41581cf150e 0x7261bf83790706) (w 0x15c007818903ad 0x7bc0e483ff16c2 0x208c2aa837f0aa6 0x20ac14381cf0536))) (q (q (w 0xacc0d84189987e 0x14642f185eb163a 0x6fc476815d1036 0x1eac2a881f30316) (w 0x35c49c41c98aaa 0x1f545438541039f 0x14ec2f186191882 0x6243d58c3d0392)) (q (w 0xdfc1bc8553047a 0x208c06885550706 0x17820c4c2870536 0x1c442f041c98816) (w 0xb7429086d90196 0x57c0b0806505be 0x6fc0e182ab054e 0x30cc5e74ae784de))))))))) (q (q (q (q (q (q (q (q (w 0xdfc1bc823d04d2 0x2c7614d88230706 0x2fea5b0c0d10615 0x2a54324845d146e) (w 0x4542908bbb15ce 0x584030804505ba 0x23b415582a702be 0xdfc1bc81bf0386)) (q (w 0x2e32573c26f0706 0x2fec33b84ad1452 0xe0c1bf83790aae 0x2b9a514c6450aa2) (w 0x8f414d882b184e 0x6243d58b1d00c2 0x2f1c5148804971b 0x3643fb845b0c12))) (q (q (w 0x192c2f04a2981ae 0x129408c8140978f 0x4042058443019a 0x2fec19e89088233) (w 0x2a5430b845d0a86 0xde42a98a290232 0x3442aa838306fe 0x58c411881b16c2)) (q (w 0x62458e882b038a 0x45414d826f047a 0x1c3c18e83668233 0x10ec235840d069e) (w 0xaa432985850bc2 0x1c2416e8a8f0c42 0x1a1c00685210e2e 0x1bf2206c67f0d0a)))) (q (q (q (w 0x2fc08c806f00ea 0x58c0af8161081a 0x2b9c0c88b8d038a 0x20ac137829b047a) (w 0x6243d58b1d04d6 0x20b208cc1f303de 0x20bc308826b95b6 0x208c06885530232)) (q (w 0x4660688c230536 0x1bf2206c0ed0219 0x18420648a7914e 0x8f40c587ab0386) (w 0x46429981af114e 0x3440c4829b1046 0x2b9c135882e9453 0x1f5458e882b0aa6))) (q (q (w 0x4640c585331452 0x208c068823d0f56 0xa4208cc1890536 0x4341b280d70a12) (w 0x154c61d8543067a 0x110a135c26f0aaa 0x102c25885338202 0x185c33e86db100a)) (q (w 0xcf40ce85430d96 0x14241b5836500c6 0x1614135800902d2 0x208c2aa85530b0e) (w 0x262ae855b07ca 0x22135c61115b5 0x16f40e881cb036a 0x16fc416826b105e))))) (q (q (q (q (w 0x8f41318bcf07ca 0x151c54382651056 0xde41c181890232 0x34414d882306fe) (w 0x4640e58c230aa6 0x70a004c0d10312 0x34417f411980d6 0x243e0829b1046)) (q (w 0x38c07986fc8313 0x9ae02d814483a3 0x51405080af1109 0x2be068837f03e6) (w 0x11244bb8bc50629 0xdfc1ac878d015e 0x2bc00487c0815f 0x23c4252826a815f))) (q (q (w 0xd5c402833d01a2 0x34614d8823015e 0x15c0048bc90f81 0x2be06887f7015e) (w 0x1f02068c3231035 0x154086800901de 0x150c29c81cb0362 0x240c487c11572)) (q (w 0x208c2aa81f30aa6 0x1112004c0af0536 0x124c27940af9102 0x6c648b82a68313) (w 0x15fc42685d51621 0xd66145842a8537 0x11264e0843f0559 0x14623c6c02902d5)))) (q (q (q (w 0x1a1c3844a298c12 0x2b9e08f813e950f 0x220a47bc32311ed 0x40c4c248838cfa) (w 0x64c4c94985869a 0x2c7607086fc9623 0x29760c98a5d054d 0xa5e2f185f3052d)) (q (w 0x225a5b0c0d91101 0x12b42724b8d8b06 0x14a451b4bc987c2 0x15742ad8896979f) (w 0x309e4bb8aba9847 0x10a202dc05b06b5 0x57428f4c338646 0x30f600483069877))) (q (q (w 0xc7419288db084d 0x12bc2c5864e987f 0x131422c84ee9883 0x311634187309887) (w 0x24be2098281125d 0x311e0b2832b0a1d 0xd360ca834d1381 0xf641b5838f09d5)) (q (w 0x312613b85e09383 0x312e36c81910cfd 0x197a626c621112d 0x19cc1864c4f8cda) (w 0x314e2c386d898a3 0x16da62ac1a7055d 0x225a62bc5bd03fe 0x1c7423f4c5988fa)))))) (q (q (q (q (q (w 0x1c76259870b8e16 0x13aa62dc38f0e15 0x180c28f4c5d88fa 0x246a62fc5550aa2) (w 0xb1c08e4c618012 0x319636a86ca98c7 0xc3a633c00913e9 0xd92634c2f50cda)) (q (w 0x672635c3ad0762 0x9433f4c6598ca 0x2eec0df81c30206 0x164460d8221055a) (w 0x31b638786db0e72 0x2132637c3250d0d 0x1cc58e4c718c42 0x30763398c1c963b))) (q (q (w 0x1bc0874c738aa2 0x2044639882c98eb 0x29761a28a5c9023 0xa32639c493085d) (w 0x19dc1884c7783f6 0x31e640884db0012 0x31ee32084791791 0x155c2d88c790c0e)) (q (w 0x31e6408882f0aa2 0x20ac41686711861 0x20fc41b4c3198f2 0x31f60778b7898f3) (w 0x14b263fc3230fb9 0x15fc4a78c818baa 0x62c4c988229907 0x229a62ac2af18aa)))) (q (q (q (w 0x1640d9861915ee 0xbb40a282af16e6 0xb5a0f9c37f03e6 0x20f2642c6830dda) (w 0x1fdc12181bf054a 0x15442ab815f1442 0x241868677190a 0x1f0440884ad09b6)) (q (w 0xb7c16e82db1862 0x1faa643c5b1105e 0x57c00286d90202 0x1f94146802902c6) (w 0xb741378811095a 0x19c44164c8985be 0x3224643830d1056 0x1f04417800905b6))) (q (q (w 0x155c63d4c879862 0x13922abc8110aa2 0xf640b0881b14e2 0x20ac6368be70a8a) (w 0xffc2a185e30aae 0x208c080833d0766 0x20b40c5818d11c2 0x19544fc8c350552)) (q (w 0x9bc64388e7107e 0x15542a981f30faa 0xe0c1bf84db09b2 0x204441784ad0872) (w 0xe0e3d58c310f82 0x204425682ed18a9 0xcf42f1854289b3 0x62c47088230aae))))) (q (q (q (q (w 0x239c41f88cd105a 0x15542a98c3d05b6 0x1f041c184d90faa 0x204441784ad1862) (w 0x208c2a485ca89b3 0x20fc41688370ce2 0x154c26c882b18ce 0x20bc25680090aa2)) (q (w 0x10321c1c3831022 0xbbc18344d980ee 0x2c462528b108aaf 0x4ca5f3c47915dd) (w 0x8942de4c3188f2 0x2417a830698ab 0x40c33f43838706 0x31ee230811498db))) (q (q (w 0x14b2643c1991309 0x1a92644c21d044a 0xa4645cbd7001a 0x239c146804d0182) (w 0x323613787e5086e 0x116c647c035066d 0xde61bc8111021a 0x5740b1881b0a3e)) (q (w 0x1544147828d01ae 0x17ac1c188050aaa 0xadc15987c104da 0x1eac1c188050c36) (w 0x15465c1882c856f 0xc8c41585451035 0x14ec19e83671212 0x64c41186170a86)))) (q (q (q (w 0x20442aa85530316 0x20ba648c383100a 0x432570c1b115c2 0x185c2a1835703a2) (w 0x64c648882300c2 0x15542a98ae10316 0x20142a887d518ce 0x3dc1bc41d18706)) (q (w 0x7443fb42d185a2 0x1eac1c1880505a2 0x14f4068836a83a3 0x1cc3b186fd07c6) (w 0x2044030807700f2 0x34641c87f7110a 0x242441541d183a2 0x14ec40d833d0a8a))) (q (q (w 0x58c0dc86170a86 0x30d4146818b1046 0x15542a9826f11ce 0x15461c188051022) (w 0x58c40d837918bd 0xa3c14680d702ba 0xbbc417882d122e 0x20142a887d5056e)) (q (w 0x1f043d58c670706 0x3b445342b783a2 0xbb430d82af034a 0x229c03b810c86f3) (w 0xbb430d82af034a 0x32343ea437986f2 0x319c1c1880506f2 0x74615b81d10f82))))))) (q (q (q (q (q (q (w 0x58c191841111e9 0x36c192842a856f 0x1a84099867d08f2 0xde605f8107023e) (w 0x324430588b70fa9 0x18401981c1030e 0x5743d581ef021a 0x1fda0c3c0ef052a)) (q (w 0xe0c402818705a2 0x1a0a068c0d1030f 0x19a4376882f05be 0x16fa0f7c82d05ae) (w 0x7bc12182d1840a 0x20b4338882b07c2 0x2416d830d057a 0x13920e8c81103a2))) (q (q (w 0xcf43c9842306c6 0x6e430b854310ee 0x30d40c58c911046 0x15542a981d111ce) (w 0x31843ea8383100a 0x74606887c11022 0x1fdc0f7c45b1841 0x20143d581d106c7)) (q (w 0x2c740e941d18706 0x35c018887702ba 0xde437e40318012 0xc4086807700e6) (w 0x239c154818b009a 0x9bc004830705b6 0x1f041c18c610faa 0xd8c0e8800981a2)))) (q (q (q (w 0x21b2018c383100a 0x17fc22b40d18646 0xd8e02b845683a3 0x322a0f9c4a503e5) (w 0x1a40dc829101b2 0xb6c47381911922 0x1eac61e826f0706 0x7cc3ea81870f82)) (q (w 0x301c1ad41878062 0x113c228861706fe 0x61c3fb840f08b6 0xc41c18805094a) (w 0x61e0c387f701e2 0xdfc1ad40098012 0x113c228861717f2 0x243fb840f08b6))) (q (q (w 0x12941c18805030e 0x36c33f40098062 0x61e0ae88768063 0x7ce1db83ad0b79) (w 0x11041bcc04f182d 0x7121bfc403107a 0x2f821c1c02302ca 0xb40e244118992)) (q (w 0x154e08186868aa3 0x155602c82310365 0x109237ec66f130d 0x17823b1c32914fe) (w 0x184446c479388d2 0xdbc23f47ab8b2e 0x1f562018c328f83 0x1f6a3fbc3290849))))) (q (q (q (q (w 0x286442e882905fe 0x186445c42ff8c0e 0x67a402c8270fb2 0x20460e081c5042e) (w 0x70217fc4b305fd 0x19cc3b7481b80a2 0x208e17a8b388edf 0x20ae320861d0c9d)) (q (w 0x5bc0e181dd033d 0x1f62416c8111786 0x1ca42f0482f93b2 0x1b2c362882c8e53) (w 0xdc2436c67d0d0a 0x2f0c0e048a7863a 0x1f6a45cc193186e 0x70a4c3c7d910c6))) (q (q (w 0x2b9253fc1c11786 0x197c501820d0b86 0x181c3348a4b061a 0x1e14410881f05ea) (w 0x89417145c38012 0x2b86090813c9407 0x1f143dd84110f8d 0x7f46424ae58f66)) (q (w 0x2ce662d8426963b 0x3bc4f04bc38852 0x1afc366882c93c3 0x29fa5f0c6d70e1e) (w 0x20b2151c5e10546 0x13f438986bf0da6 0x17842348be0980f 0x32643680c9180e)))) (q (q (q (w 0x1c4c36284690545 0x404343868506e2 0xcfc1af83450192 0x326027838f0806) (w 0x322151c627159d 0x100c220883d064a 0xc9419f8bfc8193 0x109c064842897c3)) (q (w 0x223a064c7d50806 0x15942db47d58ce2 0x17b43914c078486 0x271415a8817106a) (w 0x1eca391c98704f2 0x1c8e39187c710d6 0x20d24c3c6730621 0x205a4e2c98718d2))) (q (q (w 0x271440a8c3d90c6 0x317e5c187da938b 0x1542630c2c30bc1 0xecc5174551804e) (w 0x26e44664c678756 0x6bc29f4c699906 0x18f444a830a991b 0x187454482b2912b)) (q (w 0x55c0fb4c918bda 0xacc15a82e505d6 0x301c2de4c938012 0x8c5424c078766) (w 0x8c01481c4950b 0x24c037805e992b 0x22de30588b6992f 0x252a64cc7d913c2)))))) (q (q (q (q (q (w 0xa544f0830702aa 0x35c1bf8c95047a 0x2414380c908f2 0xeac1d985b69297) (w 0x110402788809937 0xa7a64ec83d0806 0x181c3e78673155a 0x261c5bc4c9f94ca)) (q (w 0x110401583789943 0x324201883d084a 0x252e4a5828706f3 0x328e0c5835f0385) (w 0xa4a652c0db16c1 0xdc2653c15f03fa 0x195432983b30c3e 0x2f8416e88c49953))) (q (q (w 0x21dc0b1815f0a42 0x1104027826f0202 0x109c214838f107a 0x81416b4cab8806) (w 0x2d82656c5110fba 0x20f42018441009e 0x304459f4b6181b6 0x100c191831d17c2)) (q (w 0xc8c4364caf81b2 0x2ecc64a486d8056 0x3243dd867306fe 0x8142b14bb39296) (w 0x32c60b187790526 0x32ae43b81611955 0x1f4440e878512cd 0x17e46494cb38012)))) (q (q (q (w 0x15d431e87d70bda 0x18fc65986031696 0x2b4c3e84cb38ce6 0x1c4415e86d8996b) (w 0x18742f0893f0ca6 0xd1465a86030c7a 0xa3c0b1815f1966 0x110464e82730522)) (q (w 0x100c21384790ce6 0x1b2c4a7819e927f 0x7f410b86d51966 0x7140e085d904e2) (w 0xcac01382910526 0x1104027893f02c2 0x109c23c8429107a 0x207249fccab0806))) (q (q (w 0x243e8878515ba 0xd7c1a28810996b 0x32e65b0893e996f 0x32ba65dc3231329) (w 0xb7453d4cbd84de 0x9bc0af8520997f 0x1d7c42d8a988a43 0x18f430187850af6)) (q (w 0x178403583870c3a 0x64c462871308fe 0x7f40e281bf054a 0xa3416b863f03f2) (w 0x109423c8cbf0a42 0x32e41378cbb197a 0x2dc433f871f0de2 0x19cc49f80db01b2))))) (q (q (q (q (w 0x20f42018441009e 0x3272462c0091766 0x58c195829104e6 0x147a49fc4030852) (w 0x203c27f87770aea 0x11040ae82ed068a 0x1f3c20184290636 0x2449f880d0c06)) (q (w 0x7044dc8916927f 0x1f3c49f829106be 0x32ac20184290882 0x148249fcb61122f) (w 0x1845d1452182c6 0xa3416b81fd038a 0x24fc1378cbf0a42 0x36c06c867f0de2))) (q (q (w 0x2ecc462891701ae 0x110402784390836 0x1f12462c83d0806 0x328a48bc8c51296) (w 0xbb418382af047a 0x100c21484410fb2 0x85c6538c84927f 0x7040e282711297)) (q (w 0x58401382910526 0x24fa4dcc4030852 0x100c220804f194a 0x24c02f493f907a) (w 0x47c040873d16c3 0x1d9c23c8133026e 0x62c1af806b084a 0x7f40e281bf00c2)))) (q (q (q (w 0x32fc290828d05ae 0x35c06d867f0de2 0x24fc13781011956 0xcf402788c5122e) (w 0x2316201883d0882 0x1b6c22a834b1021 0x11f408286a10d4a 0xac01484251422)) (q (w 0x1104027837f0046 0xd2e41e80c10806 0x1c34121873f1835 0x32a41d986210dbe) (w 0x64c23e86550ca6 0x10945088a47054a 0xac0148c950382 0x3241a5837f0046))) (q (q (w 0x23142018441107a 0x188415e86528697 0x1e5c37a82d688ab 0xa3c19f84551023) (w 0x5840af8c9d04e6 0x245e20184270882 0xa4413989b91939 0x11040278ca5122e)) (q (w 0x6fa48bc83d0806 0x24fe15282d703fa 0xecc2c8847d1791 0x239c32a8ca9031a) (w 0x1484146893f186a 0x19fc3a086f1197e 0x40465580db16e2 0x13c1a5891704de)))))))) (q (q (q (q (q (q (q (w 0x231441e84030882 0x231664c87c48697 0x1f6c48082a30fad 0x20744a9863e8547) (w 0x2441087851032 0x20cc4348812922f 0x245c30189df0ace 0x16ea151c31b0546)) (q (w 0x245e12081c30442 0xa8c41a88710fb1 0x9c436c891714fa 0x11a42f0856504da) (w 0xd145f0835d0e2e 0x19fc342835f0e6e 0x5840b1815f0d0e 0xe3c23c840302ba))) (q (q (w 0x19f43658cb68547 0x100c220804f0852 0x252c0e2493f907a 0x9c449f80270382) (w 0x10a415182910526 0x100c220804f084e 0xcfc36b42a3907a 0x24fe1c7847f0e32)) (q (w 0xb5c376834509f9 0x13f620184690bc2 0xd144a5c70d0e2d 0x92c0e14953867e) (w 0x16540cf80a70b6e 0x1fc04881490aca 0x1b94399873b0da6 0x1c4c34786970d76)))) (q (q (q (w 0xd7c1ae87170e22 0x13f42f081e3068a 0x100c49f836f08d2 0x1c3439444fd871e) (w 0x13f2347c33f12a6 0xa44147816302be 0x10a4151800304e6 0x100c220804f084e)) (q (w 0xe1a580c9107a 0x1b62151c6150571 0x203215cc2430482 0xd7c43644fd8932) (w 0xdb43e04697868a 0x13c65280028d77 0x1b9641e84030882 0x13c394c0c11101))) (q (q (w 0x1f0641e84030882 0x10940c584790e45 0x8c01580290382 0x100c001834b0f82) (w 0x1c5c3c940038dca 0x10a40b1838f17c2 0x100c1378877084e 0x6e41b546e5868a)) (q (w 0xb0c393479391ce 0x21da436c4690f83 0x1b924dcc0db02c2 0x1e4a372c9b90d0a) (w 0x11fc393838b0592 0x1e4e38f842308d2 0x63447382190385 0xc741b88623000a))))) (q (q (q (q (w 0x57c3c9842506be 0x1619f826f0806 0x10940fe835f0389 0xa34161886d05ae) (w 0x17841378403000a 0x1bc4201826f1822 0x8661b081c4800b 0x8640dd800b06d5)) (q (w 0x158c0f18b0d0b2a 0x1ed45388205195a 0x58c19188fb18fe 0x100c19f8345000a) (w 0x1bc434387410e6e 0x40c37289b90cfe 0x88c04840058202 0x206426482f28017))) (q (q (w 0x244108785103a 0x1eec43188148433 0xb242f04223902e 0x2052179c2a70587) (w 0xdfc06443619942 0x20f42018441000a 0x2cca311c34b0006 0xd844e287c70cda)) (q (w 0x8f406b84390836 0xac2128479192a 0x110400280c90c46 0x100c001834b107a) (w 0x8c015836b07a6 0x110400280c90c46 0x100c001883d0696 0x165bd84248007)))) (q (q (q (w 0x9cc3478c61051d 0xd86201895317c2 0x11f43cb8b710852 0x188e19f840308f6) (w 0x20f4220804f000a 0x16001834b0806 0x1ef43e28b4d0f85 0x29f418846e58f8e)) (q (w 0x8c01481c5047a 0xdfc01189e506fe 0xc00280c90846 0x227437246f18696) (w 0x141bc479394fa 0x91c0a340058de2 0x8142b184e90b7a 0x1ed43ee83ab0766))) (q (q (w 0x1cdc23e84230f2e 0x36433f86b716e2 0x20f40278c3301b6 0x20ca1bcc4030882) (w 0x243cc87db12ce 0x141bc88fa8757 0xb621bcc4030006 0x67c15280c7818e)) (q (w 0x1cdc35486c90dea 0x13c52b8a790e62 0x1f1a0cfc1ff042e 0x278446282d99716) (w 0x1bbc06386d48d93 0xa940a386b50d56 0x91c2da84e90d92 0x175427d8559033e)))))) (q (q (q (q (q (w 0x70410b81ff0bba 0xa41c18c4714aa 0x11ec23e837f0046 0x140c001834b08f2) (w 0xde406480d7000a 0xe2018441107a 0xc212832b06fd 0x100c1bc80c9000a)) (q (w 0x185417c89ee8007 0x18e43c887d70aea 0x243018627159e 0x199c3328812800b) (w 0x3261a38360818f 0x1f4440e866514b5 0xf3c5938ab4833f 0x5040a286630246))) (q (q (w 0x19943eb86150602 0x189c0cf8603000a 0xa8c02c81b2800b 0x197c2fc859f0b2e) (w 0x30ea151c6150cba 0x9cc32082910bea 0x180c18d8479020a 0xd2e022836885f3)) (q (w 0x2f8217cc43f05f2 0x11141b0c31d068e 0xc04151814486f3 0xdfe52d87ce8547) (w 0x1f5a1c1c0491035 0x31c65d459f94b6 0x1eac3e945b58806 0x306433f834d14b6)))) (q (q (q (w 0x100c33289950652 0x23409b4329894a 0xf3c0fb8ab50942 0x48c09082390b46) (w 0xc040a081450cc6 0xca43c887d70c2a 0x35c25286270b6a 0xca600480d901b6)) (q (w 0x111402680450381 0x29c43fb434d8706 0x223c65a438386e2 0x67c3b5859e8b47) (w 0xa8c418419f894a 0xeac0cf82a38fb2 0x168a0cfc4a514fa 0x19cc569459f8ce2))) (q (q (w 0x167c40987d70b6b 0xfa45b981448b3f 0x19d427982ed07ea 0x167c3ec8831102a) (w 0x147a1fac42708f2 0x2dc41a6815d16d6 0x13f4301856706e2 0xc7418d84030b46)) (q (w 0x19c42d18479084a 0x126465944fd8806 0xaba27ec4fd1026 0x19d4176896702ae) (w 0x13f43ec8831102a 0x12b425884b307ea 0x242528403033e 0x32c433f8732833f))))) (q (q (q (q (w 0xa44538832b04e6 0xfd60b184270852 0x29f41d583290545 0x58c1a683f5094a) (w 0xa8e2018003033e 0xa8c25884b30705 0x58c1a683f516e2 0x67e0018403033e)) (q (w 0x205a151cbad0e15 0x1194151432986fe 0xbbc51642a383e6 0x17e4437437f8c2a) (w 0xfd633988168707 0x205227eca190615 0x167e41a87d90b56 0x13f41fac66907e9))) (q (q (w 0x57c39a45a38b3e 0x62c11e81bf0b7e 0x1f6c50c82af060e 0x198a333c4fd0cd2) (w 0x1f6417786150706 0x2f542be8667106a 0xe0e252847d09ba 0x15f45258afd0619)) (q (w 0x199e3348a190cbe 0xe0c21380d716f1 0x168c26d84ab094e 0xc20184390836) (w 0x100c5e14383833e 0xc25684b10966 0x18845ee45a38706 0xa240e185e10482)))) (q (q (q (w 0xd34032804d02be 0xdc41b08b71088a 0x12cc258840316ee 0x1aae18e80d901b6) (w 0x1b26519867316f1 0x48c08f80811545 0x13cc099813707d6 0x1b243e787550ce6)) (q (w 0xa8c1c3823d048e 0x1aac21284790e16 0x10e420d85a301ae 0x12c425684a50806) (w 0x67c1c180030966 0x83418342a38012 0xe0e214831b0a3e 0x18403a89c90385))) (q (q (w 0x6041c180d7021a 0xacc2f582810e7a 0x6cc27f86190eee 0x5140c580590462) (w 0x207c3ec82ed055e 0xc25284030546 0x67e004819f0b62 0xcac5b182730d0d)) (q (w 0x109c21487790522 0xec4057423182c6 0xa44118832b04e6 0x2be0b184030852) (w 0x29c42328c1908fd 0x19fc38f8323084a 0x2bc06d80d916e2 0x100c0cf8163069a))))))) (q (q (q (q (q (q (w 0x40433c40af8006 0x11fc49f8719088a 0x404066419f871e 0xa8e08084448463) (w 0x12b460c867f0192 0x10a4585838f033e 0x9bc5c089b9084e 0x8942c940c98806)) (q (w 0x1c5c0c98c350a62 0xdbc23685e11822 0x67e3a0840304de 0x1c4c2f082c90e4d) (w 0xd3613788e70a62 0x1c4c14687c10bc1 0xda41a681930372 0x12dc1d883ad076e))) (q (q (w 0x14721a6c72504de 0xfd432f88210c06 0x20d462788148707 0x2c34146815d0706) (w 0xb6c2be858305c6 0x64c61a854d0a62 0x304427c87170a46 0x11b40cf85e10b62)) (q (w 0x1a145b884a5069a 0xc6c06c800d0df2 0x14c20cfc40304de 0xe0e0c98c350c9a) (w 0x67c25884b3114d 0x100c1a6419f96e2 0x192c505434d96e2 0x164e15582a90326)))) (q (q (q (w 0xd342c9843f06c9 0x1094232847f0716 0x3245b8871f033e 0x9bc5c089b90006) (w 0x10920cfc0af0806 0x12ac60c8797063a 0x3645b8867f033e 0x2e044dc80030192)) (q (w 0x326057840304de 0x184431e8499101d 0x67e313865d0bc6 0x23ec538846508fd) (w 0x2dc438f81630806 0x30643cb87f6869b 0x2dc433f834d0956 0x3240b1887701b2))) (q (q (w 0x2bc13789b91702 0x1112057c0030806 0x3261d883ad0696 0x184427f85971851) (w 0xec408284448697 0x2dc400683710d4a 0x41606c80db0806 0xd361a3806506cd)) (q (w 0x20b223fc1930a61 0x168e222899906be 0x20543e789050f75 0x1eec33787c28d57) (w 0x191c2bf8a048d93 0x1bc610181c48ddf 0x19453f804d0889 0x32438686c5068e))))) (q (q (q (q (w 0x2c2c59c40c98002 0x1be600184030852 0xbfc298818b0e45 0xedc2598ae5172a) (w 0x109c23c86f90762 0xbfe05780030806 0x18545ea83011379 0x1f1c3d986e50c4e)) (q (w 0x317c33380048dcb 0x137423e86e50c0e 0x1294201842708f2 0x12b45ca84a70956) (w 0x16057800305fe 0x1f1440f88b70fb1 0x1b1436885a285ff 0x1a5c22245a38182))) (q (q (w 0x199e01584031102 0x327c3e38a5b0f65 0x35c25282ff07ea 0x1c342d186668d2f) (w 0x100c015831d0192 0x199e2fa85168b47 0xc3c05983c31279 0x43427982af028a)) (q (w 0x1eec3d982ed0ce6 0x168c2128479193e 0x12c406b84a50806 0x35c17f86970966) (w 0x2ce00280af0006 0xbfe3e3837f0f65 0xc2a187c4ad094a 0x1f6c50c837f8cd2)))) (q (q (q (w 0x12b406b830f14ca 0x1405984ad172a 0x11fa002c0af0006 0x197c3df87e90afa) (w 0x189c4aa82f50c22 0x254c5e340b38ce6 0x40413b84450552 0x1f1c25983710d0e)) (q (w 0x1eec06483250166 0x10a41c78b0b094a 0x2182187c403084e 0x145a063c0c70c0e) (w 0x13fc2b386978a8a 0x31c41088291066 0x40450640c78c0e 0x25fc2b983fa8dcb))) (q (q (w 0x1e6441084f30c7e 0x16c461e800910c6 0xec41db847f018e 0x12941fa8bb70752) (w 0x9dc5e386e48df3 0x100c38b8c6f0e47 0xb401381c08e4f 0x1c9a3d5cbbb0d0e)) (q (w 0x1c341b887ab0326 0x1be425984030192 0xc6c23c8b0b061e 0x100c2138429071e) (w 0x20545b68834861f 0x2c2c1c7830f0e3a 0xc3e20184270852 0x1f1c3df834b0f85)))))) (q (q (q (q (q (w 0x8c1b546f98f7a 0xfd43cc829e8e3b 0x24318830a8e4f 0xa642f98a2c8c63) (w 0x20343c0814b05d2 0x29fa3e0c0090c0e 0x40c0c884450092 0x197a360c6c10cfa)) (q (w 0x14bc2be85dd14d2 0x11123f4c19308fe 0x168455a47f797a2 0xd2e308834b14ce) (w 0x12541a587890c61 0x31c39387c10432 0x16ea063c3f50df2 0x7e406382b90de2))) (q (q (w 0x62c0c68bbd0db2 0x1afc2f08a7f04ea 0x1a1c33f86790e26 0x11b41a3835d06be) (w 0x1c8439c84b708c6 0xc6c25284030d82 0x86639387c6818f 0x31c37282db033d)) (q (w 0x8641fa802b094a 0x100c21f899901ae 0x31e01584030fee 0x121424a83850c61) (w 0x1845d180b310c6 0x86406383a91782 0x129421c841b07ea 0x13fc34b40c781ae)))) (q (q (q (w 0x1b3c3e186030697 0xba21aec7bd0f7e 0x240fb42e98012 0x16ee00488d083ef) (w 0x1dda318c00910b5 0x244b546978012 0x1be600488b08de3 0x4a393c009139d)) (q (w 0x244a240138012 0x1f0600488aa8eef 0x6240dc00913e5 0x2400e40198012) (w 0x20b60048aaa803b 0x271a3b9c0090ee5 0x2456e485b8012 0x21be004896690c3))) (q (q (w 0x2c3a44ec0091605 0x243c348a78012 0x221e00488868f0f 0x2cba455c00917bd) (w 0x2404148b18012 0x22de00489068107 0x1c32004c0090341 0xd843918717063a)) (q (w 0x31c25984b10806 0x1c7436041a1861e 0x1c840cf82db0dca 0x12945db84b70716) (w 0x119406b821907ea 0xc18780c7084a 0x6d40578403000a 0x2bc18780c718d6))))) (q (q (q (q (w 0x67e0da80050006 0x8c37d891705c5 0xe4c1c5872504ea 0x12dc15682ab177e) (w 0x26141d8843f176e 0x67c0c987e91776 0x109423c84650f26 0xfd410c80c70c4e)) (q (w 0xc3c06b84a50806 0x6d400180af000a 0x67e1c5871c818f 0xd9210cc70b17a2) (w 0x86422242e38716 0x12cc25880af061e 0x142128003018e 0x2efa10cc403036a))) (q (q (w 0x67e1a6870b033e 0x109406384b30962 0x2bc002830f0806 0x81a360c1b50006) (w 0xb541b581bb0372 0xe4c1c586f50dbe 0x164c0c682dd072a 0x30c5dd86e50e16)) (q (w 0x12c4057830f0d82 0x1421280c70966 0xc10c843f0806 0x6843fb40c7836a) (w 0xc3c20180c70056 0x6d400180af000a 0x26145428bbe818f 0xc3c06381931776)))) (q (q (q (w 0x6d400280af0006 0x68613a82f2818f 0x6d4057802b177d 0x81c0818378840f) (w 0x31c25380050806 0x1efa103c1b50006 0x178210cc7c71046 0xb0c34742d594d6)) (q (w 0x1b94222831d12a6 0x100c10381010186 0x31c25384ad000a 0x20ca103c1b50006) (w 0x170c4318a7d111e 0x2a1406e42c397aa 0xb0c10c42f39776 0xbcc161c193177a))) (q (q (w 0x1c3436b873f0d32 0x109423c84dd08fa 0x12940578403040e 0x129c25684ab000a) (w 0x81e0da8003018e 0x1e5c39f82c30f55 0x137423e870d0192 0x81c213842908f2)) (q (w 0x1425280af0806 0x31c25384ad0956 0x1b92063c1b50006 0x1a1c0c680c305aa) (w 0x32437d802b0f56 0x12ac1b88c190e22 0x100c18e84a7095a 0x168c0da80af0006)))))))))) (w 0xc25384ab015e 0x207836a 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,756656420283916329),(2,6198556416563606896681),(4,9408695262137929769122),(5,1216014784571498502),(6,220453289377796),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(24,14647097629632178044934),(45,126457663250575),(46,9076870068535266394247),(65,6862968007225662095493),(87,756652571858739241),(89,5172640914601322878913031526842409),(99,1139465687145291817),(100,2028476196176672308781892231307271),(104,55531042136100),(105,100067639189659),(130,1927051767851252924138447939215366),(137,9076770962401871954055),(140,26391030841361),(147,120408469831827),(149,6493952053811352813704),(165,140204712960173),(166,1148557009375518910),(167,16980517069),(168,17114734737),(169,1153045214430691535),(181,10773132750418941878276),(182,10773348923201055662084),(183,10773348927599370608644),(194,810742502202318980),(195,90713400713236),(196,1153045214564884688),(199,508963389318750249),(205,10846928735012546469894),(206,10847144907794660253702),(207,15952622436367634166138528347531157522),(208,441397847418920998),(216,572008833883758630),(217,1035923583082487942),(228,549493036447842323),(231,172041),(232,1108007568553853107),(239,9445872495206566863053),(242,1153060609002873019),(243,220455974060076),(247,1761493),(249,62128782958640),(250,1099003665954807976),(251,102266259734690),(259,252569994738768152009898270741),(265,130306893258900),(268,9335052399378812420148),(271,30239925592079),(273,1008927271266549812),(276,17181368495),(278,1144046262788145329),(280,26297162090371741957390355),(282,999912377309855878),(284,131957436235919),(304,8892267487367984693388),(309,122059146903687),(322,120956212355205),(330,12148048020),(331,16577372324),(333,572019281995948094),(335,1153060604975792276),(337,391858252256043027),(343,12752183462),(344,1107989974488637606),(347,454910295165706260),(348,1783487578738401321),(359,1157563659545428159),(360,508950742452011053),(361,137451705688247),(364,9335115471767452237876),(369,51132458647620),(372,140200551743650),(377,83419091534604808076181525),(380,25396412314156657779420876454398545831104897802260),(383,9335052399378812026932),(391,2028478673567908167559982507958292),(393,887298196832829572),(394,896305396087570564),(395,950348591616016516),(396,124804368744580),(399,62129185644621),(404,77380587516765934992490550),(409,73752924623204365970473093),(411,116561924366468),(412,125358017388676),(413,125358554259588),(421,9003096605238333579460),(422,47833319546887),(428,3394583752918373408805),(429,126457663250566),(430,76471790025011701868167220),(432,3320805793169309999122),(433,9076798001593969614983),(440,224306412503116),(442,923326993851793540),(443,9445872508950864920789),(445,932334193106534532),(447,17114833086),(448,986377388634980484),(449,38387195229924111663145001),(450,119860593524899),(452,486444291670548557),(454,55531042119757),(469,1153061151040208950),(471,572024229395554336),(474,69826572378191),(476,99517413531796),(477,9003002018649968648388),(482,1108004270019068111),(499,508966138030718993),(506,141304223744096),(508,9076838537839242788999),(510,131956429430928),(511,1071984270166769830),(518,1114245),(520,140204712927415),(524,423386197419933718),(535,990910679573102740),(539,34088551882774),(548,31133566525269388095316006),(551,122060287959238),(554,69825297096763),(563,53332421533776),(570,9371954918370892693659),(575,495452588557656105),(620,1384581),(638,17180901430),(640,15436906723),(646,59380540940324),(653,1062977070777794724),(656,2576009637333004807194080471728132),(665,423386199232012307),(670,125906229469331),(672,454893802491289620),(680,37936372719621),(681,15089828495700107870212),(682,126455112851599),(683,17114259632),(696,633898146676441616215547707565),(699,1040457421293019305),(701,1080994217999302828),(713,8275537585286510760625446454632470),(717,74357830281905344559374511),(718,1153061708514320574),(719,138546921603126),(724,1144046262788341934),(725,17114603703),(726,1144046262788145326),(727,1144045712428351662),(730,16980385975),(733,9445746394416664862917),(740,1071983720276615337),(744,9445818464106941358256),(745,9445818463007429755049),(785,2555831227387850161384702540685318),(786,123159530602583),(792,12819202210),(793,636377653827673173427274530994),(799,140754468831452),(801,9408812373322977894598),(811,1139534412930891924),(815,1153061708313116862),(816,138553766617157),(819,9261364533069216522436),(828,213856219611140),(829,14899724435),(830,216055242866692),(831,218254266122244),(832,414377898519330836),(833,213858904293420),(834,222652312633348),(835,224851335888900),(836,486444290798026772),(840,3350797),(843,127006345191596),(845,3252501),(846,3350805),(847,3186967),(849,3252503),(851,3350807),(852,3186971),(853,1008896482927362100),(856,3350811),(861,191321466445903),(862,3350817),(865,3252517),(867,3350821),(868,9482765963555997745204),(870,3252519),(871,1067452075250319412),(873,3350823),(874,216057927548972),(875,213861052039244),(876,217707194990636),(877,216060075294796),(878,222105241501740),(879,224854020571180),(882,47832917008403),(883,3285297),(885,3350833),(887,1000293939306824141793743487026),(888,17181843618),(890,3350845),(891,3187007),(892,105015844151461),(893,3350847),(894,1139548161054744801),(896,3252549),(898,3252551),(899,3318087),(901,432396697558696012),(902,222657145061452),(903,217709342736460),(904,218259904036963),(905,224307217989731),(906,216060880781411),(907,222108194734179),(913,38387010762492722228420627),(915,140749300924578),(916,243207025671061508),(917,756685010740740136),(918,1026900988382969956),(919,954843394345042004),(922,4021840617514677665836),(926,138548264091780),(929,1143994578694602878),(930,1080944183911415920),(931,963850593599782998),(932,819735405523927094),(933,1035908187637710950),(934,1008886589873487968),(935,1153060604975915181),(939,810728206269186100),(945,454917444139106381),(949,140204713058533),(951,9335079445721897148584),(953,17114734754),(955,140749770604689),(956,486444288650321940),(957,8117526774613701460102),(961,123155235135573),(963,1139534413065109649),(965,69823399128548118870745222),(966,10773132750418941878293),(967,9261305965378909757502),(971,1837521980522930254),(975,9003042556542897651821),(981,123615875099843272185790470),(986,486444289657053225),(992,77380587606836831451463842),(996,454900949786730532),(1002,139104396026076),(1006,454900949786730537),(1007,18135842856281024290144260),(1008,8560329705973257527465),(1009,9445872500154570547348),(1010,32989040254996),(1011,27203967239140392348729348),(1012,77380661294669605875671081),(1013,1787980734951243780),(1014,8855473082259450224692),(1026,138550612639798),(1032,29319882602901320837316652),(1037,102266460979345),(1045,76473561164703732423573598),(1046,132503634845858),(1047,16912793654),(1051,56631157776466),(1052,14295670953),(1053,12148088965),(1054,51682885672982),(1055,69825297276990),(1056,1148541614803321040),(1057,108313439240333),(1058,56631157776406),(1059,104464947404937),(1060,631423777164660390964994629766),(1061,1071984270166614182),(1062,572024230469492798),(1063,1153061708313116883),(1064,572017629976780822),(1065,51682885394454),(1066,50583374045204),(1067,1148541614534877394),(1068,1067469667436363860),(1069,1148550411634221218),(1070,140204713083100),(1071,192970331111500),(1072,139104395649186),(1073,140204712886453),(1074,1148541614937571544),(1075,140202833838296),(1076,1148557009576796380),(1077,17114259622),(1078,1837537925454864445),(1079,140753663090850),(1080,17114259634),(1081,9335137996365948010692),(1082,118210252169394),(1083,30240126828564),(1084,135255031472338),(1085,572017632124526614),(1086,572017632124526662),(1087,1153061709319930092),(1088,243207025469734916),(1089,387322213545590788),(1090,1482888),(1091,102266461036706),(1092,30240126607365),(1093,17181843625),(1094,1139548161054572653),(1095,1153060609002873052),(1096,139104663273524),(1097,9003074083391569174565),(1098,9445872510600198742110),(1099,3320765255823988736044),(1100,16376045715),(1101,134154714259603),(1102,104466088214673),(1103,17181958320),(1104,1144039658134085701),(1105,12282306695),(1106,17114603662),(1107,140749636329620),(1108,2097407),(1109,1013429776952729733),(1110,17114521813),(1111,9999908916),(1112,11812569250),(1113,140754468872397),(1114,115460667506835),(1115,1040433780048076967),(1116,722988116472113698553806782468),(1117,16510279827),(1118,56631627382820),(1119,140754468700269),(1120,16980517033),(1121,123709555400902),(1123,14161469606),(1124,1139534415481462938),(1125,46733808001044),(1126,572019281996005438),(1127,139104999973045),(1129,572019281996062790),(1130,118209782366374),(1131,13221101638),(1132,9445881522749001547998),(1133,3136320334185749331972),(1134,463926290647785513),(1135,32989040255012),(1136,572010484829143110),(1137,16980336855),(1138,9335097462319832735908),(1139,34088551882790),(1140,486444291267928132),(1141,75566866777478066511241399),(1142,454892702644117542),(1143,127005875388585),(1144,51682885673030),(1145,76473634987712128990462130),(1146,454917442998018089),(1147,463926292661051433),(1148,1148555905367113890),(1149,55531511914578),(1150,14899724475),(1151,1026919676791791668),(1152,1026920776303419446),(1153,454896551270432809),(1154,139100503318692),(1156,62128917102600),(1157,14765482124),(1158,62128917102660),(1159,463901001477644326),(1160,55531042111558),(1161,382843355278901268),(1162,9335097462319832473764),(1164,436895898602676292),(1165,1499312),(1166,1556529),(1167,1126004372998119578),(1168,9445881522749001547966),(1169,30240126844950),(1170,8560320698775009263749),(1171,14765162643),(1172,936845491127328910),(1173,9371909852130196578344),(1174,75566940623001156706558099),(1175,14295687315),(1176,17181843629),(1177,114358941237381),(1178,1085481870748164238),(1179,16980304085),(1180,1212425),(1181,4649007398023202455628),(1182,113260906021007),(1183,3542193746401441669189),(1184,8302025743849005637831),(1185,9002984003701568995476),(1187,495452589698629654),(1188,9003002017000365129797),(1189,3763586205431351590988),(1190,936844941103079560),(1191,572024230469492830),(1192,55531041751060),(1194,1153061709118619873),(1195,9003074083391569952837),(1196,60480052568102),(1197,9445872510600803426485),(1198,1144046262788087982),(1199,120957890240660),(1200,56630419439654),(1201,8781695141208258961583),(1202,1153060608130326709),(1204,414377900465856583),(1206,8412525993378942713876),(1207,9445818456959042117839),(1208,1153045214363582679),(1209,9076870067985174544455),(1210,9076838540034976899143),(1211,1769605),(1212,1482916),(1213,62126970511368),(1214,62126970707985),(1216,138005085331604),(1217,56631627538470),(1218,463918594066268167),(1219,16980385968),(1220,860283745827127432),(1221,140200014921894),(1222,12147826821),(1223,14765482132),(1224,6751972253422200602687),(1225,56631157776422),(1227,8855473099851636269140),(1228,56630687973398),(1229,9076843046387410083975),(1230,12751847519),(1231,16376045746),(1232,609139043659283615057878253734),(1233,15235195044),(1234,8781690634858913120422),(1235,1153060607929024717),(1236,8892371100950437871782),(1237,73752924623199418436657316),(1238,43985028849681),(1239,1080994217999433876),(1240,62129655119889),(1241,127005875388551),(1242,9372026932528314458153),(1243,122058542801041),(1244,382836208453361669),(1245,572019282331623472),(1246,9408965512753543889007),(1247,14899667119),(1248,53331481591816),(1249,626471412470538323193282412624),(1252,1135039057156775977),(1253,8855391997672062066729),(1254,792725353370058887),(1256,9335065929974743187604),(1257,9076870068535266418886),(1258,9076838540037124833391),(1259,73752444949314401467441285),(1260,1499302),(1261,1148553161084747938),(1262,9261364533069014925476),(1264,125359090999464),(1265,12752183335),(1266,62128917086216),(1267,508960089911697440),(1268,99512581062741),(1269,1108003719927611487),(1270,382843355748802580),(1271,9445881522749001416894),(1272,9445872508401713119380),(1274,1441855),(1275,9445881521099197178046),(1276,69825498669118),(1277,508967237811044429),(1278,495452590638030889),(1279,140204511289525),(1280,130306356584580),(1281,1432213958185967674),(1283,1130538761300140230),(1284,14429888659),(1287,14429905077),(1288,53332421550148),(1289,572010485097603104),(1290,9408979020803647135934),(1291,454892702778163205),(1292,12818825270),(1293,17114833111),(1294,1026918033095172228),(1295,418884249006489676),(1296,139105000063189),(1297,463924642386993193),(1298,69822679752751),(1299,2576145823432560136173995950456876),(1300,8707908163813708046500),(1301,247725470047715335),(1303,130299712094288),(1304,140204713099486),(1305,17181368496),(1306,567488191758975020),(1307,62129789739056),(1308,17181311039),(1309,15302434957),(1310,73752887702699021316554893),(1311,441397847553171511),(1312,118761685901510),(1313,9408965508355497582782),(1314,69827176046639),(1315,69825296998447),(1316,91883048268161378104475664),(1317,140204713083116),(1318,17114734768),(1319,59380406648917),(1320,972895731106496695),(1321,4132561614353581309996),(1324,9408979023553701462238),(1326,463918594536169513),(1327,30239858483222),(1328,56631425687559),(1329,56631426277455),(1330,139100503318676),(1334,59380540940356),(1335,141299458900022),(1336,55531578957860),(1337,968378385771675814),(1338,4685909893917551419415),(1339,463901001544704022),(1341,69825297104955),(1342,17248010352),(1343,88255274414892394825711620),(1344,9445881516150925017278),(1345,108312969494662),(1346,22542538678277),(1347,179771359150084),(1348,105011884277854),(1349,118761684983879),(1350,14610325770565971460142),(1351,69826370846779),(1352,15053047628335000698926),(1353,30830929201458765682499590),(1354,981902380337037398),(1355,14295687349),(1356,140753663148177),(1357,116004651442244),(1358,121510263562405),(1359,9445872513900345172141),(1360,1108007568553853075),(1362,1824027674583752780),(1363,1783495277937418316),(1364,1004420928631717972),(1366,16376045731),(1367,14462706768234515324934),(1368,1108007568553951303),(1369,123709353427077),(1371,42041825443638678169279933591151755396),(1372,2023605),(1373,8523395679932774629508),(1374,120960037585041),(1375,134154714259634),(1376,792713258406576263),(1377,1144046262788169902),(1378,53331616104480),(1379,250093207523088300872695193606),(1380,130307430326404),(1381,13356277840),(1382,9335065929974743072916),(1383,9445872513900143747292),(1384,77380587588822432740606096),(1385,2097335),(1386,17181958327),(1387,130298906689604),(1388,17114833079),(1389,1148557009711120574),(1391,62128917299232),(1392,12752216206),(1393,62129319985231),(1395,14899372174),(1396,81919790997589),(1397,9335178535359664062637),(1398,9335178535359059730605),(1399,62128917299292),(1400,7527046278734169563268),(1401,92368977051688),(1402,9003074085041173471396),(1403,1187973),(1404,815243901531111464),(1405,17114833109),(1406,130304007086190),(1407,572019281391935567),(1408,55531914567716),(1410,122058542735495),(1411,122058542866567),(1412,55531511914516),(1413,52232909922324),(1414,33539064520742),(1416,1004359347591372841),(1417,549493036112338997),(1418,1153061707239112879),(1419,125906229469332),(1420,9445881521099398504670),(1421,1013431976714764369),(1422,33538997362734),(1423,1040450275608510662),(1424,604186376475677435718452682900),(1425,1153061708312993982),(1426,604181237950323938583386914886),(1428,14765719685),(1429,11342610577),(1430,999917878962151559),(1432,1139534415682830552),(1434,9003056070092773687460),(1435,1139548161054613724),(1437,454892702644117521),(1438,1085480221950484616),(1439,572011034853392434),(1440,14765432986),(1441,1108007568822436055),(1442,135254628827351),(1443,135252212498579),(1444,1114133),(1445,1139543212245655772),(1447,824249999797731422),(1448,9335065929974743187652),(1449,9076870067985173766183),(1450,1153060609002799277),(1451,981901280825409620),(1452,116558232862804),(1453,125906632220841),(1454,1040435979809603750),(1455,9408911461862038323398),(1456,891803995416363143),(1457,1837528577726980174),(1458,38386715538020300621275180),(1459,604186074354943536044875022504),(1460,88859848212345678522023942),(1461,140754468831459),(1462,2089185),(1463,139104396083420),(1464,1842018980395655174),(1466,9002984002601856041107),(1468,123159665344660),(1470,30829305680793252013326340),(1471,1837537925454880826),(1472,391858251249369095),(1473,16980041909),(1474,139103321890978),(1475,5192923331761572848961158962192556),(1476,17181425713),(1477,140204713017564),(1478,279808000370424894123485380652),(1479,27204004159657838140555282),(1480,77078097870495646521802942),(1481,10846928735012546469897),(1482,138546921259060),(1483,1728693),(1484,71939646596776409890603142),(1485,549493036716564530),(1486,11342610567),(1487,1085494515132055688),(1488,9445872511151297495188),(1490,1153060609606975701),(1491,9261364524271848161428),(1492,3431499767861364768844),(1493,4685909891720273322016),(1495,73753182904656193365115084),(1496,17180385329),(1498,990910679573217428),(1499,4649011904371877331020),(1500,121502545084448),(1501,47832447107091),(1502,13503584176538181550119),(1503,234198726703366148),(1506,14496997523),(1508,572019281593335895),(1509,131951059804241),(1510,13429734144349726933060),(1511,4169428084751056896039),(1513,62127776063527),(1514,34156213138218936416452684),(1515,10256777048639016419346),(1516,999917878961578119),(1517,69826371084375),(1521,53332622811168),(1522,2140029502323630850052),(1523,121503618965598),(1524,117661570228361),(1525,8412679160296561352741),(1526,792726454291169425),(1527,138548129570897),(1528,5152328797761643523430703074508974),(1529,30224768984008543076139012),(1530,17531416839961858464342022),(1531,572017632325853246),(1532,14496899207),(1533,1008926177124515936),(1534,3320765255821304053764),(1535,463926292795285545),(1536,495452587550883862),(1537,454892702778335252),(1538,1153045214430683344),(1539,901254504443870099548657999913),(1540,14161526967),(1541,572024230469533775),(1542,3984951630218375176245),(1543,69824827506767),(1545,454896551270432813),(1546,8560329705974398263431),(1547,234199826416320516),(1548,1783478785128718412),(1550,16980476129),(1551,74357719596934552016576681),(1552,1769685),(1553,34156176249234388490338350),(1554,26391030824977),(1555,1040453574210543778),(1557,454892702644117512),(1558,14497259701),(1559,1745032),(1560,10335977565),(1561,55531042127892),(1562,463904850171043881),(1563,463901001410486280),(1564,572019281996030000),(1567,3394583758416468148230),(1568,572024229798355023),(1569,1013430876867567824),(1570,200664764760108),(1572,549493036112338963),(1573,143617668984422448746939432964),(1574,38387933077173461364097068),(1576,139103321964720),(1577,14610393325660497461292),(1578,508950742586228783),(1579,62129789599789),(1580,240188478467466595579633975340),(1581,432396697558696005),(1582,436895898468458528),(1583,1144053405720756278),(1585,155037179830299),(1586,30829748429675369062522886),(1587,130299711840327),(1588,824228558381310046),(1589,6375989316),(1590,14647106637931078631428),(1592,572019281995743291),(1593,1013428677709955220),(1594,118757189099655),(1595,270245118056210477),(1596,572013783833829438),(1597,123159665344648),(1598,123159665344693),(1600,67627347927078),(1601,572019281996005414),(1602,33538997338156),(1603,56630687752199),(1604,56631426015279),(1605,25994192765705135744663556),(1606,74357498236005667501957255),(1607,116561924366473),(1608,1130504123730354270),(1609,135252212596908),(1610,26391030702085),(1611,108862792409223),(1613,62129655373895),(1615,1139510221459947574),(1618,3136189716049103593478),(1620,15053115172981817532478),(1623,2576081446922891215255984782090246),(1626,1139536057567313974),(1629,77380586962747861326274601),(1631,69825297080375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506950,get4 s2506950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f520b7c20302dd 0x1cfc1798831177a 0x2ab4386869d13b6 0x109426e847d0f2e) (w 0x209c41a860b0c22 0x81c00287c5103e 0x100c25584ad094e 0x6d400184a5015e)) (q (w 0x9042df4207818e 0x12161c5b70b2a 0x1c4439142d5836a 0x3241b8870f0d0e) (w 0x2db441a84b10966 0xc0578403102a 0xb5410380c7036a 0x1c2a16ac31d0056))) (q (q (w 0xc201842508ca 0x206c45842f3836a 0x48401b820f011e 0x2ab45a08137052a) (w 0xe1c3e2820f8c16 0x6d4057881f05e6 0x11e410380d7018e 0x81e20182d5084a)) (q (w 0xec41d682d506c9 0x81e0da8003040e 0x29fa16ac60b133d 0x261433c86bf1272) (w 0x140c98bbb150a 0x6d405780d7040e 0xbce0098756840f 0x64c5de8bd514f9)))) (q (q (q (w 0x1c343d5830b0e7e 0x137423e87970192 0x129c17a84270852 0x1441a830f0956) (w 0x6d405780030806 0x12063c207018e 0x81c06384ad061e 0x160da80af0006)) (q (w 0x23ea063c98b0e91 0x1eea064c0050806 0x8643e2420793c2 0x68450184488433) (w 0xc3e27d89fd0326 0x12b45ca89e105fd 0x1f121bcc479094a 0xec50e42ff85fe))) (q (q (w 0x1dbc3e786ab1236 0x148c2aa4449993e 0xbb4402882f028a 0x1eca224c4490fb2) (w 0x11243dd87c50b6a 0xc25280af06f2 0x11e40028503036a 0x278410c43798192)) (q (w 0x12b43cb86fb061e 0x129405784030956 0xc06484790a06 0x8660028379036a) (w 0x11e4002850313c1 0x1f1a187c1b50192 0x129418787c50166 0x86411183790006))))) (q (q (q (q (w 0x6d405780c908f2 0x1c2c0dc8a708167 0xdac4b6819f1776 0x19cc27983d311fe) (w 0x2bc18787bb0f8a 0x119423c8503094a 0x86400283790192 0x6d400180b30966)) (q (w 0x4c00e87488007 0x2be00e873c800b 0x4c00e80190e95 0x3265b688148167) (w 0x2dc40cfc26f1701 0x99449887268433 0xba418542238cea 0xbca187c31104ae))) (q (q (w 0x2de2179c01d0032 0x18c1b4437989b6 0x155600187ae8893 0x35c21c841b06f1) (w 0xc1c47e88868b47 0x19b418745c385ea 0x1a763b887bb0d1f 0x15562aa84a50b85)) (q (w 0x168c2aa8b6d0f01 0x55c0634555906a 0x6c0ac8011002e 0x15562aa8854818f) (w 0x21c459588490289 0x168e30a8b9d0602 0x18c42e1c887060d 0x19a43b8830e8d57)))) (q (q (q (w 0x4c00e872a8d83 0x1c76334830e8df7 0x1554391c6691151 0x106c5748b788e4f) (w 0xaba3b7c4db0872 0x221a3c9c10d108e 0xc441858133059a 0xfd43cc80d70932)) (q (w 0x18ac5c347ab902e 0x1d3c44387c116b6 0x181c4c3888b049a 0xc2c17288868e9f) (w 0x1eac21347f78622 0x100c39387b10ede 0x8622aac5550006 0x29845b442198806))) (q (q (w 0x20162a38b348e4f 0x2be0098019015d 0x146a411c5270339 0x2c52417c54b0ace) (w 0x21c2bd48478606 0x212609b8641010a 0x222e00d80110e91 0x47c0fb80890e91)) (q (w 0x222c09b81330242 0x10e420d8c7c9117 0x322462c4db1153 0x23142aa847910c6) (w 0x2d0433688a68193 0x1b043cd486381de 0x32606487c50006 0x1d32453c1a70471)))))) (q (q (q (q (q (w 0x7da468c0e101da 0x8c2483c25104b6 0xb433f86e518c6 0x9bc10c82910852) (w 0x8c63588403033e 0x1eba48bc7230fb1 0x7da2d1cad90b46 0x4cc04289318242)) (q (w 0x8c448b4945826e 0x12ac3cb847d0e1e 0x245e064855508ca 0x2b643d788a30e79) (w 0x168e2d180e101da 0x21ac0a288a70cc5 0x245a453c3010cca 0x168e25280030b46))) (q (q (w 0x185431388a70651 0xc3d284a50f9e 0x10a2194c5a3102a 0x12dc1c7872516e2) (w 0x1c6a25bc465176e 0x12dc35d871f0462 0x1c6e201819f08ca 0x3242aa85a30652)) (q (w 0x1dd4347879c8653 0xca400185ab0b47 0xd9402484b68b57 0x178225bcc6b06d6) (w 0x1c6c2aa471f9046 0x3242d5832909b6 0xbf417b81f68193 0xbf62bb882885ef)))) (q (q (q (w 0x31ea194c1210b85 0x3843a185ab80e6 0x106c26d837901da 0x32400187b10872) (w 0x32462f883486f3 0xe2c1c784b68e4b 0xde42018465176e 0x155406487250f8e)) (q (w 0xbe451788329047 0x1a7c45084231696 0x11e435d8719096e 0xedc1d68379102e) (w 0x1f1c41183b1088a 0x155406488350e4a 0xe9c04742f98806 0x5c437e88490c82))) (q (q (w 0x2c5c09b82950bf2 0x181c077883b133e 0xde42aa8479102e 0x32400187b1106a) (w 0xeb438d87c6875b 0x155406482f906f2 0x2412b83068193 0xc8c311400985de)) (q (w 0x1e7456c87ae85f3 0x31c00487d886f3 0xc1bc80c70e3a 0x141c43685e08013) (w 0xbe456343798d0e 0x31f43e28623067e 0x20f408187230882 0x136c20184390836))))) (q (q (q (q (w 0x2606480090ede 0xa441478a1706f1 0x67447342f98852 0x11040278ca486f3) (w 0xc5b687a4875b 0x35c5b68b78896f 0x155621c841b10aa 0x106c63e847910c5)) (q (w 0x12dc34e85550872 0x1c7440a44b78012 0x243c080030f4a 0x1a7630188688aab) (w 0x28409b84970031 0xc340fb881b0416 0x197c1e781210246 0xbd445288470282))) (q (q (w 0x13263b6866d0992 0x10462d184110b3d 0x132439187950d1d 0x13262aa800301ae) (w 0x2fca208c0030821 0x10a4016820105f2 0x40443b828f084e 0x1044137819f107a)) (q (w 0x32400184030992 0x262aa84b70012 0x12208c0190df5 0x71c28e40058032) (w 0x22a43e341c78396 0x14f445041cb8012 0x1cc1f2836b0e86 0x4343b4806100ee)))) (q (q (q (w 0x88c41980ef1656 0x1ec43cc87c70396 0x1d0a0e5c0090006 0x2de407680e11146) (w 0x10e400480030f62 0xbe431142238836 0x67c08084270882 0x35c11187db04de)) (q (w 0x106c40b883d16f2 0x2406484030872 0xc8c5f942238396 0xa3c214802d0402) (w 0x9bc0cf810110ee 0xfd43d587f70fb6 0x88c26d883d106a 0x1ec406484030396))) (q (q (w 0x2600487990006 0x7da064c5830b79 0x17f43f041cb931e 0x8740ce422391de) (w 0x1eba17ccbbb0dca 0x1e6c46287a5170a 0x1aaa25bc0030eda 0x155609984c98242)) (q (w 0xc1c1d28263011d 0x132431885550262 0x5540b881770993 0x19cc3a74171852a) (w 0x1f3c53288148aab 0x192c16f871e8b3f 0x1fda2d1c2a90556 0x3bc0b846238ce6))))))) (q (q (q (q (q (q (w 0xbb43c94171896e 0xc4412b86308cbf 0x1aae339868f8616 0x12dc3c187710f8a) (w 0x152c2e546bb82e2 0x1bee3e187bd0d9e 0x3b407085ab0ead 0x1aec25b84390836)) (q (w 0x1dc43e286ab02e2 0x6720b8c4b702e2 0x8c1b344b78442 0x249a2d5c3250852) (w 0xc943f346bb8932 0x1c6e369819c8dfb 0xd9a38fc5870ca1 0x1c961a38445008a))) (q (q (w 0x25623a7c3e50ea9 0x1c4c59f419b8336 0x1e0e49c836a8edf 0x10a406b81050716) (w 0x12c40b884030e4a 0x32d440f41058012 0x205443088128e4b 0x6a444547938f02)) (q (w 0x41421241a38346 0xfa427941058806 0x23f40fb47ab8cde 0x55c19447e185ee) (w 0x129417689d90282 0x12cc2588c5a8653 0x208e00484ad0fcf 0x2425687e70209)))) (q (q (q (w 0x211e3ba86aa8fcf 0x20bc040874f0fad 0x1dc0bd83690082 0x10c2228749008a) (w 0x100c37e83611202 0x41418d84b30962 0x35c0b886bb01b2 0x1f3c3ec87e710aa)) (q (w 0x1061948009095a 0x1eb41f282850ea1 0xda41e984f30cde 0x10c222872b008a) (w 0x126435d86fd06c2 0x208c21380d701b2 0x41402087a50f5e 0x129425684b10966))) (q (q (w 0x5c400480030806 0x55c31188268083 0x15241114045834e 0x20f41d68428820b) (w 0x88e02081710806 0x24fc022861f169d 0x180c333404589b6 0xca6567854b0ace)) (q (w 0x100c22083450089 0x11611180410012 0x1cc39685770e95 0x220405f8977022a) (w 0xc94191834508c2 0x11411184390836 0x100c220804f067a 0x1f62022c041107a))))) (q (q (q (q (w 0x1d22279c045108e 0xd8405f8b2917f2 0x1f3c230847b0882 0x100c21c841b09e6) (w 0x11411184790082 0x1041d6883c808b 0x5c40228403084e 0x21841148ad0808b)) (q (w 0x1db43d787870ce6 0x11e400180450f3a 0xeb665284268453 0x110402781710452) (w 0x8a6020883d0806 0xa3c279c20102d9 0x1e5c13986c70522 0x303c192832306c2))) (q (q (w 0xd86211847b0806 0x188e2de82db1239 0x110400483610445 0x100c11487a50082) (w 0xeb4001804502e2 0x100c220804f02e2 0x304a020c041107a 0x2d8c2f08713181a)) (q (w 0x87432582dd0daa 0xaac15486cb0da6 0x100c21f83450b46 0xdc2022c4b304de) (w 0x40434386fd05c6 0xc02284450b56 0x5c40208403033e 0x11600484b30962)))) (q (q (q (w 0x1c4c2ae81670a21 0xb742f085910db2 0x32a430f8bdb05be 0x88e3a0826f0e16) (w 0x8a647384b70ca9 0x1b6405581fd18ed 0x8a416f82dd0016 0xe2c1ca836b00da)) (q (w 0x1a2c36581490446 0x19e433e86950d6e 0x10a406d82190cfe 0xd14607826f0006) (w 0x100c0cf88f10012 0x1040b8883d0202 0x1bf4343876e8007 0xd1400183250646))) (q (q (w 0x67c1378009181e 0x20f408088f10806 0x1c3a001c04102e2 0x1e5c23e847b0462) (w 0x242018c0f0006 0xe022804102e2 0x2425884b30df9 0x109c06c819f084a)) (q (w 0x5c402084030006 0x2c65788f08017 0x9bc0018425084e 0x5c40048403033e) (w 0x20b418640038082 0x2e4ae853a8013 0x106011802b13c9 0x14fa022c4a51379)))))) (q (q (q (q (q (w 0x2fa40ec40ab89f2 0x5c60ba89148293 0x67e41d83b90991 0x8660fb88f913fd) (w 0x1e5a111c4c70f55 0x152c28c42298e36 0x8bc0fb42318ace 0x1dc039873c845f)) (q (w 0xe2e08e80cc86c3 0x147428c803d1401 0x160c0cb852c807b 0x121c24b801c872b) (w 0xee65e98b7c875b 0xf2201c5a70cc5 0xa5a01ecb171346 0x1254179444582f2))) (q (q (w 0x241c0a444b7890a 0x41413f884b078e 0xffa082c1a711de 0xd1446941498afa) (w 0x51411c8662878f 0x160e01689ec8473 0x28d22d1c18b0555 0x16ae15585a7843a)) (q (w 0xac644383050561 0x13da17dc2fb11f9 0x55c0ea466787de 0x6645f2468b82aa) (w 0x52619e81488d2b 0x1f0235dc26513e1 0x321238dc311049a 0x1dbe15e874f8402)))) (q (q (q (w 0x1c2a3d5c3e306d1 0x8c43c8470b87b6 0x18c4185423182aa 0x14860b085208fcf) (w 0x1f021c1c3830881 0x8f40e2422b8456 0x20be1f189ac9047 0x24220a5c14b05d1)) (q (w 0xf2c4f7483b80d6 0x1de232dc6270cb6 0x15bc174483d917e 0x211e2b7863085d3) (w 0x165c0a682e90b95 0x22dc0ea42e990b6 0x2d6c0bc8171110e 0x2c29f484989fe))) (q (q (w 0x212e0f2882c8017 0x7da01ec1790079 0x4a423b41798ade 0x218e2f485e510ab) (w 0x522169c2d303ed 0x62c1ff41498316 0xbdc0a248698afa 0x22062a28af490db)) (q (w 0xb4a443c2f70d2d 0xb4e320857505ee 0x18e631c85f516cd 0x2422445c5210519) (w 0x16045c648a580ca 0xa160768284914f 0x2d62454c0650385 0x182c4ad48bf81e2))))) (q (q (q (q (w 0x234e3368954918b 0x166a118c15b0461 0x19ac174459b8c32 0x20e008808285d3) (w 0x2122477c4c5184d 0x182c01e48498a8e 0x23c60cb890e807b 0xbe247ec5f91921)) (q (w 0x152408242f9800e 0x68e0d381a2820b 0x2262169c60305a5 0x3c56448998c0e) (w 0x17fc21a85150ef6 0x127c14c85f90c82 0x3e07e82950c0e 0x8c228ac8c512c9))) (q (q (w 0x117447742318c06 0x231607089268ef7 0x18fa107c0ef041d 0x1a45fe48ef8a26) (w 0x18ac0bc490787b6 0x18f2487c63d0c7e 0x16e248ac629090a 0x26dc3f04917840a)) (q (w 0x241c1b347e185ee 0xb0408e490786ca 0x24fe09181408583 0xc0e26b83030805) (w 0x23840d881490ca9 0xe5c19b4149895a 0x121425f84f08807 0x17bc2fe82b292a7)))) (q (q (q (w 0x122424d841092ab 0x256e177865a92b3 0x1f024b2c49f0c7d 0x1cba3e0c30d04a6) (w 0x6c0088017093e 0x243c12a830c92cf 0x5640ab82b492d7 0x25fe11e8a3692db)) (q (w 0x221a4c2c30d0afa 0x4da4b6c61912da 0x5124c3c08101f6 0x12545ab49958132) (w 0xefc05d4495890a 0x147a4dbc099028a 0x26f63028573065e 0x271610181fb0b7d))) (q (q (w 0x8ae185822b0621 0xef42a149c78ce6 0x5ec49249cf9586 0xe5c19c492589fe) (w 0x1fdc158891a93bf 0x2594423896a8563 0x3a449347f7893e 0x161c5e9822681d3)) (q (w 0x1a0c16f821f144a 0x11541f082d70dda 0x20fc0a44927895a 0x1442234149895a) (w 0x2e924b5c1030556 0xcf41b349ef8c0a 0xcf42be887c93e7 0x16f22bbc5770b92)))))))) (q (q (q (q (q (q (q (w 0x7418945c987b6 0xcd419783850032 0x1fac1d98a8c866b 0x20fa43ec44710f6) (w 0x21f443d8443044a 0x27f631389ee90fb 0x126c17949ff902e 0xf9422444898912)) (q (w 0x280620484428893 0x37e33c869901bd 0x16fc2de855f18a5 0x157e38782b907b6) (w 0x280e06f80290519 0x110a299c40b0a65 0x281606f87290816 0x282e16f818d11cd))) (q (q (w 0x17a506c9750881 0x129444a4a1d879e 0x22563a18b310ce6 0x28761aa8a1d0a85) (w 0x44e22f86190225 0x44c44a8035021d 0x104c2ff84910c0a 0x3c422f8acd13a2)) (q (w 0x20fc5068654806b 0x39407a874c8227 0x22ee30c88ba912b 0x1d40e182470eb9) (w 0x91c08c49d180c2 0x1d344e8810c8233 0x69c3d2818b1176 0x204c4ec81af112a)))) (q (q (q (w 0x10243f5855e912b 0xd444a48bb8886 0x225604980b6806b 0x3c422f86730fc5) (w 0x19342e48b6493a3 0x87436f44b18962 0x2eec37285330b26 0x1504290840b0202)) (q (w 0x21dc3f2820104de 0x17260818a2a8b27 0x10d22c9c26f0b26 0xdac3a6831b0826) (w 0x1d74030807707ca 0x1bba209cb2b021a 0x1b940c8843b0d0a 0x2c3454784550552))) (q (q (w 0x15040b0859305ba 0x14ca0b0c26f10ee 0x18c40e5809f133a 0x22c0448bfb01be) (w 0x4cc3a681230042 0xc0b0813701d2 0x8613785c90f02 0xaa4329843b0ddd)) (q (w 0x1a1416e8621151e 0x22613785c90a42 0x14cc04fc1b70961 0x57c0448bbb0dca) (w 0x240c3f2828d0052 0x104c3d280210877 0x127c1da826f0c0a 0x193448b402181e2))))) (q (q (q (q (w 0xd1c5be44138962 0x12c629988bb088e 0x14cc259815f013d 0xa40448bbb0dca) (w 0x2263f2828d1206 0x104a010c0211025 0xaac1da84b1163a 0x9bc15482dd05be)) (q (w 0x27c08080de813f 0x325c3ae409f8006 0xd9c4bd818b067a 0x27c0158023150a) (w 0xed421d804302c2 0x845ce87a504de 0x205c40987cf01e2 0xd429189d10f76))) (q (q (w 0xc5c1898b508043 0x64009801d070a 0x13dc0a9837707de 0xd6337845f0922) (w 0x35c4a4409f8042 0x104e36f8a9086ef 0x10ee1378a030fc9 0x1e04258c6050fed)) (q (w 0x27e010809f0ce2 0x27c2259c12316ad 0x84c3f3466f81ae 0x58406b84990c7e) (w 0x16d43e5868f0f42 0x1fe433987b70efa 0x1df435541618006 0x15644ab47e78006)))) (q (q (q (w 0x180c27f89b112fa 0x30940ae81630fe6 0x1df43c387591396 0x2223c3c7f90fe2) (w 0x5843c387cb04de 0x1fc43f387a10ff2 0x4ca044c0030f6e 0x1264111814f0966)) (q (w 0x180c440416181ae 0x57442c87f30447 0x5842d888770a82 0x1e8404488610f96) (w 0x1ff43f8877d0fce 0x226001809f0f6e 0x586078849f13e1 0x256a259c26f1205))) (q (q (w 0x9bc53b47878c2a 0x1fde13283088fcf 0x1ed245dc7990961 0x11d40a2437786ee) (w 0x11d604b89b7027a 0xcd248bc0f7053d 0xca656783290c52 0x5960b283270a1d)) (q (w 0x16724a4c7810d1d 0x2bec40b459d85ea 0x256e2be8b2292af 0xe1400c83130859) (w 0x17dc07a80e503be 0x18f43f184f7122a 0x1f8e248860508be 0x54a337c66f1079)))))) (q (q (q (q (q (w 0xd542a1491588be 0x1f8a1aac5a5035a 0xe0a2d2c491122a 0xe0e0c9834512c2) (w 0x211441b82a5107d 0x1ec449587e39326 0x211646e87a50872 0x32524b0c76d0961)) (q (w 0x115429980df163a 0x9bc2e484ad1416 0x150448188bb133b 0x22ee137800312c2) (w 0x211445d8089101d 0x27643ba4845850e 0x2bec42284b102ae 0x21143c284b0908b))) (q (q (w 0x14543b884b08f0b 0x1bc3ab47858f0a 0x1e142b38964908b 0x14cc16e888a8f0b) (w 0x1482445c26f0b92 0x222c14685c914f6 0x227a445c26f0a66 0x20f2106c57b041a)) (q (w 0x5821bbc60506ee 0x14cc06f41618f0a 0x8f44ad85b88af7 0x21742ac8959113e) (w 0x1eb43d8814b10fe 0x1da22dcc6050eda 0x21fe41989b507ce 0x15642ba86310f82)))) (q (q (q (w 0x181424f87990c7e 0x5843c285b913fa 0x16e60d582ae82c3 0x1f064a785d7106d) (w 0x222c22a899d0b25 0x1eb40018593895a 0x222c48b87c29117 0x222e3c88ad30fae)) (q (w 0x18742df8bb10ca5 0x11e431f863d0ab2 0x181425683e11792 0x22ee0c98c82913f) (w 0x5843c2889f1115 0x222e556877082c3 0x26ec2ac854d0c71 0x27fa31cc6050a46))) (q (q (w 0x2ec4328489f82c2 0x27c407857f0c72 0x18fc31e85750c3a 0x1e140b088130c0a) (w 0xddc406889f0c8a 0x27bc2ac87bb0bee 0x1e9424f89650a2a 0x17dc51e416182c2)) (q (w 0x3c44d781371442 0x19c41bbc49f0c0a 0x227e26d863982c2 0x245e26d867102c1) (w 0xbb4159827f1139 0x1bc08649598c32 0x1a419389e492b7 0x127c4d78a20864f))))) (q (q (q (q (w 0x154e299855292c3 0x1a1c2a9885312d5 0x2eac27445538a66 0x1de606b877890a7) (w 0x10e4334892b15bd 0x136c0b086710f5a 0x193c1128590933b 0xd94034832c8b23)) (q (w 0x1cd24d7c3e11212 0xd14161859503ba 0x1b6c37f8739135e 0x7761f08bd50dae) (w 0x1f0a2cacadf14f9 0x29ba107c593041e 0x21c042820f0d2e 0x1d9441280f1026e))) (q (q (w 0x11e41f083e3106e 0x2ea420489f905b6 0x13a4273859510a6 0x58444f899d122e) (w 0x29f2107c00309b6 0x12b425584a703ba 0x136c0b08003041e 0x83e4ce889f0a06)) (q (w 0x1e6443f8a191139 0x19f415d8bbb0cd2 0xd1416187390daa 0xd941a680690376) (w 0xe3c2d8836d1382 0xe4c2df82430482 0x12b453e83dd09d6 0x136c0b0820f17c6)))) (q (q (q (w 0x6b411d420f933a 0x251440d872b012e 0x4cc090876d050a 0x91403380a8835b) (w 0x1a4c36c86850122 0x178438a87110e2e 0x19e299826f05ba 0x1e7447e85b905a5)) (q (w 0x3a40d6875100ce 0x102430f89f905b6 0xf841da876d0a06 0x10e449587c10f52) (w 0x2f2423c813700fa 0x19c43d686690f62 0x1e6c07884db02c2 0x24e44f24067801e))) (q (q (w 0xd1c0338a1f071e 0x270c592857d0b0e 0xed41f0847901e2 0x1ec449587ad1792) (w 0xc21c86690ce2 0x227c26d81610c0a 0x434058876480cf 0xb6c18d8307105e)) (q (w 0x1f6200883f086a 0x1d142ba857315e1 0x4344968641005e 0x209427f861911fa) (w 0x164c537807d106e 0x3c400781370f86 0x18140018a7d093e 0x1fac39d402f8ce2))))))) (q (q (q (q (q (q (w 0xe4c4f282c300d2 0x10f421a81dd0636 0xd1419f84010812 0xf842728479164a) (w 0x178438a86b480fb 0x1f6a048c26f028e 0x28c0428091110e 0x712048c8290f32)) (q (w 0x1ac4d685591126 0x2a64da876910fe 0x1a414885530e51 0x16fc4f28741037a) (w 0x7742ac838f0586 0x176430e84690c82 0x1f422180a90122 0xd1c1a2882909fe))) (q (q (w 0x4dc59287c7067e 0x181400180f1001e 0xf8427284790a06 0x19fc35b814680fb) (w 0xd344f2897d00d2 0x10242058a1f071e 0x1a412181c28123 0x51a054c67d0daa)) (q (w 0xb7405486b50232 0x1782054c533054a 0x1c5437b82e1058a 0x4660a386b50d66) (w 0x147c28d84ff0a99 0x71418d855902ba 0x91c03589ad0b7e 0x77605481b0835b)))) (q (q (q (w 0x115414988af0219 0x51c39486b50daa 0x6ec030806903ba 0x27942c38243037a) (w 0xe4c1c785b70b7e 0x110c2208347143e 0xf8427283b50122 0x2a408c41dd8006)) (q (w 0x187c4fc8bdb044a 0x110c1a381ad03ba 0xed43e080910882 0xbc1f084e500fa) (w 0x227c28186050006 0x19c43348067041e 0x17a017c4db02c2 0x25c037826b160a))) (q (q (w 0x23144a2874305e2 0x1da424f80f1130e 0x138453e8799035a 0x19c401784a5095a) (w 0x136c0b086050cd2 0xbe033820f113e 0x17e36b86b3028d 0x111a033c6710f59)) (q (w 0x20dc1a285db0e4e 0x246338868e80fb 0xddc054c8c1005d 0x1b34620870e8233) (w 0x20dc03e85d70812 0x10602080de80fb 0x16ba0eec6710ba5 0x1e449a894d0132))))) (q (q (q (q (w 0x127c38d420f8b9a 0x8ee302823114fa 0x2e7407484d90e89 0x1d0a122c49f01e2) (w 0x3c40748b9d09b2 0x21dc23c8201124e 0xf8402084e50fca 0x14cc0018723048a)) (q (w 0x9bc4b5802f0152 0x3a426c87568083 0x22bc58b8b9d093e 0xbc08c80030082) (w 0x1f6c08288288083 0x1f41ec8b24848b 0x3c42bb8825068a 0x18143eb823b093e))) (q (q (w 0x10408c802f036a 0xbf43ed407d8152 0x151c0d183fe8153 0x270c2be865f0fa6) (w 0xcf41a28afb0152 0x139423c80f1164a 0x464302807d07c2 0x7a020c02f0082)) (q (w 0x5c0aa815717da 0xca203ec01b0022 0x172c1e983c11772 0x152c338826503ba) (w 0x99c10741a38ace 0x83e0808c6c83bb 0x8ee41c86c10f8d 0xba161c00f0f8d)))) (q (q (q (w 0xcb20d1c1190346 0xb4e1b48365004e 0x10fc1a28bbd0555 0x1c0439c8bd505a6) (w 0x12ac2568c190db6 0x30ba17ec3e1094e 0x20cc17e89c100c2 0x140c25680030e46)) (q (w 0x464020826f0346 0xbc02084ad0476 0x19a4063868e8347 0x69c4c188288477) (w 0x208450c82af0316 0x12b4017823b0fb6 0xcb60d183298082 0xe3c16987011831))) (q (q (w 0x68c11d42d386ca 0xb4c275423b805e 0xf8c0ee876885a7 0x9141a282d307a6) (w 0xc2a58567020a 0x12b43ed87990a06 0xd1405441058872 0xf8441940a9867a)) (q (w 0x140c001810505a6 0xcb411d84ad0152 0x416020802f0346 0x1a3433e840b0545) (w 0xd941b4802700da 0x26c2013c345190e 0xd941b480a50722 0x1322013c345004e)))))) (q (q (q (q (q (w 0x151c0b8892501e2 0xbf4013882909fe 0x6d4001868f14fa 0x1e6408284e1005e) (w 0x9bc02084ad15f6 0x2bec16181190a06 0x71a013c041095a 0xd944aa83070636)) (q (w 0xca40548a1913b2 0x2bec3ed84e10c0a 0xbc0138041095a 0x19c42584027820a) (w 0x10619e8530805f 0x2182054c67112c9 0x1e12082c5b10462 0x14c208cc671006a))) (q (q (w 0x1f3c0d1c2ed13c6 0xd143d287bb0706 0x9c0b083f50afe 0x3ac583874c838f) (w 0x1f3c2cf82ed01fe 0x15fc25281c708fe 0x1e940b083f50f82 0x203c4098027068a)) (q (w 0x1694075c119004e 0xc6c2008b5081ff 0xf4c2528365106e 0x124422f84f709e2) (w 0x254c0594119868a 0x245422f84f703be 0x19cc07f40b38922 0x35c60140eb81d6)))) (q (q (q (w 0x9c338894881ff 0x20341e38956838f 0x3ac0e380271026 0xf7c2db41dd93a2) (w 0x8c6013895683bf 0x124457d8799138d 0x14c2118c6050462 0x204c2bf8947054a)) (q (w 0x8ee3c0868f0ce2 0x414409857f0345 0x204a082c027068a 0x8ec34786710536) (w 0x1e041a281050f9e 0x8c40ee80eb004e 0x3ac339811881d7 0x203c33980b281d7))) (q (q (w 0x205a059c0eb004e 0x9c31c87810e3a 0x466172891e820b 0x20e408286450041) (w 0x18e401380b3038e 0x30406f402193a2 0x27c3348160820b 0x19020b0c0b3004e)) (q (w 0xa542fc85ff1642 0x8424f8605157e 0x5860b080f702c2 0x27e04f86450461) (w 0x1e0401080b31092 0x27a010c161004e 0x19cc28a80b3004e 0x1a0c37040218042))))) (q (q (q (q (w 0x13b423984a2804f 0x2f409b81310732 0x14e42b881f6813f 0x17d4316862f0b36) (w 0x19ac2cb885b13ee 0xf240a240b385de 0x68e2cc89d282c3 0x312a0e3c40108ad)) (q (w 0x121427841dd831a 0x23fc34487bc8463 0x5640ad86008477 0x1edc00187b8848b) (w 0xa8e001872e8537 0xc3be42c38042 0xb962ac8c1c85a7 0x268217ec32314d9))) (q (q (w 0x2d5a194c33d0afa 0x13c2196ca950006 0x19cc22e8499098a 0x8c625d8230867f) (w 0xd3625785850ca9 0xdde2d0835116bd 0x28121c1c2ed10e9 0xc3e543918af6)) (q (w 0xf940d643c78f9a 0x1b7c39b856487bf 0xf761ee89fa87eb 0x20b2204c4ad0f81) (w 0xe5c5f8443f84fe 0x843f8444186e6 0x132c17944698006 0x8414d447389a2)))) (q (q (q (w 0x99434544858f72 0x56c0ab89a48963 0x88e2b382228993 0x136620786050489) (w 0xb8a276c45d09e9 0x189c26c42e3871e 0x154e42f84b489b3 0x15c60ad81551451)) (q (w 0xe1226cc61309b1 0x159c28f4577882a 0x15ee0ad81550c06 0x9bc06c80db1915) (w 0xf241e78b908b2b 0x2f5a1e7c1450c26 0x364018459b880e 0x36c1a4867e8063))) (q (q (w 0xc74215836501b2 0x1b7c3cb84e5154a 0x1e0a2cfc6d90dba 0xd2429845a587c6) (w 0x35c2d245af8332 0x101c21345b98856 0x16e437e85cb81b2 0x139432684a90b5e)) (q (w 0x80414845b987c6 0x11e409b80d70fca 0x23c1f1859f0b72 0x26416e82df003e) (w 0x134c1e781450f32 0x5c008801b03d6 0x24fa0f5c2db04de 0xb6c0f58385099a))))))))) (q (q (q (q (q (q (q (q (w 0x1014644889683d7 0x204421345cd8bb6 0xa4415e82010b9a 0x7a2e6c26f0fca) (w 0x11e421185a5157a 0x35c00b80110036 0x2e2c2dc87988ba7 0x4dc04383a7003e)) (q (w 0x5c008801b0942 0x173406b85d30f2a 0x443a381eb070e 0xd6a0f5c0170036) (w 0x13140a2844f0792 0x2822dcc01708ba 0x5c09e814109a6 0x7ac3c040a183e2))) (q (q (w 0x1d1c29182db0b72 0x7ae00880170036 0xf8c3c88bcf06d1 0xc1c3c0823d04ca) (w 0x45403085230b72 0x25043d587808b73 0x4ec227833d06b6 0x5c291812d0b72)) (q (w 0x4fa096c11500c2 0x16e622782350792 0x1e041f18cbf0b3d 0x8042dc84a5098a) (w 0xbd43cc87e50522 0x65c137812d0142 0x6c00b801f0e8e 0xbd456d40a18022)))) (q (q (q (w 0x15fc3a187950c26 0x9943c88a370afa 0x42c3c081d3047a 0x55c0aa80a108ba) (w 0x5c008801b0e8e 0x1afc51f86828143 0xc74191816d11b6 0xa442d28201064a)) (q (w 0xf8c1b485270fca 0x43422e80610f02 0x9bc00f80a10222 0x1d1c3b681970332) (w 0x28600d80170022 0x284051826300f9 0x239c3b681990b2a 0x1cba03ec1eb186a))) (q (q (w 0x6c3a3807d03de 0x1e5203ec0170022 0xb4c03e852301d6 0x27643a4407d80fa) (w 0x5c008801b00fa 0x181c445407d82ae 0x3ae3ca80a18ee2 0x1294518407d80fa)) (q (w 0x1e442c085bc825b 0x5540e9823d04ca 0x19ac54c41eb82ae 0x7c16d85810e8a) (w 0x1cac0358c3508fe 0x6c1b4806103d6 0xd041ea80170022 0x31e07580c700fa))))) (q (q (q (q (w 0xd0429585d51881 0x31c3cc81eb8b16 0xb0c3ca407d80fa 0x31e00b80110036) (w 0x1d1c293c33f0f29 0x6c03e8781018e 0x13b203ec0170022 0x2ada276c66d0986)) (q (w 0x6c2a183510aee 0x56c0ab80170022 0x55c0ac8a728aef 0x1d2c20487988b03) (w 0x56400d8b5d1316 0x1dfc0ab80170022 0x6c3a482ed0b02 0x10c20acc0170022))) (q (q (w 0x116c2728479117e 0x1d1c397840f07c2 0x5c00d8011018e 0xcf446b851e8b03) (w 0x15dc264858b8ae6 0x15fc2be87890c2e 0x180c42e87991386 0x55427284790f2a)) (q (w 0x31c3a383e102b6 0x167e00b801b0022 0x15fc2be84c90f11 0x169642e87991386) (w 0x2dc429485cd11cd 0xecc2a183710e96 0x5c008801b0afa 0x16e619e815b02ae)))) (q (q (q (w 0x175437188f50491 0x32fc3278a250daa 0x15740528b8b0f32 0x16e42db8a370ab2) (w 0x16942f186070eae 0x27943ca833d0092 0xc8c488847d08f6 0x11e456f80c70e8e)) (q (w 0x6c2cf872d09ca 0xf840ac80170022 0x169630287948b3f 0x1602013c0270491) (w 0x442cf872f0b4a 0x1d2a2c0c0170036 0x116c226459f80fa 0x185c2bb895d089b))) (q (q (w 0x181425281f10b62 0x1e540ad8155137a 0x1e642568747081e 0x5c00d80110b02) (w 0x5c008801b0b3e 0x1364010877e83e3 0x169616e8a8e89b3 0x15fc1ca85b71846)) (q (w 0x5641f0874b09f6 0x1cb43cc84af0952 0x16043ca84d903e2 0x16e600b80110036) (w 0x16dc16e82df1845 0x11c0ce45cd8ca2 0x6d444586d111ce 0xcf42a78aa506d2)))))) (q (q (q (q (q (w 0x15dc2a1853b070e 0x17342be85870c9a 0x5641f0815b02ae 0x7c439684af0952) (w 0x185c122861d0a46 0x12b43a3840f0b72 0x16042d884d90f32 0x181400b801b0022)) (q (w 0x8c5fe41598f2a 0x23ec5848407063e 0x1242c08c6b1422 0x1cb4191836b1222) (w 0x1df400b80110036 0xd3a0f8c3e102b2 0x11f4387870500fa 0x31ac1b5804903e2))) (q (q (w 0xc8c0018a111222 0x5c008801b0e5a 0x5643be858107c2 0x9163778bd483e3) (w 0x13662a1858b0aed 0x15f42bf87890c2e 0x21743cc84af17aa 0x1e5400186030e8e)) (q (w 0x6c23c846508fa 0x55c0aa80170022 0x1df42c083e102b6 0x15de0f8850302b2) (w 0x56c0ab815509b1 0x15fc25c415b8c06 0x15f4390815b0e96 0x16041f08bd50db6)))) (q (q (q (w 0x443a381f10a06 0x56e3ca80170036 0x8c33e807d155d 0x10942158049080e) (w 0xc0ad831d06ca 0x5643be83e10aee 0x12bc096879882b7 0x12a450d8798825b)) (q (w 0x12e4096815a8973 0x1df400187470f2a 0x5c00d801102b2 0x185c2cf412d8b02) (w 0x440018747025a 0x5643be80170036 0x56e0ac82d2825b 0x2f542be84c90b3d))) (q (q (w 0xcf41d887950972 0xf841b58369063a 0x140c0ac877d0b02 0x56c3a3812d03e2) (w 0x4b600b801b0022 0xe120acc48309e1 0x1e020adc48f0906 0x31c3a3812d0a4e)) (q (w 0x31e00b801b0022 0x4b618b831508ad 0x117446141f1818e 0xe1626a845685a7) (w 0x19543a5857d183d 0x31c18a8319119a 0x7fc57188968973 0x16dc10e85d50592))))) (q (q (q (q (w 0x15fc64185bd129e 0x153c30183de8993 0x170c39e85b10e56 0x28c49e813d0242) (w 0x150c1b886bd028e 0x16f42be85850a72 0x11ec264874b123a 0xf8456f84e508fa)) (q (w 0x117422d8bfb0e5e 0xe041bd83150632 0x129416d80c706ea 0x11f423d84c88147) (w 0xc4c23c842d0e5e 0x13941f080c7062e 0x1d2c1698bfb07c2 0xc5422985e30c2e))) (q (q (w 0xdd41c0837b062e 0x112c05144c9818e 0x1e5a051c4a50992 0x253c27285d515c6) (w 0x73c1b5444b87c2 0x2a943cb831d0856 0x1b7436f844b095e 0x15fc51b85b703fe)) (q (w 0x1d2c1f082dd05be 0x185c5fd872f0e92 0x115c22e845b0c36 0xc5c18a80a3089e) (w 0x31c1ba838106f6 0x112e26284568147 0x14fc29c82330b59 0x1d2c30b81f08467)))) (q (q (q (w 0x194c25281f08993 0x233c05185ed0c3a 0x15fc26444d98e7a 0x28c3298651094a) (w 0x574611850c8993 0x1cac22282970e5a 0xa9c3a581970326 0x283c0f887490c2e)) (q (w 0x28c4fc834d094a 0x2fec26486210bb2 0xe041bd837509b2 0x6c43a44297818e) (w 0x150c300818b04f2 0x19543a5857d0c2e 0x132430e8297119a 0x28c18b83150632))) (q (q (w 0xa5e063873d0c0e 0x129418a845b089d 0x185c3a580c7119a 0x80462c44458146) (w 0x165443b87e5084e 0x187c2eb8a8f0872 0x1d5c4738199072a 0x175429583b1052e)) (q (w 0x233430d87490ca2 0x28c30b874b0afe 0x2fea222c4450e5e 0xdec39e8445067e) (w 0x111606383750702 0x112a096c4a50259 0x11140638317062a 0x1a5c0fc8a268897))))))) (q (q (q (q (q (q (w 0xbb41f0874b0b0e 0x115c25288cd0caa 0x2fec0518317062a 0x31c1c0837506f6) (w 0x19544ea874a8993 0x62c22b84a5119a 0x112c264874911ce 0xc5418c82970eae)) (q (w 0x111405180c7062e 0x153c2ba8a208897 0x1d2425c82ed0d2e 0x14e42a1818b11ce) (w 0x1d5c30e874b0afa 0xa5c32988cd0caa 0xc642d884a50e7a 0x1114225872f062a))) (q (q (w 0x11140f880c70146 0x7c65d0885c8147 0x115c05184d50e85 0x184c0638317062a) (w 0x147a051c0a30e86 0x26aa109c21312be 0x69c2a742978412 0x31ca222c5430a72)) (q (w 0xb0c39e444b88be 0xdec1ba80a3152a 0x2a4a051c0c70702 0x24444f28c9b0092) (w 0xc8c23e847b07c2 0x1d403787468973 0x136630389808993 0x68a068c0d10849)))) (q (q (q (w 0xf0c05a41a386a2 0x122c0094527817a 0x123c3334577893a 0x162e2d582a88b03) (w 0x19da2cfc0330219 0xc1c185827b105a 0x18408745ab933e 0x170e1eb870a8b73)) (q (w 0xcd225dc4bb1685 0x3c422545d3899a 0xec06783148897 0xefc1cc82f28077) (w 0x22bc21840cf88e2 0xfc41f582f2877f 0xfc624682f287d7 0x11c627489e7154d))) (q (q (w 0x24444f28065069d 0x1b0c553463987c2 0x199c179465f94fe 0x8c6118896f096e) (w 0x30da02dc3c900b5 0x7ec286466780d6 0x276a286c55d1376 0x10fc184468989aa)) (q (w 0x10fe1f085b68613 0x1a22345c2430b7d 0x1ee43e386130ee2 0xa0c06a46938006) (w 0x68e30b81a28507 0x115a2b4c5690695 0x117c14d46978c36 0x39408846bd88ba))))) (q (q (q (q (w 0x33c33488d88d83 0x30c12246e18782 0x1a6c2e380dd0f86 0x23fc5538aa50a2e) (w 0x23ec18d831d064a 0x103c3db8425084e 0xf4c22b84010bf6 0xef41d480cf08f2)) (q (w 0x1f1c31a86370952 0x11e41e984e50dc2 0x8bc2a140c38f76 0x16dc47f87ed0aea) (w 0x1edc3b887c3084a 0x17ec31d88470ab2 0xb342fb85e90802 0x1dc409f814508ae))) (q (q (w 0xf04067847907a6 0x1132117c3c3077a 0xef4067822f081e 0x121430986e0845f) (w 0x1fb42e687bc848b 0x15bc2ba85d90f86 0xb6c31882a70c76 0x1a3c3cd81450326)) (q (w 0xf0c1d483d30ee2 0x1efc2f685e3019e 0x121430d87b30c2e 0x2d40418844889b) (w 0xb3408f812f0c62 0x33c3b8813f028a 0x1fb42de823d0786 0x113433887c307fa)))) (q (q (q (w 0x121426d83d30c2e 0x20c061822e8107 0x91427287c70952 0x121426d847907a6) (w 0x20c24c87ba8107 0x20e3e2839907e2 0x190a061c66b1631 0x33e1e083bd109e)) (q (w 0x294c2b1858f1889 0xd342c38c22845f 0x142c2878203045e 0x121435e8230845f) (w 0x134c17942318f8a 0x19c44254245899a 0x9d613a82ca859b 0x2962165c245089d))) (q (q (w 0x218c0bc43c18c26 0xbcc246890f0c7e 0xf0411b87711166 0x5e63328485142a) (w 0x1f0a1e0cbcd0851 0xc7448c43c3829e 0x68e2a281a287e3 0xf54272847916dd)) (q (w 0x15642d88a53095e 0x5ac0838a76889b 0x1b1435087b3069e 0x1a1433e86970e12) (w 0x1294024833d0d0e 0x13941b583650052 0x177c20084070856 0xdb43b1847d071a)))))) (q (q (q (q (q (w 0x2c042858203089a 0xdb650884850872 0x1374226c5910ca5 0x374003834f06ca) (w 0x1b6c34c87050e72 0xd92003c6d70e1e 0x12bc1ea864f0766 0x8c1a783668b1f)) (q (w 0x1c3c00387050002 0xfc447d8c330b1e 0xdb42ea85db09f6 0x121421c88ff1422) (w 0x2252003c7bd0b62 0x12241df436d80de 0x1edc448840f08b6 0x8c21dfc485000e))) (q (q (w 0x16c41df87bb0d92 0x121426a8178877f 0xd3a0bcc3bf0f8e 0xefe1b2836b0092) (w 0x122625783d509c9 0x164627f85471829 0x1f1c012858f11b5 0x175c2ed871d1602)) (q (w 0x30cc4f283930f8a 0x1ef43b8823b1612 0x3145c745c791fe 0x169444b40c588d6) (w 0x13ec286839507ba 0xd5c58f43958afe 0x514042863088d7 0x186c5a340b5816a)))) (q (q (q (w 0x173607a89d68a1b 0x173418d8b750ead 0x114419e85e306ce 0x103c12282cb17b2) (w 0xb2e24e806108b6 0x178c18d89f308a5 0x22bc2078431085e 0x18422d841b0596)) (q (w 0x10c613480bc8597 0xb2c20d88af021d 0x80428842cb88b6 0x69c0b0835a88a3) (w 0x5864ec82ed1146 0xd6e043849d026d 0xf841a6839517a9 0x27e43df87c30fda))) (q (q (w 0x2e604980b8872b 0x206a229c14f0f89 0x19ac54045cd9216 0x70c03581468c6b) (w 0x16b611b85ac8c77 0x5c627f854702e1 0xe601c83a1066d 0xb9e40d82e715c1)) (q (w 0x20221d0c93d0279 0x1ff2321c7fb0006 0x1a66405868f8006 0x3232364c0a30e89) (w 0x1e42370c61906ae 0x105447940c7818e 0x39c07c86c88dff 0x1c0600187a281cf))))) (q (q (q (q (w 0x9fc37c470b8f42 0xd2c54e82228df3 0x9f405142238ace 0xa5430581830532) (w 0x1c5e1a882d28697 0x22aa38dc4ef096e 0x1af455d871b0976 0x50a25dc771098a)) (q (w 0x15ec06341438242 0x1c6e33487868af7 0x12522cec66b0b39 0x12c406344958922) (w 0x12c6306889a818f 0x33a01dc1550075 0x185405940cf89a2 0xf3e26b83ce8167))) (q (q (w 0x110226bc2ed0281 0xc8c068439f873e 0x110630c844481a3 0x49a1efc1b507bd) (w 0x4c36441278502 0x1c9e091811f088b 0x1d22394c94b0bc1 0xc5618a831714a2)) (q (w 0x31723a0c0030fe5 0xaf4154474587b2 0x3cc14a42bf857e 0x18c404281348e97) (w 0xc01087f48ec7 0xf4411b85a88f03 0x200a11bc353028a 0x94c18345a98f02)))) (q (q (q (w 0x10d417a81f71086 0x17fc13d813702fe 0x267c41c89e1052a 0x1e82129c60d01fa) (w 0x14c23c0c7af0042 0x24fa3c2c21d044a 0x11e409b44cf899e 0x56625f81588f0f)) (q (w 0x2dfa25fc66106d5 0x38c39e47918592 0x82410c40e381e6 0x82618d882e81e7) (w 0x86603a806f0e79 0x30b23ccca371061 0xc1a3d5c81508be 0x2bc17a830301e6))) (q (q (w 0x1e54129849d0916 0x18344cf85f90be6 0x209a057c0f7052a 0x62c2be88e112e6) (w 0xa9c5fb883f18f2 0x20d42d584ad05b6 0x17cc13685fd015e 0x136c3068795133e)) (q (w 0x30b422d88090f56 0x2bc54b87d8815f 0x12b44c88c78815f 0x2f141b040f3868a) (w 0x14f425f40f7822e 0x18403c836117de 0x205408680af0ff6 0xc40480f708ba)))))))) (q (q (q (q (q (q (w 0x3de07780af0ff6 0x18c208bcc3f0855 0x12940a2829502fe 0x2fbc41784e50cc2) (w 0x43410c80530ece 0x1e54244811701ae 0x5441a80f70f5e 0x14e05787fb0086)) (q (w 0x117408a84c517b1 0x2024029881504a7 0x14e05787fb0006 0x209c4d489c90f31) (w 0x2352181c3410766 0x22e41a7427984f2 0x1e5c38786c70e0a 0x198419183250606))) (q (q (w 0x11f45f7882f06d2 0x1d9c001880908f6 0xc0c16988148607 0x15c02a82790fb2) (w 0x14c44280610432 0x5407b87af050e 0x1fec00188090086 0xcc39e4015815e)) (q (w 0x202414a8a09021a 0x38c05787fb0006 0x105c1c24015802a 0x182c0d687670432) (w 0x24244f2833d0cc2 0x184c07b87af00c2 0x2bc3fd80031012 0x1dcc442883107c2)))) (q (q (q (w 0xce40a80150f2a 0xcc22e8b9710ad 0x1fec0018809002a 0xe4c46d4015815e) (w 0xce191842b1866 0xdc45b286a717ad 0x14e2ef8405080e 0x11627280450b79)) (q (w 0x30cc01985d70b1d 0x2b6406b87c70476 0x27940308065021a 0xb2c3db8323064e) (w 0x121428185b50f76 0x11e44f840af8f8a 0x140c11d88e901ae 0x1f1433983230b62))) (q (q (w 0xb62071c7c505ca 0xcc23c85d70b1e 0x1564191842b1866 0x143c30b80aa81ef) (w 0x62c0c981b90f7e 0x177460b82aa8157 0x18e211dc3230a1e 0x236c38281a1114e)) (q (w 0x141451b83b30e1e 0x157407b823b037a 0xc9c50884390ab6 0xd9419e80ab00ca) (w 0x38c3dd89e507c2 0x121405787b30646 0x16c428187c50a9e 0xbf425c40ab836a))))) (q (q (q (q (w 0x38c3dd80ab11d2 0x1f1419184850872 0x2ac16587b68157 0x10ba055c7c5090a) (w 0x2ac3e140af8662 0xdcc1be84a281c7 0x686304888081ef 0xac20dec08504c1)) (q (w 0x8ee0d386190ee2 0x38e3de817901c5 0x1f0c1ef84bb0ea5 0x38c5a58603090a) (w 0x18642428717096e 0x1d5a071c7bb0f8a 0x25643a94179835e 0x1edc3b888ff105e))) (q (q (w 0x180c575426181c6 0x139423c87c50563 0x25643c542d991fa 0x30241578145035e) (w 0x221c0f484a505da 0x21843e241af8ee2 0x6bc16c83e10f86 0x1dc4130829b110e)) (q (w 0x1f12071c7c701c6 0x98616581af890a 0x8ec3cd40e381c6 0x23e447540e381c6) (w 0xa0443842d983ee 0x115c29b866285cb 0xc0c19984728607 0x221c2fc85eb0302)))) (q (q (q (w 0x1dc44388c0910d6 0x1ef427f80e30c32 0x8ec3cd87c30156 0x8ee0718635035e) (w 0x8ea193c6450d25 0x8ee0d780e309aa 0x21c4435828102f1 0x38c180823b01c6)) (q (w 0x1f1c0c5886a81c7 0x8ee21c81ae82f3 0x28da004c6710011 0x243e187ed123a) (w 0x135c09087c505fe 0x38c17682a10ee2 0xbfe1e187c48543 0xa84252824515be))) (q (q (w 0x5840d942a1835e 0xabc4df845700b2 0xbb40a2861b1812 0xbfa180c0e302c3) (w 0x129412284e507c2 0x5e217fc1af0602 0x38c3df89930812 0x5e615082ff09be)) (q (w 0xc0426a8c690f8d 0x38c3df81790f72 0x38e15082ff09be 0x6bc18084530489) (w 0x1f12071c0e30f86 0x38e07187bb0b6a 0x1a0bcc91d0b79 0x1edc19387c7111e)))))) (q (q (q (q (q (w 0x2a1460b42458ce2 0x16bc0c981171802 0x173c111857d0f7e 0x180c2b382cd0912) (w 0x91400384790106 0x1f1c3d987710ce2 0x38c3cd87b7064e 0x166a122c7bb0f8a)) (q (w 0x19432f42a18bbe 0x45c18e83250322 0xbfe07187b30856 0x19fc0c8806514fd) (w 0xc0607187b30d86 0x9d631082dd04e9 0x51c193c31d105d 0x372198c6b70e1e))) (q (q (w 0xc7420389e500d2 0x5bc0e240dd87e2 0x1ac12383e7064a 0x1b5c3598147105e) (w 0xcc434d86c301ba 0x37605584a9095e 0x15f413b85a30a85 0xcf44e18c17177e)) (q (w 0xd94301806900ca 0x185c27f87c513ca 0x13943df84790846 0x1ef43d980dd1176) (w 0x3761f080e30156 0x1a40328aff11b5 0x2794214847d09be 0x6143cf416f8856)))) (q (q (q (w 0x161444b81f90d16 0x180c4e182850b0e 0x11e423d84ff0f8a 0x22ec65f84e50f7e) (w 0x1e6c05587bd0f66 0xbfa198c3e101c6 0xf7a17fc4af09be 0xcc43a987c50c06)) (q (w 0x5bc18d831d05fe 0x1ef414d87b701ba 0x1f0c3dd879b0156 0xd3c48340dd848a) (w 0x9dc1808001064a 0x193432382a10e52 0x1a8c3828bd50afe 0x284c3a28471095e))) (q (q (w 0x1ecc1f080dd15be 0x1f0c3db80030156 0x38c3cd87bb048a 0x2ae50d87c48003) (w 0xa6c00080dd8f8e 0x2b2c28b400184c2 0x1fb430b84ff0a72 0x175c1f8416f8afa)) (q (w 0x5bc5ea82458ca2 0xb2c3db85030c06 0x1f0c1f087c513f2 0x23ec2ae805284c3) (w 0x38c3d987bd0ab6 0x1f0c24487b70872 0x9141ca40538596 0x14c13085470fda))))) (q (q (q (q (w 0x1edc00080e30f66 0x15643dd82cb0912 0x91600387c480a7 0x15f433882650df5) (w 0x1f1400085d70ca2 0x14c12285030b62 0xa6e3dd82cb0f6e 0xfc436b87310ac1)) (q (w 0x16c412285030536 0x27e424487b700a6 0x1bf2029c7bb0596 0x1bf2122c0c114c2) (w 0xab4154819904ee 0xd7428b84f9048a 0x1b3c18d854b0c06 0x23ec21384250f7a))) (q (q (w 0x1edc00080e30f66 0x236a0ccc5b10f8a 0xd941b383d90046 0x14a44d487be848b) (w 0x9143de818b067a 0x13437e8117149e 0x101c15382a90ca2 0x1edc0cc85df0bae)) (q (w 0x1eec16589f90912 0x66602980e30f66 0xbcc153826d0dfd 0x14ec2b983510316) (w 0x151c30182610a72 0x1fb43de861709fe 0xf842db8a4f0afa 0x1f1402981990f86)))) (w 0x1edc00080e30f66 0x14e3dd82cb0912 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123157383282740),(1,712789),(2,981897982156128310),(3,626470506071560215876713750580),(4,1139543209628090530),(5,628947897750361596845895303334),(6,220453289377796),(7,16980287669),(9,119860593524869),(10,2064565),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(16,16980287575),(19,2140043014223769698320),(23,139104395894946),(24,1787975784867209222),(25,32946955209650384962371588),(26,139104395993301),(28,14228693133),(29,896314743211597958),(30,1044961021859897513),(32,109408789782566),(34,5172633493306766826251792895574064),(41,67707778809088686980317236),(45,15436669071),(46,9076870068535266394247),(47,405366852517371920),(51,1157564203730337832),(62,1335399),(65,121510062096436),(68,9372085527155850346583),(72,139104395534498),(79,623987371847757954342745899144),(80,16979877940),(81,80273342496881),(84,139104396083413),(85,140202162421812),(87,8117540287063461625989),(89,9408924972660920082594),(90,8191147091331631923336),(92,936845489248239751),(97,1148555360108077278),(98,28715161434176124608938005),(99,15570641059),(100,508963388110798895),(103,9445881502405955821775),(104,55531511914532),(105,100067639189659),(110,118209580613684),(111,378313914779222020),(113,12282396724),(115,131953543258246),(116,14765695123),(117,1335348),(121,824228557710172247),(123,1135030266232471759),(127,671091873372586025),(130,378315014492176388),(137,609136323133165828765366542398),(139,414377900196921350),(140,137451504328858),(147,120408805376147),(149,6493952053811352813704),(150,74356870735914802328141919),(161,122058542899342),(164,70126220505421030774784055),(165,1148557008569884834),(166,1148557009375518910),(167,16980517069),(168,17114734737),(169,1153045214430691535),(172,1153045214363582677),(173,1013431426489106595),(176,126458737123511),(178,55531914207237),(181,10773132750418941878276),(182,10773348923201055662084),(183,332155471741932627675399451171293405773876),(184,1139537714687090857),(188,104461188841552),(194,810742502202318980),(195,90713400713236),(196,1153045214564884688),(199,508963389318750249),(205,727941992360327176379422801926),(206,10847144907794660253702),(207,99517145038996),(208,8892393620049025999012),(209,1085494519158989007),(214,604187283169807904525403889681),(215,14362771508),(216,572008833883758630),(217,1035923583082487942),(222,1085481871016599694),(227,1108007568553853011),(228,549493036447842323),(229,990887587077177492),(231,172041),(232,1108007568553853107),(238,17531453724441157293981700),(239,508967238280781841),(242,1153060609002873019),(243,220455974060076),(245,69825901371471),(247,1761493),(248,9445881522748598747284),(249,62128782958640),(250,1099003665954807976),(251,102266259734690),(259,8412724224885640658996),(260,108308405231633),(262,9445881515601571905740),(263,1787976884513071108),(265,73752924623212613851259028),(268,138548264181897),(271,30239925592079),(273,76473561187227784720392404),(276,2069045968050753350854671383977990),(277,1153060609204125858),(278,1144046262788145329),(279,21103746030645055015066085223368736826),(280,1153054010858962996),(281,628947897750361596845895565510),(282,999912377309855878),(283,5152326320067807220812740979441799),(284,77078245480486929828659390),(285,12080308276),(297,15101255815),(304,326710289176062649514674732127779654451252),(309,122059146903687),(314,571990141984759834),(316,118209782390950),(321,945858736420978835),(322,14765138053),(330,12148048020),(331,9003042556542897758381),(335,1153060604975792276),(336,10256777061285279285303),(337,954843394345042007),(343,12752183462),(344,1139548160047939757),(347,454910295165706260),(348,1783487578738401321),(351,33539064520726),(352,155037179813915),(353,1139490979067232343),(357,118211795648564),(358,1139543212245262498),(359,1157563659545428159),(360,508950742452011053),(361,15101255878),(362,15369412786),(364,5172618633494152180603390147264674),(369,6241755206),(370,17114259603),(371,97317651882126),(372,9408979020804318355618),(377,981897982156111924),(379,105015642783906),(380,10847144930335655264275),(381,17114579131),(382,59380540940373),(385,5172633493308279950223075567976615),(388,9445818437715373744290),(391,140754602500258),(393,887298196832829572),(394,65289927088805083517845558),(395,950348591616016516),(396,124804368744580),(399,62129185644621),(403,436895898266837009),(404,609139043474784617235405987911),(406,981902380739707084),(410,1031444175731146949),(411,116561924366468),(412,125358017388676),(413,125358554259588),(415,16980386007),(421,1031423830403367025),(422,572019281593229374),(426,9076838540037728886919),(428,3394583752918373408805),(429,117111746887825),(433,9076798001593969614983),(438,114358941220999),(440,224306412503116),(442,923326993851793540),(443,9408884439714182652111),(444,727939572995847766944275300358),(445,932334193106534532),(447,17114833086),(448,986377388634980484),(449,14429905074),(452,486444291670548557),(453,698225386013423068555558158355),(454,55531042119757),(456,3468379745205874638852),(458,4868347811700819969217778451669044),(463,628946386297930151885222052014),(464,927845988051402896),(469,1153061151040208950),(470,123709890871443),(471,572024229395554336),(474,69826572378191),(476,279805279438555332391464910852),(477,9003002018649968648388),(479,12027736550504988786756),(480,110016382110514062547255316),(482,1108004270019068111),(483,117661972742198),(487,140202162643134),(494,508967237811183693),(495,9003092097782495125521),(501,8302016732799110881332),(504,53332018872397),(506,4021840609816753848364),(508,9076838537839242788999),(510,131956429430928),(511,1071984270166769830),(513,116562259910788),(518,1114245),(520,981897982156013608),(521,33854018585804027250196524),(524,423386197419933718),(536,1085481869137510536),(539,34088551882774),(541,3099323250600973582342),(543,62129789829217),(544,72544330867513709645316279),(546,8855419053362740609158),(548,62127104729095),(549,15101239492),(550,110621398517234025747955790),(551,122060287959238),(552,486444289657118765),(554,69825297096763),(563,53332421533776),(564,139103254085719),(565,1040450275608510599),(570,628941247698933843128195621000),(575,495452588557656105),(578,139102583685172),(580,69825498677327),(586,1139534415615606868),(600,14295670931),(601,454896551404675113),(603,9335065932723052249140),(612,963850594338021462),(615,17114554558),(620,139105066721428),(630,140202833797328),(633,10773348932546904498180),(638,17180901430),(640,15436906723),(646,118209782268051),(650,140754468642997),(653,1062977070777794724),(656,314454301432251563378183651334),(659,932341889620869256),(665,51682885427219),(672,454893802491289620),(680,37936372719621),(681,3542202753600629358668),(682,1139534412930949282),(683,17114259632),(687,119688342123799251673104425),(692,9003096602489420095684),(696,1062977070777933987),(699,121510330744965),(701,139103590449315),(704,9445818456959042101453),(705,3136216737647807332357),(709,4648854256392002174998),(711,572024229395554372),(712,1040457422433755271),(713,38386973832974126710956073),(714,25995041347460474903633926),(718,17114734799),(719,11074175109),(722,69826370822199),(723,567488191758958631),(724,139103657705574),(726,1144046262788145343),(727,60480052191239),(730,16980385975),(732,14496727049),(733,9445746394416664862917),(737,508959540692861009),(739,4624835099128008873333574556876806),(740,391843407506776071),(741,50583239565331),(742,990889235673391244),(744,9445818464106941358256),(745,8449613206687674122437),(785,62129789599807),(786,123159530602583),(792,12819202210),(793,636377653827673173427274530994),(797,1297063083713544225),(799,140754468831452),(801,16913187028),(811,1139534412930891924),(813,9445881522749001294014),(819,463901001410486289),(823,633901773527669423092334501929),(828,213856219611140),(829,14899724435),(830,216055242866692),(831,218254266122244),(832,414377898519330836),(833,213858904293420),(834,222652312633348),(835,224851335888900),(836,1148553161084690594),(839,139652204838999),(840,3350797),(842,255033179546521786635035754500),(843,999917328870719671),(844,139652339761278),(846,1148557008570163420),(847,3186967),(849,3252503),(851,3350807),(852,3186971),(853,139103321792674),(856,3350811),(861,77380587534779237413494932),(862,123709622222900),(864,14497259667),(865,3252517),(867,3350821),(868,131951194325124),(870,3252519),(873,3350823),(874,216057927548972),(875,213861052039244),(876,217707194990636),(877,216060075294796),(878,222105241501740),(879,224854020571180),(880,8560329705974398378119),(882,47832917008403),(883,3285297),(885,3350833),(887,1000293939306824141793743487026),(888,17181843618),(890,3350845),(891,3187007),(892,860288146155643045),(894,3320796782121629925382),(895,76473634987712128990503090),(896,117659019157544),(898,3252551),(899,3318087),(901,117661972627496),(902,222657145061452),(903,217709342736460),(904,218259904036963),(905,224307217989731),(906,216060880781411),(909,140204712779959),(910,140204712468642),(911,572024230469156911),(913,2089213),(914,125351842578486),(915,1080977173958058118),(916,302088200883787143912926838834),(917,756685010740740136),(918,1026900988382969956),(919,954843394345042004),(922,4021840617514677665836),(926,138548264091780),(928,125358553464919),(929,1143994578694602878),(930,53332018831392),(931,963850593599782998),(932,819735405523927094),(933,12148048005),(934,1008886589873487968),(935,33538997338149),(945,990896932254859409),(949,140204713058533),(951,34638710292517),(955,140749770604689),(956,671095724884533289),(957,127008694263970),(960,92364815892520),(961,9932767300),(962,56629546967087),(963,9933258845),(965,69823399128548118870745222),(966,10773132750418941878293),(967,9261305965378909757502),(968,1837537925454880831),(969,123157584150624),(971,1837521980522930254),(986,486444289657053225),(996,454900949786730532),(1002,139104396026076),(1006,454900949786730537),(1007,18135842856281024290144260),(1008,999899734134243473),(1009,572013783833829431),(1010,32989040254996),(1011,463901001746030614),(1012,77380661294669605875671081),(1014,8855473082259450224692),(1019,140753663148201),(1026,9003051565391419875492),(1037,102266460979345),(1041,97309530816520),(1045,76473561164703732423573598),(1046,132503634845858),(1047,53330877685777),(1051,56631157776466),(1052,14295670953),(1053,508960088904769553),(1054,77380587498685011130130452),(1055,69825297276990),(1056,1148541614803321040),(1062,572024230469492798),(1064,572017629976780822),(1066,9224371956933029675195),(1068,1067469667436363860),(1069,1148550411634221218),(1070,140204713083100),(1072,139104395649186),(1074,1148541614937571544),(1075,140202833838296),(1076,1044962120431427623),(1077,17114259622),(1078,999899734134243470),(1079,140753663090850),(1080,17114259634),(1081,9335137996365948010692),(1083,30240126828564),(1084,135255031472338),(1085,572017632124526614),(1086,38387527302855832113430532),(1089,387322213545590788),(1090,1482888),(1091,127005875339426),(1092,30240126607365),(1094,1139548161054572653),(1095,1153060609002873052),(1099,3320765255823988736044),(1100,16980025491),(1102,104466088214673),(1104,1144039658134085701),(1106,508960088904769543),(1108,26391030841351),(1110,17114521813),(1112,11812569250),(1114,115460667506835),(1115,1040433780048076967),(1117,4685981958111276490793),(1118,56631627382820),(1119,10000318548),(1122,1802387),(1123,14161469606),(1124,1139534415481462938),(1125,46733808001044),(1128,123155302629472),(1129,140204511772897),(1130,118209782366374),(1132,9445881522749001547998),(1133,3136320334185749331972),(1134,463926290647785513),(1135,32989040255012),(1137,16980336855),(1138,9335097462319832735908),(1139,34088551882790),(1140,486444291267928132),(1142,454892702644117542),(1143,9445872504553489531045),(1144,56628540219439),(1146,454917442998018089),(1147,463926292661051433),(1148,1148555905367113890),(1149,55531511914578),(1150,138000991248478),(1151,1026919676791791668),(1152,1026920776303419446),(1153,454896551270432809),(1154,139100503318692),(1156,62128917102600),(1158,62128917102660),(1160,55531042111558),(1161,382843355278901268),(1162,1153045214430666959),(1165,1499312),(1168,9445881522749001547966),(1169,30240126844950),(1172,936845491127328910),(1175,14295687315),(1176,95669055668379),(1177,114358941237381),(1179,16980304085),(1181,4649007398023202455628),(1183,14899962046),(1185,9002984003701568995476),(1186,990887586405974161),(1191,572024230469492830),(1192,55531041751060),(1194,15235268791),(1196,127005875257489),(1197,9933299847),(1200,9335178533160573640852),(1201,8781695141208258961583),(1202,140754468831445),(1203,139103053307988),(1204,414377900465856583),(1206,15503646892),(1207,9445818456959042117839),(1208,1153045214363582679),(1210,9076838540034976899143),(1211,1769605),(1212,1482916),(1213,62126970511368),(1214,62126970707985),(1215,97314363261025),(1218,1153052908997976161),(1219,120960574431365),(1220,860283745827127432),(1221,140200014921894),(1222,12147826821),(1223,14765482132),(1226,122059683774609),(1227,8855473099851636269140),(1228,56630687973398),(1229,9076843046387410083975),(1231,16376045746),(1233,15235195044),(1235,1153060607929024717),(1236,8892371100950437871782),(1240,62129655119889),(1241,127005875388551),(1244,382836208453361669),(1248,53331481591816),(1250,62127776047141),(1252,1135039057156775977),(1254,792725353370058887),(1255,5152341178370925285346085134778534),(1260,1499302),(1262,9261364533069014925476),(1263,125358352932996),(1264,125359090999464),(1266,62128917086216),(1268,99512581062741),(1269,1108003719927611487),(1270,382843355748802580),(1271,140754468946133),(1274,1441855),(1276,69825498669118),(1280,51683154124822),(1283,1130538761300140230),(1284,14429888659),(1285,571987392802971689),(1288,53332421550148),(1289,572010485097603104),(1291,454892702778163205),(1292,12818825270),(1293,17114833111),(1294,74357461319989074437668999),(1295,418884249006489676),(1297,463924642386993193),(1305,17181368496),(1306,567488191758975020),(1307,62129789739056),(1308,17181311039),(1309,15302434957),(1311,441397847553171511),(1312,118761685901510),(1313,9408965508355497582782),(1314,69827176046639),(1315,69825296998447),(1316,91883048268161378104475664),(1317,140204713083116),(1318,17114734768),(1319,59380406648917),(1321,4132561614353581309996),(1326,463918594536169513),(1327,30239858483222),(1329,56631426277455),(1335,141299458900022),(1336,55531578957860),(1338,4685909893917551419415),(1342,17248010352),(1345,108312969494662),(1347,179771359150084),(1348,105011884277854),(1349,118761684983879),(1351,69826370846779),(1356,140753663148177),(1357,116004651442244),(1359,9445872513900345172141),(1360,1108007568553853075),(1362,1824027674583752780),(1363,1783495277937418316),(1364,1004420928631717972),(1368,1108007568553951303),(1369,123709353427077),(1372,2023605),(1373,8523395679932774629508),(1374,120960037585041),(1376,792713258406576263),(1378,53331616104480),(1385,2097335),(1386,17181958327),(1387,130298906689604),(1388,17114833079),(1391,62128917299232),(1393,62129319985231),(1395,14899372174),(1397,9335178535359664062637),(1398,9335178535359059730605),(1399,62128917299292),(1401,92368977051688),(1403,1187973),(1404,815243901531111464),(1405,17114833109),(1406,130304007086190),(1407,572019281391935567),(1408,55531914567716),(1413,52232909922324),(1414,33539064520742),(1416,1004359347591372841),(1417,549493036112338997),(1421,1013431976714764369),(1428,14765719685),(1430,999917878962151559),(1435,1139548161054613724),(1437,454892702644117521),(1438,1085480221950484616),(1442,135254628827351),(1443,135252212498579),(1444,1114133),(1449,9076870067985173766183),(1450,1153060609002799277),(1451,981901280825409620),(1456,891803995416363143),(1458,38386715538020300621275180),(1461,140754468831459),(1462,2089185),(1463,139104396083420),(1464,1842018980395655174),(1468,123159665344660),(1470,30829305680793252013326340),(1473,16980041909),(1474,139103321890978),(1476,17181425713),(1481,10846928735012546469897),(1484,71939646596776409890603142),(1485,549493036716564530),(1487,1085494515132055688),(1491,9261364524271848161428),(1495,73753182904656193365115084),(1498,990910679573217428),(1501,47832447107091),(1502,13503584176538181550119),(1508,572019281593335895),(1509,131951059804241),(1513,62127776063527),(1514,34156213138218936416452684),(1515,10256777048639016419346),(1522,2140029502323630850052),(1523,121503618965598),(1525,8412679160296561352741),(1527,138548129570897),(1530,17531416839961858464342022),(1531,572017632325853246),(1532,14496899207),(1533,1008926177124515936),(1535,463926292795285545),(1538,1153045214430683344),(1539,901254504443870099548657999913),(1540,14161526967),(1541,572024230469533775),(1543,69824827506767),(1548,1783478785128718412),(1550,16980476129),(1552,1769685),(1553,34156176249234388490338350),(1554,26391030824977),(1557,454892702644117512),(1558,14497259701),(1559,1745032),(1560,10335977565),(1561,55531042127892),(1562,463904850171043881),(1564,572019281996030000),(1569,1013430876867567824),(1572,549493036112338963),(1574,38387933077173461364097068),(1576,139103321964720),(1578,508950742586228783),(1579,62129789599789),(1586,30829748429675369062522886),(1587,130299711840327),(1588,824228558381310046),(1589,6375989316),(1592,572019281995743291),(1594,118757189099655),(1600,67627347927078),(1601,572019281996005414),(1602,33538997338156),(1603,56630687752199),(1607,116561924366473),(1609,135252212596908),(1629,77380586962747861326274601),(1631,69825297080375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8c4f280a50491 0x308c1fa86d5063a 0x193451b85b703fe 0xf8427584e50952) (w 0x2443e141998912 0x40da87710332 0x38c3d982df05ba 0x1edc02987bb0f8a)) (q (w 0x159c00340538596 0x1edc3e28b6f0f8a 0xb2c3dd805308f2 0x1eec5a485c6800f) (w 0x279403080490002 0x6663de88ff1222 0x1f0c1f082cb0f6e 0xfd2122c7bb000e))) (q (q (w 0x16942db82df03fe 0x9263f683950b7a 0x11f412285030a8e 0x1ecc00080530f6e) (w 0x1f0c1f082cb01c6 0x922122c7bb000e 0xf8407187b30a46 0x7fc51b42498f86)) (q (w 0xf842ac83f502de 0x1f1430185030f86 0x38c3d982df05ba 0x15cc1a882f28537) (w 0x16dc2be816f0a72 0x1f0c1f088e30536 0x13fc30b87c50c06 0x5be28182490f7e)))) (q (q (q (w 0x4a4402803b0265 0xd94179831b0dfe 0x14ec19e8351116e 0x2f542b9857d0a72) (w 0x5c40b7834d04c2 0x1efc30b859109fe 0x11f428186030492 0x11e43db87c508f6)) (q (w 0xf84165800100a6 0x9143dd80070f86 0x1c3e183e10332 0x6bc3dd82cb0f6e) (w 0x1e33587f68003 0x8ec3dc800101b9 0xee49881348003 0x2444619833d038d))) (q (q (w 0x37635e800080a7 0x4a600086750461 0x20e04188670001 0xc3db84931081) (w 0x117c04180010f72 0x43dc80030f6e 0x20e3e380ab0f8e 0x16dc2de81ff004d)) (q (w 0x307457e8c50804f 0x1f0c000885105b6 0x4a407187b30106 0x6bc16980008157) (w 0xd4425b8b1a82df 0x121426280dd02de 0x145a0b8c0010f8a 0xf7c1cd879b0a8e))))) (q (q (q (q (w 0x180c18d875307f6 0x5c41b288ff09fe 0x1edc26284ef067a 0x12dc09487c30596) (w 0x1f140b7848506a2 0x1bfa0ccc0dd0002 0x6641f588c901a6 0x23fc30184ff09de)) (q (w 0x374262817106ca 0x185c1a887b7096e 0x38c3e284850596 0x60b7833d0002) (w 0x194415280ab0f89 0x1fb4298852b0baa 0x5bc19e80010f7e 0x38c3d981290106))) (q (q (w 0xb340fa882c8003 0x20e18882650c0e 0x2ae3028ba713dd 0x34e308862d0cb9) (w 0xb2432586df0f21 0x38e010874081bb 0x4a641f8aff16c9 0x206c12e86310285)) (q (w 0x65c47882268287 0x5be16f821f0b1a 0x1d3a0b8c49309e1 0xaac15482bf043a) (w 0xaac10e86948333 0x4f20d7c26f086e 0x7220e3c141079a 0xc2415941c984e6)))) (q (q (q (w 0x87602a82ae83eb 0xbb44b6825f060d 0x8ee4c7882c8463 0x1ffa0bec17d0e95) (w 0x38c400424588d2 0x34e25e80d281c7 0x9264c380e90145 0x2d5a130c3cb07fd)) (q (w 0x280214dc48d0942 0x15dc05742ab894e 0xd1c22340af8026 0x1342ca42ad8206) (w 0xb2613782a9054e 0x25dc08880e50145 0x1e82165c40f08d6 0x6422242d38646))) (q (q (w 0x125c1d6848705e7 0xbce00e82f285ff 0xc062d084d111b1 0xc2624684a105e5) (w 0x2152198cc2b1019 0x2f52199c415099a 0xf8424484e50952 0x2bec50d870a86bb)) (q (w 0xbd426a867a86c3 0xe1652f8c5486e7 0x1ec41b0c3610f5d 0xe6e2f28ba6872b) (w 0x1e843028be70869 0x35c200831b0842 0x13942338a1e875b 0xf0c20f84e48787)))))) (q (q (q (q (q (w 0xeb4285855b0b66 0x24143d28001051e 0xb143d785e10b6a 0x161431084550ca6) (w 0x1e74146815d072a 0x308c5b2845504e2 0x16142d984e508f6 0xe54329864f0b0e)) (q (w 0x8ba138c55d0ab6 0x8be310861f0c92 0x1c9c08f808b0e55 0x1b741d486850086) (w 0x8bc2de8a47112e 0x35c06c81370266 0xa34147850902d2 0x17642ae855b0b62))) (q (q (w 0x11e413886210c3e 0x16f2045c39509ca 0x22c6428587148e 0xe5413886210aba) (w 0x30743d2408b87c2 0x22e2ac87af0116 0x1e843c089370f45 0x1f52045c7af0116)) (q (w 0x11320b4c6030446 0xf5426e86db0e72 0x9c60018780845f 0x207ec0fd0001) (w 0x9f400040ef81de 0xb162f289dc84fb 0xeb62c38a450b79 0x10e41228b850111)))) (q (q (q (w 0x24844c287f88787 0x5363088669029a 0xbd40a688d30489 0x8421c86270c22) (w 0x1df41e1414d8006 0xf360018021029a 0x151443e81650fe5 0x4a20b2c5230b62)) (q (w 0x279419085510486 0x1fe42af867f00d2 0x15f40c583ff02ca 0x10642ed833d0766) (w 0x110c22382ab10f6 0x14cc15680030042 0x225a0b2c4ad197e 0x90412181c114ea))) (q (q (w 0x27941908551005a 0xed42568cbf00d2 0x27e4152863a8487 0x83c35b855f0572) (w 0x32fc1da8adf0486 0x19c4185420f895a 0xf340b2820f0ff2 0xc010814d0ffa)) (q (w 0x63460784128487 0x32fc0d8883f041e 0x148c256816517ee 0x90c31881f905b6) (w 0x843be814d0ffa 0x1df40a683c30006 0x2220a6c0030042 0x2263be86450aaa))))) (q (q (q (q (w 0x914044871d0ff9 0x226010877d0872 0x11845bc8bf9117d 0x9c4044843909b6) (w 0x2260018021029a 0x31420a6c67116a9 0x2ffc13882650c62 0x53442c80890fea)) (q (w 0x1df42d88499183a 0x4e43b1414d8006 0x4e6318825d1252 0x308201ec5470079) (w 0x30b4000416588be 0x13b433680ce831b 0x6c64cf8000819f 0x20fcc2990001))) (q (q (w 0xa54000420f853a 0x3e607c80008487 0x183a14ac6070001 0x182c0004299850e) (w 0x5de0bb8000853b 0x213dc27b0001 0x60c000417f82fe 0x61614381848307)) (q (w 0x2143c98d0001 0x282400042ab9346 0xa7e14f8000855b 0x215ccaf90001) (w 0x27a400043219072 0xf0e28a8000876b 0x21e6cb830001 0xb5400043e793c2)))) (q (q (q (w 0xfae32b800085ab 0x20cfc19f0001 0x3c00043fb92f2 0xffe55c8000801f) (w 0x2204c8990001 0x13640004413910a 0x10be25880008833 0x221acb850001)) (q (w 0xd2c00040e781ce 0x9e613c80008697 0x200ac0150001 0x20c00044438e96) (w 0x5f60be80008107 0x285a000c03d0001 0x71201ec32b1196 0xa54115432b848e))) (q (q (w 0x1aec18844458ce6 0x176c5f58c3301ae 0x38c191850b0a22 0x15643bf84450fde) (w 0x111624c86730c7e 0x1dfc22286030455 0x8ae32184990ce6 0x201c33a877f0de1)) (q (w 0x111e3528106888b 0xa4e06d85830525 0xc1c15985eb052d 0xa5e27f8619110e) (w 0x179c0c583290a35 0x5742ac85bd06d2 0xf941ef81c30636 0x1ac4bd832b1362))))))) (q (q (q (q (q (q (w 0xca60da85b1048e 0xcae0e18b5306d1 0x8aa1f2c2dd0a41 0x119e3ff845382ca) (w 0x19cc4d3815305e5 0x1fd404487ee82a7 0x18b4265865888e3 0x1aac23444738c26)) (q (w 0x45407084c888d3 0xe6443244858222 0xdd224cc4c309da 0x201a251c0ed01c2) (w 0xc244a244a787be 0x91c61244b1812e 0x201c12a88b0896f 0x90c0ae877f096e))) (q (q (w 0x256c3ad425581fa 0x9ec3a381f704aa 0x7e4217818302fe 0x3f4304877f0486) (w 0x2c0207ec3210f46 0x894473425582ba 0x9042de82218442 0xbd41bf8808844b)) (q (w 0x3bc5bc43219016 0x293207ec0fd0456 0x10be3bf837f90b6 0x29343ad823d0ccd) (w 0x1e8c217880302a2 0x1f32003c2f5000e 0x201c335800715aa 0x32612080c8800f)))) (q (q (q (w 0x1a1a0a8c7e10ea1 0xc6c4a1442f8092 0xcf42f1806106ce 0x104452083c5021e) (w 0x3c45da849d0916 0x9c43d1840f08b6 0x63622d818c84e3 0x1e94446857f087d)) (q (w 0x180c4a7861d166e 0x1f543d644b78f5e 0x12ee3ea87ae8973 0x12de1ca84b70f5a) (w 0x1eba25ecb890b7d 0x2aea25fc61d166e 0x132e22e84c51652 0x20ac30e85850e51))) (q (q (w 0x7ec46f44d78c82 0x1614110889703fa 0x135c2ac85b70b7e 0xf841f884e508f6) (w 0xe5419f8cbf0f4a 0x9bc13887a10e16 0x21dc10089ec89af 0x11f420e841f0252)) (q (w 0x1e9420283e109ca 0x140c1ca833f09ae 0x1e8425d87ad0e16 0x1ebc30184b704e2) (w 0x144c1aa823289af 0x5fc320835703ee 0xfec20c834b04f6 0x1db442e80ef0362))))) (q (q (q (q (w 0x1eb4385861709fe 0x12dc3d482710976 0x8ce26b87af0c06 0xe5444388fd15d5) (w 0x1ebc30182330f3a 0x8ce25b87a90eda 0x2f542ac8387175d 0x12bc3d683e10b6e)) (q (w 0x140c1ca87d50952 0x12de30182710466 0x1cc40ff8a370ac1 0xcdc1c386d70e6a) (w 0x156428b8519007e 0x15f425b44bb8a06 0x2a0a25bc7af09fe 0x180c28b8519118a))) (q (q (w 0x1ebc25b84ff00ba 0xa9c3ce44d78c2e 0x9b40fb864d12c6 0x1bfc3148333087e) (w 0x15cc2b384110f5a 0xe5426b85590aea 0x14e429d83510316 0x1db43d78603096e)) (q (w 0xcce30b84ff0466 0x1e9425bc33f0f5d 0xb22199c33309af 0x302422b44d985b6) (w 0x129417682af0a6a 0xccc11984ed8c2e 0x1c545cd86da8a13 0xaa4026819d0d96)))) (q (q (q (w 0x19cc4774515854e 0x12a406b87a5041e 0x8cc13887a11616 0x180c0fc420f8c06) (w 0x1bf402180e68a43 0x83c29080d70852 0x177c13b8651076e 0x1514119826d0bb2)) (q (w 0xe5413887a10666 0x39e3d785090f3a 0x12bc5e98229022d 0xd44208420f87c2) (w 0x2cdc31f878f0ae6 0x35c10787a50ce6 0x148c11986ff0a42 0x15143d6861709fe))) (q (q (w 0x1340c587af0c06 0xe5407382a70552 0x1e8419985090f3a 0x110c39540e784e2) (w 0x190422b851306ae 0x39c2fc85ff04fa 0xccc30b8233094a 0x83a073c7af0c06)) (q (w 0x1452107c8e70592 0xd441db8411070e 0x18a43c786510e3e 0x83c3d28b37097e) (w 0x10dc473804d0316 0x1ebc30180e704de 0x148c21c82330a06 0x1e8419985450f5a)))))) (q (q (q (q (q (w 0x14243ce839504e2 0x83e2038c4881cf 0xc74114c703077d 0x28dc0ff8bd50daa) (w 0xf8425484af087e 0xb7c16e84b70f4a 0x14243ce80e70c9a 0xccc2a287ad072a)) (q (w 0x140c13887a10a46 0x1b2073c4390466 0xd9401180a50692 0x1d14346842b13ca) (w 0x2f5436a847d063a 0x12bc21f8a3703fe 0x9c43d083e10952 0x1b52036c7a90afe))) (q (q (w 0x1c842de85b703fe 0x9de2a984b507b6 0x9da13ec45d09dd 0x9f213bc57f0872) (w 0x9f611984a507a6 0x11b432882db02f2 0x1b43d2857f04ee 0x39c3d485030466)) (q (w 0x47401880cc80db 0x145c35782a5053a 0x79c36c8bf50cfe 0x7fc02386510ab2) (w 0x17542ed84f90b6e 0xda418d83250bba 0x298c1eb81f30a62 0x1b41b783b118d6)))) (q (q (q (w 0x8cc13887a10a9a 0x39c3d4857f0b62 0x1b663887a8808f 0x1b416e81610f39) (w 0x2f4c640406d894a 0x15fc1f0811d875a 0x15fc08e41618f52 0x1e943d4827d023b)) (q (w 0x39c036804702c2 0xf641b240478466 0x11c25c406d863a 0x85c64040478f5e) (w 0x2a0c28c40e7948a 0x11f449d41618a2e 0xe520f3c4eb08f6 0x9c43d08701008e))) (q (q (w 0x7fe0218116808f 0x9c43d080d70572 0x8ce30d8aa0842f 0x9de473804d086d) (w 0x11745968af30221 0x104400187a30982 0x9c43d08497090e 0x17ec558427d808e)) (q (w 0xd7425d806d0bde 0x1ea42a6857f0b6e 0x1ebc30180030f46 0x140c27284a9094a) (w 0x1ec41f0804708f2 0x9f43d285b106c2 0x2a1a14ec2710f42 0xefc203804901b6))))) (q (q (q (q (w 0xfc4036842b13ca 0x1e72152c3e1063a 0x150c0c588e709da 0xd742be864d0a72) (w 0x13fc1a88617054a 0xf84272829d0a46 0x9f43d284790a06 0x9c43d080030f46)) (q (w 0x10441d483610f62 0x1ebc023848d0942 0x6040318150853b 0xd243ce831706d2) (w 0xc4164851f0086 0x105c21284270636 0x180c3b684570802 0x1eb40d187a90ace))) (q (q (w 0x104400187a3053a 0x12943d7848d0942 0x1e84023847909ca 0x54613e87a504e2) (w 0x1d4434080630061 0x4bc28f80b702ba 0xda409f831b00c2 0xcf41de83c906ca)) (q (w 0x1eb42b3860302a2 0x12342508411053a 0x11e427284a50f5e 0x1e9413887a1008e) (w 0xa84589406384fa 0xcf41b4852f1726 0x18c2fd84f908ae 0xa743d681a30f52)))) (q (q (q (w 0x128420880030f46 0x1b4425287af091a 0x139455386a3154a 0x9c43d0804708f2) (w 0x9f43d283610f62 0x2de018811680c7 0x9dc3ce861b00c5 0x10441d48aa7016e)) (q (w 0x1e8c3d7848d0942 0x11c23c84e50006 0x9f43d282710f42 0x1e72031c3610f62) (w 0xcf4294869711ce 0x18c1f8806d0802 0x1394252864d0c8e 0x163413e87a508f2))) (q (q (w 0x68c3d483610f62 0x1284208829d0f5a 0x1e8c3d78047091a 0x18e13887a10006) (w 0x4be4998ae70e55 0x2a9c05b80990086 0xea413887a1094a 0xf8c3a883d907a6)) (q (w 0xf441a9812e82a3 0xf8c3a884d30132 0x1e8c2be806307a6 0x123425084110006) (w 0x9f43d287af008e 0x14aa031c2710f42 0x193c2ea85d712d2 0x4be13887a102a2)))))))) (q (q (q (q (q (q (q (w 0x109c1a48031154d 0x17542eb852b07e2 0x71c090800882a3 0x123425084110eda) (w 0x13940a8865105b6 0x1e9423c8063025e 0x1eb40d187a904fa 0x12342508411053a)) (q (w 0xc3d187af008e 0xd843d882710f42 0x7dc1aa854c80c7 0x9ec1a583370a2e) (w 0x18dc0c1817f0bfa 0xb541ff80670ce2 0x180c3b6829f0486 0x1e942448063042e))) (q (q (w 0xd843d8827104fa 0x1234250841108f2 0x8a2023c7af008e 0xf842e140638db6) (w 0x4be02383e680cf 0x27943cb842f06c9 0x1ebc19f87a507c2 0x30cc014812f01b2)) (q (w 0x17542ed84791816 0xb4c2858a4f0a22 0x11c3d382710f42 0x2a9c0188032825f) (w 0x1414012808b095e 0x1e9c2ad82710f42 0x163c387408b808e 0x244c28780310baa)))) (q (q (q (w 0x124508855b0116 0xb4c1f0836513ca 0x9c43d080470f4e 0x34423c83e68117) (w 0x9c43d080470f4e 0x5440ae83fa82a3 0x1ebc60e87a50116 0xf2045c12f0ab2)) (q (w 0x22c1ca403d81b6 0xdac02486788117 0x5ac1c6806d0d7e 0x4be014840714a6) (w 0x122406888fb040a 0x14420a8ca1111d2 0x1e5c52986c70f1a 0x2b5c320416b88fa))) (q (q (w 0x11420c0c61d0baa 0x1cc41e041a3840a 0x6042c786d702d6 0x68c508847908fa) (w 0x544215416b852a 0xd64068415182d6 0x294c2ea858e82d7 0x142a10bc5110a1e)) (q (w 0x175c2ed858f14a6 0x11f410b828b0852 0x28440d1815102d6 0x175411783be82a3) (w 0x1b6c17e850b0e06 0x1cca114c47d14a6 0x142c1a185630062 0x163c1ea85d506ca))))) (q (q (q (q (w 0x6ba13ec47d0452 0xefc083879d04ea 0x1c2435086970236 0xc45b8867d0d5a) (w 0x139419e8049094a 0x10041c6806d06d6 0x23a424488fb14a6 0x3643e4816704fa)) (q (w 0x284421c803d13da 0x9c43d080470f4e 0x10ac09788fa807b 0x46e50888e90912) (w 0x11e411481810b1d 0x46e14a8a110236 0x18e2c7822f00c5 0x142c52785d508fa))) (q (q (w 0x46a097ca1105fa 0x1754031411b8406 0x143c45e80d114e2 0x54401e812f0236) (w 0x1e9c16984391422 0x9c43d0808b008e 0x135c1b087b10f5e 0x8aa01ec2710e16)) (q (w 0x18e20d80478006 0x22e33984911229 0x1df411584db08d1 0x20da08dc33f00c6) (w 0x1fa42ed86990c9a 0xf452e847f1446 0x11c41a284c70236 0x19cc19f80630456)))) (q (q (q (w 0xcdc2bd408b8116 0x534115412f8022 0x54a01ac035067e 0x181422f863d0c52) (w 0x1a743fe414d8ce6 0x11fc46e899701c6 0x2241a2811b007a 0xd40a687ef08e2)) (q (w 0x22c19f8063092a 0xd40508434806b 0x18e0bb8242806b 0xca2045c40b1331) (w 0x46e0da81ad0bc6 0xdac1b28023085d 0x5360e383a08047 0x5463ac80030eb5))) (q (q (w 0x54e01a85b50f99 0x59e30185591495 0x52c0bbc3e10979 0x1ffc00386690efe) (w 0x1814525855902a6 0x292c1d18669041a 0x1c2d8860510ba 0x64c5868c848303)) (q (w 0x176c30885a9031e 0x11e418484270cb6 0x38c0af860310ba 0x15043f2887705ea) (w 0x6043f785b10cd2 0x180c071418f800e 0x6b6334885d107a 0xc2438d818f0f99)))))) (q (q (q (q (q (w 0x63e00385b1035a 0x1dfc0a5816702ed 0x1c0a987ff0cd2 0x184426c865a8297) (w 0x52c40088dd0b52 0x1c2d886690612 0x1fbc0c78ad90f9a 0x63c06b81f10302)) (q (w 0x52e33480070b62 0xf9c0ae847901a1 0x3bc0cf83fb0fde 0x3f4400877f001e) (w 0x3f60c6800f9012 0x20320a9c1db0079 0x11e410341678652 0x18c0c1880d076a))) (q (q (w 0x3f43f880f90486 0x18c22e811080c7 0x52031c00f01f2 0x19c414f40f9867e) (w 0x3e4156874c82ef 0x7e2031c00f00c6 0x208a07cc5e70bfa 0xf4121830702ba)) (q (w 0x3bc086806100e6 0x63603984128303 0xb541fd82551019 0x64c153826d0bba) (w 0x63616d818d007a 0x91c18885c51025 0x266c0e28543047a 0x5743ae806100aa)))) (q (q (q (w 0xfec4ad810d01f2 0x203c1ab861701de 0x3e63f88181031a 0x2874182830f0459) (w 0x5c15581d30a86 0x25420c7c1a9173e 0x203406b818f02ba 0xf40398001021a)) (q (w 0x203c30b835701f2 0x63f88181031a 0x1f3c13c80550825 0x3c07e80630002) (w 0x6007806304a6 0x1e2202ac5f303a1 0xd8c03d406380fa 0xc2408684d3050e))) (q (q (w 0xffc1f381770bfe 0xa5400780ef0362 0x23a03dc0150142 0x11e432081370ae6) (w 0x15c22b84a509ca 0x5fc5e586c9021a 0x5dc20c85ff0306 0x10240d883fb07fe)) (q (w 0x1ec050829501de 0x6000800f002a 0x7da007c6710105 0x5f401b83071312) (w 0x9ec364881b050e 0x3bc0d883fb12b6 0x28414a8001001e 0x67a000c0150812))))) (q (q (q (q (w 0x600080eb01de 0x3e3a2893b09cd 0x431280210029 0x5541f580148003) (w 0x607780010486 0x301200ac0730079 0xf202bc49707de 0x17d4061407383ae)) (q (w 0x2a3a03dc4d106ee 0x5ac3ee407d857a 0x32ec19182b7083e 0xf2047c03d0107) (w 0x13345fd40a1856e 0x97c10a40c389a6 0x33e22e80ce81d7 0x2132077c0290209))) (q (q (w 0x841e340f98c3a 0xb9c05a40fd8f9a 0xa143a4806f0126 0x4d205ac8c50eea) (w 0x190209ac0870276 0x1734183413b858a 0x134c0028087026a 0x3f405a88e30eea)) (q (w 0x12842468004816b 0x45a09ac0b5000b 0xa6a0aac2c904ee 0x152c439416b893e) (w 0x28440d1827c82ef 0x28419180d10fba 0x28601e80a302c6 0x3fa051c08f0e59)))) (q (q (q (w 0x116c18a843304de 0x1d1c051872f0c0a 0x1cb418983170586 0x123c62140a3807a) (w 0x68207fc33b0672 0x14ec2dd84030b82 0x117433a86171352 0x2a0c18c86c900c6)) (q (w 0x1d220bec31302ae 0x18a0bfc5b5006a 0x1b240be81818a8a 0x277c07f417d8626) (w 0x19d427b40ff82fa 0x1b241cb839d08be 0x17045cc806282fb 0xc4c0ab83190ae2))) (q (q (w 0x604364817d0672 0x5f418986c90672 0xc4c0c086c88307 0x16ec130815a8303) (w 0x18c22f84f709ea 0x19d418981570302 0x5f419c81830d92 0x3fe07f87470546)) (q (w 0x18e0318549018d 0xce4417835b003d 0x3fc3a6841b117e 0xc6c3648063007a) (w 0x2dba00fc3130676 0x1e542b3812f073a 0x31e189801f0d92 0x1b243ca85670151))))))) (q (q (q (q (q (q (w 0x7e00f8313018e 0x1b22019c03305f9 0x15643bc40a980c6 0x259c1e189650156) (w 0x19c400f857b0e5a 0x2a401e877d0d92 0x18c04740a98e7a 0x7c2bd872d0002)) (q (w 0x1cf405486c90ce2 0x1cf4364802f00c7 0x240968a88811f 0x19c454f85ed0c3a) (w 0xe04047832d0d92 0x18c1bd83750e7a 0x6143b5874303da 0x5dc30185670a3e))) (q (q (w 0x1cf400f83190d92 0x19940508742803f 0xc39e86c90146 0x1cb4031808f0e5e) (w 0x244364401f803e 0x7e00f80630e7a 0x1cf400f817f0e99 0x18e26280c2803f)) (q (w 0xc02047c0fb015d 0x117424c40918c22 0x28e30182228143 0x39a054c45b0595) (w 0x184418140ab8436 0x30e04e8236815f 0xf2063c2570079 0x96c01e40e784b2)))) (q (q (q (w 0x3fe0b9803c81f7 0xf2096c24d0079 0x99401e412f84c6 0x56e2a5803c82af) (w 0xf20b9c5470079 0x99c01e41778a92 0x5fe128803c82fb 0xf20c0c24f0079)) (q (w 0x1dc01e407980f2 0x1c6038803c80ef 0xf20c1c1cd0079 0x69c01e418d8352) (w 0x5d60ba803c831f 0xf20bdc17b0079 0x75401e419f834a 0x6960e9803c8343))) (q (q (w 0x6ca01ec1d90079 0x6d40c241a7836a 0x6a60da854e830b 0xf7a0d6c1b50a99) (w 0x16c408d41af8b62 0x1cf400f83cc8237 0x7e00f80008363 0x6120d9c1570621)) (q (w 0x6d628e85170422 0x7d20e2c18f0a7d 0x19ac0d941cd85de 0x71630c81c483a3) (w 0x116433a84c502e1 0x10e404485a882e3 0x10e401a82448113 0x1dc286801e83a7))))) (q (q (q (q (w 0xce1a0803283ab 0x21ac43885f9015d 0x12bc3cb40af9812 0x7da0ebc4eb09d2) (w 0x3420bfc0fb02fe 0x115a0ecc1630f0e 0x5142fb81db80b6 0x7b630984d50472)) (q (w 0x540c18b47003d 0x63c4c5418380ee 0xde01b818483e3 0x7a0c2c0771565) (w 0x44a0fac115043a 0xabc15a82db0bfa 0x7a089c619031e 0x5b20fcc115002a))) (q (q (w 0x5ec0d040298052 0x68607f81a482f7 0xa0a101c19f055d 0x67c4354125824a) (w 0x8362698994840f 0x16e227805b0289 0x235401e827f02fd 0x7560c781d482ff)) (q (w 0xabc15a86f90079 0x84609681f6807b 0x10e410dc2451029 0x88e0978306843b) (w 0x7c06380770341 0x17f42ff828105b2 0x7c4103818f0bd6 0xb401588768343)))) (q (q (q (w 0xb601e80728057 0x1a2201eca1b0489 0x2c443f440738c26 0x61c0d241f1868a) (w 0x28e051888e830f 0x20a4114ca391869 0x420d82cd0146 0xd42da87ca845f)) (q (w 0xbcc17a80d2846f 0x7a050c0cf0142 0x4e009801d0032 0x15ac28d803901d5) (w 0x5c00f401982ea 0x4a008c01b0022 0x160427883e90906 0x7e200bc45f0312))) (q (q (w 0x6e22f86c1030a 0x760ac84c70025 0x25bc4b880570025 0x5c2c0801c80af) (w 0x39c10a401788be 0x146200ec175010a 0x33e301857502ea 0x5600a8077003d)) (q (w 0x21429340778502 0x364211802281a7 0x5660fe82d081d7 0x94202806706d5) (w 0xac43b842b0852 0x4d43aa402581b6 0xf3c267801280cf 0x21c04a82f2826b)))))) (q (q (q (q (q (w 0x4a04ac0b90176 0xbd40f640b98132 0x8420c4c1d1030b 0x1974186862f018e) (w 0x15f452141ed85ea 0x31c0968a3711f2 0x27920fcc307047a 0xc820fec02b1112)) (q (w 0x62432282118006 0xda403081148473 0x90e1a287f107c2 0x1fbc12181d10ff1) (w 0x62423082390fea 0x15d400e418996da 0x21c17a8134803b 0x63c0ea802c826b))) (q (q (w 0x7560b984ff0dc2 0x8e6177818f055d 0x90e0fe83e10771 0x7e2126ca1b1061) (w 0x93400884d505ea 0x180c184885c83f3 0x2052127c6690122 0x8440fc803d807a)) (q (w 0x1ec00941f98c8a 0x190c2cb866b08e6 0x165c0bb85d105d2 0x440fc81570cd6) (w 0x130c0f6407b8312 0x11c00886110cda 0x2f2023c18900f6 0x2d8203dc08501ce)))) (q (q (q (w 0x1c61ab818d00e2 0x19fa0c6c3470891 0x1fea0f6c6cd05f2 0x2ca023c0470e46) (w 0x65445440b38022 0xcf4503865c83f3 0x184c61a87e905b6 0x9461a488a48423)) (q (w 0x11c0018a1b0295 0x9fc40d855684a7 0x220a12ac01110e2 0x95e3f3825103fa) (w 0x61612981850c85 0x1f4404880050cdd 0x11c0c2824f0cd2 0x28d412081be800b))) (q (q (w 0x143ec40918b4e 0xc244688944800b 0x2be17780ae837f 0x2ba120c0310fbd) (w 0x160c2800509aa 0x86440d809f021d 0x207c1948767026a 0x443f2890301ae)) (q (w 0x27e1b9826f008e 0x28dc48484ff12e9 0x15040db81b9103e 0x9dc2ca818b10ee) (w 0x56451a40af91ce 0x4d417d809e826b 0x286c1f08225015e 0x10e40c286110c8a))))) (q (q (q (q (w 0x135401e8005008e 0x76406b82b6800b 0x16002824c807b 0x140c2866d0141) (w 0x11c001814b000b 0x1600080050c86 0x1fea04fc0650381 0x1fea050c0051436)) (q (w 0x2be00287cb15b2 0x2220c2c97703e9 0x2bc3fd866903e2 0x28400287ef008e) (w 0x1c0088072800b 0x1e00285b10006 0x1f42039c0650df9 0x732044c7d311ee))) (q (q (w 0x1854002866b0022 0x455482108143 0x1c02386450cd6 0x7c43f740af800a) (w 0x1fd405087cb015e 0x1c02380050cd6 0x1c008837e800f 0x1e4568005800a)) (q (w 0x20c2023c0f5003d 0xb6c07c40a191c6 0x24fc41a882708ee 0x129423c88e30246) (w 0x10541f08adf09d6 0x8d2057c0a1000e 0x48c1fc893f0272 0x2b7c27584a508f2)))) (q (q (q (w 0x185c20a837d07c2 0xfdc05780a10022 0x1d0a050c4db06fa 0x8ca057c0e101da) (w 0x18400a8369067a 0xb9c095813e81eb 0x7c061809d07fa 0x231400a810d01da)) (q (w 0x13ac23c84a509b6 0x1c56f83e1013b 0x79c56f40f98022 0x150a095c3e10872) (w 0x231c2fe84570796 0xd4430b818f11aa 0x1c09587fc8273 0x14e40b987d08257))) (q (q (w 0x17ec2be86471626 0x115c5ea87110802 0x11f40758aa700a6 0x185c29183e103ae) (w 0xde20e6c465094a 0x1c242c3864d0da6 0xe4c1df8049087e 0xf841c782e31382)) (q (w 0x4ac0e687cb143e 0x4e456f84eb08ca 0x10e407c852306a2 0x272024c3e10752) (w 0x18c204ec011000e 0x2f2c03c899500f6 0x44252809d07a6 0x264499801e80f7))))))))) (q (q (q (q (q (q (q (q (w 0x1c26988c50186 0x105c0708124813b 0xf4c04e8bca8187 0x1ec27384e908f2) (w 0x30cc19284f280f7 0x3ac1df88770fca 0x24cc18b409d89d6 0xf4c5e580710132)) (q (w 0x115c2008417013a 0x1b141b88439094a 0x1d1438787050e1a 0xea400388331426) (w 0x1f5c1a886170a46 0x7da038c0110272 0x26c042801f0186 0x25405d80bd050a))) (q (q (w 0xf4c5e58079025e 0x1c427384e908f2 0x4402487f900f6 0x1f6a024c0a10026) (w 0x1b1c0b688771236 0x16dc62b85650e6e 0x8f419283230846 0x24ec0f98ac5076e)) (q (w 0x13ac23d83870872 0x1ff456f800707c2 0x2f52038c049000e 0x1ee2bf811d0336) (w 0x1f4c04ac2ed0405 0x26e02183e100f6 0x236c0ac8c3302d9 0x26c0fe87e510ee)))) (q (q (q (w 0xe1c08684a30086 0x44462801507c2 0x1a1c02184a28137 0x2f543778273021a) (w 0xefc0298325083a 0x5404d85230c2e 0x11e42528439118a 0x1c1436686c3154a)) (q (w 0xf8427580eb154e 0x12bc1c384a906e2 0x124038801115be 0x12a436b87190902) (w 0x1c456f84eb095e 0x14e024838707c2 0x2c34038c525041d 0xb5c03e81070c42))) (q (q (w 0x21dc3f281990402 0x10c04a87d704de 0x20cc21c810d0946 0x26e00886f3000e) (w 0x27440e81d50fad 0xefc30b841d0646 0x231400a809b104a 0x10e4275847901d6)) (q (w 0x284c2578371154a 0x2a9c38286c30d46 0x26e1c380071066 0x1e4043812f0179) (w 0x26e04d83d31796 0x2f40c080e70075 0x2f2c23c8079010e 0x26c27484e707a6))))) (q (q (q (q (w 0x4402480530ff2 0x12653e81b28077 0x63c0bf850d0029 0x13e4531405382ee) (w 0x180c2b485171052 0xc6c450856d02b6 0x238c1d48ac50026 0x13ac23288351276)) (q (w 0x26e3a280070872 0x3c04c84630025 0x1e40be8b3d0176 0xf8c1ea84dd0ed2) (w 0x1c21c809b07a6 0x1262d88048801f 0x2ec04c88e30025 0x20d403c817d167a))) (q (q (w 0x13a41e983e30ed2 0xec00387fd001e 0x26e076801e801f 0x2f5c13b80710339) (w 0x78c3108b0d0b4a 0x1f9410082d716ca 0x6ca038c26f10ee 0x246c3ec409d8ce2)) (q (w 0x1c4050c157013a 0x1b3437980eb00e3 0x2a9c55283710d46 0x12bc3a28a130872) (w 0x10e403840bd89d6 0x2a9c36686a3095e 0x8d2038caa50de6 0x54462811f01ee)))) (q (q (q (w 0x1c406b810d00f2 0x2a9c05b8043013a 0x12943a28a1309b6 0xec05e84dd095e) (w 0x1d3c3f2400f801e 0x61c537407190ee 0x88c188805905ee 0x43406b80e1003e)) (q (w 0x10c405d8081010a 0x55c04e876700f2 0xf4c02cc0110b62 0x3c27483e309d2) (w 0x2e405d400f8076 0x3c04e87fa8103 0x2cf4040400f8076 0x2063388a988077))) (q (q (w 0x3d40868095015d 0x35c0ff80ae8173 0x50408f8015021a 0x2e43ed815505b6) (w 0x2e600384a50872 0x19dc3b4801d1161 0xda44508311014a 0x7cc1d88c6b047a)) (q (w 0x1c26d88330172 0x12400884e109be 0xec1f68012803b 0x72a052c17d167a) (w 0x254063812d015e 0xefa04ac0111236 0xc8c488804d0066 0xb5c0cc816d161a)))))) (q (q (q (q (q (w 0x3ac3f2887702b2 0x1c3c36386f50e0a 0x11f423d83e10f2e 0x852012c02504de) (w 0x44458808d0af2 0x162415d8c848067 0x31c0968a3703ee 0x5640ae8033047a)) (q (w 0x441f087e510ee 0x35c21187828067 0x941d482f30066 0x20d447180950fb6) (w 0x20cc1f0843908f2 0x20cc1f084e5000e 0x1e40864025800e 0x7402480248067))) (q (q (w 0x1f6405a8754803b 0x54206801e804b 0x186c10182b30502 0x45c021801e8093) (w 0x13606b80e101da 0x13fc0b9857d00b9 0x185c191890117aa 0x10c03d87d3077e)) (q (w 0x38404d40438872 0x4cc08f801480bb 0x1c14021407b821a 0x11ec3cb870f0da6) (w 0x1614311404388fa 0x1ec02e8043069a 0x122021c4790fae 0x138c021805d85da)))) (q (q (q (w 0xb5a021c00f003a 0x3ac3f288770402 0x88432a408d8dea 0x26e038809585be) (w 0x2d665f807b01ae 0x7426f84790086 0x248a021c0a1001e 0xd0c5be800d088e)) (q (w 0x36c21183650682 0x1e5c04a807101b2 0x137c0218cbf011a 0x3c00e843909c6) (w 0x3542f98456801b 0xda420b811f067a 0x13840868061002a 0xcc5e54043894a))) (q (q (w 0x13941e983e300b2 0x74244804d0086 0xc8c2108728803b 0x2dc401185af063a) (w 0x3400e402384de 0x19340bc400d801e 0xac33e401d85b6 0x2f5c16486a10856)) (q (w 0xae2e5826f04ee 0x10e26f8cbf0135 0x1ff423c84df0169 0x141c1df404d800e) (w 0x178414887070e26 0x32c06086d10da6 0x16942bf8243033a 0x1665e9826f0c42))))) (q (q (q (q (w 0x2f4c02c810500e1 0x7413b843711ce 0x1fec04e87f903fa 0x1b6a00ec48909c2) (w 0x1e405286b508c6 0xf643ac81470ff2 0x7427283e307c2 0x1743e5804d0912)) (q (w 0x343fe800f0872 0x29bc051400d800e 0x4840a6400f8fb2 0x4b400581f7003b) (w 0x33c4588631025e 0x10a2005c01109fe 0x236c1b8842501d6 0xdac1c3834100d2))) (q (q (w 0xc6c19b8a1106ca 0x2144e681a6809b 0x324c15a82eb060a 0x6d402cc5fd12aa) (w 0x186c3bb8af7009a 0x9441f081ad0022 0x20cc19487691052 0x1c00687db0c36)) (q (w 0x174301883480bb 0xfc026405d800e 0x11ba01fc5190a2e 0x2a3c16384a908f6) (w 0xfd439a88db0c42 0x6ec1b5831d064a 0xfc27c8ae30a5a 0x28dc21f8c570ab2)))) (q (q (q (w 0x140c128857f0192 0x35c489403f87c2 0x12844728abd02ba 0x180c0da831b066e) (w 0x186c3bb8af700b2 0x1d843e9804d8022 0x180c00681af007e 0x1474076859e807f)) (q (w 0x1d94417831b036a 0xe0a026c603009a 0xfc3eb804d0bfa 0xfe02e800d035a) (w 0xca4026c7770ecd 0x1f6433b88310c36 0x3400384db007e 0x23dc410403f8022))) (q (q (w 0x1f464240599052 0x28dc11e891a80bb 0x73c4f240698afe 0x2064191807d856e) (w 0x23dc40e406980d2 0x1640448069104a 0xfe003800d007e 0x9b409b89b3015d)) (q (w 0x574340829108f2 0x9742ba8085042a 0x180c0d78769110e 0x16600880071066) (w 0x4dc20b82810c65 0x2bdc4ad80850e86 0x16406b88870eee 0x6bc3b484ff0c2e))))))) (q (q (q (q (q (q (w 0x4400388330c06 0x13f202cc0070fb6 0x1a600384db0cee 0x16441088a100f9) (w 0x34003883300d2 0x27e402f4059807e 0x11e416d84eb054a 0x941d484d3132a)) (q (w 0x148c21c875500ce 0x961f08059007e 0x139415284a900bd 0xf84291848909d6) (w 0xac42fc838280bf 0x10e402f8479110e 0x1641f0811b004a 0x96008803f001a))) (q (q (w 0x441f0811b0099 0x1c01286770fb2 0x1d92012c00d09b6 0xbb44ac82970412) (w 0x943eb800d0022 0x163c3cb4025807e 0x23d406880eb0baa 0x1f444808163056e)) (q (w 0x1d7c105803c809b 0x441768959060e 0xcf443481c280bf 0x91c41d806b146e) (w 0x4402f888680cf 0x17e42f58aec80bf 0x17c0264069860e 0x6a4033805907c2)))) (q (q (q (w 0xfe006803f004a 0x28443ee8205042d 0xc8c0688a710a22 0x3401f881d02c6) (w 0x21b2012c02500b2 0xfb404c81bd09a6 0x29f41d5403f8022 0x13600380250b62)) (q (w 0x1f6453782cd0621 0x16604480110b62 0x3c53780830e49 0x3402c85b10fb2) (w 0xdc09d400f804a 0x4dc2fa80390426 0xda201bc6030c82 0x2a6a01cc36500e6))) (q (q (w 0xdb425140598dfa 0x128404383f3157a 0x1d8401f88e30026 0x34201fc011104e) (w 0x21843b3405f82c6 0x57c16b40678022 0x1940ca81c080e7 0x334160828e80fb)) (q (w 0xd24343810904e6 0x20bc1b48325083a 0x1a9c358847b00d6 0x9a448d408981d6) (w 0xf8c044409580ce 0xa4c0fc82408113 0x7840f184550496 0x1e5c04480948137))))) (q (q (q (q (w 0x7ac00780250872 0x115a044c00d009a 0x16619e834900b2 0x1f40fd80ab0495) (w 0xf8c37480b703f2 0x1b401c8aa5154e 0x7ac25284a900b2 0x1e1417040598b96)) (q (w 0x2dc4fc809b0692 0x1adc36d86f70dce 0x51c35a86b30d72 0x139427383e307b2) (w 0x340f5808900b2 0x186c02680250b62 0x57c03f4059801e 0x14402581c1014e))) (q (q (w 0x12e0358369069e 0x12c01fc231007d 0x137426f83bf064a 0x1b6c38187970d22) (w 0x12e21c847b08fa 0x1b614780730521 0x7040e1815f1491 0x1941b38051105e)) (q (w 0x1884036842316e2 0x1cfc025844d0bb2 0x1e5c38686f50dd6 0x12e23e847b0b62) (w 0x4da039c01110c1 0x2bdc04281b101c2 0x13fc2a288870dc2 0x1f60088073104e)))) (q (q (q (w 0xadc13e81a30fb9 0xe2a03fc47b0646 0x1a7c35486790212 0x1764310806d0dda) (w 0x10741d983430c9e 0x20bc1b483250846 0x1c9403e806700d6 0x12c25783d500fe)) (q (w 0x10e4006847908f6 0x3c02680250b62 0x3134394404b80b2 0x70c0af8289047e) (w 0x1acc02881470382 0x109c36b86fd06be 0x115c20083f1084a 0x12242758039067a))) (q (q (w 0xe625484a500be 0x9401c83e3007d 0x164007861b009a 0xe6006804b0b96) (w 0x19c0398959104d 0x12c01c84e507c6 0x44007802500b2 0x16fc1d98734801f)) (q (w 0x6e40db8909146e 0x21dc0388159161a 0x961f082250fca 0xdc4868c670f2d) (w 0x9406b842301d6 0x11f423d84791042 0x24201cc83507c2 0x1ed425982c90aba)))))) (q (q (q (q (q (w 0xe40b183230a82 0x3c00384391066 0x236c3944039801a 0xb741d78c3504ee) (w 0x9bc03880430c42 0x282c23e847b1372 0x1cdc6038796807f 0x11f41f0890d011a)) (q (w 0xbcc26981448087 0x238c4a28097157a 0x10c41887650097 0x108c16d82dd105e) (w 0x10e401f80d70592 0x2d92021c01108f2 0xb242ea855d0b1e 0x150403f88f50f6a))) (q (q (w 0x10e401c80430646 0x11f423d800f001a 0x20c44788208073 0x10e2d8883514fa) (w 0x57c3438191013d 0x11f423d8b650f2e 0x19401886b6809b 0xf54562836b028e)) (q (w 0xb24211882f009a 0x26e403f803f01b2 0x11e401c85b10086 0x3c00680070872) (w 0x2c2c18e80248063 0xf84272805f0856 0x5144ca84b08073 0xe406b82c905b6)))) (q (q (q (w 0x46c3b48439106a 0x1394252805f1042 0x44003883307c2 0x20d453e822e807f) (w 0x208401f80110b62 0xa9201fc05f000e 0xb243268bd504ae 0x122402f85cb0072)) (q (w 0xe61f084e50952 0x1c408b81911619 0x8c1b840438fca 0x1394254864d0c96) (w 0x4402540238912 0x12c10683088097 0x1d9419380228097 0xb2416d804b1796))) (q (q (w 0x172c418804301ae 0xfc01c8a0b0912 0x13c49140398872 0x240f2875e8097) (w 0x13600886710102 0x20bc1f1831d0045 0x47c10c803a8047 0x2b401d404f8246)) (q (w 0x4f40a084cd0262 0x24fa01dc269009e 0xfcc2728013094a 0x1d9c01d83d307da) (w 0xb2416d8023009a 0x172c21c804301ae 0xfc505848900be 0x3c00680310072))))) (q (q (q (q (w 0x4c09081c6801f 0x44471814f0012 0xa3c3b782908013 0xc600880528047) (w 0x1a5a01cc4d30ba5 0x76c09f403b84d6 0x7c116817a807f 0x1b84286853b06a2)) (q (w 0x186c27f818f038a 0x185c005404382e6 0x19d402b400b82e6 0x44265404d88ba) (w 0x146074801e809f 0x14e24e848b0025 0xee0a2803b0f15 0x18c202bc01103ed))) (q (q (w 0x4447c40598022 0x19e008881a80cb 0x20b2035c011062d 0x4444e406d8022) (w 0x1fe00888b080fb 0xbda040c0110ef5 0x444a240898022 0xbe008802e811b)) (q (w 0x2aea048c01112b1 0x442e640958022 0x27e00882cc8137 0x50a050c0110475) (w 0x4425140a58022 0x2ae00881a0814f 0x6fa056c01110dd 0x47c01f40118022)))) (q (q (q (w 0x22d400a403f882e 0x2be2f985f1021a 0x30e205ac0590615 0x38400a40b7848e) (w 0xcaa05cc1150222 0x31c05a40bb8afa 0xb6c02d40b58622 0xe7c64740bd898a)) (q (w 0x15ac0ba81530a36 0x432060c1e901f6 0x11d404640c3802a 0x1bc03a806a8193) (w 0xbb403482b280d7 0x3212034c96d0c32 0x224183406f82b2 0x740364075810a))) (q (q (w 0xbb4157830704d2 0x167402980a0803b 0x1dc016406d949a 0x18640bb818f056a) (w 0x11e072804680ef 0x216078892f0185 0x152046c49f0119 0xabc252818b0082)) (q (w 0x15fc176838318d2 0x15600787fc8083 0x209a050c00f0ff1 0x8dc3fd40cb8b52) (w 0xd42da87da819b 0x203c0068802806b 0x1fc400687ee819f 0x205c007880a81a3)))))))) (q (q (q (q (q (q (w 0x1f6a06ac0050ffa 0x202206dc7cd000e 0x1fd2070c835000e 0x3c3fd40e5801e) (w 0x3ae0a5880a81cf 0xa9a076c00f0f95 0x202a07aca3518ca 0xc60bb80b30062)) (q (w 0x2ce3ff8007102d 0x21da07bc0fd0fb1 0x1f9207cc7e50402 0x77a014c8df0052) (w 0x178207dc8971846 0x3ec30f864f018a 0x3ee06687f0818b 0x3f62ad83890b6d))) (q (q (w 0x119c0038035102d 0x1c400403581c2 0x8406640e19042 0x33612284670006) (w 0x17434186bf0051 0x2a2c23f40298b4a 0x19d400b405d9176 0x41e222821a802f)) (q (w 0x41a084c33f0fb1 0x13441240818102 0x2052040c1070102 0x2060408813013a) (w 0x119c083c45d0171 0xd5c07f801e8223 0x540638441034a 0x14344b685fd0b5a)))) (q (q (q (w 0x63c09c88d5055e 0x27ac094401f800e 0xd5c200831f080a 0x35c46880f91866) (w 0x25ec3ae40f98c2e 0x43203cc06100f2 0x1fc4191807901f2 0x203400f87cf0152)) (q (w 0x119c08880b3101e 0x114a03cc0810b62 0x6403f4081820e 0x5cc409815703de) (w 0x20403c821b101e 0x16c400588148033 0x86c40780070032 0x872005c0790102))) (q (q (w 0xc07d800b02ca 0x2143e640198016 0xa34077828e80f3 0x1d6c078808c80ff) (w 0x23622d80b88103 0x8844bf40a98642 0x40c17a80f5060e 0x20d400c826f0b16)) (q (w 0xf7438a81c881df 0xe145de86cb01ba 0x1cec5dd86e505f2 0x37c03f84ab1832) (w 0x1d9c0c6839103da 0xa3414789c50066 0x640fe83e104de 0x40c1218b0c8067))))) (q (q (q (q (w 0x5642c580ef0202 0x74441883e10066 0x9bc20d883501e2 0x148c00c80a90042) (w 0x9bc081807e8067 0x1dc0e887da80ff 0x484618804480ef 0x15c03286110fae)) (q (w 0x31c33b8bcb0156 0xc2c111823d025a 0x6426d8a19060e 0xcc07880770a46) (w 0x10c00f40458042 0x36c11c80311016 0x52200fc033008a 0x19dc0bb815713ea))) (q (q (w 0x6432284db016a 0xc6291801f0042 0x12b401881130fb1 0x7c29180190042) (w 0x202424f807a803f 0x7e04680f1003e 0x136c018c4610171 0x3400f85230032)) (q (w 0x6600f85230032 0x23c41108785044d 0x7e1378197043e 0x10ea019c019104d) (w 0x10e643807f0116 0x15c0fe82bb17c9 0x40409680c714fa 0x9bc2c583070616)))) (q (q (q (w 0xbd400f8c870086 0x56200fc835068a 0xc2c0978a7d17de 0xbd400f8043060e) (w 0x8420d8033106a 0x7c0b2821a803f 0x11c061401f8642 0x3dc41a820705ca)) (q (w 0x1e2019c021003e 0x1f8a00fc033003e 0x6c10d4033895a 0x6406580f70066) (w 0x31200dc085003e 0x1c427d80fd15c6 0x1694137816f0052 0x169462b80270afe))) (q (q (w 0x9bc0b7857f07c2 0x9c04e8806804f 0x200c00f841b08ce 0x6e00d88090032) (w 0x6e00d808501ed 0x32c07b803303a5 0x6c0c4868f0c86 0x624347401f8032)) (q (w 0x3ea013c0190036 0x9c065800301e6 0x7e00c801b003e 0x6c00f822b0061) (w 0x6c046800c8037 0x1284031803e803f 0x2d2403d80af002a 0x6c00c807101ae)))))) (q (q (q (q (w 0x204c2bf85a5102a 0x2e422e8815013a 0x10e4005826f02de 0x41c059400b8036) (w 0x6c21c801f0016 0x7c08387ce8017 0x2032005c01b0016 0x6940ad815d12a2)) (q (w 0x35c468819f005a 0x7e0ab861b021a 0xb3c28082990c01 0xa0420b81270182) (w 0x22400a810b0306 0x2740248a33003e 0x34005861b02ae 0x10e422d845d01a2))) (q (q (w 0x6400d80070172 0x540208812802b 0x6421c80cf01aa 0x117422d800d0016) (w 0x174005c01b0172 0x237440f400d8afe 0x2fba00ac00b104e 0xe6402384e506da)) (q (w 0x10b44a18479074a 0x133401c88150026 0x16c25284c509a6 0x5461a860905b6) (w 0xbc207800b104e 0x205405e8c34802b 0x6600580e7104e 0x6e61a82db0011)))) (q (q (q (w 0x7e00580150032 0x7c013c0e5101d 0x5600a8019067e 0x116c22e80e71029) (w 0x2c00d80e48033 0x7c00d880e803f 0x5422e845b0032 0x3c44a140158016)) (q (w 0x133406a83350c12 0x10e402d84c509a6 0x117422d80d48037 0x237416d80e10036) (w 0xeea00dc829186a 0x4c050849b065e 0xcfc26984cd1026 0x2074418805b0c06))) (q (q (w 0x30d446e800d05b6 0x24dc072400d8016 0x34413833f101e 0x2fc0b0400d802a) (w 0x5142ac84f90126 0x14b43ac88830c06 0x7f43f984a5087e 0x320c2bf80b704a2)) (w 0x1f9c21c80a1001e 0x30d416d819311ba 0x1f8016 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,52),(1,712789),(2,2089172),(3,2089175),(4,139104395911358),(5,434216),(6,8486475169631929032757),(7,968390474627457077),(8,626470203692648479061800173664),(9,14631420108),(10,1085493968462340149),(11,16175079637),(12,138553029484597),(13,628943061124268473357148004393),(14,1974455),(15,42041703719472006694696880529893417013),(16,16980287575),(17,283755916938297364),(18,2292159902540267715852856233107476),(19,8486511198434652635189),(21,3394588265863916740661),(23,16980517077),(26,8456503382),(27,626468994951359376455425761321),(29,571995401465880111005333569680),(30,630559478873759785),(32,968374533722349671),(33,3800421138535264215093),(37,319785813670150151),(38,16175079639),(39,127008694304983),(40,120960574341252),(41,14832804046),(42,9371914379921025933365),(44,1564844),(47,454914145603985449),(51,12483698833),(52,139103724863671),(53,116008275812489),(54,140203907522708),(55,508950742452092974),(56,261239018514399252),(57,16980517047),(58,100617126289549),(62,12752208017),(63,3210111804183201357847),(64,9335016388726956408848),(65,9445872431976057053225),(71,981903480318443653),(72,15503646865),(74,1040453574210543748),(77,120958158512268),(79,139104396026033),(80,8855405545856218964021),(81,9445872508951670333652),(82,122057670140046),(83,13758537862),(86,17181843639),(93,609136323132918104944250527752),(100,5152286702963940279094605088170120),(101,15436791910),(102,16980295776),(105,932341891499958408),(106,1008922873219956789),(111,378313914779222020),(113,139103523487844),(114,8486470664381356843061),(116,14765695123),(117,9335016340892294750249),(118,7933054814878177869877),(121,824228557710172247),(123,14362787894),(125,14227865684),(130,378315014492176388),(132,123709488021558),(140,137451504328858),(154,4649088457317393342510),(167,16980517069),(168,117661972430864),(178,1843413),(179,74357202556606456040595473),(180,1139543212379906260),(181,139103053660244),(184,132506252402901),(194,118760007983250),(214,131957033582633),(215,1099004210743418897),(233,139094664077367),(238,17531453724441157293981700),(254,508960087898234885),(262,118211393077393),(269,15034138720),(274,4169324478868675223593),(276,9445525655902247886889),(277,123709421158486),(280,16175128759),(292,990909025741750385),(298,17114259601),(315,34088551882759),(351,33539064520726),(356,3173222820734921252885),(383,131956496638158),(388,139104328851662),(404,1108011409998159889),(408,68917036291753589344641032),(415,16980386007),(449,14429905074),(461,1130524467044843668),(482,1108004270019068111),(483,117661972742198),(498,314455812589526081664652034054),(539,34088551882774),(549,15101239492),(553,15101247574),(565,1040450275608510599),(578,118761618284630),(595,73753330465089728425566225),(601,454896551404675113),(612,963850594338021462),(672,454893802491289620),(713,38386973832974126710956073),(714,25995041347460474903633926),(724,139103657705574),(732,14496727049),(740,391843407506776071),(801,16913187028),(835,224851335888900),(844,139652339761278),(882,47832917008403),(905,224307217989731),(969,123157584150624),(1083,30240126828564),(1084,135255031472338),(1128,123155302629472),(1134,463926290647785513),(1135,32989040255012),(1137,16980336855),(1139,34088551882790),(1142,454892702644117542),(1156,62128917102600),(1169,30240126844950),(1172,936845491127328910),(1179,16980304085),(1200,9335178533160573640852),(1214,62126970707985),(1226,122059683774609),(1244,382836208453361669),(1252,1135039057156775977),(1255,5152341178370925285346085134778534),(1260,1499302),(1276,69825498669118),(1285,571987392802971689),(1307,62129789739056),(1309,15302434957),(1311,441397847553171511),(1312,118761685901510),(1342,17248010352),(1374,120960037585041),(1376,792713258406576263),(1385,2097335),(1399,62128917299292),(1428,14765719685),(1437,454892702644117521),(1442,135254628827351),(1461,140754468831459),(1508,572019281593335895),(1540,14161526967),(1559,1745032),(1562,463904850171043881),(1588,824228558381310046),(1594,118757189099655),(1601,572019281996005414),(1631,69825297080375)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2506950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x265404b80930021 0x12940d781450eba 0x204c4068c830c06 0x30d446e82db003e) (w 0x116c22e800b0326 0x117401340118032 0x6b4006801108b6 0x10e400d800b002a)) (q (w 0x1f3a006c00b000e 0x3b2008c0ed009a 0x4243ec87cf126e 0xd44520400d801a) (w 0x23c0298050802b 0x185c5a283c50037 0x116c006840f08d6 0x1fcc2b98036803f))) (q (q (w 0x1bc03884b301ae 0x2ca404a84a5197e 0xf840058a0b02d6 0x54009814f0142) (w 0x185c0038055168a 0x7c00787fb001a 0x62c5b58542804f 0xd442cc88e70ade)) (q (w 0x2400982db00b2 0x284338814f11c6 0x2600f800d0c2e 0x42c053809b1581) (w 0x15cc3ac8037010e 0x238c009800b0652 0x9dc082402982d6 0x150403782dd057e)))) (q (q (q (w 0xb60058a0b0966 0x239c494818b139d 0xb6c1788059014a 0x1d64269820d0132) (w 0x1fcc27f83290052 0x1540068617005a 0x7f41f085b1004e 0x7c00787fb0012)) (q (w 0x20c2003c00b000e 0x2032004c815009a 0x3e19f881302d2 0x204c013c6710105) (w 0x34005833f001e 0x3ec0048007003e 0x13a004c01f000e 0x2054007c01505fe))) (q (q (w 0x16c4003800d0032 0x91c19840298012 0x1841d3875d006e 0x35c0878137157a) (w 0x2542528cbf00e2 0xd450583091652 0x16c421c800b003e 0x1c014833f0012)) (q (w 0x185c5a280150026 0x19c5604031801a 0x18ac043810b11a2 0x15cc320875d006e) (w 0xcfc00586030652 0xce2d883090026 0xf44be80870eb9 0x4c019880d0646))))) (q (q (q (q (w 0x34a009c33f0016 0x2640358059014a 0xc8c4064033932a 0xcc3ae81af12fa) (w 0x134c22b85e9082e 0x2c471801306a2 0x7c07d800d0c2e 0x1c014833f0012)) (q (w 0x5c400840078062 0x11ac00d4009800e 0x116c2078b45002a 0x1c006861701da) (w 0x1174004800e8023 0x3400380110f9e 0x2bbc252803a800f 0x6ac03484790122))) (q (q (w 0x2764050804101ca 0x116c06a801900e6 0x10e430d8c0910f2 0xbb41c18281030a) (w 0x59c3ae4009800e 0x1a423c809100be 0x1e4c07d8041101e 0x116c00c80d50012)) (q (w 0x30241408879030a 0x10e400582ed0706 0x1322003c0070c36 0x8424f875b01d2) (w 0x164c0054009800e 0x20240178806801b 0x3e003841b001a 0x2403382f10191)))) (q (q (q (w 0x129c09080810eb6 0x3c424f80e30266 0x181432284db005a 0x3c0fe83e10b62) (w 0x1c20d800d1012 0x1b441840098016 0x3e0788009106a 0x6e451f843d1211)) (q (w 0x1a1c43b85410e26 0x239c21b86e501be 0x172409a806f186a 0xf8411281fd04de) (w 0x184405d40118016 0x6e406584ff146e 0x10c491881f036e 0x4403f84b311be))) (q (q (w 0x106c005800f07c2 0x2441a80071012 0x3aa007c00701ee 0x2c004800f0042) (w 0x922004c00701ee 0xc6c4be876718ea 0x117c078844b0926 0x86c00b88310016)) (q (w 0x260048007019a 0x27c05182290195 0x1c321800b0ce2 0x3c01380e2801f) (w 0xf1c00587ef100e 0x3e00480070c86 0x1a6400780030019 0x2410d83c7000a)))))) (q (q (q (q (q (w 0x334321400f800e 0x1c004800f09b6 0x165423e8024801f 0x2c13b89f90056) (w 0x1fbc10d800f078e 0x1c00480051016 0x77402589088023 0x237c0af83e50b72)) (q (w 0x8c03780d701b2 0xf84230801105ba 0x26e410d800f04de 0x144058a0b0fde) (w 0x24003800b078e 0xb741f0806e8023 0x4425985410592 0x282c3f7821b001e))) (q (q (w 0x241e380051016 0x1ff2007c00b000e 0x86c0078003001a 0x1c00483c7000a) (w 0x1c004822b001b 0x136c0e98642801f 0xf1c006800f000e 0x1cc004c0070012)) (q (w 0x201c006c0071012 0x2c403a400f800e 0x6bc3ad8c2f026e 0x3c400586050012) (w 0x460038809093e 0x258409b8a3b0735 0x2024078849f0022 0x1c3f785b1000e)))) (q (q (q (w 0x1c229400f801e 0x201c0d7800a8023 0x1c4048603001a 0x118400384848027) (w 0x3c20d801302a2 0x62c4ec4013800e 0x24005824711da 0x18ac0908118802b)) (q (w 0x540a882ed00fa 0x34403801301c6 0x3c20d88090012 0x2b4a006c011000e) (w 0x8c4065400f8cee 0x20c40568a7d01e6 0x340108009000e 0x1d9a008c0070436))) (q (q (w 0x34010800b035e 0x95400740138c12 0x442d88013001f 0x4600680210012) (w 0x34010801d1061 0x2cec40f40138012 0x16c400589c90ece 0x4400985b1001e)) (q (w 0x59400680210012 0x2403987f88017 0x34001800b0ff6 0x2f2423c8068801f) (w 0x12b40078c690b52 0x2400287fd01f6 0x34001800b0ff6 0x1000e))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h14 h15 h28 h33 h36 h44 h52 h53 h58 h59 h60 h62 h64 h75 h76 h78 h79 h92 h94 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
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
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2506950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4125,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1081 21),Z2064,(R u121 Z2945 121)⟩,⟨(R u78 Z284 78),(R u121 Z1277 121),(R (R Z2354 u14 14) u62 62),Z3322⟩,⟨Z528,(R u79 Z1598 79),Z2537,Z3635⟩,⟨Z928,(R u101 Z1898 101),Z2812,Z4000⟩⟩,⟨⟨⟨Z35,Z4147,Z35,Z35⟩,(R u21 Z1142 21),Z2126,(R u57 Z3118 57)⟩,⟨(R Z349 u69 69),Z1341,(R u78 Z2375 78),Z3424⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1725 36),Z2593,Z3752⟩,⟨Z967,(R u101 Z1938 101),Z2849,Z4023⟩⟩,⟨⟨Z87,Z1189,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3209 u94 94)⟩,⟨(R u1 Z408 1),(R u21 Z1455 21),Z2413,Z3489⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u36 Z1771 36),Z2645,Z3825⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1987 101),Z2888,Z4045⟩⟩,⟨⟨Z141,Z1224,(R (R Z2270 u100 100) u124 124),Z3262⟩,⟨(R u78 (R u76 Z486 76) 78),(R (R Z1574 u15 15) u32 32),Z2444,Z3545⟩,⟨Z897,(R u36 Z1825 36),(R (R Z2774 u53 53) u62 62),Z3911⟩,⟨(R u21 Z1046 21),(R u36 Z2028 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4131 u62 62),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1103 85),(R u57 Z2076 57),(R u121 Z2980 121)⟩,⟨(R u78 Z290 78),Z1296,Z2361,Z3328⟩,⟨(R (R Z537 u12 12) u15 15),(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2560,Z3651⟩,⟨Z934,(R u37 Z1906 37),Z2816,Z4004⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4153,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1156 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨(R Z376 u136 136),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2385,Z3441⟩,⟨(R u78 Z654 78),Z1729,Z2613,Z3767⟩,⟨Z972,Z1958,Z2854,Z4027⟩⟩,⟨⟨(R u1 Z92 1),(R Z1203 u32 32),Z2201,Z3226⟩,⟨(R u1 Z420 1),(R u21 Z1462 21),(R u79 Z2418 79),Z3498⟩,⟨(R (R (R (R Z800 u12 12) u14 14) u15 15) u32 32),(R u36 Z1775 36),Z2680,Z3868⟩,⟨Z1021,(R u101 Z1997 101),Z2906,Z4052⟩⟩,⟨⟨(R u36 Z157 36),(R u96 Z1228 96),(R u37 Z2284 37),(R u96 Z3294 96)⟩,⟨(R u78 Z492 78),(R u96 Z1583 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3550⟩,⟨Z903,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2791,Z3917⟩,⟨(R u85 Z1060 85),Z2045,(R u121 Z2933 121),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),(R u121 Z2096 121),(R u121 Z3036 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2367,Z3380⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92),(R u96 (R (R (R Z1658 u80 80) u92 92) u94 94) 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3666⟩,⟨Z944,(R u37 Z1911 37),(R Z2829 u53 53),Z4010⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4163 u62 62),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1167 85),Z2166,Z3155⟩,⟨Z391,(R Z1389 u92 92),Z2394,Z3449⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z1756,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3810⟩,⟨Z983,(R u37 Z1969 37),Z2859,Z4033⟩⟩,⟨⟨(R u1 Z104 1),Z1215,(R Z2219 u75 75),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z441 65),(R u85 Z1490 85),Z2425,Z3505⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,(R u101 (R u85 Z2736 85) 101),Z3900⟩,⟨Z1034,Z2009,Z2910,Z4057⟩⟩,⟨⟨Z173,(R u57 Z1242 57),(R u101 Z2304 101),(R u96 Z3305 96)⟩,⟨(R u78 (R u76 Z498 76) 78),(R u96 (R u79 Z1587 79) 96),(R Z2484 u80 80),Z3601⟩,⟨Z920,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2795,Z3984⟩,⟨(R u85 Z1065 85),Z2052,(R u121 Z2937 121),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4141,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1131 21),(R u121 Z2109 121),(R u121 Z3040 121)⟩,⟨(R u79 Z335 79),(R (R Z1337 u92 92) u94 94),(R u78 Z2371 78),Z3412⟩,⟨Z618,(R u101 (R u65 Z1704 65) 101),Z2589,Z3742⟩,⟨Z956,(R u101 Z1933 101),Z2838,Z4016⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1171 85),Z2170,Z3205⟩,⟨(R Z403 u80 80),(R Z1393 u75 75),(R Z2408 u15 15),Z3472⟩,⟨(R u79 Z764 79),(R Z1761 u100 100),Z2641,Z3820⟩,⟨Z992,(R u37 Z1974 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4040⟩⟩,⟨⟨(R u65 Z126 65),Z1220,Z2250,Z3258⟩,⟨Z469,(R (R (R Z1526 u14 14) u32 32) u62 62),Z2429,Z3521⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1813 u100 100),Z2753,Z3907⟩,⟨(R Z1040 u92 92),(R u36 Z2022 36),(R u57 Z2925 57),(R Z4063 u62 62)⟩⟩,⟨⟨(R u76 Z184 76),(R u121 Z1265 121),Z2329,Z3317⟩,⟨(R u78 Z502 78),Z1592,Z2488,Z3610⟩,⟨Z924,(R u101 Z1892 101),Z2799,Z3992⟩,⟨Z1076,(R Z2059 u100 100),(R u121 Z2941 121),Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4126,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1083 21),(R u57 Z2067 57),(R u121 Z2977 121)⟩,⟨Z285,(R u121 Z1280 121),Z2356,Z3323⟩,⟨Z532,(R u79 Z1599 79),Z2541,Z3644⟩,⟨Z929,(R u101 Z1901 101),Z2813,Z4001⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4149,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1143 21),Z2135,(R u57 Z3124 57)⟩,⟨Z353,Z1355,Z2376,Z3425⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1726 36),Z2594,Z3756⟩,⟨Z969,(R u101 Z1939 101),Z2850,Z4024⟩⟩,⟨⟨Z88,Z1195,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3210 u94 94)⟩,⟨(R u1 Z414 1),(R u21 Z1456 21),Z2414,Z3491⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1772 36),Z2646,Z3854⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1988 101),Z2889,Z4046⟩⟩,⟨⟨(R u36 Z148 36),(R u96 Z1225 96),Z2276,Z3263⟩,⟨(R u76 Z488 76),(R (R Z1577 u15 15) u32 32),Z2450,Z3546⟩,⟨Z898,(R u36 Z1831 36),(R (R Z2777 u53 53) u62 62),Z3913⟩,⟨(R u21 Z1050 21),(R u36 Z2029 36),(R u121 Z2930 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4132,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1105 85),(R u57 Z2080 57),(R u121 Z2981 121)⟩,⟨(R u78 Z291 78),Z1305,(R u78 Z2362 78),Z3351⟩,⟨(R u76 Z606 76),(R u96 (R (R (R Z1655 u80 80) u92 92) u94 94) 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3661⟩,⟨Z936,(R u37 Z1907 37),Z2823,Z4006⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4155,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1157 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨(R Z377 u136 136),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2387,Z3443⟩,⟨(R u78 Z702 78),Z1732,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3769⟩,⟨Z980,(R u37 Z1959 37),Z2855,Z4029⟩⟩,⟨⟨(R u1 Z101 1),(R Z1206 u32 32),Z2202,Z3227⟩,⟨(R u1 Z421 1),(R Z1470 u157 157),Z2420,Z3500⟩,⟨Z830,Z1782,Z2686,Z3871⟩,⟨Z1022,(R u101 Z1998 101),Z2907,Z4054⟩⟩,⟨⟨(R u36 Z160 36),Z1231,(R u37 Z2287 37),(R u96 Z3299 96)⟩,⟨Z495,(R u96 Z1584 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3551⟩,⟨Z904,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2792,Z3981⟩,⟨(R u85 Z1061 85),Z2046,(R u121 Z2934 121),(R Z4100 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4137,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1112 85),(R u121 Z2100 121),(R u121 Z3037 121)⟩,⟨(R u79 Z331 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2368 78),Z3384⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),(R u101 (R u65 Z1692 65) 101),Z2580,Z3668⟩,⟨Z945,(R u37 Z1913 37),(R Z2830 u53 53),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4164,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1168 85),Z2167,Z3187⟩,⟨Z398,(R (R Z1390 u75 75) u92 92),Z2399,Z3469⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z1757,Z2629,Z3813⟩,⟨Z985,(R u37 Z1970 37),Z2862,Z4034⟩⟩,⟨⟨(R u65 Z115 65),(R u96 Z1216 96),(R Z2220 u75 75),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z449 65),(R Z1496 u94 94),(R u79 Z2426 79),Z3506⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,(R u101 (R u85 Z2742 85) 101),Z3901⟩,⟨(R Z1036 u92 92),Z2011,Z2911,Z4058⟩⟩,⟨⟨(R u76 Z175 76),(R u57 Z1245 57),(R u101 Z2311 101),(R u96 Z3306 96)⟩,⟨(R u76 Z499 76),(R u96 Z1588 96),(R Z2485 u80 80),Z3603⟩,⟨Z921,(R u101 Z1889 101),Z2796,Z3985⟩,⟨(R u85 Z1068 85),Z2053,(R u121 Z2938 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4143,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1133 21),Z2117,(R u121 Z3041 121)⟩,⟨Z336,(R Z1338 u92 92),Z2372,Z3415⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1712,Z2590,Z3745⟩,⟨Z957,(R u101 Z1934 101),Z2839,Z4017⟩⟩,⟨⟨(R u65 Z69 65),Z1180,Z2183,(R Z3206 u94 94)⟩,⟨(R Z404 u80 80),Z1447,Z2409,Z3473⟩,⟨(R u79 Z766 79),(R Z1762 u100 100),Z2642,Z3821⟩,⟨Z995,(R Z1983 u167 167),(R (R Z2882 u52 52) u184 184),Z4041⟩⟩,⟨⟨(R u65 Z127 65),Z1221,(R u76 Z2253 76),Z3259⟩,⟨Z479,Z1553,Z2435,Z3522⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1814 u100 100),Z2765,Z3908⟩,⟨(R Z1041 u92 92),(R u36 Z2023 36),(R u57 Z2926 57),Z4064⟩⟩,⟨⟨(R Z190 u100 100),(R u121 Z1268 121),Z2330,Z3318⟩,⟨(R u78 Z503 78),(R u79 Z1595 79),(R u57 Z2490 57),Z3612⟩,⟨Z925,(R u101 Z1894 101),Z2802,Z3995⟩,⟨(R u21 Z1077 21),(R Z2060 u100 100),(R u121 Z2942 121),(R Z4122 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4128,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1085 21),(R u57 Z2070 57),(R u121 Z2978 121)⟩,⟨(R u78 Z287 78),Z1282,Z2358,Z3325⟩,⟨(R (R Z533 u12 12) u15 15),(R u96 Z1641 96),Z2548,Z3645⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),Z2814,Z4002⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4150,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3129 u53 53) u62 62)⟩,⟨Z370,Z1358,Z2382,Z3427⟩,⟨(R u78 Z650 78),(R u36 Z1727 36),Z2607,Z3757⟩,⟨Z970,(R u101 Z1940 101),Z2851,Z4025⟩⟩,⟨⟨(R u1 Z90 1),Z1198,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3211⟩,⟨(R u1 Z415 1),(R u21 Z1458 21),(R u79 Z2415 79),Z3495⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u36 Z1773 36),Z2674,Z3865⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1995 101),Z2890,(R Z4048 u62 62)⟩⟩,⟨⟨(R u36 Z151 36),(R u96 Z1226 96),(R u37 Z2278 37),Z3292⟩,⟨(R u76 Z489 76),(R u96 Z1580 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3547⟩,⟨Z899,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R Z2778 u53 53) u62 62),Z3914⟩,⟨(R u21 Z1053 21),(R u36 Z2030 36),(R u121 Z2931 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4133,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1106 85),(R Z2086 u33 33),(R u121 Z2982 121)⟩,⟨(R u78 Z293 78),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3352⟩,⟨(R (R (R u76 (R Z612 u75 75) 76) u80 80) u92 92),(R u96 (R (R Z1656 u80 80) u94 94) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3663⟩,⟨Z941,(R u37 Z1908 37),Z2824,Z4008⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4159 u62 62),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1159 85),Z2164,(R u121 Z3143 121)⟩,⟨Z380,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2388,Z3445⟩,⟨(R u78 Z704 78),(R Z1737 u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3773⟩,⟨Z981,(R u37 Z1960 37),Z2856,Z4030⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1213 96),Z2217,Z3231⟩,⟨(R Z429 u137 137),(R u85 Z1487 85),(R u79 Z2421 79),Z3501⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,(R (R Z2698 u100 100) u124 124),Z3872⟩,⟨Z1025,(R u101 Z1999 101),Z2908,Z4055⟩⟩,⟨⟨(R Z162 u12 12),Z1235,(R u37 Z2290 37),(R u96 Z3300 96)⟩,⟨(R u78 (R u76 Z496 76) 78),(R u96 (R u79 Z1585 79) 96),Z2472,Z3598⟩,⟨Z906,(R u37 Z1873 37),Z2793,Z3982⟩,⟨(R u85 Z1062 85),Z2047,(R u121 Z2935 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4139 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1128 u94 94),(R u121 Z2102 121),(R u121 Z3038 121)⟩,⟨Z333,(R (R Z1335 u92 92) u94 94),Z2369,Z3385⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92),(R u101 (R u65 Z1698 65) 101),Z2586,Z3670⟩,⟨Z946,(R u37 Z1914 37),(R Z2832 u53 53),(R Z4014 u62 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4167 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1169 85),Z2168,Z3196⟩,⟨(R Z400 u80 80),(R (R Z1391 u75 75) u92 92),(R Z2404 u15 15),Z3470⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z1758,Z2630,Z3816⟩,⟨Z989,(R u37 Z1971 37),Z2875,Z4037⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1217 96),(R Z2221 u75 75),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z455 u75 75),(R (R (R Z1523 u14 14) u32 32) u62 62),(R u79 Z2427 79),Z3517⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,(R u101 (R u85 Z2745 85) 101),Z3902⟩,⟨(R Z1037 u92 92),(R u36 Z2016 36),(R u57 Z2923 57),Z4060⟩⟩,⟨⟨(R u76 Z178 76),(R u57 Z1248 57),(R u101 Z2317 101),(R u96 Z3310 96)⟩,⟨(R u76 Z500 76),(R u96 (R u79 Z1589 79) 96),(R Z2486 u80 80),Z3604⟩,⟨Z922,(R u101 Z1890 101),Z2797,Z3986⟩,⟨(R u85 Z1069 85),Z2057,(R u121 Z2939 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4144,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1140 21),Z2122,Z3105⟩,⟨(R u79 Z344 79),(R Z1339 u94 94),(R u78 Z2373 78),Z3420⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1723 36),Z2591,Z3746⟩,⟨Z959,(R u101 Z1936 101),Z2840,Z4018⟩⟩,⟨⟨(R u65 Z70 65),Z1182,Z2185,(R Z3207 u94 94)⟩,⟨(R Z405 u80 80),(R u21 Z1449 21),Z2411,Z3475⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),Z1765,Z2643,Z3823⟩,⟨Z1001,(R u101 Z1985 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4042⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1222 96),(R u76 Z2256 76),Z3260⟩,⟨(R (R Z480 u12 12) u14 14),Z1566,Z2437,Z3524⟩,⟨Z883,(R u36 Z1819 36),Z2766,Z3909⟩,⟨(R u21 Z1044 21),Z2025,(R u57 Z2927 57),Z4082⟩⟩,⟨⟨Z247,(R u121 Z1271 121),Z2340,Z3319⟩,⟨(R u78 Z504 78),(R u79 Z1596 79),(R (R Z2511 u33 33) u53 53),Z3613⟩,⟨Z926,(R u101 Z1895 101),Z2806,Z3996⟩,⟨(R u21 Z1078 21),(R Z2062 u100 100),(R u121 Z2943 121),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4129,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1102 u150 150),(R u57 Z2074 57),(R u121 Z2979 121)⟩,⟨(R u78 Z288 78),Z1288,(R u78 Z2359 78),Z3327⟩,⟨(R (R Z534 u12 12) u15 15),(R u96 (R (R (R Z1653 u80 80) u92 92) u94 94) 96),Z2551,Z3649⟩,⟨Z932,Z1905,Z2815,Z4003⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4152 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1154 u151 151),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨(R Z375 u136 136),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2383,Z3430⟩,⟨(R u78 Z651 78),(R u36 Z1728 36),Z2610,Z3765⟩,⟨Z971,(R u101 Z1941 101),Z2852,Z4026⟩⟩,⟨⟨(R u1 Z91 1),Z1201,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3225⟩,⟨(R u1 Z417 1),(R u21 Z1461 21),(R u79 Z2417 79),Z3496⟩,⟨(R (R (R (R Z798 u12 12) u14 14) u15 15) u32 32),(R u36 Z1774 36),Z2677,Z3866⟩,⟨Z1016,(R u101 Z1996 101),Z2902,Z4049⟩⟩,⟨⟨(R u36 Z154 36),Z1227,(R u37 Z2281 37),Z3293⟩,⟨(R u78 Z491 78),(R u96 (R u79 Z1582 79) 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3548⟩,⟨Z901,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2790,(R Z3916 u62 62)⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2031,(R u121 Z2932 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4134,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R u121 Z2093 121),(R Z2998 u124 124)⟩,⟨(R Z296 u69 69),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2366,Z3378⟩,⟨(R (R u76 (R Z613 u75 75) 76) u80 80),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3665⟩,⟨Z943,(R u37 Z1910 37),Z2826,Z4009⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4161,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1166 85),Z2165,(R u121 Z3144 121)⟩,⟨Z385,(R (R Z1388 u75 75) u92 92),Z2390,Z3446⟩,⟨(R u78 Z706 78),Z1755,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3774⟩,⟨Z982,(R u37 Z1961 37),Z2858,(R Z4032 u62 62)⟩⟩,⟨⟨(R u1 Z103 1),Z1214,(R Z2218 u75 75),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z440 65),(R u85 Z1488 85),(R u79 Z2424 79),Z3503⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1791 u33 33),(R (R Z2699 u100 100) u124 124),Z3899⟩,⟨Z1028,(R u101 Z2000 101),Z2909,Z4056⟩⟩,⟨⟨(R u76 Z172 76),(R u57 Z1239 57),(R Z2299 u173 173),Z3304⟩,⟨(R u78 (R u76 Z497 76) 78),(R u96 Z1586 96),(R Z2483 u80 80),Z3599⟩,⟨Z908,(R u37 Z1879 37),Z2794,Z3983⟩,⟨(R u85 Z1064 85),Z2051,(R u121 Z2936 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4140,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1130 21),(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨(R u79 Z334 79),(R (R Z1336 u92 92) u94 94),(R u78 Z2370 78),Z3388⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R u101 (R u65 Z1703 65) 101),Z2588,Z3703⟩,⟨Z954,(R u101 Z1932 101),Z2837,Z4015⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1170 85),Z2169,Z3198⟩,⟨(R Z401 u80 80),(R (R Z1392 u75 75) u92 92),(R Z2406 u15 15),Z3471⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R Z1760 u100 100),Z2639,Z3817⟩,⟨Z990,(R u37 Z1972 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4039⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1219 96),(R Z2222 u75 75),Z3241⟩,⟨Z459,(R (R (R Z1524 u14 14) u32 32) u62 62),(R u79 Z2428 79),Z3519⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,(R u101 (R u85 Z2746 85) 101),Z3905⟩,⟨(R Z1039 u92 92),(R u36 Z2017 36),(R u57 Z2924 57),Z4061⟩⟩,⟨⟨(R u76 Z181 76),(R u57 Z1251 57),Z2325,(R Z3311 u124 124)⟩,⟨(R u76 Z501 76),(R u79 Z1591 79),(R Z2487 u80 80),Z3606⟩,⟨Z923,(R u101 Z1891 101),Z2798,Z3990⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2058 u100 100),(R u121 Z2940 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4146 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1141 21),Z2124,(R u57 Z3117 57)⟩,⟨(R u79 Z346 79),(R (R Z1340 u92 92) u94 94),(R u78 Z2374 78),Z3422⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1724 36),Z2592,Z3749⟩,⟨Z962,(R u101 Z1937 101),Z2841,Z4021⟩⟩,⟨⟨(R u65 Z71 65),Z1188,Z2188,(R Z3208 u94 94)⟩,⟨Z406,(R u21 Z1452 21),(R u79 Z2412 79),Z3488⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u36 Z1770 36),Z2644,Z3824⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1986 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4043⟩⟩,⟨⟨(R Z139 u75 75),(R u96 Z1223 96),(R u76 Z2262 76),Z3261⟩,⟨(R (R Z481 u12 12) u14 14),Z1571,Z2439,Z3525⟩,⟨Z894,(R u36 Z1822 36),Z2769,Z3910⟩,⟨(R u21 Z1045 21),Z2027,(R u57 Z2928 57),Z4084⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u121 Z1274 121),(R (R Z2353 u14 14) u62 62),Z3321⟩,⟨Z505,Z1597,(R u121 Z2516 121),Z3632⟩,⟨Z927,(R u101 Z1896 101),Z2811,Z3998⟩,⟨(R u21 Z1080 21),(R Z2063 u100 100),(R u121 Z2944 121),Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
