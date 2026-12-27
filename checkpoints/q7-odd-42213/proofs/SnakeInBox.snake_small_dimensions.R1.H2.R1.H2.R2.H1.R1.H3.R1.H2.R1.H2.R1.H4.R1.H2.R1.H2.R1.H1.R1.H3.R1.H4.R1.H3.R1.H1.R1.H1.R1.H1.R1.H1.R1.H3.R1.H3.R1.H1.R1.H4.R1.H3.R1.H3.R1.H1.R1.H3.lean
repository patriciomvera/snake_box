import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s2752600 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094074925) (lf 136355080077480) (lf 14228676692)) (node (lf 1532059) (lf 5436399625) (lf 136904768684216) (lf 1532059)) (node (lf 26391030841380) (lf 123159329751244) (lf 3227941) (lf 26391030841380)) (node (lf 7583703087) (lf 16980386013) (lf 116557896908816) (lf 7583703087))) (node (node (lf 13221568645) (lf 1432179320012849198) (lf 68726792429645) (lf 14227783764)) (node (lf 319523) (lf 1925327) (lf 68727664902204) (lf 319523)) (node (lf 385069) (lf 46734747664404) (lf 3309875) (lf 385069)) (node (lf 3691421747) (lf 53332622934048) (lf 1335382) (lf 3691421747))) (node (node (lf 11342585993) (lf 1614019) (lf 16040911055) (lf 16912449622)) (node (lf 88255274378863047984037892) (lf 15906611405) (lf 17181819070) (lf 88255274378863047984037892)) (node (lf 4094009381) (lf 16711950553) (lf 3244381) (lf 4094009381)) (node (lf 101716973740197) (lf 59380406698052) (lf 125355600674856) (lf 101716973740197))) (node (node (lf 936828446616682632) (lf 125908377182341) (lf 679987) (lf 15435956326)) (node (lf 25841275035655) (lf 1071971074416623758) (lf 3211529) (lf 25841275035655)) (node (lf 4228243495) (lf 68725987057741) (lf 3342701) (lf 4228243495)) (node (lf 136351858458792) (lf 60480052314150) (lf 15772057652) (lf 136351858458792)))) (node (node (node (lf 1335429) (lf 11658900734477227950124) (lf 876643) (lf 15033983072)) (node (lf 14832607373) (lf 5369282568) (lf 8389615675) (lf 14832607373)) (node (lf 101716168335525) (lf 1728595) (lf 3211559) (lf 101716168335525)) (node (lf 3288702993) (lf 16980353229) (lf 126453501706256) (lf 3288702993))) (node (node (lf 882795696314450053) (lf 4228358177) (lf 110016824868412175078228012) (lf 14227955796)) (node (lf 1368227) (lf 5436448837) (lf 141304224653501) (lf 1368227)) (node (lf 1417379) (lf 120960776315090) (lf 3350935) (lf 1417379)) (node (lf 3691405331) (lf 123709823844560) (lf 1335403) (lf 3691405331))) (node (node (lf 11611021453) (lf 1613893) (lf 62129856946257) (lf 15772418144)) (node (lf 125905692598437) (lf 5436465223) (lf 17249018081) (lf 125905692598437)) (node (lf 12685025453) (lf 8255152219) (lf 3244383) (lf 12685025453)) (node (lf 101167217918116) (lf 130307766132933) (lf 11275206696) (lf 101167217918116))) (node (node (lf 5570207763) (lf 5839118407) (lf 2056371) (lf 1925232)) (node (lf 56627600613383) (lf 62128917192783) (lf 3195157) (lf 56627600613383)) (node (lf 12819243183) (lf 12839492372788973043788) (lf 3309935) (lf 12819243183)) (node (lf 4228341811) (lf 1071984270166999238) (lf 1597494) (lf 4228341811)))) (node (node (node (lf 1409359877) (lf 12685058221) (lf 1925347) (lf 1597547)) (node (lf 14765490316) (lf 745551) (lf 16980598971) (lf 14765490316)) (node (lf 128105521160357) (lf 6107619411) (lf 3326247) (lf 128105521160357)) (node (lf 7583703081) (lf 1576312652513886286) (lf 138548129792016) (lf 7583703081))) (node (node (lf 1122313) (lf 4161241120) (lf 139104127393965) (lf 138552693194836)) (node (lf 29140078370853) (lf 7315497029) (lf 1153060609606779068) (lf 29140078370853)) (node (lf 1532079) (lf 52232641470535) (lf 3211591) (lf 1532079)) (node (lf 1482805) (lf 1153045214430691536) (lf 16912769148) (lf 1482805))) (node (node (lf 13758734477) (lf 5704818693) (lf 62129789829168) (lf 126459138850916)) (node (lf 99517413499013) (lf 7449731143) (lf 3187075) (lf 99517413499013)) (node (lf 15906218149) (lf 14698569883) (lf 3342687) (lf 15906218149)) (node (lf 34088551858214) (lf 1044961022799544484) (lf 12080144436) (lf 34088551858214))) (node (node (lf 1243022085866012676) (lf 5839052807) (lf 137454121795762) (lf 16913358972)) (node (lf 88859811084653856798556166) (lf 62128917192781) (lf 3326229) (lf 88859811084653856798556166)) (node (lf 11745419407) (lf 139103053766869) (lf 3219847) (lf 11745419407)) (node (lf 12685107355) (lf 1071983720075411622) (lf 15301640246) (lf 12685107355)))) (node (node (node (lf 4630683653) (lf 1135011022429913260) (lf 62129722662989) (lf 16643981379)) (node (lf 12751945870) (lf 1794253) (lf 68727732019261) (lf 12751945870)) (node (lf 8560118009301034123428) (lf 1744981) (lf 3260715) (lf 8560118009301034123428)) (node (lf 97318390276241) (lf 53332690051105) (lf 1335350) (lf 97318390276241))) (node (node (lf 9740061023700435124228) (lf 565315) (lf 62129856897103) (lf 876630)) (node (lf 55528088969221) (lf 15906513101) (lf 17248936127) (lf 55528088969221)) (node (lf 1417261) (lf 6308945990) (lf 3260747) (lf 1417261)) (node (lf 32988906012708) (lf 15504023779) (lf 13087604776) (lf 32988906012708))) (node (node (lf 13892968591) (lf 97926681115943859833552900) (lf 1007699) (lf 136354743648356)) (node (lf 6641602578041397330052) (lf 14027448463) (lf 3293443) (lf 6641602578041397330052)) (node (lf 1433647) (lf 68725987057755) (lf 3342691) (lf 1433647)) (node (lf 12416622761) (lf 56631493189671) (lf 123157382692916) (lf 12416622761))) (node (node (lf 1777849) (lf 13826056386) (lf 141303956054201) (lf 1777849)) (node (lf 126455515504802) (lf 7583965201) (lf 3244321) (lf 126455515504802)) (node (lf 8781505959783715618958) (lf 139103322218709) (lf 92368640737296) (lf 8781505959783715618958)) (node (lf 1548349) (lf 136904835899561) (lf 917558) (lf 1548349))))) (node (node (node (node (lf 155653) (lf 8389107765) (lf 1925227) (lf 704579)) (node (lf 1794203) (lf 5436383241) (lf 1153058409375531192) (lf 1794203)) (node (lf 22542538801160) (lf 114912791199888) (lf 3260709) (lf 22542538801160)) (node (lf 62125695688721) (lf 139103053717709) (lf 9664380944) (lf 62125695688721))) (node (node (lf 11074117765) (lf 1564859) (lf 68726792429613) (lf 123159530176596)) (node (lf 417827) (lf 1794243) (lf 68727664771132) (lf 417827)) (node (lf 483373) (lf 50583239688212) (lf 3326269) (lf 483373)) (node (lf 3959857203) (lf 53332622835744) (lf 15033720928) (lf 3959857203))) (node (node (lf 9731940485) (lf 1630403) (lf 16040911023) (lf 125359358771296)) (node (lf 88255274414894044026257412) (lf 15906480269) (lf 16779165886) (lf 88255274414894044026257412)) (node (lf 7315234853) (lf 136354476007636) (lf 3277149) (lf 7315234853)) (node (lf 103916265447589) (lf 59380406698020) (lf 126455112319016) (lf 103916265447589))) (node (node (lf 936845489248256136) (lf 954875284410613892) (lf 67076786634802) (lf 136354877866086)) (node (lf 56628003282983) (lf 1712209) (lf 3227913) (lf 56628003282983)) (node (lf 7449468967) (lf 68725718556749) (lf 3211631) (lf 7449468967)) (node (lf 4228358203) (lf 128108608413863) (lf 12080513076) (lf 4228358203)))) (node (node (node (lf 1597573) (lf 12685107381) (lf 1007723) (lf 15302418532)) (node (lf 12617728140) (lf 5369266184) (lf 13946297033705294348346) (lf 12617728140)) (node (lf 101716705222823) (lf 5839167571) (lf 3227943) (lf 101716705222823)) (node (lf 7583703085) (lf 9298167940976811344076) (lf 15771762704) (lf 7583703085))) (node (node (lf 2617319431) (lf 4228259873) (lf 139104127590605) (lf 15772319828)) (node (lf 1466531) (lf 6241787981) (lf 141304224522429) (lf 1466531)) (node (lf 1532077) (lf 118761551708356) (lf 3178821) (lf 1532077)) (node (lf 92484965266054652776169490) (lf 140752589652184) (lf 1925283) (lf 92484965266054652776169490))) (node (node (lf 13758505101) (lf 5704884293) (lf 62129856716849) (lf 15033303136)) (node (lf 99517145063557) (lf 6376005711) (lf 141304224751841) (lf 99517145063557)) (node (lf 15906250925) (lf 6376087635) (lf 3277151) (lf 15906250925)) (node (lf 103366241173668) (lf 130307497435301) (lf 136350717116456) (lf 103366241173668))) (node (node (lf 369322658980069395) (lf 6912860231) (lf 1859795) (lf 16643981419)) (node (lf 56628540203047) (lf 53331750412305) (lf 3227925) (lf 56628540203047)) (node (lf 11879702671) (lf 123709890978005) (lf 3342703) (lf 11879702671)) (node (lf 4228341787) (lf 1071984270166999206) (lf 14227767350) (lf 4228341787)))) (node (node (node (lf 2483101701) (lf 139100905971885) (lf 2056427) (lf 1925315)) (node (lf 1269903) (lf 12175328519692063703106) (lf 2056411) (lf 1269903)) (node (lf 128105521225897) (lf 5839151123) (lf 3162411) (lf 128105521225897)) (node (lf 62125695639569) (lf 1576312102422495310) (lf 11275624488) (lf 62125695639569))) (node (node (lf 2751537159) (lf 4161142816) (lf 1067481769849749676) (lf 15033172054)) (node (lf 55528357437477) (lf 7315628109) (lf 1139548160517701820) (lf 55528357437477)) (node (lf 1925295) (lf 51682885648454) (lf 3162443) (lf 1925295)) (node (lf 33538661834773) (lf 1859683) (lf 98967321215016) (lf 33538661834773))) (node (node (lf 918828891648401540) (lf 6778560517) (lf 62129789599792) (lf 15301697636)) (node (lf 125906229502117) (lf 7449862223) (lf 3195139) (lf 125906229502117)) (node (lf 15906349229) (lf 1126020867820241050) (lf 3162467) (lf 15906349229)) (node (lf 4161200178) (lf 1062975421309026468) (lf 13087703092) (lf 4161200178))) (node (node (lf 1243039678052057092) (lf 56630687948871) (lf 2039929) (lf 16643981424)) (node (lf 88859811120685952352403462) (lf 53331750395921) (lf 3326235) (lf 88859811120685952352403462)) (node (lf 16040452263) (lf 14832853205) (lf 3309947) (lf 16040452263)) (node (lf 16845873339) (lf 136904835916005) (lf 15435874358) (lf 16845873339)))) (node (node (node (lf 4630814725) (lf 1564735) (lf 62129722662957) (lf 16644595832)) (node (lf 6509830161) (lf 1925325) (lf 68727731888189) (lf 6509830161)) (node (lf 8560118005452542083208) (lf 51132995510293) (lf 3309867) (lf 8560118005452542083208)) (node (lf 97318457409704) (lf 53332689952801) (lf 1335363) (lf 97318457409704))) (node (node (lf 9731907717) (lf 581699) (lf 62129856897071) (lf 1925206)) (node (lf 55528894341157) (lf 14832738501) (lf 17181917422) (lf 55528894341157)) (node (lf 3288703013) (lf 136904298930389) (lf 3293515) (lf 3288703013)) (node (lf 32988906012692) (lf 1876069) (lf 116559507521576) (lf 32988906012692))) (node (node (lf 113261375783055) (lf 125908377247941) (lf 1007667) (lf 138553766936676)) (node (lf 8412490009117514285188) (lf 16040714439) (lf 3326211) (lf 8412490009117514285188)) (node (lf 3288719399) (lf 68725718605909) (lf 3178861) (lf 3288719399)) (node (lf 136901614280873) (lf 60480052543558) (lf 125356405981236) (lf 136901614280873))) (node (node (lf 14564139145) (lf 15436669122) (lf 140754200363224) (lf 14564139145)) (node (lf 1384489) (lf 62128917192721) (lf 3293473) (lf 1384489)) (node (lf 1450033) (lf 15101305045) (lf 98965710602256) (lf 1450033)) (node (lf 4094124085) (lf 136355080093924) (lf 16643981366) (lf 4094124085))))) (node (node (node (node (lf 155655) (lf 8389107757) (lf 893035) (lf 1597526)) (node (lf 12684845197) (lf 5369282628) (lf 2056315) (lf 12684845197)) (node (lf 26391030841352) (lf 123159329751184) (lf 3309861) (lf 26391030841352)) (node (lf 3288703017) (lf 14832804045) (lf 123154966773776) (lf 3288703017))) (node (node (lf 13221601413) (lf 1564847) (lf 110016382146554406048989228) (lf 125358553464916)) (node (lf 811043) (lf 1053962173398220994) (lf 68726725247036) (lf 811043)) (node (lf 10994736881380318609442) (lf 121510599237829) (lf 3277119) (lf 10994736881380318609442)) (node (lf 3557187603) (lf 53332488618016) (lf 15302156388) (lf 3557187603))) (node (node (lf 95117487743109) (lf 1728707) (lf 16040714415) (lf 126458870415456)) (node (lf 99517413531813) (lf 8707854109071898083468) (lf 17249050873) (lf 99517413531813)) (node (lf 7315365933) (lf 6376104027) (lf 3342685) (lf 7315365933)) (node (lf 846777897163571364) (lf 55531914428452) (lf 11275165736) (lf 846777897163571364))) (node (node (lf 936845489248239752) (lf 1026932878448541828) (lf 2056419) (lf 138553901154406)) (node (lf 30239321546759) (lf 6510223439) (lf 3293449) (lf 30239321546759)) (node (lf 7449600047) (lf 12839366271999406669900) (lf 3244399) (lf 7449600047)) (node (lf 4094124083) (lf 127008828350631) (lf 136351522422836) (lf 4094124083)))) (node (node (node (lf 13020446852) (lf 139100906021045) (lf 1941739) (lf 15436636262)) (node (lf 14765211788) (lf 647245) (lf 2072827) (lf 14765211788)) (node (lf 128104984289447) (lf 6107603027) (lf 3260711) (lf 128104984289447)) (node (lf 62125695672337) (lf 53332690034775) (lf 9664593936) (lf 62125695672337))) (node (node (lf 4764803079) (lf 4094042145) (lf 139104127590573) (lf 14227996756)) (node (lf 1859747) (lf 7315529805) (lf 1153060609606910172) (lf 1859747)) (node (lf 1925293) (lf 120960574963908) (lf 3227973) (lf 1925293)) (node (lf 12550840499) (lf 140752589652176) (lf 1335408) (lf 12550840499))) (node (node (lf 11610988677) (lf 6778626117) (lf 62129722499121) (lf 136354475212896)) (node (lf 125906229469349) (lf 7449747535) (lf 141304157634784) (lf 125906229469349)) (node (lf 12684992677) (lf 8255168603) (lf 3293535) (lf 12684992677)) (node (lf 103366442524836) (lf 1062977070778040516) (lf 138549740404776) (lf 103366442524836))) (node (node (lf 46732801122323) (lf 5302181895) (lf 1859763) (lf 16644923512)) (node (lf 56628540137479) (lf 6510223437) (lf 3277077) (lf 56628540137479)) (node (lf 16040468655) (lf 139103322218715) (lf 3252619) (lf 16040468655)) (node (lf 8254906427) (lf 1044962122311188646) (lf 704566) (lf 8254906427)))) (node (node (node (lf 4630585349) (lf 16980091061) (lf 1941613) (lf 917571)) (node (lf 1564827) (lf 1695949) (lf 2056379) (lf 1564827)) (node (lf 128104984289417) (lf 14698586323) (lf 3195179) (lf 128104984289417)) (node (lf 7583703057) (lf 1843297) (lf 12080930868) (lf 7583703057))) (node (node (lf 2751537157) (lf 4026925088) (lf 1135037413930401964) (lf 15301640278)) (node (lf 29139809902597) (lf 14027432133) (lf 1153060608667254972) (lf 29139809902597)) (node (lf 1925307) (lf 6308946002) (lf 3195211) (lf 1925307)) (node (lf 29140480991253) (lf 6913040483) (lf 11274731560) (lf 29140480991253))) (node (node (lf 11745239183) (lf 55531042086981) (lf 62129655382064) (lf 15772450916)) (node (lf 125905692565637) (lf 14027448519) (lf 3227907) (lf 125905692565637)) (node (lf 15906218125) (lf 1810525) (lf 3228003) (lf 15906218125)) (node (lf 3691397158) (lf 1062977070777794724) (lf 116560312827956) (lf 3691397158))) (node (node (lf 1515657) (lf 56630687883271) (lf 141303956185305) (lf 16912449648)) (node (lf 127005338443943) (lf 7584096337) (lf 3178785) (lf 127005338443943)) (node (lf 16040583343) (lf 16980353243) (lf 3342715) (lf 16040583343)) (node (lf 12550824091) (lf 128108608659625) (lf 876598) (lf 12550824091)))) (node (node (node (lf 9463472261) (lf 4228341815) (lf 68727060930637) (lf 16912449603)) (node (lf 158336117121040) (lf 1695939) (lf 68726792364093) (lf 158336117121040)) (node (lf 8560118009301034123400) (lf 50583239802948) (lf 3326251) (lf 8560118009301034123400)) (node (lf 97318457409680) (lf 53332555735073) (lf 1597603) (lf 97318457409680))) (node (node (lf 92918464454789) (lf 680003) (lf 13503521126143666798638) (lf 917590)) (node (lf 55528894275589) (lf 15906480325) (lf 140754267521214) (lf 55528894275589)) (node (lf 4094042157) (lf 15101272277) (lf 3342667) (lf 4094042157)) (node (lf 29140413874196) (lf 59930162520133) (lf 11274993704) (lf 29140413874196))) (node (node (lf 1187857) (lf 117111747289221) (lf 811091) (lf 15435915366)) (node (lf 1368103) (lf 13893165199) (lf 3350935) (lf 1368103)) (node (lf 4228259887) (lf 53332555767885) (lf 3260781) (lf 4228259887)) (node (lf 16711622837) (lf 60480052543526) (lf 126455917625396) (lf 16711622837))) (node (node (lf 14497022088) (lf 5436399685) (lf 140754200363192) (lf 14497022088)) (node (lf 26940786663461) (lf 123709085573265) (lf 3178789) (lf 26940786663461)) (node (lf 3288719401) (lf 139103322218701) (lf 9664118800) (lf 3288719401)) (node (lf 8389107771) (lf 128108541542568) (lf 16912449590) (lf 8389107771))))) (node (node (node (node (lf 9518817198302440767492) (lf 68723570810925) (lf 909419) (lf 15033172035)) (node (lf 14832607387) (lf 4698177544) (lf 8389615707) (lf 14832607387)) (node (lf 26391030824968) (lf 123159329734800) (lf 3326245) (lf 26391030824968)) (node (lf 62125695672361) (lf 16980353237) (lf 125353990062096) (lf 62125695672361))) (node (node (lf 13221798021) (lf 4228358193) (lf 110016824881924623630434348) (lf 126458065109076)) (node (lf 1351843) (lf 1679437) (lf 141304224653533) (lf 1351843)) (node (lf 1433773) (lf 990910679573217476) (lf 3326271) (lf 1433773)) (node (lf 3959873587) (lf 141302345441489) (lf 15436374118) (lf 3959873587))) (node (node (lf 112709673787525) (lf 1859779) (lf 1076488969238724782) (lf 15033262176)) (node (lf 95119098552453) (lf 1695823) (lf 17249050849) (lf 95119098552453)) (node (lf 11879686309) (lf 6241869907) (lf 3211615) (lf 11879686309)) (node (lf 103366442524850) (lf 59380406452260) (lf 15771959336) (lf 103366442524850))) (node (node (lf 3422724115) (lf 1630279) (lf 2056403) (lf 917611)) (node (lf 56628540153895) (lf 7583965263) (lf 3178773) (lf 56628540153895)) (node (lf 11879702695) (lf 12839492374438441861196) (lf 3285391) (lf 11879702695)) (node (lf 8254890043) (lf 131407143297191) (lf 138550545711156) (lf 8254890043)))) (node (node (node (lf 1089541) (lf 16980091067) (lf 1958123) (lf 1925187)) (node (lf 14765490330) (lf 745549) (lf 16980599003) (lf 14765490330)) (node (lf 128104984289445) (lf 5704933395) (lf 3309863) (lf 128104984289445)) (node (lf 3288670225) (lf 53332690001999) (lf 136349106503696) (lf 3288670225))) (node (node (lf 4765048839) (lf 4161241136) (lf 130307497500845) (lf 136353669906516)) (node (lf 1351717) (lf 6241755205) (lf 1153060609606910140) (lf 1351717)) (node (lf 1433763) (lf 120960776315076) (lf 3293509) (lf 1433763)) (node (lf 102266662445218) (lf 140752589619408) (lf 16644333688) (lf 102266662445218))) (node (node (lf 13758472325) (lf 6778691653) (lf 62129789829200) (lf 138553498501216)) (node (lf 125905424130181) (lf 6375989319) (lf 3162371) (lf 125905424130181)) (node (lf 11611185293) (lf 14832853147) (lf 3318163) (lf 11611185293)) (node (lf 34638307680295) (lf 1062977070778040484) (lf 12080037940) (lf 34638307680295))) (node (node (lf 46732801122309) (lf 6912925767) (lf 1728691) (lf 16912449643)) (node (lf 88858040197222780681601030) (lf 7583965261) (lf 3293461) (lf 88858040197222780681601030)) (node (lf 12819226791) (lf 15101305051) (lf 3187075) (lf 12819226791)) (node (lf 12819341499) (lf 1071984270166769830) (lf 15033172022) (lf 12819341499)))) (node (node (node (lf 2483200005) (lf 16980091053) (lf 68727060930661) (lf 1597552)) (node (lf 1564815) (lf 1679555) (lf 2072701) (lf 1564815)) (node (lf 6789194545579406164104) (lf 119860996235458) (lf 3244331) (lf 6789194545579406164104)) (node (lf 97318524493969) (lf 53332690051153) (lf 442403) (lf 97318524493969))) (node (node (lf 2751602697) (lf 1597507) (lf 1957999) (lf 15435874390)) (node (lf 55528894308389) (lf 14832771277) (lf 17249034479) (lf 55528894308389)) (node (lf 1053944579064430754) (lf 5839142982) (lf 3244363) (lf 1053944579064430754)) (node (lf 33538661720085) (lf 106993846205060452603936802) (lf 11274838056) (lf 33538661720085))) (node (node (lf 13892722831) (lf 55531042021381) (lf 1007715) (lf 15301738596)) (node (lf 125906229436549) (lf 16040730831) (lf 3252619) (lf 125906229436549)) (node (lf 8707709976289488437388) (lf 53332555817045) (lf 3309923) (lf 8707709976289488437388)) (node (lf 4161200166) (lf 1892455) (lf 12080300084) (lf 4161200166))) (node (node (lf 1777801) (lf 98531217821735768159698950) (lf 141303956185273) (lf 138555109113976)) (node (lf 95668787273890) (lf 6510223377) (lf 3211553) (lf 95668787273890)) (node (lf 16040452239) (lf 123709890928845) (lf 10939924496) (lf 16040452239)) (node (lf 9224227824150620029082) (lf 136904835915945) (lf 1925174) (lf 9224227824150620029082)))) (node (node (node (lf 11074084997) (lf 4228309039) (lf 68727060930605) (lf 16913031292)) (node (lf 303139) (lf 1794255) (lf 68727664902236) (lf 303139)) (node (lf 8560118009301034107016) (lf 50583239802900) (lf 3277107) (lf 8560118009301034107016)) (node (lf 1466419) (lf 53332622934096) (lf 14228414548) (lf 1466419))) (node (node (lf 11342520453) (lf 811075) (lf 13503516619794991923246) (lf 16643981398)) (node (lf 88253503491431971867082756) (lf 13758931085) (lf 17181917374) (lf 88253503491431971867082756)) (node (lf 7315267629) (lf 16711885013) (lf 3178845) (lf 7315267629)) (node (lf 32988905898004) (lf 59930162274341) (lf 123156577386536) (lf 32988905898004))) (node (node (lf 792713258540826760) (lf 125907840311429) (lf 811059) (lf 15772467302)) (node (lf 30239724216359) (lf 16040714383) (lf 3178761) (lf 30239724216359)) (node (lf 7449485359) (lf 68725987057749) (lf 3309933) (lf 7449485359)) (node (lf 16711622825) (lf 56631426072614) (lf 12080472116) (lf 16711622825))) (node (node (lf 155037179789339) (lf 4765294601) (lf 140754200232120) (lf 155037179789339)) (node (lf 22542605918217) (lf 123709085556881) (lf 3195173) (lf 22542605918217)) (node (lf 62125695688745) (lf 15101305037) (lf 13087408144) (lf 62125695688745)) (node (lf 68723570860085) (lf 136355080093864) (lf 14227767363) (lf 68723570860085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcca245c40b0915 0xe3c199467984de 0xe1c259467b84e6 0x73233fc1f90cfb) (w 0x732340c0d10422 0xc2c19a46838196 0x5340a7808a8d0b 0x127c22c831c8d0f)) (q (w 0x105c12783c68d13 0x1a3615f80528d17 0x1a3e1ef845f03a9 0x12ea348c26f0671) (w 0x116c0e9469388ce 0x1a5e23083348d2b 0x12b434cc4670651 0x1a760d081d28d37))) (q (q (w 0xc7a34fc48d0959 0x159c28646a18616 0x1a8e262869e8a1b 0xcca352c3b507b5) (w 0x15c429a46a78616 0x15762b3855c8d53 0x172a355c48d0961 0x11ea356c1d903ba)) (q (w 0x11741e246af898a 0x16cc0ef85e48d63 0x123425746ad8d5a 0x1ad626386aa8d67) (w 0x6f235bc0c5026d 0x105425946b98342 0x68c11046bb86aa 0x1afe06e81d08d7b)))) (q (q (q (w 0xa4c28d854f0a75 0x7e425846c1824a 0x137428e46c386aa 0x117c1e2451d824a) (w 0x1b1e10a84b08d8b 0x175a364c21b0465 0x16d2365c5bd03b2 0x32366c5cf03b2)) (q (w 0x17ea30dc5af0c36 0xc2c19046cf83be 0x1b4e262847c8da3 0x1b5605380a90235) (w 0x49236bc4610641 0x77c326451b8a36 0xe0436346d98b7e 0x1684302800c8d8f))) (q (q (w 0x18042cf800c8c0b 0x1b6e20b84a48c03 0x18f236ec1a10375 0x18a36fc4a5082e) (w 0x1b8604d858300ea 0x173a371c1dd0ba9 0x2dc0dc46e583ba 0xa4c35485628dcf)) (q (w 0x1bae12482848dd3 0x1352376c48d0975 0x1c28b86ef8ada 0xf440a884348de3) (w 0x54408f46f3879a 0x4da37ac4350296 0x12ac19642138426 0x1bde0e481cd08de))))) (q (q (q (q (w 0xcb237cc41508a9 0x83410946fb86aa 0x1c37785368427 0x11a426146ef8526) (w 0x1ade35b81c88dfb 0x6e237fc2610de5 0x115c1e147018342 0x1c1621583ce8e07)) (q (w 0x742383c1f9038d 0x6840e8470988be 0x83c10b81368e17 0x136e26e84da8e1b) (w 0x137618e845d0781 0x1c3e18e82490799 0x402388c6830019 0x80c0dd4713816e))) (q (q (w 0x17c420b85f88e2b 0x1c6617a83a48e2f 0x42e0b3810b01ed 0x8d238dc495026d) (w 0xbd4144471d8406 0x1c8620f84a08e3f 0x93c18e47238406 0x135c26a80068e4b)) (q (w 0x135e01380d889ab 0x17c2393c24f0bb5 0xac424f4729849e 0x1cb607a81368e57) (w 0xe92378c6f10249 0x145c092472f85ee 0x1cc622b83c08a2f 0x4da29bc5370525)))) (q (q (q (w 0x1ada105c2110416 0x7ce209846903e6 0xc7435bc4590945 0x1cd612782848e67) (w 0x72a39bc4c50ce9 0x20c1a9473988d2 0x1cd239ec4930e77 0x9c131473f85ea)) (q (w 0x1d0e0c887128e83 0x2423a2c14d038d 0x2040fb47478086 0x1d2621683ce83ef) (w 0x1a3a5c35d0639 0x1c6a267c4d1099e 0x116438744d18826 0x12942518635082a))) (q (q (w 0x123425e46df8dbe 0x42e054810a8e1f 0x75238dc24304f1 0x11840ea474d8342) (w 0xf423a8c3370e9f 0x118419b475384c2 0x1d5e37e81c68eab 0x128a3acc2030941)) (q (w 0xcba3adc1bb08b6 0x88c261475d84c2 0x18c02583008ebf 0x18c2c8476180be) (w 0x1d96019871e8ec7 0x943b3c03b00c1 0x1dae01b871e8ed3 0x1bb23b6c33f0901)))))) (q (q (q (q (q (w 0x1dc61f3876f898a 0x1d8a3b9c083011d 0x1c7c3b582d50062 0x3dc2e6817104f2) (w 0x2a424081df0216 0xf8c39b824304ce 0xc2c19b47638ee2 0x1d8c19f86310eeb)) (q (w 0x1d8e3b8864104ce 0x11ea3b8c1910469 0xf8c3b1847d00f2 0x1dde20b849e8ec7) (w 0x8d23bcc1df0ed9 0x1aa42a3477b831e 0x1d9a354c3930526 0x80c36f477d8086))) (q (q (w 0x7c410c46df86be 0x1d7e24a875e83e3 0xcda3bfc03f0019 0x1b7e36f830b04ce) (w 0x3202dc17100b5 0x1e0616a82dd0efa 0x1d8c1f183e50dbd 0x9e412187808dbf)) (q (w 0x1c623c0c2430152 0x3743a8478386be 0x1db42f5475184ce 0xc4031478587c6) (w 0x1dac38f857d0f0f 0x16d40b8827905aa 0x77c08585f901ee 0x99c05487510f0a)))) (q (q (q (w 0x8d23a8c6df0486 0x5c413c82d50dc2 0x42c2de80f70322 0x188431e876d03be) (w 0xf8c12180a90ea2 0x1b7e3b182030dbe 0x15ea370c1dd0901 0xb543b5871f0f0e)) (q (w 0x1d46121826704f2 0xbec3c2c09b0749 0x178a3c5c35f0f13 0x42c07b81710ea2) (w 0x2a40ee81df0d5a 0x15ea085c6df08e6 0x1db42ea87810f16 0xf8c08587630bc6))) (q (q (w 0x1dfc08f46df8dbe 0x1c7c3c385808ea3 0x3d42dd862d0ed6 0xb5416e820b02ce) (w 0x90c13c82a104ce 0x42c3b680a90dbe 0x5bc3ab476b87c6 0x1c46054871101ee)) (q (w 0x128a3bfc4150949 0xc5c2388781890a 0x5bc37e835f0eda 0x1dac0fc829f07ca) (w 0x42c36f82790e22 0x1d8c12183e307ce 0x5340a487508dfb 0x7cc26181ef026e))))) (q (q (q (q (w 0xa8438886fd01ee 0x2a408586df04f2 0x42e1f383e30486 0xf3a0f9c1df08f9) (w 0x77c07b46df8e82 0x2a4260816f08fa 0xf3a37ec3e707c6 0x135e21a86f309ae)) (q (w 0x1b7a388c2f908a9 0x9e414a86f3086a 0x9e236fc243067e 0x1d0c32184d7052a) (w 0x90c05480dd0bb2 0x9e632580fb0c92 0x130c0fc84850941 0x1b7c32184170eae))) (q (q (w 0x5bc13c86e103ba 0xf8c05480f7024e 0x193c32483e707ca 0x42c32580fb098a) (w 0x188a13cc6fd0992 0x11cc36c876d0eea 0x18cc13c83e304ce 0x9e608586fd0992)) (q (w 0xf8e0de845f0785 0xcdc1f2c45d07b5 0x135e02c809887cf 0x24236cc05500c5) (w 0x110c09b46df8092 0x1d061da83dc8dfb 0x2423a8c0af0399 0x11741ef4757829e)))) (q (q (q (w 0x1dae07383e08ec7 0x1e1e03e801f0391 0xeaa3c5c45707b5 0x105c250478d86de) (w 0x1e4613383f08f1f 0x12023c9c417078d 0xbe4145479587e6 0xcda3ccc0370f2f)) (q (w 0x7c0e6479b8ec6 0x1e7e040808e8f3b 0x18da3d0c16f01ed 0x18f23d1c6270616) (w 0x9bc19b47a584de 0x1ea623681c48f4f 0x7223d5c2490515 0x136c00347ad88da))) (q (q (w 0x1ebe01b828a89b7 0x7223d8c26f07c1 0x10dc25e47b381ae 0x1d140e447b58436) (w 0x1d460fc87508e8b 0x86c3dbc4370985 0x1eee01180908f73 0x9bc3dec3b507bd)) (q (w 0x51e0a3819a8f7f 0xcaa3e0c3b907d1 0x86c25f47c38042 0x1f1622d848503a6) (w 0x134409b8223097d 0x1f26127865a8f8f 0x1f2e011814f01b5 0x1e82346c0250d19))))))) (q (q (q (q (q (q (w 0x29c3e547a18152 0x1f3605581ae8f97 0xc5a223c40f088d 0x9041314317848a) (w 0x996120826484c7 0x3e207bc0a901ed 0x90c13d40f98152 0x10ce206843284f7)) (q (w 0x36a21ac40d0869 0x29c06c40db814e 0x6be0fa81ae81b3 0x109a0fac4050851) (w 0x10142124427880a 0x3be05080ee884b 0x3c2079c0a101e5 0x28c0d540f18142))) (q (q (w 0x96611c82588357 0x2fa13bc23b04ed 0x101c21e40bf813e 0x10f6203843e8853) (w 0x3021dbc409076d 0x27c06140c1813e 0x30e20686f4813f 0x1a21fc4d9000d)) (q (w 0x144c092400789a6 0x136628a812489a7 0x6aa092c5190249 0x14840d545138a3e) (w 0x145629982928357 0xa4a28cc5350525 0x14ec149451f8a72 0xa4e29e82928a43)))) (q (q (q (w 0xeda299c555076d 0x155c1db45358ab2 0xede2a983b68a73 0x122a29dc5750915) (w 0x15bc269448b8ae6 0x14562b7851489a7 0x13a21dbc56f076d 0x15c427f44e98ae2)) (q (w 0x1e2b8800689ff 0x146226cc57109b1 0x15b427145198ae2 0x13ae2b684ea89c7) (w 0x142a280c56d0a01 0x15b4296450b8ada 0x14ce2b685328a5b 0x492281c5670a05))) (q (q (w 0x159c28f41258ace 0x13962a784e48a3f 0x13ea277c54f09dd 0x153c29744fb8a9e) (w 0x14f62a7854c8a5f 0x148221fc54f087d 0x14a429345218a9e 0x141e29485068a4f)) (q (w 0x1442279c52909e5 0x14a427845118a52 0x148e294852289e3 0x32294c6130019) (w 0x914006429d853a 0x906120800c848b 0x322a6c6110019 0x90c0064237846e))))) (q (q (q (q (w 0x91e123800c8487 0x3214bc2970019 0x16e400642a38546 0x154e305800c8a9f) (w 0x322aac61f0019 0x17a400645578c2e 0x159e306800c8ab3 0x322b6c6090019)) (q (w 0x15fc006456f8ba6 0x15c62ce82a4801b 0x15c2005c00b0549 0x16ac29442a58b56) (w 0x6be05581ae8a53 0x8da2a6c5a90a99 0x2b412342378b36 0x14d60528534848f))) (q (q (w 0xeda29cc0a50a71 0x29429943b7814a 0x14ce2c9854e814b 0x15522a7c5a50aa5) (w 0x16b42ab45538b62 0x155e2cc85588aab 0x15b22acc5a70acd 0x16542b745678b46)) (q (w 0x362bb800c8adb 0xf4a1f1c0b707c5 0x11ac2b7c4a5082a 0x15c6197832b06aa) (w 0x6e22b9c0b7078d 0x1bc22bac0b70d8a 0x2d42bbc1a50346 0x36a2bfc1bf0376)))) (q (q (q (w 0x16760e48745003e 0x16e6336800b0c35 0x174e21981530961 0xca419782bd08ce) (w 0x105c38845e98d36 0x9bc2ee4609832a 0xc4c13884d48c17 0x8ca306c3350672)) (q (w 0x32c0e44611832a 0x174e2e984ac8c27 0xcb230bc241065d 0x116c373461f8492) (w 0xbd422a466d8f1e 0x7343e580908d8b 0xf0c22b849e8de3 0xc3c18686ee8deb))) (q (q (w 0x1f3e17a828a8ddf 0x12fa36bc6d70375 0x6b40e347d1891a 0xba417882928fa7) (w 0x1f5e20c844e8fab 0x11523ecc0e70e81 0x7da35dc3a50d76 0x10dc25d47db835a)) (q (w 0x101420384508fbb 0x14842af81f48fbf 0x1f8e0d481d28fc3 0x10ca3f2c3570639) (w 0x11840e947e78582 0x1fae07383de8fd3 0x7523f6c2c10961 0x105422747ef81ca)))))) (q (q (q (q (q (w 0x1fce024805e8fe3 0x1fd62028407089d 0x19ba3fbc4170781 0x1fe6202840b0942) (w 0xcb415f802504c9 0x102c24f47fb8122 0x1ffe0d384628ffb 0xc72400c4890945)) (q (w 0x109a401c23d0472 0x201620285150ab6 0x109a403c019078d 0x10241e14809827e) (w 0x203622f83de9017 0x203e0ae815b03ad 0x12923fec4050ff9 0x95426e4811827a))) (q (q (w 0x7f440048138842 0xaa4398849e9003 0x56c3a048158842 0xed41e1481782be) (w 0xc8c12a86ee9033 0xf6a40dc803063e 0x74240ec2cf05a6 0xed41e0481f8436)) (q (w 0x201e05c88069043 0x208e15782b3078d 0x12b2412c2b30781 0x10144054827882a) (w 0x108c09e84a09017 0x20a639884a0827b 0x902415c2e50511 0x1c0c09e482d804e)))) (q (q (q (w 0x5c081413d8846 0x20be005854e8847 0x12fa408c13f1021 0x29c4164831899a) (w 0x101420483c0905b 0xaa415686889067 0x20de24384a2906b 0x20e60be81850a35)) (q (w 0x20ee31d800b0c09 0x130a41ec2210461 0xdd42dc483f88ca 0xb441ef48418712) (w 0x210e07383b50fb2 0xca419582bb04c9 0x3860708104908b 0xcac15d800b04c9))) (q (q (w 0xd141c948478652 0x1f9618687e48727 0x1142424c4c50d65 0xd5426e484b887a) (w 0x123442484b1082a 0x213e20b8454909b 0xc02428c2db0985 0x25c030485385aa)) (q (w 0xbce17983a490ab 0x12ea42bc2f70745 0x29c0e248598826 0x103c42c485b8156) (w 0x217623481c890b3 0x217e1af841709b9 0x8d2430c487093d 0x5cc07b4863840a))))) (q (q (q (q (w 0x111a432c3ed07d2 0x1fb4424486782ea 0x21a602580908fdb 0x12f2354c3590d51) (w 0x39c21e486b844a 0xa1416783a290db 0x205c119486f85ca 0x93421083c0902f)) (q (w 0x21ce40e83a290e3 0x21d610f80eb03a1 0xf6a43bc0ed03a9 0x21cc43cc2cd0592) (w 0x21ee133828490e7 0x8d243ec5630851 0x50c05f41898312 0xfa413c83ea90ff))) (q (q (w 0x2206264847e84f3 0x1c42441c41708a1 0xc5c2384885832a 0xf261e485d2910f) (w 0x1c6a444c4171051 0x93c143488b85aa 0x22061a08880911b 0xe8a36dc2030db5)) (q (w 0xec03e488f85ea 0x224e01d85329123 0x225621c826b07b5 0x225e0e4874501b5) (w 0x1d7a44cc7630cf1 0x42c1f5489b886e 0xee41e6410b87d2 0x59c02f489d87e6)))) (q (q (q (w 0x42a44fc0f700aa 0x11f2450c3f30772 0x93c1e248a387e6 0x229e0b684c0914b) (w 0x8d2454c3610e31 0xc7a408c2051022 0x11c21a5c3450696 0x80c33648ab8772)) (q (w 0x22b601f807c8cdb 0x22be196882d0399 0x132c458c3410755 0x22ce19e83288997) (w 0x22d60ec80cd0399 0xcda45bc1e70ffd 0xa1245cc23d0476 0x22e430148bb85c6))) (q (q (w 0x22f60a880d89173 0xcb245fc44107e1 0x7740e348c184c2 0x231611284be9187) (w 0xe0426548c7891a 0x232626287d08997 0x232e19482bb0655 0x8ca466c2030461)) (q (w 0xfcc23d48cf831e 0x234e1bb832e91a3 0xf0246ac4c908f5 0x98c1e848d78932) (w 0x119413c47058e0a 0x12ec43384be91b3 0x6e4057857090cf 0x237626383aa91b7)))))))) (q (q (q (q (q (q (q (w 0x10d246fc0cd0391 0xee41e848e182aa 0x239616b84c091c7 0x114a390c2050e41) (w 0x11fa473c19505f2 0xfdc24048e983ba 0x23b60c8845291d7 0xcca477c2030949)) (q (w 0x6e211dc23d0476 0x2bc1ea48f18406 0x23d61af831c91e7 0xf3247bc0dd0209) (w 0x22f623583d1117a 0xeb247cc6f90965 0x131423f48fb85c6 0x23fe19f847e91fb))) (q (q (w 0x209e1e08355104d 0x1a7a480c18f020d 0x362481c379098e 0x2c3004905829e) (w 0x88c3ed49078c56 0x3340d681c48fb7 0xacc1a28292838b 0x242e01380d89213)) (q (w 0x2436036806f09b5 0x12fa487c35f0e65 0x4da488c467098e 0x12c4256815303de) (w 0x19a400585549227 0x8c00e8116922b 0x15de2bb81ba922f 0x30248cc42f07a5)))) (q (q (q (w 0x145c21f85010fde 0xd3429d491b8a36 0x247e0a184a4923b 0xb7e0bb82df088d) (w 0x111e103891f0371 0x247e09381310431 0x24860ea802f066d 0x165a491c5210915)) (q (w 0x28605180a103aa 0xcaa051c30b0f4d 0x11bc0e44597867e 0x10540fc84b2924b) (w 0xe9422a823506aa 0x65417d809b124f 0x24a621b84c085f7 0x98a495c2f508a5))) (q (q (w 0x774440492d857a 0x24c61af86a0925f 0xf3c1e882bd0185 0x24d637484289267) (w 0xfac16dc2db0e35 0x24e621b844e926f 0x10ca49dc3410905 0xcb249ec2c302aa)) (q (w 0x65c36c493f88ce 0xda24a0c0410db3 0xaac22a49438556 0x9c13149458566) (w 0x14e611f8538928f 0x14d2052c23f0149 0x8fc1db4535847e 0x238616188e0876f))))) (q (q (q (q (w 0x204a484c4051211 0x12343f6481386c6 0x1f8620287e08fdb 0x218a09ec13b0279) (w 0x131442649498316 0xc1c14a8304909b 0xc1e26287ec860b 0x20d23f6c2ab1029)) (q (w 0xd74149481586c6 0x24f4048483586ae 0x2536073874c9297 0x1bb24a7c30b0e49) (w 0x39c0ea4951898e 0x78c0f281d092a7 0x1c2638483dc92ab 0xed44abc26f07b5))) (q (q (w 0xa14184861e92b3 0x1954417461f8666 0x3be01580ee905f 0xe424adc1d9038d) (w 0xf024aec5190a8e 0x257e22e824d0832 0xc724b0c1a903a9 0x10f24b1c3630e56)) (q (w 0x139c038496582c6 0xa224b3c0a1099e 0x1a9e13486a70596 0x27a4b4c13b013d) (w 0x110c1f7496b89fa 0x25be25b847092db 0x1e3a4b8c4430985 0x1bf2381c4170e06)))) (q (q (q (w 0xe7a37ec3f1081e 0xe04259497386be 0x56c0b1845292eb 0x114c09f87e092ef) (w 0x8142514979889e 0x135e11284d692f7 0x25f617f82fd0015 0xe824bfc46b0659)) (q (w 0x15fa4c0c3a30556 0x284267457f8142 0x1e0508006899f 0x136a377c0a10ddd) (w 0x28426a44db8142 0x10fe050843e89ab 0x147228dc0a10a35 0x28428b451d8142))) (q (q (w 0x134e05084d28a2f 0x49226cc0a109b1 0x28430641258142 0x206e050881a8c1b) (w 0x20e2360c0a10d81 0x2842bb48398142 0x2436050890c8aef 0x1b02050c0a11235)) (q (w 0xcfc31f491b85ca 0xfdc1fc86509307 0x1b0412683c0930b 0x262619f862c930f) (w 0x262e21f850f01e1 0x250c4c6c51f0a85 0x263e21f851a9287 0x260e23989830c41)))))) (q (q (q (q (q (w 0x14124c8c041022d 0x248a4c9c0c1087e 0x206e231881b0692 0x248e324800b0acd) (w 0x20e24cac4db0525 0x265e1188235043a 0x266617282690509 0x2424cdc0b70379)) (q (w 0x1cb24cec15502a6 0x14fc1b2472d8152 0x5c4c9499f8a2a 0x14d24c9c1b90376) (w 0x26861378271121a 0x14da4d1c0bb0371 0x26524d2c38f071a 0x8403e49a78496))) (q (q (w 0x1e4606e87909353 0x26ae2068413095d 0xa6c1e68947079d 0x14aa4a3c411081a) (w 0x2dc08349ad89a6 0x26ae4d58670935f 0x1b024d8c0e70e15 0x39c08249b3883e)) (q (w 0x26de1378284936b 0xf324dcc67d0ce1 0x4b4485c3cf1216 0x18aa4ddc411081a) (w 0xd541d249bd8eea 0x7e410189aa937f 0x4cc096819a9357 0x43438d86fc9383)))) (q (q (q (w 0xa8409a85ab025a 0xfa2086c9c10822 0xa84207810d0e36 0x1b24261410d8822) (w 0x270e10d84c28d93 0x256a4e2c40f0826 0x80c4dc49c783f2 0x26e6206841303f2)) (q (w 0x2bc0dc81a10bed 0x2726208840d079e 0x27264e489b9128d 0x19a429f88950a29) (w 0x183c201839506ce 0x201421d892a9397 0x5ec30784030d82 0xa12201c10d0cbe))) (q (q (w 0x1924201826b10f2 0x43432f83b51396 0xc84191830d0566 0xed41e283c1036e) (w 0x7ec100810d0cbe 0x100e4dc862b0406 0x100a402c21f0d81 0x19544dc862b049e)) (q (w 0x271411744039392 0x100e0bd84031373 0x74a4dcc17b1371 0x26e42fb89c7033e) (w 0x100e4e284030bc2 0x26e60a081450785 0x8ba4e3c0410b15 0x132425d49c98406))))) (q (q (q (q (w 0x19524e5c40f0826 0x80428e49cd928e 0x81436049cf83f6 0x9bc44c49d183fa) (w 0x100e20189c09133 0x22623cdc2750f35 0x105c338489981ce 0x27061fc84c50caa)) (q (w 0x23404584ab0999 0x1df4021809308ea 0xa6c03e83010a52 0x45408983950542) (w 0x100c42c819d0336 0x145a255c12d0266 0xd6c24f49d38a02 0x215426149d5890e))) (q (q (w 0x14a44488025074e 0x10341e9840f0826 0xcf44de43a78822 0xe9c1fd485580fa) (w 0x66c08a810f0226 0x4cc09684c9033a 0x12ac3248403021a 0x20340e8410d90b2)) (q (w 0x14742b5411381ce 0xe9e137863a822b 0x6e2201c26307a5 0x10ec36044ab815e) (w 0x26f6207876e901b 0x195420b80b71031 0x26ee2e385e11376 0xbd413787350ca9)))) (q (q (q (w 0x42c32f863b128e 0x18ac3348411081e 0x26ec33449478eda 0x197c4a381df03ba) (w 0x19c4208840f0216 0x13243244947937a 0x255a4a3c859128e 0xe7a4ddc67908ba)) (q (w 0xa8443349d785ea 0x2766209894707ee 0xf024edc30b0639 0x271c03e49dd849e) (w 0x271e17a83a50136 0x18ac4e38355065d 0x171c1e08249049e 0x271e32a8669076a))) (q (q (w 0x192242fc24f10bd 0x197c26489c1138e 0x11d433483f907ee 0x27064a385c713b2) (w 0x19c24e3c0e70f7d 0x27040c889bd109e 0x1b224dec66905ea 0x27040c8840f0826)) (q (w 0x25c03146c98cd2 0x104c38f80310986 0xa6c180810d081e 0x9bc15083950cd2) (w 0x1b2404d858b0c76 0x26f432a83f30cbe 0xd544a7410d928e 0x4344e586488537))))))) (q (q (q (q (q (q (w 0x162e07387b0821b 0x17840c889ab045d 0x19a40ef81dd0b8e 0x103c20984bd0436) (w 0x4364a3810d08ee 0xc8232ac191045d 0x2bc1e946c9849e 0x26ae1ac839e928f)) (q (w 0x21fe1e2887f0781 0xf124dec1a703a1 0x1ef24e0c0b904ae 0xe92074c0e904ea) (w 0x1ef6176828b055e 0xbb412688250749 0x104c10a89749397 0x39426a49d9881a))) (q (q (w 0x64422a49df8a2e 0x278e4bb81d693c3 0x27962438345093d 0xe841d183590fa9) (w 0x12240ff84a093cf 0x27ae263885893d3 0x27b61da824f0fed 0x27be102818b045d)) (q (w 0xe924f8c13f089d 0x60436049f386ba 0x1fe0f5807e93eb 0x7ae07884d90a11) (w 0xcba4b1c30b12c5 0x9429449f78042 0x27e61bd832f0122 0x197c1ff89ed1399)))) (q (q (q (w 0x2736334862b021a 0x75a4fdc03f0a51 0x27f64e286fd01ba 0x4b419b89cd04ce) (w 0xc2c20881350b56 0x19c42fb833d0c56 0x27f432f49cd93b2 0x27ec42a8267074e)) (q (w 0x4b42fb89cd03b2 0xe9e20881350b56 0x103c2d5c71b07e1 0x75a150c4110542) (w 0xa8432f80e71386 0x171c07b840f0826 0x1f2099c5f70266 0xe9c09981d913f6))) (q (q (w 0x65404e41338c92 0x86c11782310cd2 0x13e420784130986 0x2484036806f09aa) (w 0x80c2fb81a10dba 0x178430789eb0ce2 0x18ac150c30b0266 0xeaa1d3c649067a)) (q (w 0x1922207c4c70702 0x27e431542a18542 0x4b420782190542 0xe9c0998649026a) (w 0x39c4b0412d8c76 0x6a407289668267 0xc7400c81d303ae 0x19f4315830b0d42))))) (q (q (q (q (w 0x8bc0fc84b306aa 0x10342098191138a 0x4d633485f70c1e 0x4341ca84cd10b1) (w 0xd6448d410d825a 0xa861af8724825b 0xe9e1b082ed0749 0x76410a86830a51)) (q (w 0x103e1c686c0881b 0x178409a840d0b8d 0xd84179410d821a 0xbce10e86c0826b) (w 0x74a206c16508a5 0x145a208c1a10452 0x50c3624413843a 0x3b43cd45298316))) (q (q (w 0x6844e281d28b8f 0xf72086c10d0bee 0x6e22f0c16102ca 0x684117870b01fa) (w 0x183e072843e8bef 0x1ac2315c2510645 0x233a324c725049e 0x43431d465f8136)) (q (w 0x18ee03784d4821b 0x19a629080b30a35 0x19c616982cb08a5 0x2e600880b9020d) (w 0x1f42358c2cf066d 0x9d43ba4855898e 0x954412831c90b3 0xd261a48462904b)))) (q (q (q (w 0x147e28f854306cd 0x1b22467c29106cd 0xd6c41b491b8616 0x25842038994906f) (w 0x6aa3ecc0e70fb2 0x56c07941e983d2 0x40a4e2c103020e 0x48c0d549cd805e)) (q (w 0x122425049d9813e 0x41409080f293d7 0x3ce4e28969013e 0x118a4fcc44f0ccd) (w 0x141407949fb8916 0x27f6003843f0a12 0x25a608189690209 0x1d62181c8e50605))) (q (q (w 0x1d2a4ffc4050816 0x2ec0df4a0184aa 0x8943874a038402 0x3f43a0470f8886) (w 0x13f428880f28e83 0x27aa502c3b70a6a 0x9a44ca4a0783fa 0x6443ef499584a2)) (q (w 0x118a504c6670fbf 0x4421141e783ce 0x4400b81068847 0x283626386c69417) (w 0x192a507c48d0bde 0x118a508c2150d6a 0x113a509c40b0812 0x6fa50ac2c905a2)))))) (q (q (q (q (q (w 0x27f250bc0b10402 0x109a4fec019049e 0x2dc1f181bf028a 0x9fc13789c4884f) (w 0x2866263864a938b 0xd9c29f82690a29 0x148429c4a1b855e 0x118c50ec26904de)) (q (w 0x126e1578a1b0936 0x9a450e852113f5 0x1fe4101866e9437 0x288615981f4943f) (w 0x288e1b1835b0a6d 0x27f2512c3810c85 0x233a4fec26f04fe 0x37c28b48cf851a))) (q (q (w 0x2d435c4a278202 0x20e45134a2980de 0x6840dc820103f6 0x28ae07f870a944f) (w 0x145a516c27f020d 0x118c11781ed043e 0x254c04e8539031e 0x289c10180b1132e)) (q (w 0x13e627c81a11426 0x6ea517c2b10949 0x26540d28a1b03ce 0x79e138830b143a) (w 0x265612582711329 0x273619b802d1399 0x11542a383970721 0x285c15787e10a32)))) (q (q (q (w 0x1f7c18f83210696 0x1152518c1910ce2 0x251428f4a338562 0x115420a869e928b) (w 0xe040c883ad05c6 0x8c482469f8bde 0x1a7c26385ee920b 0x19c41a289448d3f)) (q (w 0x1a7e34f85fc928b 0x28ce3ea8a330525 0xe6c22a82b10fc1 0x273405881b7046a) (w 0x19c43ef8a33121a 0xe341858a310322 0x8d40db89cc8fc3 0xc7441a8399121a))) (q (q (w 0x64433887df0fc2 0x22e434f830b1462 0xa2234fc5f90d0a 0x69426d47e18066) (w 0xf8c0de82571212 0x1ac405b831f0642 0xd9a1f1c8b90616 0xc744118345134a)) (q (w 0x243426a8545049e 0x27341f1806f00da 0xc2c34f80b71016 0xcda34fc6851172) (w 0xc841a582af03ce 0xc2c0d08a13063e 0x874515828883cf 0xe4429d82cf0596))))) (q (q (q (q (w 0x14d4231834d0aa2 0x24345098a2712a6 0x79c03684d5087e 0x22e418581a11242) (w 0x28ae34f86851452 0x20d4518c24b0639 0x284c4d2890d071e 0x28a40f3806d09aa)) (q (w 0x28ac18581a11242 0x79e34f86851172 0x1b421f84d5144d 0x24840f380b70d72) (w 0x1a7c0d08a291426 0x10920f3c8b90616 0x156c34fc2930ce2 0x15fc26784db02fa))) (q (q (w 0x6940df80b5142e 0x20e4070457f8376 0x1ac429086c10066 0x68c250857f01c3) (w 0x285c0dd87f908b6 0xd2c1b184970406 0x15fe18588b9063e 0x1c28489c5066d)) (q (w 0x1bc18581b5139a 0x288a4e2c8b900da 0xc2c4e684d50d62 0x285e45c806d00de) (w 0x6cc4e2831d0ff2 0x15fc1858497036a 0x1294158869e8367 0x200441c8837088e)))) (q (q (q (w 0x15841858a130406 0x27161a684628d3f 0xcdc4ca89a19342 0xc2c509806d1172) (w 0x243421f869e944f 0x6cc036806f1172 0x382515c57f0636 0x200441b84a50562)) (q (w 0x273405881b70616 0x6cc509831b1456 0x1a140f3857f0616 0xd7c4ae40e19172) (w 0x20f20dbc363068a 0x49427d8525013a 0x1ac40db45258a36 0xc741858a131172))) (q (q (w 0x79c34281b301c2 0x285c39240e18616 0x2dc40589cd07c6 0x79c342830b01c2) (w 0xd7c24d833681c3 0xc7c190834b0376 0x6ce18581a11426 0x135421f835f09f1)) (q (w 0x68449081b300da 0x6de51488b90616 0x10fc0db869f0639 0x22e40d9806d121a) (w 0x248451481e70d0a 0x6ce070830b0342 0x37c389815d0e15 0x7fc103843f0a36))))))))) (q (q (q (q (q (q (q (q (w 0x2dc35c81b900da 0x28a450989210366 0xc2c0f380e10342 0x9fc07940e19172) (w 0x2572079c3370f4e 0xe6411841b39172 0x6ac0f481e50366 0x141428780f30006)) (q (w 0xabc1a588b90a42 0x1ac4185831f0642 0x14144ec40038616 0xb3c16587e08357) (w 0x44e681ab0a42 0xd2c1578003000a 0x22e4185831f0642 0xe2fa80e10d0a))) (q (q (w 0x25120d5c2af12b9 0x23b42fc41b38322 0x22e40d582cb05a6 0x1a141a580031426) (w 0xe185831f0642 0x249a0d5c271066d 0xe642fc848d0322 0xc2c18f81b7872e)) (q (w 0xe34280030bfa 0x3ce282850f01e5 0x22e418589fd066d 0x105447d845483cf) (w 0x12342f781e9895a 0x17f450785ce83ff 0x6ac29080f287c7 0x22e418580190496)))) (q (q (q (w 0xf8a24dc5f501e7 0xe3c24d43e381c2 0x6dc18e449b871a 0xf8c2fe830b0936) (w 0xe07086850006 0x1234263819103d1 0x25420dbc5d90bc6 0x5408141e98886)) (q (w 0x40e4b084db0036 0xb2c16988ed0ce9 0xa2a1f1c66f12ba 0xe040db449b8022) (w 0x28320dbc0e10bb2 0x10544a344f9891a 0x15fe0c88455020e 0x190c32283b90c96))) (q (q (w 0x9f43d3827f09f2 0x130234fc2490616 0xf7c21b845f103e 0x1dd2385c0e70ed6) (w 0x6ca34fc1b70d3e 0xd5450881b38fbe 0x1c4e18588b9063a 0x1c4a3b5c2cb0509)) (q (w 0x6de0db86850d3e 0x9f413f857f0ce9 0x9f632d83b90492 0x9f42bfc7a70cc9) (w 0x6dc18583370616 0xc740d9867484fb 0x22e418581b704fa 0x43409b41b38d0a))))) (q (q (q (q (w 0x6de08686fe826f 0x82a13ec10d0e19 0x434379420b821a 0x84e08682128d3f) (w 0x2a379c10d0f8d 0x434423400b821a 0x1c3608689128dff 0x1cb2389c10d12f9)) (q (w 0x125c0d9410d821a 0x11540af843c8e5b 0x101c2c54775889e 0x258421180708b17) (w 0x6445c89668f8f 0x38418581ab0fc3 0x8741258a1a903f 0x19c3f18337107b))) (q (q (w 0xc45c830b103e 0x1a14396838d092e 0x8cc0e78462903f 0x122e45b88390916) (w 0x13c429c89970f8e 0xe641ae88350a42 0x384185881f063a 0x28241c6838f1172)) (q (w 0x1a1424b80030e5a 0x265c2458102903f 0x20d429081ab0a72 0xc7c190839906ba) (w 0x22e41858a09103e 0xe341c784970006 0x259a245c72d0d0a 0xa4a211c8b90846)))) (q (q (q (w 0xc841ae81030b16 0x25843cd8423063e 0xe3c1c6848b01ce 0xc2c24b80030e5a) (w 0x108e45c80e10d0a 0x27a245c7fd0cdd 0x27a276c4ed0a06 0x79428945398286)) (q (w 0x13f428183b708c6 0xd344f288370a72 0xc6c00187fd01e6 0x1ac44e680050032) (w 0xede185868501c2 0xcdc231827f1409 0x38418581e700ce 0x1a14079834d0032))) (q (q (w 0x1a1435883b701c2 0x4020f3c30b0bea 0x12243ff43b78a72 0x38442c89668a07) (w 0x22e44ca45139172 0x1cb6005856c8b17 0xe341c780e101e5 0xd7c211848b0d0a)) (q (w 0x144a079c30b11ea 0x3943f045138266 0x12923cdc7e303ae 0x9fc10281070a72) (w 0x148436085011072 0x20041c6838f134a 0xe9411484a484ff 0x87c13f82a90562)))))) (q (q (q (q (q (w 0x6407983370f36 0xc2c1af88f50916 0x108c45c80e10d0a 0x2734276807081e7) (w 0x1e9c0f3427f800a 0x25720f3c30b063a 0xc2c245c337059e 0xd1407988b909db)) (q (w 0x79c3ffc3630d0a 0x27141c841e78bea 0x49428b854b014a 0x259c033896101be) (w 0x22e419b82cf04fe 0x1294158895c84ff 0x3cc13f8205106e 0xcdc16785131002))) (q (q (w 0x22e4070831d0032 0x1ffc342830b03ce 0x22e424540f39412 0xd8c49886850696) (w 0x3ce18580f3063e 0x15320f3c21f0a35 0x67c0fc81cb01ae 0x177c50986530ff2)) (q (w 0x108c070830b01e6 0x162c0338a1a81e7 0x22e43cd821d066e 0xc2c18f831d0cde) (w 0x108c0d98685071a 0x92c079800301c2 0x19d213fc30b063a 0x15a4073896512f2)))) (q (q (q (w 0x40a1a5c66f0a42 0xd2c3e383210356 0xe5c1ae883509e2 0x6cc1c7838d04fe) (w 0x108c07980030cde 0x22e407086850616 0xa82079c94f0007 0x6ce00181038616)) (q (w 0x122a13fc24f0005 0x22e41a5c30b068a 0x3cc0d980031026 0x93c41941b38d0a) (w 0x6ce00181b30847 0x3a441289c10fb1 0x22e418583b51086 0x267421940e98006))) (q (q (w 0x144e04884b30586 0x173c2c5c48d042a 0x3842fe80f306aa 0x1e6e0d980030776) (w 0x2e605c8809100d 0xf1c104c1450411 0xa2c3f180ff043a 0x259447680b900e2)) (q (w 0x265c13f83210f8e 0x13c4291855f0ad2 0xe641ae88350a42 0x1e6c07480f3072e) (w 0x1a14185838f071a 0x6cc00188b901c2 0x3a60d985fc8173 0x72213fc00b0aad))))) (q (q (q (q (w 0x283c07443c7814e 0x3a607085cf0172 0x87c10e81250a95 0x2cc22f81d30722) (w 0xc2c28f8823104a 0x2e40d980031172 0x3a6342834501d2 0xd14074828d07c5)) (q (w 0x6cc45c868501e6 0x2c2ac40e98172 0x17641aa858a824b 0xeb415c85d28367) (w 0xf8e24684c7095a 0xd541dd80b90366 0x38400180e901e6 0x12ea001c0030846))) (q (q (w 0x68449040b988ca 0x3a6167876a81c3 0xf1a079c0e11219 0x111c4c941b38156) (w 0x1eb40fc856e878f 0xe42211c0cd039a 0x14ca2afc28d051e 0x89409b456f8016)) (q (w 0x12c406287e68ed7 0x123445a81cd0d66 0x3ce18580f28f37 0x1f1e10f880f0465) (w 0x1f6640088110a35 0x1e9c07847e78f8e 0x143f18961043e 0x2694275850b00e2)))) (q (q (q (w 0x10c01447f98032 0x302403c0cb0fff 0x6e42238501077e 0x128c158845b134a) (w 0x17342d98203094a 0x8d40ae82309013 0x173c2fe82030fb2 0x1f1c3ec85e682bb)) (q (w 0x1a84401815d01e6 0xaa41cd82930a42 0xc74401838d071e 0xd0c03e415d8616) (w 0x1f6618c857d0082 0x1f64409c0f30ff1 0xe3c1ca84730526 0xc2c18e8803071a))) (q (q (w 0x23bc2fe47d98136 0x8a434a481f8b9e 0x20964b18695894a 0xc2c18e82b10bce) (w 0x258c34a83a49087 0x1a563fc82a90562 0x6c40ec86cd0b9a 0x211e185831d1006)) (q (w 0xc2e686950b69 0x1a84185831d1006 0x216638c85f88d2b 0x15f402088070aad) (w 0xc7412488590136 0x200c00187f90616 0x1a54350830b063a 0x108c2f846958362))))))) (q (q (q (q (q (q (w 0xac441244238bfa 0x1a52403c30b063a 0x1a56185831d0496 0x304412c45b0371) (w 0x80c20b841f0946 0x173c2fe881f0bf2 0x1f6440448139026 0xc2c18e88030032)) (q (w 0x20264ca83368fb3 0xac440f884300da 0xe340ae83a50fb2 0xc7440186a10d2a) (w 0x211a0aec0030616 0x204a34ac6a10006 0xc4d282930a02 0x64401838d071e))) (q (q (w 0x1a54350830b063a 0x574185831d0496 0x16d4127842282bb 0xc2c18e82490006) (w 0x1a5618586b08847 0xbc269821f03ad 0x1ac6038896709ce 0xef41ec851d0a69)) (q (w 0x1f8c4b08463043e 0x25ec19b86b100ce 0x1a544ae834d13ca 0x5744008423077b) (w 0xc7400c81b11172 0x15fa211c6a10616 0x3343d683d107ea 0xc21185cd0f92)))) (q (q (q (w 0x108e185831d0492 0xe44403853d0fcd 0x28c2147c28f051a 0x1b32211c4230616) (w 0x22e40ae8003077a 0xc2c18e80190362 0x92c40084230d42 0x238a2bfc30b063a)) (q (w 0x7642e646b187ea 0x108e2bf84230006 0x17ca2bfc00b0aa5 0xb4c1ea83db07ea) (w 0xefc4ae85f1059e 0x116c22b81b9015e 0x80c20a84a3106e 0xc2da85cf103e))) (q (q (w 0xc7412488b902ba 0x264a167c30b0846 0x80c22381b9077e 0x1b407081a111de) (w 0xef4185831d063e 0x22e40ae8003059e 0xc2c18f831d0032 0xa3c40f42cf9002)) (q (w 0xc740ae82cf0562 0x8ba147c30b0846 0xb3e0dc89930276 0xef62a8855f09d9) (w 0x75410f83d901e1 0x80428d43d983a6 0xf6419b44ed83f6 0xef41a6c34d08c6))))) (q (q (q (q (w 0x3840d0843f0a1e 0x17f42f3806d01e6 0x22e40ae8003051e 0x108c18f831d0032) (w 0x2094251415d8616 0xf6410e89fa851f 0x1403387e3066e 0xbc3f0407180e2)) (q (w 0x115411587e303ae 0x1c641cd87f90562 0x22e40d883370b92 0xc350830b063a) (w 0x22d21dec0030b6a 0x1f8a1ecc5f1042a 0xcdc24b8067107a 0xc2c350831d1172))) (q (q (w 0xc7445c8337132a 0x253c1de83d90616 0x84a033c15d071a 0x6cc45a83bd918e) (w 0xc27c85be87b3 0x1eb425483d28847 0x76406688b507b2 0x12a63d3865087b3)) (q (w 0x131c3cd88c50425 0x6cc24683d90c86 0xc74124842303b2 0x5741858067129e) (w 0x124025843280cf 0x25c21ecc0910966 0x242ab4423844a 0x4dc026855689f3)))) (q (q (q (w 0x13e4048808f0102 0x244021855689f3 0x22e418588088d43 0x1b41c6830b063a) (w 0x1b36185831f0b9e 0x13ac28580f300e1 0xc2c4d285210526 0xc125838d071e)) (q (w 0xc7400c88b9092e 0x19c366830b063e 0x68c51346cd82ba 0x6040c581950a4a) (w 0x7e42fc872503fe 0x17bc26383810d56 0x19c18f831d0b9e 0x7fe366815d0616))) (q (q (w 0x149635588c504f9 0x190c2d28a25098e 0x1b340ae848d129e 0xee408686fc8f37) (w 0x83c10b82670c16 0x16541c086ab066e 0x65401c47d9898e 0x1a9e00186710d4e)) (q (w 0xc2d987d90bb1 0x1b34185806702ba 0xd344ae40678f36 0x15442af80030d4e) (w 0x133c26f81a101e6 0xc2c070843f0a1e 0x1cf448a434d80da 0x4dc112891111ca)))))) (q (q (q (q (q (w 0x83c10b85ad0856 0xe0435583ad095a 0xd3450c864b091a 0x1b340ff879b00ce) (w 0xc7400c88b902ba 0x1aaa033c30b063e 0x3c038415d84fa 0x14ca0ffc5fd0aa6)) (q (w 0x22d42da8071001e 0xc2c0ff82150b16 0x14841af83550006 0x13c4288835d068a) (w 0xe3c03388b9106a 0x5ac02d891683ff 0x10c11284d70132 0x1a0c014820b010a))) (q (q (w 0x154c004803f0196 0x5e202dc5cd03b2 0x1540d3821d0d7e 0x15e428e8437044a) (w 0x113c09b817b0302 0x20435d82fb0316 0x22d42c985b50b92 0x23c2c58415133a)) (q (w 0x16c24682150966 0x20d40ff83210492 0xd54001830b1172 0xe641cb835f071e) (w 0xd8c245405b80ce 0xd141858a0f0bfa 0x5ae02d88b900ce 0x1434190849b00e1)))) (q (q (q (w 0x151c2a5853d09d2 0xe441b182ab055e 0xd14001830b12ba 0x16c0b588b900ce) (w 0x7f4118405b8d2a 0x5ae06686b080e3 0x19c1b1835f0695 0x8220ffc05b0ba2)) (q (w 0x184411a8455043a 0x65c02f4209832a 0x234048809304fa 0xd0c456420f8086) (w 0x16cc23983190ada 0x178a1a6c05b0006 0x15b4107857b0412 0xe5c2ca835500ea))) (q (q (w 0xe3c41a85230732 0x179c00185b30ba2 0x17641a6806703fe 0x15402f420980b6) (w 0x122e3d385dc869b 0x57224dc30b03d2 0xd144ae415d898e 0x82424d815c89bf)) (q (w 0x19c1aa81ff0bce 0x16c2e7805b0b2a 0x181c1b184de80b7 0x7fe34a806706be) (w 0x13543f1807f00d5 0x3cc0de83210036 0x13cc18580e10342 0x166413e84f880d7))))) (q (q (q (q (w 0x17cc13a833680ff 0x17f4246807f0846 0x594110407f8616 0x184411a845303c6) (w 0x1fc48640f3832a 0x20d41ae853700d6 0x7fc1a288b9071e 0x78e033835500b6)) (q (w 0x6940dd81fb1035 0xc8412b83b509aa 0x8c435e81ba8413 0x25e421d86a103f2) (w 0x14dc1aa830b0412 0x82603383451172 0x23c0248081026d 0x108c047c27d0122))) (q (q (w 0x12342cc82090be6 0x78c2fc80f30afa 0x149c0ff85fd06aa 0x14dc03583970732) (w 0x22e41c7883506ba 0x1fc033834500b6 0x14dc03581ff06aa 0x22e41c7883506ba)) (q (w 0x1fe033834500b6 0x243419040f38bde 0x25741c882af0aa2 0x1ac2a041e3868a) (w 0xd140f188cf0a8a 0x22e4035c30b01c2 0x19c0ff807f01e6 0x13f4060407f80b6)))) (q (q (q (w 0x22e41ca834a81e7 0x7fe033836300fe 0x62c2ae8a21089d 0x147c4a2854305a6) (w 0xabc2fc824f06ce 0x7a42f94209868a 0x824142826f02ba 0x17f426383ad05c6)) (q (w 0xe541aa859903fe 0x826033807f1172 0xe5403381ff00d5 0x16c10488b900fe) (w 0x12cc161805280b7 0x73423480c507b2 0x1a0c4ad88b50122 0x1a12033c1d9042a))) (q (q (w 0xfc006405b80b6 0x131c33a406b8082 0x7fe10089a280ff 0xa20f4c1e902b9) (w 0x119437e4209809e 0x43609b810d0846 0x114a110c38103d1 0x60411942578876)) (q (w 0x1e7c09b4275843e 0x3c21b3c27d0697 0x25843f1849b82c2 0x13e027800a89bf) (w 0x8e4274c251134d 0x13ce15582848473 0x115227cc1430371 0x504060450d8286)))))))) (q (q (q (q (q (q (q (w 0x194a0a0c1bd0376 0x5ac32941bd93ba 0x101c4ab865d049e 0xc02d85c50812) (w 0x237c32945238492 0x118c0cf85231066 0xc2e284090816 0x76402d85df0616)) (q (w 0x16c00185c50bbe 0x118c0d085f48007 0xc204830b0816 0x24dc1f6400380b6) (w 0xf12291c3f700b7 0x1f3a293c65b0f92 0x2622a0c0110032 0x134045454385be))) (q (q (w 0x152e1fb847c8a8f 0x65c2c786090ce5 0x15763d386628aa3 0x82c2a8811701ea) (w 0x186c0658683007e 0xbfc2dc45518b5e 0xc2c2a8469585fa 0x13443ed45518006)) (q (w 0x26c39746a1826e 0x854341861a8d4f 0x154400186770006 0x5cc0b681168aa3) (w 0x89430d84c3007e 0x7340e4820b08d2 0xc32c80cd0b5e 0x8540e645518aa2)))) (q (q (q (w 0x1aee21681368d07 0x7143d48749026d 0x46c08f81670426 0xef61de81cc838b) (w 0x1dda35ec8810aa1 0x110c13c46bf8e62 0x208432246cd87ee 0x93c32584170d9a)) (q (w 0x7e43d6824f121e 0x15440d981cd0416 0xa84345864a8e5f 0x82c35047498616) (w 0x1cbc05787488d43 0x171c26d472f8d7a 0x154a33dc67b0526 0x1b341054749807e))) (q (q (w 0x256a3cdc1cd0f5a 0x1e7e1058137035a 0x1e7c36683b30a4d 0x19943cd80af018a) (w 0x16c433a82f5136e 0x1cbc32783bb0f92 0x10d21d9c5510d7a 0x149e1e883cf057a)) (q (w 0x5a426146bd87f2 0x11d408f472f82da 0x5cc0b7807d097a 0x1cbc2a7803f022e) (w 0x73410581c908d2 0x1eb410886bd0366 0x32c2a7416f839a 0xecc2a8816f019a))))) (q (q (q (q (w 0xece49683ce82df 0xef235ec20b0399 0xae41d843bd8366 0x2122397c5d3095a) (w 0x2322219c3070866 0x10cc109879b844a 0x154434180c5014e 0x1b540e2479f82de)) (q (w 0x91c38241c5819a 0xfe406681c5007e 0x5bc2a883190f3e 0x3d40cb811882df) (w 0x6b40628136838b 0x82c2a8c1c7039a 0x10ec07583dc8e0b 0x1e7e20e89b281d7))) (q (q (w 0x1c9c2ed88210bb9 0xfdc26484828f53 0xd042f184170f52 0x176c00185e50bb2) (w 0x5bc2ed830b0542 0x276a241c16f0bce 0x28c2ee47a986be 0x227421b87f08f93)) (q (w 0x1ea412487c91142 0x22042ec85e305ea 0x5bc2f284830bce 0x22042f244838006) (w 0x1cfa3e4c00302de 0x13142a585e30c16 0x176400185e50906 0x1cfe0b785db0f92)))) (q (q (q (w 0x179439f83f90da5 0x5be0b784830006 0x1ab2241c8270639 0x5be001816f01f6) (w 0x1cfe22a82cd08a1 0x130a3e4c04d0051 0x98c34f47d9888a 0x1f8622089508fb7)) (q (w 0x1f9e32c829b07c5 0x1cb23f8c8810c95 0xf123fcc36d06fa 0x6d62318321036a) (w 0x105c12787310f1d 0x5bc403c2031007 0x1964404c0030ce6 0x204e26480030cee))) (q (q (w 0x152240dc0dd03a9 0x6ac134839109aa 0x268418583370d0a 0x1b403783370d0a) (w 0x80c0d0830b0376 0xc0b783bb0c32 0x18644ca87328723 0xe541c845498006)) (q (w 0xc33b80030bf6 0x6c36b48139026 0x204e2648812903f 0x243a413c24f121d) (w 0x204c26648338492 0x190c403864a907b 0x209e10188269087 0x9c41e3484782de)))))) (q (q (q (q (q (w 0x6843ad806d066e 0x22e407d88470be2 0xc2c0b7820306be 0x5bc4098843078f) (w 0x210e421816e90b3 0x22d648689991069 0xc82402c21d1009 0xc2c12781ab116a)) (q (w 0x23161858725116f 0x1c940b7861d116d 0x204c45bc64f0616 0x30a409c8590cb6) (w 0x3e2061c2bd007e 0x47c08d80f982ce 0x231e051855890b3 0x1a7a46fc859019e))) (q (q (w 0x24cc067882d052e 0x1dc36a88df0772 0x204c1fc81df0902 0xd6c3604481907a) (w 0xfd43e0435b86c6 0x20241c886588dab 0xc33b85fb0006 0x1a141c685488723)) (q (w 0xc2c3ad806d066e 0xe441af816f0406 0x22021c8c0030cee 0x2322a4c39103be) (w 0xeec42147c18106 0xfe40f94809908e 0xfe423e41f38c86 0x12040ef83c71027)))) (q (q (q (w 0xe4440481f30722 0x77c2a541f38902 0x7ce2a481f2878f 0x15260f98549116d) (w 0x77c2a488130cb5 0x7ce0f983910902 0x219a1c8c50b1349 0x3b44c7448185ae)) (q (w 0x152604d885681db 0x131c1a188ad0c35 0x202600181f30632 0x87410f8a010d81) (w 0x20b60d081ff0d3a 0x1932308c09b0c21 0x20f600181f3098e 0xc72421c6191189))) (q (q (w 0xe3c18584e9116a 0xc2c0d5806d071a 0x142c26f431d82de 0x92c27487a7134a) (w 0x3ec18581ab0da2 0xe341c780030c32 0x1a140018619063a 0xc40486cf107a)) (q (w 0x1b3e11683a489d3 0x1b460cc8197026d 0x1382404c9d30181 0x233c0f1483d89fe) (w 0x125c0b7830b0e4a 0x1514001861903e6 0x5bc18581ab121a 0x78e48d80030c32))))) (q (q (q (q (w 0x210e0b780031085 0x211e10e821f131d 0x78e342884303c5 0xc0a0f3c21d03cd) (w 0x574107842b044a 0x12341c083ad095a 0x19342d7861b007e 0xe040ae43038cb2)) (q (w 0x78c274830282bb 0x14920f1c00303e6 0xc72181c48d0b5e 0x78e00181e30c32) (w 0xc7a421c42d0d65 0xc2c181835503c6 0x1a1400184e903e6 0xc0e0f984c503c7))) (q (q (w 0x1042cc820f0aad 0x147e177851e89d3 0x115242bc341075d 0x121424148ad845a) (w 0xc2c12783b5036a 0x120e1e385f2836b 0x77c40981b50be1 0x7cc0f1816f0906)) (q (w 0x152c32244838606 0x190a45ac1df1102 0x6d40ef88811026 0x9f442648b5916a) (w 0x152c2d3879b049e 0x2614369479b83be 0x78c18181df0f36 0xc7433c479b83e6)))) (q (q (q (w 0x1e6c45a830b1172 0x5bc0f981e30606 0xc7c36181ba863b 0x120c0d0830b063a) (w 0x7cc246816f0606 0xc0e0d7888683e7 0xc7632288a30c85 0x219218fc2f70f5d)) (q (w 0x210c379448385b6 0x1b0e3e882250426 0x36239cc7cb0e71 0xdd4258479b829a) (w 0x123c1ba84b29087 0x1c941aa86aa910f 0x88e111876a8d57 0x22a35ac3810d69))) (q (q (w 0x1c3c13e415582aa 0xbae17583a28ed7 0x20b245ac0df0e85 0xc2c342838f071a) (w 0x124435d46859172 0x10ac1c484ac8923 0x20b621b88ec8d77 0x1aac424842d0cad)) (q (w 0x232411286f3042e 0x1dba10bc30b0b5a 0x10b4379482d905a 0x20b617a882c916f) (w 0x6d42e14217842e 0x10b42b785c10882 0x1c34183884906ea 0x23240ba86f304fa))))))) (q (q (q (q (q (q (w 0x85c2c9848d0ede 0x85e1a088d082eb 0x2445582631179 0x248a455c3f30156) (w 0x22ac0ae827d1086 0x110c220848d0d76 0x5761f983b904f2 0x190c2d1876b0d55)) (q (w 0xd041d848438616 0xe0425685d30572 0xc640ae848d1086 0x124425a415d82ea) (w 0x22c21d8c27d0962 0x22dc32144918702 0x111413e86ab1092 0xc2c2d1876f10ce))) (q (q (w 0x1dba248c491091a 0x12061a083af0902 0x5760ba815d0921 0x5720bac1911255) (w 0xb5c3fc415d898a 0x13141f183af0ede 0x20b42f143e38682 0xf8e1dd83e28923)) (q (w 0x176c24084c5042d 0x131424885d907c6 0x5760ae85b3091a 0x85e45084371255) (w 0x20321d8c3810761 0x123428943e38872 0x124605881b88903 0x144e259842d0695)))) (q (q (q (w 0x100a2e9c0a30cc5 0x146028814f009a 0x41218bc351062d 0x88432643518066) (w 0x8862d7866b0d0a 0xc0c30d801d0115 0x278420a888700fa 0x1ad4326834305ea)) (q (w 0xc6411086590772 0x12342f286730b96 0x760ae81e10bf6 0x16bc13e848d0845) (w 0xc2c2ae815d003a 0x5dc2d5401d82ba 0x8f4377415d80b2 0x8860d9870482ef))) (q (q (w 0x287211ec85b0aa1 0x10143cf423f847e 0xf8e20383e28607 0x137a0aec17102b9) (w 0x241074171800a 0x71c23788ae841f 0x19a201c215070e 0x102411f44df8702)) (q (w 0x15460c88216847f 0x10f22aec1df1275 0x85447c4115822a 0x1b0c3f34685891a) (w 0x13b2355c4c70b5e 0x183e45a87430c1e 0x732106c20d0fa5 0x84c09b86b302a2))))) (q (q (q (q (w 0x8341fe870f0366 0x11f60ee84c508fa 0x11f4359c4c50d85 0x1ad600e81dd0366) (w 0x162a377c2250fb1 0x1ad400e86590536 0x22c04a84c28537 0x210425380510882)) (q (w 0x1b0c21186850d42 0x16bc246831905ea 0x1ad42e586730322 0xa6c1dc801d042a) (w 0x1932028c6b50ba6 0xa6e00e805108fa 0xee41f9844104f1 0x74359829a88fb))) (q (q (w 0x146028864d0b46 0xa6e07381910201 0x252c048873912e9 0x142253c2150702) (w 0x7600e86b50d56 0x7cc32e81b50ca5 0x13140ef854b1026 0x14600e816f003a)) (q (w 0x6d620284090379 0x6f60c581810a39 0x7211ec2130479 0xc028866b03c6) (w 0x14623284b0803b 0x15da0f1c52f03cd 0x2f650181bf017a 0x1822a5c2fd0751)))) (q (q (q (w 0x18604180930e26 0x15de1b6837d120d 0x174e0a1813b08a9 0x83a0b4c169026d) (w 0x10c030420f807a 0x1a1627680bc80c3 0x14da042c08500bd 0xcd4306831112be)) (q (w 0x7e411688f88c1b 0x1ace17e89068d57 0xce235ac2f513c1 0x902361c1d5005e) (w 0x1c16130825b054a 0x1cea39cc52b04b1 0x1cee1c3848f062a 0x68405b80b10141))) (q (q (w 0x8940bc40a19172 0x110c07a819700aa 0x10c409b40b1811e 0xc4419a41f783ee) (w 0x133c27380728863 0x5c0dc47439172 0xc4c19a479f8e86 0x1f9e13887648fb3)) (q (w 0x2c23fcc7d90e85 0x1c4c1d4480d870e 0x1c4e19e8329062a 0x204e0c881950af1) (w 0x412420c033087d 0xde41d54843806e 0x77c475485b867a 0x221e0d086e690cf)))))) (q (q (q (q (q (w 0x2b4152831508e1 0x89438648ab8156 0x77c47f48af891a 0x22de40d83ec9163) (w 0x248a45ec3110cf1 0x13021b8c3710706 0x9ec1704383915e 0xb8619e83aa84f7)) (q (w 0x912462c3090f4d 0x10ac48342a5854a 0x273421f48cf895a 0x68c0d280191072) (w 0x1b9c2ba81bf08c2 0x2402405c0b71016 0x1d0440c48df806e 0x195c40585e28e83))) (q (q (w 0x66a405c1910c2a 0xbd43d5419b8292 0x238e22c86788f57 0x4042808013013d) (w 0x10ec07389b50a2e 0x8c40c581e6813f 0xc43d54231846a 0xfa40b3876112fe)) (q (w 0x170c221896d0dde 0x17241ca826704de 0x23142e143e980aa 0xa141248423065a) (w 0x9f420082f507d2 0x15e41c3859307b2 0x1724239848d05f6 0xfa61c3858a87b3)))) (q (q (q (w 0x208c3d5c98d06d1 0xd412987ce9047 0xe1c4a5867c918b 0x10e413986a491eb) (w 0x2dc51685748d4b 0xfa40fc85e31016 0x1eaa405c48d11ea 0x22e400e84970862)) (q (w 0xfa42f148f9873e 0xabc4f085738ae6 0x28241cf88f90566 0xccc23086e691f3) (w 0x23d440585e303f2 0xbd424683870b16 0x15ca230c3d911f2 0xaa617882ad0552))) (q (q (w 0x136a178c80b0c3d 0x1f9c46283330626 0x151417888ed05a2 0x125c1cf835506d2) (w 0xa4414688b9003a 0xa361ec846105ca 0x1b9c12981a500e5 0x7e42f18575084e)) (q (w 0x123424b88f507d2 0x1aac4e1822e834b 0x23b41c38437091a 0xe942ad81a50322) (w 0x26943d5851509d6 0xe3c45c801d092e 0xf641468a09071a 0x7e412685748523))))) (q (q (q (q (w 0xe1c2c585e311ea 0x10644f042f1891a 0xa461ec829105e2 0x13ac2ad82f50349) (w 0x22e400e89a50a2a 0xf64504838d071e 0xa44154828d0522 0xc4c19b41a587b2)) (q (w 0xa4617283a2851b 0x23c21b82250985 0x6442d283871256 0x195c17d858707b2) (w 0xffa0d2c1a5091a 0x2bc1e983d50772 0x11540838249082a 0xaa60c980370f5e))) (q (q (w 0x4da178c4cf0a55 0x1054216844f1136 0x250a1ecc48d0846 0xe8c4c082e50862) (w 0x22e400e84970742 0x1df42aa44278cce 0xbdc2c6808f00aa 0x1982230c5ad05c6)) (q (w 0x1634137808f0846 0x1ef41578037050a 0xe3423083a50f56 0x199c1c38427071e) (w 0x125c24685c90b5a 0x223c213c8b9003a 0x13ae21185c289b7 0x164c2bc826f011e)))) (q (q (q (w 0xacc15789e1050a 0x25e22adc355091a 0xe942ad87ab080e 0x22e400e849705ea) (w 0xbec26d838f071a 0x6941dd8427091a 0x187c13784ea884f 0x23c2e4848d05ea)) (q (w 0x26c2c98579070e 0xcc26744db884e 0xccc14480150626 0xda413489990a7e) (w 0x59c3b043698f56 0xee437e80310dde 0x1e9415786610516 0xe7c30f836904ce))) (q (q (w 0x49c33385ad072a 0x1182098c0550262 0x10c40984461870e 0x12341c3808f08c2) (w 0x7424b85ad0b1a 0x109c45c809b034a 0x10c41b4413189b6 0xbd41cf89e10566)) (q (w 0x1f7c45c801d092e 0x2302098c4db0262 0x170c3d385330612 0x164c2bc808f0846) (w 0x1d8a1b4c387091a 0x9bc2fc87a701ce 0x163404784230cc2 0x8ba267c48d0b5a)))))))))) (q (q (w 0x64447686ab0f72 0x12341c38369099e 0x109c04d81310736 0x1e7c36e4131834a) (w 0xda60ec823c834b 0x178a213c941011d 0x16321b4c5ad06d2 0x223c17b85ad084e)) (q (w 0xd541d182e30262 0x9a430644278742 0x17c021829c899f 0x23c02a81970ec2) (w 0x26c1c3858d0082 0x26dc3950b5a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(3,1769950938648330244),(5,119860593524869),(6,9664757776),(14,16979255381),(39,119860593008773),(40,1153060608063275196),(45,127558852821158),(48,1013395138041413765),(51,139102986346665),(53,11342520336),(56,68723637968928),(63,141302344679536),(66,6973661978618510819464),(71,1139531663682060433),(79,153826075036896165053637276562008182194217),(80,2150079035656319750811386629996548),(81,6912925781),(82,218259904036963),(88,9335092953768577482897),(92,17181819107),(94,262473816140686350512724017158),(95,10773132750418941878276),(96,10773348923201055662084),(97,76171071437356004128661637),(108,810742502202318980),(109,1026915284316102788),(112,391858251249393671),(116,6375989316),(117,508963389318815791),(118,17614360195764928077432756408097587204),(119,10846928735012546469897),(120,10847144907794660253702),(121,14315123785353289572356),(123,11678318759),(124,15436488871),(129,563005485268787285),(133,9187550532977523703905),(134,8523287577046157697186),(137,463909248687333417),(138,33551602663459632861003820),(146,1035947774888738918),(150,20771337609745775726571586984662646828),(152,9335011860384760733783),(153,56628540153875),(154,563003284902903825),(155,102266259734690),(158,68726255132717),(160,88255274419400942389723140),(163,97318457376933),(170,130304745775258),(174,127008761045135),(180,860289795288826018),(181,1040457421158785193),(183,92914571714612),(184,1324114369231257619),(186,62129789739049),(187,32039670540121858879045636),(196,32988368994321),(205,103915728519336),(210,25389656068923177734127622),(213,5839142919),(215,12081062043),(217,12349513891),(218,15301697621),(219,76170886956420413016080517),(222,1842034377115516977),(226,70126220762169095992148113),(241,1463728157239992364),(243,1819512527802261548),(244,1139537714419040418),(245,262474118076930293647676858374),(248,1135011022027194523),(249,92915846799445),(250,13429788191944442740780),(251,5132068671379934140420398895186082),(255,55528894382125),(260,923345686757441669),(261,103915996954786),(262,139100771778741),(263,1139531663346376837),(265,1139514621721690274),(267,9187519006122944766000),(272,101167217885353),(273,12819202210),(280,14905478176593353826336),(283,1081411),(284,32039855016569794759639046),(285,6308945987),(286,9334881263145949929634),(287,3689794720588882346055),(288,13221773444),(289,13355991172),(290,14161297540),(291,1859716),(299,508963388110798895),(300,11953940565911115702276),(305,116561924366468),(306,125358017388676),(314,62126098341920),(315,12027736550504854511622),(316,1121527164670107874),(317,1071983169111711886),(318,139100905914530),(319,119860593524790),(326,5839044627),(327,563000534983155748),(328,53332622827552),(329,15053020595190753755202),(331,13758644356),(333,508963386433019940),(334,13892862084),(336,563005485268770898),(337,14698168452),(338,981900731069595780),(340,74961850181559632980680721),(359,2028404387190916764624879892971526),(365,1958087),(367,16040902799),(368,140752589652181),(373,436900846203306001),(376,1463706163987136516),(377,2150158270771006118244576951386156),(381,1139548152262303761),(385,309519165997544756919495245870),(386,15034097808),(387,139104932700348),(395,14228807835),(398,77380439942792452984569952),(399,53330877685777),(420,441403896880578610),(421,990895283792871586),(422,792729751416569992),(424,26391030841351),(429,2535563671855448907461402672087084),(435,1139531663682142370),(436,1139506374578667572),(440,9335061429123894853728),(449,1153060608801472674),(456,89162190343223924555874370),(457,1576312102623821902),(467,68725986926624),(472,9445872502354197463202),(473,70126147164364328347664516),(475,722989929860829607499663720452),(478,1153060605177274532),(483,140754200354985),(484,633901773896644844117984641221),(492,76473302887773652504158288),(497,279808000370424893023302664236),(498,60480052420678),(499,60480052453446),(500,139103523479733),(513,139102516609205),(518,508950742586228783),(519,17614238573116594006839822205619388460),(520,33538796068897),(521,14610298722576773791788),(529,16779108527),(530,13429734148748914294828),(531,76472416948589583103877152),(532,1648379043718479918),(536,6308978775),(537,1139547610224754860),(538,138554371571884),(542,1648378493358686254),(543,1823994134176776196),(547,563000534513369133),(560,1139527811230081105),(574,136904701681871),(576,139103523537084),(577,1076487869794369704),(581,1035926876180856884),(584,270245118056177705),(589,10847144917140509089798),(595,1139536065151279272),(596,1035953265332379730),(597,90713736257586),(613,16980582625),(615,279806489139381418888155119620),(616,138000387637410),(617,1751958533056086060),(618,1787965337157812228),(619,13892968602),(620,1769972931565568044),(621,9335011860933912567841),(622,486444291267928132),(623,139103321890985),(625,3252489),(626,3318025),(628,1139531663346376758),(630,1819512527668027438),(631,3318037),(632,3350805),(633,51132458647620),(636,490925348289396781),(637,3318049),(639,3219749),(640,3252517),(641,563003834994483255),(643,3350821),(645,3252519),(646,508950741579571237),(648,3350823),(649,76473782494107423640764578),(650,14352044320389790793794),(651,1783483730447679532),(652,14499618272979467206722),(653,1819512527466643500),(654,1842030525603495980),(655,2515298597341762042045660530327618),(656,14942340130748496445506),(657,1121523315976249510),(658,1153060609606779042),(659,9298203974172413362340),(660,62128916897829),(662,3252549),(663,3318085),(665,11275370536),(666,224307217989731),(667,14610298737421724516418),(668,10773389486384832880644),(669,1837536825943212090),(670,3318111),(672,62128916701189),(673,131407076114586),(675,103365704106117),(676,6510329873),(677,1013430876934627473),(678,1081451),(679,15301902436),(680,9187519006122944765993),(681,16912515196),(682,1081456),(683,1081398),(684,15436120166),(686,1153058409375604905),(687,192420978090061),(691,15033466976),(694,12080676916),(695,981897982156013608),(696,69218973125751846554542140),(699,9335065932723455115348),(703,1135026966690889852),(709,139103523537077),(715,136903493566660),(718,8412544059460740776073),(725,1071983720075477158),(732,1117012568181407864),(739,56630687752199),(745,62127776047141),(752,56631426015279),(756,9445872501804106449109),(763,279256165937225769),(768,14228160596),(770,1081430),(772,68727060865041),(773,1035926876180766772),(775,18777495625963761244252174157982351364),(776,62128917037073),(777,828761849185247365),(779,990910679572824196),(781,16644079736),(783,8117526710835718258758),(789,50583239294981),(797,119989023840511190087385094),(804,55531511914532),(810,62126568210473),(815,53330475032593),(820,17614319690372888063741565640026431525),(822,563012082606710825),(824,62128782958640),(828,56631157776466),(829,144296839352540226358780054595468219531268),(830,1139548160517644476),(831,1139548160517644349),(832,101167217877125),(833,139100570427556),(834,1000287592003346619396503273478),(835,11611185306),(836,563009333223923780),(837,563012082606972964),(838,108313439240333),(839,56629546901542),(840,6912983127),(841,17181819091),(842,9150598490336890331256),(843,6308945971),(844,138003475005653),(845,9445872506202152960213),(846,4161200181),(847,9298203974172413624516),(848,99517480665250),(849,139104932954332),(850,508963389520404559),(851,6510313489),(852,2535563673064743729522496907083842),(853,76473782453516195873660961),(854,101712879058984),(855,139104932921560),(856,1040457421158686884),(857,68010121088617062100770900),(858,62129655521321),(859,68725651431484),(860,30240126828564),(861,1153060609606852813),(862,828761848916770978),(863,4612194984565687418948),(864,262470492037476332793191841836),(865,423386197420032007),(866,62129655521328),(867,1153060609606820021),(868,55531042127892),(869,101710597357608),(870,1121523315976298665),(871,436899746759024689),(872,837766848812695697),(873,139104932921528),(874,1071983720276738217),(875,382843355748802580),(876,936844941103079560),(877,563012082607030325),(878,32989040254996),(879,120958896939153),(880,136904768684213),(881,1121512867863625780),(882,136901613240372),(883,454896551270432809),(884,13540387581146570522690),(885,13221101638),(886,17181941998),(887,16778911919),(888,8412706192896019570856),(889,140749166706850),(890,563009333827960868),(891,77682818922115706626941092),(892,130299711848496),(893,117112082825309),(894,69823804902881143901438114),(895,8412697201091874013390),(896,32989040255012),(897,563012082606768164),(898,1031444175731146949),(899,101167217918013),(900,495452588020785190),(901,1152978134153748521),(902,77380587633858430155210914),(903,140754468790447),(904,62129655119889),(905,1013430876732792965),(906,68723033915412),(907,125352715067446),(908,62128917282848),(909,1687751),(910,68723033899040),(911,62128917102600),(912,68727664943149),(913,563017031214342189),(914,55531511914578),(915,1026919676791791668),(916,125350030385206),(917,563017029805252677),(918,981897982156111924),(919,77380587633862830483800280),(920,67627213692996),(921,563000536661000252),(922,55531042111558),(923,141303955292272),(924,14315123807345938309124),(925,16980336853),(926,14765744338),(927,62129655373872),(928,4058770141607484596265),(929,378313914779222020),(930,101167217918125),(931,120958896709765),(932,138549807620220),(933,436895898602676292),(934,3691421734),(935,5570486310),(936,101167216959525),(937,8560320698775009263749),(938,5839044659),(939,120958896939173),(940,68727664902197),(941,563000534983155732),(942,1031445275444158597),(943,1949883),(946,508960088904769543),(947,936828446616682629),(948,936857034120347781),(949,1153060608331456674),(950,136904768659640),(951,16980582638),(952,62126433837088),(953,14765744316),(954,13503525628093758308430),(955,563017031214735452),(956,136904768659625),(957,32988100558865),(958,114358941237381),(959,130300517253180),(960,137997098647612),(961,563012082338537504),(962,53332488618001),(963,972878686729945221),(964,62128917282833),(965,67627347927110),(966,140752589643992),(967,563017031214735420),(968,1071983720074371111),(969,563012082606833700),(970,1121523316177961144),(971,62126970511368),(972,62126970707985),(973,851279296895164548),(974,846777897163235461),(976,12819169447),(977,126458065109075),(979,6912925778),(980,563003285574426692),(981,307041169708493863709275947074),(982,124806919266468),(984,60480052453414),(985,1031425481885761669),(986,140754266480703),(987,16778772591),(989,120958896873605),(990,53331481591816),(991,56631627538470),(992,14765744268),(993,972894631594369157),(994,17180876855),(995,3691372576),(996,882800645727387781),(997,125355601207437),(998,12483723443),(999,62128917086216),(1000,17181941950),(1001,103366643876021),(1002,123314603042287727034376258),(1003,508967237811044429),(1004,6308945939),(1005,76170886956420412948971652),(1006,17181917295),(1007,7584178217),(1008,139103724904655),(1009,4161200147),(1010,53332421550148),(1012,5570543671),(1013,463924642386993193),(1014,68726255394893),(1015,30239925542919),(1016,136901546606688),(1017,792728651904958600),(1018,7584178256),(1019,563012082607079492),(1020,3468379745205874638852),(1021,1026941675615436988),(1022,8389484636),(1023,882795696649994373),(1024,8389361723),(1025,563012082606972988),(1026,262470492037476332793527459884),(1027,563012082606972981),(1028,262473513614020486333089488900),(1030,9335092949920286785681),(1031,3691388975),(1032,68725651120160),(1033,92368641335345),(1034,68725181653069),(1035,463926291117498400),(1036,59380540940324),(1037,11207630898),(1038,56631426277455),(1039,3136216737647807332357),(1040,59380540940356),(1041,2515281264669944078224985598476324),(1042,67623992074276),(1043,563005485268770869),(1044,563009333827764284),(1045,53331616120840),(1046,1139547602506489897),(1047,1026940575633997924),(1048,1135044561695670462),(1049,887277852578979900),(1050,123314344747336099095494722),(1051,68725584339004),(1052,1819512527466668073),(1053,119860593524822),(1054,2400521),(1055,15973769406),(1056,14942159959821339664388),(1057,26391030841361),(1058,1026939476592181380),(1059,262463237929061735117369688068),(1060,139104932954300),(1061,110620881945344067928195118),(1062,9335174000965120073796),(1063,563012082606932016),(1064,137452846637246),(1065,123159329734855),(1066,16980385982),(1067,140754200305872),(1068,8560325179281939660936),(1069,140754468741333),(1070,138001058799780),(1071,563012082607071317),(1072,68726725247067),(1073,68722698330144),(1074,1044962122311188648),(1075,136904701575337),(1076,120960037912721),(1077,140754267521199),(1078,110620808023233943598080039),(1079,53331616104480),(1080,68726255534157),(1081,463924644199129120),(1082,56628540227631),(1083,56628540227591),(1084,56631426162767),(1085,13355319364),(1086,1765472634030112814),(1087,88255311515560969450618884),(1088,16711950520),(1089,563012083211083824),(1090,7584186385),(1091,454896551404675113),(1092,563012082606833724),(1093,1712327),(1094,55531042029576),(1095,62128917299232),(1096,118759605018757),(1097,92368708640808),(1098,62129319985231),(1099,8412544059460740776068),(1100,463922444504588329),(1102,1121526065091354820),(1103,756696556351094920),(1104,1121527164602982497),(1105,1153058409308528824),(1106,55531914567716),(1107,140750240489647),(1108,563012082338471968),(1109,1126017018657079459),(1110,508966136889974817),(1111,1153060607593275554),(1112,140754200207529),(1113,123709823819986),(1114,4169419054460850004009),(1115,8560329705973256478770),(1116,67),(1117,14026326084),(1118,56631157809239),(1119,1040455772629680294),(1121,136901815607474),(1123,126452696277077),(1124,16980582590),(1125,118761551708365),(1126,68723637919776),(1127,5192923331761019356561456697557076),(1128,1153058409308528856),(1129,1013428677710028996),(1130,136904768757976),(1131,4612240016713468903485),(1132,1130540411641463015),(1133,567041827846159105529970335794),(1134,139103322210520),(1135,2751758353),(1136,16913375373),(1137,67626878091351),(1138,140751515803838),(1139,7584202769),(1140,140754200232117),(1141,1121523315305283753),(1142,62129789599785),(1143,68726725247029),(1144,68723033915428),(1145,1062977070777794597),(1146,1139548159980773564),(1147,91812442480648),(1150,139104932790456),(1151,140754200207544),(1153,139104060448981),(1154,98967322140813),(1155,981901280825409620),(1156,15053034108739421585474),(1157,71335183677961894102401192),(1158,15089819494550180372486),(1159,563003285440069692),(1160,139103322136766),(1162,119860593524848),(1164,8449626711987856973988),(1166,1837536825943253050),(1167,138551150149807),(1168,391858251249369095),(1169,1008926177124515936),(1170,116010826244260),(1172,17181425775),(1173,62129789739056),(1175,16711950517),(1178,277332120402534598015944507438),(1180,131399223705680),(1182,15906668685),(1183,138003474981060),(1184,114360954724497),(1188,68727060406304),(1189,130307430514876),(1190,56628540252201),(1191,55531511930965),(1192,16980492513),(1193,56628540227625),(1194,33539064520742),(1195,60480052543575),(1196,60480052568151),(1198,32040076422541273222185026),(1199,62129185644621),(1200,3691298835),(1202,1648378493358686247),(1204,88255274414892394825711620),(1205,14315123789751604518916),(1206,1044962120431952038),(1207,1157556511042060466),(1209,563003286044188752),(1211,62127776063527),(1212,2515298598550835422096582739853378),(1215,124809335447748),(1216,53332622811168),(1217,136903760986196),(1219,17946728128607861300258957993254961196),(1220,136903761199188),(1221,252559716987521837668862312452),(1224,6789194545579406164113),(1228,53332153065540),(1229,454892702778335252),(1230,15906603181),(1231,262472305979671137239970709570),(1234,119687567288493311217205314),(1236,118760477753477),(1237,563003286044237904),(1238,1463728156904374316),(1239,454892702644117512),(1240,463904850171043881),(1242,463901001410486280),(1243,56630687957060),(1244,55531914371117),(1245,60480052510807),(1246,34088820334630),(1247,121502545084448),(1251,463926292795285545),(1252,68723637919792),(1253,454917444944371744),(1255,1842030525804879918),(1256,309517049676330112222436499502),(1257,1319612968828518444),(1258,68726725238869),(1259,62128917299292),(1261,50583374045252),(1263,17613609726801645310645872814238875652),(1264,62129655382057),(1265,508950742519177263),(1266,68726725271643),(1267,1010196855158174857030877593632),(1268,68726724976693),(1269,68726724984891),(1270,563012082741321813),(1271,68727060545581),(1272,508967236401504301),(1273,436895898468458528),(1274,2292174755704676234238832587186220),(1275,990910679572619397),(1276,60480388161616),(1279,8389484597),(1283,8389492795),(1285,26391030702085),(1290,62129655373895),(1295,16912310325),(1297,119688268305299409180672066),(1303,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752600,get4 s2752600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aaa275c5410e85 0xe7c1aa86dd091a 0x15ec058860a8a7f 0x14fc2a0c0670b2a) (w 0x7430f827109d6 0xbd41cf83550fb2 0x109c04d813109b6 0x13a6274857c89d7)) (q (w 0x26c17a839f06aa 0x4c427584db0262 0xe1c0334427884e 0x3229fc5e309d7) (w 0x2405380a91322 0x101c4ac865c801b 0x87c10e81ea8ab7 0x6ac2b9c69d03aa))) (q (q (w 0x1eac4e5845d076a 0x6841c6838f03fe 0x9bc3284575874a 0x161c157880d050a) (w 0x169432b82fb0f56 0x3ec00e84970aea 0xe341c788b90262 0x15d61d2848d084e)) (q (w 0x1836202840713f1 0xbd423045758aea 0x21f22bac57508c3 0x25643df851902c6) (w 0x13940f347618ab6 0x6ac0c5803903a6 0x257c009845f08aa 0x1eac3de89cb0566)))) (q (q (q (w 0x22e400e84971046 0xbd41d2838d071e 0x14fc17a82fb0fea 0x4c4213857501f6) (w 0x13ac2ed4763891a 0x15d409887630f3f 0xa1400a82588aeb 0x25940ea42598512)) (q (w 0x158c4bc825904de 0xe3c4d285190a5a 0xfb23b1c2f5071a 0x198406e83b907ea) (w 0xa14133826f03aa 0xe3c33387ab055e 0x1e961d281a1071a 0x1a742b1821d09b1))) (q (q (w 0x6040c5826f087a 0xabc2278455050a 0x6841c787630566 0xeec1d287a50fea) (w 0x22e400e849708c2 0x118609884270aea 0x198437b826f0dd5 0x3340ec8423077a)) (q (w 0x1bde24685e306d2 0x1eac15785410509 0xd5445c801d092e 0x1bdc17d87f5074a) (w 0xe3c1c6857508c2 0x15062468131084e 0xda42c6806b0db1 0x150417182f505ee))))) (q (q (q (q (w 0x3ba035c13108c2 0x10ec14489cb0722 0x9bc4ac87bf076a 0x22e42ad85f305ea) (w 0x1664047857c81df 0xbd41d2835505ef 0x4c407d80ef0846 0x123417d806b084e)) (q (w 0x3be03585f90be2 0xda612c852d1349 0xbda1c8c285055e 0x9bc24685f30846) (w 0xe943fa83550722 0xeec45c801d05f6 0x109c2fc82f5091a 0x1352035c06b01de))) (q (q (w 0x94c12689a5051a 0x3be13785c7050a 0x142421b87d70a31 0x58410d80f10986) (w 0x1fd413881d503a6 0x14840f3869c81e3 0x3bc0788285049a 0x3ec0ff84db0fea)) (q (w 0xe341c788b90262 0x1234213806b0736 0x21426b42f78342 0x23c4178055032e) (w 0xe1c39d88f50082 0x1d8c153809b0b0e 0xbdc32985a50cae 0x4c400e84970342)))) (q (q (q (w 0x123403584271172 0xa2c00983c4810b 0x3c426a845f04a6 0x3c6285817104e2) (w 0xbde0d5802b0e9d 0xa1414482530072 0x3c645c84e301e2 0x15944d284190ee9)) (q (w 0x14fc3fa80ef01e2 0xe341c788b901f6 0x4c4213848d0736 0x1e7c042806b0136) (w 0x1d0a042c131010a 0x3c613785c7051a 0xe4270828d000d 0xe4613388b6851b))) (q (q (w 0x3c401c883d0281 0x171c1428289002a 0x5e20a0c1a104de 0x1540cb84451036) (w 0xa9c0478125044a 0x19743b183870e76 0x125c33085a70b12 0x1632092c8b9003a)) (q (w 0xf3405383d9101a 0xe4414282490d62 0x50409283b907ea 0x3ec00e81a10136) (w 0x109c035839b0262 0xa32042c0850776 0x171c1428289002a 0x1772092c8b904de)))))) (q (q (q (q (q (w 0x19c2ca857b0162 0x21404d8125070e 0x1ac1cd813101f6 0xe1c2744067884e) (w 0x19c03581310136 0x1484276823080cf 0x21615987aa80d7 0xf32058c1a10349)) (q (w 0x4c618082b9056a 0x9bc0a0c0e70d1d 0x16fc03385ef034b 0x216c146c0670c8a) (w 0x1cba146c28d098e 0xa9e1bc848d098e 0xe4626388af1221 0x1e9a1e2c3150e79))) (q (q (w 0x112c09243d98fd2 0x257c1494427832a 0x8743d3851d0622 0x8bc0fc88f488c3) (w 0x22e44ac842708c2 0x192c07586a50c8e 0x190c0d081ff076a 0x1762075c0fb00ce)) (q (w 0x19c24680eb09d6 0x3ae14680670bde 0x109e0f38877087d 0x3ac230c33d054d) (w 0x6e400b80f081d7 0x1612078c1a10dba 0x1c441b382e31282 0x19f420a842d08aa)))) (q (q (q (w 0xe1c07881f9044e 0x17bc03385a3003a 0x17ba078c48d00ce 0x19c32580f107b2) (w 0xb82078c28d01d6 0x3c4113c379098e 0xcb4130856681e3 0x11a423786ef06e2)) (q (w 0x3340ec81c9047a 0x3ac07885a30bb2 0x3ae1138067051a 0x3ac03382270c89) (w 0x23d4211827c81d7 0x3ac033848d0b46 0x8f6267833881e3 0x144a078c46101e1))) (q (q (w 0x12342d1842304fa 0xe1c03380eb01e2 0x3ae1e581ca80cf 0x3c606b826107a5) (w 0x1b9a033c22700cd 0x68424688f503f2 0x179403386590bf6 0x89e03385cb07d2)) (q (w 0xe1c113833f0bd1 0xe2a113c227098a 0xbd4306428d869e 0x2dc45242e18cce) (w 0xdc61af84a2869f 0x7e41e5c09b0ef5 0x102420383dc87d3 0x102420383da88c3))))) (q (q (q (q (w 0x133e06f89de8813 0x22e426a8a230e85 0x68405081b889b7 0xb2c22e833289c7) (w 0x94419044e990f2 0x14261b683aa89d7 0x105421b844f0c59 0xcf42cf84ad0706)) (q (w 0xeb4171848f0a12 0x742eb438386da 0x74300448f8baa 0x93c410450b80ce) (w 0x20ec00e89068a27 0xf161b983c48a7f 0x12ca2a0c1e7045d 0x81c248455b891a))) (q (q (w 0x15961ac82928923 0x17aa2bac21b10a9 0xaa22ccc5ed003a 0x15840fa42a985f2) (w 0x13141e341f58a3a 0x17a61f983d08b3f 0x183624484870605 0xf9a32ec7b71255)) (q (w 0x21c4360468f8fba 0x7403386228d63 0xd3c22e86c88db3 0x175c033848e869f) (w 0x2164020819c8def 0x2a405381290232 0x6540064119825e 0xfcc293400d82f6)))) (q (q (q (w 0x4a424b866d0b4a 0x4be2d680ad014e 0x1c020cec1dd0365 0x26c42b641b38406) (w 0x149e00485af033a 0x1cbe137892907c1 0xc0c33d8361093d 0x19e438f838d006a)) (q (w 0x10e422b845d0b46 0x25841f083df0992 0x23242d8826f0e5e 0x149c10d821f043a) (w 0x16b42d4859b01ce 0x1b121f0c5af0b42 0x13242604527882e 0x256421b85270b46))) (q (q (w 0x86c46485b10436 0x22c4300467b8b5a 0x27242d8801d098a 0x4641fc854f0cf6) (w 0xf842c981df001a 0x16b40ce856d0b42 0x155c2d7800907ae 0x2a4291400d8012)) (q (w 0xfcc3574119815a 0x74300833f044e 0x464299812f0b62 0x6742b6800d0b4e) (w 0x3600485af0b42 0x169c05680a900b5 0x80c0e5859480b7 0x2ae05380ab03f2))))))) (q (q (q (q (q (q (w 0x7440ad83030b59 0x130c10d822f0aae 0x129422d8485090e 0x16c42cd88010946) (w 0xcca08cc0090a16 0x13ca097c311068a 0x4f44fa415b855e 0x164c1fa854f0b5a)) (q (w 0x166c29080091072 0x113412c413d8b52 0x4f44f58555082e 0x14b400180ab045e) (w 0x4bc2cd815b0a6e 0x2b42d383f104ce 0x2428585b10152 0x8742ab419d8b52))) (q (q (w 0xe644ae43e18012 0xb1c2d4859b0672 0x6741f0813d046a 0x99c08c812f02b6) (w 0x169c05680a907e2 0x2428585b10156 0x16842d5805b058e 0x2a62d380ad0152)) (q (w 0x164c20b83f50b49 0x22aa08cc8ed089e 0xf4c382825b0926 0x14cc0c88451082a) (w 0x2b4053800907ea 0x27ac243813c833b 0x153c20b878f08a2 0x46417782e7033a)))) (q (q (q (w 0x10dc00484410b5a 0xc2d886010156 0x16c05485a10a16 0x129202dc5a70012) (w 0xf3a054c32f06aa 0x155208cc0ad014e 0x2428585b1082e 0x128422c87a6827b)) (q (w 0x142c2d880ab027a 0x96c21a413d8012 0x169408c83d1033b 0x2b40538129027a) (w 0x2428580030c02 0x96417a895c8233 0x14542b4852b0852 0xccc0b182d30a42))) (q (q (w 0x121c0ad895707be 0x1284252845708b2 0xc13785a90b36 0x4a6004850b0b62) (w 0xea209ec4490aa9 0xd541cb85a3067a 0x115c22e84a30666 0x92414282e307b6)) (q (w 0x2ac094841507a6 0x18042d280ad014e 0x2428585b10006 0x924142813d04de) (w 0x1694094841507a6 0x2ac13780ad014e 0x3402d850b0b62 0xeec1fd40a78012))))) (q (q (q (q (w 0xf5c2398119014e 0x2a2006c00d00b6 0x99202dc249077e 0x10ac4a540a79196) (w 0x18ea054c3890966 0x3430240ab80da 0x107434440098012 0xd64430400d8496)) (q (w 0x4661bd832e815b 0xeaa094c2b70755 0xc6c252413d86f6 0x361b1800c84cb) (w 0x20921b1c37b064d 0xf6e39182070176 0x18021efc4c90755 0x9140d8816f0b2e))) (q (q (w 0xa5c14e883b0482 0x165a1f0c0090546 0x24226c2450482 0x105c44e882e89e7) (w 0x24bc491459b882a 0x154c2cd849f06be 0x13cc30082410a7e 0x241518297053a)) (q (w 0xfcc2a7824f0e62 0x904123859b10ca 0x14fc2a983e10486 0x2414e82970546) (w 0x20ec46384f30c02 0xa7415184f30c02 0x14ca121c009052e 0x5343ab43e183e6)))) (q (q (q (w 0x153433683e089e7 0xa7441d801d0aa6 0xf8600482a3052e 0x1a7c1f987a70ab1) (w 0x741858241048e 0xa8c14b829d1076 0xf842a7459b8012 0x90e121856d0b36)) (q (w 0x18021f0c3f70ef1 0x90e0048243089a 0x113618889e50665 0xd64491833d065d) (w 0xcf41b1459b86aa 0xbd41c6839e86c7 0x166c1b189230b4f 0xc30082450482))) (q (q (w 0xa7441d850b0aa6 0x186c00482a3052e 0x25dc08043638486 0x794299830302fe) (w 0x8fc2ac846307ea 0x2bc12c826f0662 0x269434f83d30a5a 0x20bc20a841d071e)) (q (w 0x1ddc251849f073e 0x90411b854d048e 0x20ec28585530006 0x241518297053a) (w 0xbd41b182430c36 0x180412282410df6 0xa5c14e883b0006 0x90c30d80090546)))))) (q (q (q (q (q (w 0x248c19e832683cb 0xc300824503ca 0xa7441d82430c36 0x2412082a3052e) (w 0x18040f2892306f6 0xa5c14e883b0006 0x90c30d80090546 0x20bc25583d283cb)) (q (w 0x91c2528415082e 0x154c0f2845b0482 0x20ec121861b0a16 0x241518297053a) (w 0x186c28585530406 0xa5c14e883b0486 0x462193c0090546 0x12644564119867a))) (q (q (w 0xf4c06986a086c7 0x105c306882f02b2 0xe3c1b184a5082a 0x248c17a83a5073e) (w 0xc9c2b6832b067a 0x9141208237048e 0x154c0f280030c02 0x20ec121861b0a16)) (q (w 0x241518297053a 0x186c00186010df6 0xa5c14e883b0486 0x2412082450546) (w 0x8de22c833683cb 0x1c92121c4c70a11 0x302122c49f08b2 0x68c0dc81bb00de)))) (q (q (q (w 0xec30241a383f6 0xa5e01f8604848f 0xa761da85e1102d 0x119c15e83c908f5) (w 0xa8e194832f0d36 0x29e19f80a70b2d 0x17a193c3610749 0x27221b1c06505b2)) (q (w 0x116c3c743c98322 0x142620b88188957 0x142e1c283730015 0x4fe0a2813f0469) (w 0x7c604681f10121 0x147a2a6c0ff03a9 0xee42f4451f85ce 0x166e1b983288ab3))) (q (q (w 0x1ffa2d4c45711ad 0x26a419545ab84c2 0x1f401082408b5b 0x96c46942418232) (w 0x17a639285da8bc3 0x15ea09ec3410279 0x215c17e87270f32 0x178c1bf836f0e5a)) (q (w 0x175423988810d5a 0x4f61a083ab027a 0x18ee17f82fd0e59 0x18ea33dc1911085) (w 0x39c33d857b0f1a 0x173c42b88d10bba 0xfe42ae467b8682 0x1a6c33d85b28d37))))) (q (q (q (q (w 0xd0446a467b8bc6 0x136427b809c8d37 0x19ee264867a8d3f 0x4f2362c71b10c9) (w 0x15ea09ec67b0992 0xb7416a87670d4e 0x227c22083ee8cf7 0x1bec18f857a8df7)) (q (w 0x1cb433d85b30bb2 0xd541b98249004a 0x1764194832b1196 0xcfc2b68867027a) (w 0x42a18fc76d00ea 0xc7c235886505b6 0xcfc433813d0bb2 0x1df43c4857a85b7))) (q (q (w 0xd5438d82dd05aa 0xc7e2f1813d0bb2 0x24e41f887a10985 0x89c2f38417063e) (w 0xcac2eb846708d6 0x176c2b6833f10ce 0xb6c2f182f507e6 0x113a18fc13d0bb2)) (q (w 0x2e41f8467b882e 0x11dc37dc89f0173 0x15b4012802100fa 0x10dc2d987990af6) (w 0x175c11385e70cf6 0xc7c124833f10ce 0x178c09e85d905ea 0x8616d83f30bb6)))) (q (q (q (w 0x1c6c42982dd0ef9 0x4f43cc857b0042 0x178c19f88670b66 0x15b418f825d0492) (w 0x1e8443d83f08043 0x97439684410986 0x119c23583150492 0xbd40108329065e)) (q (w 0x1764433856d0bc6 0x122a010c33f027a 0xb6e01085d70612 0xb6c19582491041) (w 0x105c01085dd067e 0x176441686ac85b7 0x1314239813d11fe 0x179a16ec5e30bce))) (q (q (w 0x176216ec2dd091e 0x30c1e8431f827a 0x133a061c0cf079e 0x6c21f43f1834e) (w 0x61e0c384548917 0x165a247c03b0ad9 0xc2eb472388d6 0x1cb41b585d50e4f)) (q (w 0xaa42ed472f856e 0x41c3cb8455077e 0x11cc2d98193006e 0x63435841938bc6) (w 0x115c24384890306 0x60e20b877708aa 0x17440c186d50bb5 0xb5c16382e30bbe)))))))) (q (q (q (q (q (q (q (w 0x64c17e857b05aa 0xb8c39782fd0af6 0x1bdc2f385e306aa 0x1b443f9810c8307) (w 0x636021856c821b 0x4340c684cd0df5 0xb5c23985950ebe 0xc04182848f05b2)) (q (w 0x1bdc15b818310a6 0x60e2a184c2821b 0x3bc0bd809f11d9 0x86c02f89ef024a) (w 0x1cb416c88e5031a 0x13342bd83c5091e 0x17441ca839f0f0a 0x11cc15b82e30bbe))) (q (q (w 0x20042eb80030baa 0x179c1aa810d0bba 0x176204fc5cf0dee 0xc2ea809f06f6) (w 0x179204fc5e30bae 0xc02077c09f063e 0x4360778395056e 0x7cc2d9418d853e)) (q (w 0x3bc17189be8327 0x5be0b785b285b3 0x176c13086930b2d 0xb5c2f1856d05b6) (w 0xe540c6838b0e5a 0xb7424b82b701de 0x1c8a0c6c09f0bca 0x15b42ed81b704c2)))) (q (q (q (w 0x123c03e847705b6 0xb6404d857b067e 0x43414f838b0bc6 0x179416e8497056e) (w 0x6340778395013e 0x115436784a4813f 0x4361e285d481df 0xa20c6c24b0e95)) (q (w 0xdcc3e041b7818e 0x15b40db813685b3 0x19402f82b500aa 0x165404680810da2) (w 0x123429241b78096 0x9415f826285b7 0xafe0ef85cc84c7 0x5a2247c2c909d1))) (q (q (w 0x12420b4c1ef0292 0x1d82274c72108b6 0x214438d452587ae 0x196c4e386648a87) (w 0x16562e6875310ca 0xcac470807b0051 0x1654200826101e2 0x11b423781c10a86)) (q (w 0x1ee033847308d2 0x11e12e80470589 0x19020e0c4730801 0x1552162c6310006) (w 0x125437e41e583ca 0x165606989188aab 0x165e2dd801d0b79 0x19d42e681750c9d))))) (q (q (q (q (w 0x1a4e38283cc82eb 0x1ac62ea87270bc9 0x1b3e317801d0c7d 0x15ba26ec24f09b9) (w 0xe8a1bbc36b06ee 0x4b64c083a1025a 0x126e0e9849b03a9 0x1b561c084c705b5)) (q (w 0x15da37dc0810131 0x10140fa457786f2 0x1556232855483eb 0x13aa054c48d0151) (w 0x8ec11e44eb80de 0x8f607d82a88477 0x23bc147841511e5 0xaa610182490636))) (q (q (w 0x1c8e470899d03e1 0x128a346c68d03e1 0x59c1f5472f8452 0x7920b3c46509a2) (w 0x3341d944d18016 0x128a0b5c3b902d6 0x27ca1d9c487068a 0x534014473185da)) (q (w 0xadc15a81f10122 0xdec19d83de856f 0x76e0ed88ea8e97 0x1d3e00e80670c4d) (w 0x1d5e2e680670b75 0xb123afc0030ced 0x23a416e42c5867a 0x1d8e33781f28ec3)))) (q (q (q (w 0x15fc3bac21b11c9 0xeac3c6837f03a6 0xd043b081a1075e 0xd4a3bdc5fd0992) (w 0x24721a9c08306de 0x64433a478583da 0x1bf62a186fc8f1b 0x71c3e9846908da)) (q (w 0x199411981f90436 0x227c08080e7046a 0x1e3406880af0b62 0x1f23c6c5cd0046) (w 0x237c2c84797858a 0x179c05785cd0f1a 0x10040b384bc8f1b 0x17c332816d099a))) (q (q (w 0x88c3508055138e 0x193c04d85910c82 0x196c3c6807d058a 0x16c406b80d10046) (w 0xb162e685e708e6 0x11a40e9821b1061 0x11cc16281c9033e 0x1642162c1b1072a)) (q (w 0xb1401d879d07d2 0x1dec3af42c58b9a 0x1874337860e87d3 0x187645a84ec8c1f) (w 0xfcc337c3b90d89 0x1e7e3af878d88fa 0x266c037806d0c1d 0x1e7c32d81a10dce)))))) (q (q (q (q (q (w 0x183e2f385cd0cca 0x183c0d089530b99 0x88a307c6750bce 0x12ec26084690e8a) (w 0x1d1421b81748e8b 0x1d7c30785b103ba 0x227c4b6417587d2 0x150c3a2c59d0f96)) (q (w 0x9e4232846d0f5a 0x22442a942798886 0x7742c8827908ea 0x84410582230796) (w 0x16c40ee86f103f2 0x1734332860f0ebe 0xfa4327835502ea 0x5d6185865b0e4a))) (q (q (w 0x228421b88ed0b99 0x1d7c33282f502ea 0x5d633a83e90c9e 0x60e24980830305) (w 0x154c4a9819f0f65 0x5d40ee89c70cb6 0x5d63af85cd0c1e 0x17f213cc493097d)) (q (w 0x7c20bac76302ea 0x22741e782630192 0x1e1a1f4c3b90e46 0x154c307c7c308de) (w 0x225a3b1c07d0ebf 0x29e3ca80a708de 0x1e6411e83bf0cb5 0xdc17c8455020e)))) (q (q (q (w 0xdec38943bf8cea 0x6442a983bf0b22 0x7740ec85cd0cea 0xc541b588b2877f) (w 0xefe1df864e86d7 0x19dc19e875f0f2d 0xefe1df864f0ef6 0x1c4e0ec874900f9)) (q (w 0x67c0e9821b00f5 0x19042a980270396 0x1ee0ee86770bfa 0x99c33281c110c9) (w 0x72c19b87a701ae 0xcac237830908d6 0x1c4c320855300f6 0x1ee3b181dd0cee))) (q (q (w 0x70619780890051 0xcdc2bf8267117d 0xc26184846b062a 0x1bfc105808709ad) (w 0x1994184832906e6 0x9432d889f138e 0x16440e0825d04c2 0x1ec0fc81c30796)) (q (w 0x16c403a85530c82 0xefc38985cd0bfa 0x70603c807b8ec6 0xefc0e082c50aa5) (w 0x1ee03d833f0cee 0x184c12e846f0659 0x7041c2807b0aa6 0xf14377857e8387))))) (q (q (q (q (w 0x70c2a9861308d2 0x17f40e0807b0442 0x18c40ba864080f7 0x5da03dc07b0383) (w 0x93c19186c90566 0xa4c3ea832682ef 0x70e4f3838f071a 0x123c17a82ed1269)) (q (w 0x179437b85e68567 0x19a41e142c585ba 0x8bc22b848702ca 0x220c16689eb0f1e) (w 0x105c4f087ed0322 0xa0447b83ee864f 0xa0c082426784ce 0x1b043bb81630b52))) (q (q (w 0x1004133844d133e 0xbd419381fd040a 0x278421b82cd0fda 0x17442ef85d71106) (w 0x177420b80fb0776 0x1c9c2398191058a 0x64429382c484cf 0x99e13385e5063e)) (q (w 0xa0620b87411105 0x2b42ea81190bb1 0xa043f683e313aa 0x9240fe820513c2) (w 0x17442ef8821064e 0x2b61628267082e 0x38e21d80e307b9 0x74a133c2691055)))) (q (q (q (w 0x97419742818eaa 0xa5414f838a8507 0xe340998238853f 0x177433c89db071e) (w 0xc2c16e835f0bbe 0x85c099c13d0bb2 0xcc05681910bb6 0x4f42ec85d70b9e)) (q (w 0x178c2eb85df0326 0x8e6018807c8327 0x502162c4730d5a 0x1b9401085dd0c16) (w 0x64c2ea82c50472 0x182c38f40218bae 0x842eb813d0bb2 0x64409e85d9042e))) (q (q (w 0x11cc35680ad0bb6 0x182c14441418bc6 0x2b417a85b310ce 0x17642eb80210bc6) (w 0x1c7a0c9c5db027a 0x182c09e85d90042 0x175c0a081930f2a 0x1d9409940218bc6)) (q (w 0x175c09e85d90c16 0x85c010833f0baa 0x178c09e85d90322 0x17541af830b0bd2) (w 0x176401085d7067e 0x4ce2e782dd027a 0x4f618b81af08e1 0x175c2ea813302dd))))))) (q (q (q (q (q (q (w 0xeda010c021067e 0x10bc349413389fe 0x5be24684cc8283 0xf341e980cf07fd) (w 0x6be10f84d28327 0x25a211cc0210d61 0x140426a80e50066 0x41a019c5cf0ba2)) (q (w 0x61a00ac0150036 0x9bc21e40e5883e 0x1484296856904b2 0x61e1c7838d134a) (w 0x27ac2b4886d12a9 0x187a162c6c10a42 0xd541ac82c504d2 0x113c0af8187073e))) (q (q (w 0xc642e885df08aa 0x61e2e782f501ca 0xbdc01a87d905e1 0x9a4133838f04b2) (w 0x24143cd809084cf 0x1f3c1dc824907a6 0x96400780350c16 0xd6429b852d0066)) (q (w 0x177c3ec839f06aa 0x16cc17a82670bb6 0x75a019c5d10b9e 0x5fc06f892b02ca) (w 0xcc411f85030606 0xe344d2852d04b2 0x61c20a82670066 0x173c18c85d10bbe)))) (q (q (q (w 0x3ba019c2f50b66 0xbd40198361083a 0x17642f180ad0bae 0x1792019c2390b66) (w 0x179a056c0210dee 0xe7a019c0ad0066 0x178c056c2e9071e 0x1040db40ef8bb2)) (q (w 0x26c1e2857b0e5a 0xd541af83a30baa 0xcc2f180ef05d2 0xe3c37b85e7058e) (w 0x3be01085e50bb2 0x8c20c3c26f07cd 0xd84290827513a2 0x17442e785e306b2))) (q (q (w 0x1bdc2f385d90bbe 0x6de07780210bca 0xcc07d86970935 0xe642e785210a1e) (w 0x17641ac8361036e 0x842f286f70bce 0x9bc2e880ef0bbe 0x6dc1cc833904e2)) (q (w 0x87c18140338bb2 0x8a44f18302836f 0x20043e284a3093e 0xbd41cf83a5071a) (w 0x179c2e785d1099a 0x176401085e50dee 0x175c2f1803301de 0x175c001810c8067))))) (q (q (q (q (w 0x15b2077c0210bca 0x1c4420b85db04c2 0x3bc31d857b032a 0x175c00185d5065e) (w 0x178c37b85e70066 0x27e04f80210bca 0x1754077c37b0751 0x27c01985d70006)) (q (w 0x175419e80210bca 0x842f285d70006 0xdf441d40218066 0xabc395403386da) (w 0x7b428e8784813f 0x19c0018624821b 0x1f8c10f841283db 0x141428084ef00e6))) (q (q (w 0x1fe2118c0170182 0x133447242398d86 0x52411381f103ba 0x2543b3805f0da2) (w 0x20bc04080610126 0x1d1c12e82d9011a 0xcbc2a786350086 0x229a11fc5a500fa)) (q (w 0x17c368819b099a 0x7b42d28093012a 0x1d1c04680810cb2 0x18d419f833d0086) (w 0x1dca049c54f047e 0x10c2a7423f86e6 0xb1617a897284cf 0xfc216ec0770c1d)))) (q (q (q (w 0x7431642e98352 0x58407642f180ce 0x3b60d0869d03aa 0x21fa0b0c2f10ce9) (w 0xc48342f18a0a 0xc31342f79076 0x1d3c31b43178c6e 0xc9e36c8632863f)) (q (w 0x17ba0f6c1ed0c69 0x6741e743318682 0x6761f983b90ab2 0x67219bc1df0f29) (w 0x1dfc485419d81b2 0x55219cc0210406 0xce434383cf02a6 0x17f42f5813d06be))) (q (q (w 0x5060a0827e82ab 0x50418a87cd12dd 0x1d72095c3b90256 0x242c0ce84350582) (w 0x11f425b81550256 0xee4085833711a2 0x234426485ef07e6 0x42c0d886e48217)) (q (w 0x42e1f986af0f2a 0x42a095c599067e 0x77c45141418662 0x20cc3bf889c82ab) (w 0xd7c0b580210406 0x11e406181410bfa 0xee4095810b02aa 0x5aa095c5eb07e6)))))) (q (q (q (q (q (w 0xcfc095415587e6 0x15442da410b8216 0x42e0a085f90216 0x2a095c2c11139) (w 0x1dec327414184be 0x17ac0f985ec82d7 0x6761fb85f50ef2 0x17e433682270bf9)) (q (w 0x42c2f8819d0b6a 0x12d213fc6e50bda 0x19b437242c18702 0x17ac2f6801d02ea) (w 0x17e408585f104fe 0x5d213fc19d0b6a 0x42c2f8801d0206 0x15f444885568663))) (q (q (w 0xd0408587290f32 0x16d413f83310bde 0xcc62f685f9033a 0x29a19bc5ad1089) (w 0x11bc33680210f0e 0x17b411385fd066e 0x16d408585f1067e 0xcc42f585f9033a)) (q (w 0x81428e410b84fe 0x2dc4788674833b 0xcc6057870284ff 0x241a19bc20b0121) (w 0xca219cc3750712 0x64444143a38a16 0xefe40a86c0876f 0x22a1e1c1a10e29)))) (q (q (q (w 0xe3421843cd851a 0x104e20b86be87e3 0x130a217c1dd0041 0xe8c422443191b2) (w 0x2c28582828747 0x10c622084308507 0x70a23ec0570fe5 0x87403841c38a3a)) (q (w 0x126e33381f280e3 0xfdc1dc80c302a9 0x12d63bc862c82ab 0x1a7224dc3f70936) (w 0x5c403944b78456 0x12920b8c51109e2 0x13be1018361083a 0xe3427781710525))) (q (q (w 0x6e400b88b9071e 0x5c610181a10376 0x13be08580dd0e99 0x1152278c3b90a45) (w 0xbd40b8888f096e 0x13bc2788625082e 0x42c07d83d71306 0x132431184b50c52)) (q (w 0x23ac1fb8779078e 0x1c1c198417183be 0x884366846d0f5a 0x77c312849b0042) (w 0x5c401081db1306 0x8424b81df02aa 0x5c61fb877902e2 0x5c41f0859f0c61))))) (q (q (q (q (w 0x18cc32381f302e3 0xfdc264855c83b7 0x1ff40f941db83b6 0x7ce0ed817106be) (w 0x1c9431a83b90185 0x20cc09540c3892e 0x18d41dc87db07d2 0xc641fb87250186)) (q (w 0xd7c0108203092e 0x30c1af86b68187 0x30e0ef80210406 0x2bc2c181c50d79) (w 0x55431a868b0f12 0x125c0ef83190c7a 0x7cc06183f706be 0x30e0ed800902e2))) (q (q (w 0x702095c0430c09 0x5c418c80c30b3e 0x55610f81148187 0x22e40e982e903ad) (w 0xd04094885682e3 0x71622084c08253 0x24542b7866d105d 0x84464816b0252)) (q (w 0x9e446881c511d2 0x4a610d83410992 0x8433687d102d5 0x2344474864b0c86) (w 0x1e3432141c58b7e 0x740b581db8cda 0x16fc32586330c46 0x1bc40fc882883e7)))) (q (q (q (w 0x93c392841706aa 0x840ee88a3063a 0xc2c0b5864b03e6 0xcfc3198623003a) (w 0x4a410d83d7038a 0x1d143d642798186 0x1b1438d820b08da 0xd543cc85850de2)) (q (w 0x16fc321824f0e4a 0x192c33786330616 0x82174c6230862 0xcfc23c82e903e6) (w 0x4a413c821b08ea 0x16fa0f9c0c30012 0x192c262816b03b6 0x190c304864a83b7))) (q (q (w 0x1614448856685d3 0x774174c79505d2 0x5ac0f981db0042 0x30c0948279098a) (w 0x23f4174816a8253 0x1dbc220892283e7 0x1b9c0fc830706ea 0x13140e2870f0e1a)) (q (w 0x190c336816b091a 0x840d085bf0c96 0x71608581f303ba 0x840e281db11a1) (w 0x192a0e2c1f303ba 0x2720edc5bf0caa 0x146c12884fb0f32 0x1f8c0e880df099e))))))))) (q (q (q (q (q (q (q (q (w 0x8cc0fe82051172 0x230c325819f0322 0x76c0fc82030042 0x18cc311801d02d6) (w 0x4a400481c5067e 0x42c06185bf0c8e 0x7164dc898682d7 0x76e1be83790a7d)) (q (w 0x2e20f9c2030bed 0x8205cc44105aa 0xd0426488e90d3a 0x4a60b581290216) (w 0x5ae31e885f0c69 0x1c0a128c3150b35 0x9e620b882900b6 0xa32174c4831141))) (q (q (w 0x24404580290576 0x19402a819b028e 0xe540f2803b0efa 0xfcc174419b892e) (w 0xa3609480c30772 0x66e09480c30335 0x9443be80570505 0x66e0cd833f03ca)) (q (w 0x66e0cd828d04cd 0x18440fe826902a9 0x24ac1e589490e3e 0x194c1eb8657006e) (w 0x17042c3809b031e 0x42c061819b051a 0x174182419b8252 0x79202ec129072a)))) (q (q (q (w 0x24e04982e98076 0xcfc0ee8891014d 0xc0c242849e814f 0x86c10f821d0986) (w 0x22e41cf838d0792 0x4a406185c10216 0xb1c16b80a70042 0xb641aa8385105e)) (q (w 0x99c06182e30126 0x138a049c05d0b0e 0x211a053c1230242 0x68445c85f70fde) (w 0x1d6c036806f014e 0x4861af86530406 0x150c25e847512d9 0x222c2aa41238886))) (q (q (w 0x227c11186a10246 0x79401d86811122 0x1894090802103ba 0x4a408582670126) (w 0x161c06185c10012 0x17632b819b00ba 0xfcc45082d70261 0xe540cd805d0772)) (q (w 0x85c31a405d8252 0x16f431e81910252 0x1ad202ec0c300ba 0x30c2de863d082e) (w 0x1dc2049c05d0252 0x18b42c081f90136 0x7943e1879d1122 0x8403e859d08de))))) (q (q (q (q (w 0x19b413f41218776 0x30c08581210342 0x48602e84970252 0x482091c89103c9) (w 0x17404981290206 0x24c08181288243 0x1ad4094413180ba 0x18b20cdc05d082e)) (q (w 0x48419f819b0206 0x486049805d0252 0x27dc2bc83550f11 0xcfc03e85330076) (w 0x4842e481030b76 0x24c02e81290186 0x16ec19f82788127 0x174061866d0262))) (q (q (w 0x24c0ee80210406 0x4a60f381d28243 0x1724085888700b9 0x77401082030186) (w 0x189202ec1210126 0x196c31a801d044e 0x24e02e80c3051a 0xa5437780f70611)) (q (w 0x3de23385530506 0xb5405c847707dd 0x164402b8769113e 0x9403e8107006e) (w 0x211419584410f86 0x190412880f70746 0x64405b83bb0382 0x173403d80210cea)))) (q (q (q (w 0x2e6061805d0126 0x1b403788410c39 0x2dc1a786e7020e 0xb6a07bc8b90342) (w 0x6444d74107898a 0x13143b041218126 0x22c04a87d08263 0x10c262870f04fa)) (q (w 0x48401b85810c02 0x66e00e862d0012 0x1a0c03e801f0c01 0x740cd80210dc6) (w 0x66e06180b90b2e 0x2132098c05d0261 0x3dc09841dd8ed6 0x18e431e86210322))) (q (q (w 0x42c06185970336 0xa8a07bc0b90126 0x2e407b84c5070e 0x21240a886828173) (w 0x8343878213026e 0x131400480210dc6 0x2e419f81c1003a 0xd8c19c40f780ba)) (q (w 0x10cc258893d0296 0x1604387827d1092 0x240908031006e 0x30c2cb80930776) (w 0x70400e84c5091a 0x3dc05c833f00ba 0xcfc0e0801d1312 0x772061c05d0172)))))) (q (q (q (q (q (w 0xcfc0e084c50012 0x24c4c1824f00ba 0x26202ec0b90186 0x1a82049c055044a) (w 0x2e6049808b0092 0x3aa005c00b0549 0xdbc26840c388de 0x1d443c940eb86fe)) (q (w 0x1bb207bc24f1006 0xe344d5410b8882 0x1f8401981e88243 0xdd41c484d08067) (w 0x52e28a87388263 0x54610384f90941 0x12ac41482650375 0x8740d7419b882e))) (q (q (w 0x17405185c2835f 0x105c20e825883bb 0x81e407840c83d3 0x1702106c0030ead) (w 0xe3c14842138826 0xa541418532842f 0xa2132c33f0532 0x7742dd426781ae)) (q (w 0x1d6a132c5bd04ca 0x1bac197427f8406 0x9bc1af85bb06aa 0xbd419f805d0b86) (w 0xa0e1af85bb0b92 0x942146c21b1199 0xa0c2de4291867e 0x224c02f42838b9a)))) (q (q (q (w 0x170214ac0490292 0x130c2d584850eee 0x17c16b81470b92 0x14cc01d877d012a) (w 0x49c02482950116 0x15e42e6828300ae 0x1e0437741478136 0x51c11186fb026e)) (q (w 0x15c14185930406 0x51e04d85790b9a 0x51c35688910a65 0x26c2bc8473067e) (w 0x92413385c0828f 0x5240f889db0206 0xec021874700be 0x51c2dd829f0a66))) (q (q (w 0x17342de839500ae 0x51e04d85790506 0x52604c816900bd 0x164c09b81ef0305) (w 0x9243d4416980ba 0x1540b4814d0052 0xec021808b0292 0x16f404185790b26)) (q (w 0x15bc04d85bb0a66 0x17340a3856f0522 0xbd42e4408b84ca 0x22e141808b074a) (w 0x8640a980470a65 0x234048808f0102 0x2092023c04b0b26 0x4fc11a87590276))))) (q (q (q (q (w 0xbfc359408d8402 0x51e1088020827f 0x82068c0d10041 0x72401040c5818a) (w 0x53634080208293 0x820a9c1c70041 0x73401041698396 0x7260ec8020838f)) (q (w 0x82065c0cb0041 0x33401041ad835a 0x34e0698020819b 0x78206bc0d70041) (w 0x6c406c41cb8362 0x73610a802081b3 0x820ecc20b0041 0x1e1c01041e18dc2))) (q (q (w 0x82e3d9802083df 0x82108c7ad0041 0x6c448f42158d8e 0x99635080208433) (w 0x82133c4df0041 0x1af401042838b16 0xa561de80208523 0x8214cc6830041)) (q (w 0x129c010429f8806 0x3c60788020854b 0x820f8c1b103e1 0x6c434642d58b2a) (w 0xade0d882b685af 0x8216cc1b10e45 0x2174010407b80f6 0xc1e49280208607)))) (q (q (q (w 0x8209ec1b10279 0xb7401042218442 0x2e605c802085bb 0x82061c0c30041) (w 0xcdc01040f781ee 0x11e0d880468043 0x6c6317805d0c4d 0x6fe037881f037d)) (q (w 0xa22184c4730479 0x1342082c1050f22 0x242218ec373070a 0x5bc2604331939e) (w 0x7431b416f8986 0x6b423843378362 0x1fb4360434f892a 0xedc4f08165059a))) (q (q (w 0x95420942cd882e 0x105c4ea835b0d82 0x76436f826484ab 0x90619e824086b7) (w 0x7620cec1fd0339 0x10fa049c0b90126 0x14e205cc4cf06a2 0xd4620b841f13a6)) (q (w 0x5d21b7c0bb0a11 0xe1c3204175803a 0x26d42f643738406 0xc402e8637031e) (w 0xfc12385830b7a 0xdd630485828063 0xdf61a081df00f9 0x7e410182c10c81))))))) (q (q (q (q (q (q (w 0xd04217807c8583 0x18dc4a685ec8713 0xe241be85bd00ba 0x10bc44040318062) (w 0x18fc018860486fb 0x91620b82448063 0xfe4066829710b1 0x1741af82450c6a)) (q (w 0x18fc018863303be 0x18f40918374848b 0x260c3bc83f90c6a 0x77c31e82450c42) (w 0x9e431a41238c7e 0x260c3bc83f90c7a 0x48c101863f0c42 0x18cc1af86da848b))) (q (q (w 0xd7c47743758062 0x3ce0d780f28713 0x107c037869d0e02 0x18e41ba827f0712) (w 0xd7c091820301f6 0x18f40188633048a 0x4c4377827c8247 0x91624684ad095e)) (q (w 0x18fc02e85130c6d 0xdd420a824486eb 0x1b4c26283f90c6a 0x190431f81df0b42) (w 0x65449542458246 0x19040ef88fc86eb 0x48c12289830c7e 0x243a091c5ed0c7e)))) (q (q (q (w 0xd7c13f82030552 0x1744a98636848b 0x48c2de81a10c7e 0x254c2f642a98bda) (w 0x7521c4c5bd033e 0x10bc0f783a3833e 0x18dc2de80e70552 0x1814091863f00ba)) (q (w 0xe2410541ef8bda 0x7bc4c1816b0c0a 0x18fc217805d0c6e 0xaa401886330246) (w 0xa64057829a8063 0x190431e82a9085e 0x17431b85bd0062 0xc609185ed0c7e))) (q (q (w 0x129424484171011 0x16aa091c4a3088e 0x18120b5c0d70076 0x7e40e381ef81ae) (w 0x5ec40d81168417 0x5240cf85ed052e 0x5b42614299819a 0x86c06e81170442)) (q (w 0x82c2f6822f03aa 0x5240cf8303052e 0x1bf2105c299019a 0x6b42d0821b028e) (w 0x75406e83890c6e 0xc0c0e381d3033e 0x17b40a4819f0422 0x193a0a4c1ef0416))))) (q (q (q (q (w 0x95a0d6c20306f6 0xde4193417f82fe 0x2e18a800a83df 0x1e2a105c77f07a9) (w 0x88625284a30892 0x10e413983e50665 0xdec2a54257871e 0x17043ae861684e7)) (q (w 0xea41718455082e 0x9cc1bd85c91026 0x9ce2de820d0b26 0xcbc15a800b0651) (w 0xea2005c27306ee 0xcf4005827306ee 0x34e06981688017 0x1ffc2d582490425))) (q (q (w 0xd54299803b01a2 0x83413285c906b6 0x8740e142138b26 0x70e308809b043e) (w 0x4e40e182130af1 0x16dc2c985c504ca 0x2c2df85b5041a 0x61c2e141c38b92)) (q (w 0x89426084370886 0x19c23984cd0386 0x6740c441c38016 0x15c3be85328313) (w 0x86c34e85b48427 0x15e4268821311ca 0x12c01d82b68427 0x24410c80470a66)))) (q (q (q (w 0x15e410983850096 0x11cc26683c50386 0x1c72023c0670016 0x172402381950136) (w 0x70c00585bf041a 0x11e1c288688017 0x172a005c00b0b79 0x41a025c00b0e96)) (q (w 0x12c2df808b070e 0x2e00585cb0b26 0x62c0dc814308a1 0x7742e5404b8402) (w 0x16f400585bb0006 0x22e173844e8017 0x50e1d482491175 0x70e16589f10ce1))) (q (q (w 0x10941cf81810ce1 0x134c28a856105ca 0x23bc06084fd0a0e 0x121c244828f031a) (w 0x80c1dd837108b2 0x111a0c6c27f00de 0x80c1b8818d08b6 0x98c15d83cc831b)) (q (w 0x83617a851e83bb 0x3a4109c5490071 0x2ac003853709c2 0x8b4229400780da) (w 0x5dc36b82d110de 0x1f9400382f5050a 0xbd4142802d0832 0x4c13b888c800f)))))) (q (q (q (q (q (w 0x141c298887f0002 0x229418682930a32 0xb24446400188ba 0xdb40ed40e98516) (w 0x76e47283ac82ef 0x2e645c80b90a35 0x15ca10cc21f0d39 0x1e9a139c1a1000a)) (q (w 0x9de45c84270626 0x171c13b87e30e85 0x99c2ba869c851f 0x99e2ba869d054a) (w 0xa5e10f821d0171 0x130214cc26f0e15 0x86c1f38437098e 0x1f842bb88ce854b))) (q (q (w 0x74033848d0706 0xa941ec401d898e 0x99c00e831f04de 0x17c021861a803b) (w 0x1541138041032e 0x1b3c1c385af011e 0x119c2118662844f 0x2c0d0832d12a6)) (q (w 0x89c10781cd04c2 0x16bc1c3808f0e8e 0x18fc2fd861b0d9e 0x19dc1af81b0811f) (w 0x242107c3d700ba 0xc2f6422783ba 0x18ca154c5eb054b 0x11cc01842b58006)))) (q (q (q (w 0x47e08f800a856f 0x5d2066c0cd0015 0x11a40a942bb8f52 0x1f400f81e482a7) (w 0x46e08d800a803f 0x3f4231860d1095 0x14744b080a50ad6 0x2d40d080a10a2e)) (q (w 0xc2c040a5816e 0x166205bc5830b1e 0x68a07ec5ed00ce 0x1b04283890d0d0a) (w 0xb450a88350a42 0xd5c1ae87cf050a 0x11540c5844f02be 0xe1c19c402d85ea))) (q (q (w 0x62e18f833682bf 0xb72086c40b0219 0xec3ff407580ea 0x45620381148347) (w 0x552164c05d1061 0x1740b74155880e 0xb2e202835082df 0x2a050c0b50141)) (q (w 0x66400540b583be 0x31e063800a8333 0x2a062c0c50015 0xfd400541df87f2) (w 0x65e0cb800a85bb 0x2a087c10f0015 0xfc00540418082 0xf601e800a807f))))) (q (q (q (q (w 0x2a065c0cb0015 0x3d400541118222 0x326064800a81eb 0x2a067c0cf0015) (w 0x72400541098212 0x45e08b800a8393 0x36a005c11d0015 0x3ec06c40db81f6)) (q (w 0x47607d840081b3 0xff2189c0fb07fd 0x3ec0e5431581f6 0x72e034874281f7) (w 0x1140cc803d00c9 0x894221816e807b 0x2540a385468667 0x1bbc13243378446))) (q (q (w 0x22a0a6c14d0606 0x8c1e9408b8872 0xc1c19640238586 0xce60cf81688587) (w 0x192a1a8c0170181 0x2d21b6c6431112 0x17423f847b062a 0x1074290854086ef)) (q (w 0xe1412d832e86f3 0x98406a85708707 0x8c06b802881ab 0xee406787528047) (w 0xfc03e438585ba 0x46a1c4c0b50ace 0x191207cc11f01f2 0xcfc311805d0146)))) (q (q (q (w 0xaac4ae411b8712 0x19140d2811a823f 0x74208dc5ef00ba 0x71c0e480df0672) (w 0x5f406f81008557 0xaac13280af018a 0x17bc0ac85a3043e 0x5660ac85a303b2)) (q (w 0x5660ac82190bdd 0x6600d80190d71 0x9da0bec03f03c9 0x191c34f41cf839e) (w 0x80c3b884e902b2 0x193c3258643047a 0xaae08d864d064e 0xf24155821d0bdd))) (q (q (w 0x193432583270c9e 0x6cc2f742ab8236 0x46c32683270c9e 0x13f40d7869c8673) (w 0xf0c00b80c18182 0x193c323813b0bde 0xce408d864d064e 0x10c2b343898556)) (q (w 0x107c0f887110b0a 0x48c1aa80f30272 0x191c0d083c3002e 0xaac19c820302b2) (w 0x193c1c4864b1392 0x17bc08d864d064e 0x7240a381c68557 0x5f408b4339819a)))))))) (q (q (q (q (q (q (w 0x4dc25e816d02e6 0x8441a783390446 0x3340e483070606 0x193419384cd0b46) (w 0x5b632182ab0236 0x8f42c2816b0acd 0x192c15580030c46 0x190c08d864d02da)) (q (w 0x5ce0fe869e82db 0x72432a80b30599 0x2bc12483550586 0x1c0c1b684a5090e) (w 0xeec32386070f1e 0xaae3258417140e 0x171c410848b1031 0x1f8c228873f022a))) (q (q (w 0x814114822d0a36 0x188a116c417140e 0x193c0b680030556 0xaae08d864d064e) (w 0x1d341ed828f03d5 0x2484155866d017a 0xdb422d84590036 0x191c303878f0e06)) (q (w 0x281c00183bb02b2 0x193c325816d082e 0x6e08d864d064e 0x6441db87b50465) (w 0x71c0b481c908d2 0x2794129823a817b 0x1e4c37a82af06ca 0x8b42a280bd015e)))) (q (q (q (w 0x6c0fc8203033a 0x13340ac86470c0e 0x192c0b684170006 0x46c32683270c9e) (w 0x39c384401b8bde 0xdc0c789b4817b 0x42c0bb82da806f 0x3241e7410b8012)) (q (w 0x63431a40c9885a 0x46e001835f104e 0xa4a0acc01b0c65 0x7ec36e416d837a) (w 0x70c1da831b03ea 0x21cc43784390116 0x223c1d2834500d6 0x21d439888b905ea))) (q (q (w 0x83414541778342 0xc8c1908013061a 0x22e403780190d72 0x8ac28680ec831b) (w 0x1b7434e806d043a 0x63417a84110e02 0x46c31b863d02ee 0x3b617088b90006)) (q (w 0x221435383310469 0x49404d81950a92 0x188412b887505ea 0xb8407686270c5a) (w 0xaa40ac81a11172 0x2c06683fa81db 0x314148400b822e 0x148400982f0818b))))) (q (q (q (q (w 0x106444a87e50f9e 0xed4289824f114a 0x18dc31e81490c6a 0xc17081c91172) (w 0x51410e83e2822f 0x18441588235071a 0x6542a4888511ce 0x188409289b70136)) (q (w 0x45c313862d05ea 0x56407682a91172 0x12fc242837081db 0x89a08bc21b0452) (w 0x924131890f03f2 0x5161a383488237 0xbda0bbc1a10f56 0xe44112873d03b6))) (q (q (w 0x99c1c083b10d76 0xaa40e084c7091a 0x136a0c6c0ed0012 0x3cc025843910ee) (w 0x21d4091806d0d3a 0xaa40d081b30786 0x27fc31e83170336 0x6340018203037e)) (q (w 0x5260e481488097 0xc0e082a904ce 0x13420c6c04b01da 0xbca0c7c2ff05fa) (w 0x8bc20f81650872 0x5960ca888511ce 0x27b40cdc1490c69 0xc0c6863d062e)))) (q (q (q (w 0x742f5404b8096 0x136a0c6c621003b 0x494247895d0fb2 0x48c097815b02ca) (w 0x1b743808219002e 0x18c42f581a10b8e 0x17fc3148395031a 0x18b4313862104de)) (q (w 0x80c00e863082cb 0x78a00ec62102ca 0xbe444281e9083e 0x12844ae88e282cb) (w 0xbbc1108449025e 0xf9c21c8165024a 0x4be13785ff0c52 0x112c00580dd0f61))) (q (q (w 0x6542c081250082 0x724097822f02f6 0x18b41ca84730bd6 0x740c686310c4e) (w 0x2e025862101da 0x105c21d844d0389 0x9bc4ac86a5076a 0x3340e481c681bb)) (q (w 0x7f40fc80dd0c4a 0x740c686310016 0x17fc313862d0c42 0x2e076804b0c52) (w 0x760e480c504c9 0x12e10d892907cd 0x1f3c00980110d71 0x9140ba40118032)))))) (q (q (q (q (q (w 0x111a00cc64b0c7a 0x23ba062c08d0732 0x31411c40dd8842 0x6cc00b81a10462) (w 0xefc22a40c58786 0x852076c9d50e7e 0x924105412f891a 0xb426e417b8e66)) (q (w 0xae41804007800e 0x124032836302ae 0x19c410e8154805b 0x93c003828a82af) (w 0x1d1a003c01105ea 0x9f430284410262 0x324111833302de 0xbec2c182dd0772))) (q (q (w 0x9140ba81c1091a 0x2c16e80190012 0x18f400386348023 0x22e400881b50006) (w 0x42a003c1590552 0x4e40604011898e 0xf5413181f10033 0x6fc0bd835505b2)) (q (w 0x7040d98203015e 0x241dd82dd0daa 0xaa400186390016 0x201c0e040c1800e) (w 0x18f4060863504ce 0x1e00380030552 0x14425984b903ed 0x12341f683ef08da)))) (q (q (q (w 0x5f403e405184fa 0x105412486888183 0xee406683cf07a2 0x2fc41e80388217) (w 0x9b4168841b11ce 0xb9c0098735142a 0x10f201cc24f01d2 0x113c50a81810dd2)) (q (w 0xd742ad841508aa 0xe400040bf86aa 0x93c392864912be 0x1240cc80648003) (w 0x19616e810a8073 0x1cd41ab81cd017d 0xbd431c86030002 0x5d40e0819b0c7a))) (q (q (w 0x2fe003800b07ae 0x6d431e80010c69 0xf5c45c80650006 0x1c00580bf06be) (w 0x240194001856a 0x600080030016 0x10d403283551339 0x3341e783d1057a)) (q (w 0x1c00583b905ba 0x3da019c0010382 0xcc31a80070d96 0xc00081c10c7a) (w 0x15240ab83748003 0x11f2003c1950c22 0x6bc27340338332 0x19600b80730d3a))))) (q (q (q (q (w 0x57c3a3407384e6 0x26413e80570c02 0x88c04cc0090666 0x2416e83b90192) (w 0xee409e82fb0b02 0x188c316800b091a 0x20404c40bf8002 0xccc0048223026e)) (q (w 0x57c38d80508103 0xd8c18081110212 0x6640248039005a 0x24199827d0102) (w 0x1604020807d0082 0x2fc31281ff000e 0x17ac0d084730686 0x188c316800b07ae))) (q (q (w 0x2ec039402d8002 0x6cc36e8039818a 0xb40e082030bd6 0x18a400583d70c42) (w 0xf0a016c0010c46 0x2a01cc1b30072 0x7aa008c02d0022 0x1d344f4845901c2)) (q (w 0x80c20b83db0f1e 0x4e413181f0805b 0x18a416c823107aa 0x48c1aa8625015e) (w 0x86431683c3002e 0x18c447886290406 0xb431282dd0342 0x18b431483d70432)))) (w 0x17ac00586210c62 0xc0010022 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,116556353151016),(1,8120885333),(3,4169423581150355750929),(4,163),(5,126458065264680),(6,68727060734029),(10,37936372719621),(12,428359293816557904649385189380),(13,15033172055),(14,95668383678504),(15,14497022117),(16,990887586405908532),(17,69219342024604521847627828),(22,20771479608898642816414828975882616872),(24,983126),(25,932340240353394728),(27,56628540153873),(28,2535563674575974763994379394129960),(30,936843839980740648),(31,9195003944),(32,9731907624),(35,117111747215505),(37,1152978135294722111),(39,119860593008773),(45,65289853135170859092639781),(46,2040039),(48,1013395138041413765),(50,262468677800093088571323490322),(51,139102516093015),(53,18777495598732707710884514905230524448),(56,68723436609568),(57,2150187983144562874984780968271893),(58,117107183362100),(61,16912449588),(63,141302344679536),(66,307042076882487434695424983106),(69,62129655570511),(70,68723033874464),(71,139104865099896),(73,89070777802804),(79,68727664648261),(80,262460819782265594581468094482),(81,6912925781),(82,93546427826569780620891560382548464289264167234641957),(83,262461424245175401346299478020),(84,16980222140),(85,14647097636781151133702),(86,508960090381541455),(88,3099323250600973582342),(90,16711622696),(91,136353670103056),(92,2150079035656135283372299070357508),(94,495452588020785193),(96,14497021992),(97,8744788131264694026292),(98,2535563673971511854187064806776872),(99,95118829854760),(101,90718635196456),(102,125905154768936),(103,125905155432488),(104,95118829854772),(105,1031427680707649588),(106,69218973125739200090447932),(107,125905155432500),(108,774709854475821097),(109,1026915284114505769),(110,563005484933161013),(113,508963389318750249),(114,563012081197359145),(117,15101305038),(118,20771479613851611308985580402705285164),(119,123709555384528),(120,8707894651364685422644),(121,262473513798528459466831339524),(122,127005338427432),(123,6788964831207721967668),(124,8560325179281603887144),(125,136351857418281),(126,16979533878),(129,563005485268787285),(130,71939609680689989180268552),(131,139104932823202),(134,4575346525265165926444),(135,128104984256552),(137,463909248687333417),(138,4095636594410358423596),(139,9445295969024730456097),(140,15101239492),(141,76170591731938091172896853),(142,136355080077353),(143,262472306053471627632427253826),(144,563003285842878544),(145,170159960956072910758540519196124294455300),(146,3800421136335905292304),(148,1819512527265349676),(149,9731940438),(150,2535563673064706714421764238442528),(151,140754468741172),(153,973053817796476423029286813700),(154,563003284902903825),(155,102266259734690),(159,8302016734450324480084),(160,1031444175261311109),(161,1013430876934545478),(162,53882311630898),(163,12684992564),(164,125899853168680),(165,2150183033198864486649485104529412),(166,7637780799018016743476),(168,563017027187785773),(169,138001327259700),(170,33551454981412405790564396),(172,1835104),(173,6241755206),(174,127008761045135),(176,68177842012247),(178,309519165886837266481225850897),(179,75868876875959185482023074),(180,103366039732276),(181,1031441422388076596),(182,279806488733480985624857493553),(183,130857387688126),(184,3910988997042844803076),(185,309517049897614463419134779408),(186,8322211925),(187,20605184112748541431718848791532986421),(190,1122344),(191,508963388110790697),(193,15436832958),(195,7382818903),(196,123617277219021112790482961),(197,139103657689190),(198,1139534415010930772),(199,123709689569425),(201,74962108715263623284949125),(203,97318524297256),(204,97318390079528),(206,1842040974185308206),(209,107763146563717),(210,56630687752233),(213,5839142919),(214,9298154425771694202933),(215,1751958533391704108),(216,116556286443604),(217,68723168157732),(219,2535581007851886648684505389809719),(224,16913170556),(227,103366442385460),(228,12415565864),(229,378347999841009668),(230,16980090932),(231,262474421378372920821372215300),(236,103915527094324),(238,9298167940976408567996),(239,136904835899432),(240,136904768684084),(242,132),(243,1819512527802261548),(244,97927603583770077453484102),(245,262474118076930293647676858374),(246,139103522725988),(247,1139532216054784096),(249,562984041973194793),(255,55528894382125),(259,508950742586286127),(260,923345686757441669),(263,9298199461219823001693),(264,124806919127092),(265,79792683186276180993032196),(267,53332153065504),(268,3691421743),(273,12819202210),(283,8255103046),(284,28412966872745219692077060),(285,4169441597750506086404),(286,1117018609252900881),(287,14698586300),(288,123709353820322),(289,139103322202328),(290,8560320643241886785589),(291,9731907670),(296,14698610901),(298,20771479608898339994623588610886451244),(299,508963389251969103),(300,11953940565911384195142),(306,95669055668276),(307,139103523577911),(313,32040297603305829394874387),(314,62126098341920),(315,262474421378372920821774909444),(316,7969952775290217078844),(317,1071983169111711886),(319,68725651185684),(320,47833453936695),(321,139103523536948),(326,105011749494816),(328,828757999954968628),(329,15053020595190753755202),(330,1153060605177135156),(331,262462330939517593770287841284),(332,1152978135294599209),(333,508963386433019940),(334,56631627210784),(335,139102516609076),(336,563005485268770898),(337,9445872513348978540757),(338,8120868918),(339,1139536065151566037),(340,14228070454),(345,2251609940427082846475225064292398),(347,2039894),(349,53332153114692),(351,1135044007711178792),(352,9445795938952179851317),(354,563012082338611285),(356,1135044560554819774),(357,309519165997400627436425879556),(359,2028404387190916764624879892971526),(362,8449626711987856973876),(363,9298149913381074763829),(364,138554371702837),(366,128108608659496),(367,16040902799),(368,876641),(372,1187977),(373,436900846203306001),(381,1139548152262303761),(385,138001058660404),(386,15034097808),(387,116010826104884),(388,1031390842704961553),(393,136355080093737),(394,128108541542441),(395,126458065264742),(398,14832804046),(399,139103656943718),(409,15503982767),(411,105014233178164),(421,990895283792871586),(422,792729751416569992),(424,10773348923201055662101),(425,137454054760658),(429,990887586405949492),(433,932341889620869256),(435,1139531663682142370),(436,17614299425299583302709274226899599426),(437,15101288661),(439,4612194981816908029997),(441,995412621409099829),(443,140754200330456),(444,170159961016954810958461577494359137714220),(446,16711950388),(449,125908578640077),(450,1040457422299242536),(457,1576312102623821902),(465,12012937254),(467,68725986926624),(473,68725852823612),(481,68723168157716),(482,1794261),(484,563012079989465129),(485,53330340814865),(495,136904298954968),(504,6510305367),(516,7181492294),(519,17614238573116594006839822205619388460),(529,16779108527),(532,1648379043718479918),(535,16711622708),(538,138554371571884),(543,1823994134176776196),(547,563000534513369133),(560,7181492262),(576,139103523537084),(584,562979093835259945),(596,1035953265332379730),(613,16980582625),(615,2150098843603716459575852614696964),(616,14631420108),(618,1787965337157812228),(619,13892968602),(620,1769972931565568044),(626,3318025),(628,563012079385419817),(629,46734747541509),(630,1819512527668027438),(633,14765367461),(640,3252517),(650,14352044320389790793794),(652,14499618272979467206722),(653,1819512527466643500),(654,1842030525603495980),(656,14942340130748496445506),(658,277329702366427932968436203586),(660,62128916897829),(663,3318085),(666,224307217989731),(669,1837536825943212090),(670,3318111),(672,14905446626106859192364),(676,6510329873),(678,247725470047838217),(683,1081398),(687,192420978090061),(690,1010196854899879905402200621122),(723,508960090381574231),(725,8449568142649289932933),(732,1117012568181407864),(739,56630687752199),(745,62127776047141),(752,1031448024223228109),(763,279256165937225769),(768,14228160596),(770,1081430),(772,68727060865041),(779,990910679572824196),(781,16644079736),(783,8117526710835718258758),(789,50583239294981),(810,62126568210473),(814,1126004368031359024),(815,53330475032593),(822,563012082606710825),(824,62128782958640),(828,56631157776466),(829,563012083211083856),(830,1139548160517644476),(831,1139548160517644349),(839,1153058950473244742),(840,6912983127),(841,71335183677961896652873934),(842,9150598490336890331256),(844,138003475005653),(845,16712007905),(846,4161200181),(849,139104932954332),(850,508963389520404559),(851,6510313489),(852,2535563673064743729522496907083842),(853,76473782453516195873660961),(854,101712879058984),(859,68725651431484),(864,262470492037476332793191841836),(871,139104865648760),(878,32989040254996),(881,1121512867863625780),(882,136901613240372),(887,16778911919),(889,140749166706850),(892,130299711848496),(893,12752216206),(896,32989040255012),(898,1031444175731146949),(907,125352715067446),(908,62128917282848),(912,68727664943149),(914,55531511914578),(919,563017029805137953),(923,141303955292272),(925,16980336853),(927,62129655373872),(931,120958896709765),(933,16711950549),(934,3691421734),(941,563000534983155732),(942,1031445275444158597),(950,136904768659640),(952,62126433837088),(954,140751515803711),(957,138555177050236),(958,114358941237381),(961,563012082338537504),(967,563017031214735420),(968,1071983720074371111),(972,62126970707985),(977,126458065109075),(979,6912925778),(984,60480052453414),(989,120958896873605),(995,3691372576),(996,882800645727387781),(999,62128917086216),(1000,17181941950),(1004,6308945939),(1006,17181917295),(1007,7584178217),(1008,139103724904655),(1009,4161200147),(1013,463924642386993193),(1015,30239925542919),(1016,136901546606688),(1019,563012082607079492),(1020,3468379745205874638852),(1021,1026941675615436988),(1024,8389361723),(1025,563012082606972988),(1026,262470492037476332793527459884),(1032,68725651120160),(1036,59380540940324),(1038,56631426277455),(1051,68725584339004),(1055,15973769406),(1057,26391030841361),(1063,563012082606932016),(1071,563012082607071317),(1073,68722698330144),(1077,140754267521199),(1080,68726255534157),(1081,463924644199129120),(1082,56628540227631),(1088,16711950520),(1090,7584186385),(1091,454896551404675113),(1095,62128917299232),(1100,463922444504588329),(1108,563012082338471968),(1113,123709823819986),(1116,67),(1118,56631157809239),(1133,567041827846159105529970335794),(1134,139103322210520),(1136,16913375373),(1139,7584202769),(1142,62129789599785),(1143,68726725247029),(1144,68723033915428),(1146,1139548159980773564),(1150,139104932790456),(1153,139104060448981),(1168,391858251249369095),(1172,17181425775),(1173,62129789739056),(1183,138003474981060),(1190,56628540252201),(1191,55531511930965),(1192,16980492513),(1198,32040076422541273222185026),(1200,3691298835),(1202,1648378493358686247),(1205,14315123789751604518916),(1215,124809335447748),(1217,136903760986196),(1220,136903761199188),(1221,252559716987521837668862312452),(1228,53332153065540),(1230,15906603181),(1234,119687567288493311217205314),(1237,563003286044237904),(1238,1463728156904374316),(1242,463901001410486280),(1243,56630687957060),(1245,60480052510807),(1246,34088820334630),(1251,463926292795285545),(1255,1842030525804879918),(1259,62128917299292),(1264,62129655382057),(1271,68727060545581),(1279,8389484597),(1283,8389492795),(1285,26391030702085),(1295,16912310325),(1303,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752600 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x684478802d01e5 0x1540cb81788023 0xb622180f5044a 0xc0c0ae810f02f1) (w 0x894211883f07d6 0x72400e844301ea 0x6000800b0012 0x1a72028c0030c79)) (q (w 0x105416040558436 0x10dc10d84510caa 0x131c0c889510fa2 0xc5c4a682a88103) (w 0x58c08a40998002 0x2ee49586710202 0x15621b805502dd 0x40c886331256))) (q (q (w 0x266001809901fa 0x128c10d84850cb9 0xd7c0c882030792 0xc31980990382) (w 0xc04040998002 0x133c3a640818002 0x1bc27485f7043a 0x80c15486dd00da)) (q (w 0x18e430180810382 0x14400080030132 0x26616580ec8103 0xa6c4da843b0026) (w 0x2f64f78191017a 0x45405fc0df03ad 0xd7c476839f05a6 0x32608b89ef05ea)))) (q (q (q (w 0x9d410281fd0131 0x2f204cc1910ee2 0xa6a05ec65503fa 0x1eec0b440e18132) (w 0x34e0a380d281d3 0x5a207ac4c7025d 0x1292080c1cd0746 0x2004114821f0596)) (q (w 0x4c1af8099017a 0x26614d8191136a 0xa6c05780e70201 0x180c04080990382) (w 0xa9400186330c72 0x26600186370002 0x10dc26180950125 0x18cc04ac0091256))) (q (q (w 0x160c24680010322 0x18cc040848d05f6 0x200406440bd8006 0x704266878306be) (w 0x2641eb8473017a 0x400182a50c66 0x26d400980e08133 0x18aa05ec1910536)) (q (w 0xc3c23140c99416 0x32414b40e18352 0x126405e853501c2 0x7f40768417093a) (w 0x8d4119819d040a 0x64431c860304ea 0x70400082a50006 0x2f6040809901ea))))) (q (q (q (q (w 0x136428c82e701c9 0x18d4184809d09ee 0x20dc401821d043e 0xc31c86030caa) (w 0x2fc076400d801a 0x37c09984f681c3 0x3241848173013a 0x38420b849d0c6a)) (q (w 0x34114820503fa 0x64400186390c06 0x20407a81c1017a 0x404c82a5072a) (w 0xd14042400d80a2 0xbd444783a50ce2 0x20623480d280a3 0x1802042c9291255))) (q (q (w 0x26c2c0807d0076 0xd0c17a89e100a2 0x188c2ff862908e6 0x18b423980fb0322) (w 0x292028c00d0002 0x86410e838f129a 0xf2400b87f90396 0x12443f783c30366)) (q (w 0x188c15480510342 0x18a42ff862d0c42 0x2692028c00d0002 0x22644db89e10562) (w 0x258400984d505ea 0x39c2e3829b136a 0x2542c040998322 0x18c424682fb0322)))) (q (q (q (w 0x4316862300a2 0x2ec3ec4095801a 0x81c10e82970596 0xee4082803502e2) (w 0x213c31384370c4a 0xa6449580e513c2 0x1334310862905ea 0x6442f58473092e)) (q (w 0x4028862d012a 0x24a028c00d0c46 0x63402840838106 0x2560068631001a) (w 0x157c1d9867112b9 0x79c050853d0fb2 0xf240d98219043a 0xaa40d084910406))) (q (q (w 0x2541ca85ff0c52 0x34316862100a2 0x3431681910002 0xb440aa40a18002) (w 0x239c0b28037083e 0x17ac314821d110a 0x34000862d012a 0x129408f8334806f)) (q (w 0x116424389e10e7e 0x6441028721083e 0x2ee00a8798814b 0x18a405d84cf1085) (w 0x8bc3f181fd0bfe 0x6442f5803713de 0x34000862d012a 0x1d1c02b80ea806f)))))) (q (q (q (q (q (w 0x4fc0fc86010efa 0x2404e80830ee2 0x13d42c083950c5a 0x1440008629035e) (w 0x342f580a1006e 0x2541ca8629014a 0x17fc316862100a2 0x5ca04ec001001a)) (q (w 0x27bc119822f017e 0x6442f58037013a 0x14404a83950c52 0x6000800d0c5a) (w 0x1242006c1af12d5 0x124c16440378342 0x614431405189a2 0x14841c782ea812b))) (q (q (w 0x197c09a81e707e2 0x21204ec09b012a 0xf0a042c21b0456 0xa1a050c1b300e6) (w 0x2408340a58056 0x2f633d86588177 0x19ca05fc2dd079d 0x10ac26840c9911e)) (q (w 0x3860cb834c81bf 0x3b6332835f0c4d 0x4da07ac0090695 0x240ec41018012) (w 0x41e00486f2820b 0xa42084c00904c9 0x241b3410b8012 0x4460048222821f)))) (q (q (q (w 0x8208ac00902cd 0x2430b40218012 0x24e0048092822f 0xd6a08fc0090481) (w 0x2400e412f8012 0x4c6004814c803b 0x20a099c009066d 0x3cc47840098012)) (q (w 0x2fe1dc80be8107 0x4de211846502b9 0x14e215842d00a5 0x186a09ec7470c35) (w 0x974180403b8076 0x11406383630052 0x163a01ec199007a 0x8d40ca8045811e))) (q (q (w 0x164222827a818f 0x16e4182810f070a 0x2a409e899d00a6 0x7e433f809111ea) (w 0x1cec1c38395018e 0x14e367848d0ce6 0x10dc31f81870cc5 0xcb412d80bc80b3)) (q (w 0x83c1e2831d0b72 0xb242208467074a 0xbd4260843700b2 0x19dc1ca84cd0ce6) (w 0x14c02cc677051a 0x10c070810080a7 0x10437d861b007a 0x24fc12e81e4807b))))) (q (q (q (q (w 0xb7c18e85b90592 0x13041e2803d00ae 0x46c0d1403d899a 0xa8432c861b019e) (w 0x19dc01e862f0616 0xf61ca863f011e 0x1240cc809700bd 0x163c020803d0222)) (q (w 0x1e6201ec0530136 0x87c03583a5055e 0xbd433586190cbe 0x3241c7838d0ce6) (w 0x17ec022863f007a 0x10c04d80448087 0xde2022c0590087 0xe341c789e101ca))) (q (q (w 0x126101819105ea 0xe54266808503e5 0xf42fd80430cee 0x64a01ec0450ce6) (w 0xa419588e108d6 0x186c1c28261019e 0x11601f861a8087 0x10c2c786090cb1)) (q (w 0xea433b817d0d2a 0x19cc1e283ab098e 0xf4326837b067a 0x14e40186588087) (w 0x198a02bc3c302e9 0x18bc31f80a3017e 0x14c33940598086 0x14e31f81750406)))) (q (q (q (w 0xb6430d80cf00b1 0x10c31780530d9e 0x10d409c808280bf 0x1a7430d80cf00b2) (w 0xd541bf875b00de 0x80c02983bb00be 0x10c31786cf02ea 0x17ec0d0863f0cd6)) (q (w 0x1932021c03d0c9a 0x10c07d803d023e 0x10fc0538540807b 0x80c0d5805700da) (w 0x18bc185817509d6 0x18643398191007a 0x17ec021863f0cd6 0x10e05a8880807b))) (q (q (w 0x2ea029c7750791 0x13143474057870e 0x15c01e4059891a 0xafc19f80c080af) (w 0x16202bc03d00ae 0x1be4351405984de 0x64401e838705ea 0x17f202fc15900ae)) (q (w 0x17c02e8665129a 0x62a02bc03d00ae 0x5d4318805d00b2 0x15e02b803d056e) (w 0xa8a02cc0b50181 0x18b41c389890e6e 0xadc0ba80570cea 0x132c3bd4057807a))))))) (q (q (q (q (q (q (w 0x16202bc03d00ae 0x9bc1b4405f867e 0x1b620e88ee80d7 0x1aa037c33f0079) (w 0xda2035c2f51152 0xbd4035839900da 0xf2035c8b904de 0x10744f0405f80be)) (q (w 0x19b413782f506d2 0x22e402485f280db 0x8740db404980ba 0x26ac2f981f313c2) (w 0xe0c26882c70092 0x174328825105ea 0x792024c66d1172 0x275c1aa80838eba))) (q (q (w 0x22e44a685f100da 0x1bc4ff80490cda 0x17c01e80570062 0x162024c31902b2) (w 0x12401e83191312 0x1644a685f880b3 0xf4024805d0cc2 0xf3c27980d88093)) (q (w 0x11ac3ae83ab08ee 0x16619d837b0652 0xb6402c84c906ed 0xdec19d8497023e) (w 0x12401e805700be 0x191408186268093 0x19440ef824480b3 0xf402e862700b2)))) (q (q (q (w 0xc40ac80570092 0x14ac12b851480b3 0x275c4d5836104b2 0xbd413788b900d6) (w 0x56402b89ff0146 0x4a202fc0590062 0x17ac29081a106de 0x1a941e08121049a)) (q (w 0x105c02482f510be 0x17c02b89ff076a 0xc40ac88b900b2 0x92c4d282c480b3) (w 0x9fc0d580ab0576 0x125c07686270f46 0x27fc01888b90092 0x17e02b803d00ba))) (q (q (w 0x17c024894d0bd5 0x16402f80310146 0x28c330405982b2 0x17e31e862d00ba) (w 0x16602c8049007a 0x10e02c80430079 0xf7c1d7805301d5 0x16401e84c90682)) (q (w 0x12402f80570086 0xe5c1b4403d807a 0x74c1f888048087 0xe341c785248093) (w 0x15e18f866480a7 0x96202cc3590b4d 0x3f42fe405f84d2 0x73c3f180b080d7))))) (q (q (q (q (w 0xf0c0d9801703aa 0xf400181a10b8e 0x56c021406d8406 0x9bc34887a70d6e) (w 0xa12037c03d0006 0x23e1768361145e 0x9bc0d0823702a1 0x1c041a886dc812f)) (q (w 0x29e1b085648147 0xcf4055c20304f1 0x2c415386408163 0xf4000833d0c6a) (w 0x10d205dc63d02b2 0x2bc00b80bf0032 0x80c36e85e10e02 0x6619e83bb092e))) (q (q (w 0x240c3f0824301bd 0xcf42f680190c82 0xf431c86370002 0x29200cc6330176) (w 0x5c02d898b04e2 0x8643a6870104e6 0x19d40ff82030786 0x17e40d086670cae)) (q (w 0x419e80671172 0x16e01e80190036 0xf403580ab0be1 0x9cc00882ce814b) (w 0xb8c14285d304e2 0xd5419783a90492 0x86438080170246 0x22e410182790786)))) (q (q (q (w 0x19c50f81a1067a 0x6400d803d0002 0xc4417385208023 0xbc01589210512) (w 0x8ec0f5853d0abe 0x3c10e821f03ce 0x7fc0f2869d0e9a 0x68445c80110cb6)) (q (w 0xcf402d80a5143e 0x6400d800100ce 0xe142ab400f807a 0xae1c281e48023) (w 0xbe01e8001001e 0x68446d826103c9 0x15c101800f0be6 0xf40178317067a))) (q (q (w 0x1f72007c0190036 0xbd43c7844f090a 0x11cc2fc8717099a 0x80c2f88067072a) (w 0x17b4008803d00d6 0x3a008c3d7001e 0x1cc0dd40198072 0xbe0d081ff0372)) (q (w 0x11c2688033020d 0x1c2c88041005a 0xe5423984cd0cea 0x4401e83d7001e) (w 0x7fc01781f9078a 0x287c01580190cb6 0xf418c83d700ce 0xba003c0110342)))))) (q (q (q (q (q (w 0xf5c18c80110c72 0x7e41c38480805b 0x7fc0508641005a 0x1c31c802b0c6a) (w 0x440d0831907ae 0x6e400b8238800f 0x2008c1a10376 0x372003c03d000e)) (q (w 0xe3428e8521014e 0x4410e81e7071e 0x3140ff82030d3a 0x640d088b910ea) (w 0xc6401e8067143e 0x8d409d80a28033 0xa4c28089cf0e02 0xe6c1768053134a))) (q (q (w 0x68443a88b905ea 0x5da015c38d071e 0x1a9c1578043076a 0xe3c0158125050a) (w 0x492015c26f1172 0x26ec2a483110566 0x15c43a802b0cf2 0x1c45c8a1f0032)) (q (w 0xf403381a10632 0x3c04b806c8033 0xae01e8067143e 0x244197802503c9) (w 0x9619e81f9035a 0x9dc2e982e301dd 0x5c34e804b00fe 0x9bc01281bb0e02)))) (q (q (q (w 0x19c0d08a1f0056 0x56419e800f007a 0x84c144400f8032 0x1b0413582e5103a) (w 0xed44388463090e 0x3cc272800500d2 0x68443a851b00ca 0x8741e181b3002e)) (q (w 0x18f2002c8b90d3a 0x111c046839d0ba6 0x68418c81b3000a 0x1c00786370c72) (w 0x223c1c983a4800b 0x105417a808b0d56 0x13b4259853d0c7a 0x21d431c81f906e6))) (q (q (w 0x18f200cc48d0342 0x14ec086814513ae 0x1a428e83b508c6 0x1a74032821d01e6) (w 0x5c43a86390632 0x640d081bb0e02 0x1c31b80050c82 0x14a431e4005801e)) (q (w 0x3c00282010e02 0x18d406a81e4800b 0x18f40c780b105ae 0x4641bd83c50752) (w 0x5e1018497067a 0xf432081ef11b9 0x18cc00b8633067a 0x17ca002c00f000a))))) (q (q (q (q (w 0x1e3c029400f800e 0x9bc45c8691046e 0x5e10183b510e2 0x80c00b88b900dd) (w 0x3c01e8067143e 0xdec0a14017800a 0x564137833d0232 0x1ac002800f002e)) (q (w 0x17b2007c03d000a 0x1c005800f000a 0x19c31e4005807a 0x15a003c03d0cea) (w 0xe544a6892b00aa 0x1c01e80050322 0x562003c03d00d6 0x3ec003800b823e))) (q (q (w 0x1e01e800508e6 0x2bc12385ab0c09 0x221c38085830c6a 0x3e00282030796) (w 0x23bc15682b10515 0x1d34053804901fe 0x874008851d071e 0x7cc10188f1043e)) (q (w 0x140d080371172 0x1c4ff8319001e 0x1dc42668084801f 0x3c10185f90792) (w 0x142398497072a 0x3ec005803d000e 0x401e800508e6 0x11c2684005807a)))) (q (q (q (w 0x73433e4007847e 0x1054246800b800a 0x19c31e82f513c2 0x2c0e680c2801f) (w 0xcf434c832f000a 0x3c0ac81ef1166 0x1403d80670292 0x10b437780f4801f)) (q (w 0xe1c0e680a90b72 0x1424683c50016 0xcfc21788fc8017 0x1ec00780050016) (w 0x72408f400b800a 0xc74196400f800a 0xf14008c6ef0e0a 0x3341818307003a))) (q (q (w 0x42a00bc0050392 0xc0c18383c50022 0x344de4011800a 0x5fc4da80130596) (w 0x140c880e70536 0xee40788604801b 0x278420a800d0c6e 0x18e41dd82f501ca)) (q (w 0x36002863d0016 0x6a439080e30171 0x153422d845f034e 0x18e414d89b50026) (w 0x45a009c63d0322 0x221420a837b01e2 0x66002833d0772 0x642c1818f01dd)))))))) (q (q (q (q (q (q (q (w 0xcf41b580130c6e 0x2c31e800d0c66 0x24fc221886a801b 0x1c382831d020a) (w 0x442009c005078a 0x11040b784bb0102 0x67404740138026 0x10a42b1856b0a32)) (q (w 0xe3c1c68113043e 0x226413784610f62 0x26400cc8b901ce 0x25fc34940259172) (w 0x34a015c705063a 0x4444b281d1033e 0x1484260856903ce 0x105420e802b058e))) (q (q (w 0x24ac07289e1086e 0x64417a8059078a 0x22e400583130cc2 0x1632015c00505c2) (w 0x5c2009c0050026 0x1f3c290803503ce 0x187a016c8b91332 0xe3c056826906aa)) (q (w 0x107401680150296 0xbd402c80e513c2 0x9401580130322 0x22e418c83bb013a) (w 0xb841ca8497099a 0x2e0058017001a 0x4e19e837b0105 0x5c006800b0036)))) (q (q (q (w 0xa043c881d68017 0x7a40fe89ac801b 0x594117843b083e 0xbe40ca88e7110a) (w 0xda422b809e802f 0x9bc44c89b70fd6 0x17a00dc2f51172 0x79c0aa841d0a5e)) (q (w 0x87407288ed13c2 0xae002816a804b 0xac1aa86a70af9 0x5640f280790eba) (w 0x224196400b8016 0x98401481c7060e 0x2c0f280d700ea 0x42005c013000a))) (q (q (w 0x14005842f003e 0x722005c00b067e 0xfc07c4011800a 0x2c000401383ca) (w 0xae000863e803f 0x302017c01f0c7d 0xe5400586ad0686 0x77416a4033800a)) (q (w 0x414084812f0716 0xccc00280090016 0x198c1dc86a70b1e 0x5d41af8033034a) (w 0x7c31785fb0d9e 0xce01783950016 0x4a01ac1750061 0x10bc01bc0cd03be))))) (q (q (q (q (w 0xe6002803300ba 0xe401ec1a50061 0x11cc02e85f90cc2 0x17401b40438066) (w 0x1400580330dc6 0x11cc00581b1007a 0x11cc01a40378066 0x11e01b8033006b)) (q (w 0x10e1af87190085 0x50201bc037008e 0x2406b81a30262 0x1622023c1e5000a) (w 0xe40188047034a 0xcc239805d085e 0xde00280370136 0x11cc018804302e9))) (q (q (w 0xdc00585eb0066 0x26c023857c8073 0xcc01b86e50072 0x43174033800a) (w 0xe600280d0806f 0x412021c00502d1 0x140f04047800a 0x12e00282108093)) (q (w 0xa0a02ac0050211 0x140854057800a 0x17e002829480b7 0xc0a032c00500f5) (w 0x141834069800a 0x1be002829e80db 0xdf2010c0050041 0x142174073800a)))) (q (q (q (w 0x1ee002809280eb 0x4ba03fc00501ed 0x140664081800a 0x21600281528107) (w 0x72044c0050195 0x14011401d800a 0x22e00281308047 0x3a2046c0050265)) (q (w 0x14004408f800a 0x260ef869a800b 0x7c33980750fe1 0xd4367401f8066) (w 0xfc01140938382 0xd4c26881e504be 0x12c03680690dde 0x1934008808300b6))) (q (q (w 0xcc01b802f0006 0x240ac40238016 0x2da004c0230066 0x2c004801f047a) (w 0xec03081e48013 0xbc001800900f6 0xcc0ac800b006e 0xcc03981588013)) (q (w 0x404940098012 0x7e03585fa8017 0x196a011c1610ce5 0xbe004865903da) (w 0x36a019c33d0181 0x2440478043029e 0xfe3fd846f0012 0x1fa021c04500f9)))))) (q (q (q (q (q (w 0x5c09240458022 0x47c32182f504de 0xc6432980110cae 0x196431a802f0002) (w 0x5e00485f10012 0xbe032801100dd 0xbe017800b006d 0x1a9c2a488730d51)) (q (w 0x4ac070404b8136 0x7402585830082 0xbc1da88b910e2 0x2020c0170c72) (w 0x4402086330066 0x62436040418c7e 0x103a025c359014e 0x4d402583a11022))) (q (q (w 0xed4038829d10e6 0x14c45e404b8136 0x49417282f50a4a 0x10241da88710096) (w 0x3c0ac404b84de 0xdc01788b90096 0x3e00b80410006 0x1644278a0702d9)) (q (w 0x17e417a84170d4a 0x22e408f815910e2 0xc01b802f076a 0x442fa80170082) (w 0xcc0ac4003801e 0x186c04480f8801f 0x10c03b83fb0022 0xc1eb80090022)))) (q (q (q (w 0x5e34c84c28007 0x79404483fb0025 0x72009c0090022 0x3c1ca80130666) (w 0x46000800f8022 0x196400580450ce5 0xc008800f0362 0xcfc03e40038012)) (q (w 0x17a005c003016a 0x22c027400f898a 0x924014808d0306 0x22400780650fee) (w 0x18b431283b50c02 0xc05a805d0c4e 0x12a2005c0090016 0x56401a830b0206))) (q (q (w 0x11cc02e800b0062 0x2400180b51102 0x103c096400382fa 0x1c404a83a70f8e) (w 0x1a005c003042e 0xd543974007808e 0x20fc00b8485001a 0x19c0f2808d0592)) (q (w 0x3e12e8208801b 0x4602880790115 0x1343e483250041 0x3c00882250222) (w 0x564005800d03ca 0x3e03380651172 0x444013893f0985 0x1e404240118072))))) (q (q (q (q (w 0xc7437784d7010e 0x79401c80550022 0x564005800d001e 0x2e03380651172) (w 0x360018009007d 0x1e2208443000d 0x163400382e90015 0x8c00c809d0cc2)) (q (w 0x18f4333861508e6 0x1e001864b0c5a 0x17403a83150ed9 0x2431680070ce6) (w 0xda003c5f90006 0x108c023400b80e6 0x3e1bd800d0d32 0x18f419e89c70cc2))) (q (q (w 0x17e400480030cae 0x18d2003c0070c5a 0xe1c02b40118012 0x42009c0650012) (w 0x56417a8191109e 0x2b40a540178006 0xb432a8015093a 0x17c400d841d004a)) (q (w 0x1f7c072884f08aa 0x1c17a81910242 0x22e400b80090006 0x4e00381590026) (w 0x6c402481a51305 0xdc02e83150002 0x17ac00480030026 0x99c00f40138026)))) (q (q (q (w 0x3200ac0650012 0xcf413c81f906f6 0xdc00a8011001b 0x26da008c0070026) (w 0xea4124865105c6 0xcf41bd8119001e 0x4400980370012 0x3c0068014801f)) (q (w 0x1e01b8013000e 0x1c009874b0015 0xac005c319000f 0x193432c824f0576) (w 0x2400580070002 0x20640598254801b 0x39c1ee843b0872 0x1c0018417076a))) (q (q (w 0x18a007c417140e 0x110c2118137022a 0x20401d818f024e 0xc2c3928355000a) (w 0x19ac30c800f0cc6 0x93c0498799016e 0x2c01580010cb2 0x19cc0048003000e)) (q (w 0x400685fb023a 0x600580090006 0xc00084730079 0x1e8c07687248007) (w 0x17400186450ca2 0x1c0008035092e 0x17c2001c0090016 0x5641af894f0012))))))) (q (w 0x401a84730062 0x2001c0070006 0x300e6 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h12 h28 h32 h36 h44 h52 h58 h59 h64 h74 h75 h76 h78 h79 h100 h111 h120 h122 h123 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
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
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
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
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2752600 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u32 Z1511 32),(R (R Z2699 u100 100) u120 120),Z4082⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1825 36),(R (R Z3102 u122 122) u123 123),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R (R Z2058 u100 100) u120 120),Z3491,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1191 32),(R u78 Z2371 78),Z3907,(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1579 u15 15) u63 63),Z2770,(R Z4114 u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1896 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1044 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3560,(R u21 Z1044 21)⟩,⟨(R u57 Z1239 57),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3998 u107 107),(R u57 Z1239 57)⟩⟩,⟨⟨(R u76 Z184 76),(R u101 (R u65 Z1692 65) 101),(R u127 Z2849 127),(R Z4131 u107 107)⟩,⟨Z906,(R u101 Z1939 101),(R u127 (R (R Z3262 u111 111) u123 123) 127),Z906⟩,⟨(R u21 Z1081 21),(R u76 Z2268 76),Z3745,(R u21 Z1081 21)⟩,⟨Z1316,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4026,Z1316⟩⟩,⟨⟨(R Z401 u80 80),Z1758,(R u57 Z2928 57),(R Z4150 u120 120)⟩,⟨Z942,(R Z2009 u111 111),Z3352,Z942⟩,⟨(R u21 Z1140 21),Z2343,Z3817,(R u21 Z1140 21)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4045,(R (R Z1442 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1525 u14 14),(R u37 (R u21 Z2719 21) 37),Z4086⟩,⟨(R u78 Z717 78),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u57 Z3112 57),(R u78 Z717 78)⟩,⟨Z1017,Z2064,Z3500,Z1017⟩,⟨(R u32 Z1196 32),(R u78 Z2375 78),Z3911,(R u32 Z1196 32)⟩⟩,⟨⟨(R Z87 u74 74),(R u32 Z1609 32),Z2778,Z4118⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1906 37),Z3199,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1061 85),(R (R Z2166 u74 74) u122 122),Z3613,(R u85 Z1061 85)⟩,⟨(R u57 Z1251 57),(R (R Z2483 u80 80) u111 111),Z4007,(R u57 Z1251 57)⟩⟩,⟨⟨(R u78 Z287 78),Z1712,Z2862,Z4136⟩,⟨Z922,(R u37 Z1959 37),(R u127 Z3296 127),Z922⟩,⟨(R u85 Z1104 85),(R u37 Z2284 37),Z3753,(R u85 Z1104 85)⟩,⟨(R (R Z1338 u74 74) u122 122),Z2579,(R Z4030 u120 120),(R (R Z1338 u74 74) u122 122)⟩⟩,⟨⟨(R u1 Z415 1),(R u36 Z1770 36),(R u121 Z2941 121),(R Z4155 u120 120)⟩,⟨Z946,Z2019,Z3413,Z946⟩,⟨(R u85 Z1157 85),(R Z2354 u14 14),Z3824,(R u85 Z1157 85)⟩,⟨(R u21 Z1458 21),(R Z2641 u123 123),(R Z4052 u91 91),(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u78 Z1543 78),(R u101 (R u85 Z2745 85) 101),Z4093⟩,⟨(R (R u78 (R Z723 u74 74) 78) u80 80),(R u37 Z1879 37),(R u121 Z3138 121),(R (R u78 (R Z723 u74 74) 78) u80 80)⟩,⟨Z1030,(R u57 Z2076 57),Z3506,Z1030⟩,⟨(R u32 Z1200 32),(R (R Z2406 u15 15) u63 63),Z3916,(R u32 Z1200 32)⟩⟩,⟨⟨Z141,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2799,Z4122⟩,⟨Z894,(R u37 Z1911 37),(R Z3207 u122 122),Z894⟩,⟨(R u85 Z1066 85),Z2181,Z3644,(R u85 Z1066 85)⟩,⟨Z1288,(R Z2487 u80 80),Z4014,Z1288⟩⟩,⟨⟨(R u78 Z293 78),(R u36 Z1727 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4141⟩,⟨Z926,(R u37 Z1970 37),Z3318,Z926⟩,⟨(R u85 Z1109 85),(R u101 Z2320 101),Z3757,(R u85 Z1109 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2591 u122 122),Z4036,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R u36 Z1774 36),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4159⟩,⟨Z959,Z2025,Z3420,Z959⟩,⟨(R u85 Z1167 85),Z2361,Z3868,(R u85 Z1167 85)⟩,⟨(R u85 Z1481 85),(R Z2646 u123 123),(R Z4057 u91 91),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1548 u96 96),Z2765,Z4097⟩,⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R u101 Z1891 101),Z3167,(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨Z1037,Z2117,Z3522,Z1037⟩,⟨Z1220,Z2439,(R Z3986 u91 91),Z1220⟩⟩,⟨⟨(R Z162 u12 12),(R u37 (R u1 Z1666 1) 37),Z2812,(R Z4127 u107 107)⟩,⟨Z899,(R u101 Z1934 101),(R u127 Z3246 127),Z899⟩,⟨Z1076,(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3666,Z1076⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2516 121),Z4021,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z346 79),Z1737,(R u57 Z2924 57),Z4145⟩,⟨Z930,(R u101 Z1988 101),Z3325,Z930⟩,⟨Z1129,Z2332,Z3774,Z1129⟩,⟨(R u76 Z1434 76),Z2610,Z4041,(R u76 Z1434 76)⟩⟩,⟨⟨(R u76 (R u75 Z601 75) 76),(R (R (R Z1813 u67 67) u100 100) u107 107),Z3097,(R u76 (R u75 Z601 75) 76)⟩,⟨(R (R Z988 u67 67) u91 91),(R u36 Z2030 36),Z3471,(R (R Z988 u67 67) u91 91)⟩,⟨Z1180,Z2367,Z3900,Z1180⟩,⟨Z1500,Z2688,(R (R Z4061 u91 91) u120 120),Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u32 Z1513 32),Z2700,(R Z4083 u107 107)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1831 36),(R Z3104 u122 122),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R Z2060 u100 100) u120 120),Z3493,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1192,Z2372,(R Z3908 u107 107),Z1192⟩⟩,⟨⟨(R u65 Z67 65),(R u127 (R u79 Z1595 79) 127),Z2771,Z4115⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1898 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1046 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3604,(R u21 Z1046 21)⟩,⟨(R u57 Z1242 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4000,(R u57 Z1242 57)⟩⟩,⟨⟨(R u78 Z284 78),(R u101 (R u65 Z1698 65) 101),(R u127 Z2850 127),Z4133⟩,⟨Z908,(R u101 Z1941 101),(R u127 (R (R Z3263 u111 111) u123 123) 127),Z908⟩,⟨(R u21 Z1083 21),(R (R Z2270 u100 100) u107 107),Z3746,(R u21 Z1083 21)⟩,⟨Z1325,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4027,Z1325⟩⟩,⟨⟨(R Z404 u80 80),(R Z1760 u100 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4151⟩,⟨Z943,Z2011,Z3353,Z943⟩,⟨(R u21 Z1142 21),Z2346,Z3820,(R u21 Z1142 21)⟩,⟨(R u21 Z1449 21),Z2630,(R Z4046 u120 120),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u78 Z1532 78),(R u37 (R u21 Z2720 21) 37),Z4088⟩,⟨(R (R u78 (R Z718 u74 74) 78) u80 80),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z3129 u63 63),(R (R u78 (R Z718 u74 74) 78) u80 80)⟩,⟨Z1020,(R u57 Z2067 57),Z3501,Z1020⟩,⟨(R u32 Z1197 32),Z2376,Z3913,(R u32 Z1197 32)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1614 32),Z2796,Z4119⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1907 37),Z3200,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1062 85),(R (R Z2167 u74 74) u122 122),Z3632,(R u85 Z1062 85)⟩,⟨Z1256,(R (R Z2484 u80 80) u111 111),Z4008,Z1256⟩⟩,⟨⟨(R u78 Z288 78),(R u36 Z1723 36),Z2869,(R Z4137 u120 120)⟩,⟨Z923,(R u37 Z1960 37),Z3302,Z923⟩,⟨(R u85 Z1106 85),(R u37 Z2287 37),Z3754,(R u85 Z1106 85)⟩,⟨(R (R Z1339 u74 74) u122 122),Z2586,Z4031,(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),(R u36 Z1771 36),(R u121 Z2942 121),Z4156⟩,⟨Z954,Z2020,Z3415,Z954⟩,⟨(R u85 Z1158 85),Z2356,Z3825,(R u85 Z1158 85)⟩,⟨(R u21 Z1461 21),(R Z2642 u123 123),(R Z4054 u91 91),(R u21 Z1461 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1544,(R u101 (R u85 Z2746 85) 101),Z4094⟩,⟨(R u79 (R u75 Z761 75) 79),(R u37 (R Z1888 u5 5) 37),(R u127 (R u121 Z3143 121) 127),(R u79 (R u75 Z761 75) 79)⟩,⟨Z1033,(R u57 Z2080 57),Z3517,Z1033⟩,⟨Z1201,(R (R Z2408 u15 15) u63 63),Z3982,Z1201⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2802 u120 120),(R Z4124 u107 107)⟩,⟨Z896,(R u37 Z1913 37),(R Z3209 u122 122),Z896⟩,⟨(R u85 Z1068 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3661,(R u85 Z1068 85)⟩,⟨Z1294,Z2488,Z4017,Z1294⟩⟩,⟨⟨(R Z296 u69 69),(R u36 Z1728 36),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4142⟩,⟨Z927,(R u37 Z1972 37),Z3319,Z927⟩,⟨(R u85 Z1111 85),(R Z2325 u111 111),Z3765,(R u85 Z1111 85)⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R Z2592 u122 122),Z4037,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z1782,Z3052,(R Z4162 u120 120)⟩,⟨Z962,Z2026,Z3449,Z962⟩,⟨(R u85 Z1168 85),(R u78 Z2362 78),Z3871,(R u85 Z1168 85)⟩,⟨(R u85 Z1482 85),Z2675,(R Z4058 u91 91),(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1553,Z2766,Z4098⟩,⟨(R u32 Z797 32),(R u101 Z1892 101),Z3168,(R u32 Z797 32)⟩,⟨Z1039,Z2135,Z3524,Z1039⟩,⟨(R (R Z1230 u96 96) u120 120),Z2444,Z3991,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u76 Z178 76),(R u37 (R u1 Z1672 1) 37),Z2813,(R Z4128 u107 107)⟩,⟨Z901,(R u101 Z1936 101),(R u127 (R (R Z3258 u111 111) u123 123) 127),Z901⟩,⟨(R u21 Z1077 21),Z2261,Z3668,(R u21 Z1077 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2541,Z4023,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1755,(R u57 Z2925 57),Z4146⟩,⟨Z932,(R u101 Z1996 101),Z3327,Z932⟩,⟨(R u21 Z1130 21),Z2335,Z3810,(R u21 Z1130 21)⟩,⟨Z1435,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4042,Z1435⟩⟩,⟨⟨(R u76 Z611 76),(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R Z3099 u122 122) u123 123),(R u76 Z611 76)⟩,⟨Z989,Z2031,Z3473,Z989⟩,⟨Z1182,(R u78 Z2368 78),Z3901,Z1182⟩,⟨(R u32 Z1501 32),(R (R Z2694 u100 100) u120 120),(R Z4062 u91 91),(R u32 Z1501 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1515 32),(R u37 (R u21 Z2710 21) 37),(R Z4084 u107 107)⟩,⟨(R u78 Z705 78),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3105,(R u78 Z705 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R Z2062 u100 100) u120 120),Z3495,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1193 32),(R u78 Z2373 78),Z3909,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z68 65),(R u127 (R u79 Z1599 79) 127),Z2776,Z4116⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2154,Z3610,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u57 Z1245 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4002,(R u57 Z1245 57)⟩⟩,⟨⟨Z285,(R u101 (R u65 Z1703 65) 101),(R u127 Z2852 127),Z4134⟩,⟨Z920,Z1957,(R u127 Z3291 127),Z920⟩,⟨(R u21 Z1085 21),(R u37 Z2278 37),Z3749,(R u21 Z1085 21)⟩,⟨(R Z1336 u122 122),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4028,(R Z1336 u122 122)⟩⟩,⟨⟨(R Z405 u80 80),(R Z1761 u100 100),(R u121 Z2939 121),Z4152⟩,⟨Z944,(R u36 Z2016 36),Z3357,Z944⟩,⟨(R u21 Z1144 21),(R Z2351 u14 14),Z3821,(R u21 Z1144 21)⟩,⟨(R u21 Z1452 21),Z2636,Z4047,(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1533,(R u101 (R u85 Z2736 85) 101),Z4090⟩,⟨(R (R u78 (R Z719 u74 74) 78) u80 80),(R u37 Z1873 37),(R u127 (R u121 Z3132 121) 127),(R (R u78 (R Z719 u74 74) 78) u80 80)⟩,⟨Z1022,(R u57 Z2070 57),Z3503,Z1022⟩,⟨Z1198,Z2383,(R Z3914 u120 120),Z1198⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1620 32),Z2797,(R Z4120 u120 120)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1908 37),(R Z3205 u122 122),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1064 85),(R (R Z2168 u74 74) u122 122),Z3635,(R u85 Z1064 85)⟩,⟨(R u121 Z1268 121),(R (R Z2485 u80 80) u111 111),(R Z4010 u120 120),(R u121 Z1268 121)⟩⟩,⟨⟨(R u78 Z290 78),(R u36 Z1724 36),Z2875,Z4138⟩,⟨Z924,(R u37 Z1961 37),(R (R Z3316 u96 96) u120 120),Z924⟩,⟨(R u85 Z1107 85),(R u37 Z2290 37),Z3755,(R u85 Z1107 85)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z2588 u122 122),Z4032,(R (R Z1340 u74 74) u122 122)⟩⟩,⟨⟨Z469,(R u36 Z1772 36),(R u121 Z2943 121),Z4157⟩,⟨Z956,(R u36 Z2022 36),Z3417,Z956⟩,⟨(R u85 Z1159 85),Z2358,Z3854,(R u85 Z1159 85)⟩,⟨(R u21 Z1462 21),(R Z2644 u123 123),(R (R Z4055 u91 91) u107 107),(R u21 Z1462 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u78 Z1545 78),Z2753,(R Z4095 u120 120)⟩,⟨(R u79 (R u75 Z762 75) 79),(R u101 Z1889 101),(R u127 (R u121 Z3144 121) 127),(R u79 (R u75 Z762 75) 79)⟩,⟨Z1034,(R u121 Z2096 121),Z3519,Z1034⟩,⟨(R u32 Z1202 32),Z2435,Z3984,(R u32 Z1202 32)⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2803 u120 120),(R Z4125 u107 107)⟩,⟨Z897,(R u101 Z1932 101),(R Z3210 u122 122),Z897⟩,⟨(R u85 Z1073 85),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3663,(R u85 Z1073 85)⟩,⟨Z1296,(R u57 Z2490 57),(R Z4018 u91 91),Z1296⟩⟩,⟨⟨(R u79 Z334 79),Z1729,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4143⟩,⟨Z928,(R u101 Z1985 101),Z3321,Z928⟩,⟨(R u85 Z1112 85),Z2329,Z3769,(R u85 Z1112 85)⟩,⟨(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),(R Z2593 u122 122),Z4039,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u76 (R u75 Z599 75) 76),Z1785,Z3095,(R Z4163 u120 120)⟩,⟨Z969,(R u36 Z2028 36),Z3469,Z969⟩,⟨(R u85 Z1170 85),(R u78 Z2365 78),Z3872,(R u85 Z1170 85)⟩,⟨(R u85 Z1490 85),Z2677,(R Z4059 u91 91),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u32 Z1554 32),Z2767,Z4099⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R u101 Z1894 101),Z3178,(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨Z1040,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3525,Z1040⟩,⟨(R (R Z1232 u96 96) u120 120),Z2450,Z3992,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨Z179,(R u37 (R u1 Z1677 1) 37),(R Z2830 u63 63),(R (R Z4129 u107 107) u120 120)⟩,⟨Z903,(R u101 Z1937 101),(R u127 (R Z3259 u123 123) 127),Z903⟩,⟨(R u21 Z1078 21),(R u76 Z2262 76),Z3670,(R u21 Z1078 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2547,(R Z4024 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z353,Z1756,(R u57 Z2926 57),Z4148⟩,⟨Z936,(R u101 Z1997 101),Z3328,Z936⟩,⟨(R u21 Z1131 21),Z2340,Z3814,(R u21 Z1131 21)⟩,⟨(R u76 Z1436 76),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4043,(R u76 Z1436 76)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),(R u36 Z1819 36),(R (R Z3100 u122 122) u123 123),(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,⟨Z990,Z2046,Z3488,Z990⟩,⟨(R u32 Z1187 32),Z2369,(R Z3902 u91 91),(R u32 Z1187 32)⟩,⟨(R u32 Z1504 32),(R (R Z2696 u100 100) u120 120),(R Z4063 u91 91),(R u32 Z1504 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1518,(R u37 (R u21 Z2716 21) 37),Z4085⟩,⟨(R u78 Z707 78),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u57 Z3111 57),(R u78 Z707 78)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R Z2063 u100 100) u120 120),Z3496,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1195,(R u78 Z2374 78),Z3910,Z1195⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1608 32),Z2777,Z4117⟩,⟨(R u85 (R u65 Z862 65) 85),Z1905,Z3198,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1060 85),(R Z2164 u122 122),Z3612,(R u85 Z1060 85)⟩,⟨(R u57 Z1248 57),Z2478,Z4004,(R u57 Z1248 57)⟩⟩,⟨⟨Z286,(R u101 (R u65 Z1704 65) 101),(R Z2855 u120 120),Z4135⟩,⟨Z921,Z1958,(R u127 Z3293 127),Z921⟩,⟨(R u85 Z1103 85),(R u37 Z2281 37),Z3752,(R u85 Z1103 85)⟩,⟨(R (R Z1337 u74 74) u122 122),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4029,(R (R Z1337 u74 74) u122 122)⟩⟩,⟨⟨(R u1 Z414 1),Z1765,(R u121 Z2940 121),(R Z4154 u120 120)⟩,⟨Z945,(R u36 Z2017 36),Z3412,Z945⟩,⟨(R u85 Z1156 85),(R Z2353 u14 14),Z3823,(R u85 Z1156 85)⟩,⟨(R u21 Z1456 21),Z2639,Z4048,(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨Z35,(R u78 Z1536 78),(R u101 (R u85 Z2742 85) 101),Z4092⟩,⟨(R (R u78 (R Z720 u74 74) 78) u80 80),(R u37 Z1875 37),(R u121 Z3137 121),(R (R u78 (R Z720 u74 74) 78) u80 80)⟩,⟨Z1028,(R u57 Z2074 57),Z3505,Z1028⟩,⟨(R u32 Z1199 32),Z2387,Z3915,(R u32 Z1199 32)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2798,Z4121⟩,⟨Z883,(R u37 Z1910 37),(R Z3206 u122 122),Z883⟩,⟨(R u85 Z1065 85),(R (R Z2169 u74 74) u122 122),Z3639,(R u85 Z1065 85)⟩,⟨(R (R Z1282 u73 73) u91 91),(R (R Z2486 u80 80) u111 111),Z4012,(R (R Z1282 u73 73) u91 91)⟩⟩,⟨⟨(R u78 Z291 78),(R u36 Z1726 36),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4139⟩,⟨Z925,(R u37 Z1969 37),Z3317,Z925⟩,⟨(R u85 Z1108 85),(R u101 Z2311 101),Z3756,(R u85 Z1108 85)⟩,⟨Z1352,(R Z2589 u122 122),(R Z4034 u91 91),Z1352⟩⟩,⟨⟨Z479,(R u36 Z1773 36),(R u121 Z2944 121),Z4158⟩,⟨Z957,(R u36 Z2023 36),Z3418,Z957⟩,⟨(R u85 Z1166 85),(R u78 Z2359 78),Z3866,(R u85 Z1166 85)⟩,⟨(R u85 Z1475 85),(R Z2645 u123 123),(R Z4056 u91 91),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u78 Z1546 78),Z2764,(R Z4096 u120 120)⟩,⟨(R u79 (R u75 Z767 75) 79),(R u101 Z1890 101),Z3158,(R u79 (R u75 Z767 75) 79)⟩,⟨Z1036,(R (R Z2112 u73 73) u107 107),Z3521,Z1036⟩,⟨Z1214,Z2437,(R Z3985 u91 91),Z1214⟩⟩,⟨⟨(R u36 Z160 36),Z1659,Z2806,(R Z4126 u107 107)⟩,⟨Z898,(R u101 Z1933 101),(R u127 Z3239 127),Z898⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3665,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1305,Z2511,Z4020,Z1305⟩⟩,⟨⟨(R u79 Z335 79),Z1732,(R u57 Z2923 57),(R Z4144 u120 120)⟩,⟨Z929,(R u101 Z1987 101),Z3322,Z929⟩,⟨Z1128,Z2330,Z3773,Z1128⟩,⟨(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),Z2594,(R Z4040 u107 107),(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u76 (R u75 Z600 75) 76),Z1791,Z3096,Z4165⟩,⟨(R (R Z983 u67 67) u91 91),(R u36 Z2029 36),Z3470,(R (R Z983 u67 67) u91 91)⟩,⟨(R u85 Z1171 85),Z2366,Z3899,(R u85 Z1171 85)⟩,⟨Z1496,Z2682,(R Z4060 u91 91),Z1496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1558 32),Z2768,Z4100⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1895 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1041,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3559,Z1041⟩,⟨Z1235,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3996,Z1235⟩⟩,⟨⟨(R u76 Z181 76),(R u37 (R u1 Z1678 1) 37),(R Z2832 u63 63),(R Z4130 u107 107)⟩,⟨Z904,(R u101 Z1938 101),(R u127 (R (R Z3260 u111 111) u123 123) 127),Z904⟩,⟨(R u21 Z1080 21),(R u76 Z2265 76),Z3742,(R u21 Z1080 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2560,Z4025,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z400 u80 80),Z1757,(R u57 Z2927 57),Z4149⟩,⟨Z941,(R u101 Z2000 101),Z3351,Z941⟩,⟨(R u21 Z1133 21),Z2341,Z3816,(R u21 Z1133 21)⟩,⟨(R u76 Z1440 76),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4044,(R u76 Z1440 76)⟩⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1822 36),(R (R Z3101 u122 122) u123 123),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨Z992,Z2052,Z3489,Z992⟩,⟨Z1189,(R u78 Z2370 78),Z3905,Z1189⟩,⟨Z1507,(R (R Z2698 u100 100) u120 120),Z4081,Z1507⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
