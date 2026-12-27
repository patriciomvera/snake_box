import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2693846 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452239) (lf 9076798002144061571270) (lf 16980598971)) (node (lf 110510650499205) (lf 139100906021045) (lf 53332690001999) (lf 3227941)) (node (lf 1237015) (lf 119311039013063) (lf 128108608413863) (lf 3244399)) (node (lf 55528894341157) (lf 62128917192781) (lf 131957436039342) (lf 136352864600136))) (node (node (lf 9463472261) (lf 11879686289) (lf 136904298930389) (lf 9445872513899808129212)) (node (lf 11745222791) (lf 55531042086981) (lf 53332690051105) (lf 3244337)) (node (lf 963853893275631750) (lf 1679437) (lf 136904835915977) (lf 131951059927056)) (node (lf 1324114368224616454) (lf 132506252353737) (lf 8892402629997261095088) (lf 126458870415456))) (node (node (lf 4764917767) (lf 29140480991253) (lf 6376087635) (lf 17248952545)) (node (lf 1543675923) (lf 47834058006599) (lf 9445746396616225063072) (lf 3293511)) (node (lf 18924920850) (lf 14832738445) (lf 62129722662989) (lf 1638472)) (node (lf 11342749833) (lf 14698586323) (lf 2056439) (lf 11342749833))) (node (node (lf 22541666164741) (lf 1482905) (lf 68725718556749) (lf 3244303)) (node (lf 29138736029715) (lf 127008023109831) (lf 130307766132901) (lf 3293533)) (node (lf 10805780625) (lf 14027448463) (lf 139104127590573) (lf 131952670539816)) (node (lf 3984766962290204639244) (lf 9003002018649834406036) (lf 16980549813) (lf 3984766962290204639244)))) (node (node (node (lf 1106053) (lf 62125695672361) (lf 9076798002144061472918) (lf 68727732019293)) (node (lf 110512261177481) (lf 1548465) (lf 6376054863) (lf 3211559)) (node (lf 47830433718279) (lf 7969930299079227113608) (lf 9076870068535266394278) (lf 3252619)) (node (lf 125905692598437) (lf 62127843385361) (lf 62129856946225) (lf 125358553464916))) (node (node (lf 10000375941) (lf 132503030800529) (lf 136903762026649) (lf 1007711)) (node (lf 44533509529617) (lf 11953940565911115702276) (lf 53332622934048) (lf 3244349)) (node (lf 18143619768329) (lf 6241755205) (lf 132506789388489) (lf 98966247473176)) (node (lf 126455515504774) (lf 8855446076609906966728) (lf 1007715) (lf 126459138850916))) (node (node (lf 11208302727) (lf 29140413874196) (lf 14832853147) (lf 3195139)) (node (lf 3422740499) (lf 56629748359175) (lf 15504023779) (lf 3244363)) (node (lf 119859250946194) (lf 6376005711) (lf 62129722466349) (lf 1867876)) (node (lf 1532077) (lf 14698569875) (lf 2056419) (lf 1532077))) (node (node (lf 40133852274697) (lf 2039977) (lf 123709890978005) (lf 3277077)) (node (lf 46730922074117) (lf 963883583378350214) (lf 8707908163813707907236) (lf 3162467)) (node (lf 15100813457) (lf 16040845519) (lf 1135037413527748780) (lf 123157382692916)) (node (lf 12684992677) (lf 1761367) (lf 16712130791) (lf 12684992677)))) (node (node (node (lf 1089541) (lf 1369155862660481040) (lf 136903762043093) (lf 68727664902204)) (node (lf 112161729912964) (lf 140750106263712) (lf 123710025162959) (lf 3162411)) (node (lf 10256777027746147745798) (lf 8560262142083443753096) (lf 9076870067985174806694) (lf 1179664)) (node (lf 125906229436549) (lf 123709085573321) (lf 62129789599792) (lf 138552693194836))) (node (node (lf 13221666949) (lf 434227) (lf 8265118743802991411352) (lf 141304224751841)) (node (lf 2951695242168969052172) (lf 117111478853765) (lf 123709890961617) (lf 3178821)) (node (lf 17593863946248) (lf 14027432133) (lf 136905372803273) (lf 123155503644696)) (node (lf 26940786663433) (lf 5839167571) (lf 811059) (lf 131956831289446))) (node (node (lf 13355901063) (lf 12148056213) (lf 9224371956933029675162) (lf 3293443)) (node (lf 10403094675) (lf 12027736546106405347334) (lf 59930162520101) (lf 3211601)) (node (lf 122056529363094) (lf 5302181903) (lf 13429788193594314162220) (lf 2064508)) (node (lf 3288703013) (lf 50583239802948) (lf 1859763) (lf 3288703013))) (node (node (lf 79791760533807327459983364) (lf 16845856923) (lf 139103322218709) (lf 3326235)) (node (lf 10182981044251920580612) (lf 44535120453701) (lf 1892455) (lf 3342691)) (node (lf 15100813457) (lf 1712209) (lf 7584211023) (lf 136351522422836)) (node (lf 15906349229) (lf 51682885648454) (lf 2039929) (lf 15906349229)))) (node (node (node (lf 2483134469) (lf 16174686383) (lf 123709622509721) (lf 139105067180253)) (node (lf 113809185431687) (lf 42336097181701) (lf 14967038159) (lf 3309867)) (node (lf 14429659287) (lf 1695949) (lf 128108608659625) (lf 116557896908816)) (node (lf 2751782919) (lf 123709085573265) (lf 141303419347153) (lf 131955757547606))) (node (node (lf 2617319431) (lf 12148170899) (lf 6376104027) (lf 17249050849)) (node (lf 7674638256168252850316) (lf 954875284611965060) (lf 8302034753247350751392) (lf 3293509)) (node (lf 10268876937) (lf 14832738501) (lf 9150666052579047833768) (lf 136349643374616)) (node (lf 26391030841352) (lf 5839151123) (lf 2056437) (lf 138554572243056))) (node (node (lf 22541666164743) (lf 3422871575) (lf 68725718605909) (lf 3178765)) (node (lf 12013723795) (lf 113812943986823) (lf 59380406698020) (lf 3227987)) (node (lf 53328528744465) (lf 4058707078566841466894) (lf 132507057823917) (lf 117659019165736)) (node (lf 3020201997) (lf 121510599237829) (lf 16712114405) (lf 3020201997))) (node (node (lf 110510650499207) (lf 173726931255340) (lf 1135030266232520908) (lf 3293473)) (node (lf 117108257235077) (lf 40136872591368) (lf 60480052543558) (lf 3309933)) (node (lf 55528357437477) (lf 53331750412305) (lf 132507192058031) (lf 123158724870216)) (node (lf 11879702671) (lf 119311441748167) (lf 1024123) (lf 11879702671))))) (node (node (node (node (lf 155653) (lf 1071953480082833550) (lf 8191327264458147414166) (lf 16846119099)) (node (lf 110511187370117) (lf 16980091061) (lf 6510338135) (lf 3309861)) (node (lf 1677910035) (lf 114912455614601) (lf 127008828350631) (lf 3285391)) (node (lf 55528894275589) (lf 53331750395921) (lf 131407076245678) (lf 138551887888456))) (node (node (lf 10000343173) (lf 16174686381) (lf 123709622493337) (lf 9335178535360133824700)) (node (lf 113811198697607) (lf 55531042021381) (lf 53332689952801) (lf 3260721)) (node (lf 1253401) (lf 5436448837) (lf 136904835915945) (lf 138548129792016)) (node (lf 127005338443943) (lf 123709085524113) (lf 9445818464107209818288) (lf 131956428636256))) (node (node (lf 4765048839) (lf 33538661720085) (lf 4501428942933745877018) (lf 1157563659344281824)) (node (lf 1812111379) (lf 56630151028807) (lf 1859683) (lf 3342663)) (node (lf 18925436955) (lf 15906480269) (lf 62129722662957) (lf 1736788)) (node (lf 8560081976655523119240) (lf 14295916691) (lf 2023651) (lf 8560081976655523119240))) (node (node (lf 40133852209157) (lf 2039989) (lf 12839366271999406669900) (lf 3293455)) (node (lf 46730922074131) (lf 118211393151111) (lf 130307497435301) (lf 3342685)) (node (lf 1319065) (lf 14966972615) (lf 139104127393965) (lf 136350717116456)) (node (lf 11879686309) (lf 9002984002601856041108) (lf 16443547861) (lf 11879686309)))) (node (node (node (lf 1204357) (lf 62125695639569) (lf 9076798001593970114710) (lf 68727731888189)) (node (lf 110512261243017) (lf 1548449) (lf 12913153249393756520526) (lf 3227943)) (node (lf 5838675991) (lf 8560226109437932765320) (lf 8781695141208057757862) (lf 3187075)) (node (lf 125906229469349) (lf 62128917192721) (lf 62129856716849) (lf 126458065109076))) (node (node (lf 11074117765) (lf 16174686353) (lf 136904298930377) (lf 909407)) (node (lf 1771031555610981269512) (lf 117111747322053) (lf 53332622835744) (lf 3277117)) (node (lf 18143619751945) (lf 7315497029) (lf 132506789388457) (lf 109961363914776)) (node (lf 1384489) (lf 8855378520966094717072) (lf 1007699) (lf 131956697071716))) (node (node (lf 13355786375) (lf 32988905898004) (lf 16846151899) (lf 3227907)) (node (lf 5570224147) (lf 56630687948871) (lf 15436906723) (lf 3260747)) (node (lf 10805797015) (lf 7449747535) (lf 68726792429645) (lf 1884262)) (node (lf 1532079) (lf 1744981) (lf 2056403) (lf 1532079))) (node (node (lf 40134926016521) (lf 2039961) (lf 139103322218715) (lf 3326229)) (node (lf 46732801155093) (lf 1035941177416278150) (lf 9003056068993060733092) (lf 3195235)) (node (lf 1843361) (lf 14966972559) (lf 1957999) (lf 125356405981236)) (node (lf 11611185293) (lf 52232641470535) (lf 16712130775) (lf 11611185293)))) (node (node (node (lf 1409359877) (lf 11879702697) (lf 119311441764505) (lf 68727664771132)) (node (lf 148439304364038) (lf 1613893) (lf 15101321431) (lf 3195179)) (node (lf 10268893331) (lf 647245) (lf 132506789404901) (lf 92368640737296)) (node (lf 810742502202318980) (lf 132505178595529) (lf 62129655382064) (lf 123159664394326))) (node (node (lf 13221798021) (lf 3557187603) (lf 9150562459341049888920) (lf 17249050873)) (node (lf 6493974569610265067656) (lf 125907571875973) (lf 123709890961569) (lf 3195205)) (node (lf 17593863929864) (lf 14832771277) (lf 132506789159081) (lf 125354526933016)) (node (lf 26940786647049) (lf 6107603027) (lf 679987) (lf 136354877866086))) (node (node (lf 13356032135) (lf 9002857884217955877012) (lf 1810525) (lf 3326211)) (node (lf 12013707411) (lf 12027736550504854511622) (lf 55531981545509) (lf 3244369)) (node (lf 122056529363086) (lf 7449862223) (lf 13429788191944442740780) (lf 98967321215016)) (node (lf 4094042157) (lf 50583239802900) (lf 1728691) (lf 4094042157))) (node (node (lf 79791760605864921497911300) (lf 1126003273486450842) (lf 139103322218701) (lf 3178785)) (node (lf 10182981059645083369476) (lf 40136939708425) (lf 61029808365639) (lf 3178861)) (node (lf 1351717) (lf 53331750412361) (lf 7449927759) (lf 138550545711156)) (node (lf 15906218125) (lf 51682885648406) (lf 16712130777) (lf 15906218125)))) (node (node (node (lf 2483200005) (lf 132503030849681) (lf 136903762043081) (lf 9445872513900345131228)) (node (lf 11745239183) (lf 55531042054213) (lf 1008928926708973774) (lf 3326251)) (node (lf 118207768879239) (lf 1794253) (lf 136905372803303) (lf 117657408552976)) (node (lf 6912548903) (lf 123709085556937) (lf 132507057660081) (lf 136353804124246))) (node (node (lf 4764803079) (lf 12550824083) (lf 6241869907) (lf 141303956250849)) (node (lf 7674638256168252850312) (lf 1026932878649892996) (lf 9445746397716005191840) (lf 3342661)) (node (lf 14563877013) (lf 15906480325) (lf 9150666052578913616040) (lf 138548666662936)) (node (lf 26391030824968) (lf 6107586579) (lf 2007267) (lf 26391030824968))) (node (node (lf 40133852209159) (lf 319511) (lf 53332555767885) (lf 3244301)) (node (lf 12013756563) (lf 127008023060679) (lf 55531914428452) (lf 3277139)) (node (lf 158331889188880) (lf 14027448519) (lf 139104396091597) (lf 123156577386536)) (node (lf 7315234853) (lf 121510330671253) (lf 16712114389) (lf 7315234853))) (node (node (lf 92919001325703) (lf 173731159187508) (lf 1826911) (lf 3326241)) (node (lf 117110136316053) (lf 43985364631560) (lf 60480052543526) (lf 3342701)) (node (lf 29139809902597) (lf 53331750395977) (lf 132507191861423) (lf 125357748158536)) (node (lf 16040468655) (lf 122610110881991) (lf 8389615707) (lf 16040468655))))) (node (node (node (node (lf 155655) (lf 1450033) (lf 9076798002144061571222) (lf 138555311210682)) (node (lf 110512261111941) (lf 16980091053) (lf 6510338127) (lf 3326245)) (node (lf 47830433718291) (lf 114912455598217) (lf 131407143297191) (lf 3309935)) (node (lf 10773348923201055662084) (lf 62128917192777) (lf 1974385) (lf 117661971955796))) (node (node (lf 11074084997) (lf 11879653521) (lf 136903762026697) (lf 9445872510601273245884)) (node (lf 13892968591) (lf 11953868503918762827780) (lf 53332555735073) (lf 3326257)) (node (lf 18143619768341) (lf 6241787981) (lf 128108608430249) (lf 1245208)) (node (lf 127005338427527) (lf 132505178546321) (lf 9445818464106941382832) (lf 136354475212896))) (node (node (lf 9597689991) (lf 32988906012708) (lf 14967087323) (lf 3162371)) (node (lf 3422724115) (lf 56630687899719) (lf 6913040483) (lf 3162443)) (node (lf 12550627475) (lf 1695823) (lf 68727060930637) (lf 1753174)) (node (lf 2441260) (lf 14698602707) (lf 2023635) (lf 2441260))) (node (node (lf 40134925950981) (lf 16711590041) (lf 12839492374438441861196) (lf 3178773)) (node (lf 46732801122323) (lf 127007486173319) (lf 9003074085041039229124) (lf 3211615)) (node (lf 15100813465) (lf 16040714439) (lf 1080994217999302828) (lf 109963242962996)) (node (lf 11879686285) (lf 9003002017000365523092) (lf 16443547829) (lf 11879686285)))) (node (node (node (lf 1204359) (lf 1369121227708629008) (lf 123709622509781) (lf 68726792364093)) (node (lf 6198790635083801870468) (lf 2105521) (lf 123710025195735) (lf 3309863)) (node (lf 5838659603) (lf 8560262138234951729288) (lf 9076843046387410583718) (lf 3219847)) (node (lf 125905424130181) (lf 101553310987325458780586000) (lf 62129789829200) (lf 131955623329876))) (node (node (lf 13221601413) (lf 8855234388183685070992) (lf 123709622395033) (lf 8188182622)) (node (lf 2951623176328392572936) (lf 125907840344261) (lf 53332488618016) (lf 3326269)) (node (lf 17593863946260) (lf 7315628109) (lf 136904835899593) (lf 116558433779736)) (node (lf 26940786663461) (lf 8855446076609906966672) (lf 1007667) (lf 136354743648356))) (node (node (lf 13355835527) (lf 12148170901) (lf 14967070875) (lf 3252619)) (node (lf 3025491222364862709779) (lf 56630687883271) (lf 1876069) (lf 3293515)) (node (lf 87971266216078) (lf 6375989319) (lf 68726792429613) (lf 1966192)) (node (lf 12483674284) (lf 46734814781461) (lf 2056371) (lf 12483674284))) (node (node (lf 40134926082057) (lf 136351522816152) (lf 139103053766869) (lf 3277079)) (node (lf 46732801122309) (lf 1035945575865442438) (lf 9003074083391570215076) (lf 3228003)) (node (lf 10805780625) (lf 16040714383) (lf 7584211047) (lf 126455917625396)) (node (lf 15906218149) (lf 47834326425623) (lf 16577781975) (lf 15906218149)))) (node (node (node (lf 2483101701) (lf 132503030849705) (lf 123709622509769) (lf 68726725247036)) (node (lf 9731956871) (lf 46734412161093) (lf 15101321423) (lf 3244331)) (node (lf 118207768879251) (lf 745551) (lf 136904835916005) (lf 98965710602256)) (node (lf 1026915284316102788) (lf 114912858284177) (lf 132507192107217) (lf 125358687682646))) (node (node (lf 1105927) (lf 417811) (lf 9150593986187843141784) (lf 141304224686305)) (node (lf 7674566190327676371080) (lf 125908377247941) (lf 123709622460577) (lf 3227973)) (node (lf 10268893333) (lf 15906513101) (lf 8855486620552901755048) (lf 126454038577176)) (node (lf 26391030841380) (lf 5704933395) (lf 67076786634802) (lf 138553901154406))) (node (node (lf 1122313) (lf 417831) (lf 53332555817045) (lf 3350935)) (node (lf 14161191059) (lf 118211393167559) (lf 59930162274341) (lf 3293521)) (node (lf 122056529330318) (lf 6375989263) (lf 139104396091621) (lf 109962437656616)) (node (lf 7315267629) (lf 46734747664404) (lf 9224480056518695862450) (lf 7315267629))) (node (node (lf 79791760605869319544422404) (lf 1548349) (lf 139103053717709) (lf 3211553)) (node (lf 117108257235091) (lf 43985364631620) (lf 56631493189671) (lf 3195245)) (node (lf 29140078370853) (lf 62127843434569) (lf 1648379043718676558) (lf 116561655005256)) (node (lf 8707709976289488437388) (lf 47834259308566) (lf 9445854497302812360920) (lf 8707709976289488437388)))) (node (node (node (lf 4630683653) (lf 11879686313) (lf 119311441666201) (lf 9445872513900345131196)) (node (lf 13892722831) (lf 46734143692805) (lf 1843297) (lf 3178801)) (node (lf 14429642899) (lf 1794255) (lf 132506789404873) (lf 125353990062096)) (node (lf 56627600613383) (lf 132505178579145) (lf 9445818464107210014928) (lf 138552827412566))) (node (node (lf 1543626759) (lf 102266662445202) (lf 8255152219) (lf 17249018097)) (node (lf 7674638256168252833928) (lf 1026937276964839556) (lf 9445746397716005126304) (lf 3211591)) (node (lf 7969714099905612644488) (lf 13758931085) (lf 1941613) (lf 1376296)) (node (lf 11342766245) (lf 12470404365078758055954) (lf 2007251) (lf 11342766245))) (node (node (lf 40134925950983) (lf 3355754518) (lf 68725987057749) (lf 3260685)) (node (lf 14161240211) (lf 118210990497927) (lf 59380406452260) (lf 3178845)) (node (lf 158336117121048) (lf 14966989007) (lf 139104396091565) (lf 125355600674856)) (node (lf 4094009357) (lf 9003002018649834406084) (lf 16980549861) (lf 4094009357))) (node (node (lf 110511187370119) (lf 173731159187500) (lf 53332690034775) (lf 3178789)) (node (lf 117110136283269) (lf 43985364615176) (lf 56631426072614) (lf 3162479)) (node (lf 55528894308389) (lf 62127843418185) (lf 131407143362735) (lf 126457259802696)) (node (lf 11745419407) (lf 119311441649815) (lf 1007707) (lf 11745419407))))) (node (node (node (node (lf 141838207991812) (lf 26941055115281) (lf 9076770979996205891734) (lf 2072701)) (node (lf 110511187435657) (lf 139100905971885) (lf 6376087639) (lf 3162407)) (node (lf 1677910023) (lf 8560262142083443769540) (lf 9076870068535266394310) (lf 3342703)) (node (lf 10773348927599370608644) (lf 53331750363153) (lf 62129856946257) (lf 123159530176596))) (node (node (lf 13221568645) (lf 16174686377) (lf 119311307448473) (lf 1007727)) (node (lf 26940249612297) (lf 11953940561512800755716) (lf 53332622934096) (lf 3178813)) (node (lf 13745439023113) (lf 7315529805) (lf 136905372803301) (lf 92369177608216)) (node (lf 95668787273862) (lf 132506252353681) (lf 9445818463007429755056) (lf 138553498501216))) (node (node (lf 10134560903) (lf 32988906012692) (lf 16846135515) (lf 3187075)) (node (lf 5570207763) (lf 47833655336967) (lf 194620404039779) (lf 3195211)) (node (lf 14698111123) (lf 5436465223) (lf 68727060930605) (lf 1835104)) (node (lf 1433773) (lf 14430134419) (lf 2023603) (lf 1433773))) (node (node (lf 22541666230281) (lf 1384601) (lf 12839492372788973043788) (lf 3227925)) (node (lf 29138736029701) (lf 127008023044231) (lf 9003074085041039229092) (lf 3318163)) (node (lf 1319057) (lf 13893165199) (lf 1135039063399170220) (lf 116560312827956)) (node (lf 15906250925) (lf 9003002018649834291348) (lf 16443416757) (lf 15906250925)))) (node (node (node (lf 9798992004) (lf 1369155862660481064) (lf 119311441764553) (lf 68727664902236)) (node (lf 1207006484530044932) (lf 2105505) (lf 15101321435) (lf 3326247)) (node (lf 5838659591) (lf 8560262142083443769480) (lf 9076870068535266164902) (lf 83572547584016)) (node (lf 125906229502117) (lf 101553901283135817486237712) (lf 62129789829168) (lf 136353669906516))) (node (node (lf 11074183301) (lf 1466419) (lf 136903761928345) (lf 141304224751857)) (node (lf 2951695233922430500872) (lf 125908377215173) (lf 123710025212121) (lf 3350935)) (node (lf 13745371906056) (lf 6241755149) (lf 128108474212521) (lf 117657945423896)) (node (lf 22542605918217) (lf 1728595) (lf 811091) (lf 138553766936676))) (node (node (lf 11208417415) (lf 12685058213) (lf 14698569883) (lf 3260675)) (node (lf 10134659219) (lf 12027664488512367419398) (lf 59930162520133) (lf 3342667)) (node (lf 999887088542466190) (lf 7449731143) (lf 13429734148748914294828) (lf 2031736)) (node (lf 1417261) (lf 51132995510293) (lf 1859795) (lf 1417261))) (node (node (lf 79790579942186610048679940) (lf 12550824091) (lf 123709890928845) (lf 3244315)) (node (lf 10182836929063844724740) (lf 1646665) (lf 9003074085041038983332) (lf 3309923)) (node (lf 15100813465) (lf 8781650092566125265038) (lf 62129856897103) (lf 131953475846196)) (node (lf 12684992653) (lf 52232641372183) (lf 136356019618006) (lf 12684992653)))) (node (node (node (lf 4630585349) (lf 11879702673) (lf 136904298930391) (lf 141304224768221)) (node (lf 96216999387271) (lf 55530505183301) (lf 14967070935) (lf 3260715)) (node (lf 10268893319) (lf 181425459019852) (lf 128108608659657) (lf 109960827043856)) (node (lf 1368103) (lf 132506252353743) (lf 141303419363537) (lf 126458199326806))) (node (node (lf 1543577607) (lf 12550840499) (lf 9150593986187708924056) (lf 17249050865)) (node (lf 7674638247921714299016) (lf 125908377182341) (lf 9445746397716005191888) (lf 3260741)) (node (lf 10805780629) (lf 14027432077) (lf 9150634525732254580904) (lf 131951596797976)) (node (lf 22542538801160) (lf 6107619411) (lf 2023669) (lf 136355548954736))) (node (node (lf 40133315338247) (lf 417815) (lf 68725987057755) (lf 3178761)) (node (lf 10403111059) (lf 127007486189767) (lf 59380406698052) (lf 3162451)) (node (lf 1318945) (lf 7449731087) (lf 132507057823949) (lf 116559507521576)) (node (lf 4094009381) (lf 50583239688212) (lf 16980582645) (lf 4094009381))) (node (node (lf 84122371432583) (lf 68723570810925) (lf 1008927827197329612) (lf 3244321)) (node (lf 117110136283283) (lf 360328107062231048) (lf 61029808136231) (lf 3244397)) (node (lf 24741763391493) (lf 62128917192783) (lf 132507192058063) (lf 117661166649416)) (node (lf 11879702695) (lf 51682885550102) (lf 2056315) (lf 11879702695)))) (node (node (node (lf 4630814725) (lf 132503030833321) (lf 123709622493385) (lf 9445872513900345000124)) (node (lf 113811198713999) (lf 55530236715013) (lf 53332690051153) (lf 3211569)) (node (lf 14429642887) (lf 14631420108) (lf 132506789404841) (lf 126453501706256)) (node (lf 6912532487) (lf 132506252353741) (lf 9445818464107210014896) (lf 125359358771296))) (node (node (lf 2617434119) (lf 1482805) (lf 6241869851) (lf 17249018081)) (node (lf 1204243) (lf 1630279) (lf 9445746397715736690848) (lf 3227975)) (node (lf 1269787) (lf 15906611405) (lf 68727060930661) (lf 1474612)) (node (lf 97318121808009) (lf 14430150867) (lf 2007219) (lf 97318121808009))) (node (node (lf 40133315338245) (lf 1482921) (lf 68725987057741) (lf 3211535)) (node (lf 1220629) (lf 127007083520135) (lf 130307766132933) (lf 3277149)) (node (lf 158336117121040) (lf 16040730831) (lf 139104127590605) (lf 126455112319016)) (node (lf 7315365933) (lf 8117540287063797563540) (lf 16980549845) (lf 7315365933))) (node (node (lf 110512261111943) (lf 16980091067) (lf 6510338139) (lf 3195173)) (node (lf 810731505810817156) (lf 114912455614661) (lf 60480052314150) (lf 3211631)) (node (lf 55528088969221) (lf 44535388905489) (lf 131957436235982) (lf 131954818023496)) (node (lf 16040452263) (lf 122609976533143) (lf 16980599003) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfc23ddc2c507e1 0xfca3dec2cb0902 0x20c00747bf8762 0x16e431047c180fa) (w 0x3ac12346218c4a 0xb141fb46258462 0x1f16075812c8f87 0x13a627485bb09dd)) (q (w 0x1934277c6950389 0x4b234ac0070c96 0x26405b47c78216 0xaea04cc31f0122) (w 0xf741f085550062 0xf042ef85ff0c36 0x1254247831e816f 0x1f2e2d983f28f93))) (q (q (w 0xf7e1f385bd07bd 0x177c30d85cb07c1 0x1f361d883d287cf 0x3a3e7c5f90c25) (w 0x1022089c113022e 0xb54201c4030b8a 0xac41f144098922 0x172c2dc87d181fa)) (q (w 0x1e442aa87888fa7 0x5ac3d347d58f1a 0x1f6626284f88faf 0x1f6e214842f0ee9) (w 0x1f6c3c084270f1d 0x1cac212872c8fb7 0x1d9a3edc7db0e72 0xf823eec765084e)))) (q (q (q (w 0x5ac3d247df81f6 0x1f8e38686c68fc3 0x1f9613582670ec5 0x17d23f3c5d70be9) (w 0x1c3434947e98bb6 0x1de420e87928fd7 0x106421687768fdb 0x16bc26d47ed8fda)) (q (w 0x1ccc29687388fdf 0x14bc27247f18e56 0x1fd616d850c8fe7 0x1ce23fbc2db080d) (w 0x1f963f2872704d2 0xd5c3fcc5f90c59 0x1ff600982488ff7 0x18b23ffc4930809))) (q (q (w 0x200e1f888018b56 0xf52402c2ab07b9 0x179c3ef48078762 0x202616e84028fbf) (w 0x1cf210ec21d0399 0x8c4124480b84ce 0x203e00a8013101b 0x1882408c3a10981)) (q (w 0x173430e48138aaa 0x99c3a945bf8b7e 0x1b9c366481584c2 0x205e0e283170d32) (w 0x200a40cc0f7001d 0x3a1a8c35106ae 0x120c255435785ba 0xa0c30f48038e5e))))) (q (q (q (q (w 0x187a40ec5e11037 0x1a6a40fc45304ea 0x136a34dc1c50caa 0x18040e648218b62) (w 0xc34198830e9047 0x209e16e8406904b 0x1882414c16f0ed1 0x124c201482b8a7a)) (q (w 0x20be2ff8450905b 0xf52418c473096d 0x1a640e248338b66 0x20d607e88188d33) (w 0x175241bc231048d 0x3d40074447888e 0x17e4308483981f2 0x72c22586049077))) (q (q (w 0xd8c226849a907b 0xf8241fc155029a 0x13aa30bc5d50c2e 0xf0418f4841855e) (w 0x180e30185d49087 0x3a422c48307e1 0x1f8c37f4847819e 0x1c3a424c575062e)) (q (w 0x1c24325484b80d6 0x13ac0f68566909b 0xa1c0e6484f89ca 0x214e017819290a3) (w 0x214242ac45307c9 0x213436448518502 0x6da426c317000e 0xadc4274857803e)))) (q (q (q (w 0x216e118824490b3 0x136242ec7090d91 0x157c272485f8b52 0x218e0be84da90c3) (w 0x135a329c6550ca5 0x6d232ac3d10b5e 0xec41f8486582fa 0x21a62fc860e90cf)) (q (w 0x1752435c5af07a9 0x5f426e486d8bfe 0x21c613a829090df 0x17d2439c3850959) (w 0x69a43ac5db0822 0xe1417d487784d2 0x1e6443dc06d10f3 0x7dc0d185a50eb2))) (q (q (w 0xba43bb835b10ee 0x14c15f8785084a 0x14042f485f50a0a 0x21de03682fa8a0b) (w 0xfda43ec2bf10f5 0xafc43fc4830216 0x220e1c284aa9103 0x1d0a282c8810a09)) (q (w 0x14042f4850510ea 0x14142ed87428a0b 0xe2c25545058e4a 0x221e14d83d0910b) (w 0x139c444c53d0c1d 0x193432580069117 0x19362ec888a8c97 0xf4a446c5d909c9)))))) (q (q (q (q (q (w 0x224622e888f8b66 0x5cc0be864d0f29 0x140416d88910492 0x11742fc87cd0a06) (w 0x224e14d83d69123 0xa42447c88f0491 0x1174447489583ee 0x225e282872501d6)) (q (w 0x55c44cc06d0265 0x19343bd81a7112a 0x224444b817302fa 0x1404029861304ea) (w 0x3ac134845d0a06 0x1cf42fc85050e4a 0xa6c17c450584d2 0x225e29f860e9123))) (q (q (w 0x169244dc06d05f1 0xec4422489d86e2 0x2286131873e913f 0x19c09845058a0a) (w 0x229619882b89147 0x64a453c3c50c05 0xa6c3b548a98066 0x1a6c38348ab8eca)) (q (w 0x22be195860e915b 0x732458c0df07ad 0x18f43b748b38346 0x203245ac76b0a7e) (w 0x22d430748b781d6 0x11741eb48b588ba 0x22d62fc88b501d6 0xa6c31e88970efd)))) (q (q (q (w 0x14142fc845d116a 0x22d616d87490e4a 0x3ac3268173111d 0x21ec3a9464d8bf2) (w 0x1d9431e82690ede 0x140415f88b50c9a 0xb6c28287250a06 0x72c0d3464d88ba)) (q (w 0x8e418d85d50c0a 0xcc00782b9078e 0x1764029888d09ce 0x17e422e88888c0b) (w 0x139c0c586049113 0x14042f4864d1112 0x181c16d83cb0a06 0xe1417a45038bb2))) (q (q (w 0xf4c2d5860e8c0b 0x22262d484d68c9b 0xbd2364c6c9062d 0x1d343a083850536) (w 0xb6c31e82bf0e92 0xae2281c5030a0a 0x7a40c948b58066 0x22ee07582489173)) (q (w 0x8f245ec0eb0e7d 0x8bc12940db81b6 0x1b40348712917f 0x5540b381331183) (w 0x55c0aa48c381d6 0x69c0fe873f1186 0x17d41fd83fd04c6 0x140402985e90c66))))) (q (q (q (q (w 0x7f613485d70e4a 0x1d02461c56109cd 0x17d20fec1fd05b6 0x116c1e848c58c66) (w 0x191c3228006918f 0x1d42323c1070c8b 0x1f320fec50303fa 0x2112281c45d01d6)) (q (w 0x7f43a283b1057e 0x2326083813083fb 0x1d12465c0df0259 0x39c09948cd90fe) (w 0x23461d78844919f 0x1c92029c053034d 0x7f43a148819102 0x7f4208874483fb))) (q (q (w 0x14042f485f51102 0x8c412e41fd8bae 0x22060be81b68a03 0x234e06f845307c1) (w 0xce446ac46d063d 0x235246bc3e307c2 0x18cc0fe48d588ea 0x2366013800e83fb)) (q (w 0x3a46dc2b709d5 0x1b409848dd8066 0x1cf443d874c91bf 0x1d0415f82690c7a) (w 0x1c94466872505b6 0x16b430948cd857e 0xadc1ef48e1848e 0x2206036888091c7)))) (q (q (q (w 0x1d42472c4830eb1 0x7f60fe88cd0a0a 0x1392282c2750489 0xcdc1d448cd9152) (w 0xc7a19bc0bb0166 0x9ac0fe43a9878a 0x1ac10581b883fb 0x1c3434981c491cf)) (q (w 0x23a622e87428d27 0x1752475c3bf0809 0x1842138c27104de 0x1752476c54704ee) (w 0x1f8c372483d907a 0x9c40a446e5862e 0x1f8e45a84e684e3 0x139a477c4930971))) (q (q (w 0x14f427348f18676 0x23d6012831091e7 0x136247bc3bf07c5 0x23ee12488f98b62) (w 0x10c247ec06d0371 0x13e2218c2e105ae 0x2ea47fc3f50b5e 0x15b431649018136)) (q (w 0x7143f586889207 0x1454264850c8fd7 0x124420049058bd2 0xf142468400920f) (w 0x242e1e384069213 0x135c486c5a90c1d 0x1b40338716921f 0x244e26284fa9223))))))) (q (q (q (q (q (q (w 0x1b44359c70d0d65 0x245e1b28580922b 0x13f248cc573102d 0x66c27f491b8b5e) (w 0x13e248fc56d123b 0x15b42c749218ada 0x24962d484f89247 0x11cc493c39b0981)) (q (w 0xec445583d49253 0x124c25f492b85de 0xe5c24884be925b 0x24c629f8610925f) (w 0xbf2499c53f09b9 0x26c10149358712 0x65c15f850c926f 0x24ee48d83f49273))) (q (q (w 0x1872475c40d11d5 0x15b43c5493d8aaa 0xb143bf493f8f1a 0x12c28649418f32) (w 0x251607d83e29287 0xbf24a3c5110a71 0xcd426049498526 0x194e32980069297)) (q (w 0x14324a6c48d0805 0x253e26485130bda 0xfd24a8c06b05f9 0x25405d4953858a) (w 0x255e16f830e92ab 0x256616284c509f9 0x256e29e85f70c45 0x2576387820b0e6d)))) (q (q (q (w 0x1e324afc2af0329 0x1c5a4b0c7190416 0x1c724b1c77f0416 0x1c3a4b2c7ab0416) (w 0x11c41f049678712 0xa1413f81cc92d3 0x25b6264850692d7 0xa9c18b885d0d69)) (q (w 0x25be2e484ec90bb 0x6524b8c8230c3d 0x1022015c02b03d6 0x17ac43a4195882a) (w 0x36e13780da83d7 0x230a137c5e31081 0x178c46d44098bba 0x21d62f389449083))) (q (q (w 0x21621a8c48906a1 0x177c30b48598bc6 0x194632880068c2f 0x1a324c649000d) (w 0x1a440e240078c9e 0x71634b81c48c9f 0xc5a348c6c5062d 0x1b2c18b46978d8e)) (q (w 0x1b1e36683168d8b 0xef218bc6cf062d 0x1b6c1de46cb8db2 0xef636b83bc8d9b) (w 0x131a367c6ed098d 0x1bac26346d78de2 0x1b6e37784c68db3 0x1a1a263c6e9098d))))) (q (q (q (q (w 0x1c2c37e46878e16 0x193e385864e8dd3 0xef2348c70b0d21 0x1c2c26343bd8e16) (w 0x19fe386867e898f 0x1922375c70d0de9 0x1c3434b46498e1a 0x1b6638686d88d2f)) (q (w 0x1a02333c7090ccd 0x1c2434546818e12 0x1ad638486b48d17 0x1b2a35fc7090d7d) (w 0x1c2436746cb8e12 0x1ade38186b68d9f 0x1a8a32ec7030cb9 0x1c0c00346a38e06))) (q (q (w 0x71638181c4800f 0x198a362c7030d89 0x1b9c33c46638dce 0x1ae637386b88cf3) (w 0x1b52360c6e70d81 0x1b9c37046d58dce 0x194637386508dc3 0x1a12363c6e70d8d)) (q (w 0x1abc33846858d5e 0x1a3e357868e8ce3 0x1ab2335c6af0cd5 0x1abc33d46ad8d5e) (w 0x1a9635786a48cf7 0x26205bc31b016d 0x5f447d40998012 0x5f441082448d5f)))) (q (q (q (w 0x1bb6158800e8dcf 0x11c41f083df0786 0x8cc34a46ef8bbe 0x14a415783108de3) (w 0x23e412246f58742 0x15940f8861e8dfb 0xf7c19d85cb0e07 0x11c41f385df07c2)) (q (w 0x75419588168e13 0x1db2385c4d909b6 0x192a386c765058a 0xfdc1dc88c3858e) (w 0x15b43b648db87e6 0x1c0c30d48f98ede 0x23ee1cb84b68e07 0x9124a2c3890b25))) (q (q (w 0xa4c1f2497382fa 0x24c42d6897292eb 0x5fc35882a492ef 0x25e626c84d70d22) (w 0x2132486c90d09b1 0xbf24bdc3b50766 0xe04256497d870a 0x20ce419824692ff)) (q (w 0x188430f81e71045 0x26062b5858e9047 0x260e11082170399 0xac0dd80550179) (w 0x192a015c1ab02e6 0x66c27d49858206 0x14ea4c3c4c50ada 0x1a624c4c51105b6)))))) (q (q (q (q (q (w 0x96c0da898b82f2 0xddc1c08316931b 0x40c328898c931f 0x4cc096806100b2) (w 0x110e2fe8442931b 0x264625284a3131e 0x164426886270b69 0x30c06389910b26)) (q (w 0x8bc34d86990ca2 0x5e40bf819904a6 0x4ac0dd81b902e6 0x96c09740c381be) (w 0x8d406646278372 0xc5c328843b087e 0x18402c8129094e 0x189c315869b0d32))) (q (q (w 0x26462fe862c887f 0x264e251858b131e 0x1b1c4cac5410b19 0x129c242847f0c56) (w 0x264e34d86991326 0x162c4c7847f1321 0x18ac4ca8316932f 0x265c255848508fe)) (q (w 0x66c48949958d36 0x4c412d81b89333 0x2676081884c9337 0x14224cfc5f70c3d) (w 0x6b426c84c31312 0x15ac2c481ab032e 0x18ac25549898b0a 0x25ec1e949a18b22)))) (q (q (q (w 0x268e25283770702 0x150421fc571087d 0x268c2c985910a86 0x30c313806100b2) (w 0x1a524d1c5e10e92 0x5e40bf819901c6 0x26960dd81b90c4e 0x50422a847f0885)) (q (w 0x25ec325866f0d92 0x269407480e300b2 0x26841c08377131a 0x59c38e41418e92) (w 0x1d0c4d181408887 0x1b1c37c85528283 0x19be19583d68aa7 0x3a407181070ca5))) (q (q (w 0x4b24d0c1330262 0x194a4d1c10301c6 0x268c4d0806100b2 0x116c24283169343) (w 0x26844c784ad0956 0x26a622a83d0934f 0x26ae22a847f0951 0x208c30e833f0ac9)) (q (w 0x88611082170c02 0x163a4d6c0550375 0x25400749af8a86 0x2ec05e802d1363) (w 0x189c126805507c6 0x1d044c180c3081e 0x178411b82390e22 0xdc41df815902ae))))) (q (q (q (q (w 0x47400749b3870a 0xac44dbc11f136b 0x132c16d8309080e 0x26e620783bf0baa) (w 0x26e42f689870e95 0x1d04061862700aa 0x26e61c283710bc2 0x26c607b89b10175)) (q (w 0xa44313861700aa 0x260c061840f0fa6 0x172430087110e82 0x17844d989b90b82) (w 0xdc41df815902ae 0x30c21f4617870a 0x164c2c885430a82 0x1d143a485e10c2e))) (q (q (w 0x10fe00386688187 0xc5c31589af0d35 0x25fc254837708fe 0x37c1f08453095a) (w 0x1d243a0898d081e 0xefc2f0899b00da 0x101408f800e8c2f 0x2423e9c5c70472)) (q (w 0xa9426e497f867a 0x13640bf82a49337 0x1b7423349af89ae 0x30c30b49b38d22) (w 0x3f400740c38282 0x30e06187448283 0x201230bc2d90611 0x3f41f0480588ea)))) (q (q (q (w 0x26ee24b831e9373 0x131449049bd8932 0x6ec26a85929243 0x26fe036838505fa) (w 0x264a061c2830185 0x256c31649c1894a 0x15c44e1c58d12b7 0x116c22a84a1062e)) (q (w 0x27044c9869b08a6 0x271e16d874a938b 0x271610485e11389 0xbf24e4c1990ca5) (w 0x9724e5c06d0536 0x27143a449cd8332 0x255603c8954938b 0x30a4e7c53d0b19))) (q (q (w 0x27161418743138a 0x1d0c4d3c9ab134d 0x8244c949c5938a 0x2616083898493a3) (w 0x16c40bf89d384ba 0x163426b84dd1312 0x27562f685410652 0x95c11a80f3025d)) (q (w 0x199c0db817f13a6 0x1840d9899a8ccf 0x16244c4866700da 0x119a4c4c6b50bda) (w 0x1b744ea89891322 0x274425084ef0c9e 0x1d144c389c10e96 0x824303823f0e92)))))))) (q (q (q (q (q (q (q (w 0x26264e283cb0186 0x12b414980df10a9 0x1b41c282fd0266 0x26464e3874090ab) (w 0xd5a4cdc2091329 0xf8420080f701fa 0x21544cd877b081e 0x11ec2568453077e)) (q (w 0x6cc26e43578956 0xf7406f82930266 0x1ea43be840f07c2 0x188c29e858d0ada) (w 0xd5c1df85c10bda 0xefc42a84ad08a6 0x1a6c4cb43578bc2 0xd5e104835710ab))) (q (q (w 0x4b400781011011 0xf8406f80f701fa 0x266e2b6858c932f 0x271406183570e89) (w 0x2022061c2831312 0x11744344357823e 0x26260ab82909013 0x12742c28643040a)) (q (w 0x269c4ca87889383 0x24c24cac2091382 0x1e443c489c58bf2 0x1d2422e899293a3) (w 0x9d44e889a70ea2 0x20224c9c209132a 0x1a9c13c48098a7e 0x263a4d3c64f132b)))) (q (q (q (w 0x183c25685fb0d36 0x14fc22e890c93a3 0x6b433384ee93ab 0x275e2d484d90366) (w 0x26524c9c0c31325 0xddc1c085fb0d22 0x5e42c986150c1e 0x1d2422e89d50a7e)) (q (w 0x12aa4cac751047e 0x263c18b859106a6 0x264c061899493ab 0x16a42fd8978932b) (w 0x6d40bc827892f3 0x17b416d8511032e 0x26bc26184c50f16 0x263c34886ad0d62))) (q (q (w 0x25e4498860f08ae 0x1dd41bb83810ad6 0x14fc4df85930b1e 0x8fc4ca87910f12) (w 0x18524c9c9930186 0x9d44e04995934e 0x14fc1e589d71262 0x24c63a8823f0412)) (q (w 0x12ac2c68353102d 0x14fc4e8845708be 0x82442a49c18412 0x1d243a889311382) (w 0x209a42ac9930186 0x1841524827823e 0x1a6a498c1bb09ba 0x1a44358893102f2))))) (q (q (q (q (w 0x183c22b84a513aa 0x164c1bb838112f2 0x100a498c53f137e 0x24c43a449798932) (w 0x264c1e588550ea2 0x1f42061c7450186 0x14fc43447d18bce 0x24c6222847890ab)) (q (w 0x8444c9c6930d3d 0xa424e0c1d5137f 0x55c3a686370506 0x19124eac20513a3) (w 0x135409881b7007e 0xf4403380e901c6 0x1b541d9838f07a6 0x154437986f90d22))) (q (q (w 0x12b425483270692 0x1b544ea87508dab 0x6da4eac2ef03aa 0x275e02c8131007e) (w 0xd244d589a1062d 0xe3c34b86d09343 0x12b44d084a893b3 0x1954150820513a2)) (q (w 0x26863a880c313aa 0x8442a886eb0d3d 0x27560ea83270dd7 0x1d0414d89cb0caa) (w 0x1bcc2a849db82b2 0x75419389dd8d22 0x1b541d9888693bf 0x12a41a481d513be)))) (q (q (q (w 0xa6c3a046d5895a 0x26844ed86d50caa 0x1840db46d58186 0x276e31b82909343) (w 0x27724efc9d10ea1 0x10c16949e183aa 0x74438581b7098a 0x1a5c34f86bd0422)) (q (w 0x18b2385c34d08fe 0x16a426289e38aea 0x279e00e84dc93cb 0x277e10280c313bd) (w 0x13744f4c1d1137d 0x27ae4ea89d90646 0x27b62f682db0801 0xc7a2a8c1d50aa1))) (q (q (w 0x194c35d49ef85aa 0x21324f8c01d054a 0x27744f884dd02fe 0x4c423f80c1020e) (w 0xe0e10383830266 0x27ce1df840f0809 0x27d609881b104b9 0x226a4fbc01d0265)) (q (w 0xc5c3858653053e 0x4cc09880c1020e 0x11fc1a489d900da 0x1c2c1bd89ea8e17) (w 0xe0a385c47f0692 0xd243858067070e 0x1c2e0b988be8707 0x30c25483830959)))))) (q (q (q (q (q (w 0xc5a1c1c9df0daa 0x74c2a582110d4a 0x1f3c23f84850c1e 0x16d2352c1590bf2) (w 0x152c40b46d5898a 0x1f3c23f860f03a6 0x22fe25683490bf2 0x277e2a681d30c29)) (q (w 0x27ae2a582a10ca9 0x243e2a58323121d 0x3ca48ac915071d 0x1a9445f443f887e) (w 0x26fa352c3830186 0x1a9425488bf82b2 0xe0e061838313be 0x4ca352c04109f9))) (q (q (w 0x13624efc06101d2 0xa844bd49f9898a 0x13e24fdc3d307ae 0xa924fec34d06a6) (w 0x10fc35d813300da 0x1844fb49ff8ca6 0x4c4060865293ef 0x28060d9817f0266)) (q (w 0x1a92501c2830ea1 0x275426c46a5807e 0x4c44fa81b30b62 0x281e19182a4940b) (w 0x135a2a8c3270aa1 0x5fc4f34a09898a 0x191450089a093cf 0x13724d0c6f30df6)))) (q (q (q (w 0x119a505c329065a 0x1b1432586df01c6 0x7543754a0d8d92 0x41c08186488dd7) (w 0x844098869f141f 0x28460e881b302fe 0x16c44fb899d13e9 0x282c4f084d909ba)) (q (w 0xcbc047499d93ae 0x197c32c8093015a 0x41c08186490c8a 0x6cc0bf8a110262) (w 0x10e4242899d03a2 0x135a32cc4a1093e 0x199c2d883cf1382 0x6b40d9812f04ba))) (q (q (w 0x283c0e882110d42 0x7440bf82110d3e 0xa9416982fa8ccf 0x1bfc38286b30d82) (w 0x1adc152469f8aea 0xd3c23382fb0dbe 0x279c1e7869f062a 0x9740d88199025e)) (q (w 0x1a7e12d81b6854b 0x16a431682a50252 0x27e426c84dd0b62 0x12943338a0b0dd6) (w 0xd2c2ba42a582b2 0x27dc325862d0e02 0x13744eb81030b52 0x284450289f909b2))))) (q (q (q (q (w 0xf3c26b466793aa 0x1c1c2a889e5135e 0x6b450089a10d76 0x41c081869f064a) (w 0xe1c1bc81310266 0xa94255866700ce 0xe0c061823f0cb2 0x94c2e6861e854b)) (q (w 0x19662f082830aa3 0x1542333c32d09ad 0x179c3c845518bc2 0x1ace16d85068d43) (w 0xf92375c4c50d49 0x14f430d4705877e 0x26860e888be933b 0x2b424f837913c5))) (q (q (w 0x1974351808f0422 0x1bac33286690dd2 0x30421f80f3007a 0x5fc4d081310266) (w 0x117c22e81d10366 0x153426e403d8bf2 0x12ac1a5862c815b 0x74c30840f3890a)) (q (w 0x96c09841b38a9a 0x1a741088067036e 0xf445f80f30d22 0x6cc22b845f047e) (w 0x13442da403d8bf2 0x222430842118c12 0x10fe060843e86f3 0x6ca268c38705f9)))) (q (q (q (w 0xa920d9c54d10be 0x1d240618383007a 0xa9602c88c8807b 0xf4a1c1c01b036d) (w 0x6ea065c0e30196 0x1fda304c17f00c2 0x97232ec3bf081e 0xfc21f4669835e)) (q (w 0x10fe0dc81310266 0x1a82351c5e70e85 0x9e41bc46a18bc2 0x6d435581790422) (w 0x96c4ff80070d9a 0x1824152810304ae 0xefc1f080df025a 0x1b43a08743081e))) (q (q (w 0x114c11f8609087e 0x95e22f84570d46 0x17fc07b8099001d 0x1f4440283e10aba) (w 0x8ac1df86210c3e 0x1d4431b840f074a 0x1d343a087110e86 0x15403680671406)) (q (w 0x1a84304823f087e 0x1b244cf80f28133 0x95c04c43798c6e 0x266229803d0186) (w 0x280c3a883790e99 0x277c4d182a50c96 0x95c2f0875084af 0x26422e845b08aa))))))) (q (q (q (q (q (q (w 0xf8204cc4530186 0x8ac1df87d11362 0x1c443a1840f074a 0x95e351874d0e82) (w 0xf821bcc05500da 0x20403c83bf1032 0x1d043888743081e 0x1e2c28e87f48103)) (q (w 0x16ec2f3878d0eea 0x95c0cd80810b6e 0x37c3134081832e 0x1d0c1df83e504af) (w 0x6e404082fd0526 0x55c0ac84a506f2 0x1a8c01e80c308a6 0x8ac14846278132))) (q (q (w 0x8ac50182908d43 0x1d443a687110c6e 0x1174355c15702b2 0x26606180990c4e) (w 0x1d0c20783bf132d 0x264254847b0e82 0x1b4304843e8c4f 0x189e01e823f0c4e)) (q (w 0x1a5a374c47b0805 0x5cc26e46eb88fe 0x189e35186269033 0xe3c071864b0da5) (w 0x1a8e02c806713f6 0x217e19183270ca9 0x1ba608082bf0dd1 0x23c1c780930155)))) (q (q (q (w 0x192c32d86610da6 0x6e40658179007e 0x1a8c4ef81310376 0x12b4254885f0692) (w 0xf4061808f93be 0x25ea055c6270132 0x4c40dc83d1007e 0x3a417e885f06e6)) (q (w 0x32e036829b0266 0x26401e86270156 0xde404081b88157 0x13dc45685748103) (w 0xbf425183730c5a 0x17e430784d505f2 0x1b40dd81790372 0x128e380857486f3))) (q (q (w 0x1d3431b82570cb1 0xde40dd81730ea2 0x55c0ac808100da 0x30c01e80990156) (w 0x77c35482788103 0xed430786130c96 0x16409583d30b56 0x95e4d28609047e)) (q (w 0x30c05580810d56 0x2452040c099007a 0x10fa055ca070646 0x1bac368427980da) (w 0x8fc21f438f871e 0xe3e1a4838e887f 0x6bc12e81271319 0xc9c26b84dd0b62))))) (q (q (q (q (w 0xd2403380ab071e 0x182421f40ab8c12 0x9e425684a90156 0xf4061823f0c12) (w 0x32c04740ab8132 0x2ac04c803d0186 0xce449887d2811f 0xefc2f383e304a6)) (q (w 0xb7403c83088157 0x2ac07b83db001e 0x103c1d287d10056 0x190c3a08711051a) (w 0x1a84388402b877e 0xae303802b0e9a 0x1d34388822b13a1 0x127401580798ea2))) (q (q (w 0x280a015c15902ae 0x1d0a055c2750f9e 0x564015807904ae 0x276c3a8402b8156) (w 0x56438881570456 0x2ac01583790e9a 0x30c04c8081011e 0x1be42a7402b807a)) (q (w 0xac3a4403d8d8e 0xecc1e8402b8e8a 0x20626284da80f3 0xc7a047c19b036d) (w 0x18ac4cc40998bfe 0x8ac0b382908157 0x27b2065c6370187 0x100a12bc40f077e)))) (q (q (q (w 0xaea13cc101057e 0xa361f083e30672 0x18721bcc31d08f1 0x5e4056438f8c02) (w 0x121423f86c6815b 0x121423f86c8887f 0x189e1bd82fc8c13 0x26a2321c1d3102d)) (q (w 0x10441f0465b8766 0x8640e646a1877e 0xafc20542238446 0x1d32355c1010d47) (w 0x47c0a046d3870a 0x1bae1df87d08283 0x1f4e16a84990801 0x222641282bd0619))) (q (q (w 0x143428381ff034d 0xc3c0138306915b 0x22fe15e8306804f 0x163a48ac0f707c5) (w 0x244e26c8913035a 0xaa498c3c7001d 0xf6c129402b84c6 0x13142b68912931b)) (q (w 0x265e1af85809227 0x12aa268c06909a1 0x267e1b982f5069a 0x268614b854b09ad) (w 0x12aa4d1c33b0575 0x1ae437c49a593fa 0x97237cc54f054e 0x19444c289a9833e)))))) (q (q (q (q (q (w 0x13e24d7c69909de 0x26964d2834b068e 0x11bc4d8c469063d 0xd8c1ff82e89383) (w 0x1bcc2a743ff80a2 0xe1c25549d18c9e 0x8404849d582b2 0x12fa010c0b90176)) (q (w 0x275e24a80b98722 0x2424edc56d0ff1 0x2ec0f280290682 0xd8c1764029816a) (w 0x27962ed83e293c3 0x186a4f3c07d001d 0x11c41ef49ed8c6a 0x27de2aa861a93eb))) (q (q (w 0x1ffe20c81190ffd 0xbaa4a1c0491285 0x13e24fdc40506c6 0xd5a2b7c56f0586) (w 0xac44af49fd88f6 0x191435882a692bf 0x246e48d87ba93ff 0x15662ac818f09cd)) (q (w 0x7f628381fd0a11 0x2232500c4c909cd 0x101a502c5150992 0x13240fe4a07877e) (w 0x18b2507c5e90a2a 0x76c4ee4a118ae2 0x414084865293bb 0xd661a883589427)))) (q (q (q (w 0xc1a50ac5710582 0xf7250bc41b05b6 0xabc1ee4a19877e 0x1a449a4a1b883e) (w 0x287e2388620943b 0xf4a510c3a1097d 0xfd2511c4390882 0x13242ea4a258216)) (q (w 0x17e42da4a278bb2 0x28ae31f84ba9453 0x28b61ee803107c1 0x108c3ef4a2f8bb6) (w 0x10142db83e08fbf 0x18d41d384bc9463 0x28d616b85069467 0xbd251bc0a502a9))) (q (q (w 0xd840aa4a3986e2 0x17b42034361897e 0x28f60f681929477 0xf923fbc5ed0fed) (w 0xabc1f144e389c6 0x28de24a8a36947f 0x25a245fc027117d 0xe6425f49698bbe)) (q (w 0x10141b184069483 0x17ac208840486c7 0x29162f485f49487 0xce41f14a478a42) (w 0x14844124a4987c2 0x8c42da4a4b85b6 0x17a428d85f4949b 0x291628a8a44949f))))) (q (q (q (q (w 0x294620080510809 0xb8e08f82e30805 0x17ac1df841114a1 0x100c1ae83a894a7) (w 0x106c1878825080e 0xea6024804f0bd6 0x17d2203c11f0815 0x29562f584170c76)) (q (w 0x222252bc55509cd 0x16ec2ed85d91286 0x2429082df0bea 0x93c27348898bd2) (w 0xdc423d84b6849f 0x15542ad82ba94b3 0x28fe2f18a3e94b7 0x103c402c5df1009))) (q (q (w 0x11241f04a5d877e 0xb7c1864a5f889e 0x27de2ee89f694c3 0x12ea4a5c94b0c41) (w 0xd5a531c63902de 0xabc1ef4a658926 0xe3a534c0fb14cf 0xf0c51f438f8aaa)) (q (w 0x206e31c881a94d7 0x186a49ec5dd1279 0xcd41ee8a6d8b96 0x12fa537c5df0662) (w 0xf1c3fb4a7182de 0x22b41d4850c94e7 0xea629082db0bd6 0xe4c29482af060d)))) (q (q (q (w 0x15ec2cf4a7585aa 0x1f41ae830894ef 0x29a253cc11b0806 0xabc50c4a69884e) (w 0x29f61e2840494f7 0x139253fc5cf09c9 0x16f42e784eb147a 0x29ae07a8a6a9503)) (q (w 0xf72541c6351025 0x9ca542c4710bbe 0x3ac3e34145828a 0x2a1e3e5825c84e7) (w 0x100c20282e71261 0x7ec2c049318bda 0x84e109821c83f7 0xbb210ec3b107e9))) (q (q (w 0xc1c18883650096 0xcb421c83169513 0x19762f6865c9517 0x22a23f4c4210fd1) (w 0x1724273888d03d2 0x18bc2aa88130c36 0x183c19482f49153 0x194a546c54506fa)) (q (w 0xc7a547c0e501da 0x8f2548c3910736 0x91a126c0d3049a 0x178c53d46f18de2) (w 0x2a4e1e7883694f7 0x9dc12281db0c29 0x97402183f48c2b 0xd1c1684a95821e))))))))) (q (q (q (q (q (q (q (q (w 0x1bae20786ea952f 0xfca54cc53d09b1 0x19c09948019002 0x2a7624183f29537) (w 0x2a7e1df840f147d 0xbd2359c4c90d65 0x120c3164aa18656 0x11743e64aa38bf2)) (q (w 0x2a9e080840a954b 0x2aa62f182af07c9 0x17d2555c33509c9 0x10b44084aad8856) (w 0x20ae13a882a9023 0x4f2557c483094d 0xd742604ab18116 0x2ad62fe85b49567))) (q (q (w 0x130255bc32508cd 0x211255cc3a1083e 0x2aee07983470b56 0x2af619683250b25) (w 0x169a08ac11514e5 0x1fda539c55b073e 0x11cc4a54abf883a 0x1a862ed86a09297)) (q (w 0x2992521c3bf1485 0x103c53d4a65882a 0x29ae2138a6a94f7 0x1bd208ac41d0229) (w 0x17a40fe46f5883e 0x286e2f18a1a83fb 0x29ba525c41b1495 0x17741c74a6f8666)))) (q (q (q (w 0x289e2f48a26871f 0x26e240dc5e11035 0x103c53a49b98bce 0x2de23680b694eb) (w 0x27aa377c41f0ddd 0x33c0a049eb88c2 0x22a62ec88a88283 0xde20d9c1d10365)) (q (w 0x122450a43798632 0x142c2e1850e942b 0x143e192885e8a17 0x243a42fc5271151) (w 0xdd450a48a9864a 0x242e067890a921f 0xc5a50ac17d1019 0x218a560c45508b6))) (q (q (w 0x172c2714863898a 0x138e30f86210aa2 0x212e488884b0e55 0x92406086a50d29) (w 0x24460cd823104ba 0x24440da81d30489 0x8c43fe819b0462 0x5f4262819b036e)) (q (w 0x244636b85b48ffb 0x972561c1830491 0xcec3104ac58336 0x22762b5889c8677) (w 0x2b1e085806d025d 0x22d2564c3a30981 0x4141fa4acb8672 0x13e2566c2c50772))))) (q (q (q (q (w 0x2b462628acf858a 0x1882569c10b025d 0x12da143c55d050e 0xf4a56ac3a1083e) (w 0x150426b4ad78b5e 0x97256cc5af052e 0xf4256dc10d046a 0x3ba56ec461115e)) (q (w 0x61a56fc6450cca 0x42c5434ae183a2 0x2ace55984ba95c7 0x42c086810f15bd) (w 0x10ec22084a695cb 0x28462d58a1095cf 0x1aba574c40d1509 0x7542a94aeb81d6))) (q (q (w 0x1b32576c58d0b22 0x12c20144418882 0x47449846cd808e 0x205a577c00b0926) (w 0x136c26c832b0a86 0x17b416d890895e3 0x17f4243862c95e7 0x194c36182d095eb)) (q (w 0x121c244881695ef 0x1c0c2b0861a95f3 0x16ec2e783e495f7 0x12ac19284a895fb) (w 0x17ac31787e695ff 0x194434681a08fcf 0x2adc36286de9603 0x1ace28b86b2956f)))) (q (q (q (w 0x2c0e3ca817d0eb1 0x2c163c183870e45 0x2c1e0f681e30b41 0x1a0a584c6450cad) (w 0x1642585c1850ca2 0x16c427d4b0d870a 0xcea588c25d161f 0x5f4124433b8672)) (q (w 0x1cdc4b3872a9627 0x2c56075874292cf 0x37606e844f0291 0x113e34886dd08c5) (w 0x914123801b1615 0x7c40f38290962f 0x118422c881683cf 0x163258cc27703e3))) (q (q (w 0x2c6e2b8862d0692 0xa6c1ea824309b9 0x122416083f0963b 0x2c860c08244963f) (w 0x1b22591c0c115bd 0x2132592c48108fa 0x109c1ef4b27852a 0x2cae15880f91653)) (q (w 0xac41ef80230611 0x2cbe0be888e965b 0xb42598c17d0375 0x101a599c6c90d7e) (w 0x15b4586440785ce 0x2cd60ac84ac961b 0x205a59bc0eb025d 0x66c5714b398a8e)))))) (q (q (q (q (q (w 0x2cf60cd81b89677 0x252259fc0670371 0xc415c494980da 0x9742d98a249683) (w 0x233646684e69687 0x16d25a2c3b90b69 0x18a42da4b478d9e 0x2d2e06f88369693)) (q (w 0x3a5a6c10d07e5 0x2ba2018c03101a2 0xefc5164ae9877e 0x1a4a5a7c4710bbe) (w 0x13625a8c68903ae 0x21925a9c1d703be 0x194c36148658336 0x218e14d886296ab))) (q (q (w 0x1c248dc2c51235 0x43c49d40719612 0x1a04277493b859a 0x17ec22c860e9613) (w 0x2d6603681ba96af 0x14fc5adc17d13f1 0x2d7e22b891896bb 0x24820d6c1ad09f5)) (q (w 0x16bc5674921858a 0xe145574b618f76 0x2d9602682ea96c7 0x26ba5b3c29b07a9) (w 0x18b25b4c0e701c2 0x20ca5b5c4850ae6 0x12e2419c0eb0536 0x1a525b6c493081a)))) (q (q (q (w 0x116403c41b38366 0xfc25b8c29b16df 0x2dce16283b7090e 0x136a5bac0e3025d) (w 0xc5a5bbc17f0546 0xca42564b798912 0x12b25bdc37b05fa 0x2df61bd82970cce)) (q (w 0x23ba5bfc9850259 0x28441f848ef882a 0x19e40af4b81868e 0x2e16230860e9707) (w 0x16421c6c0670719 0x2e261a48b878ae2 0x192a5c5c06d05f9 0x183a5c6c4ef0332))) (q (q (w 0x16325c7c5fb0872 0x11925c8c59103aa 0xca4362c6c50dbe 0xec01c8b429727) (w 0xc942c64b958216 0x6825cbc5450c1e 0xec456e47eb8fd6 0x2d2e13a8b4a95bb)) (q (w 0x2d8a5ccc1d10489 0x16a427d4b9b88a6 0x9f22d4c56d1206 0x192a5cec64f0d4e) (w 0x67c49d4b9f821e 0x2e8e0ef85929743 0x1fba5d2c385094d 0x1340a74ba78536))))) (q (q (q (q (w 0x2eae076864a9753 0x4ba5d6c34f0b21 0x6e25d7c0590212 0xb4401d8bb18086) (w 0xfc40208b229767 0x2eb2591c3b10f7e 0x194c3618bb3152e 0xec43df83f10082)) (q (w 0x194a5d6c7bf021a 0xb341fa4bb5821e 0xf425dbca130ca6 0x16d2333c2a10cce) (w 0xd3c3fc4bb9887a 0x2ef624483f11777 0x2eea5dfc31508c9 0xd343484bbb869a))) (q (q (w 0x2f0e5098b789783 0x194c1fa80591761 0x10e45064bb19426 0x272c44382c70a1e) (w 0x28361a680e90762 0xb425e2c487062d 0x194c361831716e2 0x2f1e2a6861096e3)) (q (w 0x21325e4c2a107a1 0x2e54599819b15b6 0x288c194829b0546 0xd341e983d515a6) (w 0x42c3df83b1144a 0x28342878b709797 0x3a41a68af71396 0xe8c25e4a0d81c6)))) (q (q (q (w 0x2f3602c812e96e3 0x6da5e7ca130ca6 0x1641fa8bd18086 0x2ac3df40598212) (w 0x199c57c40ab8216 0x2a5402c85b102f2 0x28945e580ab141a 0x1cf408587bf0762)) (q (w 0x8d40a180cc8157 0x2e5418b86710ca6 0x2b4c51183290546 0x28941a683d307aa) (w 0x199e08587bf0762 0x121c40b8b53178d 0x2f1e08587be941b 0x27fc43b8349062d))) (q (q (w 0x284e1f781051426 0xd34036806110b9 0xca408583f5025e 0xec41e983d51446) (w 0xa425e5cbc70156 0x2b8402c4bd3840a 0x1a163428bb10ca6 0x16654a870b00b1)) (q (w 0x66c12e862b161d 0x1d242f2805915ee 0xc5c23080599406 0x1a141fa834d0872) (w 0xc5a385c3b1047e 0x10e43858b8b064a 0xfd41a680df079e 0x8fc07480e30d0a))))))) (q (q (q (q (q (q (w 0x21a402c470b8762 0xfd41a682a70656 0xf4411f86850d76 0xa545e240598762) (w 0x37c38583d100b2 0x38c34283f5069a 0x1661d8823f01d2 0x1a160db8ae10371)) (q (w 0x2f1c5e5810b00b1 0x27fa02cc73d0156 0x2172055c01705e6 0x4bc1a6801705e6) (w 0x1efc51182f387ea 0xec41e983d50652 0x5f4306824a8e17 0x74c5ce4a0395d6))) (q (q (w 0x8cc5e78b7895c3 0xbca575c17d1176 0xca45118baf1426 0xbce1d883d307aa) (w 0x19c0ab8b710e29 0x18e45e1812f025a 0x11ec3b487731156 0xf5419484531446)) (q (w 0xbcc26683b107a6 0xf541948a2315d6 0x284e17983b107a6 0xbcc5098a030e7d) (w 0x2f1c02c83b107a6 0x280e2438b7885e7 0x12242fc8add062d 0x22f41794a13890e)))) (q (q (q (w 0x16439f42f380b2 0x92c0e98af880b3 0xca400f81bb00b2 0x3a403083d307aa) (w 0x1661d88bc705e6 0x164179c483178d 0x6d2575c73d00b3 0x18d44084b0f82f2)) (q (w 0x32436a82d096e3 0xc5c36486530d7e 0x1043fc85f9069e 0x1b564c589f88193) (w 0x163418f855b0e6d 0x2bdc54b8345069e 0x192432886bd0daa 0x18842ff853d021a))) (q (q (w 0x1cec31c82831036 0x1b5602087290e62 0xa8c2c8856d1759 0xe8c38a820b0536) (w 0x18e43b784c106e2 0x1dcc414842d16e2 0x1b5413087691156 0xec41f887bf15d6)) (q (w 0xe8e14d82a3099a 0x1efc1d184590191 0xf4c194845307e2 0xec41ea829b0546) (w 0x16d412c86848193 0xe8e36b8683087a 0xb140cd885713fd 0xb04426443d8156))))) (q (q (q (q (w 0x7c34f46d5853a 0x10408680ab13fe 0x19441d148578652 0xec414e86d50ca6) (w 0x104086843d0156 0xec41f888570652 0xf4c1ea80ab8f7e 0x6da064c0c90762)) (q (w 0x194412d869902f2 0xec41f88041021a 0x2c3c27743a38f7e 0xd1c25580a704b6) (w 0x1c4329864b1582 0xfc402083a3021a 0xa6c15187bf0762 0x2cca055c0ab15d6))) (q (q (w 0x98439f43a3869e 0xf5405580c8887b 0x2062055c3b107a6 0x32631085510a7a) (w 0x6ea1c1c0130705 0x1a7a2a8c0130036 0x2c8c34fc0130036 0x2ae3df80ab15d6)) (q (w 0x1a520eac1d50375 0x434406881982ea 0xec43df83f10082 0x262e0bd880c90af) (w 0x11ac18f485790ae 0x6ec058807093f3 0x6d2038c1d303ba 0x91413e81d304b6)))) (q (q (q (w 0x192c35482311032 0x10442b80ed01ca 0x181c3df83b107e2 0x158427649ff8156) (w 0x2c8e13b84ee961f 0x192c40c82450ea2 0x8c4086885701da 0xfc402089ff0156)) (q (w 0xc7a055c3b10f7e 0x27fe1cb8857873e 0x1a4435b82c1054d 0xca423286dd0dbe) (w 0x1b7e36386da8d6f 0x131a5b8c2c1058a 0xa9c42e86b10596 0x1adc30585b516e2))) (q (q (w 0x8242774b798652 0x118422c86c8975b 0x81e10384ee975f 0x2ec62aa852909d1) (w 0x262a5dfc313177d 0xb1c36a498b81da 0xec5e846d5852a 0xfc01b81b69787)) (q (w 0xf525e1cbc307ea 0x27da5c9c3d31726 0x12f438e83970132 0x28ce31a81651466) (w 0x2e2421c8abd0d89 0x12241d88b92957b 0x4343224b89890e 0x119435b86dd07ea)))))) (q (q (q (q (q (w 0x43406646b78652 0x288c24186b69727 0x2a544c583d307aa 0x1c235bc3b10462) (w 0x914038c27d0126 0xc5c14a83231032 0x8c40ae84870912 0x19143538673151e)) (q (w 0x2f1607286490cbe 0x9740cd86291221 0xfbc17a80709223 0x57440c82451222) (w 0x10e42328bbf064a 0x2a3c3718bc507a2 0x197c32286a70ce6 0x2ac35b80e50c92))) (q (q (w 0xec41188a951316 0x1c6055848315d6 0x1196505843908c9 0x11941e882a11405) (w 0x2a3c371817d0762 0x2c945608bc888cb 0x2a3c32584650902 0x1c40be880d01ca)) (q (w 0xec4118898b152a 0x6bc17d40718156 0x1aec36b82a709fe 0x197e5478a1288cb) (w 0x19ce163805d05f1 0xd241a9865308c9 0x16d41fa8817021a 0x11840ba860b16f2)))) (q (q (q (w 0x2034511824708ba 0x2a544c583d307aa 0x2ac32f83b10462 0xec41188a9500e2) (w 0x39413b869486a7 0xd4c0be880d048a 0x1c4118898b152a 0x120c05540718762)) (q (w 0x119635c868286a7 0xfc17d8685054e 0xd341a483f5006e 0xfc1fa42a78002) (w 0x1a0c163805d0d0a 0x415386c710ba 0x182e2e484e4854f 0x12f232fc51309c9))) (q (q (w 0x1a0e0b28a33073e 0xfd2353c2351691 0x5c0db82d104b2 0x16d4329801f053a) (w 0x12241d886db0d4e 0x7c00b81b68d6f 0x1cda371cadb0ca6 0x217640e863704c2)) (q (w 0x280e00e86d515ed 0x1a12519c01305f9 0x2c960cc8aeb8076 0x43c0cc8aeb07e9) (w 0x64a33fc67f0c92 0xa541684aeb8ac2 0x197e264865e9693 0x2ecc340820713d1))))) (q (q (q (q (w 0x280c36a8bc3164a 0x741d8867f0d7a 0x1b045a486c6840f 0x81c00286a70db6) (w 0x81e24484870762 0x2c945d986811759 0x280c36a8b498d7a 0x280e00e83b10cfe)) (q (w 0x2eb436385490b1d 0x18ac36d86cf09de 0xec41038a030d4e 0x81e5c48489090e) (w 0x2b92501c3251465 0x1c45c483f50d3e 0xec40d586070156 0x82436086988d3f))) (q (q (w 0x28ce000855105a2 0x28cc33f8b4915ed 0x1b145018ade9467 0x9542da46738ce6) (w 0x217436c85f71407 0x6c16881b70d7a 0x13ba42ec0010026 0x2c945d9868103a2)) (q (w 0x19fc57b86bd1786 0x121c3398a3310ba 0xec41e884530912 0x1c43038b890d3e) (w 0x19fe0d580590156 0xbf40d881af03c1 0x1a6c360827b05a2 0xcbc19683250d5a)))) (q (q (q (w 0x1a9c36289110db6 0x19fc00280c515b6 0x122424380711712 0xfbc1d8860707a2) (w 0x7860d580ab0d3e 0x6c43418abd0edd 0x19cc17e895115b6 0x12f421683710eca)) (q (w 0x1ca4414863914c6 0xf4422981e10ed2 0x1c45c4847b0762 0x1224243860700b2) (w 0xfd20d8c1ab0156 0x6c400e820715ca 0x181c0388b890762 0x2b7a0d8c1ab0156))) (q (q (w 0x66c56d893b0706 0x1c40558b890362 0x6c60d5860700b2 0x78656d838301dd) (w 0x6ac05584830361 0x81e0d583528363 0x1a9a13dc6531425 0xc5c36486530d9e)) (q (w 0xec42438489054e 0x740d580ab00e2 0x1dcc130873a86a7 0xd4c19588690cff) (w 0x6c40d5805900e2 0x1b3c5014353879e 0x17e45d7866b03c2 0x16403883b11426)))))))) (q (q (q (q (q (q (q (w 0x6c43a881ab0156 0x12241d8835307a2 0x1cc20f0c1ab0156 0x9ea1a9c16302d6) (w 0x66c56d893b0706 0x19fc0f081ab0156 0x6c40d5805900e2 0x1afc0cd86b68363)) (q (w 0x2ebc36382a70dc6 0x121c03883b11426 0x17e40d580ab0912 0xec43e683d508c2) (w 0x6c42418b890362 0x16d20d8c1ab0156 0x19ac26780ef018a 0xa8c2fc8a1310d2))) (q (q (w 0x1c405583b107a2 0x1f340d881ab00b2 0x7862438b32818b 0x2ccc14d80ad102d) (w 0x2b6c1fa819b069a 0x27ac1d88005021a 0x6ac05584390362 0xec45e1827a815b)) (q (w 0x31405681ab0156 0x2aa153c1b10546 0x31405681ab04f6 0x283213dc1b10546) (w 0x2a541fa85ad069a 0xa9c269827b021e 0x2ac0d889eb0762 0x27ac40b427b8356)))) (q (q (q (w 0x96c1fa42a78362 0x2b7c1c182a7069a 0x1c426e8bc30a9a 0x6ac055843900b2) (w 0x9ec1ea80c5015a 0x1992153c1b10762 0x2b9407783f51782 0x9ec1ea82a70036)) (q (w 0xec40628439015a 0x6ac02c80710156 0x782056c1b113d6 0x2b6c1fa819b069a) (w 0x3161d88005021a 0x192c5e1817915f1 0x31424384890d92 0x221c1e882a30542))) (q (q (w 0x6c40d580ab0762 0x3be0568750818b 0xc7a0f0c2070e8d 0x17fc19a84330722) (w 0x98425e84bb0c42 0xa0c0f086391036 0x17c41f483cb01de 0xd4c062845308f6)) (q (w 0x6ac02c82070156 0x1b140d78a0a81df 0xbf4495867315b6 0x10b41b887651156) (w 0x1dcc31c8a63097a 0xd4c07787690e52 0x133423d805900e2 0x31421c8453015a))))) (q (q (q (q (w 0x2ac24482070362 0x59c38840598356 0x2ae1188a9480e3 0x5ac3a340ad951e) (w 0x15e02b82fa818b 0x2ac2056c3b10159 0x13d40d040ef885a 0x1cc407587688363)) (q (w 0x81e45e872483c3 0x289213dc1650e8d 0x87c0e642a18762 0x50c5c94215842a) (w 0x9241ea801f0c96 0xec40558231015a 0x42c38541438ce2 0x744057421f8cce))) (q (q (w 0x6c42da41d983b2 0xa9e19483d48363 0x1692216c1e90c41 0x1cf2219c3a10a66) (w 0xa7417c443980b2 0x14cc5448432899f 0x18a40d844d3844e 0x81c10f41b184ba)) (q (w 0x87e21c825f0e52 0x87a2d6cb710b69 0x194a10fc059102a 0x4c17c46678022) (w 0x2c9a335c29d07aa 0x3a43294671853a 0xa6c385467381c6 0xc9417e467f87aa)))) (q (q (q (w 0x17e422c85ac8d07 0x1b5c55a45ad8762 0x1a9e24a831e8d3f 0x8fc1d8820707a9) (w 0x1ade11f82068d5b 0x1afe31a83970979 0xa6c36a82330b59 0x3b43258bae8b5b)) (q (w 0x1b561ea83d101ca 0x14ac2aa85dd0c15 0x11642d646e393ee 0x2c7c2fc8add0daa) (w 0x75c0c245ad8762 0x1b5c58e8b208dab 0x18a43498a8b0b6a 0xb140d886890d1e))) (q (q (w 0x122411883b107de 0x1c2e19282f48d1f 0x4343298671062e 0x16434783f50cd6) (w 0x121c10f83b10156 0x13d4168466b8912 0x1a3431486c10b6a 0x12241f781b104ba)) (q (w 0x9ec07787408363 0x9ee24e80ef81be 0x924194801f1099 0x43413d83ef87aa) (w 0x19ac0d883f50202 0x8c402c84870912 0x9ee10f83b10156 0x1b5c2a1818109b9)))))) (q (q (q (q (q (w 0x2bd42da857509de 0x1c1c11886c50bfa 0x2c40e98b988aeb 0xbf4037809309de) (w 0x5742ba8325065e 0x191433086770cae 0xf5407680ad0c96 0xb1458f823100b2)) (q (w 0xec405588670b5a 0x1be10f87bf021a 0xa6c33886530d3d 0x2c7c162806f053a) (w 0x219c1d880ab0462 0x1be10f87bf021a 0x2c624e80ef07a9 0x3be00f81d70d29))) (q (q (w 0x5761e78a930492 0x404086806f0162 0x8c4091827b0f7e 0x127410f83b10156) (w 0x43410383ee8163 0x122433581b107ea 0x8c411f8059090e 0x9ee10f83b10156)) (q (w 0x1efc086815d0d59 0x2ac11880b104f6 0x1cc2058c21f0762 0x6c4150815d84ce) (w 0x8c402c84830cd6 0x2c410f83b10156 0x11540a186c88363 0x2c7c0378ac108b6)))) (q (q (q (w 0x1be10f8bc70762 0xf5412480ef048d 0x74c05740ef8462 0x764122414383ba) (w 0x12ac277815b0286 0x8c4560834706a2 0x7820a1c67710ce 0x195c03a814304ce)) (q (w 0x3b4056864b0c8a 0x1efc086806f01de 0x16405881b1178e 0x87c1d880ab047e) (w 0x8fc133820680b3 0x87c1d8805907a6 0x88c14840598872 0x1d602c874e80df))) (q (q (w 0x1022056c1df134d 0x15e428440b18312 0x50e24a86be81df 0x168a0d8c3350979) (w 0xc9c17a41d98af6 0x81e31a89f683bb 0x130210fc56d1249 0x1c0c30d833502ca)) (q (w 0xc962a28b3884f7 0x2ea2197c1590e21 0xab4274435180a2 0x111423b43ef8aae) (w 0x73445980ee8873 0xc7a077c5c90c02 0x4ba23bc46b08e6 0xd6c176457580b6))))) (q (q (q (q (w 0x142a2d6c30d0622 0xa4c1ea46618ad6 0x16dc2e184ea8cd7 0x5641c584ac8d1f) (w 0x1ab61cf84c08d3f 0xc2a362c42b1441 0x2d9a3b9c055057e 0x1d240ac0eb0762)) (q (w 0x67c34a484d84d2 0x198615f866090bb 0x732433c55f063d 0x2c240c248ab8136) (w 0x18e424187a49257 0xab4305861a8f4b 0x2e72305c5dd0abe 0x207c123493b83ae))) (q (q (w 0x27ae5a881a0903f 0x1f3240cc17b1031 0x8140dd47cd903e 0x28361358724903f) (w 0x284e28382bf07e9 0x1cfa510c38712a1 0x5644514a338506 0x298e1798a0c9147)) (q (w 0x88614882211305 0x2a6a544c06d12f9 0x66c5434a8b82b2 0x2a5608583f29527) (w 0x22da54dc2630ea5 0x6bc0974ab182fa 0x42c118825d116e 0x14845564ab581d6)))) (q (q (q (w 0x18c0eb892a957b 0x189440a8b37116e 0x1d6c0858abd0eaa 0x2b7e31985d7156a) (w 0x275c4a589f90975 0x11ec312827502d6 0x2b96319842b178e 0x42c57289530ea9)) (q (w 0xec455a875f0eb6 0x9d41254ab595be 0x2b96131876895bf 0x26643b54af9957a) (w 0x14c4296876d11f2 0x2b9421585f504c6 0x2ad431985d715f2 0x2be613188bc95cb))) (q (q (w 0x2be41318ac70ec9 0x2ad454d8ab515ca 0x2136506884d14c6 0x175c07582310f99) (w 0x21342e08633141a 0x20ac35747cd9142 0x14b4556482b8496 0x1d63e68074909b)) (q (w 0x13aa3e6c10f07e5 0x298e2ee84e515d6 0x2a6e159819109d5 0x169a027c04f0a19) (w 0x88c156831f0726 0x295a556c4e50bfe 0x17245564a578bba 0x15542ee893d071e))))))) (q (q (q (q (q (q (w 0x2ad64058724955b 0x2ab2572c1991665 0x1b543124aad8a52 0x12541b046d5916e) (w 0x167c2bc896a86c3 0x2be61c7822295d7 0x732430c2ad10c1 0x86c4804b098aba)) (q (w 0x24062bb8a348437 0x139a51acb5b0e95 0x170c49e88cd03d2 0x18bc2aa85dd0b82) (w 0x78c2734b1d8a4e 0x65c33041e3919a 0x139c19d88b48cc3 0x175c49e85c9111a))) (q (q (w 0x22d629385550c5e 0x2af2500c5131401 0x125425b4abd8bd2 0x172446644b78722) (w 0x20641224b1f8c36 0x2c9615f88ac9643 0x24a625d89290f91 0x1c0a593c9d708ee)) (q (w 0x298a59cc61b066a 0x2d460048b498572 0x10262b0842d0811 0x21e2216c1e909d9) (w 0x5d41224b7180ba 0x4f401784ea96f3 0x6e25c4c0830566 0xb44bf4b9380ba)))) (q (q (q (w 0x2bce20a8af292ff 0x2d3a359c5ed0d65 0x14a41f74b4f881a 0x29162ec8a4487df) (w 0x2132539c63514e5 0x18ec362484d8bb2 0x2a6e2f28a9a8d8b 0x2e02480c51d1201)) (q (w 0x18c455e4b818692 0xd6c2834b998bae 0x18843008b089753 0x11ac13d4b098c3e) (w 0x15b457b4baf8bfe 0x77c2c74af78ae2 0x2efe0bd82489767 0x22925e0c62f149d))) (q (q (w 0x123c25d42ff85fe 0x7a446648a588d6 0x25c20f4c4c91402 0x187a428c5e110a2) (w 0x17d24b8c5c90b76 0x5f44154bc3884a 0x2f1603a87429057 0xc7a5e4c6310fd1)) (q (w 0x13045598bcb94de 0x17fc30d4bcf914a 0x298c01789f497a3 0x145c157826f083e) (w 0x15e42d24bd58992 0x2f5e065822b12d6 0xadc420802f07bd 0xa4410b882297b3))))) (q (q (q (q (w 0x1d3428e8bd6842f 0x1abc3d548238e22 0x2aec2554bd78ede 0xfdc57b88009577) (w 0x120c1f983b90906 0x2b2620f8ac897b7 0x12545eec09d02a9 0x132428b826e97bf)) (q (w 0x5541ae80ba97c3 0x177c10b4be3813a 0x2c9a5f2c63908e2 0x7442c94be7883e) (w 0x11c43a14be983b6 0x2b0c14f882097d7 0x2b64364429f8306 0x20861f988db076e))) (q (q (w 0x2b4c41b8b9513d5 0x42c118880d04ba 0x6ac278873f13d7 0x2fb61dc8b0095b3) (w 0x20025f3c63917cd 0x21fc5438bef8cc2 0x2f9c3b4848317e3 0x1d9c085812d02ae)) (q (w 0xf0c07f4bf380ea 0x107c2388a1b07be 0x19a44f54bf5855e 0x19a60858231101a) (w 0x1dbc5f38bdb0ed1 0x55c5ca8bf30a3a 0x1d43b3810b025a 0x13c456986690eca)))) (q (q (q (w 0x19a43a98ac700c2 0x1862788ad915a6 0x42c5438bed07e5 0x120c0858bf08a3b) (w 0x17a42908bc28cd3 0x1da631987410ecf 0x2c9a030c0610e49 0x2b6631c849d06a6)) (q (w 0x974593c04307ed 0xd4c5e74b95821e 0x2c7a5e7c471093a 0xd7c28844098812) (w 0x2f9e1ad831e97b7 0x1bf2533c41f14cd 0xad418f46fd82fa 0x236c1a784a297db))) (q (q (w 0x2522251c3f71002 0xedc36483e506fa 0x2fc61f988db075e 0xaa25f9c3af07e5) (w 0xedc4ec46b18d62 0x228c1f98801069e 0x1d024ecc48307ee 0xf9420f829305ee)) (q (w 0x12ec1b887430bbe 0x1d1c31c8beb097a 0x21fc1fb815708f6 0xe402183af0262) (w 0x1d40d58b010156 0x2fae118810b04ba 0x38407380df04da 0x14725fbc06109e2)))))) (q (q (q (q (q (w 0x14760858a87164e 0x1c22593cbf70e7d 0x1c263188421148a 0x2c9c03080df0e8e) (w 0x2f04210874697ef 0x42c2eb8bf097f3 0x2e6c39e890f0906 0x1d3413480e701be)) (q (w 0x2c9c2eb8bf70ed2 0x175c5fc476980c2 0x2c9c3b4851b0cd2 0x1c223b4c0750e86) (w 0x1c262eb84211782 0x1c943b4c7690e7d 0x15e1c48056964f 0x121c5f8c3b707e5))) (q (q (w 0x191433280f097ef 0x164c2a484ee81e3 0x15263648bad06fa 0xc7a332c3b91699) (w 0x236c2a44b4d8642 0x2d22a4c3f3076e 0x6ac55a48db812a 0x2ca5fccb270246)) (q (w 0x25fc1d58097812e 0x2a145ea896b0512 0xf045d7861f15f6 0x2acc537831f0bfe) (w 0x3c5fc86390982 0x11c42ef8139026e 0x2c9c07c80f50846 0x27d446c813c8167)))) (q (q (q (w 0x4e621189690786 0x14ec26f863907cd 0x4e403d807d1286 0x17144fa8471027a) (w 0x5bc21189690b9e 0xc7a03dcb270166 0x65c5ed40b386be 0xcc4118825d063e)) (q (w 0xfd423d82bf0972 0x11c40b2810107e6 0x173c1d785c513ea 0x4d421189690782) (w 0x25a209cc07b164e 0x29bc18f83c1026a 0x20a431c84c11566 0x11c4211807b0272))) (q (q (w 0x1a6c488407b964e 0x20641dc810d0cca 0x20dc0eb8231142a 0x43c4e64139901a) (w 0x4e61188139021f 0xf9e118810f1031 0x215a03dc07b0e8d 0x137e2608ab3016e)) (q (w 0x18d421184711022 0x2c9c03d816582ca 0x204606f897480f7 0x1b9e2ef882b0dce) (w 0x20a630f860100dd 0x2a1203dc07b0e8d 0x29bc2e588578576 0x4dc28a84c104f6))))) (q (q (q (q (w 0x11c43188b9901f2 0x2f042f487091792 0x1ec3a385df0852 0x1ee03a8743164e) (w 0xc7a13dc5dd1401 0x8c44b944299566 0x14a453f8a3e8e13 0x23662ef8555055e)) (q (w 0x177c23683c107b9 0x25fe1188ac49223 0x5540a6844d0291 0xf8407a800f0142) (w 0x144c0f4444d945a 0x3740a641e98aaa 0x2736085897e81bb 0x13b2408c81110dd))) (q (q (w 0x2c4d1498d931a 0x27d6126823d07ca 0xf7253fc38b0e39 0x186c51789a39346) (w 0x14c45e14afb8bbe 0x30c45187109733 0x42c3a4817d0a0a 0x1416118873d0e4a)) (q (w 0xa242d380b30b3d 0xf6427285c9127a 0x2c7423684750bea 0x177c42f85550a4e) (w 0x2cc13585048167 0x17142f98afa8167 0x17fc5f642898b82 0x21ba1ecc9f70dc6)))) (q (q (q (w 0x14f41f285058526 0x2ae426f45f38b96 0x16c454c89ec89bf 0x177c37389730b96) (w 0x187a371c17d08e2 0x1b8c13a8a1f0be6 0x11c42ef882b01be 0x137a371c7490be7)) (q (w 0x21da26fc4710516 0x1db43868ad1113a 0x1d943b587530a6e 0x21be2e583dc8ed7) (w 0xf9244ec6e30e79 0x762429c4ed10a6 0x76613f896b0446 0x50a451c19b12b1))) (q (q (w 0x20742ff831f02d6 0x2a661a9814292b3 0x2ae44b481571195 0x322465c471083e) (w 0x172c14185df12ea 0x156c4ac40c9903a 0x25662388283143e 0x7324bac96b1611)) (q (w 0x1804058821514ee 0x85629585550b92 0x17bc28f81a30a15 0x130c11e82e90baa) (w 0xaec26b800b0012 0x91c06f83e50526 0x27b430f853d04ea 0x177c18d85ff0782)))))))))) (q (q (q (q (w 0x168a53bc1cb08e2 0x29dc18f855b073e 0x27d2219c2270866 0x8f400680d30dde) (w 0x17fc1e089ed0baa 0x1caa377c4710bbe 0x2faa4fac73515a2 0x6044fa80e1135e)) (q (w 0x91c12280df0306 0x29cc50f853304ea 0x17bc377831f0ab6 0x10cc2b585790996) (w 0x59411383e90462 0x177c23889750396 0x1c020c1c73f0e92 0x28b442b44338d16))) (q (q (w 0xf622f7c4710bbe 0x109c4024215842a 0x1a2e0858b4287b3 0x2f2a377c19b058a) (w 0x108c0b784c1175e 0x25a402c4710bbe 0x2aca04bc00f00ee 0x52242bc42302de)) (q (w 0x29de0aa815301ae 0xfa40cd89410d15 0x69417285108d17 0x33c07f42e58afa) (w 0x2b4637787809283 0x201623888571009 0x2bee14881fb0a11 0x204c42f85c9049d)))) (w 0x93e293855513ee 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(16,62871669684270893737582734),(19,8560262142083443769477),(20,66800826099900788803485832),(21,8412530502476195242009),(24,108312298430598),(30,33853944789827131569438764),(39,74357498236005667501695111),(41,109413085282471),(43,508946894765039623),(44,8120885333),(48,9335092931777203462164),(55,1153054008375984288),(56,1318928),(58,16979255381),(60,50583642480708),(61,1139537711398125655),(64,56631627382820),(71,56627600588808),(75,435807790236709231395010084996),(76,139105066926284),(85,47834259169287),(86,7315365940),(88,9335097462319832473769),(89,42540427931314017009413958589768982581),(91,77380587593325485431103688),(92,77379554490087314904653984),(97,140753663131793),(98,1319008),(100,77380587498746592372097125),(101,139104395690129),(109,12081062043),(110,950361786695205006),(119,626473529050466816413817733289),(120,3099161102320341663748),(121,67076719501344),(135,47832111587335),(137,10268893316),(138,1040449724912705683),(156,47832312913940),(160,968391030020956309),(161,9335137992517053178016),(162,1126003273486450835),(174,123156644495384),(178,1139543211977121945),(193,348491185593042022272599711586846376271959),(202,1013428127551529110),(214,4058747620857078947877),(216,77379997225459182223335584),(217,4612140908928995213316),(226,3285036),(234,490917101146767368),(236,77380587593334830743019709),(238,490934695480574020),(240,8264952076524132671509),(241,604186074354943536044875063464),(243,140753394573472),(244,626471413245770012427306827944),(245,1153058409375523029),(248,563001086416896044),(253,131957436039345),(254,9187550532977523703905),(259,9335178533710396661980),(264,37782953708079925550268453),(265,12483698857),(266,633901773933556344464890044585),(267,77380587606836832189546641),(269,8892267488468502978696),(270,47834460635158),(271,67627549253702),(272,633901773675297423281425219729),(273,16174760113),(294,12483715221),(295,633901773859782885566607753384),(299,1040453574143418569),(311,8560320698775009566884),(312,74357940935341041152909458),(313,391859900382445593),(316,999917878961037335),(317,9335137998565105508516),(323,9445872508950931742893),(324,633901773859796389218060247240),(326,604183655912936430039030988932),(335,454903698095767557),(336,47834460635161),(338,22542136057863),(339,418881500093194260),(369,999917878962151559),(370,9076838540037728886919),(377,53332153114649),(383,954878033323925636),(395,224306412503116),(402,563012083143884878),(407,79171347030041),(411,4868332964281059952614886513688712),(413,1153060606586691772),(424,999908529421893767),(425,10805313560),(427,999917878962102407),(428,4058707082415199346758),(432,9445746394416597434518),(433,9076770979996205965462),(444,138553499295951),(449,22542538678277),(454,6815127335798129937043953392230409),(455,9445872508951535780027),(465,33551455035462749084246022),(468,9187519004480523280552),(478,14351972260597132320786),(492,9335011883480142913689),(495,990910679573102740),(499,391842307391135762),(503,1085493418036633764),(511,122608969900183),(513,999917878962077846),(515,9076838537839242788999),(516,42540427918933106160482620631105831080),(532,77379554481081215765545120),(534,73753182891143743202107565),(536,69823731201487537983512728),(537,3006759),(540,1008928926910283980),(542,1253428),(543,222657614962764),(544,14757823148216879308818),(545,125355130912784),(547,74357940935342691024781490),(550,40545916536407217510708418200516894870),(551,3542193746401240399948),(562,2662693),(571,139103322218702),(593,33853686508386852268064772),(603,9445746396616225054921),(611,213861857525859),(615,382846105198592005),(616,436889300592959505),(617,42540184495352216104079571086688682153),(623,77380587593328783965987005),(625,5192923329947630627136762545610900),(628,1062977070777794724),(631,3244076),(640,3557081110),(641,4612122915425703338009),(642,887268506998317097),(645,1071984270166769830),(647,55531042119757),(654,3763559177233161723908),(676,279802861845341675644130607108),(680,26391030702085),(681,37480722248671019093557292),(684,73753367372096930460377261),(695,508963389319012425),(698,328776518169952263),(724,62129319952422),(726,574473699433001609407595872390),(735,1153060608666992819),(759,626466576952128180762808254664),(761,633901773564549396592580796457),(769,74357940935341590908985522),(770,508960089106333764),(772,217709812637772),(773,77380587552798586611278025),(778,563000534513369133),(779,65289669037080275546341511),(784,1153060608667254972),(786,46733271146521),(787,436891499952111624),(801,405366852517601329),(802,213856219611140),(803,1751914000486121476),(804,216055242866692),(805,218254266122244),(806,563009333223923732),(807,3186732),(808,222652312633348),(809,224851335888900),(810,486444291267928132),(812,9445872497403442266260),(813,53332421550148),(814,1040449725718405270),(815,9003096605238333579460),(816,1044962114592628775),(817,3318031),(818,6308945939),(819,224859053506566),(820,1044962113653235737),(821,108307600261140),(823,490942942623146004),(824,27203967239142594794635270),(825,1842018978516606982),(828,3318049),(829,3350817),(831,26297272892446018470330388),(832,3252517),(833,418877101442629640),(834,88255274414892394825711620),(835,3186983),(837,72542928378967023256150041),(839,1112516666678870180),(840,213861052039244),(841,3219500),(842,24190463819780),(843,216060075294796),(844,3309612),(845,3350572),(847,508960090381033489),(848,1121517267924459668),(849,9076798001593969721415),(850,56631425687559),(851,123710025187532),(853,9076798001593969074199),(854,77380144799410672119685280),(855,486444288650321940),(856,14315123807345938309124),(857,1071983720276877513),(858,3252549),(859,83568588398613),(860,3318085),(863,76473450434700800018735264),(864,3318087),(866,9187564039927510933664),(867,222657145061452),(868,217709342736460),(869,14647120165776485146642),(870,999917878961578119),(871,218259904036963),(873,131947905556553),(874,88255274563517779733061636),(875,224307217989731),(876,216060880781411),(877,222108194734179),(879,3763586205431351590988),(880,3318109),(881,633901773564562913996048867369),(882,192970331111500),(883,5192923322693485368541051275878441),(884,972895723387936791),(885,968391031363379333),(886,959377234770149510),(887,463918595274252313),(888,2213848003815994867716),(890,8892362091552025682056),(892,277331515718200808123054522372),(894,486444289120182313),(897,633901773896676373164203933900),(898,9003002018100078477460),(900,55529364168745),(901,418877101442646084),(902,8486403092793753395252),(947,9445854496202428162249),(948,9335092931777203462169),(949,2854832985567564224862869008668987392979795993),(953,8560226109437797523465),(978,9482766000939929952343),(989,463922444504809545),(990,463924093772251215),(991,51682885672982),(992,110511187443849),(993,463922444504735766),(994,382835107532316694),(995,47830903496724),(996,15101321420),(997,51682885394454),(998,51682885648391),(999,8389361724),(1000,7969952822025367494789),(1001,9076770979996205965513),(1002,8744711522236567945300),(1003,138549270642784),(1004,60480052568134),(1005,977347095474798616),(1006,8006697660041149349940),(1007,8302025742199402438809),(1008,136350247354464),(1009,4949492321115697447297210518143173),(1010,8053391384),(1011,9335174030110970544343),(1012,9445854497302006997205),(1013,459391353932275718),(1014,977365238222078024),(1015,55530907795492),(1016,8596867351469420511256),(1017,73753182891143743537709225),(1018,74357498236005668642955430),(1019,8523368657784919367830),(1020,8389509214),(1021,68725785616399),(1022,56631627259945),(1023,1108009217821393049),(1024,60479448473622),(1025,7895891064022731325464),(1026,77380587588826834210037913),(1027,47834460618772),(1028,563012082607071317),(1029,1253416),(1030,3557064724),(1031,3556843525),(1032,4949452701291341164198335143550997),(1033,9445872508951536042172),(1034,3726634162791054221337),(1035,49483258363948),(1036,238713322722181126),(1037,1139548159779504309),(1038,1153060609606779061),(1039,97309530816520),(1040,279804977723820953424692953092),(1041,77380587548283440835985424),(1042,8560262140434176327816),(1043,9076770979996205916295),(1044,77380587606848379209351328),(1045,77380587498685011130130452),(1046,1013428677844189334),(1047,9335052421375286984858),(1048,77380587521269540660576461),(1049,3726625148993857298457),(1050,117110136283270),(1051,4026966036),(1052,117108257235078),(1053,8389492796),(1054,623996137740767002339090776239),(1055,8265105224754282021006),(1056,8560320698775009263749),(1057,117112150016204),(1058,53332153090118),(1059,83023128215684),(1060,4132570628150711140428),(1061,900803498021822473),(1062,9445854497301805670601),(1063,623995533130310267332200071364),(1064,9445872497403442348204),(1065,332154806985943009991273135773549839351976),(1066,68727060865116),(1067,9445746396616023728281),(1068,623994323909329235074650570885),(1069,4026966052),(1070,463894953492365316),(1071,76473745654667421699965096),(1072,76473561146694288360972489),(1073,3800484189480675614761),(1074,463926290513526825),(1075,1139541013222342862),(1076,8389492828),(1077,54431530385428),(1078,76473634987712128990462130),(1079,9261364524272049627332),(1080,140749300826173),(1081,508960090381426720),(1082,7969952822025031950489),(1083,360328107062009881),(1084,508960089106333704),(1085,4169401049959085973529),(1086,7342313101425507639321),(1087,53332152991769),(1088,3726571094801937383449),(1089,508960090515644448),(1090,508960090515308561),(1091,454914145604223049),(1092,9445854489054595850375),(1093,604184865318429912086009036892),(1094,9187541525778134745284),(1095,414377898519330836),(1096,454910296508121096),(1097,454914145604149268),(1098,1153024870445277344),(1099,563017031214735452),(1100,328785314934104084),(1101,328801260268757017),(1102,633901773564562913996049809461),(1103,53332153114694),(1104,2039860),(1105,463926292795433001),(1106,9445872500154771898528),(1107,74357940935341591244529842),(1108,68726255394893),(1109,102266125295759),(1110,74357498236005667501834374),(1111,563017029805252677),(1112,81919790981188),(1113,1040433780048076967),(1114,76473745654667421163258044),(1115,46732801245209),(1116,851279296895164548),(1117,382835108740366361),(1118,98961750958101),(1119,574473094970082798742581878982),(1120,756683907134595081),(1121,14647106647829904506884),(1122,9335174032860555051224),(1123,436895898602676292),(1124,17593863831559),(1125,5192923329040788656946355200270358),(1126,604186074354943536044875022504),(1127,238708374114467845),(1128,116004987002950),(1129,9002984002601855197205),(1130,139103053717710),(1131,76473561074627897156288660),(1132,76473450452711899523522708),(1133,7674566190327542120583),(1134,108312969494662),(1135,328785314934104086),(1136,563000534983155732),(1137,8449599696438547349637),(1138,963862685744357416),(1139,508946892819054609),(1140,116556621946973),(1141,9076811516241478590614),(1142,563017031214342189),(1143,8302025743298780012704),(1144,73753035317191154129739940),(1145,9003056068993060470893),(1146,70125667467947571225600133),(1147,9002984003701568995476),(1148,1080990366486618164),(1149,77380144799411771899838671),(1150,328789163828887577),(1151,495452589698629654),(1152,9076883578784056991945),(1153,67077793439838),(1154,1121523316177813670),(1155,74357239914028594649227462),(1156,9076811514592278274246),(1157,9076770979995400183955),(1158,563009333827960868),(1159,62128246087753),(1160,1139531116745236676),(1161,508966138433806377),(1162,73752444949314404689027219),(1163,131957435981998),(1164,499956189527375916),(1165,463922444504735782),(1166,60480052314153),(1167,62129319755817),(1168,508963389520404553),(1169,62129655570480),(1170,67627347927110),(1171,77379554481080115515695264),(1172,77380587521268441148891296),(1173,450384154677518340),(1174,9445746394417134698656),(1175,77380144799408473029337248),(1176,8523395679932774531204),(1177,563012082606833700),(1178,508946894630821896),(1179,1071953480082833553),(1180,9076843046387409543207),(1181,8321998885),(1182,9445872513900143747260),(1183,1080990368634101844),(1184,810731505945059460),(1185,9076843046387410083975),(1186,508966136420106257),(1187,41211057936378048911392574108870181030),(1188,887253111956381721),(1189,77380587521266241387331744),(1190,8302021240249378193558),(1191,8892371100950437871782),(1192,360328106927792145),(1193,463918595878494230),(1194,7674750854956036792455),(1195,70126220906302428157116551),(1196,9445872508951267549365),(1197,76473561092628545058742366),(1198,8855121781692070961176),(1199,7859218307238809895077),(1200,8855391997672062066729),(1201,8855337954475728314409),(1202,8855464055267173736489),(1203,8855337958878606925848),(1204,9335065929974743187604),(1205,16980091054),(1206,9076870068535266418886),(1207,9261364533069014925476),(1208,1153060608063275196),(1209,454896551270432809),(1210,9445872510601608790190),(1211,4612194980714644938793),(1212,972895730905170070),(1213,3136320334185749331972),(1214,508960089106317320),(1215,56628405936150),(1216,131399223705648),(1217,12483698833),(1218,218254736023556),(1219,62129320009769),(1220,140750106263585),(1221,46732801286149),(1222,40546241087151246373718810008516706468),(1223,1837530776884428881),(1224,118210855485512),(1225,2498604),(1226,563009333223653420),(1227,131957436063918),(1228,60480052568105),(1229,62129655570512),(1230,9445872513900345000045),(1231,436892599463739424),(1232,563005485335814217),(1233,4949494795786518112014358254518404),(1234,463924644199129120),(1235,4094066732),(1236,56628204453895),(1237,53332421550112),(1238,75319768064036),(1239,3800254483356469837828),(1240,1013431426489106636),(1241,4575211414528975290444),(1242,118207634522244),(1243,14429642884),(1244,8117540287063797440645),(1245,122609976590540),(1246,14967038156),(1247,61575939850256),(1248,123709890928846),(1249,626471412470813042770552012880),(1250,68727060865084),(1251,118210990497894),(1252,1841994790200295428),(1253,3726625152843020312601),(1254,463918593932075033),(1255,130299712094288),(1256,504463088360718380),(1257,1787956542407122948),(1258,436900845800595473),(1259,9445746394416597770400),(1260,2271870062273733742726704921780246),(1261,68727060881502),(1262,37480832969667857997201445),(1263,382828510462550021),(1264,1035950524204638342),(1265,13503566162689428013134),(1266,9187451443338951557268),(1267,905307647540011140),(1268,61575939792912),(1269,3763527633344072458260),(1270,76473782561672966145056988),(1271,981902929958609095),(1272,25390246441303524251942918),(1273,9076798001594171465878),(1274,69520614010078284644802584),(1275,9445872513900143747292),(1276,1139534415615606988),(1277,4990042280206309504225034221305990),(1278,972895730502000735),(1279,132506252427473),(1280,9003096605238333579428),(1281,67076786634791),(1282,1121526065091354820),(1283,9076770979996407218326),(1284,59380540940356),(1285,55531578957860),(1286,2039832),(1287,1121527164602982497),(1288,62128715882575),(1289,609138438975003871652071751702),(1290,55528894308372),(1291,75264192600710592740270276),(1292,9003002018649968648388),(1293,8449622216635707965641),(1294,508946894630887441),(1295,9445872506202488479932),(1296,436889300593090577),(1297,52232909922324),(1298,47834259308569),(1299,9224493560170953719986),(1300,68726054076466),(1301,9187491980684071469216),(1302,9003002018649834406021),(1303,9187469459386929922181),(1304,549711876332749477534313398420),(1305,16980090932),(1306,1035887294701543465),(1307,1013423727357198486),(1308,114903864623172),(1309,8523368657784919343254),(1310,1067452079008948356),(1311,8449581680390569533588),(1312,77379554490087314904318097),(1313,1121518367436087446),(1314,1153058409308528856),(1315,9445854496202428186825),(1316,9002984002601856114836),(1317,9187518998432538239112),(1318,67076786634805),(1319,9445854496203099398360),(1320,9076798002144061571207),(1321,1121518367436087431),(1322,9187577559523157352663),(1323,9335137996365948010660),(1324,9445746396616224137297),(1325,9335137999112780685444),(1326,1139528917520589001),(1327,9002997515050206584980),(1328,70126220906298579530875015),(1329,626467786025566774630070681732),(1330,123709488177287),(1331,8449622216635707891860),(1332,8449599694788474871961),(1333,1031441426146336915),(1334,9445872510601273245907),(1335,9445872495206566863053),(1336,9445746397715736690841),(1337,9335137996365679403184),(1338,8892362086054467592393),(1339,999918976527237262),(1340,534855084371945943980223701127),(1341,1031445275377049801),(1342,9076798003793396162710),(1343,8412363878087015538769),(1344,70126147096801536703266948),(1345,9335137994716412084412),(1346,9335065929974743187652),(1347,51682885287958),(1348,4169401049958951755801),(1349,436871705521192977),(1350,4612235519709502054470),(1351,1842018980395655174),(1352,123709689569481),(1353,463922444504473622),(1354,51682885648409),(1355,12027736547755672788998),(1356,76473450434699699633782808),(1357,8560320698774204096645),(1358,53332153090070),(1359,1031442526463664276),(1360,490936345016475718),(1361,68726859505751),(1362,563003285574426644),(1363,9076798001593970114583),(1364,8449599694789079015572),(1365,73753035317191154398240964),(1366,9445872508951535886524),(1367,53332488675408),(1368,454910295165706265),(1369,9445746396616225054880),(1370,327704),(1371,37480131907821365780660300),(1372,77380144799410671918325920),(1373,436900846740561952),(1374,9445854496202428260553),(1375,8523364151435908554902),(1376,1837521980522930254),(1377,454892702778163205),(1378,56628204609558),(1379,391853302507315220),(1380,77379554481078465979482257),(1381,995412079304810661),(1382,463918595274121235),(1383,495452590436966473),(1384,74960780054225078624526361),(1385,47830433693704),(1386,77380144799411771899814089),(1387,54432000286740),(1388,1139534415280021528),(1389,5838782483),(1390,563017029469773901),(1391,103907405889556),(1392,8321998897),(1393,51682885287961),(1394,252566971723193293893406105639),(1395,53332421533776),(1396,1139534415213011140),(1397,633901773564598946642567602352),(1398,307043285955912527111399260236),(1399,1040455223477985427),(1400,4169419078102833283108),(1401,1040455223679312073),(1402,7382720599),(1403,34156249905595844747378692),(1404,9445872508951535780017),(1405,42540285932161151321779986228414038176),(1406,1022438075987951764),(1407,53332622811168),(1408,3763315956463528099844),(1409,8412679160296561352741),(1410,9298059812248247607377),(1411,8892402627796626940069),(1413,30224768984008543076139012),(1414,508963389251854384),(1415,76473561133181838197891236),(1416,60480052051990),(1417,454892702778335252),(1418,116551789518869),(1419,247606143699950350403966746630),(1420,4612104899927212531765),(1421,67077793480783),(1422,76473745681695617137934504),(1423,42540427918933106160482617329886527656),(1424,2213848007115939135494),(1425,217711691407413),(1426,74357498236005665488289863),(1427,1139537711398584407),(1428,8117526769666905809044),(1429,990909029500002437),(1430,66498890031625530464845957),(1431,3726656680787848798228),(1432,454892702644117512),(1433,30830929165428868883472390),(1434,436899746758729745),(1435,382835107062530056),(1436,633901773896676373164203933905),(1437,463922444504473625),(1438,56628070391816),(1439,216195324652494865),(1440,954875284611965077),(1442,549493036447842323),(1443,14647264289761727758386),(1444,42041541452770861791971978035911262340),(1445,12684795957),(1446,14631419981),(1447,1139534415213011077),(1448,42041541452770861791971978035911262343),(1449,55531914371117),(1450,179771359150084),(1451,68726725238869),(1452,328789163828871193),(1453,486445391383273513),(1454,4612194981816908029993),(1455,37783027504065619404881964),(1456,495452590168531017),(1457,508960090381541449),(1458,1035941177416278159),(1459,454910297112125460),(1460,3800267997455161958421),(1461,67077122302031),(1462,8302025743299115614368),(1463,68725584339012),(1464,4169401049959085973511),(1465,56630956449865),(1466,382819713698390024),(1467,454917444138770437),(1468,270245118056177705),(1469,436891499951816712),(1470,3726683708984293662752),(1471,1787946645930016772),(1472,62128246104143),(1473,222657547345936),(1474,563017030879060045),(1475,62127776325680),(1476,40546159957512831582515614891845533829),(1477,360328106927792153),(1478,198180926210064388),(1479,68726725271643),(1480,62129789599789),(1481,328789163828887559),(1482,51682885386247),(1483,563017031214809165),(1484,77380440041904639464612041),(1485,995357646566121545),(1486,8321998892),(1487,1787976882365546500),(1488,6912925703),(1489,508950742452011053),(1490,508960090515800137),(1491,454910297179234340),(1492,74357719601440902302277839),(1493,14647097629632178044934),(1494,217710886002729),(1496,9335137994714801275044),(1497,508967235126427693),(1498,1842020077893992452),(1499,123616465476733266517180420),(1500,441403896880578610),(1501,8389255239),(1502,68725315878991),(1503,238718270792957957),(1504,9335174031760842088664),(1506,16980279383),(1507,51682885672985),(1510,184661330094096391),(1511,9445872500154570547224),(1512,9445872510601273245915),(1513,140750106132529),(1515,72543961702884874863845396),(1516,70126147164368727669645445),(1518,999912927468372113),(1519,1013423726350483601),(1520,1040457422299799716),(1521,7637744768021169315976),(1522,9335065928323797614737),(1523,119860794851527),(1524,62127776047141),(1526,1031444175731146949),(1527,70126220356796744439488534),(1528,51683154124822),(1529,116004785676310),(1530,626466879183569567022136361092),(1531,6107619350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693846,get4 s2693846 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693846 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156c584c5cb0bdd 0x177c26f8a1f0c3e 0xa2c26044df88e2 0x2ebe30f8b391687) (w 0xf745378b430675 0x137c5d785cb0bde 0x2c2226fc4710bbe 0x11c42ef8b3914de)) (q (w 0x219c5368a849613 0x219e23885df17da 0x2412143c28710a1 0x96c3e14a6d837a) (w 0xfa43aa88e51236 0x154248dc7fd0eb6 0x120c33280f115c2 0x25cc59cc231021e))) (q (q (w 0x2c9c091873d142a 0x8fc03a86070e96 0x1ec3d04b438462 0x1d2411f891b1686) (w 0x1d94130872a9237 0x268a5a1c8a31676 0x32431085cb01fa 0x268e14185df103a)) (q (w 0x2742d1855d0041 0xc7c38785770456 0xbc40bf87ee8abb 0x42c43f84a307e6) (w 0xe1c0ab874b0aba 0x11d425384a906e2 0x120c2c289a308a6 0x1cfc1308435016e)))) (q (q (q (w 0x1cf45a185f107d2 0x1d1c3a0891b0906 0xf0c4f340b78e92 0x9b2178c3e1027a) (w 0x28544b98b390246 0x17c403a86070462 0x2cac178455d847e 0x42c4ec42f1884e)) (q (w 0x2cac08982f08fdf 0x113405080dc8227 0x44c07a8135001e 0x58c59589750396) (w 0x1fbc39285df084e 0x2bfc25584a908a6 0x28624182ef0b0a 0x1ca45938b3b0ed9))) (q (q (w 0x564411874a81bb 0x129c1b887251676 0x374141882908a6 0x177c0508157087a) (w 0x1cf42ae84830b0a 0x2863a38749016e 0x8c408786651641 0x204c06ec275016f)) (q (w 0x1c3451c41138906 0x14a414985a30eca 0x7a458f88530446 0x15542ef8283050a) (w 0x18042e585c91026 0x18b42b5811313ee 0x44e24189f70bee 0x168a09ac1d911a9))))) (q (q (q (q (w 0x17dc316856b15f2 0x120c2aa8135127a 0x44c22984a706e2 0x1d1c050873d0906) (w 0x9d437e87488143 0x44e29e873d0e7e 0x142428381a505d1 0x4d659383d90a76)) (q (w 0xc7c481896b0ebe 0x1d220d2c3e90ec2 0x25aa0ecc2750dce 0x76418f88f9026a) (w 0x120c316856b034a 0x17242e585f70bfe 0xfa4089861b0b82 0x28414185f10bbe))) (q (q (w 0x1cf40ec873e8227 0x177c18c87030b96 0x44e05081130506 0x25ac4c1809f0041) (w 0xe2c38a828504fe 0xc7c05b83710ede 0x120c25484a702ae 0x11d439e828304ea)) (q (w 0x284089845308da 0x4d60b682168227 0x5b62ef88111055 0x1ea438e8135164d) (w 0x120c3d58903110a 0x1c520d2c61f0bee 0x23e44428b27026a 0x14f40d2816d0ede)))) (q (q (q (w 0x120c31685cb0c42 0x6962ef861f0bee 0x5b45eb89030f51 0x37c09d806111f2) (w 0x159419d83e507ba 0x18b40d2815703ce 0x172c310853d0906 0x1862ef861f0bee)) (q (w 0x1f1c39b88850e1d 0x59c10b413b8906 0x10d209dc13b02db 0xf841f281ed12be) (w 0x54a0d2c5df0cb2 0x15940fc83190936 0x55c0f38291039a 0x37c07b813b0292))) (q (q (w 0x17fc0308261034a 0x188430f85cb0c02 0x1cf42f885df07d2 0x1592030c0a10226) (w 0x2ce450a41d983ce 0x1c520f4c483016e 0x88e3b7838b0442 0x7a43d5822114fd)) (q (w 0x55c03a86070446 0x15b43a641e98246 0x18b40f48b270e96 0x55c0ec861d0bee) (w 0x7a624184a9094e 0x884111c32f0e49 0x7a4254815704c2 0x177c030845308ea)))))) (q (q (q (q (q (w 0x28408984830e7a 0x37624180dc80c3 0x28ca089c5f71339 0xc7a06ec73d01ba) (w 0x16ac3dd41e985b2 0x109c1ee42219206 0x2843a642f1855e 0x2dc59c813887b3)) (q (w 0x4d438b40b78906 0x177c30f85cb05e2 0x177c0b6871e826b 0x69406f813a8273) (w 0x240c09a8139164e 0x188430f85cb0bee 0x220c254888508a6 0x17c42ef83e907b2))) (q (q (w 0x37424180610142 0x14f45e98592826b 0xe145b184530c42 0x177c437861e8273) (w 0xafc4688a3e8277 0x21c04e83090052 0xdc41c58713010f 0x4ec22988d5094e)) (q (w 0x4e43aa82af084e 0x181c05b81570906 0x4ea0b6c12300ea 0x9843b287dd055e) (w 0xabc04343d980ea 0x1d943ee831f0e2a 0x11b40ab807504c2 0x129c1c5837108ea)))) (q (q (q (w 0x4e41ec848308a6 0x1c7a043c15702da 0x240c39a8159042e 0x5b60ab861f0bee) (w 0x1d2c130c19b0b51 0xc7a1ecc483164e 0x3f4226c00f05ca 0x17fc42881a501ee)) (q (w 0x15842af85c10b96 0x188430f897102da 0x120c2f885df07d2 0x1d34043873d07b2) (w 0x4d403080dd0142 0x8402a881e82db 0xb5c0b9818f0616 0xabc04e8be10a2e))) (q (q (w 0x1d020d2c72b063e 0x1d2c0d286690a2e 0xdc40ab848304c2 0x11b423a8223094e) (w 0x4e41ec816d08a6 0x2843a680870e7a 0x55c06e848300c2 0x66c5884061826a)) (q (w 0x3760f48308810f 0x248a09ac5df09c5 0x1d1a089c9030226 0x15b4043406180c2) (w 0x4e606f8ac6810f 0x1820b6ca0b1365 0x7a624e81a58c6e 0x48c03a8607016d))))) (q (q (q (q (w 0x2ed205bc73d087a 0x1f2c5ca42238cca 0x88e33286530446 0x2ccc42285af15e1) (w 0x261c111800102fe 0xf662b88223862e 0xddc25384531385 0x1d32111c3d90446)) (q (w 0x1ff43a543d983d2 0x88a236cb270e7e 0x26cc5b1846d0506 0x177c1ec80750c0e) (w 0x1b72111c73d016e 0x164423382090c9e 0x88c1bb8571094e 0xf6439e80750c0e))) (q (q (w 0x119e1db8a948447 0x2bda236c0b70e4a 0x21141f98041020a 0x5fc5c584d70b5e) (w 0x129c2c6816d0652 0x88c18983810a82 0x181c1ec872508da 0x1d2439e80b700ea)) (q (w 0x16ac4f141058906 0x7a436984aa82db 0xc1c28b874a82ff 0x88e3a082af084e) (w 0x145c0b989ad0615 0x1cd2185c2af17c2 0x88c3a0830b0216 0x5fc3a689030b16)))) (q (q (q (w 0x2bd41f883f3057e 0x2aec55b83b70bfa 0x181c25484ab06e2 0x41439e81e900ea) (w 0x120c57f417f8906 0x18dc3a6417f82fe 0x1941f6854883d3 0x26cc194897d05ea)) (q (w 0x6e2111c385076e 0x192434980650412 0x19d4473815a8617 0xc2e332825b0616) (w 0x13b427484c90a71 0x6ec149853d02e6 0x82c03589510b26 0xb1c185431385de))) (q (q (w 0x243c11183f307e2 0x1d40918385094e 0x1cf40bf81e90c0e 0x186241849d00c2) (w 0x88c1f9810b0e49 0x1d430384a7121e 0xf64241873d070a 0x120c130406180c2)) (q (w 0x1d2c28b866882ff 0xf6439e872502fe 0x2dc08280610e82 0x2de1578b2880c3) (w 0x2082082c26700c1 0x24ec406417f8582 0x14bc18841e9906e 0x22e15784270116))))))) (q (q (q (q (q (q (w 0x2e7a111c395063d 0x5c15442c7821a 0x194a185c2fb05ea 0x189a1c0c0e701c2) (w 0x1a245698697003a 0xb0458081a100c6 0x1c921ecc043058a 0x10cc0d04105820a)) (q (w 0x20041a784f702da 0x10c1f980610356 0x1a321f6c10b07ee 0xb460d082d10d82) (w 0xf641f68a111206 0xfcc02185ab076e 0x6ac543866507ee 0x120c082810b00c2))) (q (q (w 0x16bc1f584f880c3 0xf66297826e820b 0x13921f5c911063d 0x2b7a1f6c3350662) (w 0x177c57e862301be 0x17cc39443f18b92 0x18dc0b287270e66 0x18dc050895902cb)) (q (w 0x86444e876a8867 0x28423885df12ea 0x10ce21985f10c6e 0x12d42d2857b0131) (w 0x86453985cb0bde 0xa0c40e82190522 0x11c4219828708e2 0x1ea204cc6370142)))) (q (q (q (w 0x228c3994433939a 0x11b639587270e6a 0x2b5423d8bf31195 0x59424dc10b08e2) (w 0x2ae20b2c6370142 0x18dc050847102d6 0x18d424d40998132 0x126e31a89588143)) (q (w 0x17c404c853702ca 0x50c5f64099834a 0x287c142816b10a6 0x27b42e585ff0b92) (w 0x26423885df0aaa 0x287c14181a50c6a 0x69404c85550c6a 0x50e162889a8133))) (q (q (w 0x214a0b2c0610e8d 0x247c3ad41a5885a 0x1e8c0308779058a 0x10b604c80610f42) (w 0x12d63b089210eb9 0x130c1b889cf0811 0x2b3c0b58409897a 0x12d4110856d08f6)) (q (w 0x1d7c3aa87610c72 0x17c404c85390bbe 0x1cca271c42d08e2 0x14de40287371242) (w 0x248423d84430979 0xdc43a683890442 0x11c4162853710ee 0x10b404c874b0e82))))) (q (q (q (q (w 0xebc542444389c6 0x11ec17a87bb0526 0x108c26084bb06e2 0x14de162847102de) (w 0x11ec56783530811 0x14dc39b82210ada 0x102623880610bbe 0x163418f853d17a1)) (q (w 0x108c260837114de 0x1cac2b6816f10ae 0x11c42ef84090efe 0xc5c3338a628813) (w 0x2b3c27f84c3033a 0x21dc1498323121e 0x2bd41628143159a 0x27343b245378ada))) (q (q (w 0x1d2c204874d0a6e 0x17c404c85390886 0x10b431c84e3085a 0x110e25a87548813) (w 0x110c345810b010d 0x206c2e587df08da 0x110e04c842d08e2 0x28c23d816b02a5)) (q (w 0xc7c41a88510442 0xa42051c4710eaa 0x248c102895d02e2 0xa4c12884ea88db) (w 0x50e14189710286 0x248c4b1817117c9 0x524051846d0286 0x157c2b0874d01ee)))) (q (q (q (w 0x14e42ef8443026a 0x14f42ff86010be2 0x172c3ef8283143e 0x10b420484711036) (w 0x4e406440a38132 0x1cd43be875f0f52 0x11c440d85cb0fbe 0x4e409a40c9885a)) (q (w 0x1d7c3be87350192 0x206c2e587df0146 0x102421684710506 0x2a02051c42d0c72) (w 0xe340dd40c981f2 0x154c34b81db0da2 0x248c2c883271702 0x201209cc56d15ea))) (q (q (w 0x5c456441438c72 0x18e420f8bce871b 0x10b605181650813 0x15b40898a590b21) (w 0x1d344c3873c8227 0xe344b244438132 0x181c3a684430272 0x1cf405182ef00c2)) (q (w 0x2640b2842d08e2 0xc1a09cc1650c72 0x44a1c6c3110096 0x92c12385b1035a) (w 0x4ec13a8a330ada 0x37c20f82af0bbe 0x18e43a6847114ce 0x6b625b831e8227)))))) (q (q (q (q (q (w 0x1cf40b281130271 0x2663a580a30132 0x1842f88a990305 0x26431b825f08e2) (w 0x50c0b240a382ca 0x10244fa41138146 0x44c39987370ada 0x12f2051c1650146)) (q (w 0xe5c101836b018a 0x25d40c181970af6 0x177c118810b04ba 0x89c23880610be2) (w 0x97c39f4113847e 0x28c04c81130273 0x1d02089c63702ca 0x23fa0a1c74d1242))) (q (q (w 0x1dec2b682c50216 0x280a0a1c1430f56 0x5ac49441838c52 0x80e2388639083e) (w 0x44c051814302ca 0x44e0e889228147 0x42608482cd07ed 0x50e2388215040d)) (q (w 0x85647f825b09fd 0x57604c806102b9 0x2620a1c6370285 0xb1439542cd84ce) (w 0x15b45e7841f042a 0x50c16687370c72 0x57604c80a302ba 0xb3650d85cf07b1)))) (q (q (q (w 0x42c3e1862b11fd 0x634166436b858a 0x22940d642cd97ea 0x5ac20f852f0c16) (w 0x50c238877f0c72 0x13d408281828287 0x50c2b682151002 0xdac085823104ba)) (q (w 0xb343b2410582ca 0x48c082836b04be 0x28c0ae816508e2 0x70418840998132) (w 0x26604c874a8147 0x14441b6836902a5 0x8dc12e8149032e 0x171c11785d10472))) (q (q (w 0x18403d8098820b 0x50e0bf83f680f7 0x57603d849b02c9 0x172c2b2833b07c9) (w 0x196440d862103da 0x11c42ef86390506 0x5740b2807b02ff 0x22541728afa8307)) (q (w 0x6b40f38850835b 0x25c4310800f06a6 0x206c2e086390506 0x14240cb8a86835b) (w 0xc642c781fb0c56 0x55c14881d9040a 0x14f40d6810b0f8e 0x1d3431089710b82))))) (q (q (q (q (w 0x18431c82831036 0x14ec0b284710132 0x3f407b80df0be2 0x1860ae818300f6) (w 0x18420f80a115b1 0x17fc54840a182ca 0x11c431c881b0982 0x37c3e38157083e)) (q (w 0x2b64050816502fe 0x594030841f00f6 0x2860e5828680c3 0x186030825f00f5) (w 0x11c414186390269 0x4d6030816500f6 0x157c2b0844d0399 0x18842e086010bfe))) (q (q (w 0x18e426482831036 0x11c409a80f701fa 0x264030816500f6 0x9ac03dc74f00c3) (w 0x1edc3d282208133 0x18cc31b87810f66 0x23941108760826b 0x2cc1f4875b0ebe)) (q (w 0x4d43ad87630eaa 0x2cc39b415d80c2 0x1ce439884830442 0x1d043a580610dde) (w 0x18409a809902ba 0x1d9437787528167 0x264059876d0e52 0x1eb449087b68133)))) (q (q (q (w 0x17d209ac6310167 0x137a0aec4210512 0x1843b181658842 0x18d4371417f8c6a) (w 0x2ca0bfc09902fe 0x11c42ef815d00c2 0x1840bf8535026a 0x18c40b240b38132)) (q (w 0x18405987b3026b 0x4d43c040b38132 0x2ce04c80610166 0x26405981350ee1) (w 0x98c03d409980c2 0x98c59340998132 0x1ec135809900f6 0x5f414d84da8133))) (q (q (w 0xefc20684008167 0x5762bb896c826b 0x3a0b2c5bd0801 0x1484283417f804e) (w 0x6b6073864a8307 0xc641ce8583160d 0x11a425c41c1838e 0x3241ee41e7891e)) (q (w 0xcac2a740c987be 0x39c5c689d28443 0x141a117c23101c2 0x19fa029c50900a6) (w 0x5ac25d42398762 0x1d0a131c46b04bf 0xa2603a828780c2 0x1592166c0750e89)))))))) (q (q (q (q (q (q (q (w 0x1aac17d42e58bba 0xa1c3a243538262 0xa1c2068742850f 0xa14310428784c6) (w 0x1c64034877487b3 0x102616a840087cb 0xc7a216c28b0c41 0x1022221c35b066a)) (q (w 0x251a204c491082a 0x12f2226c2bf0ad6 0x212c3aa446d8926 0xebc1e9449b9182) (w 0x105424880b8896b 0x10042e785108173 0x173c20044b78bda 0x15b4105859089b7))) (q (q (w 0x2f9c08c840289c7 0x11ac0b78639097e 0x11da288c41908e6 0x12ea288c5110922) (w 0x10640b785110926 0x124452045118c72 0x15064a6831e8a6f 0x592131c48d04c5)) (q (w 0x98c18f41658b6e 0x5122a4c4150c72 0x8b20a2c60104fe 0x2de20e4c1c90396) (w 0x147c077455384ee 0x147e22b831681df 0xf4c01b801712f5 0x1576096813307ae)))) (q (q (q (w 0x162e2e385d30801 0xa1a189c3890625 0x14542754287891e 0x1d403087868b7b) (w 0x2cc2d78b668b8f 0x13ac51e888c8167 0x9ea2f7c5270bb2 0xca4385427b8aaa)) (q (w 0x122e372848a8be7 0x2eaa305c34d102d 0xb2427f462781ca 0xed41e9419f833e) (w 0xe1c17d466781ca 0x1a2e23789268cff 0x2ca106c9930419 0x117432640b381d6))) (q (q (w 0x1a5e0b5892c8d1b 0x12ea355c3330975 0x1b4e24686d188d2 0x2c62371c53d10d1) (w 0x1002372c60d1636 0x20b2373c5eb082e 0x194237ec4190232 0x1602381c0e301d2)) (q (w 0x1c2e286850703fe 0xf72386c06d166d 0x117425347138bce 0x1c5e29088ac8e2b) (w 0x1c2a38ec53f0d5d 0x17a438b47298bd2 0x1d4e21283dc8e2f 0x29423afc47d094d))))) (q (q (q (q (w 0x123452847638922 0x1dae2d583f48ecb 0xf8a3b6caab109d 0x384324476f81f2) (w 0x148416b88be8ee3 0xf465d383d08efb 0x12b23c0c2c10d8d 0x5723d2c37b08be)) (q (w 0xabc540415d85c2 0x125c53e47b3947e 0x2c023e5c11d0f6f 0x71c2c047dd81c2) (w 0x11a42378be68fbf 0x10023f7c4bb097e 0x20162f6850706d2 0xda61b283690805))) (q (q (w 0x4c2047c06d011d 0x6b2408c05b007e 0x13c45641ad81c2 0x17b41708906809f) (w 0x12342348a309037 0x179c48a481f877e 0x1ab623786ac9043 0x2082411c05b1191)) (q (w 0x39c5c648218786 0x974406855301c2 0xc8c154482b8462 0x137e31c84de905b) (w 0x16f62ec84c90b79 0x1dba427c49717d9 0x3dc1f0476f8562 0x1f9a428c5e70786)))) (q (q (q (w 0x1df23f3c41b0a62 0x60c385831906be 0x2b8c49c83f68efb 0xe5c4d848538216) (w 0x26dc49843978976 0x21be00480fe90af 0x12ec260848d13fd 0xc94231860e910b)) (q (w 0x24bc35689b0912b 0x22762068885910a 0x22962ce82190b05 0x2e62460c06305f9) (w 0x176c3b348c98bb6 0x232e1058b3e8ecf 0x234631e85270be9 0x1632452c8a50b4d))) (q (q (w 0x8242c9458d870a 0x8644b58af891cf 0x101422585d48433 0x572069c0cf01a6) (w 0x155c32f415d8bda 0x18c02d864a880b 0xc142f182ba8897 0xaee1ef83e10662)) (q (w 0xc1612e86890341 0x10022eac095029d 0x1a262f58411077e 0x86247cc6a51351) (w 0xafc27c42198c6e 0x13e61d785af0802 0x132428b81ff0a19 0x15fc2c085ed05b6)))))) (q (q (q (q (q (w 0x231e14a88c68aff 0xbd20aec51302b9 0x12141b9862d069e 0x1de03b88da8c5b) (w 0xbd417e803b05a5 0x12141b984a691b7 0x2b6056860e91ff 0x242483c5f90f9e)) (q (w 0xb9c51d41ef83de 0x294c4238a4285cf 0x2446237831e908f 0x1ab226ec1d709b9) (w 0x3443749158c82 0xf74018845090df 0x246e2dc84508063 0x1a823a9c5db0ea5))) (q (q (w 0xefc2088a2f108e 0x132428c80b09247 0xb419e82b88163 0xcf60738770805b) (w 0x233c07380151019 0x126e24d812e8ee3 0x111a467c901063d 0xf2430144478792)) (q (w 0x15662f285588c07 0x3c0c88841001d 0x21b61e2886c9203 0x188a493c0590e89) (w 0x146439e462388ea 0x1cb403a872e8a33 0x24c616687429253 0x2c3a49cc9270e85)))) (q (q (q (w 0x1e6a4a3c5e5031e 0xf8a4a6c78f00ea 0x19524a8c3c110de 0xe7418846558536) (w 0x14de0b8853692b3 0x72411681f914ed 0x7e62b183d88393 0x155432f8acb04f5)) (q (w 0x6860d0825c845b 0x1944434829903b9 0xedc48c86990be6 0x2e8431586650f76) (w 0xc9c55041dd858a 0x2f0214cc5f310d2 0x177443043d98bae 0x5a60b48bde8ac7))) (q (q (w 0x60a178c5e305e1 0xf143b241838bd2 0x17ce2ec88d0878b 0x188a3b2c40d103d) (w 0x18dc55646238bbe 0x93e2ec824e8f77 0x2012077c5c101dd 0x10c168480585c2)) (q (w 0xf4614d83d085a3 0x32240fc5e51319 0x48c24d40c98bc6 0x6962f181a48937) (w 0x4123bec5e90ef9 0x6ac1894105863a 0x218615684048627 0x168428481f700a5))))) (q (q (q (q (w 0x168636f85b483ef 0x9dc41d81db10b5 0x1b742fc88948dbf 0x117430946dd8d22) (w 0x1e5403a8788912b 0x132428b87f491a3 0x25bc49e47f58bda 0x257e2ee86370aaa)) (q (w 0x7da4b2c635143d 0x141c0c8818b05fe 0x197c50084c90bda 0x29520fbc5e50a26) (w 0x182c1f942ff8a4e 0x24b24b6c10b144a 0x1e2a355c4930d56 0x1fe2496c07500c2))) (q (q (w 0xbe21a4c34b0692 0x1b421a5c2fb105a 0xccc25f448f891e 0xce445f46d18976) (w 0x11a450d482d860e 0x564391496f8782 0x25d627b880092e7 0xec43e68a8f1625)) (q (w 0x120c54949878462 0x2a44013498d8216 0xecc1da86709327 0x215a4cec3d707a6) (w 0x19743a149a38926 0xecc40b49a98e82 0x7cc1a18568935b 0x15345a9883a83e7)))) (q (q (q (w 0x15362908a168687 0x2e122b4c45310d1 0x22a417e49b38a96 0x176417f48a9852e) (w 0xefc423828c85ff 0x2a04012826e936f 0x153c5ab49c38b9e 0x7d237dc6fb062e)) (q (w 0x114c37141f5805a 0x129c193860e939f 0x18dc03749d988be 0x8ac1d2895480df) (w 0xdec14a8b8a8457 0x239e2a388e692ab 0x11fc19249ed902e 0x15d6083857493eb))) (q (q (w 0x65c25b4a01933a 0x280e3158ae2896f 0xc321b3c36716c9 0x110e29787f30886) (w 0xa0c23880a100dd 0x2861d084d280df 0x1d42141c329115d 0x280c588432980c2)) (q (w 0xf143b1831e89a7 0x132428985588ec7 0x1b4e20686d28ab3 0x20c23f9c579126d) (w 0x284440b48318c6a 0x87e10f8902915f 0x3a49bc11b05cd 0x13dc43f4a17945a))))))) (q (q (q (q (q (q (w 0xb6c2dd88ac9437 0x9a42908889157a 0x28c62f5842b0c7e 0x28e62ec852d0be9) (w 0x77c0db8067137d 0x28ee5ad870910ca 0x13ba51ec45d07a5 0x1e5c0cd89d393a6)) (q (w 0x17642fc888b0992 0x154c0b98b0302f6 0x1d6422e8531116e 0x2906281823104d2) (w 0x1d43dd8b03116d 0x290416687509487 0x19a40cd878a9483 0x294e241810b150e))) (q (q (w 0x17ba520ca410e85 0xabc51f826f005e 0x10ca52ac4250a62 0x170c2e28a550ece) (w 0x10ce11f863d1192 0x1d9c3a589cd1141 0x22843a68a410c7a 0x1c2252cc2690e7a)) (q (w 0x2196432820510e2 0x29643ca87590f2e 0x23242e185c514aa 0x18f411f8a410ece) (w 0x2906450874d04d2 0x28ee0cd817d1475 0x106c2f98a598e92 0x2ac43d44a638bd6)))) (q (q (q (w 0x17cc0f58a630f16 0x106c2fa85bb0752 0x9a42f585310c7a 0x22841348a410e7a) (w 0x1822520c7410e9a 0xea43c24a63930a 0x299e2dd85db0f16 0x291c2fa85eb0f2d)) (q (w 0x219439a4a6794ce 0x9a4393863d0ece 0x3b433585ee90cb 0x154c27782c70022) (w 0x1d4424183b107e6 0x170c2f58b1d0e5e 0x8c4393823f0be6 0x1f343138aa48bdf))) (q (q (w 0x2b742a7466b8762 0x154c33586f70c1e 0x117411885f90906 0x106c39789290ea2) (w 0x1ccc39383cb0bde 0x290439582691142 0x29522a7c74d04d6 0x1cb42f985c30b8a)) (q (w 0x17c4399854f0fb6 0x1cac13488a1047e 0x153e3a6826b1482 0x17be39588650e59) (w 0x1d4426285f91499 0x1cbc49487350762 0x17ce1e585eb0bd2 0x285456d80ed0d29))))) (q (q (q (q (w 0x2224592466b8336 0x1f343358735113e 0x16ec39583b10906 0x17d42eb873b0aa6) (w 0x1cd234ac7270462 0x1a5439783a90ffa 0x17d42dd87270e56 0x9a4298863d0be6)) (q (w 0x2aba2f9c5ef0e56 0x1b0c335889f152e 0x8c44c385530f9a 0x1d44241845d0762) (w 0x17cc20d872f1252 0x1c9c2a785ef0796 0x9ac520872b04d2 0xc7a2a7c74d1142))) (q (q (w 0xe84260844513ae 0x17be362842b0c7a 0x17bc23787bf0e85 0x1304362847b0216) (w 0x1d14215863d0742 0x229419f89ee8bdf 0xbfc51881eb105a 0x130422285ef0172)) (q (w 0x18f421583a10d8a 0x153c39287470a62 0x2e63a0826b0e9a 0x153e3f3828b1485) (w 0x1da40858ac50f15 0x8fc3ab87850462 0x28d421987948bdf 0x1cf431e87e70ece)))) (q (q (q (w 0xa2c2e0861d0a7a 0x18f42a785ef1192 0x1eea219c5d70fce 0x1d5a219c4330516) (w 0x153e3ad875905e6 0x18f4464850314a5 0x9cc3c345038a62 0x213446481570a06)) (q (w 0x1d442a787450c7a 0x232442685f50836 0x9ce2ec85310c7a 0x1f12281c5eb0e89) (w 0x17ce3a1810b02ae 0x170c2e28a550a06 0x2e2139c23f04e6 0x9ca281c7450be6))) (q (q (w 0x9ac05c87410866 0x1ea40758b128173 0xea41f48a5914ce 0x18f42f585f50b76) (w 0x140c118841b0a62 0x9ce39e80b90e82 0x1d2439e8a3b0e95 0x2e4139863d0ece)) (q (w 0x9ac39282690e82 0x6da05cc74d1142 0x41c40c880d024e 0x9ce0cd897f0206) (w 0x1b7c219c9d9102d 0x1dc44c245038bf2 0x19ae0be882a8a63 0x114c306850507bd)))))) (q (q (q (q (q (w 0x7c26a86f88a0b 0x1a56406864d07ae 0x1b0e118885d04b9 0x2d12362c2d9060d) (w 0x22f43a142338466 0xa0c1d9803c8def 0x77c0be83d307ae 0x17e43268613111e)) (q (w 0x20ec0ed824a8df3 0x8c007472784ee 0x1f1649687968f7f 0x2d7a3e6c32b13e1) (w 0x18f42c047db88be 0x139c15a85668fcf 0x145426485d90b7a 0x8b44fb482b8326))) (q (q (w 0x93a058c0b101de 0x169c2c040ef845a 0xae418c83310fce 0x78c4668033038e) (w 0x3ba0f1c5d9111a 0x180c18f40ef8bb2 0xadc19f8a04849f 0x14542648bd910b2)) (q (w 0xcc62b388cc8573 0xcfe318841704c5 0x14122b3c81b063d 0x5f448686af01be) (w 0x47e08f82e68a0b 0x1d22173ca0b089d 0x1d0a301c7410166 0xac39f46318822)))) (q (q (q (w 0x1abe2e787f68057 0x1cf23fbc6030e49 0x2cc39e482d8c06 0xc3c2cb899690b3) (w 0x241438b81ff0092 0xc645a8430f8992 0x132448b8581115a 0x1c5e23e8bf08b2f)) (q (w 0xf7242ec63d149d 0x21962ed83bf0822 0x129a429c5e910a5 0x29244d8488f88ae) (w 0x22964768816913f 0x115c22f8aa30ae2 0x120c2fc8385094e 0x24365228748917b))) (q (q (w 0x17a40298917061d 0x14e52285150992 0xc3e2388b090981 0x25e2496c2771719) (w 0x126434449798232 0x15f42cb498785c2 0x20aa2cbc5150bd2 0x14144bb482b838e)) (q (w 0x58403b45058a7e 0x23c647885bc80ef 0xea24a1c94312ad 0x1f7a357c41b0d5e) (w 0x1f7e2ec88cd10be 0x1d563aa829b0ead 0x40408586af0f25 0x82c0dd485f941a))))) (q (q (q (q (w 0x2d40f2809092af 0x283c3a340918176 0x7960278402816b 0x13e170804f06d1) (w 0x23c20f2c4db03c9 0x225a1b4c5150992 0x11f444744db88c2 0x223e20d874488fb)) (q (w 0x23c621284110eed 0xa944ef867316fd 0x26c624284a6932f 0x23c43ba841b0f09) (w 0x275e20d874091e3 0x1d124efc00b0479 0x48c4eb89f18ed2 0x275e450823f141a))) (q (q (w 0x8c445d82691605 0x48c450823f0ed2 0x8fc4f84a35941a 0x27c650681231142) (w 0x145426487e31409 0x158445989048fc7 0x20bc3f18b4907f6 0x275c17785d70636)) (q (w 0x145426489f10822 0x8f400580db0ba6 0x186a06dc8a1047e 0x36c18f855f0c66) (w 0x1f7a06dc5d70b9a 0x21b418f855f04d2 0x228411f85e901b6 0x145426485d7141e)))) (q (q (q (w 0x277c51340db93e2 0x23342af86191692 0x160438581c707f2 0x175c450823f0bd2) (w 0x27c420889d705de 0x36c13485150992 0x2c407740db941e 0x275c17785d70c5e)) (q (w 0x1d1a058c9f10822 0x27c420b80b101b6 0x105c2c080b481b7 0x27c405880db0396) (w 0x141c1348596816b 0x283409184170862 0xbbc28a84c90bd2 0x8fc4f8841113ae))) (q (q (w 0x2c605880b51142 0x1d2205ac63113e1 0x2d44eb88590162 0x2c613488a1141a) (w 0x20ca05ac0b30eb5 0x8c407582491276 0x2cc3b040db8eba 0xf844c388d481df)) (q (w 0xefc39e8b1301be 0x175c118874504d2 0x48c450823f0ed2 0x72e3a180b1141a) (w 0x8f605886331219 0x8f21fcc6331489 0x2c41fc41cb8396 0xfe651a81ca847b))))))))) (q (q (q (q (q (q (q (q (w 0xfee104817516b1 0x1c344c286a904f9 0x1894544829d07f6 0x22843a0826901b6) (w 0x8f450681cb0c0e 0x175c3198a4681b7 0x9a4077427d8162 0x9f406d877f0f56)) (q (w 0x2c41ec8a0d1142 0x1de206dc23d0396 0x126a05ac79f016a 0x124429b84030202) (w 0x98c075831f05c2 0x8f60b586aa81df 0x29141fc80b501de 0x283445082690c66))) (q (q (w 0x9f406d81cb0162 0xcd447a81928163 0xcc446682ad06d2 0x8fc1348053038e) (w 0x176429080b11142 0x8ec12740538992 0x176442e8052816b 0x2174290872880a7)) (q (w 0x33c068814c81b7 0x297c222815281a3 0x245c10080d107c2 0x36c147874703fa) (w 0x148402982bd10ba 0xc7c1e4800b148e 0xf8c12684468017 0x3461e485e90ea6)))) (q (q (q (w 0x20fc0a980d91079 0x7f43f38201028e 0x36605883c90bd2 0x1e1c3c9885f0439) (w 0x1df41d482bf01b2 0x34442e8269051e 0x14c18f80b50016 0x2e52385210bd2)) (q (w 0x9dc1d884db12d9 0x80441f40b592ee 0x4843a381fd0fce 0xa3c38583a905be) (w 0x2834091885d04d2 0x2c52385210bd2 0xd7c4a188ac8017 0x2c16b818304d2))) (q (q (w 0x22b2005c5210bd2 0x7fc3f382691112 0x60c29085e90a1a 0x176c0c188bf06be) (w 0x34629080530016 0x3663c982a10f0d 0x5f451285af09b1 0x9a42a740db8a7e)) (q (w 0x1e2405c80db01df 0x1d4406c82ef05e6 0x14c15f82db0162 0x193206dca0d1142) (w 0x3ac22e80b90a7e 0x36c090c7850f2a 0xafc16d875101b2 0x228400585db01a2))))) (q (q (q (q (w 0x14c17780b1141a 0x228409087928017 0x3460588751141a 0x1e1c05a8487178d) (w 0x2e42fc86690f3e 0x14841778a0d1142 0x2d40778a0c816b 0x14c06880b10ea2)) (q (w 0xd744dd40b585de 0x2d416d8401117e 0x173c02985210bd2 0x14143a4400b8016) (w 0x9a4068c8a10e7a 0xbbc029800b0172 0x36605887508017 0x2e058800b0ea1))) (q (q (w 0xaac43283330a99 0x14c06880b481b7 0x36417780b904d2 0xdc447484a680a7) (w 0x11ec08e800f004e 0x292c0f280db008e 0x17a402982db0d5e 0x9a406c800b0a42)) (q (w 0x17cc3a2400b8e8e 0x1d64075871c804f 0xa42029c7850f2a 0x1894509827503f6) (w 0x14c3a1810b0762 0x1d4450688a1004e 0x1d9c5228a310162 0xb5c17780b90b0a)))) (q (q (q (w 0x17a41348889115a 0x2c31f8a470b76 0x22dc506400b8a42 0x972013c8a102fa) (w 0x39c029c245125a 0x1d4411883b9142a 0x42c450817d0162 0xbbc005802711e2)) (q (w 0x2a743c340b5941a 0x23c4085842b084a 0x2834177800b004e 0x39c5894027816a) (w 0xfcc1a682d0816b 0x42c17784f107ea 0x1d62068c027141a 0x36e005841b04d2))) (q (q (w 0x36c08580d104b9 0x9c50688a10462 0x36e01380da81a3 0x36c1d882690ead) (w 0x2c212802701a2 0x346447800a804f 0x1e7c2de8293100d 0x3ac45b82f302e6)) (q (w 0x2c2158a0d1142 0x10943a180d1004e 0x8c4029400b8016 0x206c4e08922804f) (w 0x21743a64053877e 0x1f9a068c5db0822 0x291415c804f1056 0x17a42648515141e)))))) (q (q (q (q (q (w 0x217405888a1047e 0x13e2ed841104d2 0xefc485811f001d 0x26a443d873c81b7) (w 0x36c1e582bf07fe 0x28342f489b7051a 0x104413483bf0016 0x36e02780d10bb6)) (q (w 0x28bc22988550e91 0xefc02780d101b6 0x1cf2027c0d90822 0x48c13487430fee) (w 0x2834005804f1142 0x8fc0f184e681a3 0x13242ec800b1142 0x117450786e30a2a))) (q (q (w 0x34402780d904d2 0x1d02027c04f0e86 0x2c41640d18016 0x36613488a1141a) (w 0x1d1c20b863f1489 0x124c02940d981b2 0x3643a384170e86 0x366312874280a7)) (q (w 0x13e3a2804f00a5 0x4b402d833d0609 0x14e08582310262 0x17a406dc63f0fd1) (w 0x8bc56340ef8a2a 0x1a44358411f89de 0x8c42a9811e8243 0x22840278a0d023f)))) (q (q (q (w 0x13c28a86688307 0x8e20e3c749141a 0x1d6a0e5c10b01d6 0x72c134875701de) (w 0x1d24506804f1142 0x2282077c183038e 0x1d5a0c1c04f117a 0x28342f4881501b6)) (q (w 0x9a4077804f1142 0x1d6c4728852838f 0xfa45068269038e 0x1d5426b41c7809e) (w 0x17a40c1875b01b6 0x130c077853f0016 0x1cf206dc269038e 0x36e06d81838a46))) (q (q (w 0x2d458980e11719 0x3bc06d88810aa6 0x3444508a0d0462 0x128a068c0b10ea2) (w 0x14543bf87ab016a 0x8c427886690a36 0x120c068810b0016 0x2d650688a1009e)) (q (w 0x19a206dc0d10e99 0x13c50680b50306 0xba453685bc816b 0x15dc01681f3012a) (w 0x16942d380bd0176 0x1d5c1f28229074e 0xfa400580b1141a 0x17a431d87e9009e))))) (q (q (q (q (w 0x4b40ab823900aa 0x13c0858ac7025e 0x228411f86f7141a 0x17a431d87e9141a) (w 0x20dc11784ee8017 0x1d1a016c2310aa6 0x2e06d80b50016 0x344005851b0e99)) (q (w 0x1e52005c0d10172 0x2c3a5404f8926 0x2d60b9888a8163 0xe7415680a307dd) (w 0x16b400487b28147 0x10bc00587c104ca 0x2ee53582af0a5a 0x187a05ec5eb1211))) (q (q (w 0xf72068c62105ca 0x1fbc34440db97da 0xd4417640ef882e 0xddc24084a68307) (w 0x18c073812e838f 0x78e16a89788397 0x1b720f2c3491361 0x2bd43fc8b970912)) (q (w 0xb5453c41f38bf2 0x7f62ef870483f7 0x32621382af0191 0x134a0ffc39f1061) (w 0xdf417e421d8336 0x3ec39f42298506 0x8e6129873e81f7 0x1cfa07fc23f01fd)))) (q (q (q (w 0x3f439f40f781ee 0x916128873e81fb 0x1cfa126c5e10e7d 0x179439f424f8bce) (w 0x8de11b873e84a3 0x1cfa129c2810e7d 0x63c39f418b8316 0x6460c8873e831f)) (q (w 0x64a132c23f04d9 0x21d439f4193847e 0x9f63e8873e84db 0x1cfa140c6590e7d) (w 0x50439f428d906a 0xa3e534873e8283 0x1cfa150c81d0e7d 0x1bac39f42b99372))) (q (q (w 0x78611f81e0857b 0x1cfa168ca9b0e7d 0x8fc0d242d7903e 0x416082873e834b) (w 0x250216fc23f164d 0x214439f42e5847e 0xbce389873e85d3 0x1cfa182c23f1171)) (q (w 0x240439f43319042 0xd7611f895086a3 0x1cfa1b4c23f10dd 0x7dc39f4377928e) (w 0xe7e11f89c283ef 0x1cfa1d3c23f0f65 0x156439f406f80de 0x32611f80c88753))))))) (q (q (q (q (q (q (w 0x541ea85b31175 0x2c3c54017802e 0x41c5e6423f8f1e 0xf264d787968763) (w 0x14fc58d8b571149 0x1b941eb43d98bf2 0xd245dd82fa87cb 0xfee4c2812e87f3)) (q (w 0x1e003866d0221 0x16ec0cb844d09d1 0x5cc29e859105f6 0xe2418981b90526) (w 0x1ac49a8957128a 0xbbc2c285f10416 0x8c44e941118356 0x100631f884c87ff))) (q (q (w 0x2d645b845d0169 0xffa215c0e7177d 0x190a1ffc17b02ea 0x20ec58d858f171e) (w 0x10be2fc8b970ff2 0x10a631c894b0851 0x10c611f80750f2d 0x10341df85e301b5)) (q (w 0xd442e78a3e81b7 0xc1c188804b051a 0x2e4c328404b8662 0xc142764351971a) (w 0xf741ef85cf01f2 0x3e607c88e2860b 0x111e20a89c71211 0x17041f08a650061)))) (q (q (q (w 0x105424684470b6e 0x29940074447877e 0x16dc1f080cf089b 0xe4420482d5165a) (w 0xb561df8415032a 0xe6e1cd816b16d9 0xe6c16a8447063d 0x28b448d831e85ab)) (q (w 0x102447582e50296 0x52e1cd83bf082a 0xb940ca8031063d 0x10542db85c1145a) (w 0x332018c39b077e 0x75c31586c309f2 0x11ec1188837101a 0xc7c2dc8451027e))) (q (q (w 0x4041728011145a 0x1054018840911d6 0x37c1cd82d5077e 0x29941468a6508f6) (w 0x10540ca8540819b 0xc453e413f85ba 0x33c0ca831f091a 0xe6c20a800d05d2)) (q (w 0x10542db8a16801b 0x360068a65077e 0x1d32018ca650519 0x52c25c83a1043e) (w 0x3409a82bf0062 0xb5420a80cd0926 0x3c08d813e801b 0x341cd8b2b01ea))))) (q (q (q (q (w 0x1d8c37683de801b 0xefc00683e10b6e 0x1142018c4150736 0xc7c2468a7d01ae) (w 0x16dc2dc84090062 0x10541cd800d07c2 0x4740ca400d877e 0x342378469063e)) (q (w 0xc2436687be8063 0xac422640cd87b6 0x12440b280cd07c6 0x105418f8a9113de) (w 0x342378469077e 0x190434b400d8062 0xfda018c4150742 0x42c3158a8717de))) (q (q (w 0x33e55181f2819b 0x8e206bcbc50f09 0x257c19c85cd1682 0x18dc409893d0f76) (w 0x2ba209fc2511466 0x344b28b4f14b6 0x192c57f86c88297 0x1d420b2c0e7024a)) (q (w 0x15fc359419580ea 0xf5c141869483e7 0x1a5210fc5f908ba 0x1d3a158c64d0cde) (w 0x5f41e842d59272 0x7560ba81d485d3 0xab42ab852909c9 0xbc0f681928673)))) (q (q (q (w 0x1714347888d13ca 0x62c274439b8b86 0x3843e643db8a5e 0x22ec26c880d0102) (w 0x1d12040c231098a 0x247c39e43e380c2 0xafc294874d0e96 0xabc18483110a2e)) (q (w 0x22c53587c1084e 0x111e19984788117 0x111a226c52d0e9d 0x11461e0808b1522) (w 0x92c0ba817b0de1 0x18343af832482f7 0x1c4419082228497 0x164c23e820b102e))) (q (q (w 0x9dc3a287bd0496 0x1d341b883af02f6 0x1d443a3874b0e7a 0x37c2948517006a) (w 0x2cac05b80c9001e 0x22c54883bf08a2 0x110a01aca6b0782 0x173c21382af0bc6)) (q (w 0x22c53587c10782 0xc342b18be6816f 0xc1431140c98b9e 0x178c18f88d5066a) (w 0x1c6a0bdc3c10b96 0x1f143ac879909c6 0xefc3a7822380c2 0x14a428b817b072a)))))) (q (q (q (q (q (w 0xabc01a80c90a5a 0x22c1b887c1084e 0xd605b8a6b0782 0x1d3c3a28061088d) (w 0xd414780fb0176 0xefc0458a91016e 0x88c1bc40358782 0x22e1b88333075a)) (q (w 0xe2c105824b0b25 0x1cf43a68711038e 0x1d143a3875111c2 0x22c18482d911aa) (w 0x2a4406e408b88a6 0xbc4157896f08de 0x1dbc535800f00fa 0x2de2f18427006a))) (q (q (w 0xa205dc3950c2d 0x1752014c309009a 0x111c2228449022e 0x2ec46a81610052) (w 0x1f406f84270116 0x22e28b8a608053 0xc2446a8445088d 0x46c16e81fb0806)) (q (w 0x99c014807d084e 0x1f40458a3f04da 0x1dbc535800f016e 0xd417885e3084e) (w 0x4dc0a74029855e 0x13418f84450892 0x3c51f835b00a2 0x178c213876f14d6)))) (q (q (q (w 0x13601a82f10666 0x1f4026844d0619 0x1dbc535800f0052 0xabc01a85e3084e) (w 0x1342268310809b 0x29ac007807d0052 0x109c2f1876f055e 0x279c1884029806a)) (q (w 0x12b40ab8182809b 0x112416e80518e8e 0xc7c045830d088a 0xccc1b8845300fa) (w 0x1341c983a105e2 0x29ac2f1876f0a52 0xabc21380350052 0x109c01a876f001e))) (q (q (w 0x1c42014c5e314d6 0xe943a38725166a 0xabc18383710742 0xd622985290052) (w 0x28fc026c0df1019 0x21840b984790782 0x1841bc82ed17c2 0x127401a85e307d2)) (q (w 0x13a40b9880c80fb 0x37c22988690a7a 0x23543a88529153e 0xfaa045c2af14ea) (w 0x2de53a82af14ba 0x1f603e808b0e89 0x19042d2408b8e8e 0x64c18f81bf06ca))))) (q (q (q (q (w 0x1a3c272802503da 0x14a415785e30b86 0x1bd4237896f0742 0x28632080a08177) (w 0x5c451f80230119 0x278405084bf073e 0xe842948029055e 0x233a046c6410dea)) (q (w 0x11bc05d808d0992 0x22e01a808b12de 0x22c046c00d0e8d 0x7ac3a7407d80fa) (w 0xbc18884e90b32 0x2a7c29482af0046 0x8c423874e8047 0x28c0c94023953e))) (q (q (w 0x941f785290382 0x11e422383ef0622 0xb6c05b8023088a 0xd429482af001a) (w 0x1f43a7402380fa 0x18ec1cd88c8804b 0xbe29482af04d2 0xde42aa862f0b39)) (q (w 0xbb41818365005e 0x8c012800b0b5a 0x8e29482af006a 0x1fc19c86f508f1) (w 0x28fc46c83a70b9e 0x8c004836906ba 0x14a401482af0bc6 0xf0c5ec80fe8013)))) (q (q (q (w 0x241ee83df0b9e 0x14a401482af0bc6 0xc7c1c986c48013 0x24198800e8047) (w 0xe741c64025855e 0x173c13e40238046 0x8c012402f85a2 0x14a4004802f055e)) (q (w 0xc741b880508047 0xe34224845312de 0x3c2e18a510992 0x11141988529005e) (w 0xf04157800905e6 0x55c0a740258046 0x37c01487250266 0x28fc17984450892))) (q (q (w 0x11402380550782 0x8c0078025061a 0x241988529005e 0x9141374025855e) (w 0x8c1e08a3f004a 0x1c6a004c5290012 0x1cba011c159155e 0x1c92011c023155e)) (q (w 0x8c25640258052 0x92011c40f0052 0xbe1d28025865e 0x239454584830e35) (w 0xf0455480df0956 0x8c017880308a6 0x242078371074a 0xe4c1ce831f0052)))))))) (q (q (q (q (q (q (q (w 0x16540de850a8047 0xabc2f18be10cbe 0x8c00483010a52 0x114c0268aa8805f) (w 0x8c0c5817310d2 0x1c9c3ed40358a7a 0x2bf40ac80df0e3e 0x120c55184530956)) (q (w 0x13943928745155e 0x14a401485e3006a 0xabc1d28371081e 0x8c0c58009005e) (w 0x200c3e38744805f 0xa4554802501be 0x13a429e8569081e 0xe941b88529005e))) (q (q (w 0x1cea012c009055e 0x56438d402f92e6 0xbe01780610e5e 0xf6c272817307e1) (w 0xabc2f185551762 0x120c3ce40358a52 0x12b42558453006a 0x94017802306e2)) (q (w 0xa4004840f074a 0xe741c988430e8e 0x1d1a011c009083e 0x2122012c009083e) (w 0x21fc4008bbb09ee 0x21a422f845715c6 0x1d12017c10b0906 0x1c9201ac009081e)))) (q (q (q (w 0x14f42c28029005e 0x1ed2017c025006a 0x2b8c43f880109ee 0xbc39d810b0cd2) (w 0xa42aa80350906 0x1472017c0250a52 0x42c571887f12ea 0x11607380358906)) (q (w 0x6ac3a280610e76 0x39c01a83c8808f 0x2dac219404d8462 0x1cbc39a8483076e) (w 0x1b7c2da80c7009a 0x8c440680470bf2 0x103c01481ab07b6 0x130c32f80250012))) (q (q (w 0x13a40b985e309ca 0x11e29482af005e 0x66c0db877309f9 0x872026c7590f2e) (w 0x6641d140518216 0x276443f87171002 0x1443da85f9150e 0xbbc39e810b0906)) (q (w 0x11c026872500c2 0x197c27484c302e6 0xabc2f1802f09ca 0x2420785290052) (w 0x10943a780250046 0x3dc00740098012 0x2002011ca9f057a 0x119c42440258906))))) (q (q (q (q (w 0x11e01d8652805f 0x1364ea847b06a5 0xbaa03ec3850e29 0x17ac20b80bd078a) (w 0xa541bd82f480ff 0x139446e84e68117 0x2c18e807e8143 0xec0768b5480ff)) (q (w 0xf5c4be88db076a 0xe1414a88c70116 0x28e313899c8117 0x2de1eb83230ab9) (w 0x1b2205dc8b10471 0x77c26e40bd8c5a 0xbf41a38890818f 0x26741a2831e8193))) (q (q (w 0x376229847308d6 0x3b631c84150479 0x3b42a483910d2d 0x80c49884150c72) (w 0x11c40b58ab281db 0x1ec3a240fb8c72 0x3ec2068421022f 0x46e288893881f7)) (q (w 0x13fa099c72501f6 0x25740dc413784f2 0x2c39a819b05fe 0x18e420b85371096) (w 0x218c399414f81da 0x2c39a87e5029e 0x1cac494872d0e72 0x4ce09980fb01da)))) (q (q (q (w 0x4cc0a7c5111261 0x1bbc3ba413381f6 0x1d1413480750e7a 0x4cc07d80ed129a) (w 0x66c4b088fc82c3 0x114c25a86e682f7 0x5ac34b8a2b06b6 0x60e07584170922)) (q (w 0x5ee20b853702f6 0x6e20dec3ff116d 0x212c0cd817b12c6 0xbfc13485370e7a) (w 0x3ec0768639082e 0x5843a781330246 0x1e240c187ac82c3 0x3ec31c816111a2))) (q (q (w 0x60c3cb41618266 0x1d409986390016 0x3ec0b0823f0e9e 0x54c08e814882c3) (w 0x9fc4b580a5146e 0x124418e86390522 0x526134873c814b 0x4041b041538166)) (q (w 0x1cf42f7897f082e 0x8fc0b582690246 0x5843a7874102a6 0x4cc07d80ed0c72) (w 0x3ee07d874282a7 0x29206ec0eb01b9 0x187c13286010426 0x91c13a857501ba)))))) (q (q (q (q (q (w 0x17c409182310c72 0x3ec0758153124e 0x2960b585dd0266 0x1afc06ec1d90c41) (w 0x91c13a8a0108a6 0x3ac18c82310c72 0x4cc052816b0922 0x54c07d8927068a)) (q (w 0x692052c0ed0e82 0x17242e585ff17da 0x2642aa8a83040e 0x3b43a28477178a) (w 0x45c4a640fb814a 0xc7a07dc0fb04d2 0x10b42604133814a 0x27fc09984730ab6))) (q (q (w 0x3ec3a78417067e 0x1adc39640fb8c72 0x9d441b8133962a 0x18e4239855b0c42) (w 0x586143831e82a7 0x188425e859b0521 0x9d40b5849313f2 0x1c9405286390c4a)) (q (w 0x18e40a98161124e 0x3ec08d80fb014a 0x1b4c48a831e8237 0x52c1458639081a) (w 0x3ec08d80610e8a 0x9d441b40fb814a 0x98c06f831f0676 0x2ba41df840d12d2)))) (q (q (q (w 0x1843a280a50c72 0x84c3f082908237 0x4ec210879b0132 0x187c19d855f0c02) (w 0x177c076849d143e 0x4ee31c84710236 0x45c2108867061d 0x29407686390516)) (q (w 0x45e09d831b01f6 0x123a08dc11b0e9d 0x187c08d84210516 0x18e408b831f0bfe) (w 0x45e2ef8471014a 0x1034131886709bd 0x2940768639022e 0xcfc11e831e822f))) (q (q (w 0x2943a78639082e 0x15840b581d88237 0x11ac2ff862101a2 0x3ec0528639063e) (w 0x346392862504ea 0xcd4027816b0979 0x34423986210abe 0x189413a83e90c72)) (q (w 0x6c4310404f8e4a 0x11ac06e40d188e6 0x5ac24980d1063e 0x9d402784cd0c72) (w 0x1c9407d80a50c4a 0x34413a80d8809f 0x13c0b0816b0926 0x29431c811b0e4a))))) (q (q (q (q (w 0x35c166804f822e 0x10a2027c117009e 0x177c211861f0bfe 0x11dc06b816f0c72) (w 0x2940278511059a 0x3660a7804e81af 0x260c4b480f5012d 0x29bc1d581ef1086)) (q (w 0x108c18784c101f2 0x35c13f896b01b2 0x3ec027816f08ee 0x13e0768639014a) (w 0xd7c5d44097887a 0x125448984bd0f8a 0x14ec18f879b0f32 0x15840fc80990f2a))) (q (q (w 0x287c29e897101da 0x103409c873d0b82 0x28cc0b584290842 0x13c23882a10bfe) (w 0x251438d40a58c72 0x157c04c87770f32 0x8140e48495063e 0x10340528291042e)) (q (w 0x14f412680ed0852 0xa842ff8a33143e 0x5ac09c863908e2 0x18e40b5806f009e) (w 0x13c09c406f809e 0x1be03787428133 0x13c519816b0851 0xc7a052c63904c6)))) (q (q (q (w 0x18e4131816b125e 0x1d2206bc0a508e6 0x1d0411c89cb0322 0x1cca06cc12f01be) (w 0xbf418980dd8536 0x1cac39b870f01eb 0x474007884b01b2 0x1cf42c584030202)) (q (w 0xb8c09c837106b6 0x22841268a330d2e 0x3b404b806f009e 0x35c18f85370922) (w 0x18e4052847304c6 0x1c3c4b380f4814b 0x212c126872b0e6e 0x8404f81cc81af))) (q (q (w 0x7d41bb40218632 0x18044c18021031e 0x934519861d0b92 0x27e44387488043) (w 0x3661eb8a0101b9 0xf4206ec3510d31 0x154406e874902f2 0x1d0404f83b501b2)) (q (w 0x28cc31c8291040a 0x1cf40768097009e 0x12cc229806f0132 0xdba04fc345014a) (w 0x841fe853d1302 0x1d340e4809d02d2 0x11ac07682910432 0x27c04c84b1095e))))))) (q (q (w 0x1bc1e580a50966 0x73c02786391466 0x2760cc8b928043 0x144ce80e30e49) (w 0x3665c681b4800b 0x61c33e809d0c89 0x27c266802101b2 0xd1404c873d000a)) (q (w 0x25c037804f08a6 0x28cc05284b317a6 0x1c92002c04f0c72 0x14000899d01d2) (w 0x1bc1a28453012e 0x11ac18f80ed0e82 0x588e6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139103322218711),(3,3172948079714691497988),(4,132506520821961),(5,2040039),(6,123709488275657),(11,3136185197056112009221),(17,8449577176790337634356),(18,60479649800214),(19,37780887402496352330072068),(20,125908377215129),(21,8412152194057900466201),(22,562982942327250969),(23,277332120254978664772714201113),(24,132506252402889),(26,436896995295305732),(30,33853944789827131569438764),(34,3579060192606976942101),(35,1842011281465352196),(37,574473397201542205999301558324),(38,40878122108415084103726418137956098056),(39,16980385845),(40,56630687637529),(41,30830818462433781957787673),(43,508946894765039623),(44,8120885333),(48,139102516093015),(55,16980385876),(56,1318928),(58,16979255381),(59,936832844864520327),(60,50583642480708),(61,139104865656919),(62,4612194978517903646793),(63,1121520016971981000),(64,31133566421667903223046150),(67,62129319518230),(69,18777414486429685263587256680030216245),(70,118211795820640),(71,463910896545333273),(72,62871669612198455084646532),(75,16980385945),(76,16980385961),(80,73753182904656193364574342),(81,119989282180510362326441990),(82,139103322177751),(85,47834259169287),(86,563017029805121588),(88,2039910),(89,3726625148993387438105),(90,40546159957512828224852374466964398105),(91,27808430162463454560198676),(92,16711024712),(93,604171565252566992884712636468),(94,119688157584300920405565508),(97,140753663131793),(98,1319008),(99,55529901105197),(100,3726625152293264719880),(101,139104395690129),(102,1044962114592759833),(103,563012083210969172),(104,77380587521269539922215072),(105,4990076945549871644891738849583251),(107,42041865998551340851270064096778985496),(109,69219305198682468769243342),(118,16980385993),(119,77380439947316950917095584),(120,3099161102320341663748),(121,67076719501344),(123,117107988783156),(125,139104395993141),(126,117107988668468),(127,684629066775560245),(130,69823103926602493841539094),(132,463922444504342535),(135,47832111587335),(136,74357387060083135437152273),(137,508966138433347621),(138,1040449724912705683),(143,4612077871730700656665),(144,30226466282644251840389124),(153,116558433525781),(154,9076811516241478590662),(155,67103352950386161659199511),(156,1384500),(159,9335137994715539210292),(160,968391028007673908),(161,34155881069802362142638084),(162,139100771729555),(164,2039848),(174,1085494519158989007),(178,16118796218247631296296920847959080966),(182,13503521121195059208270),(191,70125667467947571359662214),(197,125905424130100),(199,125905692565556),(200,125905155432500),(201,774711505958502453),(202,8322211925),(207,60480052338695),(208,10847144909993683369990),(214,1787958190802116614),(217,4612140908928995213316),(222,382835108136402969),(224,72846340956972236735357093),(226,3285036),(229,328791911534084101),(234,490921499461754888),(238,4612185974616713928748),(240,8264825944947502260245),(241,972895730905194649),(242,68725987049551),(243,8302021240249244057760),(244,8321933332),(245,1153058409375523029),(248,563001086416896044),(249,8855477612803018834121),(251,596759038729724023150615363636),(254,9335043411426850406548),(255,9335137992517187469517),(262,26940987998224),(264,37782953708079925550268453),(266,60480052453446),(268,139104396026033),(269,8892267488468502978696),(271,309518863323345474195628064788),(272,13429734148748914237484),(276,4612235519709502054408),(277,1085478021853487239),(278,626471413245770012429454573768),(279,14646953509497642098709),(281,549493036447866899),(283,12550823988),(284,9002857882567748780084),(294,16980549684),(295,16443416628),(296,16443547700),(297,139100906020916),(299,1040453574143418569),(303,1153045214564942040),(304,62129319952425),(305,9445872500154771898583),(306,136350717378613),(312,74357940935341041152909458),(313,56628405936153),(316,999917878961037335),(317,1139543212379906212),(320,9445872497402301284404),(321,68727664648261),(324,16979533911),(326,117107988676660),(332,68724644716614),(335,454903698095767557),(336,1153060609606778932),(338,22542136057863),(339,418881500093194260),(344,309518863138878033458532548628),(348,8117540287063797047348),(349,544758907139085357161963921540),(355,218258896773124),(360,8560320698774203703348),(362,16644751572),(363,4787215711312250152694669764755508),(367,1139537709519003701),(369,999917878962151559),(370,684630166488514613),(371,30528919139015787901730852),(372,3726656680789191073833),(383,1121528813736173783),(389,97926681115946059326627910),(393,614092012816013650552181563409),(395,224306412503116),(404,117106310848599),(411,4868332964281059952614886513688712),(414,1769943792292634630),(417,68726255534125),(420,8389271631),(421,97926681115942210632744964),(427,999917878962102407),(428,4058707082415199346758),(433,9076770979996205965462),(435,126457260597391),(436,83572884037685),(437,56630687899673),(444,138553499295951),(448,1842001386330562566),(449,22542538678277),(455,9445872508951535780027),(459,5192893613644031862409247353045152),(468,1085494519158644788),(472,22541666254855),(478,14351972260597132320786),(488,454914145604149284),(492,4612194980716322848821),(495,990910679573102740),(497,139102583955577),(498,309521886228190318928784171028),(499,391842307391135762),(502,9003056068993060839629),(503,1085493418036633764),(508,68724778934280),(509,1787942797303676932),(511,238713322789445657),(512,1121531562515243209),(513,999917878962077846),(514,9003096602489420095684),(515,9076838537839242788999),(516,9076811512392852299977),(533,238718270792998917),(535,68727060938860),(536,9335088446873300566118),(540,1008928926910283980),(542,1253428),(543,222657614962764),(544,14757823148216879308818),(549,1787969185918369801),(551,3542193746401240399948),(562,2662693),(566,9445746396616157954208),(581,3542202753600629358668),(583,9445746396066469290144),(589,7379454313387733991444),(593,33853686508386852268064772),(603,71939609662750368669941799),(611,213861857525859),(615,382846105198592005),(616,436889300592959505),(628,1062977070777794724),(631,3244076),(640,3557081110),(641,4612122919274329784373),(642,65289853135177458309832745),(647,55531042119757),(648,139103322169497),(652,128108608659496),(654,3763559177233161723908),(655,15053106167432971141196),(664,1787958191271911447),(681,562979093835259945),(689,9335097462319832735945),(691,69823768099481484590203084),(692,14832083052),(695,508963389319012425),(698,40133852299271),(703,8855513641600037798089),(710,508967238280945737),(720,302088200883787143912926838834),(724,62129319952422),(735,1153060608666992819),(739,1139533859148005463),(769,8412616064269830922265),(770,508960089106333764),(772,217709812637772),(773,427891447724302380),(778,563000534513369133),(784,1153060608667254972),(786,46733271146521),(787,1787975784867209222),(790,549492486155345988),(803,1751914000486121476),(804,216055242866692),(805,218254266122244),(807,3186732),(808,222652312633348),(809,224851335888900),(810,486444291267928137),(813,53332421550148),(814,1040449725718405270),(815,9003096605238333579460),(816,1044962114592628775),(817,3318031),(818,6308945939),(819,50583239565331),(821,4612140911129562128406),(824,27203967239142594794635270),(825,1842018978516606982),(828,3318049),(829,3350817),(831,436889300727111688),(832,3252517),(833,418877101442629640),(834,88255274414892394825711620),(835,3186983),(837,77379554463064067738771616),(838,563009333559468052),(841,3219500),(844,3309612),(845,3350572),(847,508960090381033489),(848,1121517267924459668),(849,9076798001593969721415),(850,56631425687559),(851,123710025187532),(854,77380144799408472895103136),(857,1071983720276877513),(858,3252549),(860,3318085),(863,76473450434700800018735264),(864,3318087),(865,3800267994155150622724),(867,222657145061452),(868,217709342736460),(869,14647120165776485146642),(871,218259904036963),(872,9445746397715736666272),(874,88255274563517779733061636),(875,224307217989731),(876,216060880781411),(877,222108194734179),(878,37783101259512867956834380),(879,8389042221),(880,3318109),(884,972895723387936791),(887,463918595274252313),(892,309518863138878036757067407380),(893,1010196855121254340687550840876),(894,123709488152729),(897,1824004580007124998),(898,9003002018100078477460),(900,55529364168745),(902,3136275284443231625238),(907,53332421566486),(915,68723033874452),(946,8302021239699487768724),(949,67625804152854),(950,623995533130310267332200112324),(952,29139205824517),(960,14942268071505056833607),(978,563003284903239712),(987,1108005919353659542),(989,1139543212245459132),(992,110511187443849),(993,463922444504735766),(994,1139537163924217958),(996,15101321420),(997,1108005919353659539),(999,8389361724),(1001,9076770979996205965513),(1002,8744711522236567945300),(1003,138549270642784),(1004,60480052568134),(1006,252555787757242649943522459652),(1013,459391353932275718),(1014,977365238222078024),(1016,8596867351469420511256),(1017,8892371071810695118993),(1018,1040457422434017446),(1020,8389509214),(1021,68725785616399),(1022,56631627259945),(1023,1108009217821393049),(1026,70126220951342823417462991),(1028,563012082607071317),(1029,1253416),(1030,3557064724),(1031,3556843525),(1032,328784215422476295),(1033,9445872508951536042172),(1035,49483258363948),(1036,238713322722181126),(1037,8523409190731657134287),(1041,40134322102279),(1042,8560262140434176327816),(1043,9076770979996205916295),(1044,77380587606848379209351328),(1051,4026966036),(1052,117108257235078),(1053,8389492796),(1056,8560320698775009263749),(1058,53332153090118),(1060,4132570628150711140428),(1063,8449613206687674122437),(1066,68727060865116),(1067,1040453574210543748),(1069,4026966052),(1073,3800484189480675614761),(1074,1121517267924459716),(1076,8389492828),(1077,54431530385428),(1080,140749300826173),(1081,508960090381426720),(1083,360328107062009881),(1084,508960089106333704),(1085,4169401049959085973529),(1086,7342313101425507639321),(1087,53332152991769),(1088,3726571094801937383449),(1089,508960090515644448),(1090,77380144799408473029386400),(1097,454914145604149268),(1098,563017030140862524),(1099,563017031214735452),(1100,328785314934104084),(1101,328801260268757017),(1102,9445818456958974992544),(1103,604182749403052672253066592404),(1104,2039860),(1105,463926292795433001),(1106,37783433377467387991392309),(1107,74357940935341591244529842),(1108,563005483926495240),(1109,102266125295759),(1111,4169387548506925400108),(1114,76473745654667421163258044),(1115,46732801245209),(1117,382835108740366361),(1120,360328106927661061),(1121,14647106647829904506884),(1122,9335174032860555051224),(1125,508929300431577105),(1129,9002984002601855197205),(1130,139103053717710),(1131,76473561074627897156288660),(1135,328785314934104086),(1139,563012081197359145),(1140,116556621946973),(1141,9076811516241478590614),(1142,563017031214342189),(1143,8302025743298780012704),(1145,9003056068993060470893),(1147,9002984003701568995476),(1148,56631425908743),(1149,77380144799411771899838671),(1150,328789163828887577),(1151,53332488609865),(1153,67077793439838),(1155,8389361716),(1159,62128246087753),(1160,1013431426824708302),(1162,8892344072205713907872),(1164,499956189527375916),(1166,60480052314153),(1168,508963389520404553),(1170,67627347927110),(1173,450384154677518340),(1174,37781182604447477131264004),(1176,16980295892),(1177,563012082606833700),(1178,508946894630821896),(1179,8523368657784918974599),(1180,14363033721),(1181,8321998885),(1182,9445872513900143747260),(1183,1080990368634101844),(1185,609136625549358438073316745351),(1188,887253111956381721),(1191,8892371100950437871782),(1193,463918595878494230),(1194,3579051198604076458009),(1196,72846340893921841952358536),(1197,76473561092628545058742366),(1205,16980091054),(1208,1153060608063275196),(1211,4612194980714644938793),(1212,972895730905170073),(1213,3136320334185749331972),(1214,508960089106317320),(1215,56628405936150),(1218,218254736023556),(1220,140750106263585),(1221,46732801286149),(1222,463924093771915289),(1223,1837530776884428881),(1224,118210855485512),(1225,70125999554385140944257157),(1226,563009333223653420),(1227,15091224628078475214873),(1228,60480052568105),(1229,62129655570512),(1230,3394583758416736583686),(1231,436892599463739424),(1232,563005485335814217),(1233,1040455223477985412),(1234,463924644199129120),(1235,4094066732),(1237,53332421550112),(1238,382851603294158892),(1239,3800254483356469837828),(1241,563017030409297997),(1242,118207634522244),(1246,14967038156),(1247,61575939850256),(1250,68727060865084),(1252,1841994790200295428),(1253,3726625152843020312601),(1254,463918593932075033),(1255,15906611325),(1256,504463088360718380),(1260,563017030140936269),(1261,68727060881502),(1262,37480832969667857997201445),(1265,13503566162689428013134),(1266,9187451443338951557268),(1268,61575939792912),(1269,3763527633344072458260),(1270,37783101232485772231802921),(1273,9076798001594171465878),(1274,4612194985115174821966),(1275,9445872513900143747292),(1277,4990042280206309504225034221305990),(1278,972895730502000735),(1281,61028734124057),(1283,9076770979996407218326),(1284,59380540940356),(1285,55531578957860),(1288,62128715882575),(1290,55528894308372),(1292,9003002018649968648388),(1293,4095641108457292357657),(1294,508946894630887441),(1296,436889300593090577),(1297,52232909922324),(1298,47834259308569),(1300,68726054076466),(1303,9187469459386929922181),(1305,16980090932),(1308,9445854497301805596873),(1309,4132534598801453031449),(1310,563003285440184340),(1316,9002984002601856114836),(1323,9335137996365948010660),(1326,1139528917520589001),(1329,3579096234047372976132),(1336,9445746397715736690841),(1341,1031445275377049801),(1347,51682885287958),(1350,4612235519709502054470),(1351,1842018980395655174),(1352,123709689569481),(1359,1031442526463664276),(1361,68726859505751),(1363,9076798001593970114583),(1370,327704),(1375,8523364151435908554902),(1376,1837521980522930254),(1377,454892702778163205),(1379,391853302507315220),(1382,463918595274121235),(1384,74960780054225078624526361),(1387,54432000286740),(1392,8321998897),(1394,252566971723193293893406105639),(1395,53332421533776),(1397,633901773564598946642567602352),(1398,307043285955912527111399260236),(1399,1040455223477985427),(1401,1040455223679312073),(1408,3763315956463528099844),(1410,9298059812248247607377),(1413,30224768984008543076139012),(1414,508963389251854384),(1416,60480052051990),(1418,116551789518869),(1419,247606143699950350403966746630),(1420,4612104899927212531765),(1421,67077793480783),(1425,217711691407413),(1431,3726656680787848798228),(1432,454892702644117512),(1435,382835107062530056),(1438,56628070391816),(1443,14647264289761727758386),(1445,12684795957),(1446,14631419981),(1451,68726725238869),(1452,328789163828871193),(1453,486445391383273513),(1454,4612194981816908029993),(1456,495452590168531017),(1460,3800267997455161958421),(1461,67077122302031),(1462,8302025743299115614368),(1463,68725584339012),(1464,4169401049959085973511),(1465,56630956449865),(1466,382819713698390024),(1467,454917444138770437),(1469,436891499951816712),(1470,3726683708984293662752),(1473,222657547345936),(1475,62127776325680),(1476,40546159957512831582515614891845533829),(1477,360328106927792153),(1478,198180926210064388),(1479,68726725271643),(1480,62129789599789),(1481,328789163828887559),(1483,563017031214809165),(1485,995357646566121545),(1486,8321998892),(1489,508950742452011053),(1490,508960090515800137),(1494,217710886002729),(1497,508967235126427693),(1499,123616465476733266517180420),(1500,441403896880578610),(1501,8389255239),(1502,68725315878991),(1507,51682885672985),(1518,999912927468372113),(1521,7637744768021169315976),(1524,62127776047141),(1526,1031444175731146949),(1531,6107619350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693846 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc7c249816b01a1 0x1415085ff1466 0x1afa010c639009e 0xc642b2809d82d6) (w 0x1d2a04fc1ed0922 0x35c28380d1811e 0x12f41cc835f06b6 0x27c2aa84e102d6)) (q (w 0x3b406f828102e6 0x25c431088a1012e 0x1415085c11466 0x1cf40378639009e) (w 0x27e01084910132 0xd6c06b8aa70935 0x22840b584bd0732 0x172c2e080ed012e))) (q (q (w 0x18e402780050542 0x124404c873d00de 0x124404e809f0042 0x3b43a080050042) (w 0x1603783cb1262 0xd242b9848906b1 0x13e02c872c8043 0x11a037c8d30c25)) (q (w 0x4e17e82f50026 0x682023c1030c8d 0x11c2808b370072 0x25e36a867d0d0e) (w 0x1d4204cc6df0d31 0x8c404b409d91d2 0x27e0c5873c812f 0x1d2206bc1e51359)))) (q (q (q (w 0x20da06cc74b16ba 0xa43a4406f80de 0x3761dc83e68053 0x74114878105f1) (w 0x2034078869900ca 0x16ac1dc83b701ba 0x3761188553021e 0xdf42da85fb0d8d)) (q (w 0xbf449986d70582 0xe0c00e819b05f2 0x2e3c173406580ca 0x16d436b853f112e) (w 0xfd44a9834d0bf2 0x19432582c70cca 0x203427786990d36 0x1961188553021e))) (q (q (w 0x8c427786cf1451 0x266a076c17d01c7 0xa0c50440f18a8a 0xa4c5b740f58a96) (w 0x112c352812e81f3 0xed414a86c9133a 0xf4c1eb8a230ade 0x14cc39e411795ae)) (q (w 0x4ee11d81448237 0x78a0a2c28d0e85 0x1264171414b883a 0x54e3e28430829f) (w 0x1a2a0b0c1670455 0x17741164169883e 0x5f6404819482f7 0x82069c0d501a5))))) (q (q (q (q (w 0x3a400b40218596 0x356112873c802f 0x1cf20c1c2270e79 0x149439e41878a56) (w 0x4e609c873c8317 0x1cf2044c0890e79 0x62439e41a18346 0x6360c6873c8313)) (q (w 0x1cf2042c0850e79 0x6ac0d341a38386 0x64e0d58192834b 0x14e20d3c1ab0a75) (w 0x6ac29a41b18356 0x6ae0d58264836b 0xc4a067c059019d 0x75441d41bf8b0a))) (q (q (w 0x10fc4f141c384ee 0x2cc401f81b2838f 0x19aa01fc06d1102 0xba0d9ca15024a) (w 0x2a8c43f89d9069e 0x2c02017c5f90906 0x72602182c50396 0x39c09780150491)) (q (w 0x5e00b84ce839f 0x1cd20eac24f0471 0x1e120ecc00b04d6 0xdd418541e38926) (w 0x112c32986c90d76 0x14020f2c06300b6 0x16bc0858a2509ea 0x12743eb846c83db)))) (q (q (q (w 0xb7c030815283df 0x54e3a8806187d2 0x15fc1af894302fd 0x17b435985170992) (w 0x2a7c3c3417f85b6 0x281a0fac0df01d6 0x63442041f993f6 0x23da0c6c5190992)) (q (w 0xd9c0aa41fb856e 0x7040c942038806 0xab429489588383 0x7e61df81f8840b) (w 0x77616281dd0429 0x81e00f801d1019 0x2032032c0dd00c9 0x1ad4154421387ce))) (q (q (w 0x85e19689d0842b 0x1fe210ecacd0895 0x88e48c87d90c16 0x2c2a084c4830211) (w 0x1eec0bd4225853a 0x144c2aa8aeb1026 0x28cc30e417b8432 0x124447d4227849a)) (q (w 0xce01981928457 0xe5a0c9c42314e1 0x108c0b781930d5a 0x10340b588848327) (w 0x8e624786a6845b 0x12fc25d84691521 0x8e425f423b883e 0x624273423d922a)))))) (q (q (q (q (q (w 0x2e8a0c4c5dd0ac2 0x10ec5dc423f83a6 0x22dc49d8624848b 0x17e02f89348497) (w 0x936103880f12f9 0x99611886150561 0x23ba133c5310259 0x174405d42699522)) (q (w 0x94427484e70526 0x130c47940bb8a7a 0x2ee13a80ba84db 0x20dc40682771255) (w 0x9f6125873a84df 0x1a13fc2c916e1 0xa064bf827f049a 0x1c3447e81031259))) (q (q (w 0xa1c4c28bac850f 0x145c2b142878e1a 0x1740db428f8992 0x8de11b88a68543) (w 0x21dc2c881a70cc1 0x82c1c4811111fa 0x19f434241118be2 0x11e1c18047024e)) (q (w 0x1c075806d04c9 0x6e4333898b006e 0x199c2a98b8d0a02 0xde22e898b0462) (w 0x30611a80c104b9 0x184c308846113a1 0x69e1188552824f 0x77e30981df0c1d)))) (q (q (q (w 0x13ba11ac43d0e65 0x261428042b187f6 0x7ee2f181fa857b 0x21419982e50575) (w 0xb6c32e830d060e 0x216155840f077e 0xa5414d83cd0b41 0x8c45478013033e)) (q (w 0x189422e893a8027 0x224c11242bb916e 0x75c112c66707ae 0x22ec3a082bb0aea) (w 0x8c455a8b150c4a 0x27d403e42bb8e86 0xb1e4ad858c80fb 0x2492165c67b062d))) (q (q (w 0xb365b585730586 0xb6602e819d036d 0xa8216ec45d03d1 0x2b040ba86530332) (w 0xa8622d8455102e 0x56c02e86270ced 0xa841b9899f05fa 0x3ac07283cf1442)) (q (w 0x22a02ec98b05ba 0x3ac3158aed0502 0x23fc174866703d2 0x22e1c284a708fe) (w 0x23fc045807d10d1 0x18a4009831680fb 0x23fc253847f0c56 0x4e5108387052a))))) (q (q (q (q (w 0x1c9c346832b01ad 0x22e1eb83d303d2 0x1d3202ec05d0575 0x26fc5c940d780fa) (w 0x216c0cd81751032 0x30c0bd82750e96 0xda061c7110c6e 0x30c3a886df137e)) (q (w 0xba43a4808b0026 0x17433380d700fa 0x4e3a082bb07d2 0xde123893b0491) (w 0x17242bd83ed063d 0x34a02ec5a70b3e 0x29ec03ec31f0996 0x3fc0fc836314ba))) (q (q (w 0x22e1df82e506d2 0x1392061c499109d 0x27dc2e48a570066 0x1a84517808a8067) (w 0x17ac00583bf0822 0x1554019408b8bae 0xce31785d70a4e 0xd8c53d82ab00f9)) (q (w 0xda417280ff03f2 0x10443508a2f0bb6 0x17ac00583bf10ca 0x98c115831e80fb) (w 0x1cd2069c63503fe 0x39600580b310c6 0x1d1a07fc45300f9 0x155402e4175813a)))) (q (q (q (w 0x114c045405d93ee 0x3ac30381e88117 0x1cd2045c08b0e86 0x5ee399800b16b6) (w 0x5d2045c08b0e49 0x1e22045c08b01fe 0x1d3a07fc79116ba 0x17fc02e408b8116)) (q (w 0x5d600f82a880bb 0x17b4203818d001d 0x17b420341f9877e 0x5d4073824883ff) (w 0x124406d41758552 0xa7446040db891a 0x98e0a4874e8457 0x114c31f841704bd))) (q (q (w 0x22c249808b0e9e 0x97e320889c8117 0x22e045826b0e9d 0x2f8c0e6809b066d) (w 0x6340c4800f0276 0x26e06a85190992 0xc7a06ac9851645 0x10c17d418d8f6e)) (q (w 0x40c40c88b68503 0xa56075870d0aea 0x8141f780830381 0x82c58640838a52) (w 0x81614a87428383 0x82e3a087250822 0x13fa0dec19b0379 0x82c131419d833a))))))) (q (q (q (q (q (q (w 0x21f4503420b8e9e 0x25244f2429d8bd6 0xa74080812f01be 0x8141df838500da) (w 0x25fc21580d4840b 0x1d3206ac231106e 0x1d3c1318725040a 0x3ba102c7410416)) (q (w 0x36a077c63f018a 0x1d3c07784911222 0x1d3c102874700fe 0x17d431f874680ff) (w 0x82c2f5807f036a 0x176c0058263040a 0x6f43c3407f8e9e 0x1400580db8f42))) (q (q (w 0x1d3c102826300fe 0x6d614a878a81df 0x13bc215898512fd 0x6d411885530462) (w 0x98c07787510016 0x1d04392807f0e9e 0x1f203fc74f04d6 0x106c2f587d311aa)) (q (w 0x175c462407d877e 0x6d60de878881df 0x1d34058856d1332 0x17ac077852d00fa) (w 0x4044f9407d8836 0x816130897f08f6 0x2e7203ec07d0ea1 0x1fc40bd87090a86)))) (q (q (q (w 0x1cec31980ef1472 0x1d3c20d85eb00fa 0x98c03f82ef0e9a 0x2c102874a80fb) (w 0x2cbc3d440ef8bd6 0x816005852d02f7 0xab400787cb063d 0x183c29e84e90566)) (q (w 0x5cc2e787d3104e 0x106c2f588b7016a 0x5ec10285f90bb2 0x92205ac00b0f16) (w 0x5ee0cd823107fe 0x2d2083c107059d 0x2d63a680ef02f6 0x2c540058a9f01b1))) (q (q (w 0x1d3c04580b501be 0x1f4131807f0e9a 0x10fc4c780f08117 0x1a6c13080b588fe) (w 0x22c39a85530d32 0x8c43a6874f0016 0x1ea2045c07d04c6 0x18fc0758a39142a)) (q (w 0x36600587a10f16 0x3be3c3840101fd 0x106c2f5863f1471 0x3640de80ee81ff) (w 0x1d3420d85eb011a 0x3fc399408d8c0e 0x23439a873116ba 0x1d3c005807d0116))))) (q (q (q (q (w 0x9ac03f874d04c6 0x161451d407d8e9e 0x98c03e87490e4a 0x1f43a785270162) (w 0x1ea4059878a80ff 0x1cca045c00b03b2 0x218c396408d836a 0x236045808d1476)) (q (w 0x804199843902a9 0xa144b5828b0066 0x86445a85a70b3e 0x7ac2c287d50f22) (w 0x12740de863d099a 0x66c118825d0202 0x2c5405880d50162 0x234392863d03d6))) (q (q (w 0x18f40f585850172 0x1d3c03e826300fe 0x1fe51d879e8067 0x1cc2046c63d0459) (w 0x2c04687a100fe 0x28ec0da407f8b0a 0x22e2c280b90116 0x149c03f86030e85)) (q (w 0xbfc06d407f8e4a 0x18f40f5808b0016 0xbfc07287328117 0x7ac04587310e5a) (w 0x2e431e803300fe 0x98c03e85850e9e 0x1fe17780b88067 0xcc3a7807d0b0a)))) (q (q (q (w 0x205a019c74f04d6 0x8ea03ec45708be 0x26ba045c1690f92 0x107c11e408d8466) (w 0x216a059c6410742 0x21243fc40d58302 0x164c053820c81b3 0x2e72053c18109aa)) (q (w 0x27340a440db847e 0xcc3a2826b0e4a 0xce3a7800b0e96 0x3c423f84851149) (w 0x3964ed85f9070a 0x120c0128a1b150d 0x68c10d81a881df 0x17602e89f681e3))) (q (q (w 0x26a07fc6ef0e95 0x1c43888055023a 0x13444be81f903fe 0x132427582930186) (w 0xbbc3a6874b0a32 0x1d4404dc5e3077e 0x2c5a0b4c7490e8e 0x7e401d81d1017e)) (q (w 0x30c4be86050b26 0x13ac27382930a7a 0xe1428c84c90bc6 0x1cdc39a87310e66) (w 0xbbc2f8843502d2 0xcc42d81730462 0x25f409588728077 0xa4c229809b0f72)))))) (q (q (q (q (q (w 0x37c1df88f707c2 0x26e3a487470bc6 0x13242f1880511ad 0x1cd4399873b0a32) (w 0xec3a283bf0136 0x91c06f885b02e6 0x1b7c495403b8462 0x216c123801b0076)) (q (w 0x2e6c3d3403b8462 0xebc03783e10f72 0x2c0402180ab0ed6 0x184085843504ba) (w 0x13342f1803b07d2 0x216c00d82ef0be2 0x8c412380e101be 0xd43cf40618066))) (q (q (w 0x91c42d801b0076 0x97201ac0610462 0x2614225864b0502 0xee118838509de) (w 0x38442d801b0e9a 0x2f2030c231048e 0x115c10884d50d96 0x1f3c41d85f908be)) (q (w 0x182037c85b0462 0x1d1c01a885b0302 0x93449540358e4a 0x59c455815480c3) (w 0x7e4390811d0276 0x62414980c309a2 0x1e6428c84c909d6 0x5cc2f180610f62)))) (q (q (q (w 0x26e118824903ae 0x39c1c2823f0075 0x2ae3a6803b81c2 0x184124409b8136) (w 0xee1c2803b047e 0x26e118809b0f72 0x5b2022c04513d5 0x81c2da862d0882)) (q (w 0x18436787070006 0x13bc0e2869b04de 0x9242fc86df008a 0xd2a030c3cb0462) (w 0x112c12e80bd8086 0x13bc35a864b130a 0x1b7c03080e701c2 0xf2c11880450136))) (q (q (w 0x18401d87aa80c3 0x18ac067403b8462 0xee01d874680c3 0x2c8c04dc7eb0579) (w 0x92456181d71276 0x2ac09dc2310aea 0x26c277403b8076 0xee01d87468137)) (q (w 0x117c22b8b1b0d8d 0x17e442a853f0d32 0xd401d87248157 0xd417782ba806b) (w 0x11ec1d988ae8077 0x8ac42b83d506fa 0x75c04b8011040e 0x189445d813b0f26))))) (q (q (q (q (w 0x1e1c0f087a100b2 0x10dc118803b0f46 0xbbc01985f1006a 0x164009872e8023) (w 0xd400887310e5a 0x26ba008c2ef0066 0x6c1c2856d1722 0x8c412380e110b6)) (q (w 0xe1406d40358e9a 0x2dec304403b81ca 0xec3a640db930a 0x76c0894035806a) (w 0x91c00d80e1135e 0x5d200dc23110b6 0x14fc3068a1d022e 0x276c217815f172e))) (q (q (w 0x6c13381e90bf2 0x1a6433c84ef0d6a 0x13bc0d682310ada 0x2eca01dc56d033e) (w 0xd43a340e583a6 0x2d44ed40118022 0x460088724806b 0x131c2da8ae70779)) (q (w 0x25f2089c1850cfa 0x220a031c063003e 0x36e03688df01b6 0x18ac0708b911719) (w 0x102c080825d025e 0x128406b8743077e 0xafc1c2806d08f6 0x93406d823110f6)))) (q (q (q (w 0x37c0fe8b1481af 0x35c5d2845303d2 0x25f4149874b0bda 0x1d14019828900da) (w 0x443a880330512 0x2c8c143821481af 0x17e411481b3005a 0x25f412680db01ae)) (q (w 0x1d0a06bc01100da 0x4c3c641178026 0x9cc06b874c82d3 0x6da008c7470022) (w 0x90c35c8651017a 0x1c9205ec6130d32 0x1f143da40118022 0x5d61f1875081af))) (q (q (w 0x5ee160837510ed 0xedc4768a8d102d 0x7b4512876b0ade 0x14020c4c2c50216) (w 0x23ac080812d0fba 0x2943da85ed0926 0x4b620688230ee2 0x5c45b681e71221)) (q (w 0x2943da87231036 0xdc41c483bf081a 0x4ac053880c82e3 0x1ebc15f82f505f6) (w 0x2bbc24981f9026a 0x103405287b50bda 0x44096801102e2 0x1413e8790814b)))))))) (q (q (q (q (q (q (q (w 0x2963a280a50022 0x29e01985f10355 0xafc50340a5814a 0x208c3b8809a8257) (w 0x57a096c5f911da 0x26c33c820700be 0x17e36f85750d32 0x26402180571705)) (q (w 0x38409285011602 0x26a02bc05f01ce 0x17e41b857504ee 0x127402b812d0149) (w 0x226a096c0a50022 0xf8414985b70256 0x1d2a095c3bf07be 0x1d94095846f0ace))) (q (q (w 0x40458a840d077e 0x1b444c813101be 0x9c0cc88188257 0xac407081250a02) (w 0x23b4013c2310856 0x44095806d0bf2 0x912052c0a5025a 0x10c23181b70482)) (q (w 0x1b3c32586e10696 0x1b427786990d6a 0x8a447680bd01c2 0x1d1205ec0e100da) (w 0x127401d40a5814a 0xec072801a8077 0xee05280110ada 0x672052c0050f21)))) (q (q (q (w 0x54c01d412b8592 0x4b601d836b0066 0x4b40c48ac713d5 0xb2c0af41358076) (w 0x14e02b805282e3 0x48436488c305f1 0xcc02c822900af 0x39c02c80bc8313)) (q (w 0x229205ec0330bf2 0x14fc01f8143171e 0x14c0368229017a 0x243c2fc80e101ce) (w 0x4d40968011093a 0x7940c440118076 0x243c4908b730532 0xcc16280590bf2))) (q (q (w 0x39c070812d0022 0x463a6803b026a 0xbda01dc1ff001d 0xfe141815f06fe) (w 0x2dcc14c8727102d 0x88a029c2c50042 0x113c02b85b30c2a 0xc5c073821d176e)) (q (w 0x2dcc14c80530d92 0x8656682c50042 0x3b2008c0110e49 0x15e0d3880d01ba) (w 0xee40868bf70b41 0x20ec42d854507ce 0x19205ec5f90462 0x25dc05e40658486))))) (q (q (q (q (w 0x15e487805700ca 0x1360ac83870099 0x1d143a383bf0bda 0x6843f9406580d2) (w 0x1d440c180cb12d6 0x443a580650e22 0x2f615d878680cb 0x19617780650496)) (q (w 0x32e320822d0e89 0x189206ec01100ca 0x2943eb80ed90e2 0x1274320818301f6) (w 0x54c032801101ba 0x4c3c540658066 0x65c15f894e81bb 0x5cc14981b71136))) (q (q (w 0x17742aa827b0cbe 0x29c032410d80da 0x29e009879080cb 0x205a096c1cb0945) (w 0x1e9407989e308fe 0x129408941358bf2 0x216c3e780e701c2 0x1b7c11885f9106e)) (q (w 0x110418a816c8227 0x38402f41438d96 0x1b3c2da81430006 0x4d40898b23038a) (w 0x1b7c11886930dfe 0xcf413341138bf2 0x4d441186ff0e02 0x4ec03741538dbe)))) (q (q (q (w 0x278a037c103024a 0xa6417d843f0692 0x44e1e58112824b 0x16c02187070249) (w 0x140404c87eb0d36 0xf2c089815300de 0x892021c5f90dbe 0x3ac45b845d0aea)) (q (w 0x1b7c1778043017a 0x17e14f805e8087 0x161403280430e8d 0x9c0a940438022) (w 0x442c2806d0386 0x9e3a3804300ca 0x127432080c51139 0x5c1a482d28087))) (q (q (w 0x4cc04b85750456 0x1a4c35e80650e86 0x17a00bc0650dbe 0x10c03280170266) (w 0x5e3a28011004e 0x8c421581330561 0x443a281c30086 0x5c036802700ca)) (q (w 0x19e402d803e802f 0x20440e48489102e 0x140409680990ca2 0x42c07380e117ee) (w 0x17e402289eb0dbe 0x5c03280110b0a 0x5e00b8065023e 0x160a013c0690099)))))) (q (q (q (q (q (w 0x169c1af88d500ba 0x177c0c385550b3e 0x182412284a8807f 0x3841c0864b062e) (w 0x1dc44d28b7d03d2 0x13611884c511f2 0xa444d7827501a9 0x55c0f480e701c2)) (q (w 0x18dc01f8749009a 0x60c11884f10ea2 0x5c00882ef0576 0x3b43c8403f8e8e) (w 0x127407d80cb0fae 0xfc00881830c82 0x13623880d2807f 0x88a02dc23116d1))) (q (q (w 0x13144d085b50776 0x16c0e586c304de 0x17611886df0bf2 0xdec25289d110d1) (w 0x4a41038ac305fa 0x16c133805d130a 0x17e36f823109de 0x21a43fc84f30489)) (q (w 0xdfc36389d1171e 0x2b0c17c82fd0586 0x2614094815f040e 0x13bc02e867904ce) (w 0x16c36f82310d32 0x442c286df00be 0xda008c03f002e 0xb1402988450b66)))) (q (q (q (w 0x1762e387a6807f 0x17602e83290149 0xcc02c8053007e 0x1f0c2b98164807f) (w 0x2b34241810916c2 0x174019405396e6 0x16401f80530042 0x4600b80110066)) (q (w 0x1c940088273002d 0x2eec14b81c68023 0xe1c2fc867f05fa 0x862b986fa802f) (w 0x4d40ad806b002d 0x1a4c34c86750dfe 0x161c2c480ae802f 0x14e0528786807f))) (q (q (w 0x22ba02ec13303d1 0xf541eb845b0942 0x25c10387710cb6 0x21418f405f81d6) (w 0x19612b8499092e 0x192034c0110e81 0xb7c3a240658316 0x4c3ba406b81ae)) (q (w 0x95c52e89bc80df 0x1a6034874b00ba 0x1d42042c49917b9 0x1d44019806b00d2) (w 0x6c0728b9c80d3 0x16c0f4401b8ada 0x131447c80810302 0x1d3400487490462))))) (q (q (q (q (w 0x4403487410036 0x143bc401b80ba 0x1de40fa879e80bb 0x1ae006874280d3) (w 0x2063a580650e89 0x2b9c3fc858710d1 0x16d4365844108ae 0x1a040c286cf0006)) (q (w 0x1c9c59181c50156 0x17e441b880d0462 0x261401c8500812f 0x20dc591809b0562) (w 0x2b0c0a18b468137 0x25c37f809b0006 0x1c9c5918693038a 0x25e2fc88370462))) (q (q (w 0x1c9c04b80ab00bd 0x443938097043e 0x2043a0405f8036 0x11402f81330022) (w 0x23e403982b0808b 0x1b7c11884c51586 0x5841d280f080bf 0x2438c81830112)) (q (w 0x87c08d805f0e92 0x5cc0ab81590e9a 0x203432b8267006a 0x193c277869b0d32) (w 0x1d0436f84f100b6 0xd6008801b008a 0x26a022c45f0a3d 0x6c3b8805b8e4e)))) (q (q (q (w 0x1ce0b5808a80bf 0x21a2040c99310ad 0x10ec3fc8093007e 0x57c3658441062a) (w 0x1b5c33186790b6a 0xc00080150032 0x1a6c34c84ef038a 0x8c4406805b1586)) (q (w 0x81c1f287270bf2 0x6c2fc883700b6 0x1fea01fc05f006a 0x2c641a480af06aa) (w 0x57c107814304ca 0x1b5c33c869d0b6a 0xc00a80190e0e 0x1a64277864f038a))) (q (q (w 0x203402d8ac30d36 0x1c9c2fc8231106e 0xd400d805f007e 0x1943c340038022) (w 0x20200ac7a10f26 0x2bcc16d841503c6 0x1d2c0c58745001a 0xd40088741002a)) (q (w 0xb3a001c00301d6 0x1b0412d84ff1776 0x9bc04c8001039e 0x15b4217853f0462) (w 0x1d1c01887408003 0x400ac74d0e8a 0x1d1400680688003 0x10bc29f81330e82))))))) (q (q (q (q (q (q (w 0x6c01a80010ada 0x4400a80030022 0x3340674001806a 0xcc030851c8007) (w 0x6c00089eb01ce 0x1d1c0598740802b 0x1fac01c813102ae 0x42c36f87430a02)) (q (w 0x543a689eb01d6 0x401a801b0022 0x1b7c0e7808c8023 0x17e4118810b03da) (w 0x600d80010022 0xffa008c22f1645 0xb200ac2b1035e 0x5440640118022))) (q (q (w 0x44118842b0dbe 0x600d80010dbe 0x462448a111779 0x1022000c0010e49) (w 0x17b40f9817f078e 0x1ba448e4015882a 0x1d4200cc26112fe 0x8e40c9401b8a22)) (q (w 0xb60b78641122a 0x107408c814b0319 0xe61448750806b 0x1d1a01fc80b0001) (w 0x16e000801b8036 0x662b68019007d 0x1eba02fc41d0e96 0x18601f87b50ffa)))) (q (q (q (w 0x1d2c01f87fd0e91 0x3c0a3815080cb 0x170c24b8b8906ae 0x14a401a831f0b6e) (w 0x46420e803f0106 0x194000814b02c6 0x1d3402f800080cb 0xda032c06500bf)) (q (w 0x28543cf8789147a 0xebc32e803f0462 0x145c0b1813d01be 0x46455f87c1104a) (w 0xd416d841d022a 0xd603280010bda 0x1bf401882db00bd 0x2c1201ac001006a))) (q (q (w 0xccc41c84a700ee 0xf7447b84530682 0x125c06187a7063e 0x80c23d84930932) (w 0x46401a80610bc6 0xde1df800102c6 0x58c1f08b4b1051 0x17e2ef86370002)) (q (w 0x17c46a84990405 0x46401a83bf006e 0x45a01bc00102c6 0x18600d805f806a) (w 0x1e8201bc0370002 0x29c3d3406581ba 0x42098419006a 0xdc209806080d3))))) (q (q (q (q (w 0xc844e840378002 0x125c022831f10d2 0x2dac101869b0932 0xfc0d380350ffa) (w 0x40b181190bf2 0x1de510815a80c3 0x15a2040c0610e95 0xc842f183dd13a2)) (q (w 0x125c4de879f17da 0x1ff410184930932 0x46401f81a7006a 0x2041df800102c6) (w 0x20c02187a08107 0x372021c5850102 0x82040c03500c2 0x26f43fc87870642))) (q (q (w 0x80c34d847b0926 0xfc0d380350ffa 0x8600081630232 0x161402180810e96) (w 0x88403b87a48087 0x1bcc022886913a2 0x1a64327869b0cf2 0x1bc06e82cd0ffa)) (q (w 0x69c01a80010246 0x15cc48e4045807e 0xb6203bc03f1776 0x7c437c80a30486) (w 0x218c277812700ee 0x1143f687870f42 0x17e402184190826 0x69c2c283e90002)))) (q (q (q (w 0x286201bc03f006e 0xc7c0b48475056a 0x144424c84970f46 0x1eac3dc82030bba) (w 0xfc01a87fd0032 0x1d2c00081630232 0x20c0104043806e 0x10c3a5801900c2)) (q (w 0x25405f80a08033 0x17740aa853d0986 0x163427d8719000e 0x9fc126878908f6) (w 0x4c2d4856d0382 0xfa4091816900de 0x40b18119006a 0xfc0cd87fd12fe))) (q (q (w 0x1a400084130036 0x106401a80648027 0x240a00dc0010826 0x17e404c8045016a) (w 0x8601f81a70d36 0x7c42b6812b0145 0x843f687870f46 0x4c0d3807709de)) (q (w 0x6420c84130036 0xdc0d883e90002 0xd401985f1007e 0x1c245708b308027) (w 0x29242ef85e30f5e 0xd8c09e831f00aa 0xfc08c81630f6e 0xefc49b88390bda)))))) (q (q (q (q (q (w 0x6600084130026 0x1d244c88505002d 0x4209803f0246 0x281c18f8a490bc6) (w 0x69c08c87b706c6 0x17b4278803f0032 0x4c1df89371072 0x1d1a00bc0010826)) (q (w 0x41df80170ffe 0x25e200bc0130bda 0x5c02f401985c2 0xc7a010c05b0037) (w 0x4642f687b70032 0x6c3a340198002 0x1b44320874c8037 0x6c20c84930032))) (q (q (w 0xd600081630026 0xebc19083d901c5 0x6c20c87ff0032 0x840d380350e86) (w 0x13c401f8001002e 0x5d4009c0130bda 0x4c3a240178066 0x6e211802c8033)) (q (w 0x1c5c1fb8bbb0a05 0x84c325838304b6 0x69c241866509de 0x6401f8231021e) (w 0x400d874c8043 0x1d0200dc0210e8e 0x77402b40298052 0x69c1e581230052)))) (q (q (q (w 0x1d1c211803f0a0a 0x64010801b0002 0x4c0198939002e 0x8da009c43d0003) (w 0x1db402540178002 0x944157841f0a2e 0x4e200cc0010992 0xde40f9401b8002)) (q (w 0x1c92006c00d14f6 0x53c46a40218026 0xa653d8023081e 0xa2004c0090e81) (w 0x298c13040298002 0x30c01d402d810e 0x1d02019c3bf056e 0x7fc4da40298052))) (q (q (w 0x1d4201ac499010a 0x125c13840298052 0x5cc0684037829a 0x24f42df85c905ae) (w 0x155431b8a331026 0x6c010810d0002 0xb201dc7510052 0x25f4031858d0656)) (q (w 0x1b4047874d0ada 0x40408281d4807f 0x235401a80850322 0x41df82510e0a) (w 0xde04a8036806b 0x3dc0a081450816 0x59c15f8293006a 0x1d34388887b12fa))))) (q (q (q (q (w 0x1d2c2f684c9004e 0xf2c1288a33007e 0xec000806d077e 0x6c01480210ea2) (w 0x226c08e86a2804f 0xefc14980c30066 0xdc0ff40298bda 0x3f4097800f0202)) (q (w 0x17b41df80df01ee 0x143a3400f8002 0x9e0ba80270ea2 0x1d3a019c0fd03f5) (w 0x9e00088a1004e 0xd60008253071d 0xba01bc0011141 0xca017c10b01de))) (q (q (w 0x243a640338002 0x4c412d80468013 0x4036803b9132 0x23c4f48b3c807f) (w 0x1194154404380da 0x2e2c00f82830d0a 0x23c59e80430152 0x42fc806d0336)) (q (w 0x9c004803f0e96 0xea00fc4cd0796 0x4004806d099a 0x197c4e787048077) (w 0x9443888029001e 0x55c264806d004e 0x3e3a2800102b2 0x3c3a2825f0e8d)))) (q (q (q (w 0x2400f803b02ae 0x27f44ed400f8e9a 0x41a00fc023081e 0x16c4349825d0d7a) (w 0x13fc27d85471776 0x1e5c0cd856d085e 0x1d0400f874a8047 0x3c0118001004e)) (q (w 0x343a0401f804e 0x181c00f800f0b0a 0xcc4d1400d804e 0x6c0068744803f) (w 0x18c016400d8042 0x9b427d4023811e 0x23c2b68173085e 0xa600082510336))) (q (q (w 0x6c4013800f0e96 0x3c00682ef0b0a 0x241a016c0210036 0x239c03e80338002) (w 0xee03683f9070a 0xec3a3840d003d 0xb43a28027001e 0x36010801b001a)) (q (w 0x3e22782830d05 0xf419382831715 0x3c2fc886903be 0x2403683f9005e) (w 0x2fdc2fc83cb099a 0x2b92004c0270216 0x21fc2418a0313b2 0x3e2fc810b004a))))))))) (q (q (q (q (q (q (w 0xe3bc85170005 0x1d2c00180190e81 0x4400785850c0e 0x1440858bf70012) (w 0xe144f64003804e 0x6fc098822902e2 0x24008800300da 0x6c12885f917ee)) (q (w 0x9c010800d0216 0x15144ca40038002 0x741ef812108a6 0x25f421a88e70526) (w 0xf2c24e8717070a 0xbbc08583e90246 0x2b1c06f817b00da 0xc3a740098002))) (q (q (w 0x1f3c10b883a8007 0x44508002801b 0x4605d88688007 0x225200cc0030e85) (w 0x127c57640118022 0x762b68261090a 0x1af41c180c10c91 0x1042d782cf07a6)) (q (w 0x21c48e84fb090a 0x7e2b6819b04c2 0x1d42012c0030139 0x6422e8027827e) (w 0xb6000809f0006 0x9c00085f90021 0x6404f8187005a 0x204a008c0010006)))) (q (q (q (w 0x114c0128a330c6e 0x2b444a40258002 0x9400c87510bf2 0x2d3418b40278002) (w 0x2dc2d186730af6 0x12b415280f306e2 0x28cc4c4402d9356 0x17fc01680010c6e)) (q (w 0xd411381cd0bee 0x4fc10c8637031e 0x4401280270aaa 0x400180210032) (w 0x1d4447489068023 0x1b22012c0010006 0xd145764027932e 0x133435981f30ad6))) (q (q (w 0xb1c2b88670805b 0xec409784a10206 0x2e2c11583cf01b6 0x1154229806d070a) (w 0x1294013898e806b 0x1d2c0f9802d068a 0x1d1401a8741003a 0x115422d8a330e9a)) (q (w 0x1d43038251099a 0x1240d2401d8002 0xd7c2be82d10122 0x1fd4147851706da) (w 0x1d2c26486b303e6 0x1d43a2801f0e82 0x12dc342401f8002 0x2bb4340874b0ad6))))) (q (q (q (q (w 0x11fc30482bf0046 0x255421b822b08f6 0xe145d2887911fe 0x1c400f82ef00da) (w 0x127426687450e22 0x1a7c09180750c0e 0x9400d801d0e9a 0x8400880190006)) (q (w 0x93a008c0370002 0x4128401d8002 0x8e000802a803f 0x269a012c0010571) (w 0x414640278002 0xb600081f68057 0x8d201ac0010751 0x4023403b8002))) (q (q (w 0xf600887468003 0xf4a020c00305a9 0x9c0064043854e 0x6dc0eb8026801b) (w 0x142429e81971076 0x144c2648003005a 0xc49c402d8bda 0x11e018803c808b)) (q (w 0xf4024c0050ea1 0x2cf40e8800c8097 0x13343a0806d011e 0x12c010801b008e) (w 0x101407c848a801b 0x73400b831f0642 0xb42b585790ff2 0xb60238740802f)))) (q (q (q (w 0xfa4008801f002d 0x17b40ae80350992 0x1d2c016806d07f2 0x6c025800d0032) (w 0x52416a400d8042 0x2e416a40178006 0x1e6a00cc00305de 0x5c00c803715a2)) (q (w 0x5e010800d008a 0x3400b80b10081 0x122c06c400d8e9a 0x122a00bc46108b2) (w 0x288c1a685af0086 0x15b4130891d09f6 0x66c04380010033 0x5600a87408003))) (q (q (w 0x2e1a016c05d0f05 0x208c381403586ea 0x10633c815f1132 0x4c2021c2090d31) (w 0x17f40af85b504b2 0x192c4bd86c90cee 0x1a645f4817706fa 0xd45ac88fd0332)) (q (w 0xd6020806d0086 0x2c42023c10316e9 0x66c48e841504f2 0x1e2c49f877503c6) (w 0x4dc588405187d2 0x15b420a849300ab 0x15e39a872b0336 0x14402b80010e95)))))) (q (q (q (q (q (w 0x16140088003099a 0xf400d801307d2 0xa43c54051801a 0xbbc0d880030e5a) (w 0x1a014c5850be2 0x640cf83830182 0x1cd40cd856d010e 0x10436d8034800f)) (q (w 0x400cc06d008e 0x1440df8029000e 0x4400f84cd0026 0x12c00685f107d2) (w 0xf400a80078036 0x6e200ac00d0b0a 0x1b6402185b504aa 0x57c21d86750cf2))) (q (q (w 0xfe436e85f90066 0x6fc036803f0452 0x7c26680130e5a 0x17c42fc80110006) (w 0x1c278801b0096 0x82001c015001a 0x5400181bf0032 0x13342f8800709e2)) (q (w 0x3400d8011003e 0x1d3c02280370e9e 0x1e3a48003806e 0xc00d80230041) (w 0x11c4e4400d8e8e 0x265c0af80671196 0x4618b86c90cf6 0x56151886b16ed)))) (q (q (q (w 0x7e3a8807b0019 0x7c006802f0041 0x65401c878e8047 0x1ce2014c023001a) (w 0xa40178013009e 0x8e01b800d0046 0x3a00fc037003d 0xcc06784570ae2)) (q (w 0xc4c687ad0012 0x16bc1a1807c8013 0x120c1f988691636 0x6c004853f0bf2) (w 0x8c00f80210216 0x1cb2004c037001a 0xc009803b02fa 0xc5e38788801f))) (q (q (w 0x4c0be87428027 0x8c004800f0906 0x1ac004c747001a 0xd244e58740801b) (w 0x4e0188008801f 0x22743eb84930099 0x190424e8053081a 0x1e44ee401f8012)) (q (w 0x7bc229865507a2 0x272c06483710a1e 0xa6c002801b00da 0x1274320802d003e) (w 0x4c00380210012 0x17e407a8222800b 0x1d0a00fc4c50686 0x8e0048641045a))))) (q (q (q (q (w 0x116400f800f002d 0x84004849d0066 0x14011801b000e 0x163a687450026) (w 0x206c015889f0049 0x7424981ff10ae 0x12007c40d077e 0xfe440b40138072)) (q (w 0x1cc3a0806d1152 0x42c5fb80090c82 0x2ef200bc005000e 0xd0c505844f0b5e) (w 0x127400b817903be 0x2fdc2fc800900b2 0x24e400280070216 0x141f480130042))) (q (q (w 0x524009c74f0036 0x1fc4518740802f 0x4c002800703b2 0x2c07f401d802e) (w 0x5c00980050172 0x22002c74d003a 0x103402a400b8092 0x40cd847b0f12)) (q (w 0x1424e856d04c2 0x600180090076 0x5ac13484530065 0x1ea4004800b15e6) (w 0x1e22009c0030002 0x640018009001e 0x17b4009877b0222 0x127401d80010f52)))) (q (q (q (w 0x6c00285850012 0x3a400a40018006 0x12744d98b570022 0x17e429f8b1b0012) (w 0x6ea001c0050016 0x1b401381790412 0x2714001800d0e82 0x2c00d80010042)) (q (w 0xdc3a74001800a 0xe4000c7450002 0x9c14180c68007 0x2402c849d0dba) (w 0xc29f85f91636 0x42c5fb80050002 0xc002853f1076 0x1d3c00380210002))) (w 0x6e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h27 h28 h31 h44 h52 h58 h59 h63 h64 h78 h92 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
  have u32 := (R u63 (R u31 (R u27 Z1560 27) 31) 63)
  have u29 := (R u63 (R u31 (R u27 Z1566 27) 31) 63)
  have u23 := (R u63 (R u31 (R u27 Z1571 27) 31) 63)
  have u15 := (R u63 (R u31 (R u27 Z1572 27) 31) 63)
  have u37 := Z1871
  have u101 := Z1872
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
  have u79 := (R (R (R Z3940 u14 14) u15 15) u78 78)
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u96 := (R (R (R Z3946 u14 14) u32 32) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2693846 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1171 85),Z2217,(R u121 Z3138 121)⟩,⟨Z180,Z1533,Z2387,Z3491⟩,⟨Z512,Z1849,Z2630,Z3821⟩,⟨Z901,Z2025,(R (R Z2856 u117 117) u127 127),Z4111⟩⟩,⟨⟨(R u65 Z62 65),(R u96 Z1222 96),Z2261,Z3208⟩,⟨(R u79 Z343 79),Z1729,Z2439,Z3547⟩,⟨(R Z562 u91 91),Z1905,Z2681,Z3914⟩,⟨(R (R Z959 u17 17) u23 23),Z2054,Z2908,Z4134⟩⟩,⟨⟨(R u1 Z103 1),Z1296,(R u37 Z2287 37),(R u96 Z3310 96)⟩,⟨(R u1 Z408 1),Z1770,Z2487,Z3649⟩,⟨(R (R (R (R Z639 u5 5) u14 14) u15 15) u29 29),(R u101 Z1940 101),Z2765,(R (R Z3949 u14 14) u78 78)⟩,⟨(R u92 Z1029 92),(R u121 Z2096 121),(R u121 Z2935 121),(R u92 Z1029 92)⟩⟩,⟨⟨Z155,(R u96 (R u92 Z1432 92) 96),Z2346,Z3385⟩,⟨Z462,Z1808,Z2580,Z3747⟩,⟨(R u79 Z808 79),(R u101 Z1988 101),Z2797,Z4030⟩,⟨(R Z1102 u150 150),Z2166,(R u121 Z2979 121),(R Z1102 u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1195,Z2221,Z3166⟩,⟨Z186,(R u96 (R u92 Z1643 92) 96),(R u63 Z2399 63),Z3500⟩,⟨Z521,Z1866,Z2642,Z3854⟩,⟨Z922,Z2030,Z2863,Z4116⟩⟩,⟨⟨(R u65 Z66 65),Z1227,Z2265,(R u63 (R u31 Z3227 31) 63)⟩,⟨Z373,(R Z1737 u33 33),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3601⟩,⟨Z570,(R u37 Z1910 37),Z2685,Z3923⟩,⟨(R (R Z988 u81 81) u91 91),Z2058,(R u57 Z2923 57),Z4141⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2311 101),Z3319⟩,⟨(R u1 Z420 1),Z1775,(R u121 Z2516 121),Z3665⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1960 37),Z2769,(R (R Z3953 u14 14) u78 78)⟩,⟨(R u85 Z1062 85),(R u121 Z2109 121),(R u121 Z2939 121),(R u85 Z1062 85)⟩⟩,⟨⟨Z159,(R u96 (R u92 Z1438 92) 96),Z2356,Z3417⟩,⟨Z474,(R Z1813 u97 97),Z2590,Z3765⟩,⟨(R u79 Z812 79),(R u101 Z1998 101),(R Z2804 u117 117),Z4041⟩,⟨(R u85 Z1107 85),Z2170,(R u121 Z3027 121),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1206 u23 23) u32 32),Z2252,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z298 u69 69) u78 78),(R u96 (R Z1656 u95 95) 96),Z2413,Z3517⟩,⟨(R Z534 u15 15),Z1870,Z2646,(R (R Z3896 u14 14) u78 78)⟩,⟨Z929,Z2042,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4122⟩⟩,⟨⟨(R u65 Z70 65),(R u57 (R u27 Z1239 27) 57),Z2271,Z3302⟩,⟨(R Z377 u136 136),Z1753,Z2472,Z3632⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1932 101),Z2690,Z3931⟩,⟨Z995,(R u57 Z2067 57),(R u57 Z2927 57),Z4150⟩⟩,⟨⟨(R u65 Z129 65),(R u92 Z1328 92),Z2325,Z3325⟩,⟨(R u65 Z437 65),(R Z1788 u33 33),Z2548,Z3690⟩,⟨(R (R u79 Z773 79) u95 95),(R u37 Z1971 37),(R Z2777 u53 53),(R (R Z3959 u14 14) u78 78)⟩,⟨(R u21 Z1077 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2943 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z163,(R u85 Z1493 85),Z2367,Z3449⟩,⟨(R Z481 u14 14),Z1819,Z2594,Z3774⟩,⟨(R u96 Z823 96),Z2011,(R u63 Z2814 63),Z4047⟩,⟨(R u85 Z1111 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3052,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1217 96),Z2256,Z3192⟩,⟨Z333,Z1725,(R u79 Z2426 79),Z3524⟩,⟨(R u79 Z545 79),(R u101 Z1889 101),Z2677,Z3907⟩,⟨(R u27 Z944 27),Z2046,Z2899,Z4129⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1271 121),(R u37 Z2278 37),(R u96 Z3306 96)⟩,⟨Z403,(R Z1760 u97 97),Z2483,Z3639⟩,⟨(R u92 Z605 92),(R u101 Z1936 101),Z2698,Z3937⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u57 Z2080 57),(R u121 Z2931 121),Z4163⟩⟩,⟨⟨Z149,(R u27 Z1355 27),Z2335,Z3372⟩,⟨(R u65 Z446 65),Z1798,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3701⟩,⟨Z795,(R Z1983 u167 167),Z2792,Z4024⟩,⟨(R u21 Z1082 21),Z2154,(R u121 Z2974 121),(R u21 Z1082 21)⟩⟩,⟨⟨Z174,(R (R (R Z1521 u14 14) u29 29) u32 32),(R Z2379 u78 78),Z3473⟩,⟨Z500,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3816⟩,⟨Z896,Z2020,Z2839,Z4105⟩,⟨(R u85 Z1158 85),Z2198,(R u63 (R u57 Z3106 57) 63),(R u85 Z1158 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1180 u95 95),Z2218,(R u121 Z3150 121)⟩,⟨Z182,(R u96 Z1539 96),(R u63 Z2388 63),Z3495⟩,⟨(R u27 Z515 27),Z1851,Z2636,Z3823⟩,⟨Z903,Z2026,(R (R Z2858 u117 117) u127 127),Z4112⟩⟩,⟨⟨(R u65 Z63 65),(R u96 Z1223 96),Z2262,Z3209⟩,⟨Z345,Z1732,Z2444,Z3548⟩,⟨Z565,(R u37 Z1906 37),Z2682,Z3916⟩,⟨Z969,Z2055,Z2909,Z4137⟩⟩,⟨⟨(R u1 Z104 1),Z1305,(R Z2299 u173 173),(R Z3311 u127 127)⟩,⟨(R u1 Z411 1),Z1771,Z2488,Z3651⟩,⟨(R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29),(R u101 Z1941 101),Z2766,(R (R Z3950 u14 14) u78 78)⟩,⟨Z1038,(R u121 Z2100 121),(R u121 Z2936 121),Z1038⟩⟩,⟨⟨Z156,(R u96 (R u92 Z1433 92) 96),(R Z2351 u14 14),Z3388⟩,⟨Z463,Z1809,Z2586,Z3749⟩,⟨(R u96 (R u79 Z809 79) 96),(R u101 Z1995 101),Z2799,Z4031⟩,⟨(R u85 Z1103 85),Z2167,(R u121 Z2980 121),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1201,Z2222,Z3168⟩,⟨Z187,(R u96 (R u92 Z1644 92) 96),(R Z2404 u15 15),Z3501⟩,⟨(R u27 Z522 27),Z1867,Z2643,Z3866⟩,⟨Z924,Z2031,Z2869,Z4117⟩⟩,⟨⟨(R u65 Z67 65),(R u96 Z1228 96),Z2266,(R u63 (R u31 Z3231 31) 63)⟩,⟨(R Z374 u136 136),Z1749,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3602⟩,⟨Z576,(R u37 Z1911 37),Z2686,Z3928⟩,⟨Z989,Z2060,(R u57 Z2924 57),Z4144⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3321⟩,⟨(R u1 Z421 1),Z1782,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3666⟩,⟨(R u79 Z751 79),(R u37 Z1961 37),Z2770,(R (R Z3954 u14 14) u78 78)⟩,⟨(R u85 Z1066 85),Z2117,(R u121 Z2940 121),(R u85 Z1066 85)⟩⟩,⟨⟨Z160,(R u96 (R u92 Z1439 92) 96),Z2358,Z3420⟩,⟨Z475,(R Z1814 u97 97),Z2591,Z3767⟩,⟨(R u96 (R u79 Z813 79) 96),(R u101 Z1999 101),Z2806,Z4042⟩,⟨(R u85 Z1108 85),Z2181,(R u121 Z3028 121),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1213 96),Z2253,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z326 u5 5) u15 15) u23 23),Z1712,(R u79 Z2415 79),Z3519⟩,⟨(R u79 Z539 79),(R u37 Z1873 37),Z2674,Z3900⟩,⟨(R Z930 u81 81),Z2043,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4124⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1245 57),Z2273,(R u96 Z3303 96)⟩,⟨Z400,Z1754,Z2474,Z3633⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1933 101),Z2692,Z3932⟩,⟨Z1001,(R u57 Z2070 57),(R u57 Z2928 57),Z4151⟩⟩,⟨⟨(R u65 Z130 65),Z1339,Z2329,Z3327⟩,⟨(R u65 Z440 65),(R Z1791 u33 33),Z2551,Z3691⟩,⟨(R (R u79 Z774 79) u95 95),(R u37 Z1972 37),(R Z2778 u53 53),Z4017⟩,⟨(R u21 Z1078 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2944 121),(R u21 Z1078 21)⟩⟩,⟨⟨Z164,(R Z1496 u95 95),Z2369,Z3469⟩,⟨(R Z484 u14 14),Z1822,Z2606,Z3810⟩,⟨Z883,Z2016,(R u63 Z2823 63),Z4048⟩,⟨(R u85 Z1112 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u92 Z3088 92),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1218,Z2257,Z3205⟩,⟨(R u79 Z334 79),Z1726,(R Z2429 u127 127),Z3525⟩,⟨Z547,(R u101 Z1891 101),Z2678,Z3908⟩,⟨(R u27 Z945 27),Z2048,Z2901,Z4130⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1280 121),(R u37 Z2281 37),Z3307⟩,⟨Z404,(R Z1761 u97 97),Z2484,Z3641⟩,⟨(R u92 Z607 92),(R u101 Z1937 101),Z2699,Z3938⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u57 Z2083 57),(R u121 Z2932 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z150,(R u31 (R u27 Z1358 27) 31),Z2340,Z3375⟩,⟨(R u65 Z449 65),Z1799,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3703⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z1985 101),Z2793,Z4025⟩,⟨(R u21 Z1083 21),Z2161,(R u121 Z2975 121),(R u21 Z1083 21)⟩⟩,⟨⟨Z175,(R (R (R Z1523 u14 14) u29 29) u32 32),Z2382,Z3475⟩,⟨Z501,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3817⟩,⟨Z897,Z2022,Z2842,Z4106⟩,⟨(R u85 Z1159 85),Z2201,(R u57 Z3111 57),(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1182,Z2219,(R (R Z3155 u117 117) u127 127)⟩,⟨Z183,(R u96 Z1541 96),(R u63 Z2390 63),Z3496⟩,⟨Z516,Z1857,Z2639,Z3824⟩,⟨(R Z906 u17 17),Z2028,Z2859,Z4114⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1225 96),Z2263,Z3210⟩,⟨(R u79 Z346 79),(R Z1734 u33 33),Z2450,Z3551⟩,⟨Z566,(R u37 Z1907 37),Z2683,(R (R Z3918 u14 14) u78 78)⟩,⟨Z981,Z2056,Z2910,Z4138⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3317⟩,⟨(R u1 Z414 1),Z1773,(R u57 Z2490 57),Z3661⟩,⟨(R u79 Z656 79),Z1958,Z2767,(R (R Z3951 u14 14) u78 78)⟩,⟨(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53),(R u121 Z2102 121),(R u121 Z2937 121),(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53)⟩⟩,⟨⟨Z157,(R u92 Z1436 92),(R Z2353 u14 14),Z3412⟩,⟨Z469,Z1810,Z2588,Z3752⟩,⟨(R u79 Z810 79),(R u101 Z1996 101),(R Z2802 u117 117),Z4038⟩,⟨(R u85 Z1105 85),Z2168,(R u121 Z2981 121),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1203 u23 23) u32 32),Z2250,Z3178⟩,⟨Z188,(R u96 (R u92 Z1650 92) 96),Z2409,Z3505⟩,⟨(R u27 Z528 27),Z1868,Z2644,Z3868⟩,⟨Z925,Z2033,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4120⟩⟩,⟨⟨(R u65 Z68 65),Z1231,Z2267,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R Z375 u136 136),Z1750,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3604⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1913 37),Z2687,Z3929⟩,⟨Z990,Z2061,(R u57 Z2925 57),Z4145⟩⟩,⟨⟨(R u65 Z127 65),(R u92 Z1317 92),(R u101 Z2317 101),Z3322⟩,⟨(R Z429 u137 137),Z1785,Z2541,Z3668⟩,⟨(R (R u79 Z771 79) u95 95),(R u37 Z1969 37),Z2771,(R (R Z3957 u14 14) u78 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2126,(R u121 Z2941 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z161,(R u92 (R Z1444 u91 91) 92),Z2361,Z3427⟩,⟨Z479,(R Z1817 u97 97),Z2592,Z3769⟩,⟨(R u96 Z820 96),(R u101 Z2000 101),(R u63 Z2811 63),Z4043⟩,⟨(R u85 Z1109 85),Z2185,(R u121 Z3039 121),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1215,Z2254,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z331 79),Z1723,(R u79 Z2417 79),Z3521⟩,⟨Z542,(R u37 Z1879 37),Z2675,Z3901⟩,⟨(R Z932 u81 81),Z2044,Z2888,Z4125⟩⟩,⟨⟨Z88,(R u57 (R u27 Z1251 27) 57),Z2274,Z3304⟩,⟨Z401,Z1755,Z2479,Z3635⟩,⟨(R u92 Z594 92),(R u101 Z1934 101),Z2696,Z3933⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4152⟩⟩,⟨⟨Z141,(R u31 (R u27 Z1352 27) 31),Z2330,Z3328⟩,⟨(R u65 Z441 65),Z1796,Z2560,Z3694⟩,⟨(R (R u79 Z775 79) u95 95),(R u37 Z1973 37),Z2790,Z4022⟩,⟨(R u21 Z1080 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2945 121),(R u21 Z1080 21)⟩⟩,⟨⟨Z165,Z1500,Z2372,Z3470⟩,⟨Z489,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2610,Z3811⟩,⟨Z894,Z2017,(R (R Z2829 u23 23) u53 53),Z4103⟩,⟨Z1128,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3099,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 Z1219 96),Z2258,Z3206⟩,⟨(R u79 Z335 79),Z1727,Z2435,Z3545⟩,⟨(R u79 Z551 79),(R u101 Z1895 101),Z2679,Z3910⟩,⟨Z946,Z2049,Z2906,Z4131⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1282 u81 81) u91 91),(R u37 Z2284 37),(R u96 Z3308 96)⟩,⟨Z405,(R Z1763 u97 97),Z2485,Z3644⟩,⟨Z613,(R u101 Z1938 101),Z2753,(R (R Z3943 u14 14) u78 78)⟩,⟨(R u92 Z1017 92),(R Z2086 u33 33),(R u121 Z2933 121),(R u92 Z1017 92)⟩⟩,⟨⟨Z151,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2341,Z3376⟩,⟨(R u65 Z450 65),Z1800,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3742⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R u101 Z1986 101),Z2794,Z4026⟩,⟨(R u21 Z1084 21),Z2164,(R u121 Z2977 121),(R u21 Z1084 21)⟩⟩,⟨⟨Z176,(R (R (R Z1524 u14 14) u29 29) u32 32),Z2383,Z3488⟩,⟨Z505,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3818⟩,⟨Z898,Z2023,Z2851,Z4107⟩,⟨(R u85 Z1167 85),Z2205,(R u63 (R u57 Z3117 57) 63),(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1194,Z2220,Z3158⟩,⟨Z185,Z1544,(R u63 Z2394 63),Z3498⟩,⟨(R u27 Z520 27),Z1865,Z2641,Z3825⟩,⟨(R Z908 u17 17),Z2029,Z2862,Z4115⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1226 96),Z2264,(R u63 (R u31 Z3226 31) 63)⟩,⟨Z370,(R Z1735 u33 33),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3598⟩,⟨Z567,(R u37 Z1908 37),Z2684,Z3922⟩,⟨(R (R Z983 u81 81) u91 91),Z2057,Z2911,Z4139⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3318⟩,⟨(R u1 Z415 1),Z1774,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3663⟩,⟨(R u79 Z657 79),(R u37 Z1959 37),Z2768,(R (R Z3952 u14 14) u78 78)⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),(R u121 Z2938 121),(R u85 Z1060 85)⟩⟩,⟨⟨Z158,(R u96 (R u92 Z1437 92) 96),(R Z2354 u14 14),Z3415⟩,⟨Z473,Z1811,Z2589,Z3756⟩,⟨(R u96 (R u79 Z811 79) 96),(R u101 Z1997 101),(R Z2803 u117 117),Z4039⟩,⟨(R u85 Z1106 85),Z2169,(R u121 Z2982 121),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1204 u23 23) u32 32),Z2251,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z272 u5 5) u14 14),(R u96 (R u92 Z1651 92) 96),(R u79 Z2412 79),Z3506⟩,⟨(R u27 Z532 27),Z1869,Z2645,Z3895⟩,⟨Z927,Z2034,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4121⟩⟩,⟨⟨(R u65 Z69 65),Z1235,Z2269,Z3301⟩,⟨(R Z376 u136 136),Z1752,Z2462,Z3613⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1914 37),Z2689,Z3930⟩,⟨Z992,Z2064,(R u57 Z2926 57),Z4146⟩⟩,⟨⟨(R u65 Z128 65),(R u92 Z1325 92),(R u101 Z2320 101),Z3323⟩,⟨(R u65 Z434 65),(R Z1787 u33 33),Z2547,Z3670⟩,⟨(R u79 Z772 79),(R u37 Z1970 37),(R Z2776 u53 53),(R (R Z3958 u14 14) u78 78)⟩,⟨Z1076,Z2135,(R u121 Z2942 121),Z1076⟩⟩,⟨⟨Z162,(R u85 Z1490 85),Z2366,Z3445⟩,⟨(R Z480 u14 14),Z1818,Z2593,Z3773⟩,⟨(R u96 Z822 96),Z2009,Z2812,Z4046⟩,⟨(R u85 Z1110 85),Z2188,(R (R Z3050 u91 91) u127 127),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u96 Z1216 96),Z2255,Z3187⟩,⟨Z332,Z1724,(R u79 Z2421 79),Z3522⟩,⟨(R u79 Z543 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2676,Z3906⟩,⟨Z936,Z2045,Z2893,Z4126⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1268 121),Z2275,(R u96 Z3305 96)⟩,⟨Z402,Z1758,Z2482,Z3637⟩,⟨(R u92 Z603 92),(R u101 Z1935 101),Z2697,Z3936⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u57 Z2076 57),(R u121 Z2930 121),Z4162⟩⟩,⟨⟨Z148,(R u31 (R u27 Z1353 27) 31),Z2332,Z3351⟩,⟨(R u65 Z443 65),Z1797,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3697⟩,⟨Z777,(R u37 Z1974 37),Z2791,Z4023⟩,⟨(R u21 Z1081 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2973 121),(R u21 Z1081 21)⟩⟩,⟨⟨Z172,Z1518,(R Z2377 u78 78),Z3471⟩,⟨Z495,(R (R Z1840 u44 44) u164 164),Z2613,Z3813⟩,⟨Z895,Z2019,Z2838,Z4104⟩,⟨(R u85 Z1156 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3105,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1221,Z2260,Z3207⟩,⟨Z336,Z1728,Z2437,Z3546⟩,⟨(R u79 Z556 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2680,Z3911⟩,⟨(R u27 Z956 27),Z2051,Z2907,Z4133⟩⟩,⟨⟨(R u1 Z102 1),Z1288,(R u37 Z2285 37),(R u96 Z3309 96)⟩,⟨Z406,Z1765,Z2486,Z3645⟩,⟨Z618,(R u101 Z1939 101),Z2764,(R (R Z3944 u14 14) u78 78)⟩,⟨Z1027,(R u121 Z2093 121),(R u121 Z2934 121),Z1027⟩⟩,⟨⟨Z154,(R u96 (R u92 Z1431 92) 96),Z2343,Z3384⟩,⟨Z459,Z1801,Z2579,Z3746⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1987 101),Z2796,Z4027⟩,⟨(R u21 Z1085 21),Z2165,(R u121 Z2978 121),(R u21 Z1085 21)⟩⟩,⟨⟨Z177,(R u96 Z1530 96),(R u63 Z2385 63),Z3489⟩,⟨(R Z506 u78 78),Z1845,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3820⟩,⟨Z899,Z2024,(R (R Z2853 u117 117) u127 127),Z4110⟩,⟨(R u85 Z1168 85),Z2214,(R u121 Z3137 121),(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
