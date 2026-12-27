import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1835104) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 360328107062231048) (lf 1876069)) (node (lf 95117487743109) (lf 106114751783081) (lf 1712209) (lf 130307430383788)) (node (lf 5838921751) (lf 101717107974313) (lf 117112149942421) (lf 16577781943)) (node (lf 55528357437477) (lf 869299194036617376) (lf 6510321693) (lf 3326247))) (node (node (node (lf 11074084997) (lf 117659019165736) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 8560262142083443769480) (lf 1892455)) (node (lf 2951695233922430500872) (lf 8855234388183685070992) (lf 101553310987325458780586000) (lf 140203907735759)) (node (lf 119859250954395) (lf 4362559541) (lf 423386199232135190) (lf 893021)) (node (lf 125906229502117) (lf 11953868503918762827780) (lf 53332690034775) (lf 3350935))) (node (node (node (lf 4765048839) (lf 126456722931776) (lf 4765048839) (lf 4765048839)) (lf 4228243471) (lf 3984911095072614285324) (lf 9076843046387410583718)) (node (lf 10134659219) (lf 1482805) (lf 123709085524113) (lf 62129655382064)) (node (lf 2214813719) (lf 4362592315) (lf 123709622509769) (lf 1148555359906676926)) (node (lf 10847144907794660253702) (lf 1630279) (lf 123710025195735) (lf 3293521))) (node (node (node (lf 40134926016521) (lf 139654083887216) (lf 40134926016521) (lf 40134926016521)) (lf 62125695688745) (lf 6375989319) (lf 1080992018976014504)) (node (lf 10182981046450943836164) (lf 34638307581975) (lf 14295916691) (lf 67076786634802)) (node (lf 6509830173) (lf 106115691405495) (lf 14967070875) (lf 3178773)) (node (lf 26940786663461) (lf 118210990497927) (lf 53332488618016) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 2080894) (lf 1204357) (lf 1204357)) (lf 385069) (lf 114912455614661) (lf 59930162274341)) (node (lf 112711552835717) (lf 132503030849681) (lf 62128917192783) (lf 62129856897071)) (node (lf 100065692762246) (lf 105565532897448) (lf 972894631594852500) (lf 1007707)) (node (lf 55528894341157) (lf 869299194036617376) (lf 6241755165) (lf 3260715))) (node (node (node (lf 13221601413) (lf 116560447045686) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 1695949) (lf 61029808136231)) (node (lf 7674566190327676371080) (lf 3557187603) (lf 132505178595529) (lf 131407143362735)) (node (lf 1946378261) (lf 483381) (lf 119311441649815) (lf 69826438225983)) (node (lf 1026915284316102788) (lf 125907840344261) (lf 69825498701911) (lf 3342661))) (node (node (node (lf 13355786375) (lf 139652204838996) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 14832738501) (lf 128108608659657)) (node (lf 10403111059) (lf 3557072917) (lf 8855446076609906933904) (lf 1085498367919587536)) (node (lf 6375612439) (lf 69823350956087) (lf 123159866671304) (lf 3187075)) (node (lf 127005338443943) (lf 56630687899719) (lf 140202833862863) (lf 3318163))) (node (node (lf 110510650499207) (lf 35737416605737) (lf 6375989263) (lf 62129722662957)) (node (lf 99516339626117) (lf 34088551759894) (lf 981902380739747986) (lf 2023603)) (node (lf 53328528777233) (lf 140200686117039) (lf 1810525) (lf 3326229)) (node (lf 26391030841380) (lf 127007486173319) (lf 123709890961569) (lf 1179664)))) (node (node (node (node (lf 1409359877) (lf 109961632350236) (lf 1409359877) (lf 1409359877)) (lf 1532077) (lf 119310502125705) (lf 59380406452260)) (node (lf 3154255887) (lf 106114751766673) (lf 44535388905489) (lf 69826438291503)) (node (lf 1269787) (lf 1007675) (lf 52232641470535) (lf 8255135803)) (node (lf 10773348927599370608644) (lf 55530505183301) (lf 121510733455517) (lf 3211569))) (node (node (node (lf 7231862348606289805445) (lf 126456051843126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433647) (lf 1679437) (lf 60480052314150)) (node (lf 7674638256168252833928) (lf 11289668611578937106450) (lf 132505178595473) (lf 1144045712428351662)) (node (lf 1946329101) (lf 4362444829) (lf 9076798002144061571270) (lf 69826371108926)) (node (lf 25841275035655) (lf 125907571875973) (lf 8523620447) (lf 3342663))) (node (node (node (lf 11208417415) (lf 125359358771296) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 14832738445) (lf 128108608430249)) (node (lf 7748434236364146507923) (lf 101167217918116) (lf 6107603027) (lf 1085498367650955440)) (node (lf 6375530511) (lf 4228341815) (lf 6376087635) (lf 3293443)) (node (lf 100617059360903) (lf 56630687883271) (lf 1144037465621446862) (lf 3309923))) (node (node (lf 110512261111941) (lf 62126769446957) (lf 16040730831) (lf 7315693645)) (node (lf 810733704834072708) (lf 105015642742935) (lf 46734814781461) (lf 1859795)) (node (lf 123705863938193) (lf 1144019321196298414) (lf 6241869909) (lf 3195173)) (node (lf 101716168335525) (lf 1035945575462789254) (lf 1013431976714698912) (lf 1277980)))) (node (node (node (node (lf 4630683653) (lf 125354795368476) (lf 4630683653) (lf 4630683653)) (lf 3288703013) (lf 8560262142083443769540) (lf 1062977070778040484)) (node (lf 113261375783055) (lf 132504104607913) (lf 62128917192777) (lf 13503584176538181550126)) (node (lf 102814874558611) (lf 16845889723) (lf 51682885648454) (lf 139654822838458)) (node (lf 99517145063557) (lf 55530236715013) (lf 121510330736797) (lf 3178813))) (node (node (node (lf 4764803079) (lf 116561118134336) (lf 4764803079) (lf 4764803079)) (lf 7449485359) (lf 6241755205) (lf 131407143297191)) (node (lf 5570207763) (lf 12550856883) (lf 132506252353741) (lf 62129722499121)) (node (lf 990879889489084564) (lf 434205) (lf 9076798002144061472918) (lf 140203773386943)) (node (lf 56627600613383) (lf 125908377182341) (lf 69825364418639) (lf 3293515))) (node (node (node (lf 1122313) (lf 131956697071716) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 5436465223) (lf 132506789159081)) (node (lf 46731190509573) (lf 101167217803412) (lf 6107586579) (lf 1007667)) (node (lf 423355958903881742) (lf 69823216672815) (lf 14967087323) (lf 3211529)) (node (lf 819750800968704134) (lf 118211393167559) (lf 436900847076114464) (lf 3342701))) (node (node (lf 900812293645844612) (lf 62126769446929) (lf 13893165199) (lf 132507057823917)) (node (lf 5838659603) (lf 9076626847213796245654) (lf 46734747664404) (lf 17114783975)) (node (lf 123156108116112) (lf 35738289045536) (lf 6510321749) (lf 3326245)) (node (lf 101716168319113) (lf 40136939708425) (lf 6913040483) (lf 1572928))))) (node (node (node (node (node (lf 155655) (lf 1867876) (lf 155655) (lf 155655)) (lf 8560118005452542083208) (lf 40136872591368) (lf 59930162520133)) (node (lf 95118293082253) (lf 132503030849705) (lf 53331750412361) (lf 1957999)) (node (lf 47832446984199) (lf 106115288719529) (lf 121510330671253) (lf 16577650871)) (node (lf 29139809902597) (lf 106115624272048) (lf 6241820749) (lf 3162411))) (node (node (node (lf 13221568645) (lf 139649252048936) (lf 13221568645) (lf 13221568645)) (lf 892973) (lf 8560262142083443753096) (lf 61029808365639)) (node (lf 2951695242168969052172) (lf 1466419) (lf 101553901283135817486237712) (lf 140203907735727)) (node (lf 119859250946194) (lf 4362559517) (lf 119311441748167) (lf 8188166236)) (node (lf 125905692565637) (lf 11953940561512800755716) (lf 69825498701915) (lf 3178821))) (node (node (node (lf 9597689991) (lf 131954818023496) (lf 9597689991) (lf 9597689991)) (lf 7449600047) (lf 14027432133) (lf 9076870068535266164902)) (node (lf 10403094675) (lf 3557187621) (lf 132505178546321) (lf 132507192107241)) (node (lf 4228128795) (lf 69823350956091) (lf 123709622493385) (lf 1148553160883421374)) (node (lf 10847144912193109417990) (lf 47834058006599) (lf 140202833862875) (lf 3342673))) (node (node (lf 9740061023700435124228) (lf 35737416622097) (lf 7449731143) (lf 1941613)) (node (lf 99516339626131) (lf 34088551858214) (lf 14698602707) (lf 2056439)) (node (lf 4362346513) (lf 140200686117051) (lf 14698569883) (lf 3227925)) (node (lf 22542605918217) (lf 127007083520135) (lf 123710025212065) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 92369446043676) (lf 1204359) (lf 1204359)) (lf 483375) (lf 119310502125765) (lf 59380406698052)) (node (lf 112711552966797) (lf 106114751766697) (lf 53331750412305) (lf 69826572574799)) (node (lf 117657878806662) (lf 516155) (lf 990909030104334484) (lf 1007675)) (node (lf 55528894275589) (lf 106115221553312) (lf 105180088500219139439820828) (lf 3309867))) (node (node (node (lf 11074183301) (lf 117659958689846) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 1794253) (lf 60480052543558)) (node (lf 7674638247921714299016) (lf 3959873587) (lf 114912858284177) (lf 1144046262788341966)) (node (lf 51129237069845) (lf 483357) (lf 122609976631495) (lf 69827176546398)) (node (lf 1026919682631049348) (lf 112713432342661) (lf 6510338135) (lf 3211591))) (node (node (node (lf 10134610055) (lf 123159664394326) (lf 10134610055) (lf 10134610055)) (lf 11879702671) (lf 15906480325) (lf 128108608659625)) (node (lf 14161207443) (lf 29140413874196) (lf 8855446076609772716176) (lf 1085498367919587504)) (node (lf 6375612431) (lf 4362592303) (lf 1794139) (lf 3195139)) (node (lf 100616656707719) (lf 47833655336967) (lf 140202699612375) (lf 3162467))) (node (node (lf 110512261111943) (lf 26941055115281) (lf 7449731087) (lf 7584194637)) (node (lf 117108525670533) (lf 105015777091751) (lf 1744981) (lf 2056419)) (node (lf 53330676293649) (lf 140200551866551) (lf 53332555817045) (lf 3244315)) (node (lf 22542538801160) (lf 127008023044231) (lf 1013431976714764496) (lf 85771570872336)))) (node (node (node (node (lf 2483101701) (lf 116558702215196) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 128106595147913) (lf 130307766132901)) (node (lf 3154239495) (lf 132504104607917) (lf 62128917192781) (lf 13503584177088541540430)) (node (lf 3959660571) (lf 4228341811) (lf 52232641470487) (lf 17114816731)) (node (lf 99517413531813) (lf 42336097181701) (lf 123709890928845) (lf 3227955))) (node (node (node (lf 1105927) (lf 131953610063926) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 5436448837) (lf 131407277777095)) (node (lf 1204243) (lf 12282405043) (lf 123709085556937) (lf 1974385)) (node (lf 51129237020685) (lf 532525) (lf 8191327264458147414166) (lf 140204578824415)) (node (lf 56628003282983) (lf 125908377247941) (lf 69825364451415) (lf 3162443))) (node (node (node (lf 13355901063) (lf 131956428636256) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 15906480269) (lf 132506789388489)) (node (lf 1220629) (lf 101167217918100) (lf 5704933395) (lf 1085497268139327664)) (node (lf 6375858199) (lf 69823216705591) (lf 8255168603) (lf 3326211)) (node (lf 127005875364007) (lf 12027664488512367419398) (lf 1144036915530088654) (lf 3342691))) (node (node (lf 110512261177481) (lf 35737416572945) (lf 14027448463) (lf 7315693613)) (node (lf 954848892909928580) (lf 7010591510958326464662) (lf 51132995510293) (lf 1859763)) (node (lf 123708011454621) (lf 1581121) (lf 51133398294557) (lf 3227941)) (node (lf 101716705222823) (lf 1035945575865442438) (lf 1013431976446263456) (lf 1376296)))) (node (node (node (node (lf 4630814725) (lf 126454307012636) (lf 4630814725) (lf 4630814725)) (lf 401453) (lf 7969930299079227113608) (lf 1044961022799544484)) (node (lf 113261375774854) (lf 132503030800529) (lf 53331750363153) (lf 140203907735783)) (node (lf 120407060603027) (lf 12550824091) (lf 51682885648406) (lf 8255283293)) (node (lf 125906229469349) (lf 55531042086981) (lf 1008927827197264028) (lf 3195197))) (node (node (node (lf 4764852231) (lf 117660629778496) (lf 4764852231) (lf 4764852231)) (lf 4228243495) (lf 7315497029) (lf 9076870068535266394310)) (node (lf 3422740499) (lf 12282388627) (lf 123709085556881) (lf 62129789829200)) (node (lf 990879889489084556) (lf 368669) (lf 9076798001593970114710) (lf 1148555360443678942)) (node (lf 56628540203047) (lf 954875284611965060) (lf 6376054863) (lf 3342667))) (node (node (node (lf 22541129293831) (lf 139653278580836) (lf 22541129293831) (lf 22541129293831)) (lf 1450033) (lf 6376005711) (lf 1080992019110461640)) (node (lf 46732801187861) (lf 1499191) (lf 12470404365078758055954) (lf 811091)) (node (lf 423372451980984334) (lf 8523341879) (lf 16846135515) (lf 3227913)) (node (lf 1035923583082487942) (lf 127007486189767) (lf 53332622934048) (lf 3211631))) (node (node (lf 42333143965709) (lf 91880723694654925561987088) (lf 16040845519) (lf 132507057627309)) (node (lf 47832446984211) (lf 9076653869361651826838) (lf 414377900465750036) (lf 17114783959)) (node (lf 123158188531868) (lf 106115691389089) (lf 53332555767837) (lf 3211559)) (node (lf 128105521160329) (lf 44535120453641) (lf 194620404039779) (lf 1638472))))) (node (node (node (node (node (lf 141838207991812) (lf 1884262) (lf 141838207991812) (lf 141838207991812)) (lf 8560118009301034123400) (lf 43985364631560) (lf 59930162520101)) (node (lf 112710479126669) (lf 106114751783057) (lf 62127843434569) (lf 69826572574823)) (node (lf 118209782145171) (lf 106115288703145) (lf 990910679573217476) (lf 2056315)) (node (lf 55528894308389) (lf 106115624272032) (lf 51132995575837) (lf 3195179))) (node (node (node (lf 10000375941) (lf 105565330604086) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 647245) (lf 61029808365607)) (node (lf 114910844559501) (lf 3691421747) (lf 101553901350691461298487312) (lf 140203773452495)) (node (lf 1286173) (lf 532539) (lf 122610110881991) (lf 2089087)) (node (lf 125906229436549) (lf 11953940565911115702276) (lf 6510338139) (lf 3227973))) (node (node (node (lf 10134560903) (lf 117661971955796) (lf 10134560903) (lf 10134560903)) (lf 4058562945784431820814) (lf 14832771277) (lf 9076870067985174806694)) (node (lf 12013707411) (lf 3557187605) (lf 132506252353681) (lf 132507192107217)) (node (lf 2214780943) (lf 35738356211759) (lf 119311374647496) (lf 9408965512754617893054)) (node (lf 100617059377319) (lf 56630151028807) (lf 123710025162959) (lf 3227987))) (node (node (lf 9740205138888510980100) (lf 62126769446959) (lf 5302181903) (lf 7584194661)) (node (lf 117108525670547) (lf 34088551858198) (lf 14430134419) (lf 2023651)) (node (lf 6509830161) (lf 106115691372719) (lf 16846119067) (lf 3277077)) (node (lf 26940786663433) (lf 127008023109831) (lf 123710025179297) (lf 3187075)))) (node (node (node (node (lf 9798992004) (lf 100066027552796) (lf 9798992004) (lf 9798992004)) (lf 163831125229612) (lf 128106595147973) (lf 59380406698020)) (node (lf 918828892453707908) (lf 97318390276241) (lf 53331750395977) (lf 69826572574767)) (node (lf 117659959222418) (lf 483379) (lf 990910679573102740) (lf 8523833435)) (node (lf 10773132750418941878276) (lf 1613893) (lf 123709890978005) (lf 3326251))) (node (node (node (lf 13221666949) (lf 123157516910646) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 1794255) (lf 60480052543526)) (node (lf 7674638256168252850316) (lf 3691405331) (lf 132506252353743) (lf 1080995317645164718)) (node (lf 2214830101) (lf 4362510381) (lf 122609976533143) (lf 69827176546366)) (node (lf 1368103) (lf 125908377215173) (lf 69825498701903) (lf 3227975))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 13758931085) (lf 132506789404873)) (node (lf 12013756563) (lf 101716973740181) (lf 1728595) (lf 8892402629997261095088)) (node (lf 6375858209) (lf 69823350956079) (lf 6376104027) (lf 3227907)) (node (lf 127005875314855) (lf 56629748359175) (lf 140202699579599) (lf 3195235))) (node (node (lf 92918464454789) (lf 62125695672361) (lf 4058707078566841466894) (lf 7584194605)) (node (lf 117110136348821) (lf 105015777091735) (lf 51132995625029) (lf 2056403)) (node (lf 10625756967207516209168) (lf 140200551833775) (lf 6510321755) (lf 3244321)) (node (lf 26391030841352) (lf 963883583378350214) (lf 8302034753247350751392) (lf 126453501706256)))) (node (node (node (node (lf 4630585349) (lf 117658213859356) (lf 4630585349) (lf 4630585349)) (lf 12483674284) (lf 119310502109321) (lf 128108474179749)) (node (lf 113811198713999) (lf 132503030833297) (lf 53331750395921) (lf 13503521126143398363182)) (node (lf 6107144219) (lf 8254906427) (lf 47834326425623) (lf 17114816699)) (node (lf 95119098552453) (lf 55531042054213) (lf 123709890928797) (lf 3309875))) (node (node (node (lf 1543577607) (lf 139650191573046) (lf 1543577607) (lf 1543577607)) (lf 4228259887) (lf 6241787981) (lf 131407277777063)) (node (lf 1543675923) (lf 12550840499) (lf 132505178579145) (lf 62129856946257)) (node (lf 720662262378037388) (lf 532509) (lf 9076798002144061571222) (lf 140204578824383)) (node (lf 30239321546759) (lf 117111747289221) (lf 6376087639) (lf 3195211))) (node (node (node (lf 13356032135) (lf 139653010145376) (lf 13356032135) (lf 13356032135)) (lf 16040583343) (lf 8707854109071898083468) (lf 132506789388457)) (node (lf 46731190509587) (lf 828761849185206420) (lf 6107619411) (lf 1007715)) (node (lf 6375858191) (lf 8523341883) (lf 8255135771) (lf 3350935)) (node (lf 127005338427527) (lf 12027736546106405347334) (lf 1843297) (lf 3178861))) (node (node (lf 756683911430455428) (lf 62126769446953) (lf 14966972615) (lf 13429734148748914294828)) (node (lf 1237015) (lf 9076653869361651925158) (lf 50583239802948) (lf 1728691)) (node (lf 123708011454609) (lf 4362592305) (lf 6241869853) (lf 3260709)) (node (lf 97318121824393) (lf 1646665) (lf 1013430876934635680) (lf 1474612)))) (node (node (node (node (lf 9463472261) (lf 100066832859176) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 8560226109437932765320) (lf 1062975421309026468)) (node (lf 26939175854089) (lf 132504104607889) (lf 62127843385361) (lf 132507192058063)) (node (lf 120409073885339) (lf 16845856923) (lf 47834259308566) (lf 1007725)) (node (lf 125905424130181) (lf 46734412128261) (lf 995415378645057692) (lf 3326269))) (node (node (node (lf 2617434119) (lf 123158187999296) (lf 2617434119) (lf 2617434119)) (lf 3154436111) (lf 5167947789) (lf 9076870068535266394278)) (node (lf 5570224147) (lf 12550824083) (lf 132505178579089) (lf 62129789829168)) (node (lf 990878240020267148) (lf 11658630516849915559964) (lf 123709622509781) (lf 1148555360443678910)) (node (lf 56628540137479) (lf 1026932878649892996) (lf 8523604055) (lf 3178833))) (node (node (node (lf 40134925950983) (lf 131956831289446) (lf 40134925950983) (lf 40134925950983)) (lf 35737416622121) (lf 7449747535) (lf 1049465172316979368)) (node (lf 46732801122309) (lf 34638307680295) (lf 14430150867) (lf 811059)) (node (lf 1318945) (lf 8523341871) (lf 14832853147) (lf 3326217)) (node (lf 1035927981531652230) (lf 113812943986823) (lf 436900847076114464) (lf 3285391))) (node (node (lf 9887797121271134789636) (lf 91882494582086001678942224) (lf 16040714383) (lf 130307497500845)) (node (lf 3691175943) (lf 9076653868811560468630) (lf 50583239688212) (lf 17114783927)) (node (lf 1351717) (lf 106115691323553) (lf 6510321741) (lf 3227943)) (node (lf 6789194545579406164104) (lf 44535120437257) (lf 15504023779) (lf 1736788))))) (node (node (node (node (node (lf 1106053) (lf 1966192) (lf 1106053) (lf 1106053)) (lf 8560118009301034107016) (lf 43985364615176) (lf 55531981545509)) (node (lf 112710479093893) (lf 132504104607919) (lf 44535523123217) (lf 62129856897103)) (node (lf 118209782145159) (lf 101717040857256) (lf 990910679573217428) (lf 1040507)) (node (lf 55528088969221) (lf 106115624206496) (lf 6241820701) (lf 3244331))) (node (node (node (lf 11074117765) (lf 109963377180726) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 181425459019852) (lf 56631493189671)) (node (lf 6493974569610265067656) (lf 3959857203) (lf 123709085573321) (lf 140203773452463)) (node (lf 2214830107) (lf 3959857181) (lf 122610110881943) (lf 69827243532351)) (node (lf 810742502202318980) (lf 117111747322053) (lf 53332690001999) (lf 3293509))) (node (node (node (lf 11208302727) (lf 125358553464916) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 15906513101) (lf 132506789404901)) (node (lf 14161191059) (lf 29140480991253) (lf 8855378520966094717072) (lf 132507192074449)) (node (lf 4228128791) (lf 4362592311) (lf 123159866687688) (lf 3162371)) (node (lf 96218610196615) (lf 43435608825863) (lf 140202833862871) (lf 3178845))) (node (node (lf 92918464454791) (lf 62125695688721) (lf 7449862223) (lf 62129722662989)) (node (lf 117110136283283) (lf 30239925518358) (lf 14698569875) (lf 2023635)) (node (lf 6510092321) (lf 140200686117047) (lf 9224371956933029675162) (lf 3293461)) (node (lf 26940786647049) (lf 118211393151111) (lf 123709890961617) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 105563585773596) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 119311039013063) (lf 55531914428452)) (node (lf 1140973575) (lf 132503030833321) (lf 62127843418185) (lf 69826438291535)) (node (lf 117659959222406) (lf 483355) (lf 1761367) (lf 8523833403)) (node (lf 10773348923201055662084) (lf 46734412161093) (lf 123709890977949) (lf 3178801))) (node (node (node (lf 13221798021) (lf 125356540198966) (lf 13221798021) (lf 13221798021)) (lf 1062946280693858444) (lf 14631420108) (lf 56631426072614)) (node (lf 7674638256168252850312) (lf 3959840787) (lf 123709085573265) (lf 1144046262788145326)) (node (lf 51129505521685) (lf 532533) (lf 135804653068439) (lf 69827176415294)) (node (lf 30239724216359) (lf 117111478853765) (lf 6510338127) (lf 3293511))) (node (node (node (lf 13355835527) (lf 139652339056726) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 15906611405) (lf 132506789404841)) (node (lf 14161240211) (lf 101716973625493) (lf 5839167571) (lf 1085498367919390896)) (node (lf 4228079639) (lf 8523358271) (lf 8255152219) (lf 3252619)) (node (lf 127004935774343) (lf 56630687948871) (lf 1144037465621479638) (lf 3228003))) (node (node (lf 110510650499205) (lf 35737416605713) (lf 14027448519) (lf 62129722466349)) (node (lf 117110136283269) (lf 101717107859607) (lf 51132995624981) (lf 2056371)) (node (lf 106113677893777) (lf 864796144299327662) (lf 53332555816989) (lf 3178789)) (node (lf 26391030824968) (lf 1035941177416278150) (lf 1013431976714764448) (lf 131951059927056)))) (node (node (node (node (lf 2483200005) (lf 123155772080156) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 128107668971721) (lf 1062977070778040516)) (node (lf 95667176464518) (lf 106114751733905) (lf 62127843418129) (lf 13503584177088541343790)) (node (lf 10404369013426366930962) (lf 12819325083) (lf 52232641372183) (lf 16846119099)) (node (lf 125905692598437) (lf 46734143692805) (lf 123709890863261) (lf 3326259))) (node (node (node (lf 2617319431) (lf 109964048269376) (lf 2617319431) (lf 2617319431)) (lf 3288719375) (lf 7315529805) (lf 128108608413863)) (node (lf 3422724115) (lf 12148170899) (lf 114912724066449) (lf 62129856716849)) (node (lf 8117288054694580748428) (lf 434221) (lf 9076770979996205891734) (lf 140204578693311)) (node (lf 56628540153895) (lf 125907840311429) (lf 8523604059) (lf 3244363))) (node (node (node (lf 7305658333200028598407) (lf 126459138850916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040452239) (lf 1695823) (lf 128108474212521)) (node (lf 46732801122323) (lf 99517749035156) (lf 5839151123) (lf 1007699)) (node (lf 279240770828025870) (lf 4228309039) (lf 4501428942933745877018) (lf 3178761)) (node (lf 127005875298439) (lf 12027736550504854511622) (lf 53332622934096) (lf 3309933))) (node (node (lf 900799099506311300) (lf 62125695639569) (lf 16040714439) (lf 132507057823949)) (node (lf 3691175955) (lf 9076653869361651925142) (lf 50583239802900) (lf 1126035161941164210)) (node (lf 105563922071696) (lf 4362477601) (lf 53332555767885) (lf 3309861)) (node (lf 101716168335497) (lf 44535120453701) (lf 1859683) (lf 1490998)))) (node (node (node (node (lf 10000343173) (lf 116559507521576) (lf 10000343173) (lf 10000343173)) (lf 368677) (lf 8560262138234951729288) (lf 1062977070777794724)) (node (lf 26940249612297) (lf 8855301943827497320616) (lf 62128917192721) (lf 132507192058031)) (node (lf 119857237680274) (lf 1126004372998078618) (lf 51682885550102) (lf 1007709)) (node (lf 99517413499013) (lf 55531042021381) (lf 1826911) (lf 3277119))) (node (node (node (lf 4764917767) (lf 125357211287616) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 7315628109) (lf 8781695141208057757862)) (node (lf 3025491222364862709779) (lf 837769598330101906) (lf 132506252353737) (lf 62129789599792)) (node (lf 990879889489035404) (lf 1564735) (lf 119311441764553) (lf 1148555360443547838)) (node (lf 10846928735012546469894) (lf 1026937276964839556) (lf 8523604047) (lf 3211601))) (node (node (node (lf 40134925950981) (lf 139653412798566) (lf 40134925950981) (lf 40134925950981)) (lf 26941189333009) (lf 5436465167) (lf 1080992019110232232)) (node (lf 10182836931262867980292) (lf 34638307680279) (lf 14698586323) (lf 679987)) (node (lf 4362346525) (lf 96114251527134608856891438) (lf 16846151899) (lf 3244301)) (node (lf 1384489) (lf 127008023060679) (lf 53332622835744) (lf 3309935))) (node (node (lf 86321394720901) (lf 91882494649641645491191824) (lf 8781650092566125265038) (lf 131957301805228)) (node (lf 5838659591) (lf 106115288719541) (lf 119311307530389) (lf 16577781975)) (node (lf 29140078370853) (lf 106115288670369) (lf 53332555702301) (lf 3309863)) (node (lf 8560118009301034123428) (lf 43985364631620) (lf 15436906723) (lf 1753174))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1462431c3c90a31 0xbea432c3cf0b4e 0xb62179c2f30dd2 0xbda0cfc0e9033e) (w 0x66416c42fb8566 0x1c1c397486781d2 0x146a435c35b10d3 0x1b5c27a486d899e)) (q (w 0xda410a486f8e46 0x1b5c397436386c6 0x1bec2e6853090e3 0x18bc36e82e690e7) (w 0x21de1e4851e90eb 0x18f243cc5b110d5 0x1cea43dc6e90de6 0xb9243ec6e70dda))) (q (q (w 0x1b7c28d487f8db2 0x220e15282e49103 0x133c27b48858202 0x222637d8534910f) (w 0x222e16b81f905a5 0x14ce29986e70a71 0x142229cc5c507b2 0x18aa446c0ef075e)) (q (w 0x1f9c3da488f8bf2 0x224e36d860e9123 0x1fdc3f983030ff1 0x1bfc0e68640912b) (w 0xf7c320489787be 0x1fec44b87f29133 0x19443fb88050ffe 0x225e40287fb0fe6)))) (q (q (q (w 0x1caa44dc3df0a6d 0xa94165489d8e0e 0x228636b872a913f 0xc143fc48a38a32) (w 0xe9c28248a58fe6 0x22a6383872c914f 0x1cba455c3e10a65 0x171c45548ad8692)) (q (w 0x4c008889e9157 0x90411e82e2915f 0x22c61d3850c8483 0x1ee2459c33f06f1) (w 0x834213878b0f92 0x22de3518214916b 0xb4a45cc1cb05f1 0x22f607388bb856e))) (q (q (w 0x11ae232846b1145 0xb62451c3e10019 0x1d543c648bf8326 0x1374283478d841a) (w 0x230e37e82f69183 0x231620f84430841 0x1432463c2250429 0x23261d3859901ca)) (q (w 0x190a465c2bb0019 0xbca466c1cd0e02 0xdac10a48cf838a 0x234e332880291a3) (w 0x1cba46ac5f90c1d 0x1bd417c48d78e1a 0x1b7c27c48d98dce 0x1e2e3c5820c91b7))))) (q (q (q (q (w 0x159a46ec4770d61 0xbe208dc4e70236 0xacc16948df8e06 0x196414c820491c3) (w 0x23962ad86f691c7 0x29a473c5991161 0x1bb43a248e980fe 0x23b61d6861a91d7)) (q (w 0x1f6a477c7170ded 0x224634a84271122 0xde2478c17d03d1 0x1843f448f3869e) (w 0x23de3f1874c91eb 0x19fa47cc0050f0e 0x23ee30b861b0456 0x109c00288f70f6d))) (q (q (w 0x23f62be85d691ef 0x1eda47fc3b911f5 0x16a428c49018fc6 0x241615282e29207) (w 0x1d4a483c0850151 0xadc06847538eaa 0x242636d860a8eab 0xae437b490b89ea)) (q (w 0x22ee07188ba921b 0x852487c18503d1 0x1c1c39149118572 0x24561a489049227) (w 0xe1248bc1850c1d 0xe5441b491986c2 0x5741c3491b907e 0x20bc3328832923b)))) (q (q (q (w 0x11bc33d842e923f 0x1b22490c6d10d96 0x1a04491c6d1044e 0x1c5410a49258d92) (w 0x24a624f85de924f 0x1c8a495c39509e9 0x1d34002492d8cc6 0x91c1c1474d8e9e)) (q (w 0x1b7c27b474f849e 0x91c1c3492f8596 0x111c3404931849e 0x23ba499c6cb0da2) (w 0x1e343f0493589c6 0x24e621d8722926f 0xbda49dc25b06f1 0x13f249ec1d31222))) (q (q (w 0xacc168493f81a6 0x250e24c84049283 0x250247cc8f90419 0x12641ff49458342) (w 0x1e1e3c3820c928f 0x1c8a4a4c6dd05c5 0x182a4a5c4f70dae 0x1edc213494d8daa)) (q (w 0x253e1ca83fe8f6f 0xb2a4a8c67d0c31 0x8403c495391b6 0x33606682be92ab) (w 0x13e24abc083045d 0x1b643974959871a 0x25762bb84f492b7 0x1d1e3a487470009)))))) (q (q (q (q (q (w 0x147a3a4c57b0bb5 0x167c2ed495f81ea 0x258e15c831e92c3 0xb9a4b2c34705d1) (w 0xee430d4967854a 0x25ae36f851c92d3 0x2b24b6c6650e45 0xa54056496f8106)) (q (w 0x25ce1dc850c92e3 0x25d627082bb0ded 0x176a4bbc3471209 0x137429a497982c2) (w 0xc7418d86f692f7 0x25fe1c6850c92fb 0x14224c0c0210845 0xd3c397498389ba))) (q (q (w 0x1b7430649858b7a 0x111c36549878596 0x94404d49898da2 0x263636d862a9317) (w 0xa441b1498f8a3a 0x1caa4c8c3850716 0x161c27b49938d0a 0x44c08a88b4932b)) (q (w 0xa4c361822e8227 0xd841b28214932f 0x24003810a9333 0x2676041813e9337) (w 0x14c24cfc6a70429 0x170429849a18b8a 0x139429b49a389c6 0x4fa4d2c703020a)))) (q (q (q (w 0x171c39f49a782e6 0x18b24d4c70306ce 0x5cc1c549ab8bf2 0x14c02a82f8935b) (w 0x26c60be82d8935f 0x1aba4d9c59d0bd5 0x1a4445a49b588ee 0x1b6c31749b78d1e)) (q (w 0x26ee2fe863c9373 0x8524dec5bd10d5 0xe2c14982871232 0x26fe36a862a9233) (w 0x17ca4e0c4b30be9 0x17ba4e1c4ad0b8a 0x19124e2c5c10b1e 0x1a0c39d49c78782))) (q (q (w 0x272e33286109393 0x2736030849d080d 0xbd24e7c2470711 0xf2431749d183a6) (w 0x1a0c31549d38bf2 0x275e4dc851c93ab 0x21a24ecc3610429 0xd9c17a49db8b7a)) (q (w 0x14f44bd49dd8dfa 0x7c01082d892f7 0x278606989b093bf 0x26e61e489b90a31) (w 0x7624f1c587110d 0xbc612782f100a2 0x231a4f2c3c90a39 0x12432042498492))))) (q (q (q (q (w 0x279e2cf8868918f 0x21b24f4c6851139 0x1bac39e49eb8b7a 0xb424f6c6f90c8a) (w 0x1be432049ef8de6 0x27ce37982d493e3 0x14ca3a9c7530009 0x171c29949f58b82)) (q (w 0x191c37f864093ef 0x18420349f98bfa 0x27f619f838493f7 0xbd24ffc49d0d81) (w 0xbe24e7c365139e 0xf243184a0183ae 0x23461b688d09407 0xbd2502c1a505a9))) (q (q (w 0x1c044e84a0784a6 0x282638082fa93a3 0x21a2505c3e30841 0x171c4444a0d867e) (w 0x283e34286bc9113 0x1fba508c6830e89 0x4fa3f7c27504e6 0x17e43174a13804e)) (q (w 0x285e3838984942b 0x28663f48277100d 0x286e1b386fd05f5 0x29a50ec9270e79) (w 0x43250fc047009a 0x3ca086c10f0016 0x1fa2079c00b000e 0xea430b410f893a)))) (q (q (q (w 0x36c4ca4a218cee 0x2896377873c9447 0x2032513c5fd0c75 0x1a8c4934a29866a) (w 0x1cfa515c7430e7e 0x1b6438282e5067e 0x109c48087a4945b 0x19ac517c3a31203)) (q (w 0xa4c1c54a318cca 0x28d6375861c9467 0x1d063a086e30e85 0x1d0e01382290351) (w 0x14e24c5c04d1315 0xc6c06645398a82 0xc6e17f8a1a819b 0x2592455c5411155))) (q (q (w 0x1c0449e49658202 0x11ae2dc846a927b 0x1250dc58112f1 0x1d2c00247518ea2) (w 0x1d2e3c1820c800b 0x8323c1c7850419 0x1e4c158420d8f12 0x1e263ca82b08f0b)) (q (w 0x109a158c7970561 0x1ed421347938f66 0x1e5e3dc84268f2b 0x136a213c7bb084d) (w 0x1f3c2fd44db8f8a 0x1ed63e985fa8f67 0x17ea3dcc7cd0bf5 0x1f2c2fd47bb8fa2))))))) (q (q (q (q (q (q (w 0x1d2e3f2874a8bf7 0x17ea3c9c7e50f25 0x1f9c3b845fb8fca 0x1e6e3f3879a8ee3) (w 0x1e0a002c7e70009 0x1f9c3ca47838fce 0x1ee63f387b88f2b 0x1d8a3adc7e30eb5)) (q (w 0x1f8c3b947638fc6 0x1df63f1877c8ee7 0x1eb23d2c7e30f49 0x1f8c3c247ad8fc6) (w 0x136e3f184da8f0b 0x1dd23d9c7e30f65 0x1f7410647758fba 0x1d9e3e48766841b))) (q (q (w 0x1eba3d3c7c90f4d 0x1f243e047af8f92 0x1d463e487508f83 0x1de23cbc7c90f2d) (w 0x1e843c047798f42 0x1d763d0875c8f03 0x1e723b4c7a10ed1 0x1e84158479d8f42)) (q (w 0x1e8649e82f28563 0x10ba3e2c185130d 0xd1c44247c98d42 0x1f360c286108f97) (w 0x108a3e7c5c9085d 0x1f4632984bf0762 0xd1c3e9c10105c9 0x1f8e38086408fbb)))) (q (q (q (w 0x12e436447e5839a 0x170c3e747e78cee 0x24f61ad88848f9f 0x230a4c3c6ef05a5) (w 0x19642104a3791a2 0xf2c3a64a39897e 0x28ee28d851f09ae 0xe4403d84910881)) (q (w 0x1e5a51ec6710b12 0xb5251fc5bb0b6a 0x12b42f54a418332 0xa444ec4a438b92) (w 0x27661c58385050a 0xe82522c02b05a1 0x1d0c09f4a478f46 0x1b543914a4985b2))) (q (q (w 0x134447b4a4b8c1a 0x12642034a4d89a6 0x294624985e0949f 0x1b6c16c817d0c1d) (w 0x294e27e84f501a6 0x29560d981b911f1 0x295e0be81ad03d1 0x296614882850429)) (q (w 0x235a52dc33f0701 0x124c21348d78b46 0x1c342ab4a5d8912 0x2986071800c94bf) (w 0x176a531c1b71355 0x15be2b78a658b4a 0x13da533c43b09f9 0xab41724a6989a2))))) (q (q (q (q (w 0x29b62b58a6494d7 0x70c0f44a6f94ba 0x29ce17f894094e3 0xb5a53ac6df05c9) (w 0x15dc5284a7782fa 0x29ee1a3837894f3 0x1cc253ec1b70c5d 0x141a53fc35b0b62)) (q (w 0xf644394a8181da 0x2a1607785069507 0x2c2543c1b505cd 0xbda544c07f00de) (w 0xd543974a8b85fe 0x2a3e38785b1151b 0x2a4640883df1035 0x182a549c1230275))) (q (q (w 0x1e6419e4a958cca 0x2a5e18887998e96 0x2a6633285791495 0x177a537ca6f0bc1) (w 0x2a7652e8a9b8b5e 0x1c8a54fc70914b9 0xcfc1c34a97952e 0x113401483bc9543)) (q (w 0x2a8e076813f0a16 0xde2552c2ab0dc1 0x1bec3a24aa78696 0x1a240d9862c9553) (w 0x8d411c872c9557 0x8d411c8730955b 0xb5c1598308955f 0x1d2c3c74ab185b2)))) (q (q (q (w 0x643084ab384fe 0x2ade3c987bc956b 0xf7c2984ab98946 0xbfc1694abb8dfe) (w 0x14fc29a4abd8566 0xd9c1c14abf89ba 0x4140064ac185fe 0xba2562c1071587)) (q (w 0x1b82563c2350466 0x8d41714ac9861a 0x2b362fc86e09597 0x2b3e338839b1215) (w 0x19c4219894d0e45 0x2b4e01f862e95a3 0x2b5611c82331355 0x18aa56bc5f90c19))) (q (q (w 0x2b4a56cc46108ce 0xcfc1714ad3807a 0x2b7634d86d095b7 0x56a56fc5f90c15) (w 0x61c55a4ae1822e 0x10e421f8610956b 0x2b963c687d895c7 0x2b9e1a1870f0e5d)) (q (w 0x18ea574c69b0e81 0x1a6c3268aeb87be 0x2bbe2fc8ad295db 0x1842578c4dd0a15) (w 0x18143704af38ce6 0xacc54546058e36 0x2bd624184049517 0x184257bc02f0019)))))) (q (q (q (q (q (w 0x8dc5704af98e42 0x2bee00b81ea95c3 0x2a2a57ec5b110d1 0x3bc0064aff8e06) (w 0x1374076850a9603 0x2c162cf85329607 0x242a583c1530bb5 0x2c12584c433086e)) (q (w 0x1cb2582c0f50782 0x11242cd4b0b8e1e 0x10dc4374b0d8a12 0x1f5c33a4b0f8866) (w 0x1f8434a4b118f2e 0x1d14178853a9627 0x2c5e33186d2962b 0x176a58cc33311f1))) (q (q (w 0x9a43c54b1b8af2 0xd341bc4b1d84ba 0x1a7c0e9863c963f 0x2b041498a2a9643) (w 0x2aa560c6fd06ce 0x1bc431d4b238136 0x19341ef869b0a76 0x2c9e2a48534964b)) (q (w 0x14da594c6eb0e89 0x2cae38183e1020e 0x155a596cae71169 0x134427a4b2f8252) (w 0x2cce1b18a2a9663 0xa4c14383631439 0x2cd60768abc943b 0x18ba59bc6710e45)))) (q (q (q (w 0x6dc2fc8a6308c6 0x193434d89889673 0x2aea59dc69b143a 0x108255dc53f09ba) (w 0x2cfe3268b3d87be 0x141c28484490779 0x14c402981089683 0x2d162c085da9687)) (q (w 0x2d1e2d685a30f2d 0x1af25a4c6830e61 0x19943604b4b8d32 0x2d3e23b8744969b) (w 0x8525a8c4950bc1 0xb525a9c293050e 0xf0429d4b558dde 0x19025acc0f516af))) (q (q (w 0x242a5adc53b0de2 0x10ba485c5790cca 0x1d0c09a4b5d87b2 0x13744464b5f85ae) (w 0x2d8e1d5842296c3 0x2c025b2c7090e45 0x8c20c4b0181ce 0xefc20c4b678842)) (q (w 0x2dae073850896d3 0x1ab2522ca4505a5 0x11420d4b6d84aa 0x14cc07a82e896df) (w 0xeac25b841a96e3 0x156c38c4b7380de 0xf84083853296eb 0x2de6272800c96ef))))) (q (q (q (q (w 0x4fa5bdc6a11249 0x1a8c39e4b7d810a 0x2e0607682d296ff 0x2e0e3a186f505ad) (w 0x177a5c2c4710d5d 0x2e1e24183ff08c2 0xde2553c263154d 0xde25c4c347158e)) (q (w 0x19c43054b8b95aa 0x120c54d4b8d8722 0x2b6656c85de971f 0x206a5c8c04107a5) (w 0x1e9c3eb4b93866a 0x20625cac6750746 0x6ec1714b97866a 0x6f41734b99868a))) (q (q (w 0x117422c862a9737 0x1a5a56ccad9173b 0xd2c5c54b9f8fb6 0x2bc00e80ac9717) (w 0x2e8e34d86cc9743 0x6325d2c5cb0a61 0x1bec5764ba78442 0x2ea623b83ee95db)) (q (w 0x163421746338c66 0x14145d6c5931757 0x11d429683ec975f 0x3240914bb180a6) (w 0x2bc00e808c9767 0x3d4179401d815a 0x2ede25385f2976b 0xe125dcc47507e5)))) (q (q (q (w 0xe545294bbb86ce 0x28063808a0094a7 0x2ef637c869b1439 0x231a5dfc3950805) (w 0x19dc36948c7808e 0x2f0e2d88a1a9783 0x18aa5e2c4990bbd 0xe125e3c687078a)) (q (w 0x2f26519838586c6 0x21b24b0c15d12c1 0x4044364bcb8b56 0x2f3e1e483fe979b) (w 0x2f463a387a30745 0x2f125e9c4790135 0xbd25eac1610b62 0x68430c4bd790f6))) (q (q (w 0x12642eb4bd98cf2 0x2f762d585de97b7 0x17f430c4bdf82ce 0x120c3b4842697c3) (w 0x281e12a8a0697c7 0x27725f2c4dd0a6d 0x28960e986a7144a 0x1caa5f3c05103b5)) (q (w 0x11ac2364be98d16 0x11b634583c308d7 0x2fae0c687730f6d 0x249a5f6c4dd0a09) (w 0x23443a0873f140e 0x150c1d6850497df 0x230629e88c097e3 0x76a5f9c3610491)))))))) (q (q (q (q (q (q (q (w 0x2fde1798bf5848e 0x1b4a5f9cbf31281 0x3a45024bf9897e 0x2ff61ca84fc97f7) (w 0x176a530c0e914c1 0x17ca5ffc56d0b42 0x13da600c541097e 0x1bda601c54d0aa2)) (q (w 0xb42834c058bfa 0xadc57b4c078a0a 0x1b82604c2d905a6 0x5944944c0b854a) (w 0x16042d589789253 0x303e0648108981b 0x304625f85410bd5 0x304e07583af0a19))) (q (q (w 0x18ea60ac4c50be1 0x1be43528c1787b6 0x1be434d873a9833 0x21e043813e9837) (w 0x30762e284a70bd9 0x1d0260fc6ff15d5 0x308e3508c218b92 0x69a612c6ff0a6d)) (q (w 0x1a943224c278456 0x226e37f889a9853 0x30ae0cd830505b1 0x2da2616c3ad0a11) (w 0x11242844b6996ce 0x2c342834c2f8a0e 0x30c60b385da961b 0x1cfa619c27306f1)))) (q (q (q (w 0x22b218ec31d062e 0x5cc2f84c358e0e 0x14c40298534986f 0x30ee0b383789873) (w 0x2db439f4c3d868e 0x12a42114b6d8e76 0x310624085d6987f 0x310e37186ed1871)) (q (w 0x29ee0b1827914f5 0x22a2622c4b30bd9 0x31261ad8c478d0a 0x141a625c3ad0a19) (w 0x8b433f4c4d89c2 0x31462708c2c989f 0x314e2e187130acd 0x190a62ac0f505c9))) (q (q (w 0xb9262bc6ff07be 0x1afa62cc2a50692 0x30e262dc279093a 0x9d435f4c5d89c6) (w 0x318604280b098bf 0x1062631c4a90da1 0xf642548653075a 0x19760ef865c98cb)) (q (w 0x14c2633c6a10da1 0x73c1014c6987de 0x31b62bc84f498d7 0xbf25f6c3ad17d9) (w 0x138c29a4c6f867e 0x186c613861698e3 0x12fc2114c278de2 0x31d62d5851898e7))))) (q (q (q (q (w 0x1a5a63bc70305f9 0x73417c4c79847e 0x31f615982d498f7 0x1dfa63fc77d0385) (w 0xb4a640c4a50f82 0x66c63e4c838602 0x12b45bd4c7d8602 0x22041734b7b8852)) (q (w 0x14d41f58b78990b 0x4da5bcc6ff0a66 0x1aba09bc597010a 0x1c0417a4c87849a) (w 0x322e267851c9913 0x108c23b804907e5 0x140c1df4c8d8832 0x1be431d4c8f805a))) (q (q (w 0x10fc2a684269923 0x2436380890c887f 0x324e34d86f90c85 0x32561a983591169) (w 0x18ac317823f037d 0x1f962fe87e4992f 0x326606b80dd0ea5 0x326e27080e70ea9)) (q (w 0x327625384b3085d 0xafa64fc88105c9 0x2e9215fc0c5059a 0x177a166c6fb09c6) (w 0x18725d2c49b02ca 0x192c3f24ca18cfa 0x229e2c988a68fcb 0x1dcc0818a87031d)))) (q (q (q (w 0x328e3c587870ea2 0x329612b847d0d59 0x40c17380410a39 0x32a622c83d4994f) (w 0x2902655c4430d99 0x41c45c4cad81de 0x2d8629f8b609173 0x32be0cc801f0405)) (q (w 0x26ea658c6651495 0x228428d49bb83a6 0x2bb62fe8aec9143 0x30b2659c6f505a9) (w 0x19265ac4dd0a7e 0x17f45754cb78eba 0x32e621d83fe95d7 0x32ee341859f0e81))) (q (q (w 0x14ea65ec44b0775 0x33063a28cbf8dda 0x330e38385a90e55 0x175a662c69b1265) (w 0x1a0c35d4cc787ee 0x332e1d6850a9993 0x81a631c6a118c5 0x111c30b4ccd832a)) (q (w 0x334615c82f4999f 0x26ea669c6ed0a15 0x13142f949bb8e02 0x335e069889e99ab) (w 0x33660b884c11511 0x323a627c453189d 0x14fc5f64c8f8892 0x30762a08c1c97db)))))) (q (q (q (q (q (w 0x4da45cc7031171 0x14fc632413782e2 0x2c9637d8b2498cb 0x2a9a567c583159d) (w 0xbfc48c4aa782c6 0x2cee37c8b3a99b7 0x289259bc435166d 0x1bec58a4a258e02)) (q (w 0x11b62dc846c962b 0x1cfa5f7c6fd17dd 0x10a42644cdd8df2 0x10b42e844c98996) (w 0x1b9432144cb8b9e 0x10d458445cf8c7e 0x18fe1b68a248ba3 0x2c3a321c43515a1))) (q (q (w 0x12142364a258b06 0x2b460c2889e88db 0x2c26224844d0275 0x109a587c19314e5) (w 0x245a2b5c56b0aee 0x23d43fd49178bf2 0x2d456988f891eb 0x7a416582350616)) (q (w 0x6dc152890505ce 0x337c10d81e899bf 0x2b540f44cdf836e 0x337c00882ca99c3) (w 0x1b8266fc1eb054a 0xb7c3a98ce38f6a 0x21a41e583c901f6 0xb2a672c5190a36)))) (q (q (q (w 0x6dc173418b8316 0x33a62ff86f699cf 0x17bc2f884bf0a89 0xc2c18682e299d7) (w 0x25264a4862c99db 0xef2677c239046a 0x33c6617802f0c2a 0x17e4679c3c90c55)) (q (w 0x12fc2a185ea99eb 0x33e636d84f699ef 0x150c2ca81730be9 0x102c2834cfb897e) (w 0x14ea67ecb010a16 0x13d267fc6fb09c6 0x2f44680c4270ae2 0xab41734d038ea6))) (q (q (w 0x24e427a4d0581f6 0x6458c4d078b06 0x1a6258cc4f709ea 0x1d8406f4d09847e) (w 0x8640c84d0b8e8e 0x9b413584a49a1b 0x126c0b485e09a1f 0x16ac4274d118b02)) (q (w 0x16ac5e24d138b62 0x183436d851a9a2b 0x346635385ce9a2f 0x1fae0b081650fd5) (w 0x267e37c899f0c89 0x342a68dc5790bad 0x293268ec0fb0206 0x19ac27b84fd072e))))) (q (q (q (q (w 0x171c29d4d1f8e42 0x165c2f84d218df6 0x8fc35f4d238972 0x1b5c5f44d258466) (w 0x129c2e485f097d3 0xc0c0e689dc9a4f 0x320e1598c829a53 0x34ae02880550a65)) (q (w 0x34b602280490a65 0x34be37f83df1345 0x34c638685b30e55 0x22d2699c7b107a9) (w 0x10ba69ac5b30b72 0x34e625d8d37895e 0x176a69dc6f10a15 0x22d269ec5df086a))) (q (q (w 0xe443054d3f8906 0x1dfc0e04391916a 0x19245754d418ea2 0x2ae413788b495d7) (w 0x351664c84269a87 0xac01381230279 0x8943664d478012 0x1d1c3ab4d498456)) (q (w 0x35363a887769a97 0x1d343c5876b15c1 0x1df40df4ae18ea2 0x126435f41bf8f0e) (w 0x354622c88f69a9f 0x277c6a9c2b70019 0x5bc1c34d5585a2 0xb9c36e862c9aaf)))) (q (q (q (w 0x1fc26adc1b71ab3 0x298c402497992f2 0xd9c44287f69abb 0xd644824d5f867e) (w 0x41429a4d618376 0xb2a6b1c4e50e06 0x18744014d65830a 0x359e37986630cca)) (q (w 0x43e403810f0ff5 0x162a6b4c22d027d 0x131a6b5c7930f8e 0x131e23783ef0d36) (w 0x1aea6b6c227070d 0x35be345872b08b6 0xe5427c82c90c21 0xf2c64c87b49ae3))) (q (q (w 0xc044a04d738792 0x35de05a8d0a9aeb 0x35e62d385a10f6d 0x24426bdc2390d29) (w 0x35f61798a37038a 0x23da6bfc8d10e89 0x1c0463d4d81871e 0x360e2bc8c3098f7)) (q (w 0xebc286801f0835 0x32b61808cac9b0b 0x13da4e3c1ad138d 0x1241f64d878af2) (w 0x362e323863c9b13 0x363631e80550c75 0x363e3db87ad07a9 0xb8a6c8c1b713a5))))))) (q (q (q (q (q (q (w 0x6dc17146258c4a 0x36560db81ec9b27 0x17826c9c2a51b25 0x16dc4db4d9782ca) (w 0x22d26ccc72d10d2 0xd6c1744d9b8cda 0xbd45f382f69b3b 0x367e0ba85f497cf)) (q (w 0x34ca6d0c6f90e79 0xf044af4d338ea6 0x1c04322895f85fa 0x369626b86e09b47) (w 0x146a6d3c59f10d5 0x40428f4da981f6 0xb4061800c9b57 0x36b62ca85f08187))) (q (q (w 0xba26d7c95b05c5 0x59c5e24db18292 0x109c07c87529b67 0x36de15982f49b6b) (w 0x36e610f82230c19 0x36ee190832d0f19 0x9609d80250271 0x36f61e987530f61)) (q (w 0x36fe19283331169 0x275a6a5cd4b00c9 0x1e1a4ebc3d10206 0x370e0c68dc18ee6) (w 0x371638485710e45 0x36ba6e3c6e905a1 0xcfc5da4dc98b3e 0x11c0fa81da976b)))) (q (q (q (w 0x372e49b869683eb 0x22d26e6c05507dd 0x61456b4dcf8d12 0x15b44db4dd18cca) (w 0x37562d485d69ba7 0x375e33486671169 0x14ca6ecc04f07dd 0x15e45294ddb8a7a)) (q (w 0x183c5d3860a9bbb 0x16b4347872a974f 0x37862b88b309bbf 0x18a40f54de3872a) (w 0x2ade55b84a49bcb 0x379e0c3839f0c1d 0x37a60dc83d11429 0x22a26f5c3431615))) (q (q (w 0x37be45a8ded8616 0x1c8a6f8c2ad0dc1 0xcac6b54df38b06 0x13042f64df5916a) (w 0x37de0da874c8bdb 0x6dc6424df98f0e 0x1c242a687229bf7 0x37fe34687869bfb)) (q (w 0x22d2700c30105f5 0x443a64e038436 0x17e41ca8a949c0b 0x15de2bb85e09c0f) (w 0x1aea704c7830ef5 0x382e3358723086a 0x22d2704ce090381 0xd0c3c54e0d9c16))))) (q (q (q (q (w 0x133c6834e0f869a 0x25ce07589729c23 0x18b2709c4c50d9d 0x1a144c98e158daa) (w 0x385e22e88b49327 0x342a70cc56d1169 0x22043ee4e1b836a 0x2d42440c5ab0202)) (q (w 0x4045e54b518afa 0x3876081874c9797 0x275a70fc1011909 0x90c3164e21837a) (w 0x122c45a4e238476 0x17e466f4e25954e 0xe544494cdf830a 0x389e0b58c329127))) (q (q (w 0x1afa714c0dd0e99 0x1040f64e2b88c6 0x38aa716c3d50072 0x116c35f4e2f88b2) (w 0x21a44044e3188ce 0xc943468d349c67 0x10e471988091152 0x38ce26784f709f2)) (q (w 0x35da707c3311c1d 0x21b428c8e35807e 0x19a469a4e37899e 0x1ca435f86bd0ba2) (w 0x322a1a1c343069a 0x1eb406f8e2d016a 0x174621387b70ed2 0x12645c18703dd)))) (q (q (q (w 0xfc71687ab01f2 0xe7c43685191c5e 0x38ca717c4cf09f2 0x9d440483430666) (w 0x1c9455386988687 0x1af436084a10686 0x1e5c3de87df0cca 0x38bc6018e310f26)) (q (w 0x13e427b843904ea 0x6c0f74343899e 0x38b46548e2a9c5f 0x146401f87530f62) (w 0x3402715c4cf10da 0x2272680c7a90746 0x16e428c8e3388c6 0x38ee15786e09c73))) (q (q (w 0x70a189c3130f11 0x38f60f581ef0466 0x7aa71fc4610f25 0x8240e14e418082) (w 0x38f4686819103da 0x39163c08e3c9c87 0x1ddc7214e47884e 0x392600287510ef6)) (q (w 0x6dc6ca8d0d03d5 0x392e3a88d330eee 0x34360f58d0d03d9 0x1b04130821b152d) (w 0x541fc8bd0952f 0x393e13c86c09c9b 0x2b9c58e8e0f06f1 0x227423188b49c1f)))))) (q (q (q (q (q (w 0x1e263a887889ca3 0x16e43838e11084d 0x18ac71e4e538b66 0x22d43c184670ef6) (w 0x39560f581ef0466 0x227443482431ca1 0x153c4c287f89ca3 0x395e1998e50930b)) (q (w 0x10e428c87f915ce 0x396626784f709f2 0x1eb405d8acd07a9 0x118c21387b70ea6) (w 0x2b3601f889d0e0e 0x133c27b89851cb1 0x39665e687f6930b 0x1cf272dc03f1b69))) (q (q (w 0x248c3758e5d91a2 0x12fc326869b1922 0x1fec3fb8343100e 0x200426784f9072a) (w 0xf3c5e688050df2 0x21b43fc88091cb6 0xe7c28c83c10872 0x13dc27c89850ae2)) (q (w 0x12fc20c4343899e 0xaac3c549858c9a 0x202418d8e589cb7 0x15c456687f51cb3) (w 0x146443680f50686 0xe541cf84f70872 0x395a1a1c4cf09f2 0x146421c8ae70ae2)))) (q (q (q (w 0x3e45e84acd899e 0x3ec7214e57807e 0x109c3bc87810ea6 0x395c1e183f90792) (w 0x170c2174e57807e 0x1b4c6938c150cee 0x201c26081710ca6 0x96c13982750fd2)) (q (w 0x5400d87fb03de 0x15c43f88e57072e 0x21b4566880913c6 0x13e421c85690a32) (w 0x200c40084cf09ee 0xf246728e42959b 0x1de43838a2f07f2 0x363a672c4270f02))) (q (q (w 0xe5c00a801b1bca 0x15c444e846319ca 0x133c28c803f0872 0x2b343fc8e5910da) (w 0x13e443680f50fea 0x173a566c4cf09ee 0x39143da4b499692 0x22d2672c1eb0c4e)) (q (w 0x39162b88de5864a 0x395e1cb83c311ed 0x1d1a72cc2770941 0x17f44f84e5f81f2) (w 0xd0c56649f18c92 0xf3c0d988b48687 0x31fe63f8786959b 0x2172717c0151c5d))))) (q (q (q (q (w 0x210e42c884313e2 0x133c27b85790685 0x21660eb86408687 0x23da4f8c99905ed) (w 0x15ce06c85730b0a 0x7ba2c2c01115f5 0x1b3a57dc011002e 0xbf439c88d11ad2)) (q (w 0x1bf42628171182a 0x1fc43f488070566 0x35a640088090fee 0x39861e18ab7080d) (w 0x9cc13a81ad1ad1 0x5c57d81eb04b6 0x15a40698e370022 0x1926b4c86d01ea))) (q (q (w 0x70c58e81ed0146 0xf3c0ad834b0682 0x15cc22c84650786 0x143a887590ef6) (w 0x36409781330256 0x146401f80b51ad2 0x324a095c86d099e 0xb84723412f8c9a)) (q (w 0x227443484630c52 0x7ac01f85830ae2 0xd0c71b8011002e 0x21b426785190582) (w 0x116423186ba8267 0x4ce2c3813288cb 0x1d443fc815f1c1d 0x13d400c8d77016a)))) (q (q (q (w 0x133c28c803f0266 0x4ce160834310da 0x1e1a6b4cabd0fed 0x2f346b44e0f84be) (w 0x4cc160834301a6 0x1c3e3878a8c8267 0x2a3600c83951c91 0x38f2099c1330fe9)) (q (w 0x352a723c3f90792 0xca47284e638146 0x10e428c817f0ae2 0x399626784f709f2) (w 0xa9c2b883371ca1 0x10e428c8e650596 0x394626784f709f2 0x118c3db85710aad))) (q (q (w 0x21a444e8d07029e 0x37406b874d0e0e 0x133c28c803f1ca2 0x1e5a099c13310da) (w 0x256c395831308c6 0x1df471e414f8db2 0xc4e0f58787159a 0x3242728c4cf1b0d)) (q (w 0x3996323869b0bfa 0x1eec2a782c30dc1 0x1d445e883c91cae 0x10e42678183030a) (w 0x2f4439087c48a9f 0x10e4002877b1c8e 0x146401f84f709f2 0xc4a733c86d099e))))))))) (q (q (q (q (q (q (q (q (w 0x7bc10d82330ae2 0xa9c733801503d6 0x13e421c854f0596 0x133c28c803f09ee) (w 0x1e5c3dd454f90da 0x39a61e183c91ccf 0x28bc3d183cf0bf5 0x1c7c3708e690746)) (q (w 0x3e42a745fb8872 0xbf22a7c34310da 0x9843c34e6b8dfa 0x15c43db4e6d84da) (w 0x9ac7074e6f8b06 0x8cc6a581ea9c1f 0x39c63a687871c1e 0x39ce1a0834b0f0d))) (q (q (w 0x24411e8d4b03d9 0xc8c094878702b6 0x39d63a68e7302be 0x2a3273bc31b0fe9) (w 0x1fda546c3c907f2 0x39e63fc87f50636 0x39ee11d823d02b5 0x133c28c83c31cdd)) (q (w 0x56a73ec0dd0e9a 0x383c11b823502da 0x9140a380a2846f 0x2460f68d4b0122) (w 0x282731ce6303d9 0x7a2050c16d028a 0x56a0a2ca551ce2 0x352c0f4809f013a)))) (q (q (q (w 0xc3c3708ce50c4e 0x39ea04ec3110616 0x2440f180a18142 0x2b82048c74d0eda) (w 0x244707823502da 0x1b8438581170f0e 0x1d7c0bf82c700fa 0x2d43a6876d0ed6)) (q (w 0x194c64988048123 0x38ac0d688430ff6 0x1d341e08e0f03d2 0x38f46a588091006) (w 0x146401f80050ef6 0x244194886d099e 0x116423183cf0f76 0x39f42c185711cde))) (q (q (w 0x2d406e87510e9a 0x133c28c832f007e 0x7b2048c0db10da 0x1c443c382370142) (w 0xb1c03e86e10aaa 0xe3c7238e5702fe 0x133c1fc83f71ae6 0x1d343b6875f01b6)) (q (w 0xfc06e80050ef6 0xcdc0a2407d816a 0x34cc16482c5013a 0x13d403e8bd1084a) (w 0x2d401f80dd0122 0x21b42678519065e 0x13cc39087cc80fb 0xb1438e86e08123))))) (q (q (q (q (w 0x13d40c28a4b0c06 0x153c099807d0122 0x10d4640407d899e 0x101c71e827304ea) (w 0x38dc008801715f6 0xf2454684f50ae6 0x2c72048c4cf0786 0xcc43a88e750646)) (q (w 0x146401f80b51c6e 0x1fd204ec86d099e 0x27400c84f50256 0x153c05a81330122) (w 0x21b42678519007e 0x39e4404409180fa 0x1f4099886d01ea 0x6bc3c3407d8122))) (q (q (w 0x904122409183d2 0x3740c1889e813b 0x45e11a87868143 0x4ae17183150dc1) (w 0x6dc6a58ced1c1d 0x2f442128d331c96 0x1c2459741338e9a 0x1c8a0adc587099e)) (q (w 0x8de171816d8db2 0x13d203ecbcd00f9 0x133c28c8579198e 0x11642198d008483) (w 0x13d42eb80dd1932 0xfc120857909ee 0x1f4267886d0a32 0xb1e2bc807c8483)))) (q (q (q (w 0x2f440b084330bb1 0xfc00c80b5151a 0x17640b48d4a861f 0x2f4421284331c96) (w 0xfc71b830f198e 0x2d427a85190032 0xd0c03e84cf10da 0x38d20b4c2c70482)) (q (w 0x21b427a85190032 0x4bc4024241899e 0x32a41948144825f 0x292c49585d70ce6) (w 0x326406b87b10af2 0x146401f8d8701ba 0x1f4267818510da 0x56c6a842c782d2))) (q (q (w 0x13d412085d7073e 0x146401f8579159e 0x1f4267886d016a 0x1f6163834302d2) (w 0x56e1c783cb1cad 0x109c28e80ff1931 0x35c267838f02b6 0x39020b4c5bb0b6a)) (q (w 0x90607f851d0072 0x16ec2da84271932 0x16f403e42c7899e 0x10cc21d86c0861f) (w 0x3747188169145e 0xb2412043118b6a 0xc8e02c81ec862b 0xe7c21f82a90ea5)))))) (q (q (q (q (q (w 0x13dc27c87c50596 0xcc626785bb030a 0x34ca1a1c0fb0a39 0x5a428e82e7036e) (w 0xa9426781010b76 0x1c9c67143f781ae 0x10fe17382e5036e 0x13d22a7c69b1b41)) (q (w 0x16ec21343f787ee 0x10122aac2a90ea6 0x1ed41d1863103c6 0x78c12245738f52) (w 0x6cc31845d983ce 0x14742dd8db48e23 0x13dc2c185550bf6 0x155626784f91806))) (q (q (w 0x7b4130825f0949 0x1743df81b1080a 0x28bc3ca88b50796 0x1d7e16182408e4f) (w 0x18c41d187a70f75 0x119c01a803d080a 0x1c9c370851d08b6 0x1d7c194871f0bf6)) (q (w 0x15e42aa824102fe 0x13e460184f70b06 0xc4c72a4555899e 0x1b7415383370466) (w 0x5416581eb03de 0x160c2aa80010306 0x133c27b84f91806 0xc4e2c182c6854f)))) (q (q (q (w 0x1be42fe869b1b15 0x1bf41b3873e8aab 0x8f40a480a28e4f 0xf540f480650a3a) (w 0x1e2c0a28e711c7a 0x1d441648329066e 0x143bd87470eae 0xe8c2128433087a)) (q (w 0x32643d487b102d2 0xa9c26780d701ba 0x1f415384cf062a 0x13d41648312828b) (w 0x133c03e82a7028a 0x9041638330828b 0x133c0a28185159e 0x1d4c2b9414580fa))) (q (q (w 0x36d407d845b08ce 0x1c7c2fd86e10a3a 0x13e444f8c030b06 0xa9465380a109ee) (w 0x6dc3184169899e 0xa9e2dd8e6e847b 0x5a406b82c78e9a 0x28426782a5194e)) (q (w 0x28403e816907ee 0x51426782a5194e 0x243c11a890482d3 0xcdc3a8878b035e) (w 0x61444f80d70652 0xa940508ca702d2 0x390a0a2c4cf028a 0x5a628e89e507f2))))) (q (q (q (q (w 0xc4e1d187530176 0xc564008ceb100d 0x34341d187a70eed 0x147401a803d080a) (w 0xcc6000846108b6 0x174686803d0a39 0x1e5c51787770796 0x23dc198c0010662)) (q (w 0x5a21fbc5b50b76 0x28bc05a87770efe 0x641fb8a3f0662 0x1fe20b4c5b50b76) (w 0x395c6c743f99ad2 0x1f7428e81b7055a 0x133c08085bb12ca 0x10e46018965036a))) (q (q (w 0x109626784f709f2 0x29aa2b9c6470c2d 0x56c699475781f6 0x44203475f8032) (w 0x1db601c8d0c8ed7 0x1db428e47a7836a 0x1dc40028103036a 0x210e13a86c08edb)) (q (w 0x15ca535c7050e75 0x86455945738bfa 0xaac3b98ac71c1e 0x329c12087a71c5a) (w 0x1db43d5875f02b6 0x39b2546c019099e 0x1e9c71682ab0ee6 0x1d7c0ad87ab194e)))) (q (q (q (w 0x1db600c84cf0eda 0x37a095c2ab0255 0x29c23d3cd050b0a 0xcf4104821b043e) (w 0x1eac3d8879b0f02 0x1e6e6bb851d07aa 0x1f2538c2210321 0xd46864ae18b56)) (q (w 0x55a597c51d007a 0x1fda094c129025a 0x2f4616c815785fe 0xcac3a582350251) (w 0x1ddc10c876701be 0x10468681ed0ede 0x3fc28e80390076 0x28a01dc0030482))) (q (q (w 0x1d341958d4b1c1e 0x5240a88d771c92 0x1c2c3cd40a3816a 0x2dc3d587b90dc2) (w 0x14743af83d501aa 0xe3c21e803b0146 0x16ec2da81690866 0x51403e84cf0032)) (q (w 0x1dd42308b2e8077 0x37c3b087650f26 0x1fda051c0030002 0x1b020a8c8090e4e) (w 0x86635d869904c2 0x1b8438281510ff1 0x38f20a8cd0b016e 0x1ecc0a88011002e))))))) (q (q (q (q (q (q (w 0x16f42dd8e6f0efa 0x161c2a685830146 0x514267803b09ea 0x201201dc07d0b3e) (w 0x5464048a2d0df2 0x1eec3afc0b70dc2 0x642cf8a3f07ee 0x40403e81450b7a)) (q (w 0x1b823b2c4cf0076 0xf543d581510f72 0x167c5468003016e 0xe3c2da85bb0b7a) (w 0x40428e807d0eca 0x5460a284cf0076 0x16ec54b80d50ed9 0x10cc080851d0b6a))) (q (q (w 0x13cc03e87650876 0x54426781450076 0x1d963858aa482a3 0x4457d8d0f080d) (w 0x1db43af80de8edb 0x6bc6c787650f16 0x1ecc3de87a7036a 0x39bc51f87930ec6)) (q (w 0x16ec28e85870b06 0x167c0a281010b7a 0x54427a854d15c2 0xee03e84cf0076) (w 0x20243fb8ac1100d 0xd9c4e78be682a3 0x1fe23afc2b30dfa 0x1fd20a8c7f502a2)))) (q (q (q (w 0x34c0a283f987f2 0x5540998e628edb 0x1474219843d029a 0x4041fb82e913ca) (w 0x5142c2807d099e 0x13d40db8d0513ae 0x275c2c28d0b0b0e 0x133c3b681b71a0a)) (q (w 0x272201dc03b028a 0x23ec38986bf0dca 0x130420b842f1432 0x12042a28d270966) (w 0xc5467585f10bde 0x202440187f102e6 0x167c28784eb1002 0x278c72887f900fa))) (q (q (w 0x13e41c684f70ad2 0x1f42de803b099e 0x35da099c3350077 0x684468415581fe) (w 0xacc37e82d70e7e 0x167c40487f71006 0x384438287f501a6 0x13d40a2807d02d2)) (q (w 0x189c3dd4169899e 0x2c740c886e103d2 0x1dcc19283330e3e 0x14742308e6f0f2e) (w 0x133c6858d77016e 0x1f42a6803b028a 0x16ec72241918b06 0x2bec20bc25d04d2))))) (q (q (q (q (w 0x160c0518191087b 0x1f426781690a9a 0x28e099803b028a 0xd1c4b287571c35) (w 0x51426784f50032 0x5a609980a30076 0xec0c881b512c9 0x10f40b481330146)) (q (w 0xec03e81690b06 0x17ec28e40a3861e 0x1dfc07c87a50626 0xfdc3db84270eee) (w 0x51419885bb147e 0x160c03e8c0309f2 0x4ce26780a309ee 0x6c00a841703dd))) (q (q (w 0x28c27b858309f2 0x4cc267807d0076 0xec03e80a3084a 0x7b401a851c8077) (w 0x4ce4d88a4a8147 0x8d471641698cca 0x37a407f81290a3a 0x22d43d6874d0126)) (q (w 0x1e2437040938f6e 0x37f430486030482 0x60404941298aa6 0xcac3db874d0482) (w 0x1f40a281290b76 0x24ac56780d901aa 0xcac26784f50076 0x4a66dc833c8127)))) (q (q (q (w 0x4a20c8cacd19c1 0x363c2fc86e10e16 0x147406f8003016e 0x109c0aa87630f3a) (w 0x2dc68541558f6e 0x182430182410dc2 0x552187c5531bfa 0x1f40a2830f0b76)) (q (w 0xe7c4958acf0126 0x24e01d84cf09ea 0x221a0aac0b70dc1 0x8ec45440938126) (w 0x2ab40f48313847e 0xfec36043318e0e 0x17e471e43f783da 0x400880171bce))) (q (q (w 0x6443c5441781be 0x1c6c33986e1055e 0x4a20c8c5f90c1a 0x2b22105c5f90416) (w 0x60410588b50e16 0x14746c785f90322 0x109c3cb80f90f3a 0x1f42dd80030a9a)) (q (w 0x1db427c83950b06 0x5140498587099e 0x2b043fb420b8076 0x10f63fc84258fea) (w 0x38b40a88e590431 0x90407f86090a3a 0x1d343ef87bd1bd2 0x1edc3cb87930f5a)))))) (q (q (q (q (q (w 0x51403e859f099e 0x16ec01d8395073e 0x160c03e854d0416 0x15e4267876d09f2) (w 0xabc09441518126 0x1e2a094c5f90dc2 0x9dc10d8d7b1bda 0x38f40e1806503d2)) (q (w 0x2ec37086070662 0xc0948d8f0a3a 0x4a63cb87df0e0e 0x181c370830d0561) (w 0x1e7409487530482 0x1c1c72987810eba 0xe7c1ca81510b72 0x161c2c1876d09f2))) (q (q (w 0x1f426780930a9a 0x192049c03b028a 0x26ac0f682431c4e 0x17443c680030366) (w 0x1d8c58e833301be 0x24ac192839f0eb6 0x39446bc84270f2e 0x169c2d0857918da)) (q (w 0x2b3c0a2807d099e 0x1940f641298076 0x22d43ad8b1d154e 0x363c56687b70f2e) (w 0x2d428e846102a3 0x6c4051420b8006 0x1e4c3a58b1d08c2 0x37c68587610ece)))) (q (q (q (w 0xe7c199830f0416 0x221c49584f5064a 0x2b3c0a2807d099e 0xc940a840a38076) (w 0x14746c781910302 0xc2a6879701f2 0x2b3c03e84cf0b76 0xe541cf80930146)) (q (w 0xc9458e41518076 0x3fc6f4851d1c5a 0x1edc3cb87ad0e9a 0xe7c1ca81510b76) (w 0x153401d8acf099e 0x54603e80930146 0x17e40c886050c15 0x17641fb86928323))) (q (q (w 0x342435e41b183c6 0x52c0d881ed1cc2 0x2c741a58aa706f2 0x6043028325116a) (w 0x1f7c0c88d8f15f2 0x2dc28e84610f2e 0x52e2a68003016a 0xa9c3b1877d082d)) (q (w 0x133c0a884f90296 0x4a401d8acf028a 0x16f403e80930146 0x24e049833500fa) (w 0x34140db85b51b1d 0x24c4958acf0006 0x1f423084cf0076 0x60408b81ec8147))))) (q (q (q (q (w 0x90401c82ab05d2 0x342c3b18ca7036a 0x347428e80a301be 0x133c27b84f5073e) (w 0x28e01d8093028a 0x2bca08bc3511169 0x363c1ca81170302 0x14740d781b708c2)) (q (w 0xc07d8d050eae 0xec0498acf099e 0xb1a001c07d0a9a 0xc03e84cf0482) (w 0x4a601d839f0146 0x28c00182c700f9 0x45a0a5c03b073e 0x1474174846106ae))) (q (q (w 0x6040a58103036a 0x24c56784cf0252 0x1f4051854d0076 0x2b3c08b87d28253) (w 0x6bc2dd803b0126 0x19cc36e8d0b0b0a 0x514308860f0482 0x28c001807d0a9a)) (q (w 0x24c267812909f2 0x38fc3b0414b8076 0x5c68e80df0a3a 0xc09484f90296) (w 0x1f426780a30a9a 0xec0498acf028a 0x1d3473880908007 0x246120832b0676)))) (q (q (q (w 0x2b3c3048dfd0f6d 0x364048874d00fa 0x24ac27a899501aa 0xec26780030b0e) (w 0x8d411b40a38126 0x11a409681311cc6 0x1e1c0d780a308b6 0x1d940c0807d0e9a)) (q (w 0x36404886090c0e 0x13d4495899501aa 0x24c0018587099e 0x5b4653407d8076) (w 0x364048860900fa 0x265449584f501aa 0x24c26780030b0e 0x16d408b40038076))) (q (q (w 0x1f600187f28077 0x2461598b0f17dd 0x36406a83d10e99 0x2b3c27b87b70a3a) (w 0x10ba049c101099e 0x1cec4c480a38e26 0x1be4327869b16f6 0x5cc3f88093100a)) (q (w 0x1fdc30082991792 0x4ca049c07d0122 0x201c332888701a6 0x22943fc88010126) (w 0x5d466a40938006 0x246182809081b3 0x24a094c64f1925 0x16d42dd85ab0b3e)))))))) (q (q (q (q (q (q (q (w 0x163c21740939012 0x201c18a8d230d42 0x6b44d5412d9002 0x1a0c69489dd100a) (w 0xd9c39387410dde 0x13da098c8950fee 0xa946538acf1a8a 0x1f400187f50262)) (q (w 0x16ec2da84cf0ff2 0x24e2cf80931012 0x4c61c5828b0709 0x34c03e8c2b1005) (w 0xd8a099c8870126 0x19543a086cb0cf2 0x5cc403812d0532 0x357c1c3412d9002))) (q (q (w 0x4b427a831104b6 0x1fd406d87f102e6 0x143c27588031002 0x20242d5807d0b3e) (w 0x24e0498133099e 0x19540cb86790c31 0x24e0498886825b 0x19540cb86790c3d)) (q (w 0x24e04987f88267 0x51637e88d11455 0x325a03dc07b0881 0x3543a9414b95a6) (w 0x646180807c82a3 0x37a0d8c32f0fe9 0x1fdc1a38757066a 0x642dd84270ed2)))) (q (q (q (w 0x133c04982c109ea 0x1f720f1c5b5110e 0x186a105ce110db2 0x66c32b82d70de6) (w 0x82c4178827103a 0xc0f1839b071e 0xe3444380d30126 0x24c0d884cf09ea)) (q (w 0xc84196878a83c7 0x202445f8bee8417 0x34c2cf807d0566 0x78e0f18191110e) (w 0x24e0f181b10125 0x1fd20d8c3cb0a39 0x1d020f1c7f101b6 0x40c0d842378d06))) (q (q (w 0x178424f87e88363 0xa9e32c8bf88483 0xde4131826f1bc9 0x5c43fc87e9068e) (w 0x4c2137c15d02e6 0x1af2157c7f9114a 0x22d4563823f0e42 0x1f744b283330556)) (q (w 0x20041378315055e 0x143c27587f70202 0x1f42b4859f0006 0x24c2a685830b76) (w 0x16ac04985870fe2 0xabe0be88d484df 0x2922158c5ab1001 0x1dcc73742c7928a))))) (q (q (q (q (w 0xac40b987f8861b 0x64c49d81fc861f 0x11417a833f11a2 0xacc37e810b0396) (w 0x340e582f90623 0x320c07180e9061e 0xacc0c886fd00fa 0xc3e0ae850f04de)) (q (w 0x9bc03e80910ff1 0x22fc46840918b3e 0x42c0648138862b 0xc5470082f50396) (w 0x1fa2198c2b30dfa 0xa34188839f82c6 0x114468819303fa 0x340e582f905ea))) (q (q (w 0x24419880e301d2 0xacc28787f1061e 0x161c03e86fd0322 0x1fd4049856904de) (w 0x9be1cb84f88123 0x45a187c3030261 0xc464428357066e 0x22d2198c34b1169)) (q (w 0x5cc18743d195aa 0xc3e3f887f70ff2 0x244158807d065e 0xc42158c0930b0e) (w 0x24c2c1854d0b76 0x35d2048c0910562 0x24440440938336 0x35f414583808123)))) (q (q (q (w 0x57407a889506ce 0xc58d886d0fee 0x360c04887f900fa 0xac60488bcd0122) (w 0x2342187c30f1001 0x320c3fb43119246 0x221c1fbc0d300fa 0x110653087f0882f)) (q (w 0xbec17c81cb062a 0x161c3fb86fd0566 0x105c43680f500fa 0x155a20bc7f50122) (w 0x6443fb44698e12 0x2445e684170fea 0x154e12d88b2882f 0x174625f86590da1))) (q (q (w 0x133c1588a23061d 0x2445e6841700fa 0x2464048417065e 0x31ea158c6890d7d) (w 0x9941bc430f8566 0xe5c2014345868a 0x17662de8090882f 0xfe22fdc6f305e9)) (q (w 0x4044f543f981a6 0x363a1fcc09107f2 0x180e0ad86e10c46 0x118c01f80f9029e) (w 0x181626785190e56 0x181407d82df0c05 0x1464395803f08c6 0x21b42c1857109f2)))))) (q (q (q (q (q (w 0x133c3838869110e 0xb7e2ec83f90122 0x36021fcce690dc1 0x123c3b54603872e) (w 0xe741ea869509f2 0x1e5400287af0fc2 0x7043bd877f0f02 0x1c342318629047e)) (q (w 0x22b407d87311b5e 0x146401f80030692 0xe76048886d099e 0xfe2302c68d0e59) (w 0xfe626787070ae2 0x1fdc4028191061d 0x146443680f50792 0x1f62ec807d099e))) (q (q (w 0x64626783f709f1 0xfde05a84f31631 0x188c37080bb029d 0xfdc44385711b1e) (w 0x2274708834d08c6 0xfc573870710d2 0xb7c43684cf0a32 0x176403e81910122)) (q (w 0x1fd416f85d9073a 0x53e25685f080fb 0xe540ad82a907f1 0x64634686bc82b7) (w 0x35c06e874d1cdd 0x246216fc4f909ea 0x1fc4403839d82e6 0x22543fc88010fee)))) (q (q (q (w 0x1eb41ea832f13d2 0x15c4737857902b6 0xb7c51187071c22 0x146401f889d08c6) (w 0x37447c415b899e 0x13dc19b870f01ae 0x227401f824302b6 0x133c434886d0a32)) (q (w 0x176403e80910006 0x56e21a83fe8007 0xc03e893d0121 0x1f64da863c8007) (w 0x2462c38579102d 0xb7e25983ab0835 0xeae12182230f31 0x18f21fbc59f1421))) (q (q (w 0x16ac61843f98d3e 0x176621b83fe899f 0xe02308c65118d5 0x25344b6462782de) (w 0x1a5655681908d27 0x186c30c802d1979 0x184603586108e1b 0x18b238dc2310429)) (q (w 0x1d9e344875b8376 0x10ba3b5c66b1b35 0x1dce2c7876d8b2e 0x1dd6360845d0d79) (w 0x1dde33b83a90c3d 0x173a0c8c2650321 0x1a941f6477f8d06 0x1e26372861a8f03))))) (q (q (q (q (w 0x22d23cdc9af0019 0x175a3d3c5830ae2 0x2b9433a47b994ba 0x1ef623b8d888f77) (w 0x1b4a3e9c4b90be9 0xf0420e481d896a 0x161c3f8486d80b2 0x1dfe1e0877e910f)) (q (w 0x1d62456c49f0d7d 0x12e421747718ee2 0x27ea45fc4ad1167 0x1d3c5f348f98936) (w 0x94c356493b85ea 0xefe1df841c929b 0x186a4d8c69d0da1 0x29fa4e4c3b1034a))) (q (q (w 0x19024e7c5cf0d06 0xf6c2e7407d80fa 0x278e02c841a93af 0x305a4d8c4a91361) (w 0x6b43bf49eb8d3a 0x284647a84028eff 0xa7a511c64717c1 0x28b605880a90496)) (q (w 0x2e82524c171015d 0x1744a14a7f9a72 0x82e132820a951b 0x373a54bc6a71375) (w 0x158c2744aa58d0e 0xae4486831f019e 0x13a602e81ec819f 0x34ba0fac24703e9)))) (q (q (q (w 0x172c67f45638a82 0x2b261598cac958f 0xc3a566c6ff15d5 0x194c3bb430f8602) (w 0x2b863808b208eef 0x35fa4f5c64d13d5 0x1bfc5ad4ae58dfa 0x4c6182813095cf)) (q (w 0x1d7a494c5b11251 0xc0418a475f85fe 0x2bae0dd8cee862b 0x2fca579ca4d1a05) (w 0xe47264b0f85fe 0x2c6e1ca84f89633 0x2c86247805f11ed 0x2cbe37186ef05f9))) (q (q (w 0x2c861ff8b210805 0x106a34cc9370d31 0x9943c64937991e 0x27ac217427184e2) (w 0x102422183ba96b7 0x2f361a787309743 0x2f8637286f305ed 0x1a0c17e833f0e61)) (q (w 0x3d432085cf0de6 0x1c04481851b0782 0xf0463a4bef8b52 0xde01b81c297e7) (w 0x8520e1c02b0a19 0x5843f84c1783a6 0x2c7e12e8b1e9857 0x38f2105c20b06f1))))))) (q (q (q (q (q (q (w 0x3ac09f4c318306 0x19244764c6b80fe 0x3c42834c6d8bfa 0x173c43d895e98eb) (w 0x21c4395833f0d06 0x1c042d48bef0dae 0x16cc26a8a5e92bf 0x2fbe00a860e94bf)) (q (w 0xbf263dc15f0fe1 0x25d40064c818572 0x19143798c88991f 0x21c41e08683067e) (w 0x1c0428d851f1142 0x1dfc45048718b7a 0x2286072800c8eff 0x147a653c7cb0ff1))) (q (q (w 0x32b608182e70082 0x3052625c5431895 0xecc2174cbd82e2 0x33563d183a4998f) (w 0xa940c2817f1945 0x338608d842e9947 0x382671c4d50a35 0x1fca070c7470ec2)) (q (w 0x19bc6ff47618fca 0x39b424786c10d7e 0x3fc51d466f8f6e 0x31b440147e58e9a) (w 0x36a2672c17d030a 0x6bc4824ceb89ae 0x3d44384cef86b2 0x191423e805690e3)))) (q (q (q (w 0x11c42174cff87d2 0x40c5434d018886 0x2c4e3c68b12950f 0x32b4681c3571c11) (w 0x339e1528ce6995b 0x342637386f505e9 0x10ba687c1011bf5 0x6dc4dc4d1d98c6)) (q (w 0x349e08f831e9373 0x34a614c83050705 0xdc6107821106e1 0xdba697c4df0ded) (w 0x240a699c20f0422 0xe343e64d458dbe 0x35a623d86ce9aa3 0x183a6b9c5c31835))) (q (q (w 0x33ca1ccc1870732 0x167c34188630db6 0x32ee65d898e99e7 0x35d64c7833f046d) (w 0x3c26bcc4a70bd5 0x12cc2f54d7b8182 0x96c19144b38a86 0x35f635886ce8647)) (q (w 0x1fbe3f788f503dd 0x4043ee86df13c9 0x36062cf851e9aff 0x1e2a66fc1b719bd) (w 0x15fc2f04d8986a6 0x1fd407687f08aff 0x366e2fc8ad89b17 0x36a656b81e11355))))) (q (q (q (q (w 0x10ba4d8c64d1361 0xa2410a4db5874e 0x7bc01b81e88513 0x283c3428da89b9f) (w 0x127c13b86c0941f 0x37b60eb8c889bd3 0x1e7a4c9c1b71325 0x124c2bf420d841a)) (q (w 0x28ec07c87e48aff 0x2a8c5c1813e8f3f 0x28ee0c381e88fcb 0x2e0e34383cf111d) (w 0x37ee2ef8499100d 0x187430f85fd0cbd 0x7bc1c6866302fa 0x9dc03089fb0d82))) (q (q (w 0x52c28f49fb87ea 0x52e43183c90db6 0x38726ffc4df085d 0x8fc5cf40fb81f6) (w 0x2e7e67a89d30f2a 0x10141ff80150749 0x1426b834299eb 0x101400a80630eb2)) (q (w 0x161e48e2107fe 0x10721a1c6eb0c89 0x23b23acc657075a 0x12420c4e018cae) (w 0x29d44f24e0f8846 0x12a425a842e94eb 0x17b60b885ec9c23 0xb864c782e10c61)))) (q (q (q (w 0x258a70dc59f10c5 0x1c046db4e1d86c2 0x18726dbc1cd0602 0x3222713c1a50772) (w 0x11dc3564e2b867e 0x2cbc29d82530c72 0x1bf439f87410dda 0x38c61ca890a9c5b)) (q (w 0x38d62e385410a61 0x2b8431d89210429 0x368437587130e2a 0x24861b3869b177a) (w 0x1c0c4d486ed1c69 0x183e1ca860e9c6f 0x14c271ec0ef1409 0x289a71fc4dd0a7a))) (q (q (w 0x6bc6fc4a278d3a 0x390621d86749bf3 0x2e7422d86db0a31 0x391633286bc9c87) (w 0x18f431d805503b1 0x392600187fe9c8f 0xbf2725cc3907dd 0x170c3934e4d80aa)) (q (w 0x394e1ec85309ca3 0x2b7a6bcc5c51af1 0x11dc3674e55872a 0x17142a08e529caf) (w 0x39665b3800c9ca7 0x129c1ec8b771ac6 0x1912730c5c50a82 0x27ea60bc5fd182e)))))) (q (q (q (q (q (w 0x1fec3f48807021e 0xd743024e638fe6 0x15042e28bb69cd3 0x14c43788644976f) (w 0x1bc42984e718dfe 0x39e61ad88829ceb 0x42271ac6fb1c69 0x14a41f84e7b800e)) (q (w 0x1a941f28c909cfb 0xccc19287869923 0x399402a85549cff 0x3a0e37a8c2e9d03) (w 0x27ce0d289f312d1 0x2ae2742c56d084d 0x2302131c26304ca 0x41406848c181da))) (q (q (w 0x14c2743c4e50576 0x20ea374c6e90dea 0x12744fd4e898006 0x3a2e15c8b5293f7) (w 0x3a3638587090ed5 0x42a747caa50d75 0x16cc4314e918182 0x172c2174e9389aa)) (q (w 0x1e1a74bc5cd1d2b 0x1e0a74cc3d30f5a 0xf4c52687ab0256 0x2b5c10e81e88257) (w 0xaac3c1421d8302 0x1a5c56987db05ce 0x36f2095c0030256 0xba417180390176)))) (q (q (q (w 0x6dc5758e231b2a 0x171c43e8e349b7b 0x56e21c815a9d37 0xffa74ec2751c89) (w 0x31125cecb9d078a 0x118445a4c458b2e 0x38a606b8e289d3f 0x38fa750c4d309ed)) (q (w 0x5342f04ea387de 0xfbc29d414d8bae 0x3a9e23783ee9d4b 0x263a4e0c5931381) (w 0x2ed63428c47176a 0x147a754c5af0bad 0xd4c5854eab8786 0xe3c335886e9617))) (q (q (w 0x18b45c8862a9d5b 0x3abe2b68b649723 0x25ea758c5791295 0x42429a4eb38b8e) (w 0x3ade1ad8d929d6b 0x3a8e21685c11d45 0x230275cc6631225 0xd9c3a048c18b2a)) (q (w 0x1bec1f78eb508ee 0x160c7564eb58b8e 0x18ec12986ae9d5b 0x1c1c4b64ebb8c82) (w 0xcec34a88b49d7b 0x3afe2c485750656 0x191431d81cd0cc1 0x13546fe85189d83))))) (q (q (q (q (w 0x12642d085d69d87 0x3b1e2e28c389d8b 0x1472764c5c11871 0x15942174ecb8dae) (w 0x3b362fe83e50dee 0x28140d282ff1561 0x25f2502cc7d0566 0x34ba63ecc9b09c2)) (q (w 0x72c0fe4d2f8e26 0x12dc20e4ecf8602 0x333e66788fa9da3 0x367a769c33b0f19) (w 0x1b5c4954d9f898a 0xc6c02889dc9dab 0x3afa76bc2b305fe 0x199438389131ade))) (q (q (w 0x294e2c38a529d7f 0x22d2449c89309e9 0xcac19d85750b12 0x3b6e1e187969db3) (w 0x3b76246857d0bc1 0x1422513c3e5144d 0xbc0e14cf199e2 0x2c423980a6805f)) (q (w 0x11ce33b86168387 0xe8276fc27503d1 0x24444f84ee18f4a 0x16642c8842e9223) (w 0x1bfc1f289a09dc7 0x3b960b085e09343 0x18bc447823f1b95 0x164c3e94dcb8bf2)))) (q (q (q (w 0x3b9e2fe87e28fa7 0x3ba606080c90269 0x4fc091c55d0245 0x2dae2708b6a9dd7) (w 0x1072776c3291bf1 0x312a777c3e300d2 0x116c2514c4b8b2a 0xe92251c5e10bb6)) (q (w 0x17046384ef18866 0x3bd61ef89849de7 0x141a77bc5910a0d 0x3277cc4e101ce) (w 0x30ca062c02b018a 0x28942f04c3382c6 0x19ec40e4efb8af2 0x10a4216859a903b))) (q (q (w 0x21e2cb80869dfb 0x1e9a12bc2570135 0x1c0784eff8d16 0x3c0e6bd8b409e03) (w 0x17bc2fa85c1117d 0x3c162de889c917f 0x2ed631881ad1769 0x22fc4e187d31755)) (q (w 0xa1c35847d38a7a 0xaac6fc48bf8d92 0x3a2e74583829e0f 0x1b4a76aced50e45) (w 0x9b436048bf917e 0x36f66de812a9e13 0x3425e0c4b51781 0x1bfc51340d1857a)))))))))) (q (q (q (q (q (q (w 0x3c2e33b8572944f 0x31761668c5d07dd 0x380212bc47d04ad 0x3a041f64e01833a) (w 0x1bf45994f0d9cca 0x134c6fc82e69e1f 0xd6c4544f118dbe 0x21ce43e88729e27)) (q (w 0x21ca78aca59014d 0x1cb2439c47108de 0x1e9467a4f178692 0x3c6e2fc8a949e33) (w 0x2f32569cad31735 0xf043154b9b8b62 0x2f3626686db0a62 0x17f432482530c81))) (q (q (w 0x1aac35786ff07be 0x3c7614e8d568d57 0x289a4aec38f12b9 0x118c1ff4a278c8e) (w 0x3c7e2d684830e56 0xf5a790c3d70805 0x3c8e1ff84070072 0xc2c39183ab1139)) (q (w 0x2cca1d5c70710d2 0xfac6124f258df6 0xaec08282f8984b 0xf743ac4f278e06) (w 0x3942854f2980d6 0x384a795c3ad09c2 0x169445a4e13853a 0x3cbe6dc8dc29e5b)))) (q (q (q (w 0x10ba798c0eb1141 0x2c7804f338b26 0x141406185669e03 0x3cd610d83788187) (w 0x2bc279bc71316d9 0x22dc5724f398772 0x3cee12a86ae916f 0x3cf6014844d0775)) (q (w 0xe5433289091635 0x3cfe022800c9213 0x1bf43a286ef05e9 0x390e22c8e429e83) (w 0x14c44fb84e50211 0x2c827a1c6fb0b8e 0x201a7a2c4d509ae 0x1b427a3c7f313f6))) (q (q (w 0x11bc7a4c1ed04b6 0x155434d83ed035a 0x3d2e3238e651d02 0x3b0c119826b1be9) (w 0x198c0f581ef1226 0xe3430d857302fa 0x10142018491090e 0x10fa243c6470bfa)) (q (w 0x1e3428b851105ba 0x1a0c585889d1152 0x6b477385cf0fee 0x37ba16ec3c11006) (w 0x124436886831a62 0x186c1c684070902 0x9ac16e81eb02fa 0x191c2fe825b04be))))) (q (q (q (q (w 0x1fda135c3c31006 0x6b477382dd937a 0x121c1e0826b03da 0x17543238f4b1012) (w 0x200c7a388f509d6 0x14f43ff87f30fd2 0xe82135c5430ff6 0x11d45a7443f802a)) (q (w 0xf8c42c448787da 0x139c47244918e02 0x145e27388ee8a23 0xbac4688f3b0c79) (w 0xacc38080cf05a6 0xb4c177875491cb 0x95417e42ef8566 0x1c040e989bb04ab))) (q (q (w 0xfb451088e491df 0x17f43f18477085e 0x138437682110016 0x139e27380c709ca) (w 0x239615982eb05a5 0x33a4ddcb5b0cfd 0x139427086ed0bfa 0x2394273863c819f)) (q (w 0x17f438080c7019e 0x10bc51083ec819f 0xbf423b89b5020a 0x1c5c00587e30c7a) (w 0x33c37b89270632 0x84c38085fd0566 0x112c4dd44e78422 0xb3c386861b0c32)))) (q (q (q (w 0xbbc07380c11412 0x25f438b831909ce 0x1c0410880cf0dee 0x1c62067c2b30bfa) (w 0x204a177c42d1832 0x1c8c0488839066a 0x3aec20584090bd6 0x10bc2ad855f0e26)) (q (w 0x1c3437b870505de 0x29cc07180e7018e 0x112c331867905ae 0x8540d0861b0c32) (w 0xacc2fe870103a6 0x19e479d4091819e 0x85416787350c32 0x23bc17e82f90dee))) (q (q (w 0x33c15980c1018e 0x24431e87e308ee 0xb5a177c7010bfa 0x147c42744098342) (w 0x212a273cd13113a 0x139c42a883d142e 0x23ec5d0840b0bd6 0x2dd4215855f19fa)) (q (w 0x32c1f686f70e32 0x23bc17f80f5020a 0x85454b83f9140e 0x11dc34182ef0812) (w 0x2443f1863d0782 0x1c04004800b019e 0x1ff2048c2b30bfa 0x33e3ff80cb8006)))))) (q (q (w 0x10ba177ca170ff1 0x1bdc26f8cc708e6 0xfb402982fd0632 0x2f6410a82b30c72) (w 0x1c0406785fd15c2 0x694006440b8d3a 0x32273c1d708e7 0x75c273869d92d2)) (w 0x244205864109cf 0x102e38080cf0bfa 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,712789),(2,31133049948873632766033936),(14,515044718053547161499015979150),(18,990879889489084549),(23,990910679572848773),(27,10847144912193109417993),(29,235234904478833254124061311020),(61,32644391690834856225513489),(62,628947897750361596845895303334),(67,8301958159064376705157),(72,8560329707621518319763),(73,125906363785385),(78,33247747683392912806502438),(80,382836208453361669),(81,140204578554060),(97,5071152112789361040432389019574406),(98,98417364869254),(101,1736791),(102,100067639189659),(103,1753300),(104,7748474768760792842387),(108,8892344075504450019473),(112,3099179116718851145732),(121,116558702747783),(125,1787976884513071108),(134,14362787991),(135,131954818285649),(137,2878034374362090676251),(139,27203708975712865108738092),(141,9224371956933029240979),(145,121508518387858),(148,9408924972108949561510),(149,772461571086615318675224158595885870416136884858881622020),(150,1085493419445690537),(151,9408924955616275120230),(152,1148524019999645856),(153,1085493417432424617),(155,8301958157414907936913),(162,1148550411030290604),(165,88859848194340627136561192),(166,53332488618047),(167,8892344075504718569632),(168,15089819474207067652100),(170,549493036112060435),(171,106115288703030),(173,51132458672198),(180,6789217052029113639004),(182,7248511027),(197,454892702778163205),(200,572019282331312175),(207,828761848849604741),(216,391858252457369607),(223,17531416839961858464342022),(225,7637744768020833730696),(241,98966516178965),(250,126455716831369),(261,14905478154053499658272),(262,175375997321260),(268,906210194089666827543739220009),(270,463926289976598566),(283,140202632265839),(286,495452588557656105),(288,648580475258634272),(292,105015844151461),(298,74357756274223527499186326),(299,16040190086),(305,222853690697250034379781447727),(309,69823768094976232540733540),(311,382851053202341893),(312,1842034374364053553),(324,1085469776657350801),(339,8892393616748611764393),(343,90716622331972),(344,508963388110798895),(351,837771247731761301),(355,4462585730052859261148631011664020),(358,1148538315999994054),(366,12214853719),(367,68010047270111171421732997),(368,4058747614811174461495),(375,12885942359),(376,105014636109975),(377,855785096552431766),(381,9076653869361651949718),(390,161084695289934),(391,1040432131384615062),(392,77077913403060406514606263),(393,8523210791),(394,9408699765738161119380),(397,1148524020133961878),(398,1148553159809392795),(401,97315973308454),(408,27203708975713965157335084),(417,9261373541367915528358),(418,508942495712141344),(433,140200686117036),(440,139650796011693),(450,1148524020200997024),(456,2190750330704319398414422263578668),(460,454917443333464069),(462,8892344059559383851165),(463,9664208929),(469,4685896383669029208092),(479,4706083592785844875715963922743428),(488,255046176790498861839869681708),(507,9408965512751395758175),(508,74357830281905344559308966),(516,1031423832416952468),(517,4888652519945051948795211122401461),(523,382846105198592005),(530,9408924967160810750004),(531,224306412503116),(542,9408924967152153706548),(543,11953868503918762827785),(544,99515802632220),(562,62129655373895),(564,423388948615282714),(565,38387453479846891496267846),(566,572019280922140745),(569,1031423831544316038),(579,631424986976031819071848169606),(584,8560329705973458854023),(593,831929559901807477600748306448),(601,8302034753247149400265),(611,631421661064923781390836826246),(612,1080987069898621072),(613,139653010940118),(615,53332488675393),(621,14647120165776485146642),(627,4706091025564679444668940754935954),(628,328789163828887559),(648,9076816019291618295955),(651,9076816018189959184531),(665,999917878962077846),(668,1013428127551529110),(679,1148555360108077246),(681,105015239254048),(682,1148550411634647206),(689,1040455223679312073),(693,1837521980522930254),(695,53332421115933),(697,1085497268072390852),(699,436895898468458528),(703,508960089374457885),(706,22542538678277),(743,1071984270166769830),(744,8892402623947866505385),(748,490934695480574020),(758,68010268698602296885616785),(765,9076820505846466666662),(769,27203967239142594794635270),(770,572024230469156911),(775,454917444139032612),(776,8523301086745326813319),(786,4095641109555126394930),(787,7121298997547969519761),(793,1076488417469587590),(799,9408879915221015519407),(801,6778658893),(814,1049465172316979241),(823,980486898678163469707078221865),(841,508966138299514948),(842,572024230469533743),(844,38085258954455229361668140),(846,70126147164364875888738438),(853,76775645059170552631640265),(884,999917878962077875),(902,70126147164364328548991125),(903,8523595835),(904,495452588557590569),(909,12483657775),(915,1148555358832697527),(928,140203706269886),(929,125355601207437),(931,213856219611140),(932,436900846605959197),(933,213858904293420),(934,218254266122244),(935,106115221545127),(936,222652312633348),(937,224851335888900),(938,7748447747163028619411),(939,47832917008403),(940,69218862422772157221511304),(941,495452590436704303),(942,3350793),(943,77077507372001861825790112),(944,1040457421293019176),(945,3252501),(946,53881573171255),(947,508963389318815791),(948,3350805),(949,4169455102501000265774),(950,1013431426824650909),(952,2400521),(953,123709890871453),(954,62129655373872),(955,1085493418036633764),(956,3350821),(958,3252519),(959,574473998380395573308752715798),(960,77077839584549018143350918),(961,216057927548972),(962,14646976032994075500562),(963,217707194990636),(964,1112516666678870180),(965,222105241501740),(966,224854020571180),(969,213861052039244),(970,216060075294796),(971,222657145061452),(972,2361444478803599786012),(973,74356280539203979342659716),(974,3350845),(975,1787980734951661572),(976,8523251547150365327510),(978,3252549),(979,3431477246563149266988),(982,3252551),(983,3318087),(985,218259904036963),(986,224307217989731),(987,217709342736460),(988,15053052124237509918810),(989,33853944789819433645621292),(990,1076477972109123721),(992,3318097),(994,486444288650321940),(996,1148550412171428044),(997,47833118335029),(998,486444289657053225),(999,140202833862860),(1000,72846230253995843654844549),(1001,1085491219684565152),(1006,47833118335026),(1009,8560329705973257527462),(1010,4624934147632545831333318551117972),(1011,8892402627798036652237),(1013,85771571437601),(1015,8855337954475258486820),(1038,8892375591354986004653),(1057,508966136890007593),(1068,74357498236005667501957255),(1073,463922444504809545),(1074,463924093772251215),(1075,828761848581169285),(1076,8523595838),(1077,8523595831),(1078,8560226109437797523465),(1079,59379802611780),(1080,69822255308813961362661463),(1081,9408839395470833492175),(1082,463909248217432086),(1083,463922444504735766),(1084,8523620407),(1085,1071984270166614182),(1086,140203706269907),(1087,67624126308374),(1088,53332152950839),(1089,34088551882774),(1090,47832917008437),(1091,10469744725),(1092,9408852906269715611798),(1093,815249400431542409),(1094,7969952822025367494789),(1095,60480052568134),(1096,33854018585810625662386222),(1097,3726656680789191196708),(1098,101709120978984),(1099,8338387735762541396008),(1100,74357498236005668642955430),(1101,8523368657784919367830),(1102,8523726942),(1103,30240126828564),(1104,959353042293014660),(1105,968384434159108228),(1106,101716972797992),(1107,8302007727800893153481),(1108,8523726910),(1109,9408852905719019782279),(1110,508967237542346769),(1111,30240126607365),(1112,8117540287063462060180),(1113,1085491219885859022),(1114,3320765255823988736044),(1115,77078245457959033134047404),(1116,7932928714643804070023),(1117,101167217746067),(1118,117110337872019),(1119,628946386445513125418786996417),(1120,1013428127954018461),(1121,9408695262688423854230),(1122,8560262140434176327816),(1123,9076843046387410083975),(1124,7969952819276588228755),(1125,100617327526020),(1126,8781695141206178586793),(1127,7010591510958125162646),(1128,140200551833772),(1129,15301746797),(1130,56631627382820),(1131,69825498669118),(1132,950360688727212182),(1133,46733808001044),(1134,1144045712428294318),(1135,7932928714643804045462),(1136,101167352160404),(1137,72845197092194933510815880),(1139,7969952819276588228756),(1140,53198639728292136364343429),(1141,9408947493956988068030),(1142,8560320698775009566884),(1143,70126220964835477874401430),(1144,90712930852902),(1145,69823350833184),(1146,109960826789897),(1147,3320765255821304053764),(1148,436889300593090577),(1149,8855482116403384385732),(1150,53332622835789),(1151,72544109497576525491961989),(1152,178676679950412),(1153,572010484829143110),(1154,34088551882790),(1155,62871706505693199774892168),(1156,508962288934920212),(1157,508962289740324932),(1158,9224412492627606724791),(1159,454892702644117542),(1160,74356059178275094559817878),(1161,8523710556),(1162,571992890495377446),(1163,463926291520200745),(1164,1085473625417900192),(1165,8412616123095850721344),(1166,106115624206369),(1167,1080989267109191734),(1168,77078097884011944035754167),(1169,1085498367650955437),(1170,8892402627797969404108),(1171,140204578291884),(1172,69826572460049),(1173,454914145604223049),(1174,15905800284),(1175,414377898519330836),(1176,106114617499808),(1177,8892402627797969141932),(1178,9076816018191838306482),(1179,564567459035597412695129890952),(1180,67076383940677),(1181,609136019684333933976354177192),(1182,69824827285557),(1183,81919790981188),(1184,101167352160420),(1185,508960089106333704),(1186,1031425482020004013),(1187,508960089106333764),(1188,495452588020785190),(1189,59379802611732),(1190,1080995317645164711),(1191,454910296977907782),(1192,8560320698774472466596),(1193,382843355278901268),(1194,900812295524917382),(1195,8707655931444088512657),(1196,108307600261140),(1197,69825297104947),(1198,436895898602676297),(1199,70126220757660545743331415),(1200,122606351818844),(1201,1126004372998119578),(1202,47833118335014),(1203,30240126844950),(1204,8560320698775009263749),(1205,47833453846550),(1206,67077793423452),(1207,62870636653085369849487502),(1208,72845455256526777146785932),(1209,8449599696438547423365),(1210,9224480046622218576019),(1211,35737819324454),(1212,85768417296476),(1213,9076811516241478590614),(1214,1108009767241474203),(1215,990910679572709445),(1216,70125667467947571225600133),(1217,972895731307806868),(1218,72846304040972138493558980),(1219,138001058799764),(1220,1085498367650930864),(1221,13825794191),(1222,60480052420678),(1223,495452589698629654),(1224,1148524020200898705),(1225,4685981958111276490793),(1226,46734747344916),(1227,72846599224893468602302604),(1228,106115691372716),(1229,14362534021),(1230,8117346603139205333137),(1231,77077544414117043620905126),(1232,8523409190731657134287),(1233,9076811514592278274246),(1234,972895730301067411),(1235,8302025731200729120908),(1236,9408965501208202059959),(1237,60480052568102),(1238,1013416031379914909),(1239,9076694401758298259591),(1240,1085494517682479280),(1241,557140121105163045842871484572),(1242,1144046262788087982),(1243,38387490413869084560539692),(1244,3800452665382795665449),(1246,8523538487),(1247,67627347927110),(1248,8302007727800557576352),(1249,8892344072205848141984),(1250,8302021240249377882269),(1251,9076870067985173766183),(1252,8560320698774204096645),(1253,62129185521700),(1254,508946894631018513),(1255,70126220825214540153888823),(1256,8523251547150365376687),(1257,463926292795432998),(1258,131398552535110),(1259,8781695141206782714022),(1260,869295895434494097),(1261,8523538494),(1262,9408708773487305965734),(1263,101167217582213),(1264,101167216762901),(1265,7969930299079227113481),(1266,463918595878494230),(1267,14966317118),(1268,69826572509278),(1269,9076883578784056991945),(1270,9408911461310067622054),(1271,124806919266468),(1272,74356059178275094828253334),(1273,70126147105802138955186309),(1274,8302021240249378193558),(1275,9408852906269715513494),(1276,8892371100950437871782),(1277,72543998542330374161506321),(1278,106115221422143),(1279,508966136420106257),(1280,8523224525002509566087),(1281,495452589698654246),(1282,1031424932129702021),(1283,9076874545743393079471),(1284,8523251547150365401238),(1285,70126220906302428157116551),(1286,12818833502),(1287,4685981960860659916841),(1288,7379346187967034589225),(1289,8117310574342186369157),(1290,56631627399206),(1291,8523538497),(1292,131951059410985),(1293,6510329885),(1294,9408947495607329104049),(1295,6494006103054195196039),(1297,1085497268072390820),(1298,5704917069),(1299,1085494519158989007),(1300,100066027642934),(1301,9408947495606255337644),(1302,4868293345967529398097962876371080),(1303,30226466255621554296102916),(1304,34156176199688195116933124),(1305,1085473625417818272),(1306,1130533264211607716),(1307,9408668240540568223894),(1308,72846082639502610793832584),(1309,454889953395261445),(1310,454905898461274129),(1311,222657480679500),(1312,6789217068525546537093),(1313,9408924968811891458255),(1314,101167217918085),(1315,14315051745353585434628),(1316,68009751991577410062631048),(1317,59380406648868),(1318,3136320334185749331972),(1319,508960089106317320),(1320,508960090381459488),(1321,6789217026188711108637),(1322,31131979875570177766735876),(1323,91820294275113),(1324,106115355779217),(1325,869295894964731967),(1326,1837530776884428881),(1327,572007736318550042),(1328,99516339626118),(1329,495452590638030889),(1330,53332488708128),(1331,490942942623146004),(1332,50583642480660),(1333,1148553160883421307),(1334,53332421550112),(1335,15053052124237375643680),(1336,10773389486384832880644),(1337,106115154485412),(1338,3800421132488084480022),(1339,99517748903973),(1340,508960089911697440),(1341,62126769496081),(1342,463924642386993193),(1343,68010120926460533521105029),(1344,8117540287063797440669),(1345,9408812373322977894601),(1346,8117540287063797440645),(1347,391843407506776071),(1348,62871559003799854209179781),(1349,9076667383459068944534),(1350,4169401049959085973511),(1351,8523620411),(1352,7932996253789706584092),(1353,66498963696978244131766412),(1354,62129185767492),(1355,9408884439714383716527),(1356,508962289740324900),(1357,53331683303456),(1358,15053052124237241376800),(1359,1837536275516366929),(1360,106114684551231),(1361,564567156693471051243937071261),(1362,34156250045217882449068076),(1363,4362461201),(1364,9408965508355497582782),(1365,508963389318750249),(1366,69827176046639),(1367,69825296998447),(1368,864790645533081748),(1369,33852284393686771224117264),(1370,486444287844851717),(1371,33853465129440271045066768),(1372,33853243727977340482420752),(1373,1040453574143418569),(1374,106115154485396),(1375,9076798001594171465878),(1376,9408924967160811806901),(1377,968374535333134468),(1378,118209782145156),(1379,1148538315932745878),(1380,959367338091946117),(1381,247725470584791078),(1382,1071983720276877513),(1383,6778691661),(1384,454893802491289620),(1385,463924641380319239),(1386,56631627227183),(1387,59380540940324),(1388,463924644199129120),(1389,105007051849766),(1390,9408924972660920287408),(1391,59380540940356),(1393,55531578957860),(1394,9408965508355497320620),(1395,70126220933327874010955926),(1396,1148550411634589886),(1397,56628540219439),(1398,9408924972111030313161),(1399,56631627014151),(1400,990910129817288852),(1401,247613700408777254503784169476),(1402,436892599463755784),(1403,108312969494662),(1404,55531578884132),(1405,26391030702085),(1406,8523620414),(1407,7932969250889076744342),(1408,117110136283270),(1409,8117535783463230546077),(1410,972895723387936791),(1411,436899745617936407),(1412,923346236244992154),(1414,67707889651730002742575252),(1415,869299743725363377),(1416,33853944789827131569438764),(1417,33854018585804027250196524),(1418,5172633490890096238072543470485671),(1419,1085495067505197165),(1420,3689691127350883926025),(1421,454910297112125460),(1422,1819489987478298665),(1423,571992889958408224),(1424,2292135137996457148764911801876486),(1425,515045322516465967765447049350),(1426,77077913371529712034717846),(1427,609134207365628273693405282454),(1428,9408947493957323702462),(1429,7969961829224622252167),(1430,314465183056012789434441646124),(1431,1130507972356915350),(1432,50583642480708),(1433,9408947495606255362220),(1434,959372835784401053),(1435,67076987953229),(1436,463926292258414633),(1437,9408924972109419585729),(1438,70126220906306276918108296),(1439,72846304000439192561197192),(1440,68916741670855888258367620),(1441,609133602681357536392912232594),(1442,53332622442525),(1443,1824027674583752780),(1444,70126220825214540153864254),(1445,906210194089666827543604756526),(1446,62129185620016),(1448,53331481591825),(1449,132504104681649),(1450,1130504673687797908),(1451,9076798001593969721415),(1452,9076798001593969074199),(1454,981902929958609095),(1455,564555368375268550273622294676),(1456,968391031363379333),(1457,70125667467949770584162437),(1458,7248511067),(1459,8560262142083443769477),(1460,574473094970082798742581878982),(1461,972894630655205523),(1462,77078245480486929828659406),(1463,65289669010057028514799751),(1464,67103352950434537419497510),(1465,7969916788280344584325),(1466,139654822863034),(1467,8191327264457543311495),(1468,8523395679932774531204),(1469,9408924972660719100111),(1470,8117490718327281189009),(1471,9408965512754818957487),(1472,959367887847833757),(1473,508963389520404559),(1474,1144046262788169902),(1475,436892599463739424),(1476,292764215503224854),(1477,463926291318824992),(1478,55531914502217),(1479,53331616145440),(1480,98531513046213137300832328),(1481,126454307012673),(1482,277331515718200808123054522372),(1483,125354795368513),(1484,463906499438460975),(1485,69826371133505),(1486,463924642991120452),(1487,2555860939762476901350322098241609),(1488,954878033323925636),(1489,77077913394053208803508400),(1490,53332622778385),(1491,88255311515560969450618884),(1492,1076486768202145926),(1493,1013431426489106636),(1494,123709890928846),(1495,8302007727800893161668),(1496,122608969900183),(1497,119859250946199),(1498,455617247499249272407791951942),(1499,1013428127551529120),(1500,1035950524204638342),(1501,1148524020201087136),(1502,1148550411634352305),(1503,454910296508121096),(1504,8892375604549394178224),(1505,8523620381),(1506,508960090515644448),(1507,508963389319012425),(1508,1148550409084141728),(1509,53332153114679),(1510,74357129233564145680179283),(1511,463918595744276548),(1512,869294244891885622),(1513,109413085077638),(1514,572019281593180189),(1515,609138438975003851867372839078),(1516,8892375604550803300525),(1517,508960090515800137),(1518,53332153073696),(1519,53332153073729),(1520,1022421581367271574),(1521,10219933115482406223945),(1522,9076770979996407218326),(1523,609136019573626447386241253544),(1524,572019281391935567),(1525,222852783928990245327164710916),(1526,1031445275377049801),(1527,454917440850173957),(1528,8449622216635707965641),(1529,109407917236306),(1530,1035925232349929606),(1531,569509848836932696514374058118),(1532,8892393620598513279152),(1533,8449437547608159789189),(1534,454914145604149268),(1535,53332421566496),(1536,8892344075504382976160),(1537,52232909922324),(1538,9224480049372071608498),(1539,990910679573217413),(1540,887310293809660038),(1541,549493036112338997),(1542,6510272541),(1543,100065961238662),(1544,8892344075504718635209),(1545,8117540287063193264261),(1546,8892344075504718184593),(1547,609138438938101360918879723692),(1548,9408884439714182586569),(1549,1148555360108077278),(1550,8302025743298712903840),(1551,8781695141208057897161),(1552,1148548761964372158),(1553,1148550411231813822),(1554,8523368657784918950023),(1555,70126147096801536703266948),(1556,77078097838972647616594086),(1557,10469777441),(1558,8449581680390569533588),(1559,972894631594926228),(1560,727939572700690847966047551493),(1561,35738288988177),(1562,69825297129527),(1563,8302034753246813757597),(1564,9076798002144061571207),(1565,53330676531248),(1566,53330676473904),(1567,72846340893922941463986312),(1568,114905475432540),(1569,1130525566757953671),(1570,68010268680581851062206621),(1571,69826572509246),(1572,69826572509239),(1573,8449622212786611527828),(1574,990910679572709523),(1575,16108069005),(1576,8449581680389965119635),(1577,9408852908469007302810),(1578,83017289097266),(1579,8781695141207319584934),(1580,571992890495377430),(1581,508967235931873297),(1582,5172623584951930333818784113606856),(1583,508967236401635369),(1584,62871706577752443885592712),(1585,9408924972659309617328),(1586,8892362086054467592393),(1587,9408924972659376775344),(1588,4990042282019735149658621567631494),(1589,8117526747124300128389),(1590,1040457422299799716),(1591,9076622340864584368191),(1592,9076798003793396162710),(1593,72846340934460285912645768),(1594,544758907139085341219582263428),(1595,7932955736241568268438),(1596,13503584177088541343783),(1597,10469515297),(1598,74357276793990548076806291),(1599,30829748465705265861550086),(1600,9076653871010919268502),(1601,100617462030484),(1602,423386197419933718),(1603,1144046262788145329),(1604,8523251547150365376678),(1605,454889953395015685),(1606,591805464962424588981524570308),(1607,75566940541929214574641284),(1608,9408884439714182652111),(1609,9408924972660920205478),(1610,38386715538020300621275180),(1611,88859848212345678522023942),(1612,1842018980395655174),(1613,959366236768223379),(1614,123709689569481),(1615,423386197889835030),(1616,8449626711987856973988),(1617,1764713253186938012756388855562244),(1618,131957436235919),(1619,105558955188277),(1620,12027736547755672788998),(1621,72846562344937562689806512),(1622,16949563708181030193928527322701692967),(1623,70124486754712069675851909),(1624,62129185718308),(1625,950360688592978068),(1626,1031442526463664276),(1627,15089760920264280948740),(1628,490936345016475718),(1629,77076031227103613777657878),(1630,8892344075504718160017),(1631,9261373532570748764310),(1632,631423777755100336306609701014),(1633,69826371133527),(1634,77077913376038260336623788),(1635,1031444175731146949),(1636,131399223705680),(1637,8449599694789079015572),(1638,70124486732196270763475077),(1639,8855482116403384426692),(1640,9076653871010986516646),(1641,1130524467044843668),(1642,14315123807345938309124),(1643,81917307691044),(1644,8301940153461960220805),(1645,1085473625350774944),(1646,1148555359436914878),(1647,463926290647785513),(1648,75566055071188231870718099),(1649,51683154124822),(1650,8523355139278918459429),(1651,463901001746030614),(1652,9224480048822248685746),(1653,51682885427219),(1654,3959873574),(1655,571987392802971689),(1656,70427898945374174726889620),(1657,1076482913400971337),(1658,97926681115946059326627910),(1659,8892344075504718618825),(1660,54432000286740),(1661,8892344070555641061533),(1662,66498779337646440900370566),(1663,609136323133350497794323972231),(1664,131406270963909),(1665,252558810735946541210676813830),(1666,47832447107091),(1667,67075914219597),(1668,950363987329343654),(1669,1918587496001439842308),(1670,88255274414892394825711620),(1671,463922444504588329),(1672,53331213131793),(1673,139652338819167),(1674,508960090045882400),(1675,3984951635166512840726),(1676,9408884439712303276198),(1677,53332622876752),(1678,77077913376031111900635312),(1679,34156176177170197046788102),(1680,9408852905719624155286),(1681,8892344075503711551645),(1682,62127776063527),(1683,75565907362117206267887762),(1684,1085473625820537001),(1685,999917878961823879),(1686,999917878961578119),(1687,9408947487359716991154),(1689,105565935550637),(1690,38386900045993434027507756),(1691,1013429776953213073),(1692,123709689569425),(1693,1022438075987951764),(1694,53332622811168),(1695,240187571441019956135555612716),(1696,30829305680793252013326340),(1697,18611017558423014092934938014148599854),(1698,572010484829044787),(1699,8117549279416625111173),(1700,8892402627796626940069),(1701,2656412220204165152772),(1702,161079661477892),(1703,508967237542551600),(1704,887268506998317097),(1705,99517815898244),(1706,828761848245461126),(1707,869299193499590801),(1708,495452587550883862),(1709,495452587550908438),(1710,1035888394213187625),(1711,1148524020670062645),(1712,572013781216305199),(1713,999917878961954963),(1714,454892702778335252),(1715,882803944262082669),(1716,8892393615649570152624),(1717,29017651170518961356374044),(1718,1067459227310989472),(1719,572024230469533775),(1720,3984951630218375274549),(1721,9408965510005369086171),(1722,77077211818719932001542166),(1723,1918587497101152796676),(1724,8302025743849005637833),(1725,810733704968315012),(1726,628946386445504106124769886382),(1727,463918595274448951),(1728,122601385541654),(1729,53332622876737),(1730,66498890031625530464845957),(1731,53332018872340),(1732,14905541203348301398060),(1733,117107988004892),(1734,9076870068535266394247),(1735,30830929165428868883472390),(1736,3800484190580187258921),(1737,463904850171043881),(1738,463901001410486280),(1739,53332488618001),(1740,38387896242231008649756716),(1741,463926293466570784),(1742,69822679662614),(1743,8892344074404938391697),(1744,1148555359906750654),(1745,4827785482278566801817606686490711),(1746,549493036447842323),(1747,14966317111),(1748,4058770141607484596265),(1749,51682885550135),(1750,8302034749398522790045),(1751,572008833883758630),(1752,427876053151957025),(1753,508960090515644481),(1754,981901830581199045),(1755,1040435979809628329),(1756,6778798125),(1757,224854490390574),(1758,6328005190341552690588798599800251839134675065161369608568836),(1759,405366852517634094),(1760,161082346160172),(1761,17531343052985563626119172),(1762,7248502869),(1763,135802035544228),(1764,1004372540053184550),(1765,311994743623349224523654709292),(1766,1035941177416278183),(1767,88859811120687052333850660),(1768,508963389520125993),(1769,314470321470447075264389660716),(1770,572010485164728400),(1771,34156176249234388490338350),(1772,1035941177416278159),(1773,8302034750498370273430),(1774,6789217026189516513353),(1775,572024229798355023),(1776,6107603012),(1777,55531444805705),(1778,3320765255824458498092),(1779,454917444138770437),(1780,508966138030661649),(1781,69826370871355),(1782,8523251547150365376647),(1784,549493036112338963),(1785,67077457748045),(1787,14646962515047495122948),(1788,17531453724441157293981700),(1789,1080917243191697440),(1790,7248535643),(1791,117112150016204),(1792,8449626716386238996613),(1793,3320765255823988760622),(1794,1787940598146211846),(1795,508963389520388169),(1796,30829748429675369062522886),(1797,67077793497165),(1798,302091525798725963416982634540),(1799,8560262142083443753095),(1800,132505782591689),(1801,8892402629996791210129),(1802,67627347927078),(1803,33551012273072582468943916),(1804,29319882571375023732670508),(1805,1004359347591594057),(1806,1126006022265561242),(1807,51682885427238),(1808,56630687752199),(1809,56631426015279),(1810,240187571441019951737509085201),(1811,8707894651364685815941),(1812,1787975784867209222),(1813,8523224525002509697087),(1814,77077876437505318000713878),(1815,37936372719621),(1816,508962289740324937),(1817,69825297244231),(1818,9408852905719624179910),(1819,77077323003650213278130359),(1820,69824827506767),(1821,549493036112371731),(1822,8449568153646822473861),(1823,9076811516241478590662),(1824,13429734148748914237484),(1825,56630687965263),(1826,62129789771824),(1827,609138438975003871658447847592),(1828,1753173),(1829,4990042282019735149658621567631559),(1830,74356280566225577106915463),(1831,508966136890007569),(1832,9408965501208470495415),(1833,9076811512392852299977),(1834,486445391383535689),(1835,8892393607403165769904),(1836,70125667467947571359662214),(1837,1819484489450373164),(1838,9408965512754617573548),(1839,1751948085346484228),(1840,8560302678328783478967),(1841,1080989818073448592),(1842,1148550411634647238),(1843,3763586205431351590988),(1844,69827176570927),(1845,9408695262138332397718),(1846,1783487578738401321),(1847,217709544120398),(1848,71939609662750368669941926),(1849,217707664891948),(1850,9076820523440800456902),(1851,1148524020133707828),(1852,69822679785494),(1853,100065692762245),(1854,8486479664990051819654),(1855,26575642670),(1856,1148550411634647175),(1857,972894631259168916),(1858,1837521980522872908),(1859,968374535534575763),(1860,117660629770304),(1861,8892199942722040553651),(1862,554004883889045550),(1863,279807093676060184251115978796),(1864,117657878831238),(1865,572013783632502857),(1866,1148540514956067020),(1867,140202699579596),(1868,212949263467218826628199448582),(1869,9408911458012673679558),(1870,508967237810921513),(1871,28715308972093318854197292),(1872,50583239294995),(1873,609136020865056176127402901638),(1874,4990042282019698233650276585357446),(1875,1035942826683719814),(1876,53332488618063),(1877,423386199030833174),(1878,62128111853641),(1879,7248552027),(1880,59380138156052),(1881,9408947486809692741782),(1882,347126234128313064970096551326890583015558),(1883,572013781216305193),(1884,15905841244),(1886,69826572492892),(1887,69826572492829),(1888,4990067045656777596600438381658295),(1890,4169401060405856100425),(1891,74357239914028594649227399),(1892,74357239927539943622721671),(1893,67625804152854),(1894,4990044760015396988735327860834459),(1895,55315034761450421757214855),(1896,70125261608051102956265608),(1897,224854020571165),(1898,486444291267928137),(1899,1148524020133961863),(1900,51132525559837),(1901,14942268071505056833607),(1902,53331481927712),(1903,508942494772543524),(1904,14647093138680357363716),(1905,121510330744989),(1906,53332488618013),(1907,8560329707622524969126),(1908,720662262176702604),(1909,56220954277334207261982860),(1910,16624685572753890574745604),(1911,70126220870269782511984775),(1912,11953940565911451246596),(1913,9076811514592278274198),(1914,72846304040972139433107652),(1915,8080646798916378140820),(1916,990910679572979859),(1917,53332018831392),(1918,123160135065756),(1919,314470926228486768960565788716),(1920,98966516703367),(1921,4624924244112600568747583270477956),(1922,8523726935),(1923,16624611785777595736539140),(1924,508966136889843753),(1925,1085494519158907076),(1926,77077913371533560258347208),(1927,9408924967160811806892),(1928,210474894029341685010047090692),(1929,8523726903),(1930,58337533705856942135672968),(1931,572024230267854903),(1932,119989577323913041765015622),(1933,62129320009796),(1934,1085473625820340369),(1935,4686022487208381456452),(1936,807167736395659413863899660294),(1937,98531217821736868141146180),(1938,9408924967162288283820),(1939,968375087236694163),(1940,69218862422775455957721223),(1941,8449599694788474675347),(1942,29319956358351318570876972),(1943,250093508758283898966786744324),(1944,117108525670534),(1945,1013431426824708302),(1946,35738289020960),(1947,77078097879507244292989134),(1948,8449599695888791535749),(1949,1144046262788145343),(1950,116561655931021),(1951,83022926913668),(1952,77077802650515278864507046),(1953,77077323008161509486805126),(1954,2292127711867563191954186176897030),(1956,72846562326909959033634824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7600681a50d39 0x2442fe84e70c79 0x186a273c701019e 0x1bdc0d084090a02) (w 0xbf44da873511a2 0x75c3f1805311de 0x24415985fd0d3a 0x14062738701019e)) (q (w 0x102c24889c90019 0x2442fe84e70a02 0x1c041f588588817 0xb457b82d689cf) (w 0x11cc30d4501801a 0x139c04882b30a02 0x1c62048c5fd0816 0x10ac18c867d11a2))) (q (q (w 0x14061678e868817 0x1f8e0488647100d 0x2342425c4bb1491 0x464427c7190812) (w 0x38c3aa8c770dee 0x17f4380810509ca 0x3a416b40e38566 0xacc071800d034a)) (q (w 0x10ac1f580910c6e 0x1d5619a844081c7 0x340d282d70ff2 0xbd417e82ff020a) (w 0x24431b82b30e02 0x28b4731485587d6 0x5ec16b801f10b3 0x148c006852b0bd6)))) (q (q (q (w 0x111c20586f709ca 0x184c627867d089e 0x192415985fd0e02 0xfac04886470c96) (w 0x1872071c85501c6 0x1fe20bdc1a5076e 0x17c412d815d06f2 0xbb45bc8549045e)) (q (w 0x112479388d1067e 0x68430e8f3d1742 0xc6438c88d10e6e 0x5ec00684e50dee) (w 0xacc2fe870101c6 0xfac04886370c92 0x8ba071c8550856 0x1e6c0d0867d0112))) (q (q (w 0xbfc4cc8b0f1e4e 0x1c0442a80e30566 0x1e6a044c0910c6e 0xacc3808f27148a) (w 0xb5a071c0910c6e 0x17f40d2861d005a 0x140430e402d8566 0x341dd84e51d9a)) (q (w 0xacc2fe8701005a 0x38c1f580910c92 0x161c391402d8112 0x138c37b87050882) (w 0x198c30982d7085e 0x17f43808089005a 0xf941f580910566 0x42c17c402d8ffa))))) (q (q (q (q (w 0xacc38082ff135e 0x1ff40168e488113 0xbfc45e8088805b 0x192c13a87f28113) (w 0x28b2071c7e30122 0x142c2ca85e9011a 0x6844aa85470fde 0x33c4502817d0c2a)) (q (w 0x1334214846f05ae 0x14c28e83ed1602 0x2241e082b301ea 0x191c31b802d0fe6) (w 0x5ee04886490c96 0xfb4580842d109d 0x2ba205c3190566 0x1fbc28585470bce))) (q (q (w 0x18541678cf10492 0xcd43f842cf82fa 0xb3c16b80ed088f 0xc642058049009e) (w 0x1fcc2fe84cd0dee 0xde40ae82f9005a 0xacc0bd82fd067e 0x1c04323863701c6)) (q (w 0xb3e048864b0c92 0xb3c28e81490a31 0x5ec17e833f06f2 0x24431b83c10566) (w 0x1fe43ff80e30e02 0xb404886370112 0x156c227842e8113 0x482071cf391c4e)))) (q (q (q (w 0x4861d9850b0b32 0x326c63e8ecd0aca 0x1bdc071800d020a 0xfac1f284dd1602) (w 0x17f4380802d0112 0x1374090402d8566 0x173438c40898aca 0x14ec2b28089085e)) (q (w 0xb40828c9b18fa 0x17f415984dd0dee 0x69416b40898e02 0x11ec3998f3a81c7) (w 0x75c29d864518ee 0x38a090c701020e 0x39c04440e381de 0x1bdc09080e3001a))) (q (q (w 0xacc2fe870109ba 0x22601680910c8e 0x85460b81d304a9 0x38e01682b30e02) (w 0x16542f3808d10b1 0x142c2a385e90b26 0xb5c30a81a119e2 0x138404486470566)) (q (w 0x1924005864b00f2 0x39c55e80090122 0x48638a899e811b 0xb5a0bdc2b30811) (w 0x1bdc5ba850b0c2a 0x24438085fd0566 0x165400e826a84ab 0x33c428585470bd2)))))) (q (q (q (q (q (w 0xb5c214847d0c2a 0x84c14f86af170a 0x1804322812104aa 0x244323864b0c92) (w 0xacc37b8089005a 0xb5a00ec7010bfa 0x740eb825588e6 0x76159808d02f6)) (q (w 0x5ee3fc834f1151 0x317c07a83fb0a39 0x1914468868305fa 0x7a450b81ad1012) (w 0x1fec403827503de 0x29dc38087ff0fe6 0x192c32482b30bfa 0x22401680910c8e))) (q (q (w 0x763fc801d099a 0x74135c1a11941 0x7655e85fd0766 0x1fcc40382750d79) (w 0x1c544688d26859f 0xc6615982130d5e 0x281c17f817b1011 0x1a0c18c899f042a)) (q (w 0x3b400681d70c8a 0xacc380801d01de 0x23401680910c8e 0xecc135842b0852) (w 0x234479d401d8bfa 0x26640d08a7282f7 0x1a94697842e8633 0x1ffc78288088813)))) (q (q (q (w 0x191420486830112 0xacc00e802d03ae 0x281200ec7010bfa 0x23400e800d01de) (w 0xbfc18c8dec803b 0xc6450440898566 0x2914006408d85fe 0x2af4044808d0182)) (q (w 0x2802044c2b305fe 0x348438c408d820e 0x1bdc2a4897d0aca 0x1ffc27289a51d0e) (w 0x102600182b30e02 0xc20481050ffd 0xb404886490bfa 0x41c3ff4409803a))) (q (q (w 0x102400182b304aa 0x102e15982d684ab 0x33fc322817b05f9 0x7a40068059035a) (w 0x5f40d281a103de 0x191c15985fd0e02 0x954205802d0122 0x5ee3f182750812)) (q (w 0x1c5463b86350e79 0xacc38080e311a2 0x5ec3f940e38122 0x743fe80910c96) (w 0x1af42428d1e82f7 0x75c322868318be 0x1c0419a84410066 0x1ff43fd827501a6))))) (q (q (q (q (w 0x9ac266895884ab 0x1a9439a842f0dee 0x22a44118ac701c6 0x191417e8683067e) (w 0xcd44058a6103ae 0x95440f80031042 0x192415985fd0e02 0x192c3f1801d005a)) (q (w 0xb60bd80d30122 0xc3ff81070ea9 0x740bd802d0ffa 0x185a00ec0890ff2) (w 0xfa4614402d998e 0x1c62044c1d70e02 0x11a2048c9b50426 0x922071c4d10ae2))) (q (q (w 0x12d4211417b8572 0x354c1694255874e 0x6c21f4c2d9034a 0x31e444741b18dbe) (w 0x1bec7594409942a 0x177c2b68d3e8817 0x1d12239cd3d0bb6 0x11f638286d513aa)) (q (w 0x1d4448983930bb1 0x1a444db878b02b6 0xaac31287648727 0x29d42d983930a26) (w 0x38841e488690eae 0x218c26a83928a03 0x14041a9872919d6 0x32e21a9c3c91c42)))) (q (q (q (w 0xe4e0ad8913086e 0x140643482431139 0x12ca289c0531cf9 0x3bc4f944b38b26) (w 0x14ae2a188a68a47 0x35e22adc7131ca1 0x138c76445d98a82 0x17a63298bc08bcf)) (q (w 0x21ca309c5411de9 0x1bf449046158b9a 0x48637581208c4b 0x25e231bc3951125) (w 0x1c0476046af8b56 0x1cce07687e48e53 0xfc2131c2631a85 0x77c4fd43f19d6a))) (q (q (w 0x1cde07288b08e6b 0x2c4054824b0135 0x1d5625f8adc8497 0x7fa3abc7cb0fed) (w 0x38723e5c2990606 0x3c2a38bc717023a 0x91c72347e38752 0x35ca3f2c6cd0c7a)) (q (w 0x163c61b47ef8e26 0x207e1d8841c9017 0x2022411c8d119a1 0x2ef456e484f9a3a) (w 0x249c123863c90ab 0x11fa42cc6f90dd6 0x399c3704873895a 0x3b4c2c589129127))))))) (q (q (q (q (q (q (w 0x1e4c3e384270ed6 0x158c1d4842e8b17 0x10ba3e3c613144e 0x12342bb48a7895a) (w 0x239633d84548aef 0x84410986ad15c9 0x2c0828ea491df 0x3a2441c49218e06)) (q (w 0x255656581e89073 0x90c35a845d1625 0x21a444e85d7136e 0x19241d8861a92b3) (w 0x17f4324889892f3 0xc943d348998dfe 0x1bec2e38c3892fb 0x26d60728c4c935f))) (q (q (w 0x6940cd8ba10fc9 0x288c2fe86ff0c76 0x38ca3f2c6470ae6 0x116c44e49bb88c2) (w 0x34ec30d49d588ba 0x233c096821493e7 0x41c63b412d97c2 0xbdc15c812c919f)) (q (w 0x127c0b28bdc825b 0x8ec121863093f7 0xa944fe82e49403 0x281630a85f293fb) (w 0x28262f784450be5 0x2da2510c6a7124d 0x304a511c4190892 0xc045204a2d8b2a)))) (q (q (q (w 0x6dc43a4a418566 0x29d66228b5c9493 0x29de26f858d17e1 0x81a55ec0711999) (w 0xea47684acb833a 0x2bde64e8b6695c3 0x180a585c5af0f2d 0x13f427b84d109a6)) (q (w 0x237e15988de961f 0x10825a7c3471865 0x379c5264b5b87ba 0x15c42c18ab696eb) (w 0x1b6c5c68b7496f3 0x160c36d892a96eb 0x114c3404b85971a 0x49c1d5422d845a))) (q (q (w 0x16a42b68a5f0bb6 0x114e2d48500824f 0x1afa52fc49f1b2d 0x18f21fbc5d707ee) (w 0x19242fe8c6d14ae 0x291e3c98a4694af 0x29725d0c38d1395 0x2bd25e0c6651d5e)) (q (w 0x25ac1724af58786 0x2fc61da850c92d7 0xa225f3ca0717cd 0x1e9c3914289852a) (w 0xec40388422982f 0x2d8e0388b628763 0x23b2614c5af1169 0x31363788c270042))))) (q (q (q (q (w 0x313e35689270e89 0x1f6421386751b89 0x25c6041897098f3 0x243263ec4d301bd) (w 0x1d12486c215124e 0x1c8a31cc53b0c72 0x19d411982391c2a 0x22d41a58b8b06f2)) (q (w 0x1e5c3eb83250666 0x326e2b48eb88faf 0x18c611982390c61 0x1c8a650ca0106f2) (w 0x10de2be85d7086e 0x1d6265cc4e11995 0x2b23acc4c300e6 0x1c45654ccd810a))) (q (q (w 0xb9c5ac862e9597 0x2d6636f84cd0db6 0x2cc460180190745 0x39fc3c687a514ba) (w 0x29e42ed85e10666 0x19b47844b31868a 0x9ee04f827a9807 0x175a668c6770d99)) (q (w 0x307a678c4890b4e 0x11c0ee4c1f9cea 0x34762168f3699ff 0x376253ac54114e9) (w 0x344c434447988f2 0x177c10d8e169a27 0x2abc46b870f1a7a 0xd3c0b383791736)))) (q (q (q (w 0x25560d7895491af 0x391a0a7c5c9029d 0x1be434d85fd0c8e 0x12fc3268854955f) (w 0x24e621c893890ab 0x349e2f38ec7085d 0x2f62697c019148d 0xe1a5ecc5fd0c8e)) (q (w 0x1c4c39f4d318522 0x6c45434d3f8df2 0xf7c2a08c1e8363 0x126468d4c1f8dfe) (w 0x1fd400e883e9a37 0x3096612800c9a87 0x3c1a4c3c9870fe9 0x172c68e4d53855a))) (q (q (w 0x35e672084fc9ae7 0x335a6cbc24f03b9 0x10dc64a4cd782fa 0x3766383833710d2) (w 0x1c4c2e5811b1145 0x5cc2ca85ee8237 0x10ee21d8b949bdb 0x15a43908d510a19)) (q (w 0xd0e1a187449aa3 0x13f400d86091729 0x39e25cac89f1296 0x172c6384def81ea) (w 0x369c6224df58df6 0x22c62c988b09c2f 0xc7a710c3dd0831 0x389e10a8363124e)))))) (q (q (q (q (q (w 0x155a357c5810d5d 0xbfc3fa4e3389aa 0xaa61548da49c8f 0x15602a80470835) (w 0x1a026d2c0530835 0x2fe45658b63157a 0x12fc18182990cb2 0x5162e38144957b)) (q (w 0x1c0c179874f1221 0x3a2c49d4acb9332 0x2d8e22786809277 0x394632683df16cd) (w 0x12fc73086b10da1 0x176471f859c9cc3 0x10a4216859d8b8a 0x11fa2ecc6b111ba))) (q (q (w 0x1ff246ec3d90b8a 0x163401880d31296 0x17ac20684130ad2 0x237421785c11346) (w 0x198c33d822d0456 0x25c73085d90d9e 0xdf44cc836706ca 0x1c48c893b02ea)) (q (w 0x12fc728839d0e06 0x2f9a018c541157a 0x171c4d487410dde 0x24ea04bc70306ce) (w 0x2af425f8e510e06 0x194c018440d8a82 0xd841b28b531cc2 0x394455e8097081a)))) (q (q (q (w 0x1fc2018c4bf0a82 0x1db42fa440d8672 0x5cc4e289c30827 0x1db620687f48bb3) (w 0xbfc25f85410bb2 0xf642ce40318062 0x20722cec429085a 0xc406745d98526)) (q (w 0x174c59d83f29233 0x150c25985931b0a 0x12fc214842b1232 0x10ba48cc031000e) (w 0x270e1b3855b1846 0xfcc00f864d18e5 0x10bc2c68d850a1a 0xebc2a18007097e))) (q (q (w 0xf6e1ed8984938b 0xdf61be837f17ed 0x261633189131011 0x15a44cd837d0d9e) (w 0x2ee423b85f319ee 0x2af44e18007097e 0x150c1d789c507b6 0x22d40898e3286fb)) (q (w 0xcec1aa835d0ce2 0x16f438388691226 0x1ffc3f888031012 0x2d9c6c286530ad2) (w 0x28b44e2845706fa 0x44e4e184bf0a86 0xdf62f985590be9 0xc448c8113019d))))) (q (q (q (q (w 0x336c3fa4031900e 0x11c02282f28227 0x24ec3718e1c87b7 0xe0c08f862116a6) (w 0x227417f88bd1626 0xc2c19d83390fea 0x16f4434833f06ba 0x202422b8cfb0fe2)) (q (w 0xeb456f88029233 0x32343318805071a 0x19642e882a71362 0x12fc21789190532) (w 0x246606785431386 0x8ac35881cd0f95 0x17441538681041e 0x31d2153c2990cb2))) (q (q (w 0x108403a800b14e6 0xf8c67e876c80eb 0x33ec340822b00ea 0x10b453b82a709be) (w 0x12fc2a1858d1b3e 0x2fe470e8b5280eb 0x15842af89c300ea 0x1a0203ac58d19ee)) (q (w 0x1d435888bf041e 0x10b44e184bf124a 0x2cdc03d407594ee 0x26dc2c489390ce2) (w 0x17e41aa8db9113a 0x1fa4402870710d2 0x193440487f11006 0x33dc6cf859f00ea)))) (q (q (q (w 0x24642a5858d14ee 0x33c67d85431386 0x1ee34188a880eb 0xc440380750ffd) (w 0x26947798b5c80eb 0xa9e3818541020a 0x41c2f38539085d 0x322afc7030a82)) (q (w 0xc403a855f054e 0x17d41bf86ce80eb 0x15435884490896 0x12fc63b82f703a2) (w 0x41c45587030852 0xdfe2a08b2b0dea 0xd945a9867b1af9 0xdfc224c3611332))) (q (q (w 0x10a425f81071156 0x1126214844886ff 0x84c2f4871919d1 0x31dc21581db17ea) (w 0x13942a088890892 0x3415d8105097e 0xc0c381862106fe 0x1394444844905ee)) (q (w 0xdfc00682bb020a 0x1c0c2a084bf0c42 0x17645628aca8893 0x1ac22b0c3030cb2) (w 0x19ec32686cf012e 0x2b2c1078293103a 0x201204bc429097e 0x5cc54845d18c9a)))))))) (q (q (q (q (q (q (q (w 0x113c4d283390bea 0x12fc1bf88bf001a 0x5143fa85410852 0x25c17f85d10bb2) (w 0x11c63b40978ac2 0x2cfc4d286f5001a 0x266404b83df1136 0x150425f85d10bb2)) (q (w 0x22c204bc449158a 0x3b5c085437f8a86 0xdfc0608d7b0ba6 0x10ac2148cfb0966) (w 0x158656087f48893 0x33a2e8c30311c5 0x138429544498892 0xdfc2e9831b01e2))) (q (q (w 0x11240678cfb0966 0x1d4214842b012e 0xc63fd88070062 0x10dc4ac814301c5) (w 0x16c4434870f0bb6 0x15e448982230e0e 0x25e775813480eb 0x1fd2078c3291169)) (q (w 0xd7445a431b966a 0x16c41d5442b86aa 0x2cd43fe857906e6 0x25621d5c7f50fe2) (w 0xcac0938913086e 0x49e2c087070676 0x14fc5958b0111c1 0x5843a487fd09ba)))) (q (q (q (w 0xeac2d881270ffe 0x49e3fa82ff06e6 0x204a1d5ca5b10d1 0x1fea224c5790b02) (w 0x49e0188801024e 0xe0c6948bbd17e9 0x20241b38ed713ba 0xacc17f8807024e)) (q (w 0xa743f441278fea 0xbfe0ae8165070e 0x176a259c01f0019 0x15f46e942ff85fe) (w 0x145e28b842e8ba7 0x34fa2faca971219 0x199476a46818b86 0x1c664d6880c8d63))) (q (q (w 0x292c3e280d31aa1 0xccc3c6476d830a 0x22c60b98bba8f97 0x274245fcae31ad5) (w 0x2b14612436586ca 0x340eb88d89233 0x5745ee48d99232 0x249609181349233)) (q (w 0x2dd21bec37d0825 0x104e1ca840700ba 0x22d2409ca611025 0x39c16b493b944a) (w 0x16846714959856e 0x1a4e33286928b43 0x26b62178ee317e1 0x40e08183cb0a3d))))) (q (q (q (q (w 0x107c2e78d010841 0x26c619b80f08797 0x245407a81ad15cd 0x13bc6b849c398b2) (w 0x13be33286931212 0x27161728d5305d1 0xe424e8c6a51841 0xcdc77643919b72)) (q (w 0x2a4626f8ef694b7 0xf2a505c8c71415 0x32ca1e5c04500a2 0xbe54280ef005e) (w 0x205641d83351029 0xe5448489e11395 0x2a1676c8ebc93c3 0x382255ec79d0679))) (q (q (w 0xb3421743218642 0xaf615e85169583 0x335228bc3291c11 0x12ec2f84acb8f26) (w 0x10a423889b295cf 0x26ce68e8b6d0e76 0x1af436084351549 0x2cd62ca89b4886b)) (q (w 0x2cde2178c9d16b5 0x247e417891f15bd 0x22d259fc1650bb9 0x6dc76f4b5b89a2) (w 0x2eee37d8d1c96eb 0x33d25f3ccc70a09 0x24b25f8c6650cd6 0x24b639d86cf0e0a)))) (q (q (q (w 0x2fde0b7829d18c1 0x1cde2cc853f0e6d 0x17840a681491105 0x291652287f49843) (w 0x302a612c6ed0a11 0x193462b4c5989aa 0x229645287f498af 0x25bc05380491d4d)) (q (w 0x235a630c4790106 0x19343aa48d78b62 0x230646087f48eab 0x34b464e89370bd5) (w 0x1fd22f3c5e707c2 0x172c62e493781da 0xadc3fa4c5d885a 0x3b6076813e856f))) (q (q (w 0x31ce3468aad0d7d 0x22d42c584991805 0x24e4247840698eb 0x224c05d851c991b) (w 0xff43a68a011e8a 0x19bc7058e4507f6 0x1a34556860518e6 0x17c02e846d0e0e)) (q (w 0x1f343da82a88177 0x3c2442187990f1a 0x382c24785890d0a 0x19bc63a874d1272) (w 0x1c1c05d876b1226 0x2ee02f805d08da 0xfec601879f0f0d 0x13542d985190a02)))))) (q (q (q (q (q (w 0x222205dc05f0176 0x1fd2063c0c70182 0xb443fa41938326 0xb4616a87f48553) (w 0x1fd20cfc19f0fe9 0xb4c3fa42d585f6 0xb5e16b87f485a7 0x1fd216cc2d90fe9)) (q (w 0x3a43fa42fb90ce 0x39e07387f481d3 0x1fd2077c0ef0fe9 0x6643fa4305860a) (w 0x11b644587f48333 0x1fd2180c3010fe9 0xad43fa42b38566 0x66e0cd87f4856b))) (q (q (w 0x1fd20d0c1a10fe9 0xb0418341a5834a 0x69e16081a6860f 0x1fd20d5c2c10355) (w 0x25043fa45b391c2 0x33616080cc8cdf 0x1fd2433c9df0fe9 0x2a2c3fa488b93de)) (q (w 0x238657f87f49127 0x1fd24a0ca730fe9 0x2ac43fa49df9606 0x29ce55187f493df) (w 0x1fd2446c88d0fe9 0x2c043fa4a8b9702 0x2ac65af87f49547 0x1fd24a2c9450fe9)))) (q (q (q (w 0x32bc3fa4aff97f6 0x2c0e1608c269603 0x1fd25afcb610fe9 0x320c3fa4b6199fa) (w 0x2b2656487f49703 0x1fd25fdcd550fe9 0x37743fa4c279b8e 0x5a60b487f498e7)) (q (w 0x1fd20abc1570fe9 0xb040f1475f8ebe 0x110622087f483c7 0x1fd2187c30f0fe9) (w 0x24c3fa4bd197a2 0x4c609887f48127 0x1fd2163c2c70fe9 0x22ec3fa4315862a))) (q (q (w 0x27264e487f49177 0x1fd263acdb70fe9 0x148c3fa47338e66 0x320e1608d7a8a47) (w 0x1fd2657cef90fe9 0x2dac3fa4cb39d9e 0x22f645e87f496d7 0x1fd266ac2c11e05)) (q (w 0xc643fa4cdb9dae 0x1a7634e87f48633 0x1fd2135c26b0fe9 0xb047804a6194c2) (w 0xfa61f487f499c7 0x1fd2674ce3d0fe9 0x1f943fa401d803a 0x237e46f87f48fcb))))) (q (q (q (q (w 0x31325aacb550fe9 0x29043fa42c18582 0x294e52987f49483 0x1fd2604cc090fe9) (w 0x204c3fa495992b2 0x2f665ec87f49027 0x1fd2017c02f0fe9 0x2a043fa49e193c2)) (q (w 0x3b607687f49503 0x2e423fac5fd12f1 0x26c24bcc5f90d0a 0x19946b78dc50d2a) (w 0x16dc21546958e0e 0x38bc518442b8b7e 0xd441ab878a9463 0x1acc39a4b918ea2))) (q (q (w 0x313636d862c8e6b 0x19dc36984430c3d 0xc2c5568e0299fb 0x22a46b786bd1bfa) (w 0x34063838e0b113a 0x16fc1aa835d0b15 0x2c542e74d298b6e 0x1a9446686eb0de2)) (q (w 0x23361f285cd1922 0x244c3f885691369 0x314440186650672 0x2c5640488070a86) (w 0x2c54657856912d9 0x150c6288803100e 0x1bda58ac8090e0e 0x1a4a628c715056a)))) (q (q (q (w 0x37143d388b50736 0xc5463a4d518cca 0x281e50386ac9aa7 0xb5a59ec5411679) (w 0x158c5dd4d55856a 0x171c2f98c01193a 0x14f426e8be69803 0x1a743788c2c97cf)) (q (w 0x106421180491546 0xc943e54d7196d6 0x39c417887448f97 0x14cc60c86a50ca2) (w 0x1bfc29886f10dda 0x18d45b34d7b87be 0x34ac178800d0e8a 0x14c427286ed0a66))) (q (q (w 0x29c2178c3df0dfe 0x18d6332866d1b82 0x29c62e1858f1979 0x2d9e26e853f1505) (w 0x3402695c4dd0a55 0x301c0064d7d8cca 0x367e2a084dd1656 0x367e6cf8d2b054d)) (q (w 0x217a6dbc5c119ed 0x36dc441835b1776 0x268c6388b6101ea 0x170426e85411a4e) (w 0x268e6cf85631062 0x181430585bf1bad 0x1b6436e82ab12b6 0xd6c42b885d05ca))))))) (q (q (q (q (q (q (w 0xf8429980f519ee 0x141c42f838d0186 0x268c37186fb0a0a 0x152c2b185c11062) (w 0x367c5f684dd0a82 0x23741ad807a8a97 0x3044d1c00d0096 0x217c6c288310a0e)) (q (w 0x14e425389a107b2 0x367c26e854116ce 0x129c2a5842e894f 0x152e79f841a894f) (w 0x129e26e852b094d 0x4225ddcb6f17c9 0x10ba6c2c97b0182 0x301c64185390186))) (q (q (w 0x34ac26e85410dc6 0x1b8e2cf8cf68187 0x199c3ca87ab12f1 0x199e2df85b715be) (w 0x201c78d8c4910b5 0x20bc333883292f3 0x344d78979106a 0x1414657838d0dc6)) (q (w 0x15041fa850f16be 0x129c6cf8bed09ba 0x338c0618d848ccf 0x199e6cf859f0cce) (w 0x4247798b5d0a6d 0x10ba29bc5411a4e 0xf842a0853913ea 0x201c4f488088dc7)))) (q (q (q (w 0x34371852f19ee 0x150429b86fb180e 0x34ac2538d9f09ba 0x30c63844a78cce) (w 0x30429c842f0b82 0x34ac2a0800b195e 0x39e440440c3894e 0x1b8c07a84a78fee)) (q (w 0x30c46086fb1a56 0x1504609800d1b3e 0x39429b80c301ca 0x34ac6cf84dd0186) (w 0x30e26e85410a0e 0x28e2297c7071b31 0x3d425386e908da 0x15045ae8b670b8a))) (q (q (w 0x163421785390182 0x11b60618593054e 0x1fcc0db8d9d1011 0x14e45b380f508da) (w 0x30c2c9858d085e 0xe34157895888db 0xa9c253846d105e 0x142465a80f516ce)) (q (w 0x10bc29c80c10a82 0x137406185930b1a 0x10bc2a089a1100a 0x137406185930b1a) (w 0x215c75e885c855f 0x3c6c430446d90be 0xabc58a44a790b6 0x10bc5b385390182))))) (q (q (q (q (w 0xabe06185930b1a 0x12ce20d8d2d0965 0x14de26e83ad185a 0x129a259c5030965) (w 0x14dc5b3891f1e26 0x11b426e8509071a 0x3402588dd0d06 0x14dc2598509075e)) (q (w 0x17144d08e530e06 0x32745ae8b670a72 0x15a426e8541085e 0xabc06185930b1a) (w 0x14241d789a288db 0x30c42f88310966 0x2d9c23684bf055e 0xf642e289a10a72))) (q (q (w 0x137472987030a82 0xd7474c862a894f 0x17e4454833b06aa 0x2024789882f101a) (w 0x143c084803307ea 0x115c15780c30b2a 0x14e42368c6516ce 0x129c26e8e530e06)) (q (w 0x21cc0258108894f 0x14e415784a70d06 0x1c0c23683d90b8a 0x164c21784dd1ca6) (w 0x147a061c0c30b1a 0x2112157cc850efe 0x1b7453e446d937a 0x6c6e144a785c6)))) (q (q (q (w 0x199452586930656 0x140e64a88a88967 0x1bec38985cb0e75 0x14de3558acc8a13) (w 0x14e61e0862916e1 0x2e52333c5c71409 0x2e42349c94b14ce 0x1b7c26982e315a6)) (q (w 0x129e0db84a68dc7 0x129c19f82370479 0x1ba61088096846f 0x1dfe0da80fd05cd) (w 0x322a419caf90c6d 0xe54419484580be 0x19dc32986169067 0xa1c1c1485b8752))) (q (q (w 0x12342d28796850f 0x108a246c5e10bb6 0x1b8a211c6531c22 0x90c48248618db6) (w 0x98435f8873847e 0xe961d28a4e91bb 0xac2222c4450b35 0x1fac2f042b184c2)) (q (w 0xce4406491f9002 0x7c1608c2c92f3 0x1fe2160c3ad00e2 0x30fc21749a3865e) (w 0x2c0c006885b00d6 0x25cc4da86f109be 0x103432983ad0a0a 0x342548f2892e7)))))) (q (q (q (q (q (w 0xeb4270842f1606 0x12a471049b58ca6 0x228461644a9885e 0x16642c884a9136a) (w 0xeb4329840d12e6 0x27d4160842293eb 0xeb420689730b22 0x272400642c18ca6)) (q (w 0x30b454886f10952 0x2dac329893711ce 0x32211c3ad0582 0x25ce1d682c116d6) (w 0x12a625484b51c1d 0x22364e486f11119 0x22341d684a912e5 0x247a254c6530582))) (q (q (w 0x15a453b84230902 0x22340068e0f0986 0xb042828b6b0ca6 0xb0625484df075a) (w 0x108e26181650fd1 0x12042118bdd0ffd 0x332a211c2c10a7e 0x2002254c59101ca)) (q (w 0x108e16085430846 0x1b22446c2990bd1 0xeb4010841d08ee 0x11417e491f8ca6) (w 0x39324b9c41d008e 0xadc37b49f580a6 0x19e40d0861e940b 0xb042a188009473)))) (q (q (q (w 0xb0429f87fe94cf 0x2c0e1f1841c95f3 0x18ba58ac9bd15f1 0x20140db81eb10da) (w 0x108c32983ad0fe6 0x15b46768e0290db 0x255439181e90afa 0x1fcc40281b710ca)) (q (w 0x1b6c2fb86170cc6 0xeb443686dd0daa 0x3d22432ca670ca6 0xf04341841d00b2) (w 0x20140db8a7d0c5a 0x5f447685f70fe6 0x108c32983ad10ca 0x15541238adc80b3))) (q (q (w 0x194c02c8809155e 0x16616d8b150846 0x1ffa123c6e51651 0x166160853f00b2) (w 0x1fe2432c32f0335 0x1b9439e486d9102 0x21b2557c6a10dd6 0x164099886d86c6)) (q (w 0x2abc5338af9075a 0x1074035800c955f 0x147c69d83c101d6 0x30343f885910952) (w 0x1642118653075a 0x299c57c85ab0de2 0x1ddc557842f0202 0xbfc3fc44a995f2))))) (q (q (q (q (w 0x34ec2b488810b56 0x5f40cd889f01a6 0x4cc533886d0952 0x202457c8059075a) (w 0x137c4da42ff962a 0x332c2c8884e8953 0x1fe43f880d30532 0x12a44328339113e)) (q (w 0x216c700817d0336 0x2c5402c82ff11da 0x258c45b40598ca6 0x234438985590aba) (w 0xbfc446884e85ff 0xeb409986530e4a 0x5741d541338532 0x4cc40485a90bb6))) (q (q (w 0xcbc3fc88950532 0xb0429f87ff0fee 0x77c2b4805914ce 0xbfc3e4873c8267) (w 0x244c3fc88091abe 0x19e43fb87ff065e 0x23b430f86eb0cc6 0x194c1d687890eee)) (q (w 0xb042b480590a7e 0x1a84661880885ff 0x261448f43ab8d06 0x8420e84751e1e) (w 0x10bc1d58d49034e 0xce43f885990b22 0xeb43ff832f0ff2 0x299c211853f0ca6)))) (q (q (q (w 0xbfc16081330ad2 0x1fda099c0590fee 0x133c3ff42ff80b2 0xb0429f8a670ad2) (w 0x1acc09981270ff2 0x16602c87f707ea 0x4ce5dc86a1048d 0x19e430f82250da5)) (q (w 0x8962118653075a 0x10721d5c9f512e5 0x7140358259009e 0x8540d386a30506) (w 0xeac37982b911da 0x1bf42118653075a 0x13e17f822511a2 0x4b40f880c505f9))) (q (q (w 0x89446886fd034e 0x14fc0278e9105fe 0x4cc1f940c58582 0x7dc5bf81da825b) (w 0x2f8417e812d083a 0x31447686eb0de6 0x194c1d6804f1d22 0x1bf421182c10a7e)) (q (w 0x13e17f822511a2 0x7c476812d0839 0xeb402780070056 0x108c160853f0ca6) (w 0x13e17f822511a2 0x89402785fd0be9 0xb0427f82ff0ca6 0x3165a287f0809f))))))))) (q (q (q (q (q (q (q (q (w 0xf04096cd450595 0x1fac06241338ffe 0x1ffc2d481330eb2 0xb0429f80d301ca) (w 0x299c027880902fa 0xeb430b8679034e 0x3432988ed0056 0x4ce32988ed0056)) (q (w 0x4b419785d11075 0x72c035841d0782 0x202433c81a70266 0x23b430b817d0056) (w 0x299c2118653075a 0x14fc02780d305fe 0xcfc1d5412d8582 0x1fc4072872f001a))) (q (q (w 0x1c1c37986e50672 0x4b417f84230ca6 0x14fc3ff85a9075a 0x13c4048a670582) (w 0x13c075840c809f 0x174c388878c809f 0x15b42be8337084e 0x213441083291226)) (q (w 0x11dc57288091206 0x8420e83c11772 0x19e422b89eb000e 0x37fc254819d0cc6) (w 0x216c37386ed099a 0x34ec66588ed0c2e 0x14fc32983ad009e 0x16453384230582)))) (q (q (q (w 0x1ec23f404f85fe 0x107440484cb0086 0xeac1ee833f11a2 0x1b9c2708dff001a) (w 0x34ec665885b1392 0x28e402c84230a86 0x13c15983ad0ca6 0x166160853f05fe)) (q (w 0xcfc4688d131011 0x377c1998b2c80f7 0x206c40784530b52 0x15b42c0857d102a) (w 0x202433187071226 0x4b637286fd0c2e 0x1ec09683ab1545 0xeb43298a390846))) (q (q (w 0x24dc29f801d0566 0x13c0938a6700b2 0xb0417f83f50d66 0x1662d489e8809f) (w 0x1ee18c8e4705e5 0x32096cac511c1 0x39e65a8b5f01ce 0x1a1c1e7898d0a31)) (q (w 0x21cc39641338b4e 0x8962cc8b7c83ef 0x4fa12cc041037d 0x220a160c07f01d2) (w 0x327417842ff867e 0xbc62b185c70a82 0x37c21d5c4850d75 0x1eac79143dd89a6))))) (q (q (q (q (w 0x101c1e68e048847 0x13d4512839309a6 0x244c720867509fa 0x16dc2df842688eb) (w 0x2ab41198e148953 0x133e0b387d68997 0x69416b44df8b4a 0x23445628e2c89c3)) (q (w 0x13fe0d281a1028a 0x14ea2acc033161d 0x157638184e5020a 0x1746482803d1105) (w 0x17d62d285af099d 0xb5a33ace29161d 0x34c16b46e5927e 0x6446b78d508de3))) (q (q (w 0x19943838333064a 0x108e3ca84228323 0x400983d7177d 0x1e543bc87ab174e) (w 0x1b6c30784d1084e 0x101c22c8bbe87af 0x1d660048e7a8e23 0x200a3bbc1e30ff9)) (q (w 0x1a0c23f4789872a 0x1e263c484fc8f57 0x7da3e4c3511109 0x22e456141f786b2) (w 0x1bf418a82f48faf 0xd3469a48218566 0x311c4f48e0b1bd6 0xd3638383330d0a)))) (q (q (q (w 0x20ee3db8ab71e31 0x275434785b908d5 0xbbe177880888d7 0xc041878ac90fad) (w 0x7c4c147d78566 0x1c0c4f3897a909b 0xd9c506880890cb 0x223619c8ac890db)) (q (w 0x22de2f58c9b0d9d 0x10bc1c6858d0a09 0x120425c84ad0802 0x2d4c06c88f5116e) (w 0x22a475f8683100e 0xf043f8888d0fe6 0x21b42cf8e3f1bda 0x21940828107001a))) (q (q (w 0x1374061853d0ff6 0x200c1b0833f0e06 0x1ffa06cc3671012 0x202419f80d913b6) (w 0x2bf440040d986ce 0x202419f80d90803 0x311c40340d986ce 0x21b657e880890cb)) (q (w 0x25ec5d783b91589 0x1ffc26e853d1342 0x2024434859f0b7a 0x21b643688010e02) (w 0x137429e8e4b1c7d 0x1b3c3ff84ad0e06 0x21a4341859f0b7a 0x2d4c33c804f1152)))))) (q (q (q (q (q (w 0x21b440288651012 0xcfc1b0899901b2 0x202206cc3671012 0xd9c19f80d90802) (w 0x100603a87fc81b3 0x21b61b3880901b2 0x1a0c3428acd1009 0x223638388070e5a)) (q (w 0x33c44686b30061 0xbb45ab488d87ea 0x1fc4271839d080a 0xce421780610b3e) (w 0x12b43f488690fe6 0x384c32a84810972 0x22a434186cb0d9e 0x22343fd8b530cf2))) (q (q (w 0x26641b388090632 0x1ffc381833f06c2 0x200406c87fd0006 0x18144d8436190da) (w 0x21a42df85b71d5a 0x1ff43838361100e 0x21b4400888d0ff6 0xd9c40480d90632)) (q (w 0xce45294361867e 0xc41ce87f10c0b 0x614419486d8d66 0xc44368e47112a) (w 0x1ff41b982db0d66 0x244c2c1869490db 0x22363328e470d2b 0x25b234ac6650d29)))) (q (q (q (w 0x22e45e884410b0e 0xacc38382db0326 0xb1c0468a60916f 0x15a43f8880502e6) (w 0x1fcc4898ebf141e 0x223434a82b3116e 0x1ffc43688070cca 0xb1e40187fd0006)) (q (w 0xb1c436c0751001 0x202406c87fd06c2 0x307a06cc3671332 0xe5479142c78c9a) (w 0x2a9c25282c70ff6 0x1e5444887ad0f7e 0x16dc34186710f6e 0x22a4489859f0b7e))) (q (q (w 0x200400187ff10d2 0x1296310880711ae 0x1292446c28912ad 0x22de06c87f9067e) (w 0x1b843c280b709ed 0xc943c389b70aa2 0x1a443388673065e 0x17e443488a91226)) (q (w 0xb6c19f88b7100a 0x2de38380d90ff2 0x22a434786911b7d 0x160c3fc833f100a) (w 0x2de479145518ae2 0x1fec3d68aa7072a 0x119c1638e6f1122 0x21a4454859f0d06))))) (q (q (q (q (w 0xc3ff85510c42 0x15e42c185711002 0x3643fc833f016e 0xcbc00e40b7900e) (w 0x1fcc61987e88aa3 0x343e883b100de 0x150425f8d6316ee 0xc9460b43b18ca6)) (q (w 0x1e1c3ec84748ca7 0x194c19287210f96 0x1a3c34883b10ff6 0xccc397872d0b3e) (w 0x201438380030ffe 0xec640388030aa2 0x1fe419f80b710da 0xe4c3fd40b781b2))) (q (q (w 0x200455f83c1168e 0x23042cf82ed0a76 0x21a4169870309ba 0xacc17789370ffe) (w 0x1e2c19a832f0fe2 0x3643fc833f064a 0xccc05b87fd0e4a 0x1fe419f88a90d22)) (q (w 0x23c43f9447581b2 0x2ab411f87d713de 0x1fc458987ff126e 0xcd4192833305de) (w 0x21a44548467065e 0x201438387250ff2 0xcfc05b87fd08ea 0x15f440040b781b2)))) (q (q (q (w 0x37f43fe88c1116a 0x64475e87f1064a 0x1ffc4018a850cca 0x2014177801d0666) (w 0x119c342868d065e 0x1c9405b88691152 0x2de06c87f9067e 0x59c07685951001)) (q (w 0x1d0c13a837902ba 0x24dc5c089ef0fe6 0x1ff423ac32f0ff2 0x3643fc83350fe2) (w 0x41c530472f867e 0x18f23a1c315061e 0x278433085f705d6 0x12841fe83f50c16))) (q (q (w 0x1e5411f87bf03da 0x1dd432181670d32 0x30cc421868306f2 0x1d0c3f982cf04ea) (w 0x1bf41928dc5065e 0x188435988d1042e 0x200c33283350fe2 0x3643fc80b71012)) (q (w 0x1cbc00187ff067e 0xbae562897a859f 0xb3c06c85510ff1 0x128668e842e859f) (w 0x27ba2a8c0d91345 0x68404983351b16 0x2dc40488d10aa2 0xc3fe80d90ff2))))))) (q (q (q (q (q (q (w 0xcd423a87f08aa3 0xcfc00187fd0aa2 0x1fe22a8c0d90ff2 0x99412c447588ea) (w 0x3a7435e862d0c56 0x1ff46e2839b154a 0x199478d832508ea 0x1fe416d88030bf2)) (q (w 0x11d62a085ec8737 0x20043b987fb0b8e 0x22d452e8457090a 0x9e413287e90f1a) (w 0x182e55286bd0d76 0x210c397c0930fe5 0x37143058433065e 0x22ac32f4743864a))) (q (q (w 0xc04176880114c2 0x25140b382d70c3e 0xcbc1bc82b30342 0x15443ff87f90d66) (w 0x85c16788050736 0x36405b880911a2 0x65c4ab42ed867e 0x9d413c87f30fd2)) (q (w 0x1d0c33182ed04b6 0x15443ff87f9071a 0x85c16788050736 0x36405b880911a2) (w 0x1c843724279867e 0x1fe419782b30342 0x85c16788050736 0x36405b880911a2)))) (q (q (q (w 0xbb63fe8279067e 0xacc0d086f109f5 0x160c391832f0dae 0xbb41928dc50c16) (w 0x1ffc3fc87fd04f2 0xb3c402839b0aa2 0x2dc40488d1042e 0x27ba13cc33f01b2)) (q (w 0xcbc0d08093126e 0x85c19f839b04f2 0x201405b880911a2 0x111c06c87f9059e) (w 0x1fa213cc0d90ff2 0x24c3f98c33111a 0x1fc419786790342 0x15a44964093866a))) (q (q (w 0x95c09f85c9059f 0x2c402184410136 0x200426282ed92de 0x1fc4041815d02ce) (w 0x13140b882ec8737 0x1232176c7f10106 0x190c251448d971e 0x2e3c79644fb8bc2)) (q (w 0x15465c6847388e6 0x13ec34b87211b51 0x20042a885f915b2 0x1f843c7827d05da) (w 0xde43e5874b0f86 0x85c3f4839b1716 0x24c40185f9066a 0x2014197832506d6))))) (q (q (q (q (w 0xdb44688279100e 0xcfc05b88090dfa 0x3922049c0d90ff2 0x2a2c22087fd1172) (w 0xacc3f88301062a 0x1fa4144809284fb 0xcbc13e87f31866 0x3643fc833f066a)) (q (w 0x201c05b880906d6 0x2ff4251409384f2 0x24dc3fe8efb0af2 0x130c6a444fb81a6) (w 0x15f423944c38c9a 0xb5c26187fb091a 0x2c7412e87c109f6 0xe6c17683791002))) (q (q (w 0x1fcc61987e90512 0xcd43f8827d064a 0x1bf406c87f9067e 0x234410b836b06da) (w 0x201c05b88090d36 0x7440182b304f2 0x3643fc832f0126 0x4401c8d0a8127)) (q (w 0xfda008c40707fe 0x96c1428291124e 0xd9c45883811002 0x22b201cc16f100e) (w 0x2de40387e91432 0x200213ec8791011 0x26f440442ed8b8e 0xd6419b8d8886db)))) (q (q (q (w 0xfde194878a8737 0x123641580031051 0x130e31e87810c81 0x393a27dc3df1c69) (w 0x384420d449d893a 0x81e10387f28aa3 0x1fca08fc11f1c4d 0xadc168419b8336)) (q (w 0xc7e15a831e8c87 0x1a5e2b48ba10a15 0x1d7a378c5bb0a35 0xf245da41318262) (w 0x80c3f947438d0a 0x1d7e47187f28407 0x121477885151641 0x296c46e87a312ce))) (q (q (w 0x60c0c28ca30e8e 0x135426b82a5150e 0x3b6c20145158652 0x1e2c02f8019191a) (w 0x145444f895501c2 0x1b5c26b84d50652 0x14561528337150e 0x123c37087090f2d)) (q (w 0x101c4e587b50786 0x161400c81b70806 0x123c10c440780be 0x1c1c384871d0f2e) (w 0x25b46fe88be8e8f 0x1d1c37087b50cca 0x33ac28e89e508c2 0x1f84203874d01f6)))))) (q (q (q (q (q (w 0xca43c3878b0f1a 0xcdc543889f12aa 0x11bc36840fb854a 0x399434d8f0d177a) (w 0x1bac60d44078c8e 0x147621785cd1922 0x154e39e85531311 0x2c4a3a3c293045d)) (q (w 0x256c78b878188ce 0xdc0f747858db2 0x28b201bc185121e 0x12ec66647b58a86) (w 0x1d042e185c9085e 0x2fd40ed825304a2 0x24c37e82b305fa 0x15943a242518fe2))) (q (q (w 0x1ab421787cf0276 0xa5425784bb0ee6 0x11c0418a1f0152 0x241c2174295809a) (w 0x2ba2b2cc23098a 0x159414f884b1a6e 0x249c10a831f023a 0x11c02681d1052a)) (q (w 0xacc128809305fa 0x1363f883730dfa 0x1f3c25784c50941 0x3b208ec84b015e) (w 0x2b92052c595014a 0xa7c126847f0146 0x20c04287cf197a 0x165408e80a50152)))) (q (q (q (w 0x1143ff80cb0dfa 0xdcc083804b00a6 0x58c3f4804d0fe2 0x5740b3880102be) (w 0x20c7748096814b 0x170c57240978422 0x12bc25d842f0e26 0x47605380a9049a)) (q (w 0x2a408e84c5053d 0x165409c40a7814e 0x1ffc06480030ffa 0x29c03f800d020a) (w 0x7462a18b34823b 0x3403c8105019e 0x8416b424d9002 0xacc08e824d04a3))) (q (q (w 0x10ba08ec0971002 0x2563898927012a 0x21c2e3824d95ca 0x1f3c57240879336) (w 0x32409b8095052b 0x47412b8087001a 0x1340528441012e 0x59c400837302ba)) (q (w 0x58c3f4815f0fe2 0x34064831e809b 0x25c17d8987042a 0xc5441082d5038a) (w 0xc043f886fd0882 0xa340c98cb2810f 0x72c03382f511a2 0x1fa40268301010e))))) (q (q (q (q (w 0x574159815f02c6 0x298409f404d8dfa 0x29c0428294810f 0x12c02880970242) (w 0x1a0c1cf804500a6 0xc3fe89371d3a 0x42c40187ff100e 0x13400e815d06e6)) (q (w 0x12e447240a58fe6 0x1f3c58485970116 0x23441b5873b1766 0x14c32289ed0dd6) (w 0x1a6c3f7810b00a2 0x13437e815d014a 0x1e6c5808a40814b 0x1bf415981290c9e))) (q (q (w 0x17ba053c1cd0602 0x151404487390ee6 0x1e6c308888b0e52 0x2a2c0748a610326) (w 0x31d4053831511a2 0x57415980a50602 0x226026801d0dfa 0x3040648d531561)) (q (w 0x740ae82b30112 0x1d12044cc7b009a 0x1dcc09186a50e2a 0x24c03f82c1026a) (w 0x3422087e9014b 0x13437e815d02c6 0x57c08381050b8e 0x2002044c08918f6)))) (q (q (q (w 0x22604480a782ce 0x298437e80a50019 0x31ac0e8800c814b 0x342a060c5950e66) (w 0x2424059884509d2 0x200c40380a504ea 0xbc43fd85c7035a 0x3043fe80030ffe)) (q (w 0x1bf404982fd03ae 0x4943f9801d0566 0x1ffc2e38ae9061e 0x75c06087fd0006) (w 0x58c04987e905fa 0x7437e815d0566 0x31ec0268089061e 0x24c16a404d814e))) (q (q (w 0x1c0c2d98441020e 0x1341b982ef0ffe 0xbbc3ff4089824a 0x2260448c7a814b) (w 0x306338893915bd 0x20241a786b30761 0x13405288c10ffa 0x18040538c7b06e6)) (q (w 0xd3c00e880510ca 0x1ff2064c04d1012 0xdcc05288c10322 0x13440480a718f6) (w 0x201208ec0c91006 0xc9425286710a5e 0x486199834f1226 0x17e42978e3b0021)))))))) (q (q (q (q (q (q (q (w 0xe542098f231636 0x39bc23a87ad0ff6 0x4842b48b790b06 0x21a4199859f0b7e) (w 0x324401811d0e0e 0x23040b187fd0fd2 0x202405282ef069e 0xc043f9804d06e6)) (q (w 0x57c63d80a702ce 0xaf4006404d8112 0x36ec54e88b48113 0x1b92052c167065a) (w 0x1c0c63740c98af2 0x48632c87f2823b 0x35ca094caa31025 0x3ac4d641378df6))) (q (q (w 0x58e2a189c082bf 0x2fda0c8c6fb18b9 0x17346bd428d897a 0xa7e2a08c00852b) (w 0x2dfa143c369050d 0x30c75142bd86d2 0xbc60b789d885df 0x397217dc4e51241)) (q (w 0x3740c5430f8dfa 0xc5611c84ca8317 0x18e218fc6f90985 0x2b1446c432d8df2) (w 0x104e2a085e68763 0x328a1e7c3cf08d5 0xa2c3f9446b8306 0xa3e14787f28517)))) (q (q (q (w 0x1fca0cac1950fe5 0xa043f941938326 0xa5e14b87f28503 0x1fca14cc2990fe5) (w 0x192c3f944758caa 0x128632b87f288ff 0x1fca252c64f0fe5 0xc0c3f944af8ca2)) (q (w 0xc1618287f28607 0x1fca14dc29b0fe5 0x7cc3f942838506 0x1ce03987f283e7) (w 0x1fca036c06d0fe5 0x1ac3f9406780ce 0x6660cc87f280d7 0x1fca180c3010fe5))) (q (q (w 0x7143f941fb83f6 0x71e0e387f2838b 0x1fca0e4c1c90fe5 0x7343f941cf839e) (w 0x65e0cb87f2839b 0x1fca0cec19d0fe5 0x7c43f9407180e2 0x7e60fc87f283e3)) (q (w 0x1fca0e5c1cb0fe5 0x7f43f941ff83fe 0x81610287f283fb 0x762100c2010fe5) (w 0x77c0ed41d983be 0x6a60ef81a883b7 0xc220d3c1df034d 0x77c150430983be))))) (q (q (q (q (w 0x12ee0ef86608543 0x1e2261c1df0cbd 0x77c183407983be 0xc1e0058a9283bf) (w 0x299218cc3191125 0x327420c44c58ada 0x66c30d44cb8a82 0x185c11581a68a8b)) (q (w 0xa6410245658c36 0x18460e686408bcf 0x1d6a31cccd70c35 0x93c0ec464190e6) (w 0x192e23a8544849f 0xcd406f8be30021 0x2ff449581870172 0x15e41ca86371bc6))) (q (q (w 0xb245fe40b9959e 0x1842327c5790c6e 0xc0c17946118e02 0x1c843064651839a) (w 0x1e12165c2cb0dba 0xb9417482ab047e 0x1c1c1a48f170666 0xa3c0cb82008cab)) (q (w 0x7e4793800c8caf 0xc0c2f341f98042 0x32240ca89988bcf 0x129232cc3030406) (w 0x1bac31d864503b2 0xe0a31dcc1b0d36 0x13c4497465f860a 0x13b60c2891709da)))) (q (q (q (w 0xa0e14782830429 0x13c60e6830313b9 0xc0c1f680530f41 0x27ca1f6c6111332) (w 0xeaa010c021003e 0x10c05643ab8d0e 0x288439f40438162 0x9c0d346618e82)) (q (w 0x9e30e84550452 0x1e20d3c93705b1 0xa8c16b4455803e 0x405d8c308e67) (w 0x73443882f28177 0x20143cf80bb0606 0x1df43fc87f70ff6 0x140419b833f0f0e))) (q (q (w 0xc50b89db13d2 0x2ee2de870f127a 0x1e7c000805f1861 0x6740ff475b8efa) (w 0x1e7e332876c8f0b 0x311c4f48e0b1a51 0xbca3d0c7070d0a 0x220a3dfc1cb020e)) (q (w 0x282c72c47c381ea 0x19242fe86ab08e2 0x1aae1ef86ff159a 0x14fc59588a10a19) (w 0x3b8c60947d189ba 0xb342c8811a8faf 0x34208dcb670fae 0x5f416b40d18232)))))) (q (q (q (q (q (w 0x16641d9850c8233 0x1b7456d8aa8859b 0x6dc11e8a7d0d06 0xf8c0e785ce8fb3) (w 0x1fce14d82068fc3 0x11fc2fe819d12d1 0x204e1b3812c833b 0x260a410cc071905)) (q (w 0xae432c48298772 0xa2c14081ab042a 0x12bc0e682050406 0x1966011884c8357) (w 0xbcc17c817b0409 0xbe6147820682f7 0x8520a5c5bd0295 0x129410248438502))) (q (q (w 0x8fc4874845839a 0x227a11fc2611c8a 0x3ea425c01b0032 0xca423540fb8a2a) (w 0x1a64705446b913e 0x2196194876a909b 0x21b660186990d75 0x56e335815b0e45)) (q (w 0x80a411c6fd1045 0x1b43f9417b82f6 0x22747118e9e8407 0x17e44db872d111e) (w 0x624306472d8e0e 0x11bc72b47f38ce6 0x12c46b4853a90e3 0x161444f44b190e2)))) (q (q (q (w 0x364c19b8b910306 0x223607b80fd036e 0x208c488805103b5 0xa1c14c8b530526) (w 0x208e18183670706 0x103e6fa840f158d 0xc9c3a686410f0d 0x227c0c581891d42)) (q (w 0x36e06d85f9054a 0xefa0c4c19306c5 0x2b1c79280450cf2 0x1c451842f0b96) (w 0x2e36286c30016 0x62e1b383030f7d 0x1ac09081cb0bcd 0x48434d87e0877f))) (q (q (w 0x1b162d58e1e8d87 0x185635086150da1 0x3c9437781930551 0x1bec35085cd0e76) (w 0x62416c47bf860a 0xfe2450c3050cbe 0x25220e4c4a50392 0x129c29c83f9836e)) (q (w 0xa3c369453986b6 0x187a147c4750cf2 0x31a2455c4750336 0x22b637d85c7135e) (w 0x10bc5ae86a11d35 0x171c60885970b1e 0x331c33b88aa8b2f 0x1f9e32387e6916f))))) (q (q (q (q (w 0x2b7445cc92310b1 0x7c03b48bf8d36 0x1a9c145821491b3 0x1cfc3a083870e2a) (w 0x238e0ba899091c3 0x1a9c10a819712a1 0x34fc3a08715085e 0x34c20cbc5fd0e7e)) (q (w 0xedc51a48e582ea 0x1cea1dbc67d0346 0x26bc23b8aa3130e 0x137429e8e3f115a) (w 0x22b233ec5c70df6 0x14f471f874108ee 0x2eaa476c5c709ba 0x23c65518507185e))) (q (q (w 0x240e4e88681085d 0xe2467185e51d05 0x1cfc4d4828b0216 0x1bbc15d82b9042a) (w 0x13c431f88b105e6 0x240c37c8303039a 0x5cc691463f86ce 0x223c32b8802920f)) (q (w 0x1b1c34183c10092 0x202c2848ac7098e 0x1cfa263c5c714e2 0x1bec2e38c230146) (w 0x195e43e8d208147 0xba41e0868301ea 0x171c0db823707f2 0x202e0b983868d8f)))) (q (q (q (w 0x229a03bc1c700ed 0x129414c8add1312 0x3482447c69b0fde 0x1be431d864500a2) (w 0x306c375869b10fa 0x19ec367463b8b8e 0x10bc488c4b9114f 0xe1a48fc63b07ca)) (q (w 0x1b3c22585050bca 0x10bc5a985930972 0x153c4e886ed0e2a 0x179634d87ef15d2) (w 0x202a490ccfd085d 0x163464e493d8532 0x1f3c2a185f30bde 0x1bbc503416382c6))) (q (q (w 0xc0c4d4874107be 0x1bec2e383671c6e 0x7741bd81fe8bdf 0x1764115800b0146) (w 0x2fe442a85c71e4a 0xa6436886a318c6 0xb4a005c121097e 0x310c37a873f06f6)) (q (w 0x1bec2e38413135e 0x10ba1bdc29f0a82 0x1cfc4cb871308a2 0x1bb439e44138e82) (w 0x170c217852b0dce 0x81a228cc230e82 0x19ba295c2270456 0x66416845d98326))))))) (q (q (q (q (w 0x72c08388de8be7 0xc042ec46e78602 0x9c613884268bb3 0x15e424c8c211a35) (w 0x8140cd865a8f9f 0x17d442e420583fa 0x360c2bb85e10932 0x1ff43fd857902ce)) (q (w 0x2ea429845f58ff2 0x1cfc3a086ed1886 0x17d4400485d8df6 0x198c1c688aa8beb) (w 0x24fe02687f69157 0x37846e288ab1005 0x1acc40284cf1bc6 0x176c22d8efb0af2))) (q (q (w 0x133e3fd85790bc2 0x133a455c01717d5 0x1ff42fa832f014e 0x17d62418ea8899f) (w 0x175a071c5a501c5 0x133c3fc49459842 0x8341af44cf9002 0xeac3908cf8841b)) (q (w 0x3714305435f978e 0xd7c0198d1e8757 0x2f1a305c0d314c2 0x378427a87970db6) (w 0x359c5cc838d0f16 0x1c8430582d70546 0xcd419287f10756 0x3ab439787f70666)))) (q (q (w 0x201470388030336 0xc3ff89a3100e 0x182e3fe87fb0ff2 0x10bc33d808b045d) (w 0x28ac39f81930e26 0x252637d85c71846 0x314c351831d06dd 0x171c271858f0a12)) (w 0x31d8df6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,712789),(2,31133049948873632766033936),(5,42374030983496678764931248249780838440),(8,24181209923200708931395602),(14,127008962437172),(16,70126147137343280271925381),(18,990879889489084549),(19,4787215711312213236697871264686121),(22,71335183677961896652873934),(23,8117540287062052216884),(24,1013416031312281672),(27,727939574434689301094127222825),(28,42374132432676248076738143057829658704),(29,235234904478833254124061311020),(33,7674638256168252833927),(38,100609676443681),(39,132506520821961),(42,7969930299079092658311),(44,572019281996030039),(51,79723788034088),(53,110510113611816),(54,79723788017704),(56,110510113595432),(57,110510650499112),(58,8523620437),(59,60452748093337568881442856),(60,900795251014271017),(61,8449478081103512387636),(62,628947897750361596845895303334),(67,8117288054693641109556),(68,74357276762474696936571012),(70,8523364137141049639047),(72,9372076524908358353095),(73,1564855),(74,9408969993260071264399),(75,6383294111765681569937),(78,33247747683392912806502438),(80,382836208453361669),(81,9408924968811555815614),(82,279803768650377839462108799022),(83,15032918049),(91,1080943082788888617),(92,30528955996465791177752617),(93,900789752046477365),(96,67077122334797),(97,123709488275657),(98,85768417296416),(99,9408852906269715112083),(100,6567779533911507894324),(101,1736791),(102,100067571884085),(103,1753300),(104,7748474770410060284051),(108,12953575607),(109,255046176864317351786891681798),(112,3099179116718851145732),(113,53332421550106),(115,8449577176790337634356),(116,86321663090740),(118,8117526747124300087348),(119,117107988668468),(120,3320765255823653191724),(121,116558702747783),(125,18777292767210844236467410588609576988),(129,423386198628032519),(134,14362787991),(135,131954818285649),(137,1085473625350602804),(139,27203708975712865108738092),(140,97866467409957),(141,77077101647232625978974365),(142,7932924208294592167999),(143,631415313613957886343189332114),(144,132506789158952),(145,121508518387858),(147,869295340913229876),(148,671110017394835484),(149,772461571086615318675224158595885870416136884858881622020),(150,7932969250889076342836),(151,9408924955616275120230),(152,9408875411621320851508),(153,508963389251969103),(155,1148549861811642583),(162,9408924968811555643564),(165,88860733678588561841373224),(166,53332488618047),(167,9408924968811891384480),(168,15089819474207067652100),(170,549493036112060435),(171,106115287662644),(173,549501282114150470),(175,8043753310768690602117),(177,1148541614333436064),(180,6789068413999151546420),(182,7248511027),(189,609136623815170812868958421032),(196,9408708777334387671080),(197,9408807857626910089256),(200,9408875425917187055816),(201,95118829191208),(202,95118829854760),(203,5172623585556725330058719677366312),(204,90718635196456),(205,125905154768936),(206,1040457422299242536),(207,828757449729155124),(208,125905692565556),(210,125905155432500),(211,959367886706810932),(212,1026915284114505769),(213,4685801179857093708947682840977448),(216,391853303446970375),(223,17531416839961858464342022),(225,7637744768020833730696),(226,100617059360808),(227,96218475716648),(228,9076883578784056729640),(229,100616522227752),(230,127005875298344),(231,127004801294376),(232,1013427027636887699),(236,819750800901324841),(237,1035923583015108649),(239,101717039816745),(241,85767611654165),(248,101716034101288),(249,101716705206312),(250,126455716831369),(251,572024226576769071),(252,64986515060305552884154408),(253,128105520898088),(254,6789194543930004275240),(255,8560118009300832780328),(256,8560081975006121230376),(257,72846340749784110129520680),(258,4868347817747552351949180765634600),(259,8560118009300698333224),(261,14905478154053499658272),(262,38083524784860919811653676),(268,906210194089666827543739220009),(270,463926289976598566),(274,7859236301295347466385),(278,15906668685),(283,9408839333338694475817),(286,495452588557656105),(287,508962286787223593),(288,648580475258634272),(291,1148548762098712766),(292,105015844151461),(293,62871743399174749788635270),(294,631421359313084214302330724495),(295,860287595594170409),(296,801722106727407668),(298,72846340893926240267346056),(299,16040190086),(300,21460573363691889757585447),(305,2271852729299684337516471925555249),(309,8449626711987856973876),(311,382851053202341893),(312,34155475169369098644045873),(316,12819292273),(317,752686888506613150203798364169),(318,17046446135),(320,106114751782952),(321,132503634845736),(323,1148550409084141743),(324,132503634845841),(325,106114751766568),(326,8892253987565024190600),(327,1085493418237730856),(330,9408879927867479810249),(331,106114751537192),(332,132504104607784),(333,132503030603816),(335,1148541614467653792),(336,8855234388183684874281),(339,8302003219252859297939),(340,101167016476724),(343,70126220505419381507285014),(344,508963388110790697),(345,12282388532),(346,12550823988),(347,12013690932),(350,9408965512754818982063),(351,837771247731761301),(352,8117288054693976645684),(355,72846562322415717403254985),(357,454914693212176404),(358,8449581680390233628820),(359,631423777865852862192739287216),(360,828760198978109492),(361,101167016345652),(362,9076653869361651695668),(363,97867541938228),(364,101166076821556),(366,12214853719),(367,68010047270111171421732997),(368,4058747614811174461495),(373,74357239941050192614580356),(374,140202699579488),(375,74357424422003927749927046),(376,869295895434469521),(377,855785096552431766),(380,72846340749789059206938664),(381,69521425950597087592112275),(383,105007051874326),(384,101717106917416),(385,106115288719400),(386,106115287646248),(387,66498963696978244131717255),(388,105565532897321),(390,161084695289934),(391,1148555359906357420),(392,77077913403060406514606263),(393,8523210791),(394,69825900978223),(396,9076829514694921470004),(397,959372835784204340),(398,5172611204040269507005712136847517),(399,631419546256495281921452195974),(400,252559415014348375391522316294),(401,97315973308454),(406,5172633488774476053746941877870742),(408,27203708975713965157335084),(417,631423777755140872551546732710),(418,508942495712141344),(422,572019281995948097),(425,38387490413867435091746860),(431,4169428078154524205076),(432,125907034955959),(433,140200686117036),(434,8523265057949247488175),(438,17046364215),(440,139650796011693),(445,631418337109265191664566198324),(446,8302007725051845279901),(447,1013427027905683604),(450,1148524020200997024),(456,267425577478554614064260530222),(457,69824156344390),(460,454917443333464069),(461,1819524072674353205),(462,8892344059559383851165),(463,9664208929),(466,6571780516258744250361220679401476),(469,347123740446362067213714683618920279523372),(472,69823436044559764602110084),(475,1130529414310109317),(479,8892235973168259457064),(485,574474001738252496559116836999),(487,69825901289551),(488,255046176790498861839869681708),(491,138851988951687378464763212895256414945320),(493,855785096552194183),(494,549493036313665555),(500,1031425479670808628),(502,38552297673994586739378987887391768616),(504,42373807876991340754220011892117749894),(507,222104905957420),(508,495452588020785193),(512,14228119649),(515,77077913371533560258298049),(516,110621361578704934185582662),(517,1148541614467752086),(518,1278005),(519,9408825884121792848022),(521,347128892908865280537630828367035428610212),(523,382846105198592005),(529,252566972018359216770139103300),(530,9408924967160810750004),(531,224306412503116),(533,572009384579162156),(538,279807093676073700546348187692),(539,67076719624269),(541,33853944789817235360546820),(542,9408924967152153706548),(543,11953868503918762827785),(544,81922609283100),(546,1008927827197304988),(547,1278017),(548,116558702321757),(552,77077913403056558559535294),(553,69825498636335),(554,900801848285380649),(562,62129655373895),(564,423388948615282714),(565,26296165957182364370239506),(566,963886877013344311),(569,29319255359548623061090336),(570,132506789388328),(572,126457260597391),(574,77078097798420454123036742),(575,128108608659496),(579,631424986976031819071848169606),(582,117661972742198),(584,8560329705973458854023),(590,508966136420245521),(592,128108474212392),(593,831929559901807477600748306448),(594,132506789404712),(595,463909248687333417),(596,224308895670348),(599,128108608430120),(600,4990069520931802880668074622763153),(601,279804977649876333548764725277),(605,1080992018976014377),(609,1080992019110232105),(610,6510305312),(611,190835670147466939641136873792104715214262183675093032),(612,1080987069898621072),(613,70125999554384591188443332),(615,8486511196784580624424),(621,14647120165776485146642),(623,277329702218876501125675712577),(624,1031422181135917108),(627,8560329705974398378119),(628,328789163828887559),(630,3800484189481346703401),(631,4169419070954866769973),(632,9408879915220948369448),(637,9408879932815282159817),(639,631418639340751628215162019892),(640,8523595823),(641,38387453461827544915828780),(644,140203706245335),(648,9076816019291618295955),(649,1035947224730230935),(650,2292127712169979114290333222248476),(651,30829563962234631967006726),(654,77077913376038259665854668),(657,8560320691626237272116),(661,8744801627218558124072),(663,4685936907269448351788),(665,999917878962077846),(667,76775645023141755612676297),(668,67103352950395507508174889),(674,8560320698773867495464),(677,534852968530387177593239650436),(679,1148555360108077246),(680,72845824385085578860331144),(681,5172633493308648957171489309204512),(682,1148550411634647206),(684,4981035277801776291860),(685,1148541614736023735),(686,999917328065290387),(687,8302003219252859297927),(688,9408924967160811806772),(689,1040455223679312073),(690,70126147164355527891656745),(693,1837521980522930254),(695,53332421115933),(697,1085497268072390852),(699,436895898267099168),(703,508960089374457885),(706,22542538678277),(709,2576145823130181102813050780991534),(715,9408924968811555791005),(718,9076811512392650924188),(720,53332421566486),(729,101167351889972),(743,1071984270166769830),(744,34088551882759),(745,38387490413872933992087596),(748,100616924201000),(754,77077913371531361167876286),(755,72846340790326953545629736),(756,1085493418036633776),(758,68010268698602296885616785),(759,5172608728160043321765123952402472),(761,6789203541231573303336),(762,53332488609865),(765,9076820505846466666662),(769,27203967239142594794635270),(770,828717862478225437),(773,77077876473532466423398440),(775,454917444139032612),(776,8560329705973257527336),(777,8892371098751414640836),(778,77077913376030013127254192),(786,9408924972660920164535),(787,7121298997547969519761),(792,56629546852399),(793,1076488417469587590),(794,34156176055558711644823556),(795,454914145604149284),(796,70126147164355529032523829),(797,631422266339584911787089641646),(799,631419243803620891038474215464),(800,463924641380343855),(801,828752501322965044),(805,8892362092100639424552),(807,454916894383218741),(808,8523265061247782141992),(809,36876222377814964734115884),(810,4685977453959947149334),(811,77077802664043672013160598),(812,972895731307323525),(814,1049465172316979241),(815,869299193498730536),(816,9408947490108697198764),(819,9408852906269715587232),(823,101167352021044),(826,119989282180510362326441990),(830,631418941572175005576693481524),(832,1148544913673773246),(841,277326377230047099992343412756),(842,572019281861713973),(843,64383048193584835601342500),(844,38085258954455229361668140),(846,70126147164364874680680500),(853,628946084029577262529404018834),(855,85768417239069),(856,508962289404780617),(865,9408924972109150609448),(866,53332152868902),(867,77077323003596328080433193),(881,255045269911689216583218282500),(882,6567779531162728824884),(883,968374534258720808),(884,6383294111765480226956),(888,47834259382294),(902,70126147164364328548991125),(903,8523595835),(904,3726625152293264719880),(907,986394433817075869),(908,68009198625297741770047516),(909,12483657775),(915,1148555358832697527),(916,594283158466672309414565298359),(918,38387195256956705952972844),(919,125906362728488),(921,90169886015539),(922,1031386441974095889),(923,7933059331129169125523),(928,140203706269886),(929,55617339782623201728323657),(931,8892393599154546573452),(932,436900846605959197),(933,213858904293420),(934,218254266122244),(935,106115221545127),(936,222652312633348),(937,224851335888900),(938,9408924972110761762992),(939,100061397131317),(940,12215050373),(941,982955222269371850474635305001),(942,3350793),(943,72845197092194933309243432),(944,1040457421293019176),(945,3252501),(946,53881573171255),(947,508963389318815791),(948,3350805),(949,4169455102501000265774),(950,7969952765943562543145),(952,2400521),(953,123709890871453),(954,62129655373872),(955,116558701961237),(956,3350821),(958,3252519),(959,30239925542919),(960,33854018585813373099032620),(961,216057927548972),(962,70126146975193350708174888),(963,217707194990636),(964,1026871298280202260),(965,222105241501740),(966,224854020571180),(969,213861052039244),(970,216060075294796),(971,222657145061452),(972,2361444478803599786012),(973,74356280539203979342659716),(974,3350845),(975,7969952768692341612585),(976,572019281996021844),(978,3252549),(979,3431477246563149266988),(981,8191291231262276173935),(982,3252551),(983,3318087),(985,218259904036963),(986,1013427027636887685),(987,217709342736460),(988,15053052124237509918810),(989,33853944789819433645621292),(990,1076477972109123721),(991,77077913299463870181965864),(992,3318097),(993,83017289097269),(994,486444288650321940),(995,8892371100951109099721),(996,47832715681845),(997,27448057902),(998,486444289657053225),(999,4169401056556357181493),(1000,544758604907589913963547304068),(1001,1085491219684565152),(1003,7969952819826344042629),(1004,631424986090592553798444965929),(1006,47833118335026),(1008,8781695141206379520040),(1009,1085494519158907081),(1010,4888650045273899197649841059971124),(1011,8892402627248280838349),(1013,85771571437601),(1015,1148550411634614491),(1017,55531914305581),(1018,1040457421494190213),(1029,1013416031782568093),(1033,9408807857626910064692),(1034,117660630351958),(1038,8892375591354986004653),(1039,70126147083293487807922309),(1040,544758907139085328025107210293),(1041,77078097884010841973907496),(1044,8449581681490282053765),(1049,55531042054180),(1052,117661972824128),(1053,18611220419660878860834362446597111824),(1057,869296994543566888),(1058,72846303856306410151280680),(1061,37936842579973),(1062,2555885701585613997431846007586860),(1063,72846340902928491451121790),(1066,9408924972110761763009),(1068,77078282337941882249027756),(1069,1085493419445952713),(1070,77077507502624395243356350),(1072,31132976175398240467075076),(1073,463922444504809545),(1074,4169455102501000224814),(1075,101164264759348),(1076,8523595838),(1077,8523595831),(1078,2555863417153749595076360365522985),(1079,59379802611780),(1080,1085497266461532336),(1081,61026586763311),(1082,463909248217432086),(1083,463922444504735766),(1084,8523620407),(1085,1071984270166614182),(1086,140203706269907),(1087,67624126308374),(1088,53332152950839),(1089,34088551882774),(1090,47832917008437),(1091,10469744725),(1092,9408852906269715611798),(1093,124806919127092),(1094,463901001746030615),(1095,9408924972110761697320),(1096,33854018585810625662386222),(1097,9076667383459068690484),(1098,101709120978984),(1099,8338387735762541396008),(1100,1040457422434017446),(1101,8523368657784919367830),(1102,8523726942),(1103,30240126828564),(1104,9408708769086909612072),(1105,968384434159108228),(1106,101709120962600),(1107,8892402614602286104749),(1108,8523726910),(1109,222852783928990245327164710933),(1110,631418941572179510276503748808),(1111,30240126607365),(1112,9408852893623251296413),(1113,1085491219885859022),(1114,3320765255823988736044),(1115,596756317982466026143079628840),(1116,631425289023127385977436897457),(1117,101165607051316),(1118,117110337593396),(1119,9408970013605063614672),(1120,1013428127953821748),(1121,9408695262688423854230),(1122,8560262140434176327816),(1123,9076843046387410083975),(1124,7969952819276588228755),(1125,100617327526020),(1126,9408884439713444389047),(1127,7932955736241568268423),(1128,140200551833772),(1129,15301746797),(1130,56631627382820),(1131,8523620417),(1132,900801848755167366),(1133,46733808001044),(1134,4169324478868675223593),(1135,7932928714642998607924),(1136,631423777496845907179510956072),(1137,1148541612991119505),(1138,1013416031782543505),(1139,7969952819276588228756),(1140,53198639728292136364343429),(1141,9408947493956988068030),(1142,631423777459965941927145701566),(1143,631424986754742959876469121207),(1144,68010047306144916779876404),(1145,69823350833184),(1146,109960826789897),(1147,3320765255821304053764),(1148,436889300593090577),(1149,8855482116403384385732),(1150,53332622835789),(1151,72544109497576525491961989),(1152,178676679950412),(1153,1148544913673650366),(1154,34088551882790),(1155,8892344075503711821981),(1156,508962288934920212),(1157,508962289740324932),(1158,77077544414123640489361580),(1159,454892702644117542),(1160,8892402623948134940845),(1161,8523710556),(1162,571992890495377446),(1163,463926291520200745),(1164,88517196308560),(1165,8412616123095850721344),(1166,106115624206369),(1167,347128062080515735300681835467559419625645),(1168,72846340952475784269136036),(1169,1085498367650955437),(1170,66800014443165943831085196),(1171,140204578291884),(1172,69826572460049),(1173,454914145604223049),(1174,631423777865852862191866609756),(1175,414377898519330836),(1176,106114617499808),(1177,8892402627797969141932),(1178,9076816018191838306482),(1179,117108525670452),(1180,8187912261),(1181,27203967252656141717848108),(1182,8892344059559786291240),(1183,35737752207393),(1184,106115154346036),(1185,508960089106333704),(1186,436899746758975541),(1187,508960089106333764),(1188,5172611204040121820454333400383528),(1189,59379802611732),(1190,1080995317645164711),(1191,454910296977907782),(1193,382843355278901268),(1196,117108995416116),(1197,69825297104947),(1198,436895898602676297),(1199,70126220757660545743331415),(1200,122606351818844),(1202,47833118335014),(1203,30240126844950),(1204,8560320698775009263749),(1205,391851654649405462),(1206,67077793423452),(1208,72845455256526777952116878),(1210,9224480046622218576019),(1211,35737819324454),(1212,100066027552821),(1213,9076811516241478590614),(1214,3431477246563619029036),(1215,990910679572709445),(1216,70125667467947571225600133),(1217,972895731307806868),(1219,138001058529332),(1220,1085498367650930864),(1221,13825794191),(1223,495452589698629654),(1225,4685981958111276490793),(1226,46734747344916),(1230,8117346603139205333137),(1231,77077544414117043620905126),(1232,8523409190731657134287),(1233,1572917),(1234,972895730301067411),(1235,8302025731200729120908),(1236,9408965501208202059959),(1237,60480052568102),(1239,9408852906269715611783),(1241,42374213577184149730514515742949015708),(1243,38387490413869084560539692),(1244,3800452665382795665449),(1245,8523472967),(1246,8523538487),(1247,67627347927110),(1249,4706091023448653364388929567383605),(1250,2287643987311497232388),(1251,9076870067985173766183),(1252,8560320698774203703348),(1253,62129185521700),(1254,508946894631018513),(1255,70126220825214540153888823),(1256,1148544913673674942),(1257,463926292795432998),(1258,8523489359),(1259,8781695141206782714022),(1261,8523538494),(1262,9408708773487305965734),(1263,8117535783463230349364),(1264,6788910781414049914932),(1265,7969930299079227113481),(1266,463918595878494230),(1268,69826572509278),(1272,74356059178275094828253334),(1274,9076694405056833142919),(1275,9408852906269715513494),(1276,8892371100950437871782),(1277,62128917241873),(1278,7121271962747944738838),(1279,508966136420106257),(1280,56629546967087),(1281,495452589698654246),(1282,9224480046622016954420),(1284,1013431976446238880),(1287,4685981960860659916841),(1288,7379346187967034589225),(1289,8117310574342186369157),(1290,56631627399206),(1291,8523538497),(1292,131951059410985),(1293,6510329885),(1294,9408947495607329104049),(1297,574473095154568256077478568134),(1298,5704917069),(1299,1085494519158989007),(1300,100066027642934),(1301,9408947495606255337644),(1303,30226466255621554296102916),(1304,279807395427845694397916512297),(1305,1085473625417818272),(1306,1130533264211607716),(1307,9408668240540568223894),(1309,454889953395261445),(1310,454905898461274129),(1311,222657480679500),(1313,9408924968811891458255),(1314,101167016222772),(1315,27203930345656096844718084),(1316,463909248217456662),(1317,59380406648868),(1318,3136320334185749331972),(1319,508960089106317320),(1320,508960090381459488),(1321,6788856729421622968349),(1322,31131979875570177766735876),(1323,609138438938101369166222458921),(1324,106115355779217),(1326,1837530776884428881),(1327,62128917282833),(1328,86321663098932),(1329,495452590638030889),(1332,50583642480660),(1333,1148553160883421307),(1334,53332421550112),(1335,15053052124237375643680),(1337,564567156693471051242527760436),(1338,557140121105158536195325821085),(1339,1031448024424554697),(1340,508960089911697440),(1341,62126769496081),(1343,68010120926460533521105029),(1344,8117540287063797243956),(1345,9408812373322977894601),(1347,391843407506776071),(1348,62871559003799854209179781),(1349,959367887646335028),(1350,4169401049959085973511),(1351,8523620411),(1352,986407079945412756),(1354,62129185767492),(1355,9408884439714383716527),(1356,508962289740324900),(1357,53331683303456),(1359,1837536275516366929),(1360,106114684551231),(1361,117107988676660),(1362,34156250045217882449068076),(1363,4362461201),(1364,9408965508355497582782),(1365,508963389318750249),(1366,69827176046639),(1369,33852284393686771224117264),(1370,486444287844851717),(1372,33853243727977340482420752),(1373,1040453574143418569),(1374,15089724914559892160540),(1375,9076798001594171465878),(1376,9408812373322709434566),(1378,118209782145156),(1379,1148538315932745878),(1381,30226466282644251840389124),(1382,1071983720276877513),(1383,6778691661),(1384,454893802491289620),(1385,463924641380319239),(1386,56631627227183),(1387,59380540940324),(1390,9408924972660920287408),(1391,59380540940356),(1392,70126147069782688925884552),(1393,55531578957860),(1395,8302034753246612160657),(1396,1148550411634589886),(1397,56628540219439),(1398,9408924972111030313161),(1399,56631627014151),(1400,990910129817288852),(1401,247613700408777254503784169476),(1402,436896997912944648),(1403,70125999554385140944257157),(1405,26391030702085),(1406,8523620414),(1407,8449437545957482864692),(1409,70126220870269782511911047),(1410,972895723387936791),(1411,436899745617936407),(1413,1824011181775077452),(1414,67707889651730002742575252),(1415,3394583758416736583686),(1416,33853944789827131569438764),(1417,33854018585804027250196524),(1419,1085495067505197165),(1420,3689691127350883926025),(1422,1819489987478298665),(1423,571992889958408224),(1424,2292135137996457148764911801876486),(1425,515045322516465967765447049350),(1426,77077913371529712034717846),(1427,609134207365628273693405282454),(1429,7969961829224622252167),(1431,1130507972356915350),(1432,18777373921610477923294366694851928096),(1433,9408947495606255362220),(1435,574472188349523076264823423111),(1436,463926292258414633),(1437,9408924972109419585729),(1438,70126220946838673564442760),(1439,436900847076114449),(1440,68916741670855888258367620),(1441,609133602681357536392912232594),(1442,53332622442525),(1444,70126220825214540153864254),(1445,906210194089666827543604756526),(1446,62129185620016),(1447,35737819226129),(1448,53331481591825),(1449,132504104681649),(1450,1130504672546816052),(1452,74357129228998971589320742),(1453,25692736177649662017519660),(1454,981902929958609095),(1455,968391031362986036),(1456,66498779337646440899985460),(1457,130307430523052),(1458,7248511067),(1459,1148536116775346377),(1460,574473094970082798742581878982),(1461,972894630654926900),(1462,77078245480486929828659406),(1463,65289669010057028514799751),(1465,7969916788280344584325),(1466,4169428067157797052452),(1467,8191327264457543311495),(1469,9408924972660719100111),(1473,508963389520404559),(1474,55531042086985),(1475,436892599463739424),(1476,292764215503224854),(1477,463926291318824992),(1478,55531914502217),(1479,53331616145440),(1480,2324537475457372700676),(1481,126454307012673),(1483,125354795368513),(1485,69826371133505),(1486,463924642991120452),(1487,2555860939762476901350322098241609),(1488,108309479464996),(1489,77077913394053208803508400),(1490,53332622778385),(1494,123709890928846),(1495,8302007727800893161668),(1496,122608969900183),(1497,119859250946199),(1499,1013428127551529120),(1501,4990007617582904262690735348285575),(1502,1148550411634352305),(1503,454910296508121096),(1504,1837530777152921681),(1505,8523620381),(1506,508960090515644448),(1507,508963389319012425),(1508,1148550409084141728),(1509,53332153114679),(1510,74357129233564145680179283),(1511,463918595744276548),(1513,109413085077638),(1514,572019281593180189),(1515,609138438975003851867372839078),(1516,1085494519158644788),(1517,508960090515800137),(1519,53332153073729),(1522,9076770979996407218326),(1523,69219305198682468769243342),(1524,572019281391935567),(1526,1031445275377049801),(1527,454917440850173957),(1528,97927160843884165750923334),(1529,109407917236306),(1533,828752500584661044),(1534,454914145604149268),(1535,53332421566496),(1537,62127776047145),(1538,9224480049372071608498),(1539,990910679573217413),(1540,887310291594952756),(1541,549493036112338997),(1542,6510272541),(1543,100065961238662),(1544,8892344075504718635209),(1545,8117540287063193264261),(1546,8892344075504718184593),(1548,9408884439714182586569),(1549,1148555360108077278),(1550,8302025743298712903840),(1553,1148550411231813822),(1554,1130522268021588116),(1555,135802035404852),(1556,29319956412394514099322924),(1557,10469777441),(1559,972894631594926228),(1561,35738288988177),(1562,69825297129527),(1563,8302034753246813757597),(1564,9076798002144061571207),(1565,53330676531248),(1566,53330676473904),(1568,114905475432540),(1569,1130525566757953671),(1570,68010268680581851062206621),(1571,69826572509246),(1572,69826572509239),(1573,8449622212786611527828),(1574,60480052420646),(1575,5172623587974540044265836049186988),(1576,9408947487359112798260),(1578,83017289097266),(1579,8892402627247341117606),(1580,4501446956782230888501),(1581,508967235931873297),(1583,508967236401635369),(1584,569512871704852527901645709457),(1585,9408924972659309617328),(1587,9408924972659376775344),(1589,8117526747124300128389),(1590,1040457422299799716),(1593,6788856736019498213428),(1595,7932955736241568268438),(1596,123314566121771383975936044),(1598,83419017873729301931794436),(1599,30829748465705265861550086),(1600,9076653871010919268502),(1602,423386197419933718),(1603,1144046262788145329),(1604,8523251547150365376678),(1607,75566940541929214574641284),(1608,9408884439714182652111),(1609,9408924972660920205478),(1610,38386715538020300621275180),(1611,88859848212345678522023942),(1612,1842018980395655174),(1614,123709689569481),(1615,423386197889835030),(1616,463909248888594464),(1618,131957436235919),(1619,105558955188277),(1620,12027736547755672788998),(1621,72846562344937562689806512),(1622,16949563708181030193928527322701692967),(1623,990910679572701236),(1624,62129185718308),(1627,15089760920264280948740),(1628,8449599694788474601619),(1629,77076031227103613777657878),(1630,8892344075504718160017),(1631,9261373532570748764310),(1632,631423777755100336306609701014),(1633,69826371133527),(1634,77077913376038260336623788),(1635,1031444175731146949),(1636,131399223705680),(1639,8855482116403384426692),(1640,72846562326921515114274992),(1641,1130524467044843668),(1642,4624924244112600568734388795244597),(1643,90719708962869),(1644,8301940153461960220805),(1645,1148524020133584948),(1646,1148555359436914878),(1647,463926290647785513),(1648,75566055071188231870718099),(1650,8523355139278918459429),(1651,463901001746030614),(1652,8449568153646620778548),(1653,51682885427219),(1654,3959873574),(1655,571987392802971689),(1656,508960090381541455),(1657,1076482913400971337),(1658,97926681115946059326627910),(1659,8892344075504718618825),(1661,8892344070555641061533),(1662,8892375604549393973412),(1663,1035927981531652233),(1664,69826572566636),(1665,252558810735946541210676813830),(1666,47832447107091),(1667,67075914219597),(1668,950363987329343654),(1670,88255274414892394825711620),(1671,463922444504588329),(1672,53331213131793),(1674,508960090045882400),(1675,3984951635166512840726),(1676,9408884439712303276198),(1677,508960090515742793),(1680,9408852905719624155286),(1681,8892344075503711551645),(1682,62127776063527),(1687,27203930345656096844718101),(1689,105565935550637),(1692,123709689569425),(1694,53332622811168),(1696,30829305680793252013326340),(1697,8523260553794293334068),(1699,8117549279416625111173),(1701,2656412220204165152772),(1702,161079661477892),(1703,508967237542551600),(1706,102815344263220),(1707,869299193499590801),(1708,495452587550883862),(1709,495452587550908438),(1710,1035888394213187625),(1711,1148524020670062645),(1712,572013781216305199),(1713,999917878961954963),(1714,454892702778335252),(1717,29017651170518961356374044),(1718,1067459227310989472),(1719,572024230469533775),(1720,574473397201542205999301558324),(1722,77077211818719932001542166),(1723,1918587497101152796676),(1724,901254202544546668358113001492),(1726,69826572566629),(1727,463918595274448951),(1728,122601385541654),(1729,53332622876737),(1731,53332018872340),(1734,9076870068535266394247),(1735,30830929165428868883472390),(1736,3800484190580187258921),(1737,463904850171043881),(1738,463901001410486280),(1739,1035932929870848134),(1741,463926293466570784),(1744,1148555359906750654),(1745,4827785482278566801817606686490711),(1746,65289669010055925983150215),(1747,14966317111),(1749,51682885550135),(1750,8302034749398522790045),(1751,572008833883758630),(1752,427876053151957025),(1753,508960090515644481),(1754,981901830581199045),(1756,6778798125),(1758,6328005190341552690588798599800251839134675065161369608568836),(1759,405366852517634094),(1762,7248502869),(1764,1004372540053184550),(1765,311994743623349224523654709292),(1766,1035941177416278183),(1767,88859811120687052333850660),(1768,508963389520125993),(1770,572010485164728400),(1772,38386973864502624180953141),(1773,8302034750498370273430),(1775,572024229798355023),(1776,6107603012),(1777,55531444805705),(1778,3320765255824458498092),(1779,454917444138770437),(1780,508966138030661649),(1783,83021651173429),(1785,67077457748045),(1786,1148538315999994006),(1787,14646962515047495122948),(1788,17531453724441157293981700),(1789,1080917243191697440),(1795,508963389520388169),(1796,30829748429675369062522886),(1797,67077793497165),(1798,302091525798725963416982634540),(1799,8560262142083443753095),(1802,67627347927078),(1803,557138307236750695397525020727),(1804,29319882571375023732670508),(1805,1004359347591594057),(1807,51682885427238),(1809,56631426015279),(1810,240187571441019951737509085201),(1812,1787975784867209222),(1813,8523224525002509697087),(1814,77077876437505318000713878),(1815,37936372719621),(1816,508962289740324937),(1818,9408852905719624179910),(1819,77077323003650213278130359),(1820,69824827506767),(1823,9076811516241478590662),(1825,56630687965263),(1827,106115288719412),(1828,1753173),(1833,9076811512392852299977),(1834,486445391383535689),(1837,1819484489450373164),(1839,1751948085346484228),(1842,1148550411634647238),(1844,69827176570927),(1845,9408695262138332397718),(1846,1783487578738401321),(1847,217709544120398),(1849,217707664891948),(1851,1148524020133707828),(1856,1148550411634647175),(1858,1837521980522872908),(1859,968374535534575763),(1862,554004883889045550),(1863,279807093676060184251115978796),(1865,572013783632502857),(1866,1148540514956067020),(1867,140202699579596),(1870,508967237810921513),(1872,50583239294995),(1875,1035942826683719814),(1877,423386199030833174),(1878,62128111853641),(1879,7248552027),(1880,59380138156052),(1883,572013781216305193),(1886,69826572492892),(1887,69826572492829),(1890,4169401060405856100425),(1893,67625804152854),(1902,53331481927712),(1904,14647093138680357363716),(1905,121510330744989),(1906,53332488618013),(1907,8560329707622524969126),(1911,70126220870269782511984775),(1913,9076811514592278274198),(1917,53332018831392),(1918,123160135065756),(1919,314470926228486768960565788716),(1925,1085494519158907076),(1926,77077913371533560258347208),(1928,210474894029341685010047090692),(1930,58337533705856942135672968),(1933,62129320009796),(1934,1085473625820340369),(1935,4686022487208381456452),(1936,807167736395659413863899660294),(1938,9408924967162288283820),(1939,968375087236694163),(1941,8449599694788474675347),(1943,250093508758283898966786744324),(1944,117108525670534),(1945,1013431426824708302),(1946,35738289020960),(1948,8449599695888791535749),(1950,116561655931021),(1952,77077802650515278864507046),(1953,77077323008161509486805126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33f421784ad18cd 0x2d521b7c4750336 0x200c39f8a530882 0x1b9c37d872f0126) (w 0x5140c985c70602 0xcbc30584cf0fee 0xe7c1bc44e38ff6 0x1e221cfc25b0536)) (q (w 0x20cc5ce87211156 0x2b3c6f185f91caa 0xdba351c803072a 0xd1c1cf8949063a) (w 0x1fc4351839f85b6 0x182c4028333066a 0x133e271832f099e 0x12b435082cf029d))) (q (q (w 0x133c3fd42cf885e 0x1fe43fe80030ffe 0xe161458384899f 0x21d2271c57914bd) (w 0x6f61e680fd037a 0x1e2c4ae81bb10c1 0x32643a88c790652 0xcdc58780d701ba)) (q (w 0x214c2bc864f0bea 0x297c01c87e88c17 0x15e440387f10932 0x200419c83030df6) (w 0x47a01cc7fb0fee 0xb641038a610516 0x66443381c50cb6 0x204c4ee872f020a)))) (q (q (q (w 0x62c18182b31cee 0x133c3fb8039023f 0x182a01cc5490322 0x1fec40081bd0f9e) (w 0x34c2ac8a60838b 0x17840b087f105b2 0x201c40184990336 0x15e463985f5060a)) (q (w 0x7143fd8801060a 0xe62678039100a 0x1bec0e2c8230fed 0x1fdc39788028ab3) (w 0x10bc2188c788c17 0x11d458786151932 0x1acc40185f5037a 0x20143278579066e))) (q (q (w 0x15242ac81910532 0x248232dc4cf0072 0x200c3df84750336 0xc1463981910532) (w 0x133c01c85490cb6 0x1fc201cc8010ff6 0xdcc44a87f71162 0x196e18188b08a93)) (q (w 0xe2a2a4c3390a91 0xc141c2c173070a 0x1fdc09b811e8d47 0xa2c421411f8a92) (w 0x152639f83870e2a 0x212c1af87a709f9 0x6ec3c3874d1c52 0xcfc441890501ee))))) (q (q (q (q (w 0x6f419b83290a92 0x1fc40b98807100a 0x18cc69041bd8672 0x3cc386873b0212) (w 0xb6437786f5056e 0x171c37d82a91116 0x201470388030336 0x1a8c18282db100e)) (q (w 0x1bec2e3811f037a 0x47e3fd84cf0072 0xb3a0dec4cf0ab2 0x241407a81ad098e) (w 0x241c405833f1106 0x201419c87f102e6 0x171c79282990df6 0x133c01c811f037a))) (q (q (w 0x365c46c81fc837b 0x238c1c188a101e6 0xc142b086a30326 0x3c940de84cf0532) (w 0x133c01c85c7023e 0x3ce3418aa88073 0xa2c1408d4f124e 0x293a08fc38104b6)) (q (w 0x1e1a0dec84b115e 0x3a3a167c74d0652 0xd7e2b6857d0e42 0x1ff472480390ff9) (w 0x131e19b86928073 0x292267c4891535 0x1e5c105834b0682 0x2965368a79099e)))) (q (q (q (w 0x20043fc80a7100e 0x2960b380a48417 0x2b122a4c4d31815 0xc042ec8a37148a) (w 0x1a4e3fb86338566 0x289426f47899346 0x15e42f085db08b6 0xbe60c982f889bf)) (q (w 0x29c2bc83251661 0x1d9c797482387ea 0x210e2fc8a950036 0xc944118a99100a) (w 0x1e244d180391002 0x201405384de8f13 0x210a26fc7891002 0x1e2654c896d0e16))) (q (q (w 0x137e72484df0ff1 0x38d2411c0d31d61 0x26ac1e0868311d6 0x24c17a81ad142a) (w 0x1fdc40282b30602 0x182e2e386fb0c16 0x5c4210858f14e9 0x150426080730bda)) (q (w 0x108453d87e88843 0xccc1d544218942 0x200c5678665064a 0x201419a87f10842) (w 0x137c01c85c70c16 0x1c8421a44219346 0x24ec36044358ae2 0x1b92260cdc50eea)))))) (q (q (q (q (q (w 0x187c30c838d0de6 0x1fe22f6c6630b1f 0x80c0bb44218842 0x2dec511879b0ee6) (w 0x64c14784bf0242 0xacc0a283011ac6 0x12fc60887f7053e 0x15042e386fb100e)) (q (w 0xcd41cf87f08407 0x2dec3b98446873f 0x171c6088121073e 0xe44d18203100e) (w 0x80e26f84210ff2 0xea420a852b0cfd 0x66c25085450c32 0xc10187fe873f))) (q (q (w 0x138c3f442038ffa 0x2aa2210c073082b 0x20c0428363012a 0x120405780b1194a) (w 0xa5c0b785e10b3e 0x201c20a85790bb6 0x21474a8aa889bf 0x138e05780b1194a)) (q (w 0x329427185cd1551 0x21404a8363015e 0x120405780b10106 0x25620a8297128a) (w 0x201c26f815d0af2 0x201c21082030fee 0x3532210c8010072 0x212c36d818f15a6)))) (q (q (q (w 0x112427e84f71d42 0x25e4152889f043e 0x201421081e30c02 0x63c19c8816831f) (w 0x5bc04a418f8842 0x201c20a857900e6 0x2a641648eb0812b 0x2002210c8030cca)) (q (w 0x2b4c06d4095812a 0x1fc4401857b0bf2 0x2544008805054a 0xe4101818f0fee) (w 0x5cc20640959c92 0x1ffc0c7c29f01b7 0x80c01c80950006 0x137e14b8626812b))) (q (q (w 0xc0c1b38807082a 0x14ae18184de89c7 0x25420684e31001 0xf642f744e38406) (w 0x80c01c84e31c6e 0x2b0204ace49012a 0x1bd41d488a31506 0xaa42a289c9073e)) (q (w 0x1284182888b1176 0x1cc10343a98336 0x1fac1204073852e 0x1cc40084490483) (w 0x201c250819b0752 0x80c04a83050072 0x200c2bc87888753 0x25440387f7100a))))) (q (q (q (q (w 0x25431983a91002 0x42406389868753 0x1bb462185ef1112 0x171c2a089b30b3a) (w 0xe437d83a90d46 0x39241018095060a 0xc9c45a40958ffa 0x584267857f0ade)) (q (w 0xea62be8a50864f 0xa3c19f87c3081d 0x172c3898f250e7e 0xa6463185e9085e) (w 0x1832224c6fb0242 0x25141648481162e 0x200c2fc8579098e 0x1fdc40088050892))) (q (q (w 0x48414c86b307ea 0x112610180950072 0x1ffc3fb8bcb1001 0x1ac0ee44498892) (w 0x484143820703fe 0xb6c2ac41dd8532 0x80c22480951c92 0xc4005829e850f)) (q (w 0xe41fa82871c92 0x1ff410180950d66 0x197c0c481dc8017 0x1acc09383050532) (w 0x80c04a800b07ea 0x3cd4190400b8072 0xd1c61e82330ba2 0x3201cc97702ce)))) (q (q (q (w 0x27dc57b84e50796 0x15042b183df09f6 0x22fc64888b2812b 0x1fbc2e38c1b0dd6) (w 0x201c71888028313 0x80e23f81dd8ff6 0x2434145819503fd 0x34101887b0d4e)) (q (w 0x62c7938d090de6 0xd9c18181cd09e2 0x20044d1800b0fee 0x80c3e788068407) (w 0xe5427742038ff6 0x80e1018800850f 0x1fdc27886f30c21 0x2c4d184af07be))) (q (q (w 0xf2e0a38b068643 0x22640d682e705c6 0xc8421082a50af2 0x20040058203100e) (w 0x142428e42039c92 0x167c60d43218d36 0x15e439185d70e0a 0x2b7436584810cc6)) (q (w 0xa6434d84a51002 0x80e4d1800b0406 0x112627886ef1351 0x268c1018e490fee) (w 0x12bc04a44c78016 0x1fec143880289c7 0x223c23f84ef900e 0x268c1018e4909c6))))))) (q (q (q (q (q (q (w 0x349428b451d8016 0x24142e882170902 0x1dcc19f8363186e 0x13bc2fe8c91032e) (w 0x223c2e38807081a 0x138c26386210df2 0x2c4d182031c92 0x80e34981978a3a)) (q (w 0x11fc0cd870d05b1 0x24c64444c78bfa 0xe344374517839a 0x147630c861b0cc6) (w 0xb422acc5fd0336 0x7243868215056a 0x12942fe8bd90336 0x6343b880628adf))) (q (q (w 0xf1c231866918b6 0x1214009894f08ca 0x32031c3950e22 0x15622bdc06b00e2) (w 0x9943ba455988fe 0x6343b787930e96 0x181c00d8dc51b72 0x2b3c54c890b0cca)) (q (w 0x156440383251006 0x1fe42bc81970016 0x98c2f042659002 0x360c5368c3d0b5e) (w 0xcd4241801084c7 0x24ac5fe84d307ae 0x1fec4018395170a 0x156428786210af2)))) (q (q (q (w 0x29c13143d78af2 0xfd44018acf0af2 0x1acc2ac832507ae 0x80c0cb87f90af2) (w 0x3924400800b04ca 0x1994411816884c7 0x22410a42658af2 0x1f8c3fa81c91832)) (q (w 0x1be42fe8bd90336 0x131a044c6c3094a 0x98c0ee83d7860a 0x2b020eec00b032e) (w 0x186c1cf8c190896 0x12bc2fe819b0c32 0x994401439f87be 0x774403839f0ab3))) (q (q (w 0x2c0cb8263060a 0x12944c4832083bb 0x20021cfc2990d36 0x2c131839f03ba) (w 0x3d419641dd9c92 0x6b417182e7067e 0x80415186ef0dea 0x89c1dd802305ae)) (q (w 0x186c386844b0cfe 0x17f423f819b0c32 0x278440142638016 0xc340c6432d900e) (w 0x21bc1998063002e 0xe5433289091396 0x1fec3fc88071006 0x138c101826309c6))))) (q (q (q (q (w 0x7740cb800b0b8e 0x7cc2b740179c92 0x1be42aa836f0112 0x4ec40a40638fde) (w 0xc41c855302ba 0x2d8c2a7822d062e 0x248c45f86c90506 0x2dec21784b91312)) (q (w 0x12943f7818900c6 0x2c37c80170d36 0x1fea00bc1dd032e 0xf5c403880313c2) (w 0xc14724888f09c6 0x2c0cb81dd002e 0x33ac6a0400b8ffa 0x16ac70f83570206))) (q (q (w 0x5ea00bc1bd110a 0x3b9c18f804900a6 0x73437c85fd08fe 0x3b74199847280a7) (w 0x18e0b38345064a 0x1cfa044c1b909d1 0xcfc07a83c1197e 0x1bec6c98ce7046e)) (q (w 0x6361e68a8c82f7 0x17d42d286750f6d 0x15e468d8ead031a 0x2ba0c6c7fb0016) (w 0x37d42078ac70822 0x2b1403788e8815f 0x1d1452c8ca5015e 0xd9c37d871311de)))) (q (q (q (w 0x10446b140af82de 0x1bc034800d0aba 0x92c0838e2c832f 0x2bc2178085096e) (w 0x38b2057c16f06ce 0x329412641dd86ce 0x1fc54480a90522 0x10a425581dd158a)) (q (w 0x2be0b78197015e 0x2c44c58c8114b1 0x7d405640a98152 0x3415d8e6b1316) (w 0x1bec054806f00d2 0x149c5b9406986ce 0x2140348ac50a5a 0x172c2eb842f0902))) (q (q (w 0x5bc057859f0b9a 0x15e452f840d0fd2 0x3924105818d0fee 0x5fc44f4069900a) (w 0x176c2b588b51932 0x54c2678a7914da 0x339c1a88357028e 0x2014152877f1b26)) (q (w 0x1f62034c0690016 0x14d429986ed0782 0x35c75040a98df6 0x20040348806815f) (w 0x39ac12981da80d3 0x1fa2058c9f50e8a 0x51e40187fb0e6a 0x54e0ba8a5914fd)))))) (q (q (q (q (q (w 0x32940a9818f028d 0x1c547168741158a 0x4dc2e389a906ce 0x2c4d18dd100d2) (w 0x223467341478fee 0x171c0bd814682a7 0x2014403800b00d2 0x98443240699c92)) (q (w 0x1744a1804103da 0x1edc3ef86750432 0x3ab42fa85a50f2e 0x1062bc84991a36) (w 0x121402e83c70809 0x2b1c1f5800c828f 0x10bc389842f19c2 0x124c5e08af282ff))) (q (q (w 0x1f3c4a287530912 0x2bc05082a50efe 0x15243a6418d8af2 0xca438f87870f66) (w 0x9841ab809c831f 0x27615281af10e6 0x272a0eec0af059d 0x63c568818509e6)) (q (w 0x2843bf809d03ba 0x3c520c7c2a5066e 0x34217807f0e2e 0x5bc0cb855d15c2) (w 0xe1c1918ae083e7 0x262c0f985cb085e 0x192435281ad03ae 0x5bc1ef8acd1132)))) (q (q (q (w 0x1fc43fd80930842 0x1fdc02084150ff2 0x1a43108725014a 0x634400800b0672) (w 0x10640388010016 0x1a9c49383b709dd 0x1d0448184fb158a 0x26a41b386ed1c5a)) (q (w 0x171c03487f70ff2 0x18840c7832f0082 0x3924403800b00d2 0x356c19f80f28083) (w 0x1daa034c1b705d2 0x1c143918a6d0696 0xcfc2cf845b0e7e 0x1bec1bc85db0bc2))) (q (q (w 0x2962bc832504ea 0x1302079cd771b0d 0x365434480130c6a 0xccc13a83f916ea) (w 0x2c0b380a4831b 0x69451780c883e7 0x994007880314da 0x1fdc0ab82b31026)) (q (w 0x178424984890932 0x1c2c55240c98af2 0x28bc4b689ab043a 0x2d401f8d4a83eb) (w 0x1ae46ad823d1b2a 0x16140fa8dc50d6a 0x6dc5ac8d8709ea 0x127c24984990af2))))) (q (q (q (q (w 0x178422d8805007f 0x1bec3fc80c90bb6 0x2bfc3f840c98af2 0x204c132880302c2) (w 0x80e3fb81570566 0x1040f987f90192 0x5346d8420b8016 0x122401f422d8bae)) (q (w 0x1bec40281b7045a 0x2c064820b0af2 0x313201fc1f30082 0x3267588d870d6a) (w 0x7d43b48c7d09e9 0x4d408880e314ba 0x21406480d30b0a 0x80c0b081b70fe2))) (q (q (w 0x15e40ae8431082a 0x15e468d85d70912 0x3a5c2ed87f9100a 0x1040f9803f0b3e) (w 0x1fe201fc5790016 0x742ac40a5814a 0xfc05287f702ae 0x28c2064c00b0082)) (q (w 0x15e475884fd0d72 0x19468640e38932 0x6b40ec85850066 0x180456688990d4e) (w 0x1dfc0a8833c80cb 0x25b40b681810e16 0x200c3328cb1030e 0x1d743ce80e300ca)))) (q (q (q (w 0xb6c2d28a6f0ef2 0x1fec24f85db08b6 0x3242bc85e10932 0x10401f80a506e6) (w 0x134407140658016 0x1fe2052c4891b0e 0x104032893f0406 0xaac3b5816c8193)) (q (w 0x16bc0a48d2505ca 0x175c116814d0b4a 0x29341c684f481c7 0x16140ec80331dde) (w 0x2b3432481ad0d4e 0x2af2019c2db1132 0x25b45e081810e16 0x1fec01988031962))) (q (q (w 0x12642448493014a 0x58420a80e30902 0x32400581670af2 0xce020803f00ca) (w 0xb5a01fc3250319 0x2002032c0e91426 0xd5c3c340338066 0x2aa2052c9c506a2)) (q (w 0x48c3528715062e 0x171c04381350ee6 0x38d2043c07f000e 0x1a4064c3c10dda) (w 0x2712034c5c71492 0x1a2091c3470666 0x1a62e380a901ea 0x198c0f4817d0b1d)))))))) (q (q (q (q (q (q (q (w 0xccc21a83ab035a 0x3ab4401832518ee 0x1fec70382b30126 0x2a613a88050fee) (w 0x2b1440180e909c1 0x1fec0548e070566 0x2a626188050fee 0xcc00585410ff2)) (q (w 0x4c43fb41358082 0x4d602081350263 0x6445048667085d 0x4d609a80330b8e) (w 0x1e9433583a309e9 0x39cc2608e9d179a 0xccc21a834b0d06 0xde41928aa9001e))) (q (q (w 0x1fdc0268093158a 0x171c13a86fb100a 0xa7c09a415187ea 0xd2c26041358066) (w 0xde419286650666 0x1fdc00e804d1006 0x55c458418d84ea 0xf9432b41918fee)) (q (w 0x19820f9c5c70d4a 0x6443fc41f586c6 0xcc09a800b031a 0xa5421741358082) (w 0x6462a08c450ac6 0x4c4101c4470ff1 0x200a098c1350082 0x1fc400e85870d62)))) (q (q (q (w 0x4c409a87f70ff6 0x4c6019829f0082 0xfe1a3803f1009 0x1cd438a8a590fd1) (w 0xcfc401873f070e 0x20143fd86c71c0e 0x1fe400585c70df6 0x2c0988041007e)) (q (w 0xfe019829f0066 0x5fa09aca6107d1 0x171c0f9877315ce 0x1b7c57d826e82ff) (w 0x5fc07a82e50246 0x4c41a38135000e 0xfc00582750066 0xcb439a87e90082))) (q (q (w 0xc2402087fb0ff2 0x1e005813105b6 0x234a091c2b51269 0x4d613b89ff0e6a) (w 0x2600480e9010d 0xb94069839711b5 0x5fc07a8097138a 0x239419f82170012)) (q (w 0x7d43fd81350fd2 0x4c42e386fb000e 0x104019803f0016 0xfc01985c70322) (w 0xe3451a86f6800f 0x252c27e84cd0cc6 0x161c06982bf132a 0xf0402f84168013))))) (q (q (q (q (w 0xb8c29d80f71bf2 0x21e15186f505ca 0x17f40d0800905ad 0x315404340098422) (w 0x1ac440180090546 0x7d447188e5067e 0xcec3f483350ff2 0x1fc42c381350656)) (q (w 0xb6c2e386fb0ff6 0xcc01f81310016 0xcc14f80070082 0xd1c0c680a8800f) (w 0x9d41bc83350fe2 0x1c020815d0ff2 0x6c31a40098016 0x7bc4e686c11a4a))) (q (q (w 0x1fa4087832b03da 0x23d43fd87f11432 0x104004817302ea 0x26003800b0066) (w 0x22244fb86ed0161 0x351a01fc5c70df6 0x1c5416b8e530ee6 0xfc0a886ed0e26)) (q (w 0x298404982b30df6 0x1fdc6b18b77001a 0xb7a01fc5c70a82 0x158c14a842f04a2) (w 0x2984006803f07be 0x1fdc1598b771ac6 0x1040b887e9169e 0x150400385c70016)))) (q (q (q (w 0x1fe410180330012 0xacc5228812807f 0x2a63fb8157010f 0x20145b680c9046d) (w 0xdea058c5c70df6 0xf7c04a8f430c92 0x167405482db0162 0x150400586fb0082)) (q (w 0x1c01f81730012 0x1a2003c8070066 0x1c3ff40098a82 0x118c62f40078006) (w 0xfe76e84728067 0x10624c87210d81 0x79c45a84651285 0xcdc44f83290e42))) (q (q (w 0xe92034c57d0ada 0x259c05281e50f4a 0x10403480e101ee 0x1dfc0de83270c02) (w 0x15f404e82a5066e 0x1ff2020c499128a 0x1c842324007800e 0x1eb452e83d5128a)) (q (w 0x146c3c3878d0a2a 0x30342d08ce71b56 0x4042d5809d0f92 0x1a61528337150e) (w 0x16d434c876b0d79 0xaac0d781b708c2 0x2594199896b193e 0x9d41a381010fba)))))) (q (q (q (q (q (w 0x2760268378812b 0xcc1ea40a5865e 0x213451f40339952 0x1ec401985210b76) (w 0x6dc0da87cb0f16 0x259436c86df035e 0xce19281010fba 0x29b42bb8b8f0f2d)) (q (w 0x37471789528163 0x131458540c98306 0xccc3c58efb1b06 0x20041a0834b02ce) (w 0x43e5de838681d3 0x13442fa84e90c05 0x3ac46c384fd0876 0x8ec0f481830592))) (q (q (w 0x2bc19b8329041a 0xcdc10641318af2 0x4c448783290476 0x20fc57688368263) (w 0x1c9409841518c4a 0x4c600386b30016 0x1c2b089610225 0x44e2bc87f70ff2)) (q (w 0x3a640080e90262 0x285410e8de70255 0x6dc5318b390bf2 0x4c61a380e88257) (w 0x2bc05080351721 0x37e44b381ed066e 0x28419480af066e 0x2c41d1417f8af2)))) (q (q (q (w 0x28943d1816109ea 0x1d2c3c587991e22 0x15e41ab83cb029a 0x35e475840b18616) (w 0x2bec27e418d8af2 0x30a43a441919c5e 0xd5c3cc8161098a 0x5fc0588acf0616)) (q (w 0x32da058c5790322 0xe8c51787a90916 0x28942bc814d07fa 0x21bc0da8579029a) (w 0x88c0f481ef1b8a 0x5fe2bc8191043e 0x5fc0c086731495 0x13f2058c5790162))) (q (q (w 0x5fe2bc8eb10876 0x4c407480b10015 0xe3450840b19002 0x1fc413583c5197a) (w 0x194c40188050ff6 0xcbc19a85691822 0xd041a587bb0e46 0x28ac00584310d66)) (q (w 0x1d0434d87050dd6 0x1bec39f8713085e 0x2c419f8c230b8e 0x39543fd40e9800e) (w 0x15a43908c11100a 0x134c0aa8ea08263 0x6442fc89ab14aa 0x3a41928131100a))))) (q (q (q (q (w 0x1d0438286830d36 0x2c37d85c70e7e 0x392419f80070162 0x1d5432688b881d3) (w 0x4c625f869b0a9e 0x10320aacf3d0e8d 0x1c3fc8425120e 0x308c39f8713085e)) (q (w 0xcfc0f9c6fb0b8e 0x3a400180070ffe 0x68415440e98162 0x210441f830902f6) (w 0x6840aa41f585b6 0x55633d865d04d6 0x554004885b10ad 0xa4c369838303be))) (q (q (w 0x1bac00582db03ea 0x12e43a0869b0dde 0x1cfc389842f0cf6 0x171c37d8a2b1846) (w 0x55600380030ffe 0x1a6c3418d5d0015 0xc3ff85c70e82 0xd1c0d0c155000e)) (q (w 0x3a619f80b101d2 0x1ffc37d85c71455 0x2c400180e9042e 0x2002058c007067e) (w 0x59c41640e99876 0x3a20fac32f009a 0x2c6431740e98162 0x13f436b86db1272)))) (q (q (q (w 0x7a40f682c909ee 0x3241948a55121e 0x2c4028579015e 0x2004089800715d2) (w 0xff40bf420b81d2 0x7a40f682c909fa 0x3241948a55121e 0x1fe2064c579015e)) (q (w 0x324402417f81d2 0x175c00580070d66 0x574087859f0af2 0x15e4003859f0bb6) (w 0x82c0bf88010226 0x2d6407940c981d2 0x6446ca81b7006a 0x3d466040358af2))) (q (q (w 0x129c17486830782 0x3ce37d81b707f2 0x241419480af1bf1 0x2ba4402417f8af2) (w 0x324005800701e6 0x5fc400420b8162 0xfec6de420d8142 0xfe4253845d0c46)) (q (w 0x8760018d95036e 0x874402810f0ff1 0x6442ed85d702ba 0x1c35987250af2) (w 0x10c42cf800b0162 0x20042e585cd085e 0x32606480e90416 0x2092087c1f506f1))))))) (q (q (q (q (q (q (w 0x17430141f58126 0x7d41b387f680bb 0x43e06480b1021e 0x7d62aa8e81049d) (w 0x341c27a86091631 0x265406a86d902da 0xd417181e916b2 0x15e46ca81b7094e)) (q (w 0x17d456788f6806b 0x20fc07b80fd1bc2 0x3562bc891b106e 0x2c9437d887d164d) (w 0x1c01a88050d36 0x3d400580b10df6 0x287424088a6806b 0x1fe42eb842f06c6))) (q (q (w 0x167c2e685cb0e72 0x8340c889c5006a 0x1bec05880070af2 0x3a4087800b0192) (w 0x32600187ff1002 0x3a440083370225 0x88c391410f8192 0x83666e88048417)) (q (w 0x876003854f1009 0x1ce40fa8c5701a9 0x87401a880506c6 0x21fc17181ad036e) (w 0xcdc10586d90e0a 0x85c05885790322 0x1c07487ff0192 0x43c00582db0006)))) (q (q (q (w 0x92415440359002 0x1bbc38a892d0612 0x1a840a7873b0ad2 0x28c18e842f095a) (w 0x5740268a291a46 0xdcc005800706f2 0xd419785c70df6 0x27424640c98162)) (q (w 0x276058832f0192 0x28c34d8d231035 0x10ba051c5c70e82 0x2444115863b10e2) (w 0xaa412481a9041e 0x1bbc38a8309148a 0x1a6c3f781f51836 0xcd405188050b8e))) (q (q (w 0xdcc00386c7065e 0x2741bc815d05b6 0x1ffc058800b006a 0x7cc003409d8006) (w 0xc0f987fe8147 0x32601a809d000e 0xd8c14981df0e31 0x2c00387f906ce)) (q (w 0x2743fc40d58672 0x3542e3842501d3 0xc00387ff0192 0x10f2064c035013a) (w 0xda448f410f8b8e 0x1fbc0748363177a 0x1b1c0d088050d36 0x2743ff80c905b6))))) (q (q (q (q (w 0x1c0058003006a 0x18946a140358162 0x5b468387ba813b 0x32633b83208163) (w 0x1784251848318f1 0x1e343e083771df6 0x3a62bc83250f16 0x201452a805b03d5)) (q (w 0x63406e82c91c52 0x1e1c3a58ab30faa 0x86c05780070d66 0x15e40058329006a) (w 0xb2458c81ea80b7 0x1b6c6c38d0709ea 0x2bc3168e150c62 0x53e11c82330af2))) (q (q (w 0x1fb440d8d571081 0x96c02d825f029e 0x5b60058339006a 0x1784536848b0f2d) (w 0x1e2c55981651df6 0x1c3598831029e 0x2c19480350436 0x53c420418d8af2)) (q (w 0x5b40c6836700b6 0x128a02dc0350016 0x2c743e0814f82ce 0xc941978acf0172) (w 0x974139857901d2 0x2c400816d84d2 0x63601a80070d66 0x20142fc84ed0dc1)))) (q (q (q (w 0x292c497871d058a 0x15e4005805b030a 0x16e0c688010226 0x5fc6fc83cb12cd) (w 0x86c0508329015e 0x2e40a7417f8af2 0x2c7407487c1159e 0x86c139825d064a)) (q (w 0xd40bf80b98af2 0x3a600580070d66 0x1e3424a848b18f1 0x86c1a8814d1566) (w 0xaac058414d8af2 0xb8a058c6d90dbe 0x6dc57580b1029a 0x24aa058c5790436))) (q (q (w 0x17e40958de70dc6 0x6dc57580b1159e 0x15e410d80e9100a 0xd400386b30e4a) (w 0x16e02d88010016 0x2c63898f0b085d 0x175c217848119a1 0x32aa074c59f0b96)) (q (w 0x249c058842f0cf2 0x1fdc54b8cdd0e26 0x15e43238a2701d2 0xd412d805b0d36) (w 0x169402e40b1800e 0x12042eb840507fe 0x54433c86cd0bea 0x2bc05881f511a2)))))) (q (q (q (q (q (w 0x1ffc2bc869b04b6 0x1acc005803502da 0xf0432386010006 0x176003805b1cca) (w 0x17404e80c90fc9 0x16c34d86010c8e 0x2c01a816d0ffe 0x17600180070d66)) (q (w 0x2ba42cf891d0bb5 0x15e4417883f06ce 0x1b2c32687fa813b 0x193c0c28a4b0cc6) (w 0x16c34d825b013a 0x2c01a816d0af2 0x44c02e80070d66 0x1c359800b02da))) (q (q (w 0x1c14391405d806a 0x1f940748663041a 0x96c3238a2703ea 0x15e402d869b0c42) (w 0x1740bf87ff05b6 0xc003800b006a 0xb8c11a8ab2813b 0x23e40f086df19da)) (q (w 0x15e41ca86371256 0x2cec3268320815f 0x200c05787f90ff6 0x86c05c87ff013a) (w 0x1acc005805d02fe 0xc02d8035000e 0x79c388405b9002 0xe5431b8de31b7e)))) (q (q (q (w 0x247a02ecacf04ba 0x276107869b0fde 0x111c11780830fd1 0x51433c85c709fe) (w 0x96c139832f0fee 0x2c02d8007006a 0x32f43f840af9006 0x1742b485870fd2)) (q (w 0x16c01a8273000e 0x1bc591405d8016 0x1fa46b1800d0102 0x12fc2a08b770b3a) (w 0x83c02e87fb0b2e 0x1c12d87f7028a 0x1bec01a800b04e6 0x176057805b0b8e))) (q (q (w 0x17440283750d8d 0x1be02d80350016 0x2640280090ff5 0xc241548a450351) (w 0x27432386ef065e 0x96c03781891836 0xd40058373000e 0x17416d805b0b8e)) (q (w 0x354051405d9c92 0x1c02e87ff021e 0x1b1a037c05b0006 0x1fe440281731542) (w 0x2c037803504b6 0x16c001805d0ffe 0xcfc49581548147 0x6dc3638b590b0e))))) (q (q (q (q (w 0x171c37d88050fe2 0x1743ff800b00de 0x24051805b0006 0xc3ff800b00de) (w 0x274792400980b6 0x171c34d874106ce 0x1ffc01a825b0ff2 0x16c001800700ba)) (q (w 0xfa004c7fd0012 0x30f4192833304ba 0x1f9c217400b82ce 0xbfa01ac69b0fde) (w 0x1bec42e853501ea 0x3202dc00909ba 0x1fda02ec06700da 0x20043fd880700c6))) (q (q (w 0xcbc55140638ff2 0x1bec61c8b6d184a 0xc94138406f89ba 0x176c244856d187a) (w 0x1fdc037859f0bbe 0x10bc2188009100e 0x1ac20d406f826e 0x3b8c22288a3001a)) (q (w 0x13745af850516d6 0x27621783a70a7e 0x14fc40080a700dd 0x2d9c09b842f074e) (w 0x1be03187f90012 0x1784199832506bd 0x20143fd80a70932 0x28e3fc8801100e)))) (q (q (q (w 0x2be56287d70819 0x2d9c29f86fb157e 0x304c3e840b18012 0x2d142ed87f10ad2) (w 0x14fc3fc8801014e 0x10bc1d380b10b3e 0x28c5b38137013a 0xfa037c00900de)) (q (w 0x30f41928f3515d6 0x1fec40280a7068e 0x28e3fc88010fee 0x2c66e680510a75) (w 0x66c1dc89590019 0x14f44d78aa31306 0x8846e540b989ba 0x32678d8adf11aa))) (q (q (w 0x1c9406480b9172d 0xc944c1838d1182 0x137429e89af1546 0x22b422b8b930012) (w 0x24460853d09ba 0xacc18085f28173 0x2e43fc40c9958a 0x1bc71f83c11346)) (q (w 0xd7a037c0090df6 0x126419b80b98652 0x20044028499128a 0x3563fb87fb100e) (w 0x35429e805b0fed 0xca41e8405b8012 0x17e45a687f3178e 0x1fc40758f391006))))))))) (q (q (q (q (q (q (q (q (w 0x15a42be856d0b02 0x57408f40d58932 0xbec00680d50bc2 0x1bc0c5830306ce) (w 0x201c4008499100a 0x3a6004805b0ff6 0x141461280eb0b35 0x1bbc17b8513158a)) (q (w 0x11dc4a38aa9071a 0x10a426e86fb0782 0x1fc0e1410f885a 0x1fa43f8829700da) (w 0x178452f815d02c2 0x43c2ae800d01aa 0xd9c400849901d2 0x201c3fd818b0606))) (q (q (w 0x2402d880500de 0x2402d836711da 0x313a02dc06f0df6 0x3a6145828106c6) (w 0xfbc6e680490409 0x2c402282048093 0x422087c0490a76 0x12429d810f117a)) (q (w 0x2426e86fb01d2 0x13243d54049860a 0x81412d82971a9e 0x14ec028804b008a) (w 0x2426e86fb07ce 0x5a44014045860a 0x3bf43f88f390b02 0x22f40068199034e)))) (q (q (q (w 0x200402480451546 0x201c3fd83050012 0x19f4043806f00b6 0x24037805b060a) (w 0x424464842e808b 0x245b3853f0236 0x137429f8c39081a 0x11400486fb157e)) (q (w 0x2d9c37d8abf015e 0x12600480450a7e 0x228c38985ff1409 0x1245af809d01ce) (w 0x14fc5b38c390a62 0x137437d80450186 0x2aec03140458012 0x159a024c009008a))) (q (q (w 0x17f4602802d019a 0x198c332880308fe 0x174410b8e088097 0x1d1419f8363120a) (w 0xca435d868310e6 0x12c2b4894480b7 0x188426e86fb00b6 0x2455d87fb0932)) (q (w 0x331c31c8af08097 0x9ec202405b88fe 0x119c2328791178a 0x1aec43986990f06) (w 0x12643328b4d0652 0xb4227805a80df 0x10bc037880308fe 0x12c3758713066e))))) (q (q (q (q (w 0x1fec1b986210e4a 0x201c00480451576 0xcfc0d68342805b 0x14ec07a888312ce) (w 0x137437d86a507ca 0xed4669404b8012 0x1fdc025802c80b7 0xb640080450092)) (q (w 0x164c5d784430bd5 0x1fdc441833f1206 0x11426e853d1342 0x24016840b01ea) (w 0x39ac1f588ca805b 0x73437d8ac50a76 0x3b8c0bc838a810f 0x17400f802315e2))) (q (q (w 0x2434145819503fa 0x3d0437986a50d4e 0xc0c27880871e4e 0x73426e89a306ce) (w 0x7e004802d008a 0xb400f84491345 0x2e84401401f808a 0x3b8c0be819b15e2)) (q (w 0x201c18281a7126e 0x1fc42c08ee48047 0x1fec016c8070932 0x17600480451576) (w 0x261c35283630e89 0x69c49b80230326 0x124182880100ba 0x7c00480450df6)))) (q (q (q (w 0x3407780c88093 0xc043738f2711be 0x2684478405d839a 0x12426e853d135e) (w 0x24022801f00ba 0x228c4648b5c803f 0x2d9c29f87d70236 0xce4197880e808b)) (q (w 0x28c29f8531008a 0x12600484dd0df6 0x200c67a8481051d 0x1edc3ef87a50812) (w 0x3b745c784c50f2e 0x1acc00484eb0e4a 0x59463087e880bb 0xf04402805d02ba))) (q (q (w 0x335c09e40878532 0x166433d808b0e8e 0x1c4c350842f1766 0x220c19f873f0e82) (w 0x1fec043853b01ea 0x84400484dd0fee 0x21e00f86fb1666 0x1763f8816100b9)) (q (w 0x1fc40b0835108e5 0x1c4c350842f0862 0xcfc11d873f0e82 0x14ec07a888312ce) (w 0x1fec402805d0782 0x2426e80870fee 0x7c37d8b33042e 0xcfc44187f680bb)))))) (q (q (q (q (q (w 0x3d45ae87130e7e 0x14fc55f881d0a62 0x2ccc400805d0242 0x137437d80490532) (w 0x2092024c009003e 0xe43fc405d865e 0x7c1cf862100ba 0x2c3201cc0491002)) (q (w 0x2d8415b80498a22 0x17fc4518aa3008a 0x13c5af8c390a62 0x17626e86fb0a7e) (w 0x2400f80390146 0x1a8405881fc810f 0x1bbc006873b00ce 0x69c154817901de))) (q (q (w 0x64c51988bd1142 0x21c14c8b33060a 0x7c02e84dd0df6 0x2d0202ec0090072) (w 0xfac00680d10a52 0xb4c0cc81f11926 0x85415a8d55180a 0x1bec3e58231124e)) (q (w 0x24dc55d84a509ba 0xb5c3778cdc810f 0x109c04381931a66 0x2e3c2628edd126e) (w 0x209449f8335101a 0x7c01c839f104e 0x276004805d1576 0x8cc0c9873305c5)))) (q (q (q (w 0x24dc2138473010e 0x2e3c2628edd1e6a 0xd1c61e83250fe2 0x1fe43fd833502ce) (w 0x2455d801f073e 0x200401c805d013a 0x1760758f388073 0xcbc16d81c50ff1)) (q (w 0xe400f86fb010f 0x18f40498246813b 0x27434d84a5039a 0x27601c801f0df6) (w 0x1b9c1808aa30b65 0xe60048039013a 0x185423a875919a9 0x1cec2ca87150506))) (q (q (w 0x137445686a11486 0x1bec29e840b0186 0x28e2528188813b 0x3354040806d0155) (w 0xd9c141828f02ee 0x102c04e836b11a2 0x3a9c23c88ed0fa6 0x165437d8e3f135e)) (q (w 0x137405188ad1486 0x2aa036c53d0186 0x18540fd83bd0052 0x261c4c1817706de) (w 0x1efc38a8aa30506 0x290c39d859500da 0x11e475384290d42 0x1f4c05188ad05de))))) (q (q (q (q (w 0x30c29e89af1c7e 0x137437d801f0072 0x54c402401f8012 0x32014c01f0fee) (w 0x17dc05986831b1a 0x183407086bb18d6 0x614568866502de 0x15a425d88030fe2)) (q (w 0x1dfc4a28041064e 0x6f419b82a509d6 0x4d43f4849911ba 0x7c0048abb0df6) (w 0x2aec3fb89a30ff6 0x200440380290012 0x33d423e815a8053 0x91a01cc00909d6))) (q (q (w 0x169447f876b1992 0x1fc40758f390b32 0x175c24c803f02c2 0xf1429d8ac501aa) (w 0x1e343d480390782 0x374415888030652 0x137437d84c3100a 0x243fd84991806)) (q (w 0x1c8410c4039803e 0x131426787950fb6 0x188424c83a90bc2 0xe347988af080db) (w 0xfac1f289471dc6 0x137437d853b0782 0x243410989248103 0x27626e85fd1e72)))) (q (q (q (w 0x12ec4668ee318d5 0x3cc403f86e9013a 0x2040838ac5020a 0x5840b287f10fd2) (w 0x7c392806d02ba 0xd9c01c80090ff6 0xa640380291346 0x14c401cc0450819)) (q (w 0x137437d80290a7e 0x2bc2014c8010012 0x1b3c06985990886 0xce433d8ad10fe2) (w 0x14240fa842f1006 0x201434d8ae90096 0x1fe4599817b0526 0x1bec00487f7065e))) (q (q (w 0x22d2025c029003e 0x13140f7832904be 0x23d43f4817d171e 0xe1c78e874702ba) (w 0x85c19c87f10116 0x1fec33d84310526 0x1d0438986a1085e 0x268c59983670e4e)) (q (w 0x12c014801f0df6 0xac209825480db 0x3094603865916ba 0x2ccc1b387270e26) (w 0x358c00683af1346 0x14fc5b38c390a62 0x137437d804b00da 0xa640080090052))))))) (q (q (q (q (q (q (w 0xae45a835101e5 0xe340418b8706c6 0x24dc0b789df027e 0x15342b485810fe2) (w 0x241d48bc50bc2 0xac460181350fd2 0xaa025c01f0932 0x20c4a38363078a)) (q (w 0x15f44ef813f071a 0x300c07185690ada 0x57400f84990562 0x4d43f48009126e) (w 0x12c615804b003e 0xe345c384228057 0x15a42c087f113be 0xea45e285e10a9a))) (q (q (w 0x303a025c4990a1e 0x85429d899f03aa 0x20c4a38c510782 0x29cc09f838d0bfa) (w 0x38c2b4813913be 0x57424c84dd0df6 0x4d43f48009126e 0x1fdc015804b100a)) (q (w 0x12c6158009003e 0x243fb88070056 0xae3fd802900c6 0x7c3fb800b0ff1) (w 0x5bc04b853a8017 0x23e41ff87e90782 0x17842b489df071a 0x24dc00f84dd0df6)))) (q (q (q (w 0x10c5e9404b8012 0x25c04189710a76 0x120424d87e902de 0x2426e89370096) (w 0x1bec5998293041e 0x1a6c1fc88048097 0x12041ab892d0d06 0x160419585e108e6)) (q (w 0x85c76e804b0fe2 0x109437d8b330526 0x8ac258404b803e 0x8942c88959085e) (w 0x24dc07686e9012e 0x5843f487f10106 0x1374025815d02ca 0x1bec59982930012))) (q (q (w 0x1fec01580290016 0xadc2ff80488017 0x39c0228aa316c2 0x2d7c61c85311146) (w 0x137437d853f1576 0xde41a587ca8057 0x2e3c2138797163a 0x12676e84c5064a)) (q (w 0x2c00f87f9009a 0x12e00480290056 0x12c212831b0059 0xa4015800b05b6) (w 0x2401587fb0012 0x422005c8010052 0x27442178c2f018e 0x220c19f88ed0d02))))) (q (q (q (q (w 0x26bc06186fb0fee 0x102c07a853d09ba 0x2012014c0090016 0x102c07a87f71492) (w 0x30bc21789a10782 0xa455185070b1a 0x14f437d8e3f135e 0x7c005800909ba)) (q (w 0x26845d68c06803f 0x102c082800d100a 0xa629e84dd135e 0xa431083f11345) (w 0x41437d8e3f0186 0x14f426e89af0816 0xa6004801f0016 0xa446080a90405))) (q (q (w 0x24005801f05b6 0x1fe46d988068017 0x331c578401f9002 0x201460288028053) (w 0xd7c066871500de 0xca409d8307066e 0x15a424c83730e4a 0x10bc11280088057)) (q (w 0x1fc400585cd0b96 0xb40158f30805b 0x5843f487f1010a 0x2f14071815d02ca) (w 0x1fdc40088070932 0x167c00484dd0df6 0x17342e5842f0b8e 0xe22015c9a30016)))) (q (q (q (w 0x26c368836903f6 0x5bc02180ad04ae 0x1fa425e8085051a 0x312016c299174a) (w 0x10bc0168c2b0b3e 0x2c2cf85cd0b96 0x2a015c9a30056 0x1fa2015c02b05da)) (q (w 0xc0c025c16509be 0x201c005859f178a 0x18e01589a306ce 0x18c036ca1b0fe1) (w 0x171c400800b0b3e 0xe7c0e240638016 0xac16d80631346 0x167c00f402b8df6))) (q (q (w 0x2e8a00fc00b0b8e 0x2e2c3e54063894a 0xa6c2258063100a 0x1fa4213848115e2) (w 0x13142ef89370b32 0xcd43f88ba5171e 0x167c3fc880302ce 0xac00f88b70862)) (q (w 0x2c2e685cb085e 0x2c2e388010012 0x58401187f0803f 0x17342cf8807178a) (w 0x7c004802b0016 0x160401687f08047 0x8c5e4815d0bb6 0x17342e5842f0b3e)))))) (q (q (q (q (q (w 0xac00f83050016 0x7e00585c71002 0x8e005859f1bf5 0xd7a015c041100d) (w 0xb619484991806 0x75c32287211991 0x1fdc01688050bfa 0x141479885250056)) (q (w 0x13ac37d8cc70052 0x1fc477185cb09ba 0x1734004802302c2 0x7c40384990bae) (w 0x892015c00b0b3e 0x200c0c282cb01a6 0x2e942eb87e90056 0x58440387f10932))) (q (q (w 0x167c004802302ba 0x2c2e685cb085e 0x24dc1124023803e 0xae0b087e90fe2) (w 0x201c5e2813502ba 0x10bc011801f0b3e 0x2400585cd0b96 0x115402d82bc8047)) (q (w 0x2b4021809b00f2 0xa340b78085005b 0x268c3f887e9053a 0x2d14240849b0ad2) (w 0x1bec00485df0bb6 0x17342e5842f0b3e 0x7c01183f50016 0x10e05387f88083)))) (q (q (q (w 0xa3404285990059 0x1fa43f884bd053a 0x5740218ba502c2 0x171c2cf86fb0082) (w 0x10bc011801f07ea 0x2400585cd0b96 0xb602487f88047 0xa43f4816f14e5)) (q (w 0x16043f88937174a 0x137401685db0ad2 0x8c00f83f50b3e 0x2400585cd0b96) (w 0x5740b2802a803f 0x10bc0048023003e 0x200400585cd0b96 0x177200fc00b0b8e))) (q (q (w 0x12bc24088050172 0x1ac462841b066e 0x167c47380451e62 0x1fec1d3853f100e) (w 0x17342e5842f003e 0x8e20680090016 0xe9c25a80390831 0x8c3fd81210a7e)) (q (w 0x17342e5842f0012 0x1032011c01f0016 0x1e7c4018bed0b32 0x17342e5842f0046) (w 0x7c3fd853f0016 0x1f42014c8070012 0xce43f8859902be 0x20144018cdf0fee))))) (q (q (q (q (w 0x8c0148b3b009e 0x1fec1d3853f1346 0x17342e5842f003e 0x2f92011c0090016) (w 0x11439b815f0a96 0xe9c3f487f1096e 0x1fec0b281610a7e 0x10bc37d80090046)) (q (w 0x7c00585cd0b96 0x228c2228bba8047 0x2dac28289371546 0x14fc5af83a7185e) (w 0x137437d80230ff6 0x172c21785c70012 0x7e00f800b0b9a 0x2002011c1cd1925))) (q (q (w 0x2e00585c7003e 0x364025401f9012 0xa63fc88950fee 0xae3fe8075003d) (w 0xb6151811d12b5 0x377c34783c5137d 0x1a341308d4e8073 0x10e23f86188083)) (q (w 0x1cf2022c8210a0d 0x230c17986ef129a 0x16e08881588097 0x18e2e085c517cd) (w 0xf940068c870f09 0x18442738f270c7a 0x11fc38185fd039a 0x1e63468efe80df)))) (q (q (q (w 0x1e1a03fc8870ff9 0x1542040c329066e 0x1c41d7842d07b2 0xe3c58840718fae) (w 0x13dc27e872309a2 0x3f407b874c8107 0x6cc18a81ec810b 0x171479980628117)) (q (w 0x7fc67f8206812f 0x83c35483ec8137 0x1c040e6807d0c7a 0x291a03ec5fd08fe) (w 0x5cc470409d8036 0xc0c02940a38df2 0xc0c2bd81aa80a7 0x1ee2054c4f10576))) (q (q (w 0x17f402140ab8b42 0x73423f863c8087 0x17ec30840ad8bfa 0x1c0418181cd094a) (w 0x2a3c19b89b6815f 0x1bac24340b19986 0x2e631e887b13ea 0x1afc5f886871201)) (q (w 0x26741b140c58d82 0x16d408a8468818f 0x33635289d68193 0x81c30c828b0cfd) (w 0x356356830e81a3 0x38634282e1188d 0x38e61186a10621 0x25aa074c39914a9)))))))) (q (q (q (w 0x13c40140eb9aea 0x383c1f940ed8ff6 0x9f440040f38832 0x15b46b7879681ef) (w 0x3af4332878b0afa 0x1ffa07ec7070652 0x4263fe80030056 0x43e34585ad0e55)) (q (w 0x1ba056c7010159 0x1fc2037c07d0606 0x24a45ea87e905e2 0x200440388950ff2) (w 0x235c07b87f71012 0x1fda03ec8091002 0x23f470c40f790f2 0x43c2d88a8f17b6))) (q (q (w 0x10424c8707066e 0x201c03e88011012 0xf2465d88768083 0x1ffc68a880680fb) (w 0x43e40080410016 0x1a0c3948bb11e81 0x200c37986650d76 0x73402984f10ca2)) (w 0x357c00b87f7112a 0x1ffc40088070932 0x20141fa80410016 0x5e08780a70ff2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,712789),(2,31133049948873632766033936),(3,17114726612),(4,2089172),(5,2089175),(8,24181209923200708931395602),(11,8855446017777108164648),(14,127008962437172),(15,1761406),(16,70126147137343280271925381),(17,77077913376038258323415080),(18,990879889489084549),(19,4787215711312213236697871264686121),(20,5792714523496650440737),(21,14430142561),(22,64986515060297305875529779),(23,8117540287062052216884),(24,1013416031312281672),(25,311995045264377706285216661545),(26,9408924972111030395086),(27,727939574434689301094127222825),(28,572013784035090505),(29,235234904478833254124061311020),(31,3578997144961375633440),(32,1144046261780422709),(33,1062976521021718568),(34,66498890031626626956189749),(36,436889300391764000),(37,5172623587974539972199445515657366),(38,100609676443681),(39,132506520821961),(42,7969930299079092658311),(44,572019281996030039),(45,698109621436596238),(46,8449599695888791609477),(49,8449622218285445210325),(50,8117369121137342062644),(51,79723788034088),(52,34155733464322924599484457),(53,110510113611816),(54,10469777502),(55,628946084029577253731834454056),(56,596752388862871811404004892712),(57,70125113998062017532010536),(58,8523620437),(59,60452748093337568881442856),(60,38387564236875826289131564),(61,8449478081103512387636),(62,9408695218151759618070),(63,14228357213),(64,26575544366),(65,2474731300440843791027288165154836),(66,218256749289476),(67,77078097884010841301753896),(68,463910897015136263),(69,572013780679335944),(70,8523364137141049639047),(72,9372076524908358353095),(73,1564855),(74,4649088461165818208297),(75,8449622218285310992597),(77,574473698252265859756737200168),(78,27203930345656096844718117),(80,382836208453361669),(81,631419243803661423435591163944),(82,100609676525616),(84,631419243914247312285203079208),(85,123314603001753681254866966),(86,1071983720276615208),(87,72846303919362303432515624),(88,38387195238942308181835829),(91,1080943082788888617),(92,347128892848015578566422059032228356612262),(93,900789752046477365),(96,67077122334797),(97,123709488275657),(98,2292167328064661900905964781486128),(99,631415918076926232755344408721),(100,414381199336292381),(101,1736791),(102,9408884439712907468966),(103,1753300),(104,39881545959620373203305837990534774824),(106,631424986754742951078832488620),(108,12953575607),(109,123708011454517),(112,4685981958110806851639),(113,77077913376034960459817143),(115,8449577176790337634356),(116,2089338282685433766908243275472914),(117,77077211818719932001476630),(118,132505446154312),(119,117107988668468),(120,3320765255823653191724),(121,574473699433001613256558190788),(123,12214853729),(125,18777292767210844236467410588609576988),(126,38387564191842026891100204),(129,423386198628032519),(132,1736801),(134,14362787991),(139,27203708975712865108738092),(140,97866467409957),(144,132506789158952),(145,9076816018191838306356),(147,869295340913229876),(148,671110017394835484),(150,7932969250889076342836),(151,9408924955616275120230),(152,9408924972110761763006),(153,508963389251969103),(154,62127306252305),(163,508950193501446151),(165,88860733678588561841373224),(171,106115287662644),(173,549501282114150470),(177,1148541614333436064),(180,6789068413999151546420),(199,4169423574553286058025),(201,95118829191208),(203,8191322753160126275721),(204,90718635196456),(205,125905154768936),(206,1040457422299242536),(207,828757449729155124),(210,125905155432500),(211,959367886706810932),(212,1026915284114505769),(216,391853303446970375),(223,17531416839961858464342022),(227,96218475716648),(228,9076883578784056729640),(229,100616522227752),(230,127005875298344),(231,127004801294376),(232,1013427027636887699),(236,819750800901324841),(237,1035923583015108649),(238,27808430036345073612931076),(239,101717039816745),(241,85767611654165),(250,77077913371533558714646569),(251,572024226576769071),(252,64986515060305552884154408),(255,8560118009300832780328),(256,8560081975006121230376),(257,1573020),(259,8560118009300698333224),(261,8188035117),(274,7859236301295347466385),(286,495452588557656105),(287,508962286787223593),(288,702640714291093596),(298,72846340893926240267346056),(300,21460573363691889757585447),(316,12819292273),(318,17046446135),(323,508962288934920245),(324,132503634845841),(332,132504104607784),(336,8855234388183684874281),(339,8302003219252859297939),(343,70126220505419381507285014),(345,12282388532),(346,12550823988),(352,8117288054693976645684),(355,72846562322415717403254985),(357,454914693212176404),(358,8449581680390233628820),(360,828760198978109492),(361,101167016345652),(362,9076653869361651695668),(363,97867541938228),(364,101166076821556),(366,12214853719),(373,74357239941050192614580356),(377,855785096552431766),(380,72846340749789057327202344),(384,101717106917416),(385,106115288719400),(386,106115287646248),(388,105565532897321),(393,8523210791),(396,9076829514694921470004),(397,959372835784204340),(408,27203708975713965157335084),(422,572019281995948097),(425,38387490413867435091746860),(432,125907034955959),(433,140200686117036),(434,8523265057949247488175),(438,17046364215),(440,139650796011693),(446,8302007725051845279901),(447,1013427027905683604),(450,9408852893623251083304),(456,267425577478554614064260530222),(457,69824156344390),(460,454917443333464069),(461,1819524072674353205),(462,8892344059559383851165),(468,62128917159968),(472,69823436044559764602110084),(479,8892235973168259457064),(487,69825901289551),(493,855785096552194183),(494,549493036313665555),(507,222104905957420),(512,14228119649),(515,77077913371533560258298049),(518,1278005),(531,224306412503116),(533,572009384579162156),(539,67076719624269),(543,11953868503918762827785),(544,81922609283100),(547,1278017),(552,77077913403056558559535294),(553,69825498636335),(562,62129655373895),(565,26296165957182364370239506),(566,963886877013344311),(570,132506789388328),(575,128108608659496),(579,631424986976031819071848169606),(584,8560329705973458854023),(590,508966136420245521),(592,128108474212392),(594,132506789404712),(595,463909248687333417),(596,224308895670348),(599,128108608430120),(601,279804977649876333548764725277),(610,6510305312),(611,69823915646403678327701544),(613,70125999554384591188443332),(621,14647120165776485146642),(627,8560329705974398378119),(631,1080989268316954677),(640,8523595823),(641,38387453461827544915828780),(651,1040432681274720296),(654,8560320698771720339541),(657,8560320691626237272116),(661,7121298996996938539048),(663,4685936907269448351788),(667,76775645023141755612676297),(668,67103352950395507508174889),(674,8560320698773867495464),(679,1148555360108077246),(682,1148550411634647206),(685,1148541614736023735),(686,999917328065290387),(687,8302003219252859297927),(689,1040455223679312073),(690,70126147164355527891656745),(695,4990069519421162123987203521937448),(697,1085497268072390852),(701,110510717607976),(706,22542538678277),(709,2576145823130181102813050780991534),(720,53332421566486),(743,1071984270166769830),(744,34088551882759),(745,38387490413872933992087596),(748,100616924201000),(754,77077913371531361167876286),(755,72846340790326953545629736),(758,70126146885084519554785332),(769,27203967239142594794635270),(770,828717862478225437),(775,454917444139032612),(777,8892371098751414640836),(799,631419243803620891038474215464),(800,463924641380343855),(801,828752501322965044),(805,8892362092100639424552),(808,8523265061247782141992),(810,4685977453959947149334),(813,9408852893623183974440),(815,869299193498730536),(823,101167352021044),(826,119989282180510362326441990),(842,572019281861713973),(843,64383048193584835601342500),(844,38085258954455229361668140),(846,70126147164364874680680500),(853,628946084029577262529404018834),(855,85768417239069),(866,53332152868902),(883,968374534258720808),(888,47834259382294),(903,8523595835),(907,986394433817075869),(909,12483657775),(915,1148555358832697527),(918,38387195256956705952972844),(919,125906362728488),(922,1031386441974095889),(928,140203706269886),(929,55617339782623201728323657),(933,213858904293420),(934,218254266122244),(935,106115221545127),(936,222652312633348),(937,224851335888900),(939,100061397131317),(941,982955222269371850474635305001),(943,72845197092194933309243432),(944,1040457421293019176),(945,3252501),(946,53881573171255),(947,508963389318815791),(950,7969952765943562543145),(954,62129655373872),(955,116558701961237),(958,3252519),(959,30239925542919),(960,33854018585813373099032620),(961,216057927548972),(963,217707194990636),(965,222105241501740),(966,224854020571180),(970,216060075294796),(971,222657145061452),(972,2361444478803599786012),(975,7969952768692341612585),(976,572019281996021844),(979,3431477246563149266988),(982,3252551),(983,3318087),(985,218259904036963),(986,1013427027636887685),(987,217709342736460),(989,33853944789819433645621292),(990,1076477972109123721),(994,486444288650321940),(995,8892371100951109099721),(996,47832715681845),(997,27448057902),(998,486444289657053225),(1001,1085491219684565152),(1006,47833118335026),(1008,8781695141206379520040),(1010,4888650045273899197649841059971124),(1015,1148550411634614491),(1017,55531914305581),(1029,1013416031782568093),(1039,70126147083293487807922309),(1044,8449581681490282053765),(1049,55531042054180),(1053,18611220419660878860834362446597111824),(1058,72846303856306410151280680),(1063,72846340902928491451121790),(1066,9408924972110761763009),(1068,77078282337941882249027756),(1073,463922444504809545),(1076,8523595838),(1077,8523595831),(1078,2555863417153749595076360365522985),(1082,463909248217432086),(1083,463922444504735766),(1084,8523620407),(1085,1071984270166614182),(1087,67624126308374),(1088,53332152950839),(1090,47832917008437),(1095,9408924972110761697320),(1096,33854018585810625662386222),(1097,9076667383459068690484),(1098,101709120978984),(1099,8338387735762541396008),(1100,1040457422434017446),(1101,8523368657784919367830),(1102,8523726942),(1103,30240126828564),(1106,101709120962600),(1108,8523726910),(1114,3320765255823988736044),(1118,117110337593396),(1119,9408970013605063614672),(1120,1013428127953821748),(1121,9408695262688423854230),(1123,9076843046387410083975),(1127,7932955736241568268423),(1128,140200551833772),(1131,8523620417),(1137,1148541612991119505),(1139,7969952819276588228756),(1144,68010047306144916779876404),(1145,69823350833184),(1146,109960826789897),(1149,8855482116403384385732),(1153,1148544913673650366),(1154,34088551882790),(1155,8892344075503711821981),(1156,508962288934920212),(1158,77077544414123640489361580),(1159,454892702644117542),(1160,8892402623948134940845),(1161,8523710556),(1162,571992890495377446),(1163,463926291520200745),(1164,88517196308560),(1171,140204578291884),(1176,106114617499808),(1177,8892402627797969141932),(1179,117108525670452),(1180,8187912261),(1182,8892344059559786291240),(1183,35737752207393),(1184,106115154346036),(1196,117108995416116),(1199,70126220757660545743331415),(1203,30240126844950),(1204,8560320698775009263749),(1205,391851654649405462),(1206,67077793423452),(1210,9224480046622218576019),(1213,9076811516241478590614),(1214,3431477246563619029036),(1215,990910679572709445),(1216,70125667467947571225600133),(1219,138001058529332),(1223,495452589698629654),(1225,4685981958111276490793),(1232,8523409190731657134287),(1233,1572917),(1234,972895730301067411),(1235,8302025731200729120908),(1237,60480052568102),(1243,38387490413869084560539692),(1244,3800452665382795665449),(1245,8523472967),(1246,8523538487),(1249,4706091023448653364388929567383605),(1250,2287643987311497232388),(1251,9076870067985173766183),(1253,62129185521700),(1255,70126220825214540153888823),(1256,1148544913673674942),(1257,463926292795432998),(1258,8523489359),(1261,8523538494),(1262,9408708773487305965734),(1264,6788910781414049914932),(1265,7969930299079227113481),(1266,463918595878494230),(1268,69826572509278),(1272,74356059178275094828253334),(1276,8892371100950437871782),(1277,62128917241873),(1278,7121271962747944738838),(1279,508966136420106257),(1280,56629546967087),(1281,495452589698654246),(1287,4685981960860659916841),(1291,8523538497),(1292,131951059410985),(1297,574473095154568256077478568134),(1298,5704917069),(1299,1085494519158989007),(1309,454889953395261445),(1310,454905898461274129),(1313,9408924968811891458255),(1314,101167016222772),(1315,27203930345656096844718084),(1316,463909248217456662),(1317,59380406648868),(1322,31131979875570177766735876),(1323,609138438938101369166222458921),(1328,86321663098932),(1332,50583642480660),(1333,1148553160883421307),(1337,564567156693471051242527760436),(1339,1031448024424554697),(1344,8117540287063797243956),(1349,959367887646335028),(1351,8523620411),(1352,986407079945412756),(1354,62129185767492),(1355,9408884439714383716527),(1359,1837536275516366929),(1361,117107988676660),(1363,4362461201),(1365,508963389318750249),(1366,69827176046639),(1369,33852284393686771224117264),(1370,486444287844851717),(1372,33853243727977340482420752),(1378,118209782145156),(1381,30226466282644251840389124),(1382,1071983720276877513),(1384,454893802491289620),(1386,56631627227183),(1387,59380540940324),(1390,9408924972660920287408),(1391,59380540940356),(1393,55531578957860),(1399,56631627014151),(1402,436896997912944648),(1406,8523620414),(1409,70126220870269782511911047),(1410,972895723387936791),(1417,33854018585804027250196524),(1423,571992889958408224),(1424,2292135137996457148764911801876486),(1429,7969961829224622252167),(1431,1130507972356915350),(1435,574472188349523076264823423111),(1437,9408924972109419585729),(1438,70126220946838673564442760),(1439,436900847076114449),(1440,68916741670855888258367620),(1441,609133602681357536392912232594),(1444,70126220825214540153864254),(1445,906210194089666827543604756526),(1446,62129185620016),(1448,53331481591825),(1449,132504104681649),(1453,25692736177649662017519660),(1458,7248511067),(1460,574473094970082798742581878982),(1461,972894630654926900),(1463,65289669010057028514799751),(1469,9408924972660719100111),(1473,508963389520404559),(1476,292764215503224854),(1478,55531914502217),(1485,69826371133505),(1487,2555860939762476901350322098241609),(1490,53332622778385),(1494,123709890928846),(1499,1013428127551529120),(1502,1148550411634352305),(1503,454910296508121096),(1505,8523620381),(1511,463918595744276548),(1515,609138438975003851867372839078),(1516,1085494519158644788),(1517,508960090515800137),(1519,53332153073729),(1524,572019281391935567),(1527,454917440850173957),(1529,109407917236306),(1533,828752500584661044),(1535,53332421566496),(1537,62127776047145),(1539,990910679573217413),(1540,887310291594952756),(1542,6510272541),(1546,8892344075504718184593),(1549,1148555360108077278),(1550,8302025743298712903840),(1553,1148550411231813822),(1555,135802035404852),(1561,35738288988177),(1562,69825297129527),(1564,9076798002144061571207),(1566,53330676473904),(1568,114905475432540),(1571,69826572509246),(1572,69826572509239),(1573,8449622212786611527828),(1580,4501446956782230888501),(1590,1040457422299799716),(1596,123314566121771383975936044),(1599,30829748465705265861550086),(1602,423386197419933718),(1604,8523251547150365376678),(1607,75566940541929214574641284),(1610,38386715538020300621275180),(1611,88859848212345678522023942),(1614,123709689569481),(1615,423386197889835030),(1616,463909248888594464),(1619,105558955188277),(1622,16949563708181030193928527322701692967),(1623,990910679572701236),(1624,62129185718308),(1628,8449599694788474601619),(1630,8892344075504718160017),(1633,69826371133527),(1634,77077913376038260336623788),(1635,1031444175731146949),(1639,8855482116403384426692),(1644,8301940153461960220805),(1645,1148524020133584948),(1647,463926290647785513),(1650,8523355139278918459429),(1651,463901001746030614),(1652,8449568153646620778548),(1653,51682885427219),(1655,571987392802971689),(1656,508960090381541455),(1657,1076482913400971337),(1658,97926681115946059326627910),(1659,8892344075504718618825),(1661,8892344070555641061533),(1664,69826572566636),(1665,252558810735946541210676813830),(1666,47832447107091),(1667,67075914219597),(1668,950363987329343654),(1671,463922444504588329),(1672,53331213131793),(1675,3984951635166512840726),(1676,9408884439712303276198),(1681,8892344075503711551645),(1687,27203930345656096844718101),(1692,123709689569425),(1694,53332622811168),(1696,30829305680793252013326340),(1708,495452587550883862),(1711,1148524020670062645),(1712,572013781216305199),(1714,454892702778335252),(1717,29017651170518961356374044),(1718,1067459227310989472),(1719,572024230469533775),(1720,574473397201542205999301558324),(1726,69826572566629),(1727,463918595274448951),(1728,122601385541654),(1734,9076870068535266394247),(1735,30830929165428868883472390),(1736,3800484190580187258921),(1737,463904850171043881),(1738,463901001410486280),(1741,463926293466570784),(1744,1148555359906750654),(1745,4827785482278566801817606686490711),(1746,65289669010055925983150215),(1747,14966317111),(1749,51682885550135),(1750,8302034749398522790045),(1751,572008833883758630),(1754,981901830581199045),(1756,6778798125),(1759,405366852517634094),(1762,7248502869),(1764,1004372540053184550),(1765,311994743623349224523654709292),(1767,88859811120687052333850660),(1768,508963389520125993),(1770,572010485164728400),(1772,38386973864502624180953141),(1773,8302034750498370273430),(1778,3320765255824458498092),(1780,508966138030661649),(1783,83021651173429),(1785,67077457748045),(1787,14646962515047495122948),(1797,67077793497165),(1798,302091525798725963416982634540),(1803,557138307236750695397525020727),(1805,1004359347591594057),(1807,51682885427238),(1809,56631426015279),(1810,240187571441019951737509085201),(1812,1787975784867209222),(1813,8523224525002509697087),(1820,69824827506767),(1825,56630687965263),(1827,106115288719412),(1828,1753173),(1833,9076811512392852299977),(1837,1819484489450373164),(1839,1751948085346484228),(1842,1148550411634647238),(1844,69827176570927),(1845,9408695262138332397718),(1846,1783487578738401321),(1847,217709544120398),(1851,1148524020133707828),(1856,1148550411634647175),(1858,1837521980522872908),(1859,968374535534575763),(1862,554004883889045550),(1865,572013783632502857),(1870,508967237810921513),(1877,423386199030833174),(1878,62128111853641),(1879,7248552027),(1883,572013781216305193),(1886,69826572492892),(1887,69826572492829),(1890,4169401060405856100425),(1893,67625804152854),(1902,53331481927712),(1904,14647093138680357363716),(1905,121510330744989),(1911,70126220870269782511984775),(1913,9076811514592278274198),(1926,77077913371533560258347208),(1933,62129320009796),(1934,1085473625820340369),(1935,4686022487208381456452),(1936,807167736395659413863899660294),(1941,8449599694788474675347),(1944,117108525670534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8a029c56d1d89 0x33d428f805f1cbe 0x1edc1e1814715ea 0x16ac5ed875b0afa) (w 0x1264029879f00d2 0x5c275800b0ffe 0x1c40088070a8e 0x5e1fa80410016)) (q (w 0x2b2c56a821b07ed 0x101400a8797018a 0x79400281be802b 0x86c04f862f007a) (w 0x1b0436a8ecb0d12 0xea40ad83290d76 0x2f3c20280150cd6 0x14c00b81330792))) (q (q (w 0x201c40087ff0932 0x104003800b09d6 0x18ac12c862c802b 0x172449380d4802f) (w 0xe1c6d68291050a 0x2804454403d9a72 0xe4c19b89b7116a 0xca41e483cf1d26)) (q (w 0x24142e881c08083 0x7dc040877d06b6 0x14f4603409f8e0e 0x2b1475e87fd0ad2) (w 0x1944684880309de 0x225404981cd00de 0x1c941b988070fee 0x20141fa87ff013e)))) (q (q (q (w 0x201c1fa80bb002a 0x259c0818d0280df 0x28c080859f110a 0xca419b87f11abe) (w 0x18fc3ff87f70672 0x1bc40480070016 0x1e4d18015100a 0x311c70583370855)) (q (w 0x1be34289e90e0e 0x201c3ff800b1012 0x1d0a051c007013f 0x3841a687f7112a) (w 0x28c00388070792 0x357c080807c814f 0x28c0038ca7018b 0x1c9a06ac0a71012))) (q (q (w 0x230c02586ef0b92 0x1fe444a807d01ea 0x1c0498621002a 0x20243fb86fd0146) (w 0x1e06a832f014e 0x141c7988da71871 0x2c40483390fe2 0x13744d08bad0dfe)) (q (w 0x1ff2025c53d100a 0x1ffc00a804b031e 0xbaa025c807000e 0x200c5d68063180e) (w 0x14f426e879f1342 0x22d2051c6ff100e 0x2274345807914d2 0x1e6194878d0952))))) (q (q (q (q (w 0x1ecc0a38b5b0dc1 0xca404082c51c52 0x1c1c19b8e6900f2 0x28c3fe82871d5a) (w 0x2c404804b0fee 0x1c40380150ffe 0xb2407d404b900a 0x5d44fe40798672)) (q (w 0x77c08080950ff2 0x4d43f480150fee 0x201c00383f50176 0x1a0c6d040a38096) (w 0x198c6b686bd124e 0x200c2fe83b3004e 0x39b43c38231047e 0x167c3ad83370652))) (q (q (w 0x240c69c85930be2 0xc3fe81750ab6 0x202409a87e9002a 0x1c40283f50176) (w 0x28c04982db100e 0x27c013c9a30096 0x341403c846a8097 0x17546c981b71402)) (q (w 0x201c0018007002a 0x1e6013804b0792 0x1fc40ba855b0079 0x24c19783390ff2) (w 0x1e43fb80411012 0xc3fe87350fd2 0x18846e888030096 0x1c4038015004e)))) (q (q (q (w 0x20ac0058834800f 0x139c379808c802b 0xc0c2f381ff03f2 0x9e0e684a50532) (w 0x21a201ec1cd12bd 0x8a020c8a90f02 0xd7445440238172 0x5cc3e9404b8d22)) (q (w 0x236005827c80f3 0x1fe404fc0270fee 0x28e00388050ffe 0x2004053c0790819) (w 0x1ffc3fc80a30173 0xcfc02040a3800e 0x10340fb8173070e 0xac40083290e0e))) (q (q (w 0x1fdc14c86b30146 0x1fe4013800b1012 0x10600388050ffe 0x1fdc020821f113d) (w 0x201400387f9004e 0x24f2020c32f0ffe 0x2ee00385d1067e 0x35043a8839b1209)) (q (w 0x200406b80dd0176 0x28c3fe802b0eee 0x1fdc020870703ee 0x1fe4013800b1012) (w 0x9e00388050ffe 0x9a020c8d71001 0x1ef443d4027865e 0x3644228c89015e)))))) (q (q (q (q (q (w 0x12943fb8895039a 0x143c4de87f90532 0x9c1fa8007100a 0x35b448c88008147) (w 0x1b2c662888f0902 0x1a6c2038add1abe 0x143c3fc8299094a 0x9c1fa8007100a)) (q (w 0x2bc0518808815f 0x2be0138a170147 0x12940e680930045 0x20243ab869b0df2) (w 0x9c28780a3015e 0x8e00383f5100a 0x19d2013c08d0ffd 0x22a42e8868f0f4e))) (q (q (w 0x5cc1c387fd067e 0xce43c387f100f2 0x2c4048d610652 0x1ffc0138801000e) (w 0x8c00387f90532 0x1c14c8382804f 0x1fe43fb80d9112a 0x27c2013c32f004e)) (q (w 0x23638181050576 0x140a013c337004d 0xf241c983cf06a6 0x1e543bd814b1d26) (w 0xf241e783931d26 0x9a051c023004e 0x280a057c023018a 0x1bbc0d6873d0d06)))) (q (q (q (w 0x1f407a88c305e6 0x1fdc44a80d90dfa 0x9c0518809015e 0xcbc19b87f90046) (w 0xe3478f8b128047 0x16c42b2835d113a 0x3b8c02e8a8f15fa 0x1acc51385fd0c8e)) (q (w 0x1fc40158707000e 0x202401188050672 0xc4c48740278016 0x2aca02ec707155a) (w 0x1dec2d88037174a 0xca443c805d0f06 0x1c35980271006 0xcbc011800b1012))) (q (q (w 0x114031897a804f 0x137429e8079175a 0x160c0784037800e 0x21ac0ee854d0b7e) (w 0xa9467780a10efe 0x14941be40458046 0x6b425c890713f2 0x23d438b81ed085e)) (q (w 0x202c12d829d16a6 0x5cc02287f701b2 0x289c01b87fd081a 0x202401183f51006) (w 0x1c40286ff0016 0x1a01bc0271002 0x20cc3fe4079814e 0x8c01b818500f2))))) (q (q (q (q (w 0x9e4d180271002 0x1b6c26c80e9121d 0x174c48985570f76 0x10dc0a18ab30f2e) (w 0xfc5d2878b113a 0xca40258afd0b62 0x8c00386b30072 0x2c4048707004e)) (q (w 0x1ffc00380b90ffe 0x44401240378ff2 0x15a407a800d017e 0xbf446780b309a6) (w 0xb0c0d68a5503ba 0x7b415c8e290306 0x96c5a9808903de 0x1e1c78e838711ea))) (q (q (w 0x1c0c06c800707ea 0x8c01380450fee 0x12c194800b1012 0xac206880102e6) (w 0x20243fc80370ffa 0xcbc3ff80270016 0x1d6c3c34025866e 0x16f44de835d06aa)) (q (w 0x9e011802513b6 0x198c3908c410d9d 0xfd42ea85470eda 0xc3fe850f000e) (w 0x2002015c023004a 0x200c2cf802b0bca 0x101c6af8bbd0e82 0x143c00383f50d36)))) (q (q (q (w 0xae01280030ffa 0xac4048337004d 0x7d2013c8050ff2 0x191c25689d101c6) (w 0xcbc013402b9e1a 0xde22983f6804f 0xca4030808b1169 0x1cb201cc3931076)) (q (w 0x1e5c01b80390652 0xc74983cf0726 0x386c3a040378792 0x280c31786830db6) (w 0x33cc39e40398792 0x1fdc37e8b2f0e4e 0x3d401c81ad036e 0x8c0128d5f00fa))) (q (q (w 0xcdc01b403f804e 0x202401f89a2806f 0x8c0128027006e 0x32003c0070d66) (w 0x1aaa011c19d1e56 0x167c5a44025934a 0xd2448a89c3035a 0x325c34783d2804f)) (q (w 0x1dec3c587af002e 0x5f430e40378f06 0x1160048848807f 0x177a025c57d1d09) (w 0x1b42030c5a71c86 0x170c6da40798532 0x2dec5d6407d81e6 0x226090804f19ee))))))) (q (q (q (q (q (q (w 0x3f2012c3df0049 0x1592045c337047e 0x31b42fe86491302 0x16e45f48e388143) (w 0x29e21c8ee08147 0x1fc40b98bb706f9 0x12fc19783390ff2 0x201c00387fb0a82)) (q (w 0x27e04f8800815f 0x23c072805b1d0d 0xdc00687e915de 0xcfc1ae83bf0a56) (w 0x21ac43487f70052 0x1fe404f88050bf2 0x1fec29f807101da 0x202440085b1000e))) (q (q (w 0xca419b87ff0016 0x100419c87f1065e 0x2c40480af1002 0x1fda014c8070ffe) (w 0x13944d2889b1bde 0xf7c64e8b3d0af6 0x2c40484af0ac6 0x1ffc00387fb0a82)) (q (w 0x16e0378804806f 0x1ffc0058809006e 0x225471540378052 0x173c3418b9b0e62) (w 0x1fdc44b81cd0de6 0x202401b88010b62 0xf7c25786210016 0x1c600387fb0ffe)))) (q (q (q (w 0xd6c6d781ad139d 0x1fec25783df00e2 0xdc40085b1000e 0x16c3ff800b1012) (w 0xa43ff800b1012 0xde01889a28053 0x1c40089bd0fee 0x23e01480718d66)) (q (w 0xf43fb8101055d 0x1fec090808f0b52 0x213a047c029000e 0x357c59d854f0e26) (w 0x23c40489a30532 0x1c3fd81210052 0x2245bd807c811f 0x150c02780711012))) (q (q (w 0x143c40080cf097e 0x1c3fd81210052 0x13140584071811e 0x1fe429587e902ca) (w 0x24c21b87f1065e 0x23c40287070672 0x1f603880290b52 0x17e43fb8c591bb1)) (q (w 0x3b403e8707079e 0x1c2d480030ffa 0xa4038808f100a 0x23c37e808680fb) (w 0x22d2043c07d1012 0x1f242628b5100c2 0x3c741c387e902ba 0x1fc44d182991abe))))) (q (q (q (q (w 0x21c3fb83390c82 0x2407685f90fe6 0x2014038807d1012 0x1860148007011e) (w 0x29dc2488091191d 0x17f40568761033a 0x2f5a038c701095e 0x34041978683112a)) (q (w 0x1c9403888030cca 0x9e416d850f019e 0x12bc03088070052 0x73438080070ff6) (w 0x202431f89a280e3 0xa428780cf00e2 0x17dc711801680e3 0x12841d686170652))) (q (q (w 0x340433186651006 0x201c6238685066e 0x1c3fd850f019e 0x184038880505b6) (w 0x196c20640178052 0x5c404832f0ff2 0x5cc0b1836c802f 0xcbc19c87f90fe2)) (q (w 0x1c3fd850f019e 0x5e00b87f70052 0x2002038c0db02c5 0x1ac5814017802e) (w 0x113c19c87f10046 0xeb430b88fb199e 0x1fec25780610bfa 0x2a44d14023800e)))) (q (q (q (w 0x1fec257803d1012 0x5c0118029000e 0x387c65688848047 0x8c3fb82a50b56) (w 0xa400b83370652 0x8e00b81090c42 0x1fc429589fb0fd1 0x5c13c89a30672)) (q (w 0xf60148061100e 0x6ec31486d71c19 0x387c6d585a10a36 0xcdc19481010b56) (w 0x2014099803d0fee 0x5c03088070046 0x1c01b40178052 0x200c012805a8047))) (q (q (w 0x1acc00387fb0d2a 0x1504011800b1012 0x1fec40080c30ffa 0x269c3fc4023800e) (w 0x2da40138a23089a 0x193430980d303c6 0x337c4028ad107be 0x1ff42a080171006)) (q (w 0x12fc00588090186 0x2012012c0070ff6 0x1fec01287c71d6e 0x2c4048017000e) (w 0x1aac2728e52804b 0x9e2a086ff0a6e 0x264c6738b050479 0x200c01388050d0a)))))) (q (q (q (q (q (w 0x1fdc01288070d2a 0x150440487fd0046 0x1c3fd800b0186 0x1032011c801002e) (w 0x33c19787f919f6 0x200400387fb0046 0x32741d680a0804b 0x201c3cf880314ee)) (q (w 0x33c00b8543004a 0x200400387fb0046 0x9403788068053 0x268a012c029100a) (w 0x33c012880900e2 0x1c3fd88010046 0x275459f827e8047 0x1d2c3c78b131b9e))) (q (q (w 0xcdc02e87830ef6 0x16c444e81850652 0xb2012c0170046 0x346b281ad020a) (w 0x10fc007801903d6 0x16c401289170742 0x1db459586710e42 0x13ac29f84dd065e)) (q (w 0x1ea401180070ff6 0x614194805d0f1a 0x202400b8803066e 0x8c20082db0016) (w 0x8c07b800b1012 0x3e3ff800b1012 0x100200cc8d70ff1 0x1c3fd800f009e)))) (q (q (q (w 0x2c4048023100e 0x34bc3e6400f8ffe 0x177c39082cb0916 0x5945a884c50bb6) (w 0x24c78e87e90b56 0xcbc3fc8185100e 0x8c00183390fe2 0x960078007002e)) (q (w 0x20246af8bbd0705 0x77c66f8805137a 0xcbc3fc80250fee 0x9600b800f100e) (w 0x3c01280ed0195 0x32007c007100e 0x2dc2ae8197103e 0x1a0c23881d708f6))) (q (q (w 0x192456688990a6e 0x8c00387fb07be 0x5c007800b0d66 0x3c045880300b6) (w 0x2c4048023002e 0x2c404802301ee 0x1adc6ea40258ffe 0x1e34341804b14ae)) (q (w 0x28c2298cc31006 0xca419b80230116 0xc3fe80070ff6 0xa60128017001e) (w 0x2043e28ab5014d 0x19944e5823f1962 0x3c0128003000e 0x13345f9402d802e))))) (q (q (q (q (w 0x113c010890d083a 0x185c2b28ccf0346 0xeb46368a9711f6 0xb440186490bfa) (w 0x1c0467280291012 0x8c35980070ff6 0x5c00780030ffa 0x5042ab4021804a)) (q (w 0x1e3445a80ab09aa 0x2d92014c5ab0bb6 0x124c3c688b50096 0xcdc35e86bb04c2) (w 0x3c19480230266 0x175a016c017004a 0x1e340258723153e 0x4cc19b802d0d12))) (q (q (w 0x3c01088050652 0xb601180250b56 0x1e34746804b0051 0xfc0f440298cd6) (w 0x98455581b30bee 0xca401686630052 0x37440998803075a 0x1c3fd8021100a)) (q (w 0xcdc00187fd0046 0x1e00b8025001e 0xc00380690fed 0x5c011800f004a) (w 0x172445f8c1a800f 0x48a007c035095a 0x331c10a8017800e 0x2f6451381c90c96)))) (q (q (q (w 0x8600386ff0bfa 0x150c3248ccf1ae1 0x8e00385fd075a 0x32012c6430019) (w 0x112c06888bd118e 0x11fc021819d0a8a 0xc140cd86ff0bfa 0x31c4814029800e)) (q (w 0x107a016c595044a 0x14fc25083e100d6 0xd600383ad01ce 0x20a201bc0070e5d) (w 0x2304223403d81de 0x235c00387ff1002 0x5d403b403f8ff2 0x148c0ff809b040e))) (q (q (w 0x8423a82990fa6 0x1c18280350336 0xa43d088048043 0x2f0c4008021100e) (w 0xfc18281a70fe2 0x66c16d84eb0ffe 0x35c2010c9bd000e 0x128453b8543193a)) (q (w 0x2fea014c007075a 0x112c0688c27118e 0x17f423f80430a8a 0xfe19f84a6806b) (w 0x23c2027c8791001 0x201437f8a271872 0x14f4435859f0a72 0x1c3ff84dd009e)))))))) (q (q (q (q (q (q (q (w 0x3d46ed8800809f 0x1b7464a82e70b46 0x167c33683c11376 0x340411e8e0b0c5a) (w 0x6dc62386851326 0x2d0c4bd405b8e0e 0x26845d68063195e 0x1bfc43c88010a7a)) (q (w 0x13c403805b100a 0x1c16d87ff09ba 0x92010c021137a 0x7fc10380471546) (w 0x66c23a82990a46 0x66c01a4025800e 0x12a01ac007004a 0x1b3433187230f96))) (q (q (w 0x76438288590462 0x1a6c22b846f090e 0x155474081f50df2 0x191c5ec8f0d1cca) (w 0x16ac4dc4047800e 0x15f41e181168097 0x2f6c28f8c9f035e 0x14c08085ab190a)) (q (w 0x21b2027c4991806 0xca029c6c104c2 0xf2452440338666 0x25ac4e382e880b7) (w 0x1c0d2896880bb 0x1fc42c0824080c3 0x1fe445281a700e6 0x3b425088071102)))) (q (q (q (w 0x1c0cd86010ff6 0x1a6440880080c7 0x84404800b0ffe 0x1264688800480df) (w 0x69c40388050fe2 0x1fe44528025006a 0x1ffc400806300de 0x66c01088090016)) (q (w 0xa43fd4005800e 0x3c6bf8804804b 0x2c3ff802508ea 0x2c6bf87fe8053) (w 0x19c10040639012 0x89c34e87e9039e 0x112c33f8959093a 0x11fc02185450cc6))) (q (q (w 0x201c03188050bfa 0x2024012819b0052 0x36040754029800e 0xd440281010792) (w 0x9401487f9114a 0x202400587ff000a 0x1b12002c0070042 0x202400587ff036e)) (q (w 0x6d42328d8e804b 0x16ac36285a10a3e 0x32e400640298202 0x37a43f48eef1546) (w 0x185c47d8663089e 0x17f43248061199e 0xeb44038025100a 0x1430087fb01da))))) (q (q (q (q (w 0x9600380211002 0x201420380470ff1 0x2c3ff82db0096 0x201a01ac3f51012) (w 0x20040128035009e 0x84404800b0ffe 0xcc3ff4025800a 0x365201ac8090016)) (q (w 0x21d450c83c113c6 0x1fe40b1810102ea 0x201464e81b7006a 0x8c53b8543100e) (w 0x18043fd80ed075a 0x8e404800b0ffe 0x6dc1e4803f0071 0xfd43ff802b100a))) (q (q (w 0x1ffc080805a8057 0x2543ff40358016 0xb201fc8090016 0xb60038175126e) (w 0xd5c49c85bb0075 0x25ac1ff8ecb0a3e 0xcac029403b8202 0x6bc72d40438cd6)) (q (w 0x1e32023c2e905ca 0x1e5c023835106ae 0x15d4064404b884e 0x10c025404f89aa) (w 0x404601803b0786 0x9b43368b4a8077 0x1e5402587db0412 0x13c01d848f090a)))) (q (q (q (w 0xb43f8803b8202 0xd4402803f0ff2 0xac40387350fd2 0x1ffc00280250046) (w 0x1601088090016 0x1fc400586af0ffd 0x1c18281a68043 0x96003803c8047)) (q (w 0x14f44bd8ef3012d 0xb62c489128057 0xdc3fb40358cd6 0x6600c8800807b) (w 0x1ffc00581571012 0x2b1416a403f800e 0x1c0c01f8ce90126 0x1c3ff87f70566))) (q (q (w 0x1c0c562802a807f 0xfc29e80250fee 0x122012c0050ffe 0x143fb402b82ce) (w 0x1c49b8c4a807f 0xf6c6d2807a8087 0x55c674800d00aa 0x4640f440498406)) (q (w 0x80c0d68275126e 0xf418c8e6b0ff2 0x1c37e80930566 0xea4192833080a7) (w 0x24fc13a833306f2 0x1c01e831b0ff2 0x16e35787f080ab 0x14c07a85a100aa)))))) (q (q (q (q (q (w 0x201c02c81331012 0x7430080ed100a 0x2ffc6df4053800e 0x24fc22b8edd1942) (w 0xb3454887f9085e 0x20141e4831b126e 0x16c0038053003a 0x200402983f50a8e)) (q (w 0x94002803f0a1e 0x2dac64e804880a7 0xeb453b80430a86 0x1c15987fb0126) (w 0x3a4c1c98de48087 0x1261e48ca1079e 0x202473581ad0071 0xacc02683330092))) (q (q (w 0x218a01cc0070126 0x6b431786db0b7a 0x1fe473b807b1012 0x7440283c90072) (w 0x32f44034049800e 0xe342018b2111ea 0xfd449b85950a16 0x202202ac0070792)) (q (w 0x80c0ab89dd0b7a 0x18bc0d681b900aa 0x133436d84d509ae 0x27944c7859f08ce) (w 0xf2402480f510ee 0xacc0298043100a 0x1401e803f003a 0x162a002c007004a)))) (q (q (q (w 0x276c0278e6906aa 0x2a02012c0350e0e 0x244a01ac0070b2a 0x202201ec0070bda) (w 0xfe002800901ee 0x1ff2021c0050195 0x1c1684049800a 0x156003819e80a7)) (q (w 0x391a02cc00705a5 0x1c16b405b800e 0x18e00382d880c3 0x3ba033c007126d) (w 0x1c06f406f800e 0x1ce00382b280e3 0x69203bc0070569 0x1c452407b800e))) (q (q (w 0x206003866e80fb 0x224a043c007130d 0x1c4a0408b800e 0x2460038a72811f) (w 0x291204ac0071515 0x1c0b44097800e 0x2860038156813f 0x1e62053c0070881)) (q (w 0x1c46040a9800e 0x2b60038cae8157 0x336a057c0071179 0x1c55140b1800e) (w 0x76003801c8167 0x49a05bc0070fc9 0x1c60440b9800e 0x2fe00381288177))))) (q (q (q (q (w 0xc6a062c00717b1 0x1c01740c7800e 0x3260038a60805f 0x12ca065c00713c1) (w 0x1c16040cf800e 0x34e003812c81a3 0x66a06ac0070a89 0x1c18240d7800e)) (q (w 0x376003831881b7 0x662008c0070021 0x1c02640df800e 0x3860038300809b) (w 0x197a071c0070325 0x1c2ec40e5800e 0x3a600382f881cf 0x131a075c0070dcd))) (q (q (w 0x1c49f40ed800e 0x3c6003856e81df 0x14e2003c00700c9 0x25f401e40659b92) (w 0x22a4348868f0666 0xd2400280091012 0x11d4004880901ae 0x26a01ec049000a)) (q (w 0x1f414c81ff0e9e 0x35c310803d0ff2 0x369c29c403d88ea 0x26e00280091012) (w 0x180c3a9858509f1 0xab468385b70952 0xb8c4dd83cd0dbe 0x1c1c0db84a710d2)))) (q (q (q (w 0x26c2a087fb06b6 0x12400280091012 0x392401e803f1002 0x1f2c63c403d8092) (w 0xf601e88068137 0x2002079c0170e35 0xccc3c0403f807e 0x3ee43488a9064a)) (q (w 0x10bc2c180f31169 0x119c4898dc5064a 0xccc61a86630cee 0xd244548683016e) (w 0x289c06285fd000a 0x1f407840f38dfe 0x24c40ec40f1800a 0x10ba07ec63d1b1a))) (q (q (w 0x8542cf80171a46 0x3f4341869f113a 0x1eea00bc6ff02e6 0x1a0c21888a906b2) (w 0x1ec2b980b70776 0x244c28e820b0cc6 0x5c3f8807f0656 0x1bfc07987f901e2)) (q (w 0x1ffc38387c7144e 0x191c00780031012 0x180440285fd018a 0xfc01e8049000a) (w 0x5e04289c4801f 0x32007c00f100d 0x6dc032403d99b2 0x3e00787f680cb))))))) (q (q (q (q (q (q (w 0x289404184d30021 0x26c2c18d071272 0x1c1c45483330d1e 0x3c62488048023) (w 0x85c346897c80f7 0x19fc68089131ade 0x1ff403e86630896 0x11fc06a80ed0c32)) (q (w 0x1c1c03d85fd004e 0x1c9400786b3000a 0x1fea03fc03f01ae 0xf746fb4027804e) (w 0x1ecc042887f05d2 0x1c94013807a8107 0x9e00786b3007e 0x402f83971e41))) (q (q (w 0x16dc3db87ad0106 0x3ab41ad886b0b7e 0x1ec31080270092 0x3c03f850f0c02) (w 0x3924002846c8003 0x2440440018002 0x1fdc0008005001f 0xf2013c0370003)) (q (w 0x1fec3f482a70abe 0x44619825b0862 0x20141a788f30a5e 0x180419983350fe2) (w 0x12400e8b1f064a 0x9c0208001009a 0x4413a88f28023 0x3c0138001009a)))) (q (q (q (w 0x285c022400f800a 0xc00787ff000a 0x76a002c00f0ffe 0x37417a81070e9e) (w 0x1cc3fc836100b6 0x1c0c0028027003a 0x602187ff0002 0x1603780df00a5)) (q (w 0x1d7a007c0c701ed 0x37c031401181b6 0x2bc059801d801a 0x1ac0e38010804f) (w 0x3c5e187f08023 0x2bc00e400f8ffa 0x37c046800c803b 0xde07580db01c6))) (q (q (w 0x1d4400800f0031 0x4410a400f9002 0x25400e80e300ee 0x4606d80670046) (w 0x25406f86f51681 0x406d802300ce 0x7600088028033 0x1edc0c08ae30415)) (q (w 0x2ac223403d8f0e 0x30445a403f801e 0x2ab423385b701f6 0xd3c47988a910d2) (w 0x743838333064a 0x14ba021c04d0083 0x195417280c10556 0x1c1c19980410292))))) (q (q (q (q (w 0x10600e8c350692 0x10e02080430fed 0x12625f812100f1 0x136c5df80130c1d) (w 0xb9405e8629010a 0x1edc155876505c6 0x17e40608db90e5a 0x16dc2df88a90e0e)) (q (w 0x392009c35b10d2 0x4c402405386e2 0x12449987fb094a 0x14c1ad88a90d06) (w 0x1c9400782db0532 0x19440240498002 0x14e0078541058e 0x6bc5568a3b002d))) (q (q (w 0x7444887b70412 0x2ac3f8401786b6 0x244c2c185890ffa 0x1fea02fc00f0ce2) (w 0x1a0c00b80530026 0x22a42cf85bf0b6e 0x17c383835b10d6 0x1ffc3fc88070092)) (q (w 0x162009c01d0086 0x18143fe80178166 0xbd43f8808b00a2 0xc41ce87030126) (w 0x4c3fb80a100e6 0x7400788070ff2 0xe72009c0430ffe 0x19c46f9403180b6)))) (q (q (q (w 0x38402087f68093 0xcfc1c1404180fa 0x10c3fc829913b6 0xb2020c0410026) (w 0xb74009402d8ce2 0xc601887f880a3 0x14e2fc8db90e59 0x31fc0c38bef03d5)) (q (w 0x36e4032c78b0ea2 0x147c36d84d701fe 0x14c44889bb0a32 0x1404387889d009e) (w 0x4c01682db0b7a 0x14401887f1003a 0x4e0218041001e 0x1c03082290351))) (q (q (w 0x1e0008067027e 0x201a016c0910dea 0x15043ff40138026 0x1a343458dbe8063) (w 0x244c68087fd0ae2 0x200c332805f007e 0xfe00080130ffe 0xf7c4d280970761)) (q (w 0x106039800f0a82 0x4c3428d7d0039 0x14601f87f88087 0x132c3f080a70175) (w 0x14e257856307be 0x1ff402980cb0ff5 0x3afc34187f10156 0x36c00788051a02)))))) (q (q (q (q (q (w 0x14400e80130cca 0x385c21740438086 0x5cc4028c1d0ac6 0x1fc400780310ff2) (w 0x2d40234031807e 0x2ad40c08071192a 0xc43fd89091066 0x371473787970ec6)) (q (w 0x1fc405587fd0092 0x283c00787f71d7e 0x15a438386651ade 0x4c021801d1d7a) (w 0x206c02088108063 0x18c05f80c90196 0x3ac07087f9006e 0xa841c040378026))) (q (q (w 0x5cc1b280d100aa 0x3643f8880501a6 0x1cc00986b3001e 0x3afc01b87f900b6) (w 0x244c68085690d0a 0x4c01f801d0cca 0x150c04840318062 0x1e00386f5006a)) (q (w 0x285c018c0310ffd 0xfe16e8030806f 0x31c40c80a30049 0x4c2ea883f108e) (w 0xdc018800f0006 0x1fc2007c001007e 0x3afc012c7f9018e 0xfc01b80030ffa)))) (q (q (q (w 0x3e0188013001e 0x1a009c0250ff9 0x1e000859502e6 0x7e007801f0ffd) (w 0x291a012c00f1011 0x2a5440340318866 0x10bc404838d1486 0x16541bf8a910a1a)) (q (w 0x17e444088010a86 0x74001804500ce 0x35fc3fd800f003e 0xde3fb8447003e) (w 0x2cc006808712e9 0x1bf417a81cb007f 0x38400280931012 0x112020c00f00e6))) (q (q (w 0x17fc00f80410006 0x3c00080370c42 0xde37e803e8007 0xbd446880e30101) (w 0x1cc00280370396 0x32002c6fd01c2 0x239c3da857b166e 0x12bc03381d11522)) (q (w 0x20042a188050fe2 0xcd400480031102 0xde012801f0fee 0x5743f48c15100d) (w 0x35ac5c48aa712da 0x16d41998b8d116a 0x1b74155859f0b76 0xd1c3ee8c9f10fe))))) (q (q (q (q (w 0x165440184eb0202 0xfe00080090fe2 0x7c3fd88811002 0xcd43fb8037004a) (w 0x217c0208008806f 0x145c000800f0bfe 0xdc00180e100e6 0x2e0c04e8ad68007)) (q (w 0x1fe201bc6651e36 0x3a41b140418006 0x48401380e500d6 0x9e14c80db0ff6) (w 0x4600885470031 0x11401280270081 0x345a021c00f100e 0x8c080817d0b56))) (q (q (w 0x200c3fb86650042 0x1a5c04f40478002 0x8c03386f502fa 0x7a011c0db012a) (w 0x1140128041008e 0x82021c00f0086 0x2c02085470032 0x10c1fa85d5004a)) (q (w 0x95200cc00f008a 0x178c21780ad0af6 0x4840b185c90b86 0x20f441b85430112) (w 0x6440380270006 0xe0078045004a 0x865cf85bb10ed 0x941c2801110a5)))) (q (q (q (w 0x28f4010401181b6 0x1fa44028101009e 0x3c40187f70fe2 0x2004471888f0002) (w 0x9406d800b0ffe 0xc0208011100e 0x6402280250016 0xcec0674003801e)) (q (w 0xe1401188508023 0x8600080db004a 0x42011c0191001 0x17e401b87670b12) (w 0x1a945354027809e 0x15a45d685e312da 0x346404c40438df2 0x73c1f180cd00ae))) (q (q (w 0xbc056857b001a 0x9c40284af0086 0x25b2006c7fb0a86 0x43400640278e12) (w 0x2c3fd87f102c6 0x36c471801f003a 0x10401080230fee 0x940018019008a)) (q (w 0x16ec755400d801e 0x15d4080832b116a 0x28f410d82670022 0x1fc447187e913fe) (w 0x7433287f71002 0x10401080db003e 0x640228025001a 0x9a001c00f0006))))))))) (q (q (q (q (q (q (w 0x39c468400d8aea 0x38403981cd1912 0x442ff80048023 0x401280450006) (w 0x13ac0044003801e 0x112001c0250006 0xf040974005801e 0x1b1428f8d0f035a)) (q (w 0xc00f81010b56 0x200401288070ff6 0x2f7c2628e248023 0x66192816b16a2) (w 0x2f7c2628d3d1571 0x4600887f68043 0x662d580190041 0x6b412e834b0489))) (q (q (w 0x3e436d82fd00ca 0x147c28c80f501fe 0x366c22f845d08b2 0x16ac1928bdf0032) (w 0xccc001807305b6 0x2e404987f901de 0xb6c400801f1006 0x401280110dfa)) (q (w 0xc2437a80588023 0x150c67d8067006a 0xcfc22840198006 0x6dc6ac82e90d06) (w 0x1fe442a88050202 0x1fdc00c87f1066a 0x6600180c30ffe 0x39ac1d38b6f0215)))) (q (q (q (w 0x170c0d683c1085e 0x17ac2fc89ab0c56 0x2eb44028683015a 0x24c611813108a2) (w 0x150c25f801900e6 0x1fec40188070186 0x140008011004a 0xc000802c8023)) (q (w 0xc01588008033 0xe643a640218022 0xf0c36b86db007a 0x147c28d8ceb06a2) (w 0x16ac0d785a1193e 0xc0d886c50202 0x2c40087ff0047 0x4400088030fee))) (q (q (w 0x4940094027804a 0x20043ff85ab00da 0x8401380250016 0x5e05880168043) (w 0x1fdc2ea8335007d 0x840088025003e 0x3d426b86f0804f 0xe41cc8dcb14aa)) (q (w 0xccc2fc83c913a6 0x3c001801f1006 0x23d40f6402b8002 0x854488825b0512) (w 0x167c6d181ad03a6 0x1d0421786eb0e2a 0x1cc34d87ef0a9e 0xaa016c0031846))))) (q (q (q (q (w 0x7c0168805064a 0xfd401380250126 0x172013c0210022 0x306c3a086eb067e) (w 0x327c2cf869b0df2 0x20142f2833f0202 0x1fe400f80031b22 0x401288030fee)) (q (w 0x1fe402d80168057 0x1ff4012802b00e6 0x201c0108011004e 0x9d461e80148023) (w 0x2004034800f0006 0xc200ac0110fee 0x2b5c5a68eaf0036 0x7c5c186651e36))) (q (q (w 0x400882751006 0x90c34c401b8006 0xc9435e80218eea 0x7419983790cca) (w 0x4413a88010036 0xc0078015009a 0x16544bf8ade802b 0x200c101866500ce)) (q (w 0xdcc00887fb0a86 0x1fda00ac001002a 0x3c001801f0066 0x19940108e9c8037) (w 0xccc19280a51006 0x5400882750036 0x140008003001e 0x9d45a6801c800b)))) (q (q (q (w 0xc00280110932 0x165400c40159002 0xcd43f487f102e2 0x4400183f5026a) (w 0x3c0228015000a 0x3abc01b8028800b 0x2c3ff86651002 0x1fdc4018011004a)) (q (w 0x2a200ac0010006 0x25b413682610e16 0x54249857d169a 0x1440180111002) (w 0x1ffc60680010006 0x5640080250016 0x1fe2009c0050025 0x1604525817d011e))) (q (q (w 0x200433280150026 0x400288030022 0x20040118802802b 0x54012800b0ffe) (w 0x1b541c840198002 0x1604195896d19e2 0x98400c87f70026 0x3abc00a8499169a)) (q (w 0x2c3ff86651002 0xc4018011004a 0x1c3fc40138002 0x12a00ac003000f) (w 0x1dd436084970676 0x4040068a190fd2 0x1fc43fc816302ea 0x199435987fb002a)))))) (q (q (w 0x2c3ff8013008a 0x144018011004a 0x3600780010006 0xc00280070fe1) (w 0x1140068d910076 0x9400587ff0026 0x3c00188030022 0x28400b40018002)) (q (w 0x1fdc03980250ff2 0x3c0228001000a 0x24012400189d6 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h28 h30 h44 h52 h59 h60 h62 h64 h76 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3931 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R (R Z1841 u52 52) u164 164),Z2541⟩,⟨Z285,Z1213,Z2011,(R (R Z2804 u117 117) u126 126)⟩,⟨(R u15 Z531 15),Z1422,Z2152,(R u121 Z3040 121)⟩,⟨Z896,(R Z1653 u94 94),(R u62 Z2345 62),Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4024,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),Z1869,Z2594⟩,⟨(R Z376 u136 136),Z1231,Z2033,Z2840⟩,⟨(R (R Z668 u69 69) u79 79),(R u30 Z1501 30),(R (R Z2196 u59 59) u171 171),(R u62 (R u30 Z3178 30) 62)⟩,⟨Z927,(R Z1734 u33 33),Z2383,Z3613⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4072,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1143 21),(R Z1931 u166 166),Z2644⟩,⟨(R u65 Z434 65),Z1288,Z2055,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u15 Z725 15),(R u15 Z1556 15),Z2254,(R Z3261 u128 128)⟩,⟨(R Z959 u17 17),Z1765,Z2409,Z3694⟩⟩,⟨⟨⟨Z160,Z4164,Z160,Z160⟩,Z1189,(R u37 Z1969 37),(R Z2699 u124 124)⟩,⟨(R Z481 u12 12),Z1358,(R u121 Z2100 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u15 Z781 15),Z1580,(R u101 Z2317 101),Z3412⟩,⟨Z990,Z1800,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3939 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1044 21),Z1845,Z2560⟩,⟨Z292,Z1218,Z2019,Z2813⟩,⟨(R (R Z559 u76 76) u79 79),(R (R Z1445 u76 76) u124 124),(R Z2167 u122 122),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z901,(R Z1657 u128 128),(R u62 Z2349 62),Z3522⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4054,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R u101 Z1889 101),Z2613⟩,⟨Z401,(R u57 Z1245 57),Z2043,Z2851⟩,⟨(R u30 Z677 30),(R u62 (R u30 Z1507 30) 62),Z2205,Z3231⟩,⟨(R Z932 u81 81),Z1750,Z2388,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),(R u101 Z1936 101),Z2676⟩,⟨(R u65 Z443 65),(R u30 Z1305 30),Z2062,(R Z2906 u128 128)⟩,⟨(R u15 Z731 15),Z1560,(R (R Z2275 u76 76) u124 124),Z3318⟩,⟨Z969,Z1773,Z2416,Z3756⟩⟩,⟨⟨Z174,Z1193,(R u37 Z1973 37),Z2766⟩,⟨Z502,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2112 u97 97),(R u121 Z2938 121)⟩,⟨Z792,Z1588,Z2329,Z3420⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1810,Z2474,(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3949,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1062 85),Z1853,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨(R u15 Z308 15),Z1222,Z2024,Z2824⟩,⟨Z618,(R u30 (R u21 Z1456 21) 30),Z2181,(R u57 Z3124 57)⟩,⟨(R Z908 u17 17),Z1724,Z2362,Z3546⟩⟩,⟨⟨⟨Z87,Z4058,Z87,Z87⟩,Z1129,Z1905,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨Z405,(R Z1256 u17 17),Z2047,(R Z2858 u117 117)⟩,⟨(R u30 Z688 30),(R u30 Z1514 30),Z2217,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z942,Z1754,(R u15 Z2392 15),Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4133,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R u101 Z1940 101),Z2683⟩,⟨Z455,(R (R Z1336 u94 94) u122 122),(R u57 Z2070 57),(R Z2910 u128 128)⟩,⟨(R u15 Z742 15),(R u15 Z1565 15),(R u37 Z2287 37),Z3325⟩,⟨Z979,Z1785,(R Z2433 u79 79),Z3773⟩⟩,⟨⟨Z183,Z1197,(R u101 Z1987 101),(R u62 Z2770 62)⟩,⟨(R Z506 u76 76),Z1384,Z2126,(R u121 Z2942 121)⟩,⟨Z818,(R Z1605 u79 79),(R u62 Z2335 62),Z3489⟩,⟨Z1017,(R Z1815 u97 97),(R Z2485 u128 128),(R (R Z3918 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3953,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1077 21),Z1865,(R Z2589 u122 122)⟩,⟨(R (R Z350 u69 69) u79 79),Z1226,Z2028,(R Z2832 u53 53)⟩,⟨Z650,(R u85 Z1488 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3155 u117 117) u126 126)⟩,⟨Z923,Z1728,Z2373,Z3598⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4068,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1133 21),(R u37 Z1910 37),Z2639⟩,⟨(R u1 Z415 1),(R u121 Z1274 121),Z2051,Z2875⟩,⟨(R Z720 u94 94),(R u62 (R u30 Z1519 30) 62),Z2221,Z3257⟩,⟨Z946,Z1758,Z2399,Z3668⟩⟩,⟨⟨⟨Z141,Z4144,Z141,Z141⟩,Z1180,(R u37 Z1959 37),Z2692⟩,⟨Z477,(R (R Z1340 u94 94) u122 122),(R u57 Z2083 57),(R u57 Z2925 57)⟩,⟨(R (R u15 Z746 15) u143 143),Z1571,(R u101 Z2304 101),Z3352⟩,⟨(R Z983 u81 81),Z1796,(R (R Z2457 u44 44) u176 176),Z3817⟩⟩,⟨⟨(R Z191 u76 76),Z1202,(R u101 Z1997 101),Z2792⟩,⟨(R u15 Z525 15),Z1391,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3036 121)⟩,⟨(R (R Z825 u76 76) u79 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u62 Z2341 62),Z3496⟩,⟨Z1029,Z1822,(R u57 Z2490 57),(R (R Z3925 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3932 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1039,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2547⟩,⟨Z287,Z1215,Z2016,Z2806⟩,⟨Z532,Z1425,Z2161,(R u121 Z3041 121)⟩,⟨Z897,(R (R Z1654 u94 94) u128 128),(R u62 Z2346 62),Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4033,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 (R u21 Z1085 21) 30),Z1870,Z2606⟩,⟨(R Z377 u136 136),Z1235,Z2034,Z2841⟩,⟨(R (R Z670 u69 69) u79 79),(R u30 Z1503 30),Z2198,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z928,(R Z1735 u33 33),Z2385,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4110,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1144 21),(R u101 Z1932 101),Z2645⟩,⟨(R u65 Z437 65),(R u30 Z1293 30),Z2056,Z2886⟩,⟨(R u15 Z727 15),Z1557,Z2260,(R Z3262 u128 128)⟩,⟨(R Z962 u17 17),Z1770,Z2411,Z3696⟩⟩,⟨⟨(R Z162 u12 12),Z1190,(R u37 Z1970 37),Z2753⟩,⟨Z491,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2102 121),(R u121 Z2935 121)⟩,⟨(R u15 Z785 15),Z1583,(R u101 Z2320 101),Z3415⟩,⟨Z992,Z1801,Z2465,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3943,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1050 21),Z1846,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨Z293,Z1219,Z2020,Z2814⟩,⟨(R (R Z560 u76 76) u79 79),(R u30 (R u21 Z1449 21) 30),(R Z2168 u122 122),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z903,(R (R Z1658 u94 94) u128 128),Z2351,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),(R u101 Z1891 101),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨Z402,(R u57 Z1248 57),Z2044,(R Z2853 u117 117)⟩,⟨Z678,(R u62 (R u30 Z1510 30) 62),Z2207,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z934 u81 81),Z1751,(R u15 Z2389 15),Z3644⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1158 85),(R u101 Z1937 101),Z2677⟩,⟨(R u65 Z447 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2063,(R Z2907 u128 128)⟩,⟨(R u15 Z733 15),(R u15 Z1561 15),Z2276,Z3319⟩,⟨Z970,Z1774,Z2420,Z3765⟩⟩,⟨⟨Z177,Z1194,(R u37 Z1974 37),(R u62 Z2767 62)⟩,⟨Z503,Z1372,Z2117,(R u121 Z2939 121)⟩,⟨Z797,Z1592,Z2330,Z3445⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1811,(R Z2482 u128 128),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3950,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),Z1854,Z2580⟩,⟨(R u15 Z317 15),Z1223,Z2025,(R Z2827 u53 53)⟩,⟨(R u15 Z621 15),(R u21 Z1458 21),Z2183,(R u121 Z3143 121)⟩,⟨Z920,Z1725,Z2366,Z3557⟩⟩,⟨⟨⟨Z88,Z4061,Z88,Z88⟩,(R u21 Z1130 21),(R u37 Z1906 37),Z2626⟩,⟨Z406,(R u121 Z1265 121),Z2048,Z2859⟩,⟨Z689,(R u62 (R u30 Z1515 30) 62),Z2218,Z3251⟩,⟨Z943,Z1755,Z2394,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4137,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R u101 Z1941 101),Z2685⟩,⟨Z459,(R (R Z1337 u94 94) u122 122),(R u57 Z2074 57),(R Z2911 u128 128)⟩,⟨(R u15 Z743 15),Z1566,(R u37 Z2290 37),Z3327⟩,⟨Z980,(R Z1787 u33 33),(R Z2434 u79 79),Z3774⟩⟩,⟨⟨Z186,Z1199,(R u101 Z1988 101),(R u62 Z2771 62)⟩,⟨(R Z507 u76 76),Z1388,Z2135,(R u121 Z2943 121)⟩,⟨Z819,Z1606,Z2336,Z3491⟩,⟨Z1020,(R Z1817 u97 97),(R Z2486 u128 128),(R (R Z3922 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3954,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u30 (R u21 Z1078 21) 30),Z1866,(R Z2591 u122 122)⟩,⟨(R (R Z352 u69 69) u79 79),Z1227,Z2029,Z2837⟩,⟨Z651,(R u85 Z1490 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u62 Z3166 62)⟩,⟨Z924,Z1729,(R Z2379 u126 126),Z3599⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4069,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1140 21),(R u37 Z1911 37),Z2641⟩,⟨(R u1 Z420 1),(R u121 Z1277 121),Z2052,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z721 u94 94),(R u62 (R u30 Z1520 30) 62),Z2222,(R Z3258 u128 128)⟩,⟨Z954,(R Z1760 u97 97),(R u15 Z2400 15),Z3670⟩⟩,⟨⟨⟨Z147,Z4147,Z147,Z147⟩,Z1182,(R u37 Z1960 37),(R Z2694 u124 124)⟩,⟨Z478,Z1341,(R Z2086 u33 33),(R u57 Z2926 57)⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1572 15),(R u101 Z2310 101),Z3353⟩,⟨(R Z985 u81 81),Z1797,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3820⟩⟩,⟨⟨Z262,Z1203,(R u101 Z1998 101),Z2795⟩,⟨Z528,Z1392,(R (R Z2142 u58 58) u170 170),(R u121 Z3037 121)⟩,⟨(R (R Z826 u76 76) u79 79),Z1638,Z2342,Z3500⟩,⟨Z1035,Z1825,(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3928 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3933 u12 12) u76 76),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1040,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2548⟩,⟨Z288,Z1216,Z2017,Z2811⟩,⟨Z554,Z1431,(R Z2164 u122 122),Z3105⟩,⟨Z898,(R (R Z1655 u94 94) u128 128),Z2347,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4050,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),(R u37 Z1873 37),Z2607⟩,⟨Z395,(R u57 Z1239 57),Z2035,Z2849⟩,⟨Z671,(R u62 (R u30 Z1504 30) 62),Z2201,Z3211⟩,⟨Z929,(R Z1737 u33 33),(R u15 Z2386 15),Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4114,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1154 u151 151),(R u101 Z1933 101),Z2646⟩,⟨(R u65 Z440 65),(R u30 Z1294 30),Z2057,Z2888⟩,⟨(R u15 Z729 15),Z1558,(R (R Z2273 u76 76) u124 124),Z3263⟩,⟨Z967,Z1771,Z2413,Z3701⟩⟩,⟨⟨(R Z163 u12 12),Z1191,(R u37 Z1971 37),(R u62 Z2764 62)⟩,⟨Z492,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨(R u15 Z786 15),Z1584,(R u101 Z2322 101),Z3417⟩,⟨Z995,Z1808,Z2468,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3945,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1847,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨(R Z298 u69 69),Z1220,Z2022,Z2815⟩,⟨(R (R Z561 u76 76) u79 79),(R u30 (R u21 Z1452 21) 30),(R Z2169 u122 122),(R u57 Z3117 57)⟩,⟨(R Z904 u17 17),Z1712,Z2356,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),(R u101 Z1895 101),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨Z403,(R u57 Z1251 57),Z2045,(R Z2855 u117 117)⟩,⟨(R u30 Z683 30),(R u30 Z1511 30),Z2214,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z936,Z1752,Z2390,Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),(R u101 Z1938 101),Z2679⟩,⟨(R u65 Z449 65),Z1317,Z2064,Z2908⟩,⟨(R u15 Z734 15),Z1562,(R u37 Z2278 37),Z3321⟩,⟨Z971,Z1775,Z2425,Z3767⟩⟩,⟨⟨Z179,Z1195,(R Z1983 u167 167),(R u62 Z2768 62)⟩,⟨Z504,Z1373,Z2122,(R u121 Z2940 121)⟩,⟨(R Z803 u12 12),Z1597,(R u62 Z2332 62),Z3471⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1813 u97 97),Z2483,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3951,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1859,Z2583⟩,⟨Z336,Z1224,Z2026,(R Z2829 u53 53)⟩,⟨(R u15 Z622 15),(R u21 Z1462 21),Z2185,(R u121 Z3144 121)⟩,⟨Z921,Z1726,Z2368,Z3560⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4064,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1131 21),(R u37 Z1907 37),Z2627⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),Z2049,Z2862⟩,⟨(R Z718 u94 94),(R u62 (R u30 Z1516 30) 62),Z2219,Z3252⟩,⟨Z944,Z1756,(R u15 Z2395 15),Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4140,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1170 85),Z1957,Z2686⟩,⟨Z466,(R Z1338 u122 122),(R u57 Z2076 57),(R u57 Z2923 57)⟩,⟨(R u15 Z744 15),(R u15 Z1569 15),(R u37 Z2296 37),Z3328⟩,⟨Z981,(R Z1788 u33 33),Z2435,Z3810⟩⟩,⟨⟨(R Z188 u76 76),Z1200,(R u101 Z1995 101),(R Z2776 u53 53)⟩,⟨Z512,Z1389,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2944 121)⟩,⟨Z823,(R u30 Z1608 30),(R u62 Z2339 62),Z3493⟩,⟨Z1021,Z1818,(R Z2487 u128 128),(R (R Z3923 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4018,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),Z1867,(R Z2592 u122 122)⟩,⟨Z359,Z1228,Z2030,Z2838⟩,⟨Z654,(R u85 Z1493 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u62 (R u30 Z3167 30) 62)⟩,⟨Z925,Z1730,(R Z2380 u126 126),Z3604⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4070,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1141 21),(R u37 Z1912 37),Z2642⟩,⟨(R u1 Z421 1),(R u121 Z1280 121),Z2053,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z722 u94 94),(R u30 Z1521 30),Z2250,(R Z3259 u128 128)⟩,⟨Z956,(R Z1761 u97 97),(R u15 Z2401 15),Z3689⟩⟩,⟨⟨⟨Z151,Z4150,Z151,Z151⟩,Z1187,(R u37 Z1961 37),(R Z2697 u124 124)⟩,⟨Z479,Z1352,(R u121 Z2093 121),(R u57 Z2927 57)⟩,⟨Z777,(R u15 Z1573 15),(R u101 Z2311 101),Z3359⟩,⟨(R Z988 u81 81),Z1798,(R (R Z2459 u64 64) u176 176),Z3823⟩⟩,⟨⟨(R Z272 u5 5),Z1205,(R u101 Z2000 101),Z2798⟩,⟨(R u15 Z529 15),Z1393,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3038 121)⟩,⟨Z883,Z1640,(R u62 Z2343 62),Z3501⟩,⟨Z1036,Z1831,(R u121 Z2516 121),(R (R Z3929 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3936 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1041,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2551⟩,⟨Z291,Z1217,Z2018,Z2812⟩,⟨Z558,(R (R Z1444 u76 76) u124 124),(R Z2166 u122 122),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z899,(R (R Z1656 u94 94) u128 128),(R u62 Z2348 62),Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4053,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2610⟩,⟨Z400,(R u57 Z1242 57),Z2042,Z2850⟩,⟨(R u30 Z674 30),(R u30 Z1506 30),Z2203,Z3227⟩,⟨(R Z930 u81 81),Z1749,Z2387,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R u101 Z1934 101),Z2674⟩,⟨(R u65 Z441 65),Z1296,Z2060,Z2891⟩,⟨(R u15 Z730 15),(R u15 Z1559 15),(R (R Z2274 u76 76) u124 124),Z3317⟩,⟨Z968,Z1772,Z2414,Z3742⟩⟩,⟨⟨Z173,Z1192,(R u37 Z1972 37),Z2765⟩,⟨Z495,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨(R u15 Z787 15),Z1586,Z2325,Z3418⟩,⟨Z1001,Z1809,Z2472,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3946,Z35,Z35⟩,(R u85 Z1060 85),Z1849,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨(R u15 Z305 15),Z1221,Z2023,Z2823⟩,⟨(R (R Z563 u76 76) u79 79),(R u30 (R u21 Z1455 21) 30),Z2170,(R u57 Z3118 57)⟩,⟨(R Z906 u17 17),Z1723,Z2359,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4057,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1128 u94 94),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨Z404,(R u57 Z1254 57),Z2046,(R Z2856 u117 117)⟩,⟨Z684,(R u62 (R u30 Z1513 30) 62),Z2215,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z941,Z1753,(R u15 Z2391 15),Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),(R u101 Z1939 101),Z2680⟩,⟨(R u65 Z450 65),Z1328,(R u57 Z2067 57),(R Z2909 u128 128)⟩,⟨(R u15 Z736 15),(R u15 Z1563 15),(R u37 Z2284 37),Z3322⟩,⟨Z972,Z1782,(R Z2431 u79 79),Z3769⟩⟩,⟨⟨Z180,Z1196,(R u101 Z1985 101),Z2769⟩,⟨Z505,Z1375,Z2124,(R u121 Z2941 121)⟩,⟨Z817,(R Z1600 u79 79),Z2333,Z3488⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1814 u97 97),(R Z2484 u128 128),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3952,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,Z1861,(R Z2588 u122 122)⟩,⟨(R (R Z347 u69 69) u79 79),Z1225,Z2027,(R Z2830 u53 53)⟩,⟨(R Z643 u5 5),(R u85 Z1487 85),Z2188,(R u121 Z3150 121)⟩,⟨Z922,Z1727,Z2370,Z3561⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4067,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1132 21),(R u37 Z1908 37),Z2630⟩,⟨(R u1 Z414 1),(R u121 Z1271 121),Z2050,Z2869⟩,⟨Z719,(R u62 (R u30 Z1518 30) 62),Z2220,Z3253⟩,⟨Z945,Z1757,(R u15 Z2398 15),Z3665⟩⟩,⟨⟨⟨Z139,Z4141,Z139,Z139⟩,(R u85 Z1171 85),Z1958,Z2689⟩,⟨Z469,(R (R Z1339 u94 94) u122 122),(R u57 Z2080 57),(R u57 Z2924 57)⟩,⟨(R (R u15 Z745 15) u143 143),(R u15 Z1570 15),(R Z2299 u173 173),Z3351⟩,⟨Z982,(R Z1791 u33 33),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3816⟩⟩,⟨⟨(R Z189 u76 76),Z1201,(R u101 Z1996 101),Z2791⟩,⟨(R u15 Z524 15),Z1390,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R Z824 u76 76) u79 79),(R u30 Z1620 30),Z2340,Z3495⟩,⟨Z1023,Z1819,Z2488,(R (R Z3924 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4023,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u30 (R u21 Z1081 21) 30),Z1868,(R Z2593 u122 122)⟩,⟨Z370,Z1230,Z2031,Z2839⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1496 u94 94),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u62 (R u30 Z3168 30) 62)⟩,⟨Z926,Z1732,Z2382,Z3610⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4071,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),(R u37 Z1913 37),Z2643⟩,⟨(R Z429 u137 137),(R Z1282 u81 81),Z2054,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R Z723 u94 94),Z1553,Z2251,(R Z3260 u128 128)⟩,⟨(R Z957 u17 17),(R Z1763 u97 97),(R u15 Z2402 15),Z3690⟩⟩,⟨⟨⟨Z157,Z4153,Z157,Z157⟩,Z1188,(R u37 Z1962 37),(R Z2698 u124 124)⟩,⟨(R Z480 u12 12),Z1353,(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨(R u15 Z780 15),Z1575,(R u101 Z2316 101),Z3375⟩,⟨Z989,Z1799,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3824⟩⟩,⟨⟨Z284,Z1206,Z2009,(R (R Z2803 u117 117) u126 126)⟩,⟨(R u15 Z530 15),Z1421,Z2147,(R u121 Z3039 121)⟩,⟨Z894,Z1649,Z2344,Z3505⟩,⟨Z1037,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3930 u12 12) u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
