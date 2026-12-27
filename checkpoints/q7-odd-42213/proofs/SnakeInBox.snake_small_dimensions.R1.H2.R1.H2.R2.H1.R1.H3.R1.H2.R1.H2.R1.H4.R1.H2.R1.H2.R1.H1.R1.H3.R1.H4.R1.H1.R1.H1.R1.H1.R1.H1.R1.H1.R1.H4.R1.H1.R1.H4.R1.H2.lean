import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001475) (lf 57349) (lf 57349)) (lf 57727649128457) (lf 13893165199) (lf 141303956119745)) (node (lf 84122371432581) (lf 106114751783081) (lf 119311307448473) (lf 3227973)) (node (lf 117110136316053) (lf 8523358271) (lf 13134568226422340206660) (lf 3391869)) (node (lf 6509830173) (lf 118211393167559) (lf 16040911055) (lf 12885426211))) (node (node (node (lf 4630814725) (lf 126457259802696) (lf 4630814725) (lf 4630814725)) (lf 1044931881915941000) (lf 123709085556937) (lf 3383707)) (node (lf 95117487743109) (lf 7084346957107568115856) (lf 794709) (lf 3277139)) (node (lf 118207768879239) (lf 1441187619047604256) (lf 130857454854342) (lf 98965710602256)) (node (lf 106113677893785) (lf 12101532526851584983048) (lf 1153052362330144944) (lf 1925283))) (node (node (node (lf 4764852231) (lf 14362173526) (lf 4764852231) (lf 4764852231)) (lf 7315234853) (lf 14564368581) (lf 3227943)) (node (lf 7674638256168252850312) (lf 12752044182) (lf 8523620447) (lf 3440993)) (node (lf 720660063086346376) (lf 1630403) (lf 128108608430249) (lf 10201096216)) (node (lf 1351843) (lf 1925325) (lf 1876149) (lf 15771959336))) (node (node (node (lf 40133852209159) (lf 15772467302) (lf 40133852209159) (lf 40133852209159)) (lf 11879702695) (lf 118761685827734) (lf 3391797)) (node (lf 46732801155093) (lf 4094074925) (lf 1144037465621479630) (lf 3178861)) (node (lf 1286173) (lf 117111747289221) (lf 1941613) (lf 10469531676)) (node (lf 99517413499013) (lf 1695823) (lf 14093884496544365527102) (lf 12885450816)))) (node (node (node (node (lf 1335429) (lf 15301640259) (lf 1335429) (lf 1335429)) (lf 10920940892388331929608) (lf 53331750412361) (lf 3195139)) (node (lf 110511187370117) (lf 12953460911) (lf 136904298930329) (lf 3408201)) (node (lf 7822230220957683957892) (lf 140200686117051) (lf 13134568226422339960868) (lf 3539325)) (node (lf 4362346513) (lf 127007083520135) (lf 16040714415) (lf 13423108168))) (node (node (node (lf 11074084997) (lf 139651399532616) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 14027432081) (lf 3178773)) (node (lf 112710479093893) (lf 29140480991253) (lf 696397) (lf 3490133)) (node (lf 963853893275631750) (lf 869299194305052832) (lf 130857387475110) (lf 116557896908816)) (node (lf 123708011454621) (lf 119310502125705) (lf 1153051262549885104) (lf 17046986878))) (node (node (node (lf 9597689991) (lf 125359358771296) (lf 9597689991) (lf 9597689991)) (lf 15906250925) (lf 1540282755446358086) (lf 3408169)) (node (lf 10134659219) (lf 12685107355) (lf 69825364418639) (lf 3375461)) (node (lf 972865490711134344) (lf 55531042054213) (lf 128108474212521) (lf 117657945423896)) (node (lf 55528357437477) (lf 1925339) (lf 1040507) (lf 12080144436))) (node (node (node (lf 40133852209157) (lf 2031851) (lf 40133852209157) (lf 40133852209157)) (lf 11745419407) (lf 136903762043093) (lf 3522869)) (node (lf 83417800140907063963435012) (lf 103916399665309) (lf 123710025179297) (lf 3244399)) (node (lf 720662262378037388) (lf 8412670170696942895236) (lf 15906676941) (lf 117658213859356)) (node (lf 56628003282983) (lf 5436465167) (lf 140754603065534) (lf 117660629778496)))) (node (node (node (node (lf 1597575) (lf 1925315) (lf 1597575) (lf 1597575)) (lf 97318121824393) (lf 53331750363153) (lf 3293443)) (node (lf 110512261177481) (lf 11879686313) (lf 9150593986187843141784) (lf 3162443)) (node (lf 1677910023) (lf 17114325179) (lf 13208364209916567371814) (lf 3441023)) (node (lf 35736342732825) (lf 8486430125394151096454) (lf 17248936173) (lf 14362632278))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 15101206673) (lf 3473689)) (node (lf 5301985295) (lf 11363464594523139899412) (lf 1826911) (lf 3424599)) (node (lf 1261025489527685140) (lf 1153027620231053472) (lf 57731273269289) (lf 16644177936)) (node (lf 123708011454609) (lf 7969930299079227113608) (lf 811091) (lf 13087604776))) (node (node (node (lf 11208351879) (lf 16644833376) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 12617996332616565440534) (lf 3522857)) (node (lf 29138736029715) (lf 35738222026805) (lf 123710025195735) (lf 3506533)) (node (lf 6107144219) (lf 55531042021381) (lf 136904835670185) (lf 10201423896)) (node (lf 55528894341157) (lf 630853) (lf 8255283261) (lf 117659824472116))) (node (node (lf 40134926016521) (lf 16040452239) (lf 123709622509721) (lf 3375425)) (node (lf 117108257235091) (lf 103915996946589) (lf 1013431976446263456) (lf 3482023)) (node (lf 10551960966120767406094) (lf 56630151028807) (lf 1957999) (lf 10469859356)) (node (lf 11745435815) (lf 7449731087) (lf 17249067257) (lf 12885778496)))) (node (node (node (node (lf 1089541) (lf 116561655005256) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 123709085573321) (lf 3449251)) (node (lf 7379454317793297612932) (lf 106114751733905) (lf 14899962010) (lf 3293515)) (node (lf 5838659591) (lf 11806208975238779502624) (lf 13208364209366475784230) (lf 83572547584016)) (node (lf 53328528744465) (lf 57729796874311) (lf 17248936145) (lf 15302156388))) (node (node (node (lf 1105927) (lf 139652204838996) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 102157552558725185994768402) (lf 3359007)) (node (lf 6493974569610265067656) (lf 12752044182) (lf 69825498701911) (lf 3178845)) (node (lf 119307280507029) (lf 581699) (lf 15638257865) (lf 10939990040)) (node (lf 303139) (lf 8560262142083443753096) (lf 2040037) (lf 123156577386536))) (node (node (node (lf 13356032135) (lf 15772450916) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 122609976533143) (lf 3326251)) (node (lf 29139004497941) (lf 35738221977629) (lf 140202833862863) (lf 3424615)) (node (lf 120409073885339) (lf 125907840344261) (lf 876643) (lf 10940022812)) (node (lf 95119098552453) (lf 15906513101) (lf 1720444884832075870) (lf 12080472116))) (node (node (lf 110510650499207) (lf 35737416605737) (lf 123709622493385) (lf 3506497)) (node (lf 99516339658901) (lf 4362592315) (lf 1153045214162190496) (lf 3449251)) (node (lf 1318945) (lf 56630687948871) (lf 69826438094895) (lf 11274616867)) (node (lf 15503515783) (lf 16040730831) (lf 17249067201) (lf 13422362691))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362894422) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920688686960707141640) (lf 14966972559) (lf 17248821441)) (node (lf 92918464454789) (lf 97318524493969) (lf 136903762026649) (lf 3342661)) (node (lf 99516339626117) (lf 8523341883) (lf 13134568226422340206628) (lf 3416479)) (node (lf 2214797329) (lf 127007486189767) (lf 16040911023) (lf 12886237248))) (node (node (node (lf 78582687194285503361908741) (lf 13422649416) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10994736881380318609442) (lf 14027432137) (lf 3178761)) (node (lf 95118293082253) (lf 3959857203) (lf 6510256157) (lf 3375445)) (node (lf 14429659287) (lf 1441187618913386528) (lf 130857454854310) (lf 105562780467216)) (node (lf 123705863938201) (lf 12101532530700077023240) (lf 1071986469257216176) (lf 2031651))) (node (node (node (lf 2617434119) (lf 15772336214) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 14564368533) (lf 3309863)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 69825364451415) (lf 3490145)) (node (lf 7969714099905612644488) (lf 1613893) (lf 16712016101) (lf 13087473688)) (node (lf 1368227) (lf 1695939) (lf 1745077) (lf 16644374568))) (node (node (node (lf 40134925950983) (lf 16644882534) (lf 40134925950983) (lf 40134925950983)) (lf 12819243183) (lf 122060220711062) (lf 3424565)) (node (lf 29139004465157) (lf 4094074909) (lf 1144036915530088654) (lf 3244397)) (node (lf 1946378261) (lf 8412670172896167502018) (lf 7315693645) (lf 13087506460)) (node (lf 8412490009117514285188) (lf 5436465223) (lf 141304358756543) (lf 13087801408)))) (node (node (node (node (lf 1597573) (lf 15302418532) (lf 1597573) (lf 1597573)) (lf 10920940892388331913224) (lf 44535523123217) (lf 3227907)) (node (lf 110512261111941) (lf 11879702673) (lf 136903761928345) (lf 3424585)) (node (lf 1237015) (lf 12953575599) (lf 1062977070777794724) (lf 3359103)) (node (lf 6509830161) (lf 127008023109831) (lf 140203773452495) (lf 14227767331))) (node (node (node (lf 13221568645) (lf 117661971955796) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 15101206729) (lf 3375385)) (node (lf 112711552966797) (lf 1387141674136125476) (lf 696349) (lf 3539285)) (node (lf 1253401) (lf 1153027620231151792) (lf 1908841) (lf 117657408552976)) (node (lf 106113677861009) (lf 114912455598217) (lf 1007715) (lf 98967321215016))) (node (node (node (lf 10134560903) (lf 126458870415456) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 1540282755446358038) (lf 3424553)) (node (lf 10403111059) (lf 12819325083) (lf 6376054863) (lf 3391845)) (node (lf 972865490711117960) (lf 46734143692805) (lf 16712016073) (lf 123155503644696)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 8523833435) (lf 13087703092))) (node (node (node (lf 40134925950981) (lf 17046683755) (lf 40134925950981) (lf 40134925950981)) (lf 16040452263) (lf 119311441764505) (lf 3359035)) (node (lf 83418980732527781374738436) (lf 106115557138605) (lf 123710025113761) (lf 3285391)) (node (lf 846764701413228692) (lf 8412670172895966150788) (lf 15906676909) (lf 123155772080156)) (node (lf 56627600613383) (lf 6375989319) (lf 140754602934462) (lf 123158187999296)))) (node (node (node (node (lf 1335443) (lf 2031683) (lf 1335443) (lf 1335443)) (lf 128104984289447) (lf 12396644407632502292552) (lf 3326211)) (node (lf 110512261243017) (lf 106114751766673) (lf 778331) (lf 3195211)) (node (lf 5838675991) (lf 17114325167) (lf 108202919607636519910162470) (lf 3473791)) (node (lf 53328528777241) (lf 8486466157489704943750) (lf 16040960209) (lf 15033172003))) (node (node (node (lf 13221666949) (lf 14227955796) (lf 13221666949) (lf 13221666949)) (lf 1532067) (lf 5839167571) (lf 3490073)) (node (lf 113261375774854) (lf 1387141674136010772) (lf 69825498701915) (lf 3473751)) (node (lf 1261021641035644936) (lf 1153027620096835744) (lf 57731139051561) (lf 139647641436176)) (node (lf 864779649611399312) (lf 8560226109437932765320) (lf 811059) (lf 109962437656616))) (node (node (node (lf 13355835527) (lf 139653010145376) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 122610110881991) (lf 3162411)) (node (lf 46730922074131) (lf 4362575931) (lf 140202833862875) (lf 3539301)) (node (lf 10404369013426366930962) (lf 97926090784102505085681668) (lf 9150634525732254580904) (lf 15771828248)) (node (lf 55528894275589) (lf 7315497029) (lf 892989) (lf 123157382692916))) (node (node (lf 40134926082057) (lf 1450033) (lf 136903762043081) (lf 3408193)) (node (lf 99516339626131) (lf 864795044787683500) (lf 1153045214564909216) (lf 3359091)) (node (lf 10551960982613844508694) (lf 56630687899719) (lf 69826438291535) (lf 15771861020)) (node (lf 11342766215) (lf 100949364644900102929432590) (lf 141304358969569) (lf 15772155968)))) (node (node (node (node (lf 4630585349) (lf 117661166649416) (lf 4630585349) (lf 4630585349)) (lf 1044931881915957412) (lf 14027448521) (lf 3457285)) (node (lf 15944059559941) (lf 12953460905) (lf 794715) (lf 3342667)) (node (lf 10268893331) (lf 1441187619047702576) (lf 131407277777095) (lf 85771570872336)) (node (lf 53330676293657) (lf 12101532530700077023300) (lf 17248886993) (lf 15435874339))) (node (node (node (lf 2617319431) (lf 123159664394326) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 1744981) (lf 3522847)) (node (lf 7674566190327676371080) (lf 1556646) (lf 6510338135) (lf 3318163)) (node (lf 119307817394327) (lf 680003) (lf 15638257833) (lf 92369177608216)) (node (lf 319523) (lf 12175328519692063703106) (lf 2040021) (lf 125355600674856))) (node (node (node (lf 1122313) (lf 16644866148) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 122060287959238) (lf 3440943)) (node (lf 46731190542357) (lf 4362575925) (lf 140202699612375) (lf 3457383)) (node (lf 102265051635858) (lf 112713432342661) (lf 1007723) (lf 92369446043676)) (node (lf 125905692598437) (lf 15906480325) (lf 1720444884832075838) (lf 15772057652))) (node (node (lf 92919001325703) (lf 35737416605713) (lf 136904298930389) (lf 3522881)) (node (lf 117108525703317) (lf 69823350956091) (lf 6913040483) (lf 3187075)) (node (lf 2214830105) (lf 56630687883271) (lf 13503516619794991923246) (lf 11275624488)) (node (lf 8486285992611741450374) (lf 14027448463) (lf 141304358772929) (lf 13423370312))))) (node (node (node (node (node (lf 1106053) (lf 15033172035) (lf 1106053) (lf 1106053)) (lf 10920940892388331929636) (lf 16040714383) (lf 3162371)) (node (lf 110510650499205) (lf 11879702697) (lf 136904298930377) (lf 3227975)) (node (lf 117108525670533) (lf 8523341871) (lf 13134550210374361710628) (lf 3441021)) (node (lf 4362346521) (lf 127008023060679) (lf 17114718415) (lf 1335363))) (node (node (node (lf 9463472261) (lf 15772221512) (lf 9463472261) (lf 9463472261)) (lf 1433773) (lf 15101206733) (lf 3178765)) (node (lf 112710479126669) (lf 3557187603) (lf 794701) (lf 3391829)) (node (lf 14429642899) (lf 106115691323553) (lf 127558852591782) (lf 13087408144)) (node (lf 106113677893777) (lf 12101532530700077006856) (lf 1153052362329948336) (lf 2031779))) (node (node (node (lf 4764917767) (lf 16644751446) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 118761551593620) (lf 3326247)) (node (lf 1204243) (lf 94905178124558541550665754) (lf 6376087639) (lf 3514795)) (node (lf 972865490711134356) (lf 46734412161093) (lf 15638241481) (lf 109961363914776)) (node (lf 1351717) (lf 1794255) (lf 17249018073) (lf 139649252048936))) (node (node (node (lf 13745036271621) (lf 139653412798566) (lf 13745036271621) (lf 13745036271621)) (lf 16040468655) (lf 123709622509781) (lf 3473717)) (node (lf 46732801187861) (lf 106115557187765) (lf 1843297) (lf 3309933)) (node (lf 103914654638235) (lf 7822338331541218279556) (lf 7315693613) (lf 109961632350236)) (node (lf 8412526040113556504708) (lf 6376005711) (lf 140203773386943) (lf 109964048269376)))) (node (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (lf 97318121824421) (lf 53331750412305) (lf 3252619)) (node (lf 92919001391241) (lf 106114751766697) (lf 8265118743802991411352) (lf 3457353)) (node (lf 1677910035) (lf 17114341567) (lf 1892455) (lf 3383707)) (node (lf 6510092321) (lf 127008023044231) (lf 140203773452463) (lf 14228414548))) (node (node (node (lf 10000375941) (lf 123159530176596) (lf 10000375941) (lf 10000375941)) (lf 1433763) (lf 123709085524113) (lf 3408153)) (node (lf 3154255887) (lf 1387141674136125460) (lf 630813) (lf 3359063)) (node (lf 10330320810210796666888) (lf 1153027620231151776) (lf 57731273498697) (lf 123154966773776)) (node (lf 123705863905425) (lf 119311039013001) (lf 1007699) (lf 105564391079976))) (node (node (node (lf 11208302727) (lf 15033262176) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 1540278906820018198) (lf 3457321)) (node (lf 84672462880915) (lf 104466222637210) (lf 8523604055) (lf 3424613)) (node (lf 1269787) (lf 55530236715013) (lf 16712016041) (lf 125354526933016)) (node (lf 55528894308389) (lf 1679437) (lf 8523833403) (lf 109963242962996))) (node (node (node (lf 22541666230281) (lf 17047576702) (lf 22541666230281) (lf 22541666230281)) (lf 12819226767) (lf 123709622509769) (lf 3391803)) (node (lf 86321931657363) (lf 106115557138589) (lf 141302345490593) (lf 3309935)) (node (lf 846763051944411276) (lf 1630279) (lf 15906480301) (lf 125354795368476)) (node (lf 10846892702916925472774) (lf 7449731143) (lf 1153061708313116862) (lf 125357211287616)))) (node (node (node (node (lf 1597587) (lf 2031811) (lf 1597587) (lf 1597587)) (lf 128104447402121) (lf 12396576851988690042896) (lf 3350935)) (node (lf 7379382255801213173892) (lf 12953460909) (lf 6376087635) (lf 3244363)) (node (lf 47830433718279) (lf 1144019871287689390) (lf 13208337187768711561254) (lf 3506559)) (node (lf 35736342732817) (lf 1646665) (lf 16040927441) (lf 15033720928))) (node (node (node (lf 13221798021) (lf 15772319828) (lf 13221798021) (lf 13221798021)) (lf 1925307) (lf 6107619411) (lf 3522841)) (node (lf 44531361898505) (lf 103366241058964) (lf 6510338139) (lf 3490135)) (node (lf 1261025489527685128) (lf 1597507) (lf 15638257893) (lf 85772107743256)) (node (lf 1008894837687255184) (lf 8560262138234951729288) (lf 679987) (lf 116559507521576))) (node (node (node (lf 11208417415) (lf 126459138850916) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 122610110881943) (lf 3244331)) (node (lf 29139004465171) (lf 4094124085) (lf 123710025162959) (lf 3359079)) (node (lf 102814874558611) (lf 97926681079912863791333380) (lf 893035) (lf 16644243480)) (node (lf 88255274378863047984037892) (lf 893005) (lf 208915397443644) (lf 125356405981236))) (node (node (lf 79791760605864921497911300) (lf 35737416622121) (lf 119311441666201) (lf 3440961)) (node (lf 117108525670547) (lf 851282596235411612) (lf 1153045214564843680) (lf 3391859)) (node (lf 10551960982613844508686) (lf 47833655336967) (lf 69826438291503) (lf 16644276252)) (node (lf 15503532199) (lf 14027448519) (lf 141304358969537) (lf 16644571200)))) (node (node (node (node (lf 2483200005) (lf 123158724870216) (lf 2483200005) (lf 2483200005)) (lf 1044928033423917192) (lf 15101206735) (lf 3482023)) (node (lf 9887797121271134789636) (lf 11879653521) (lf 745557) (lf 3457359)) (node (lf 118207768879251) (lf 1441187619047702560) (lf 128108608413863) (lf 10939924496)) (node (lf 53330676293649) (lf 12101424440460528091144) (lf 17248886961) (lf 15436374118))) (node (node (node (lf 4764803079) (lf 125358687682646) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 5704818709) (lf 3227941)) (node (lf 7674638247921714299016) (lf 1556630) (lf 69825498701903) (lf 3375457)) (node (lf 119307280507017) (lf 811075) (lf 136904835915977) (lf 98966247473176)) (node (lf 417827) (lf 1695949) (lf 2039989) (lf 126455112319016))) (node (node (node (lf 13745036271623) (lf 139653278580836) (lf 13745036271623) (lf 13745036271623)) (lf 7449600047) (lf 999917878962077846) (lf 3178801)) (node (lf 29138736029701) (lf 4362575917) (lf 140202699579599) (lf 3506535)) (node (lf 119859250954395) (lf 117111478853765) (lf 1941739) (lf 98966515908636)) (node (lf 99517145063557) (lf 15906480269) (lf 1720444884831944766) (lf 16644472884))) (node (node (lf 110511187370119) (lf 35737416572945) (lf 123709622493337) (lf 3547567)) (node (lf 99516071190661) (lf 4362592303) (lf 1876069) (lf 3219847)) (node (lf 2214830097) (lf 98530627489893313900199942) (lf 13503584176538449985582) (lf 12080021539)) (node (lf 1384489) (lf 14966972615) (lf 17249018081) (lf 14227767363))))) (node (node (node (node (node (lf 1204357) (lf 15033983072) (lf 1204357) (lf 1204357)) (lf 10920940888539839889416) (lf 1712209) (lf 3187075)) (node (lf 92919001325701) (lf 106114751783057) (lf 123709622395033) (lf 3375433)) (node (lf 7822122132367603810436) (lf 12953575611) (lf 13134568224772871192612) (lf 3506557)) (node (lf 6509830169) (lf 118210990497927) (lf 17114718383) (lf 13422362659))) (node (node (node (lf 10000343173) (lf 16644636744) (lf 10000343173) (lf 10000343173)) (lf 1417379) (lf 123709085556881) (lf 3457297)) (node (lf 95118293049477) (lf 1482805) (lf 794653) (lf 3473749)) (node (lf 14429642887) (lf 141300197744817) (lf 1071984270166769830) (lf 109960827043856)) (node (lf 123705863938193) (lf 119311039013063) (lf 1153052362061512880) (lf 17046683683))) (node (node (node (lf 4765048839) (lf 139652339056726) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 1761367) (lf 3375401)) (node (lf 1543675923) (lf 12819341499) (lf 8523604059) (lf 3539297)) (node (lf 972861642219094152) (lf 55530505183301) (lf 15638241449) (lf 116558433779736)) (node (lf 29140078370853) (lf 1925327) (lf 140754200363224) (lf 105565196386356))) (node (node (node (lf 22541666164741) (lf 2031723) (lf 22541666164741) (lf 22541666164741)) (lf 12819226791) (lf 119311441764553) (lf 3506485)) (node (lf 46732801122309) (lf 106115557187741) (lf 1585320401457250336) (lf 3211631)) (node (lf 6936696433977169445004) (lf 8412634141899923931268) (lf 13429720636300764741676) (lf 116558702215196)) (node (lf 1368103) (lf 7449747535) (lf 140754603065566) (lf 116561118134336)))) (node (node (node (node (lf 1335431) (lf 1925187) (lf 1335431) (lf 1335431)) (lf 92919941079177) (lf 53331750395977) (lf 3260675)) (node (lf 110511187435657) (lf 97318390276241) (lf 9150562459341049888920) (lf 3490121)) (node (lf 47830433718291) (lf 140200686117039) (lf 13208364209916567371846) (lf 3408255)) (node (lf 18143888220177) (lf 7896134315035445444742) (lf 9372022478413690945710) (lf 14362001443))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 14027399313) (lf 3424537)) (node (lf 5301739535) (lf 1387137825643986964) (lf 12839366270349736509468) (lf 3408215)) (node (lf 10330320810210796666888) (lf 9445602264933595480224) (lf 57731273498665) (lf 15771762704)) (node (lf 123708011454617) (lf 8560262142083443769540) (lf 1007667) (lf 11274838056))) (node (node (node (lf 13355786375) (lf 15772418144) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 1540282755446259734) (lf 3506473)) (node (lf 1220629) (lf 1548349) (lf 8523604047) (lf 3457381)) (node (lf 3959660571) (lf 55531042086981) (lf 15638012073) (lf 126454038577176)) (node (lf 55528088969221) (lf 663629) (lf 1007725) (lf 116560312827956))) (node (node (node (lf 40133852274697) (lf 17047683198) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 136904298930391) (lf 3350935)) (node (lf 99516071190675) (lf 106115557073053) (lf 1153045214564909264) (lf 3342703)) (node (lf 846764701413179532) (lf 47834058006599) (lf 1067481769849749676) (lf 126454307012636)) (node (lf 10847144907794593103878) (lf 7449862223) (lf 140203706269886) (lf 126456722931776)))) (node (node (node (node (lf 873787397950718084) (lf 17047249022) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289417) (lf 12396644407632502292496) (lf 3416479)) (node (lf 7379454313395251101828) (lf 11879686289) (lf 14967070875) (lf 3260747)) (node (lf 5838659603) (lf 1581121) (lf 13208364209916567142438) (lf 3539327)) (node (lf 35736342700049) (lf 44535120453701) (lf 16040927409) (lf 15301640227))) (node (node (node (lf 7231862348606289805445) (lf 16644735060) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1053944579064430754) (lf 5839151123) (lf 3277083)) (node (lf 82209907356971112272592904) (lf 12819161239) (lf 53332690001999) (lf 3539287)) (node (lf 1261025489527668744) (lf 565315) (lf 16712016103) (lf 10200834072)) (node (lf 1008911880453030032) (lf 8560262142083443769480) (lf 1666398938913718322) (lf 117659019165736))) (node (node (node (lf 13355901063) (lf 15301697636) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 119311441649815) (lf 3309867)) (node (lf 46732801122323) (lf 35738221977645) (lf 140202833862871) (lf 3408231)) (node (lf 120407060603027) (lf 117111747322053) (lf 909419) (lf 139648178307096)) (node (lf 99517413531813) (lf 14027432133) (lf 2089087) (lf 126455917625396))) (node (node (lf 84122371432583) (lf 35737416622097) (lf 136903762043033) (lf 3473729)) (node (lf 86321931657349) (lf 1564735) (lf 9445746397715736690848) (lf 3252619)) (node (lf 10551960982613844475918) (lf 56629748359175) (lf 61029808201775) (lf 139648446742556)) (node (lf 15503581351) (lf 14966989007) (lf 17249067233) (lf 139650862661696)))) (node (node (node (node (lf 4630683653) (lf 125357748158536) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957384) (lf 123709085573265) (lf 3547567)) (node (lf 86321394720901) (lf 12953460881) (lf 745501) (lf 3178833)) (node (lf 10268893319) (lf 11806208975238779502624) (lf 131407143297191) (lf 92368640737296)) (node (lf 88521223381137) (lf 99135754491495030974873608) (lf 1153052362330144976) (lf 1335403))) (node (node (node (lf 1543626759) (lf 126458199326806) (lf 1543626759) (lf 1543626759)) (lf 7315267629) (lf 1531270608053633044) (lf 3211559)) (node (lf 7674638256168252850316) (lf 1360022) (lf 6510338127) (lf 3408225)) (node (lf 119307280490633) (lf 1614019) (lf 136904835915945) (lf 105563317338136)) (node (lf 811043) (lf 1794253) (lf 1876181) (lf 11275165736))) (node (node (node (lf 22541666164743) (lf 15435915366) (lf 22541666164743) (lf 22541666164743)) (lf 91277957943850287122137102) (lf 122060287959190) (lf 3375413)) (node (lf 46730922074117) (lf 4362575901) (lf 1008928926708973774) (lf 3539303)) (node (lf 119859250946194) (lf 125907571875973) (lf 1958123) (lf 105563585773596)) (node (lf 125905424130181) (lf 1062963875027648652) (lf 1720444884026638398) (lf 139650057355316))) (node (node (lf 110512261111943) (lf 11215908654132681342992) (lf 136903762026697) (lf 3178821)) (node (lf 117108257235077) (lf 69823350956079) (lf 59930162274341) (lf 3375485)) (node (lf 4362346525) (lf 98531217785703672605851654) (lf 17114718439) (lf 12080930868)) (node (lf 22542605918217) (lf 16040714439) (lf 17249018049) (lf 14228676692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b02438c3730891 0xad2439c62f0df2 0x78608181e105e2 0x21d608181dd0569) (w 0x112a43bc5c90bb9 0x9340b348798866 0xc3c11b487b8496 0x16b42ee43098612)) (q (w 0x1b2e38186ca90fb 0x18ac31086ad089d 0x220625d887f826a 0x116a441c4bb089d) (w 0x1c34356488589ba 0x1c02444c687110f 0xb240af488b8e06 0x18aa446c16902de))) (q (q (w 0x2246225888f910e 0x1c2a449c5b50895 0x36415648958e1a 0x220e0898882912f) (w 0x1f3a44cc4fb0a1d 0x226e3ee87cd08fe 0x1fd43f2847f0fcd 0x120c2458818913b)) (q (w 0x209c2408836913f 0x11fc3a3489f913e 0x228644f87550e8a 0x228e24584891039) (w 0x228c4288487104d 0x1d14242874a9147 0x1a8a452c8a30eaa 0x19ca453c6ad0e1a)))) (q (q (q (w 0x1bf434948a98e06 0x22b638686bc9157 0x22c627388af8e16 0x16da453c8a7087d) (w 0x198a379c6210de6 0x1bc435946638df2 0x15442e348b38db6 0x22de2d88504916b)) (q (w 0x1ab245cc7030d49 0x7d429248ad915a 0x1b0e36286c29177 0x118245ec8a90cc1) (w 0x16b42ec48bf870a 0x230e38686709183 0x198e33a86630565 0x152c2e348c58632))) (q (q (w 0x23261468236918f 0x13e2465c3570889 0x1aec34c48cd8856 0x233e11183bb0cae) (w 0x23462af8587046d 0x1f32469c1f3057d 0xa6c19548d58b7a 0x23661c3801691af)) (q (w 0xaf246dc1d70569 0x185432c48dd85ee 0xe1c23046598446 0x238618682bc91bf) (w 0xeda471c5b30a09 0x8da472c3b507ae 0x1c0c33048e7848a 0x1e9440a801691d3))))) (q (q (q (q (w 0x1aa43628666902b 0x23b621f82af11d7 0x23be36786f10d4d 0x1112478c505087e) (w 0x8da479c35701ea 0x230c38548f58622 0x1aa247bc3211187 0xd0446c46a98d8a)) (q (w 0x20b40d787e691b3 0x20ec0d787e891f3 0x23f614d822091f7 0x1b2447fc70d0da9) (w 0x240e2da843e9203 0x163a32bc6570445 0x55c24c490587fe 0x242614d8330920f))) (q (q (w 0x1682485c1c3057d 0x24362a78221049e 0x243e08f811b002d 0x24462a7829b043d) (w 0x1c12487c817121d 0x5e419149138df2 0x15842d1491584e6 0x2466338831c922f)) (q (w 0x246e25085ff0fcd 0x247607b80ed002d 0x1922454c8a90e01 0x52a48fc6610e06) (w 0x1be433a492181ee 0x22ac37349238c96 0x1ac2455c57b0776 0x249e38889258df2)))) (q (q (q (w 0x1a2a494c3010641 0x24b6360892b8df2 0xe8a497c4e70746 0x1c62345c6190d16) (w 0x1bdc305493180e2 0x24d600186551267 0x21da49bc6f90c95 0x24cc34a49398602)) (q (w 0x1a52499c3bb0006 0x16ac281493b8dee 0x24f625c84488b57 0x184a49fc1cd0a09) (w 0x12843a346138c2a 0x221c37f46158b76 0x1ad636286b49283 0x24e2102c1cd0409))) (q (q (w 0xc1c19649438962 0x179c22985c6928b 0x25261d385a6928f 0x252e3f683490fc9) (w 0xab445ec8bd0639 0xfd42b683ca929b 0x253e1a085a70b42 0x25462d382490b3d)) (q (w 0xe9c1e48953846e 0x114c188848d09be 0x171c2f385e907fa 0x70c272843b03ee) (w 0x20aa229c51f0a3a 0x255e4a389558b76 0x25662cf89510add 0x123411b83a712a1)))))) (q (q (q (q (q (w 0xc442e385bb106a 0x139422381f70bd2 0x114c28f851d0386 0x147c28e845312ae) (w 0x255e45485d488a7 0x169a4adc2db0646 0x44c440495d87ea 0x257e0398881830e)) (q (w 0x193c347c6c50d1d 0x18d24b1c3a312c3 0x14cc34546358c3e 0xc8c40c867500e6) (w 0x167c1398407074e 0xe8a345c36d0b42 0x206434480730a66 0x169c4a48617080e))) (q (q (w 0x256c2ea82730e02 0xb6c1b6868b0ac2 0x25960fa87b48d17 0x147c28e819b0d16) (w 0xa7c394468b8b92 0x9cc0e6820300da 0xaf408581348407 0x1ca4183819900da)) (q (w 0x20d414a829f046e 0x80c326861d0c62 0x1ed40f381c304c2 0x14cc4b182068407) (w 0x206420380730c3b 0x73410189490b4e 0x79c1b681f50f6a 0x20bc34587e70a3e)))) (q (q (q (w 0x171c2de87cf0b72 0x16ec41c851d0b76 0x1d72101c4530c2a 0x182c001445381b6) (w 0x984195460b8c1a 0x101c2cf460d84ce 0x80e25082028d17 0x16842d383d90add)) (q (w 0x258e29983a09293 0x117a4b3c06d0269 0x1cc4b149698962 0x1f341a487d492c7) (w 0x245e203891692d7 0x19a2328c61f0ca1 0x24d4111461f8c3e 0x195632a82228cd3))) (q (q (w 0x8da34ac6950775 0xba411b42e585ca 0x16c09b493585e2 0x1984381862c92db) (w 0x25be36586888cc3 0xaba4b8c6cb0c91 0x1bc4346497381c2 0x114a4bac6310d1b)) (q (w 0x19d4190445381c2 0x1cc037871e92ef 0x25ee2d785dc92f3 0x181630386050005) (w 0x1932303c8870cbd 0x25f6318864d8de2 0x113a4bfc88f0899 0x187c4b949818216))))) (q (q (q (q (w 0x6e40de89729307 0x18be37c862e930b 0x198415749878cea 0x73430e4989826e) (w 0x262e1a1839c8c3b 0xc8c4c6c9870269 0x1cc09a498f80e6 0x264e2dc882e9323)) (q (w 0x21da4cac0dd026d 0x265e2f8883911ba 0x139c2ea8273122d 0x19c435e86ff0646) (w 0x113c0858996922f 0x245c31086ad0e16 0x66c16d85c90972 0x17fc2f887e71072))) (q (q (w 0x185428f851d06da 0x128410185bd0f9e 0x101c30e882e8c43 0x20641b685a30b72) (w 0x73429982068c3b 0xc7408588dc922f 0x185c3168673026a 0x1cc2b085d50e02)) (q (w 0x17242ff87e705b6 0x264a30bc5f11072 0x19d430c864b122e 0x185c30e82730646) (w 0x17fc3f3819b05b6 0x147c28e81e700e6 0x80c2de87cf0c2a 0x188441583851032)))) (q (q (q (w 0x80e25089650942 0x139a30ac0a3017d 0x4d230bc44f115a 0x9400b461992ea) (w 0x188603989168c3b 0x1cc4b18961122d 0x80e2dd82028c97 0x20e2380c70d0d0d)) (q (w 0x246a456c5bb0942 0x1be438885dd0602 0x1284415844f0d62 0x17241b6810b0246) (w 0x18740b646b18982 0xc5416582c7019a 0x24740a281470342 0xaf425084a70ece))) (q (q (w 0xb2e2e285bb0682 0xb2a30ec4a10f69 0x7dc45685bb0d62 0xb2e10180590386) (w 0x2e2358c9250891 0xb24179491b84d2 0x2586049814a923b 0xe6a4b2c27d0645)) (q (w 0x17c416546878d0e 0x25d62dd87ce8597 0xbac17249978942 0xef41fa895885cb) (w 0x11dc245838f078e 0x1641a085c70b72 0xb2c101851f0a3a 0x214c24485c68407))))))) (q (q (q (q (q (q (w 0x179c1fe838e8597 0xd042e389470916 0x254a165c0590596 0x213c13381c30622) (w 0xff41c783a7090a 0x171c4a385e90bce 0x147c28e80590682 0xd2432542eb8406)) (q (w 0x121442e88391052 0x1f7c2e385b90b76 0x214c0fa87c50b7a 0x79c16582eb0eae) (w 0x80c28f851d06da 0xbae1a184448597 0xb2c10185fd10a5 0x147e38686c8874f))) (q (q (w 0xb2e16585f1074d 0xe9e26683010bb9 0xabc325c5b30a05 0x169c1ec85a0928f) (w 0x254e13480b287b3 0x2666009800f0251 0x266e1b984cd089d 0x267622685b10a1d)) (q (w 0x233a4cfc2890661 0x1c2a0a7c14f02a2 0x8a418a41518a3e 0x14094470b844a) (w 0x244c36649a1800e 0x134422d49138baa 0x269609284609347 0x22de1a488b7087d)))) (q (q (q (w 0x17aa4d3c1251029 0x1c9a4d4c30d09ae 0x1f3a393c07300da 0x26ae3ae85bb0956) (w 0x26b617382ef046d 0x8da4d7c635025d 0x252c21f49b1852a 0x26d60d483329367)) (q (w 0xafa4dbc7030dad 0xe824dcc05700b2 0x15d4467496f92de 0x16c428a49bb8ae6) (w 0x26fe21583b8937b 0x171a4e0c485118d 0x22241d049c38a6e 0x271e13381fa938b))) (q (q (w 0x271a4e4c04d0291 0x118415f82bd1372 0x17f42e349c78246 0xccc18589ac9397) (w 0x26b44a249cd8662 0x273414a8289046e 0x1b3637c86cc928b 0x14024e7c54b1049)) (q (w 0x1bc436d48ef91de 0x1a964db86a48db7 0xe54219896b087d 0x2746091890a936f) (w 0x135427b49c7938e 0x109427c49d3883a 0x275e26884f293ab 0x35422886070561))))) (q (q (q (q (w 0x2062303c437054a 0x47c0fd49d98a96 0xaec15e81c304c2 0x276e044892084c3) (w 0x2732056c0ad029d 0xafa4eec2370526 0x147609184610a3a 0x277e0f3810b057d)) (q (w 0x512367c6f10d9d 0x270a4f0c149004e 0x279624489e38bfa 0xccc183830b1361) (w 0x7dc15d49b1865a 0x27a6183823693cf 0x117a4f5c30d0575 0x17ec4d449ed88ca))) (q (q (w 0x27be23881489353 0x141428fc51f0d59 0x13ec1b98349089a 0x239e13188e68d5b) (w 0x179a4f8c04f0a49 0x184c00149f38afe 0x267e185899e8c27 0x145a4fac1f9057d)) (q (w 0x15fc0fd49f786e6 0x27e62f482bb0b0e 0x17a247ac31311e9 0x9ac15d49fb8ae2) (w 0xafa4ffc5e913fb 0x1442500c2bd04ce 0x17dc4374a0389f6 0x19ee33e867a940b)))) (q (q (q (w 0xaf2503c717063e 0x10c40614a0991ea 0xdcc27d85149417 0xe9c493844a941b) (w 0x28462e48a0f899a 0x1b5636a87010741 0x1b62380ca0d0692 0x8bc17a46d98df2)) (q (w 0xdcc43142f5844a 0x133435846f98892 0x281c1d346b18e22 0x18ea503c3010b92) (w 0x17242ed463b8cfa 0x284e2e483a68cfb 0xd541dd893b0d01 0x284c18088f68d03))) (q (q (w 0x285626688769277 0xbe017824d03c5 0xba028c05112a5 0x157c2c7402f8382) (w 0xe4e1a083928b1f 0xe3a1c8c3410721 0xcfc1b1438f8682 0xdae19f836a86c7)) (q (w 0xd9a1b2c33f06c9 0xcfc1b44367867e 0x7ee0e181fa86d3 0x78a2b7c55d0add) (w 0x7040f241e38382 0x24162af890483cb 0x2702473c1c111cd 0x15542b349538bfa)))))) (q (q (q (q (q (w 0x7b60dd81ec8acf 0x10e20f7c1bb03dd 0xcdc1aa44398676 0xdf619c837c86ab) (w 0x15f21bfc33906fd 0xcdc1a9457d8aae 0x15ee2ab857a86a7 0x243a0eac1b903a9)) (q (w 0x14b4506490f8f52 0x237e23988de9383 0x24324cdc1131335 0x8ac4a7490d8522) (w 0x26ee2ab89ba929f 0x2772506c5bd1355 0x184400149dd834a 0x182630480028c23))) (q (q (w 0x8a001c60f0005 0x194c11140238c36 0x97e32d825e8447 0xb12307c66b0589) (w 0x1a441dd42c58cda 0x194e34983ba8c37 0xeea32dc6970775 0x1a6c1dd466b8d32)) (q (w 0xfce34e83f28777 0x16da21cc6a10871 0x1c3431c45b78dea 0x183e386860e8c73) (w 0x16da162c7030589 0x1bc431345b78e06 0x8e37880228c4f 0x18ca1f9c6f107e5)))) (q (q (q (w 0x1bec11146338d8a 0x186e37d861a8447 0x194a304c6fd0c11 0x1bdc31e46538dfa) (w 0x190637b86408c7b 0xa336c6f70d09 0x1bac32d40038dd6 0x184635d86108cb7)) (q (w 0x1912335c6bb0cd5 0x204400b46458cde 0xf0e1e180168cdf 0x5a19fc33f002d) (w 0xd0400b4335866a 0x1a163d880168683 0x5a348c80b002d 0x1ffc00b46938ff6))) (q (q (w 0x1a663f180168d2f 0x5a34dc817002d 0x203400b469d9006 0x1aee3a180168d43) (w 0x5a362c807002d 0x1c9400b46eb8f96 0x5e3b180168de3 0xf2a00ac0150795)) (q (w 0x441e5400b8016 0xf2e3d0866e8023 0x1a1219ac7850669 0x1e64348466f8ef6) (w 0x1a463c486928d0b 0x1a62349c78d0d2d 0x1ea434d46978f06 0x1a6e3c8869c8d33))))) (q (q (q (q (w 0x1aea34ec79d0d41 0x1e5436246a18e72 0x1b163bf86ea8d77 0x5a375c71d0de1) (w 0x14b435640178eb2 0x1bc60e689468d5b 0x1bd60e688e30555 0x1bde15282a30cd1)) (q (w 0x1bee15982ad0396 0x1bd20f1c02903c5 0x205237ac8e90d96 0x21a40058011002a) (w 0x10ac1af83b88dfb 0x46c19f47038a8a 0x46c40a470d823e 0x10942cf471d823e))) (q (q (w 0x9140f247258ad2 0x153c1db4743843a 0xf4c46747598856 0x140c2828555047e) (w 0x1f341b987d687a7 0x10dc1ba860a8ec7 0x20a23c1c44b089e 0xed23d0c85d0692)) (q (w 0x46c08f870d0682 0xb6c16f875c8e1b 0x1f2e20e84ee8f63 0xc4447347e389b2) (w 0x14ec10f821d0576 0x2b40bb47fb83ea 0x2b60bb80af02e6 0x1ffe08f811b0d89)))) (q (q (q (w 0x15fc401c1f50a45 0xcc2405c547100f 0xa4c4f4480d861e 0x2046199832d050e) (w 0x5ba40bc4070185 0xab2471c2b5005e 0x240e47488b91206 0x19a60f481eb0cd1)) (q (w 0x251e1498287046d 0x27a62b884b10bcd 0x285e069810d0261 0x221250cc4db0df9) (w 0xd241d248858702 0x2140614a1b80e6 0xc0c2ee4085813e 0x6fc28187968607))) (q (q (w 0x49c34c4a1d8372 0x288644a862a943f 0x288e38b863b02e5 0x28962aa855b0ba9) (w 0x269a513c05b0259 0x88c32e49a7824e 0x186c34f427f84fe 0x1a0a20ac4150cbb)) (q (w 0xcdc00f83530c26 0x1a0e233845e86a7 0x17aa514c5590a05 0x28b62fc8a2b861a) (w 0x28be0dd81b9040d 0x143a022c0450a29 0x28ce1f58a3187de 0x169a022c0430089)))))))) (q (q (q (q (q (q (q (w 0x13ec2804a358afe 0x28e6186832a946f 0x28ee2ad85570bb1 0x28f617d85cd0bb9) (w 0x148251fc3d50a01 0xeca520c539070a 0x1cc1d14a43885e 0x139c1f385d8948b)) (q (w 0x15545144a47897a 0x159411e85d49453 0x292617d831c847b 0x142201ac035067d) (w 0x1cc09b45098ba6 0xb4c17c831c9497 0x15942d5823c949b 0x540088684847b))) (q (q (w 0xbf419045ab8016 0x29463198130949f 0x294e09b897d0415 0xd252ac57f0a4d) (w 0x1ba42bd40358382 0x295e32081ee8dd3 0xd0252cc5cd0bb5 0x1b942b34a5b802a)) (q (w 0x1bbc2bd46e58cd6 0x297e439813494bb 0x298629c857f0a45 0x195a524c2d31491) (w 0x148a531c27504f2 0x1a6a532c58303ee 0x210c00a800b0022 0x139c49683a494cf)))) (q (q (q (w 0x19c444a85dc925b 0x29ae250883694d3 0x29b619089230411 0x117a537c57f0a41) (w 0x49c2304a71934e 0xec253ac38714e7 0x12c37e842306ae 0x221422d846109b6)) (q (w 0x23d42f54a77870e 0x29ee33d831c94f3 0x81a53eca690639 0x233a53fc2c103ce) (w 0x19d418e4a3d947a 0x261c09b4a818c5e 0x2a1644a85de9507 0x2a1e19088c30bbd))) (q (q (w 0x17aa544c6350269 0xe92545c5f90612 0x17a2546c6310d1a 0x2a3e2fc82950612) (w 0x1452548c34d0741 0xc5415d4a938dae 0x2636085898c952b 0xc7254bca830641)) (q (w 0x12cc335495792ae 0x248c18c44b3897a 0x28bc4b885049533 0x4d2517c1b9037e) (w 0x18bc096497d92fa 0xa5414482369537 0x42c1b68462953b 0x4dc43984e6953f))))) (q (q (q (q (w 0x2a8614f833290e7 0x296e1c0838714b5 0xc8a551c35b0771 0xdac1da48a99152) (w 0x18bc4bb48e591ca 0x1e421783b692ef 0xedc01583ae80f3 0x2a9e1b583ae954b)) (q (w 0x1b7a554c8950bb5 0x17242ec4aab8c6a 0x2abe2c28958955b 0x21da558c6d90ce9) (w 0x9dc52748af915e 0x28c61b88a30949f 0x116a1a3c347147d 0x12fc2734ab386da))) (q (q (w 0x28cc2734ab58812 0xf9c1f1850e9467 0x15f2519ca33156f 0x18b4098457d8dce) (w 0x2ae626d845a8dcf 0x2aee2bf85390a41 0x148a403c53b100d 0xb2e2eb85210596)) (q (w 0xe4255ec2db0ba9 0xe3a28dc51b07fe 0x2afe02b83fd08b2 0x171a560c0cb02bd) (w 0x2b162a58ac38bfe 0x139a563c47f118d 0x13da564c1990822 0xff41c944198832)))) (q (q (q (w 0x2b362bf8a8e9597 0x16a24f8c04d13e1 0x1340a34acf8ad2 0x48c22f4ad1857e) (w 0x2b56040814a95a7 0x118256bc5f10b8d 0xff41c84ad98246 0x2b76230845f15b7)) (q (w 0x52a56fc5430b8d 0x143a570c1450096 0x2b8e1b9887113d2 0xd56302867f06a9) (w 0x30233fc9bd10e1 0x221c43c49bd880e 0x1484101852295cb 0x63425d84e68407))) (q (q (w 0x27f613789fc95cf 0x2ba62b084070b49 0x7ea575c373089d 0x115415e4aed80aa) (w 0x16ec2464aef8bd6 0x22cc2874af18b8e 0x22cc28a4af3889e 0x2bde1a488f095eb)) (q (w 0x267257cc4fb0a5a 0x16a24cec88711fe 0x23bc21f4afb8856 0x2946528866691df) (w 0x18042794afd855a 0x2482580c1af15ff 0x14fc1c84b03810e 0x3640984b058aa2)))))) (q (q (q (q (q (w 0x2c262fe84ee960f 0x13ba580c4891601 0x1112585c42b08da 0x13d2586c10506ba) (w 0x2243814b0f8862 0x2c46054888c8e07 0x2c4e1c2842b1549 0x24fa553caa5154d)) (q (w 0x13da19ec33d066e 0x187c3694b15883e 0x2c664478130962f 0x2c6e24481af0289) (w 0xab258ecb190899 0xc8258fc6f30cbe 0x1a341d04b2184fa 0x122430085c69647))) (q (q (w 0x2c9e2a687ae964b 0x117a594c1850269 0x10fa595c45b00ae 0x2cb619b833b01c2) (w 0x13ba165c57f0595 0x106c1dc4b2f8962 0x61418e4b3186d6 0x2cd6167816a9667)) (q (w 0x19d259bc54d0b8d 0xb6c1554b399256 0x2cf605280c29677 0x106c2d34b3f8852) (w 0x154e0fe85529683 0xb025a1c39108b5 0x7d410e4b4585ee 0x2d262dc8812968f)))) (q (q (q (w 0x512568c11f15a1 0x15ac2854b4b8346 0x16ec25087fc969b 0x2d4615485b6969f) (w 0xaf25a7cb4f1025 0xcec21f4b538246 0xcf45934b55866e 0x1d8219ec52b1012)) (q (w 0x33c07281450346 0x1fe2593c48916aa 0x52c4ed805b0742 0x3dc19b83390346) (w 0x46c19a84ab0ec2 0x1a3c3548b27023e 0x1224295833d0da2 0x1f245a48b4f100a))) (q (q (w 0x272c2dd87fd0b7a 0x204c5a788050912 0x1aa60fa82be867b 0x1d860158033028d) (w 0x1382593c04f15b1 0x22541d34b49877e 0x24c0a44b4f8b92 0x5e40a44b55890e)) (q (w 0x2d6626b85e696af 0xb320abc1570199 0xb6c18e4b5b82aa 0x2a941ed836a96bb) (w 0x10745574b5f875e 0x1a4a557c5f7077a 0x5a25b0c0ed01ee 0xa044644b63814a))))) (q (q (q (q (w 0xffc02783929193 0xe825b2c3af0772 0x2d9e4e0837303fe 0x124e1ea84930775) (w 0x143c28a825b03d9 0x35c073861296d3 0x4400a86a096d7 0x17a25b6c7530016)) (q (w 0x5ec5834b6f91ea 0x1bde37b82ac960f 0x2dc6208818b09cd 0x1176091847108b9) (w 0xbce112822f05e5 0x2cea5b9c5f10f4d 0x22f459dc1b9037a 0xc042de877d05b6))) (q (q (w 0x2dcc2ff8781031a 0x22f42fe8792917b 0x1ab621986ac917b 0xdcc4e088b3089d) (w 0x2dd60fa82ba96e7 0x2202540ca810261 0x2a5a5bbc07306e6 0x271a54bc06d04fa)) (q (w 0x16f43d1451d8a3a 0x2dee1a4850496f3 0xafa5bec1bf0372 0x4a25bfc1f3023e) (w 0xaec16681f30196 0x2e0e0bf831c9703 0x2e1621881ad0181 0x522460c8c10895)))) (q (q (q (w 0x15fc2f44b27964e 0x172425c85d8970f 0x2e2e0c781369713 0xe3a484c30d1211) (w 0x1e8a5c6c52307fe 0x1df25c7c78b0b76 0x2d0259dcb791676 0x7641104b418b0a)) (q (w 0x2e4e2dd878a9723 0x2df25cac4a1171d 0x1e5c3cd89c11202 0x152c2a185370f0e) (w 0x6ee2e3852b0376 0x6ec2448b950f25 0x1e8a0ddc7a3171e 0x1e6a0ddc1bb117a))) (q (q (w 0x2874295852f0596 0x1b3c2e487a70b9e 0x261432f86650de6 0x2de43be81bf037a) (w 0x1744283479b8f2e 0x187c37986cf0562 0x10fc35586a30d4e 0x1df40df81b9037a)) (q (w 0x12142e341b996f2 0x12843c941bd8bfa 0xd243c381bd037f 0x1e6c3bc854d0372) (w 0x38421985b90f2e 0x6ec39b8b790efa 0x23320dcc7a3171e 0x121c4b041bb890e))))))) (q (q (q (q (q (q (w 0xbae06782ea837b 0x139a283c3f709f1 0x16b449e45d1830e 0x139a379ca4707c6) (w 0x14dc165479b880e 0x1e9e23785c68597 0x1e1c5be8b171675 0x16ec3c5852b0a96)) (q (w 0x2df245ec5b90f2e 0x245427c48cd8a66 0x1e9c3c9491595f6 0x1e2c0dc878f0942) (w 0x6fa3c9c8bd0b76 0x16ec3c587930bfa 0x1e2c23781be8f27 0x1e3c2a685bb0b8e))) (q (q (w 0x1e4c3c085ff0372 0x14cc0398a2e837f 0x1e5c39b87870692 0x171c2dc847708e6) (w 0x1e042ff81b90f1e 0x1e060df87790f26 0x1df65bc89850ef9 0x1df439b8477138d)) (q (w 0x1e1c46686d30c3e 0x150c2a585370f2e 0x1de40dc878f0f02 0x52a0dccb93037e) (w 0x48c0a241bf810e 0xfe61fc858e8da7 0x13da39bc5a10b52 0x24ba3bcc1ad0862)))) (q (q (q (w 0x6e43d1477d80b6 0xcf619e87408373 0x17dc3f14741965a 0x1c0e24387028f03) (w 0x124a3c3c1a716c5 0x62452744938aaa 0x1e3e1e38aae8f17 0x29da3c9c5331435)) (q (w 0x65c54b479788ce 0x8ee11d823c8f47 0x8f61da803311c9 0x1f8e3e1807f1029) (w 0x24fa45ec0c908c1 0x24c43a248cd89f6 0x2d4421f47278e4e 0x1b5c3578ae29263))) (q (q (w 0xd560dc8354927f 0xaca4b0c5f7161d 0x1a944e048eb91d6 0x10dc087844c8d4b) (w 0x2ba250dc373130b 0x2c5c2824a1d84e6 0x10ac2474a2f855e 0x21e2523c4f309ea)) (q (w 0x29de0988a4f911e 0x2a5e27d83730a1d 0x13ba2d5c8590b55 0x7b2557c42b08f2) (w 0x43c2254ae38076 0x11e40d484f895d3 0xed2587c6030856 0x140844b2d8a72))))) (q (q (q (q (w 0xde44994109801a 0x6e443c8449021e 0x2cee1b9844c9267 0x6e4302862901d1) (w 0x2b5607e8ad481d3 0x52a5b1c10b16e5 0x211a5bcc47d035e 0x1c6a5bec4c10976)) (q (w 0x1baa0c0c1810316 0x1cbc008800b002a 0x141e28384f2971f 0x1bc25c9c42509e9) (w 0x131422546f18d96 0x44c5944b958226 0x2e5e1e784e69653 0x26ea0a7c1b9029d))) (q (q (w 0x6e437d49bb8372 0x19a60dc86688df7 0x18121e9c1b907a5 0x6e400146058372) (w 0x18260dc86088007 0x182a309c1b90c25 0x6e4308460b8372 0x195e0dc86568c23)) (q (w 0x1962056c1b90159 0x6e432a46598372 0x88e0dc82228cab 0x28f23c1c1b90f05) (w 0x6e44674a3d8372 0x298e0dc8a62919f 0xd4a13fc1b904fd 0x6e437b43538372)))) (q (q (q (w 0x6e60dc8b6a8def 0x2cca5b5c409119d 0x11ac4224b338602 0x120c3a44b998eaa) (w 0x87a5cccb9908d2 0x1d1a5cdc07b03e6 0x20525cec82b08ee 0x5d25cfc0ed01ee)) (q (w 0x195a01fc173007e 0x2e645ce41738c22 0x24e62608938973b 0x2e8641e81cd0f6d) (w 0x13ec28283970a29 0x1b6438786cb0a5a 0x29ec38b43978e22 0x634180893914f7))) (q (q (w 0x1d430286229273 0x195432081ec80eb 0x188e27d8af683db 0x5400580110d75) (w 0x184c1dd4af7909e 0x26d64d689b49747 0x117a5d2c1a5065d 0x7341574ba7824a)) (q (w 0x87c014821a9753 0x2eb606c87669757 0x11c427c4baf81c2 0x25bc2804bb1835e) (w 0x186c35c84ae92df 0x251c05080b8895f 0x44c53b46b98102 0x182a5d9c185128f)))))) (q (q (q (q (q (w 0x31c0744bb58222 0x2ede47a85ee81d3 0x11125dcc3451745 0x2eee1ae80ff0902) (w 0xd7422280270761 0x1334089844a977b 0x221c186886d177f 0x16e442c4bc18d46)) (q (w 0x2f0421f83491787 0x12244128b6d01c2 0xf241e383c1090a 0x14dc1014bc18866) (w 0x2f044214bc58abe 0x2f065e2884f08de 0x2f045e2c5bb1069 0xc9c4e185bd0fb6))) (q (q (w 0x2f1e14d87c09783 0x21625e4c1230d51 0x14d42914bcb8a16 0x2f3e0e6820a979b) (w 0x14825e0cbc110d1 0x2f462af852300b2 0xdfe34a866d06fd 0x21a25e9c123057d)) (q (w 0x4845934bd58b7a 0x524064814a964f 0x46c08f83ca97af 0x13410b81fa97b3) (w 0x171c5ec8149057e 0xc9c192823110d2 0x1ab44e742179782 0x16e441a85ab039a)))) (q (q (q (w 0xf241e383c10b76 0x16ae4f0810b10d2 0x2f1c2d585c710d1 0x218419381231086) (w 0x27845ea87db1782 0x2bda10bc325042e 0x120c24488350942 0xf241e383c110d2)) (q (w 0x131c4dd4217842e 0x90c1a785db10ee 0x140c43685af0546 0xc344b982b3119a) (w 0x191c47486cb112a 0x734070820b0c92 0x16f42dd87db106a 0xa6c5c787c100da))) (q (q (w 0xbdc4078273053e 0xf1c1e4821716da 0x2f0443084fb0782 0x14bc5e3421790d2) (w 0x2f0c5e08861042e 0x60c09a421790d2 0xc9607081328487 0xaca193c5f50bd1)) (q (w 0x2bb415e43c1839a 0x85c11885ab8576 0x3fc5bc42178a1a 0x25ce07f814a901f) (w 0x85a576c0210565 0x14f42e342178536 0x13e257bc21710c2 0x14dc4304b6d8362))))) (q (q (q (q (w 0x18043d34b79842e 0x2f44101838f109e 0xf1c2af8b790a42 0x2bda5bcc21710c2) (w 0x80c4278601090a 0x21842af8b790a7a 0x196452e4217842e 0xb041b6898094bb)) (q (w 0x85e10b88689303 0x272257bc0f70281 0x10c42cf49c980aa 0x157c101884f0bfa) (w 0xd245e54b798aba 0x21a25c7c55d0686 0x85c11582a116f2 0x1cc5944b798462))) (q (q (w 0x2de429b88689783 0x67414e872e96f3 0x200e2af88029787 0x2f1e2378485071d) (w 0x200e5bc853b1005 0x2d625bccbc3109d 0x128441a4b598abe 0x21a45e5c5bb1787)) (q (w 0x1d4c0708bb297a3 0x12c442185c70912 0x179c5ac88350fb6 0x213c2f985bb0b7a) (w 0x85c3f9855f17a2 0x17cc2e34bb390d2 0x2f6648186d697a3 0x2a5611a82311529)))) (q (q (q (w 0x2a525edc5fd109d 0x19a254ac2171766 0x213a5d9c2a3054a 0x2cac5a14bdd8942) (w 0x2f7e0e582aa9687 0x137a5f0c3491199 0xf261e483c70246 0xafa33fc3730cfd)) (q (w 0x13942af85e70792 0x2f962de87da97c7 0x19d449b820b039a 0xc84039885904e6) (w 0x85c3f982730336 0x2f8c3a94be785ee 0x157c2a185e917ce 0x17a64348a950a56))) (q (q (w 0x2a542f489cf10d1 0x1f042a688688bd3 0x17ba2f4ca950bd2 0x16742f443c98792) (w 0x167454a45e9952a 0x112428f8be097c7 0x20d42de84330fb6 0x147e42183730b76)) (q (w 0x2f9e0c2811310fd 0x150c4e7851f10b1 0x179c258854d0f82 0x213c5f18b5910d2) (w 0x200c430855f0bd2 0x147a2f4ca950a56 0x21b42958447099a 0x150c42c87c10bd2))))))))) (q (q (q (q (q (q (q (q (w 0x200c4308a95139e 0x2d6609182b88a3f 0x8c42f48235062a 0x147e28f8843042e) (w 0x19243658be11789 0x218413981cd0416 0x150c42c852b1006 0x1f0428f875300e6)) (q (w 0x15345f28a95139e 0x7ea28fc869152a 0x29ca108c04d0422 0x23fc33f45e980b2) (w 0x1641c8467f910e 0x1fcc2448b78952b 0x1dca5bcc869042e 0x2f5c1e580f70956))) (q (q (w 0x200c1088b790296 0x16ec41a81f30462 0xf2e0bc88690a3e 0xaf422f85e30629) (w 0x85c11a812308ee 0x270211ac8690462 0xbdc412831f1562 0x9cc0a382bd047a)) (q (w 0x8c410881e710c2 0xe4c42183cb0b76 0xf1c40181f3046a 0x84c16d85b910b2) (w 0x2f543ed88690a3e 0xf22108c2170fe6 0xadc503886d17a2 0x9cc2af82db0422)))) (q (q (q (w 0x147c10982170fe6 0xf2c4348bd50fb6 0x21a42e282351086 0x8d65e1884e8423) (w 0x8442e384890906 0x84628f821310d2 0x21845c78bd91381 0x83410981e71006)) (q (w 0xb6c2dc88590a3e 0x20d407082170fe6 0x2f543ed88690b76 0x2f72106c2110ea6) (w 0x20d41068825090a 0x21a42e388690b76 0x8d2106c51f0426 0x83442185bb08de))) (q (q (w 0x147c10988690b8e 0x8462508bda841b 0x834109c5bb106a 0x25c4102420d90d2) (w 0x150c4e7885917c2 0x200c43082730a56 0x1f04434851f03ce 0x10c45ee4205841a)) (q (w 0xa842ae855f0b3e 0x8ac1068231042e 0x2f944348211040a 0x8164348bc510d2) (w 0x8142ae855f0b41 0x832108c5ff041b 0xb6c49c42178be2 0x21b410887f30457))))) (q (q (q (q (w 0x2f6c2de87db042e 0x221c59d420d841a 0x85e30886428423 0x126c4dd423196d2) (w 0x1d4c56c8842846b 0xe7c3c9836d06e6 0x1cbc36880710d1e 0x1f042038431119a)) (q (w 0x273c2a685a50692 0x14ac102855d0abe 0x384481423d841a 0x8342a687c08543) (w 0x1b2c5f08be4863f 0x20d41a4839b0d12 0x14ac42183730b76 0x14dc43089cf063e))) (q (q (w 0x101c106854310b2 0x8142ae855f0b4a 0x16f411e87da840b 0x20d45e5884f08de) (w 0x14dc43082050b76 0x84c106854310b2 0x83607d8144840b 0x82a109c1cd0555)) (q (w 0x10fa11ec3231246 0x3445d1431f8692 0xf1e4dd85d8873f 0x17621e4c2a30555) (w 0x240a1e5c4bd0ae6 0x5ca25ec0e10692 0x88c37041738476 0x72413c820a8447)))) (q (q (q (w 0x105e32e84168a3f 0x73e0e783510a09 0xe922aec4c90775 0x21a21d2c40f07a2) (w 0xbec52c4205840a 0x157e21684f0881f 0x171608781150c25 0xb122f1c19b16b9)) (q (w 0x17ec2f642c58546 0x197601584448c87 0x1692370c0930eb1 0x21c57b472f8862) (w 0x96412e85108ea7 0x8360d0820c84b3 0x4ca288c0e70c15 0x11323acc05f022a))) (q (q (w 0x1dce2e2861306f6 0x2ab23e0c34f147d 0x1f6e264844907da 0x17522f6c5f70bd9) (w 0x95c0f747f38aca 0xaca0f7c2070416 0xaca401c1cd05b2 0x1fca412c2d703a2)) (q (w 0x17dc523483585ba 0xafc0e18a089087 0xbc4471484f840a 0xd2c1b78ba290b3) (w 0x21a652b865490c3 0x8da436c1f90a49 0xafc183830b0386 0x7ba491c205057a)))))) (q (q (q (q (q (w 0xb5c159463f8c7e 0x17341814971838e 0x172e2e583ba8607 0x29ba2e6c23f0415) (w 0x68c0dd49cf8a6a 0x12a424e8694947f 0xf2616a83c8948f 0x295e17c82fd0ca9)) (q (w 0xd5621f83d106a9 0xd161a2837510c1 0xaea430c1190899 0xa943094a598386) (w 0x2ac62bf8bcc94df 0x2bde1ba80630741 0xc22430c37510c1 0x81411b4309840a))) (q (q (w 0x25261028948846f 0xb9249ac2051269 0x8144d642e5840a 0x25661028958935b) (w 0x27724e6c2051399 0x81447349dd840a 0x23d610288f491cf 0x28224d8c2051361)) (q (w 0x8143fd4a09840a 0x2e102800a8ff7 0x42408c2051021 0x81400a4011840a) (w 0x2a3e1028a8e802b 0x2a72545c2051515 0x8145664a9d840a 0x25161028944959b)))) (q (q (q (w 0x29e252dc20514b5 0x8145b74a79840a 0x232610288c896bb 0x2eda4dac2051369) (w 0x81435c4b6f840a 0xb9617282b4840b 0x1ae60d081af0ed5 0x3a25bcc00b0d89)) (q (w 0xb925c7c33d0232 0x70c4f542e583ba 0xccc1778308976f 0xcc25e1c29b0662) (w 0x153c4df4bc5861a 0x445bc4bcb8126 0x76c5a64b79802a 0x543374bcd8a8e))) (q (q (w 0xc1c4644bd18016 0x140a464c333065a 0x2e0411b4bd589f6 0x1145b44b819412) (w 0x2f6604f803696d3 0xb5e16882d70cad 0x2f6e3a580e10fa5 0x2f2a370c4870dc1)) (q (w 0x13ec2824bcb890e 0x1cd4072873c97bb 0x69c3904be388a6 0x21662e0885897cb) (w 0x2fa60eb82910431 0x26660e18999057d 0x12c15d8be911e9 0x23d449a88da97d3))))) (q (q (q (q (w 0x62438c48db8626 0x24c24381468e33 0x2f0e2fd8bc297d7 0x4d25f6c4bb0fa5) (w 0x3dc35d4bef80ba 0x44c5834bf181da 0x2f0e0d48bc297e7 0x2fd615a81d71245)) (q (w 0xcac140828d1701 0xffc2f34b81861a 0x2fde1c983fd07ff 0x1f4c3e3877f1785) (w 0x10ac2a785a69787 0x2fee010835497f3 0x2ff60d181ad0e35 0x8da5e8c01117a1))) (q (q (w 0x44c3a24bff860e 0x2ffe1858bfe9803 0x2ee2601c56112dd 0x37c3094bb98696) (w 0x9742bd4c0581a6 0x1b2c27d87c08af7 0x301e20e84f48f83 0x291a604c6031289)) (q (w 0x10fc06b80e70c16 0xdcc4e284489817 0x2eac0f2821a938b 0x303e20d858e981b) (w 0x30221e7c3cf0735 0xa044d64c118352 0x1dd2464c8c9139a 0x30562448c138956)))) (q (q (q (w 0x305e3bf85bd0f49 0x306659d88b31381 0x149260dc9530f99 0x307629f8b8d971a) (w 0x1d5260fc6890741 0xb32610c77501b6 0x75c40a82370196 0x7cc49a82b510ea)) (q (w 0x236c15e82bb03e2 0x30962de8c2390de 0x68c2448b030ffd 0x22644598b3a984f) (w 0x22ce1ca87d70ec6 0x14fc60e89b90a49 0x30a622383951166 0x30a2615c4851169))) (q (q (w 0x179c3ea82b70ae2 0x10cc08585b90bd6 0x1f742f98c2b0f9a 0x68c24481449853) (w 0x1f5c0f38c18985b 0x1cf408986a9057e 0x1f546148c2f985a 0x17cc61587cd0b72)) (q (w 0x305c61287dd0fbe 0x30945f64c318866 0x30ce2588c171862 0xaec10c824711e9) (w 0x30de2fb85ea986b 0xafa61cc5bd1825 0x51c2e38c3b842a 0x33c2f984891852))))))) (q (q (q (q (q (q (w 0x1f7c5f68be30fba 0x12c42668c331872 0x2f744314bed819e 0x1aa41a8801d0d96) (w 0x42c0898b8f0e1e 0x216c2198a11074e 0x2e3e2e481610b82 0x51a619c10b1421)) (q (w 0xd244e2805b182a 0x1aa44318beb104e 0x170442d84331866 0x30542518850982b) (w 0x2fb45c787751842 0x10cc5084b8f819e 0x2e3a61ec10b182b 0x1d8c2244b8f8b7a))) (q (q (w 0x21dc3888953124a 0x30f435482bd05ee 0x2e3c3ee8bed0866 0x310629f88ba987f) (w 0x30fc621c4a10fa5 0xd6c1d84b8f971e 0x309461c43b18842 0x85c5714c25819e)) (q (w 0x30644e2825b00c2 0x31043e487d71166 0x2afc39e80d301be 0x7f4219810b184e) (w 0x10cc61787cd0fba 0x25ac3e687dd019e 0x16e42f987d51856 0x1f7c3ee80cf1862)))) (q (q (q (w 0x2fb45c78c251886 0x122459b47c9982e 0x310c5f187dd0be6 0x2e3c61287df0f92) (w 0x2d6c09447c9982e 0xaec0f881f3046e 0x1ad438a887705ee 0x248c085871d10f2)) (q (w 0xbb415a887503ae 0x1fd460988b3888e 0x305c2de84cd019e 0x6a430088c8957f) (w 0x1f1c5adcc4315c7 0x6bc0df87fe971f 0x1f4a0dfcb1b0912 0x1d745f181bf0946))) (q (q (w 0x1f743e38b8f037f 0x128e0678c17157e 0x27ac38e81f105c9 0x308c3fa8c2111c2) (w 0xb962de80cf10de 0x6fc3ef84a11785 0x128c17287dd0f8e 0x6fe0678c170f92)) (q (w 0x133402d83491389 0x68c0de8141104e 0x218c2e0885b0866 0x128442841bd8d52) (w 0x10cc61981bd05cb 0x128e0898a10837b 0x10cc0de87c98eaa 0x7cc61e82be837b))))) (q (q (q (q (w 0x6f40798103102a 0x2afe4698814837b 0xafa0dec1bd1825 0x40c40a81f317d2) (w 0x21bc3d28c2301e6 0x29620decc13037a 0x47c0834b1b862a 0x6f2083c0c9000a)) (q (w 0x133445941bd8b7a 0x209a459c7a51846 0x22e421f83491222 0x21bc26688790d5e) (w 0x20540f9804b13d6 0x10cc08588b301e6 0xbb42e0885b10ea 0x2fd40798abe9167))) (q (q (w 0x1fd417688751166 0x30e40de81bf0b7a 0x17cc615896a837b 0x128445c87d3087e) (w 0x16e421988790d5e 0x12ec61487d285db 0x42c3ee82ed0962 0x6f40df8c3d0fbe)) (q (w 0x1ac63588a1285db 0x26da176c2ed057d 0x310a352c7d50d4a 0x16e435287cd12a6) (w 0x79c0df87d70fba 0x6fe0de82ed03ea 0xbb63e3877f16b5 0xbb4352c4ab0eb9)))) (q (q (q (w 0x6f60de87dd037e 0x17dc0dfc43109f1 0x15344e542ed834e 0xad2459c48910eb) (w 0x2cc2488c0f9126a 0x1a2a4dbc393077a 0xdcc54b839b0ae2 0x307400281e48d17)) (q (w 0x2afe10e821f048a 0x4d23a1c743043d 0x2a3409a497792ee 0x134c26c86fc951b) (w 0x2d6e2dc88549663 0x2522521c0911485 0x2e3e4d682ef0b0e 0x1ab435788b91261))) (q (q (w 0x13ec1a484331676 0x10fc15485049263 0x2f0e45c86cb0b6e 0xeec0e281b90c45) (w 0x2adc0f3821917d3 0xe6c4e0804500b6 0x2f0c34486d70742 0x13ec254849d1262)) (q (w 0x209c431834906e6 0x10cc2a7853b0b3a 0x8725f6c813037a 0x16c55b81e717d2) (w 0xe841cd89c1008a 0xdcc5e186890dae 0x6f421984fb1262 0x305443740458692)))))) (q (q (q (q (q (w 0x42c3544be98bee 0x1144318be917eb 0x204c41384a9093a 0x17dc43785c917da) (w 0xacc27f8abc97d3 0x1adc357861f1116 0x157449944ff85b6 0x2f0c3878a128abb)) (q (w 0x21bc2e481bd0866 0x12742ae493389f6 0x38408a85c509fe 0xd441a78bcb0eaa) (w 0x10cc60a89330686 0x21bc2e48813037a 0x2d540d18c1289ff 0x218c5fa8c148abb))) (q (q (w 0x2fa4437885b09fe 0x52227fc5f710b6 0x24c0d18b030e3a 0x24ce41384e51146) (w 0xed41dc83f50725 0x13241bc8af2876b 0x13fe2fe84fe87eb 0x1c4435489250df1)) (q (w 0x28442668a130216 0x1c7237cc433104e 0x1f2437c855d0e06 0x13fe50284ff0866) (w 0x1be621984a310dd 0x3072381c4210df9 0x17f427f47c983ea 0xd7c5a383b489ff)))) (q (q (q (w 0x152438e811f03be 0x2704431435f8126 0xb922a4c1e703ea 0x28444294a0589fe) (w 0x17c421984a116ab 0x2f2e50284ff0216 0x24c0a388d317e1 0x1dac022881d114a)) (q (w 0xcf425484ab093a 0x1aa42e4884b0256 0x1534250884910a6 0x17c45e58a0509fe) (w 0x294415948d3940a 0x17c425188529797 0x1d2c27f8a050866 0x16e425088d309fe))) (q (q (w 0x180c3fa44ff940a 0x17fc3f548d390a2 0x13fe27f88d30bfa 0x234e254849d119d) (w 0x13fa200c4010df9 0x88c2b344ff8942 0xdbc1a28c0a8447 0x127445c89250892)) (q (w 0x45c08c870f0e22 0xd165088a13099a 0x10cc619855d104e 0x157642881bd1026) (w 0x24c4280c5cf0a01 0x1abc36584fb0692 0x145a498c4331676 0x8740f382b713f6))))) (q (q (q (q (w 0x24c442d854703be 0xdcc59d86b30db6 0x42c21987fb10c6 0x145e38e8087037a) (w 0x153c370878f0725 0x2294413835f0ff6 0x214427f84470a2e 0x21c08f855d10de)) (q (w 0xd7e3fa87550e3a 0x151c0e2862310b5 0x20540f98b9b0432 0x1d4c0a080cf01da) (w 0x218c25587750346 0x282414884330ff6 0x1b542a445178f4a 0x10941b245498692))) (q (q (w 0x216c2b58bcd0b52 0x218c10a83730a92 0x16c04386a9057e 0x282421d82910a2e) (w 0x157443783950f4a 0x145e27f88510fea 0x1fec2a4cb410725 0x24c148854f0dc2)) (q (w 0x209c4998beb0212 0x10ec1af8a090a2e 0x1e9427f82a7088e 0x15744378851037a) (w 0x21ba1afc7f50eaa 0x182c52b45178456 0xd7e250835e8abb 0x218a251c4330945)))) (q (q (q (w 0x221c42d8b3b1016 0x4c4316862b097a 0x1dd41768731032e 0x38416d84330956) (w 0x4ac2238395091e 0x1be40de81130876 0x104c05b42ed90a2 0x1cc4020803d013a)) (q (w 0x182c312869f104a 0x291c30d8681034e 0x12c4265844d1086 0xab40108893054a) (w 0x240c44386270566 0x18c4254849d11d2 0x614098862d0c56 0x111c21d84ab0eea))) (q (q (w 0x4ac16d88130866 0xbb4089885101c2 0x1fd41af86f9037a 0x302460940218942) (w 0xb943aa81af0f4a 0x60c398403d8042 0x6a427c843114ee 0x44c26684ab0eea)) (q (w 0xe5424780e110de 0x27621d812b088e 0x242405bc1a91825 0x2760de82e5013a) (w 0x1c542f082f70661 0x44c26688790d6a 0x172425587750352 0xcba176c29b10de)))))))) (q (q (q (q (q (q (q (w 0x1e944d688430bca 0x111c21d8c130b0e 0xbb405b829b0256 0xbb614d8bf90ae2) (w 0xb921afc4230b51 0x13fc04e882705da 0xc72010c03d0042 0x1aa43a7403d9506)) (q (w 0x12a424e810b008a 0x1cfc3a687451422 0x2762e48433067a 0x44c2668ae50d45) (w 0x38421984a31366 0x1b9a04ec1bd013a 0xb6c08981850542 0x1d5c3fb87a101c2))) (q (q (w 0x6f42dc8c2b013a 0x84459854d09fe 0x1143658500813b 0x13ec254849d127e) (w 0x1d343a2874f0692 0x10cc2dc8c2b0596 0x84459854d09fe 0x4c2176c09d067a)) (q (w 0x12f43168413830a 0x2cea2f2c2db01c2 0x17945ad81851632 0x179608980e10866) (w 0xab41a882a50ee5 0x23a448188870776 0x18ac254849d0996 0x6140988a770c5a)))) (q (q (q (w 0x207c410861b8226 0x10cc16d85e50ff2 0x1fba2f2c1bd01c2 0x44c3f687e51262) (w 0x16e461582cb0bca 0x8404e84ff037a 0x1584477409d85da 0x2afa176c4fb0d16)) (q (w 0x14fc0fa87c913e2 0x127402245e58b72 0x1724115884b0952 0x214a022c1bd067a) (w 0x11602286238942 0x2f0a312c4a11095 0x13ec49f86cb0a02 0xd242f280450c4a))) (q (q (w 0xa9c2198447072a 0x8427f854d037a 0x140625088a4808b 0x842a685c7008a) (w 0x1284424404589fe 0x11601085b9008a 0x114312c4a10fd5 0x15345784045813a)) (q (w 0x13fc0108447072a 0x10cc30d46278256 0x128440282db01c2 0x42c5aa461b837a) (w 0xc4447346818d52 0xea45a3821f0d02 0x212c0fa88bb0576 0x20742a888b50c36))))) (q (q (q (q (w 0x8427f84330c4e 0x16e425088490942 0x27402286250042 0x212c459874e808b) (w 0x6bc61d8148813b 0x1cd230dcb250912 0x1ce457186278956 0x186e498810b0c36)) (q (w 0x1e5435c88c90ed5 0x186e30d874b0956 0x272340c8a5166d 0x1a041ca861b0bca) (w 0x252204ec2a7088e 0x2740de461b84de 0x276010804509fe 0x1a060d089ad0665))) (q (q (w 0x243204ec4a10139 0x1a2e2d38949075a 0x17943ce8ae30edd 0xcc4112861a8d3f) (w 0x86a30dc1a9136a 0x1a7a0e0c1c10386 0x171c24682a70956 0xe5421d84470a9a)) (q (w 0x23fc2a682ed0256 0x10fc353868d0d46 0x13fc07084330692 0x6f404e8021008a) (w 0x27f420e858e85db 0x1d9234fc5a10b52 0x207430d86d58956 0x186e2a6829b0382)))) (q (q (q (w 0x7d445d83a9043d 0x153414d85c70dc3 0x280c555812e8dcf 0x5e402d81e70226) (w 0x93c4d882210436 0x106c2d4856f04a6 0x13f42eb858f077a 0x15c414d81c101c2)) (q (w 0x26b43b546f99096 0x1be44298b810956 0x704095844713fa 0x15342e3868b0dce) (w 0x186c61584fd0536 0x13f4010804509fe 0x128417681bd013a 0x2b8c255876c813b))) (q (q (w 0x1142dc88490f32 0x86250809d0042 0x1161bd83791745 0x282204ec2b70bd5) (w 0x2fec15942ed8216 0x13f647488b91206 0x104a27fc0910441 0x122c46344138226)) (q (w 0x14dc2a188548c37 0x165e2cb8a8e8d17 0x16a2373c19912cd 0x16cc47846f9885e) (w 0xcde19b8bb88ea7 0x44c266817b14ed 0x18342d540db81b6 0x1984099460d8576)))))) (q (q (q (q (q (w 0x1fee60d87d28ff3 0xd52405c50b10b5 0x7021aac741054a 0x7c460641c18536) (w 0x209633082b28e83 0x210e29b8539104d 0xacc33386330825 0x2a1a464c0e1118f)) (q (w 0x56424c45798af2 0x23be2978bd491cf 0x230c4bd49318d9e 0x176417d89ba9267) (w 0x79c48b493f8bba 0x1c9c1d0494980b6 0x28ec0a88a2892cf 0x1b40cb8a5282a3))) (q (q (w 0x27ee02f8134936b 0x281624481a309f1 0x253251dc1c70555 0x125c0af49339266) (w 0x23a44bd82ac82bf 0xc6c3388673112a 0x294e07d8b60892f 0x2332541c46b15a5)) (q (w 0x10d45ca48cd8a5e 0x2aae2998be0951f 0x2422074c33d01d1 0x2410249098bf2) (w 0xdfe19c837e840b 0x112370c5410dc1 0x8943a040458672 0x2afe2968b668e83)))) (q (q (q (w 0x2b2572c5f9171d 0x14b454b40ad82fa 0x8160d58204952f 0x106e20d85890b4d) (w 0x4da1b2c3650a15 0x19922c4c19700de 0x11428a49319262 0x2d561a889029633)) (q (w 0xaba5adc1850ea9 0x2e7c0a24b618396 0x24ce499831c96cf 0x25de036819712ed) (w 0x1f325c0c6f50c91 0x1dba5c7c76501ca 0x44c50740e581ca 0x24f41b68524941f))) (q (q (w 0x68c084493d910e 0x80610083228213 0x26225cac3011265 0x18b42094989839a) (w 0x224644881309737 0xa940878a51055d 0x10dc0878890855f 0x1bc647486f0821f)) (q (w 0x7ba5dcc5830b4d 0x4140b741ef8396 0xfdc0604bc3813e 0x1f2402b88ba87ef) (w 0x93c0f247c98a7e 0x8da45dc21b1756 0x104c3fa426384c6 0x2f564618322979b))))) (q (q (q (q (w 0xbdc2b889810a4d 0x24f42d6887d0bb2 0x149e44a88870972 0xab200dc01b0a09) (w 0x3d440a45058546 0x260613e820a927b 0xce619c833b0891 0x23043c183ed0dd1)) (q (w 0xdd443f433b889e 0x182431f43ed80c2 0x18fe08a89fa8c13 0x21f21f6c11507d9) (w 0xcec460844b04ba 0x298a19dc887112a 0xbee191831d05f6 0x137a374c9a103c9))) (q (q (w 0x2ea26fc3bd077e 0xae1b380310056 0xcf4302862901d5 0x182c08c87828063) (w 0x734325821281d7 0x1bd417582b28c0b 0x192e5ff82bc8c53 0x1bea48fc91f0565)) (q (w 0xa941a949fb8072 0x224c1564be18566 0x18b431588e9110e 0x44c06c8be98262) (w 0x1cc4037882697d7 0xaf40f38b6297db 0x221c4494b638576 0x29445d44bf58c56)))) (q (q (q (w 0x9fa0c9c0d90326 0x209409b427f84ae 0x294616c80d9104b 0x22d230cc6190745) (w 0xb2c3ce447f88fe 0x2c5e58b82b297f3 0x209a5fdc4d313e5 0x5ec4484c099782)) (q (w 0x277c4e04891899a 0xdcc44388ff089e 0x302e0898be893bf 0x29460c881cd14a1) (w 0x2f9a606c58f0b49 0x9d41904be7899a 0x26060388980982f 0x1daa60bc2ff182d))) (q (q (w 0x6ac1984c1982fe 0x1e0c08b80ea9837 0x84c5f086f481d7 0x19c2e24be1839a) (w 0x308603389948b8b 0x225444386f309cd 0xd4e1a98ba88de7 0x177a2bdc57b0bb1)) (q (w 0x2a5c42f45d9860a 0x96c2be4c238aae 0x308c54b89c10ca6 0x37406886128afb) (w 0x26540e9801a8ca7 0x1e6e361879a8037 0xe9c26685ad10e1 0xeba1d3c895110e))))))) (q (q (q (q (q (q (w 0x2e0a611c3b9009e 0x3440874b8385b2 0x85e10b8b68821f 0x113a548c0691521) (w 0x2ba2612c11506f6 0x286c1184437886e 0x69c2af423186e6 0x286e18382cc8abf)) (q (w 0x8c644388ff0461 0x45402f837b10fd 0x277c17b891880bf 0x246c10c491996c6) (w 0x27c0ee89110506 0xa0e046819f0012 0x2ba618685f9170d 0xcaa613c1a709e9))) (q (q (w 0x15042924c29935a 0xb6c4ab4541870a 0x30be23b846092af 0xd2451785b511e1) (w 0x215a618c1cd0a66 0x12844194c398b72 0x254c28d4c3b8b76 0x171c2f3845b1656)) (q (w 0x146e23784d70be6 0x219c28d8c3b1099 0x219a435c86b1082 0x1fc261dc84d1876) (w 0x16f43ec8abd0bfe 0x15542ef870f1116 0x2d4c17b85570ab6 0x25a623b812312d2)))) (q (q (q (w 0x11842f483fd1609 0x25a42e3851d08be 0x48c15f84770246 0x11bc433451d90ce) (w 0x17f445a87be8bd3 0xe1442f850f0a5e 0xdb423785590aae 0x258c43a87be8a1f)) (q (w 0x2bfa2acc3491256 0xb6c3ec485f8352 0x143c41149638b7a 0x1bfc38288ff0ab2) (w 0x217c3f88963144a 0x11bc1b684ab0ee2 0x20cc61c846f08b6 0x14743a888670b76))) (q (q (w 0x1dc2287c84110d6 0x73425587bf15c6 0x1e7c2de87d902a2 0x614180895682a3) (w 0x215c29581508ab3 0x15643f885c70b72 0x16ec41985bd0fb2 0x1d442fe855b0aaa)) (q (w 0x143c25885e910ce 0x546420886b0a3a 0x73444c89011451 0x30ea287c5570a5e) (w 0x374305415182a2 0x10405a8695025e 0x220c21b84e707d2 0x2494361804182ee))))) (q (q (q (q (w 0x1c5439486350c76 0x126c4ee87170e22 0x172425287670bba 0x20e40898187094e) (w 0xc34185830716fa 0x1ff441982bd05ee 0x1ca205ac82b0f1a 0x1b0c252849b0082)) (q (w 0x277431a863b124a 0x1c5c3888715030e 0xc1c25385dd0ece 0x1ff441982f70616) (w 0x1062e484b90f1a 0xf8c0228bef06fd 0x2494361888309ce 0x1c5c38887150c6a))) (q (q (w 0x25042ea41779066 0x11417085651106 0x15c410188311376 0x1ca40bb8b890606) (w 0x5e40d284a50936 0x3640688767128a 0x1e343fe883301ba 0x16f43e78ac31142)) (q (w 0x12e42ff85b9105e 0xa6c61441778b92 0xb3454e437f83e2 0x32c5f482cf0656) (w 0x1d9c4a281790252 0xaec02a8177094e 0x20ac3c684b90082 0x16f43e780b50216)))) (q (q (q (w 0x5de2ff8ac31142 0x137c0da836b1485 0x16ac1bf89091342 0x16142c380550726) (w 0xc34515832713d6 0x2d40bb88390596 0x228441687cf0b72 0x254c2de84730916)) (q (w 0x1e343f385ff1586 0xc20bbc54b072a 0x182c34a8a47093e 0x153456b436b867a) (w 0x115c4dc838e89bf 0x148c29282bf0b02 0xb240b2815a88af 0x2cac1c841658196))) (q (q (w 0x43408886128593 0xa9427e451d8776 0x60c39144fd8b6a 0x164160455b830a) (w 0x17a62698a2a8b03 0x1dc6394806f1031 0x116a3ecc1131121 0x95c105485f8702)) (q (w 0x95e0e68073122e 0x217a435c349146d 0x1eca42fc4d508da 0x1062448c9790e4e) (w 0x90a20cc46d09aa 0x135458a424380da 0x255e2128bb09283 0x14824b1c07314bd)))))) (q (q (q (q (q (w 0xcfa1c5c58b0716 0x8f22c5c127024a 0x8f60cd827905ba 0x10bc4b4c2970185) (w 0x273c02c8ab092f3 0x26861708a3a80b3 0x2cca4eec1250199 0x20e2512c4bd0ce6)) (q (w 0x16c5ab4a298596 0x7de0fb82be946f 0x2b0c51dc22b0fcd 0x28a42de87cf0a6e) (w 0x20b2521c9e5105a 0x16f43e789e50456 0x129c3b34a5f9452 0x192c14a86811563))) (q (q (w 0x7dc52f87e70bfe 0x7de4f2882d0f1a 0x28ec52fc5ff1289 0x7dc09d84a70ece) (w 0x28a44f2882d1486 0x4ee2de87cf0f1a 0x113c35a87151425 0x28cc2be41f78976)) (q (w 0x14b427d83470936 0x1af40fb85b9105e 0x1acc44386cb0db6 0x12ec0c6844f0d5e) (w 0x1224450882d06e6 0x20ac085812b0ffa 0x7de09d88310246 0x27e410582f71531)))) (q (q (q (w 0x17c42dc882f039a 0x62413e8a071072 0x20440c85310e52 0x52c4ed87b500b6) (w 0x4ec418878d1606 0x46c34981231056 0xb6c08f876714a6 0x28a62de87cf03ee)) (q (w 0x171c417891913b1 0x24e441c85f10b72 0x5e40d1882d0976 0x1d9c0fb82db1452) (w 0x4ec41885bd0f9e 0x82a0fbc1231056 0x28a613e80711532 0x6b404080a112d1))) (q (q (w 0x20b451487290862 0x27e417b88f5094e 0x1ed429589d9039a 0x1a4c3c684df0b8e) (w 0x1f3c16c811b023e 0x17c40fb817f0b7a 0x20b24b4c5b9105e 0x25a42448a33894e)) (q (w 0x19ec5c1496983ee 0x28ee1808a130e2e 0x1f3c0fb89691072 0x7de091882b0b7a) (w 0x19a42b9814f0c1d 0x145444c834703d2 0x197c33288ff0d9e 0x13ec17185c90426))))) (q (q (q (q (w 0x2ecc57a8450829f 0x2ffc11c814f0b6a 0x7342d5860705ee 0xb8c41782f509f6) (w 0x14ac2a187b51362 0x2c9445981af0ece 0x1e3441987fd1822 0x47c34980190216)) (q (w 0xdcc3f385ff0236 0x20c40fb81771032 0x13342de87cf0276 0x297a0a7c1231056) (w 0x53c51944518342 0x7dc3f384510ece 0x24242d5414f8f1a 0x181e18689b105ea))) (q (q (w 0x181c47c84bb16c5 0x20e42dc830d105e 0x4ec41885bd029e 0x20642ff81231056) (w 0x7dc3f3845102ee 0x1044497414f8f1a 0x1e342288ab083ef 0x16e448c882e8c1f)) (q (w 0x183c3f382db031a 0x1f3c09d88310976 0x24e441c460f8b7a 0x2b4408489c891f3) (w 0xaf415f826703f6 0x23e2084c4891166 0x5dc2e382db0be2 0x183c40c88a113b2)))) (q (q (q (w 0x42441687cf0256 0x5de2de813b029e 0x183e3f3822b1071 0x2e74415813b138d) (w 0x183a47cc12b02ee 0x23e42a684df1586 0x4244168177173a 0x16f43e7812b029e)) (q (w 0x19fc35e413b8276 0x113a0a7cae70976 0x5de443899d13d2 0x3043c78051043d) (w 0xa7421881a70a9a 0x1cc3b887670f6a 0x18ac5948b0700b6 0x20bc296839502ee))) (q (q (w 0x4ec3a385f306e6 0x1b7c3b889ae82ef 0x270406c81790362 0x30440f387670c0e) (w 0xa9c0bb87e713d6 0x1d1c41783950f1a 0x5de2f9850d0276 0xd1c59d84950af9)) (q (w 0xf94365888711fe 0x4d430c862d0c56 0x14b427d850d10fe 0x16f43e743e586e6) (w 0x1d1c0898177092b 0x26b419641778276 0x16f42f246078352 0x19fe16588308c1f)))))))))) (q (q (q (q (w 0x137c3da417782ee 0x4ec2238395091a 0x20b433f837312be 0x5de09d874702ee) (w 0x1d1c0cd82db1231 0x10226fc4b90276 0x17fc05a8b630216 0x16f43e784df0fce)) (q (w 0x4ec3a38447105e 0x1060bb88390972 0x1c5c08981871511 0x2d625c82f710ee) (w 0x9741618347119d 0x84c4d085b1086a 0x112c46085dd06de 0x221c44a844f1126))) (q (q (w 0x192432388e90d96 0xaf40f3810b122e 0x20cc3fe80b50576 0x17242de87cf0972) (w 0x14cc09d874700e6 0xe542de85e50f6a 0x10441c8831088e 0x2592020c177105e)) (q (w 0x12c455640b5832e 0x2d3c32342c38ae2 0x187c3668604868f 0x158455e87090e0a) (w 0x9f439484310b52 0x7341a3820b04e6 0x14dc2fe82db0b92 0x247c48b43478f9e)))) (q (q (q (w 0x1d9c0f380d905c6 0x14dc60889e308ae 0x1f3c0e683470fce 0x20e41ca878d0b7a) (w 0x4ec3a3807302ee 0x20bc2998041105a 0x23bc2b88a1c868f 0x1b3c54b820b148a)) (q (w 0x199447f864d0d1a 0x36417182b30cbe 0xdcc2998073039a 0x1d1c4178767092a) (w 0x20b430083471062 0x1e34608813b0082 0x1f9a21ac041105a 0x20c41b9843517ce))) (q (q (w 0x4ec3a38073068e 0x2d1a1a3c1771072 0x65c09a44358a7e 0xa743f387290ee2) (w 0x22ec2d044958536 0x79c2b8862b092a 0x2bcc4ef85fd0a9a 0xdcc08984cd16e6)) (w 0x1d1c417839509f6 0x20b40bb88390276 0x16f41a387b50082 0x83)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,7221231096757792477544315527307269),(16,761166618121920597),(17,128450877253388956818538501),(21,564563529583925776382690467982),(23,125355601207437),(24,25388475337673277540712452),(26,108312969494662),(30,19647332235236435579535368),(31,10551960982613844508679),(32,616563056157725329007506522185),(34,262474421489161483201370275844),(40,13825794191),(44,140203236565127),(47,31133308234798268361678855),(58,178283314408939000453610389508),(60,8560262138234951311495),(66,62871559003799854209179781),(78,1153061707238924439),(86,47522051017484428944849675546773340177),(90,11806208974137992618001),(91,1117016415599337557),(109,572004987136352281),(114,8486204891529061244949),(116,15717068780757343856017412),(117,119998505593084561551015940),(131,954848893044170887),(132,75264118786711048990957718),(135,3468379728164182761491),(157,136903425990740),(167,257522661590274381332865359910),(168,876630),(171,986374640124461203),(175,122608030015634),(178,103914654621847),(185,4237626167425694378096510758657176719948038148),(192,85771571437601),(201,250093206342352544623625445398),(220,15089819494550180372486),(221,1153045213155164313),(222,761165517469425716),(223,1153045214161797265),(224,127556302217379),(231,107598235323386772274356229),(234,10773348923201055662084),(240,99517413433477),(241,1026915284316102793),(242,1026919682631049348),(246,32038674249289998237229062),(247,6004321182859828933574743132520453),(251,257520848090801439051752808456),(253,1035923583082487942),(256,96717939678192776861974537),(257,1121527164670107745),(258,58337533764408135539343493),(262,7969952812676565639318),(264,15237474523479968129046),(265,11363649245956354228265),(267,487301631484059930168359169164893738811396),(273,32947139744644019507281964),(277,69825498456117),(280,562163752206666397268494687682025301786628),(282,314470321470447065917869735980),(283,102266259734690),(285,14021128834667986165805),(286,257520847020764166044382339080),(289,1261030437330010129),(299,732891939054826197901163962393),(300,13208337187768711503919),(303,126941269622481847775969294),(304,1035932379779498137),(305,860289795288826018),(319,32038895664264827327799312),(321,6678482549341814923397),(336,15384967400829514850329),(343,26296092093637178211598355),(353,210022761750655),(354,126035017979635242799374362),(356,69521425955105635424600263),(357,17114800359),(363,14905446628856040955950),(370,16644833365),(373,118761550553109),(374,140199276593175),(377,105565801316527),(378,103915929854108),(381,1000352270494106844473351020576),(385,210015244501051),(388,1148524020670759074),(399,12544240880419607224340),(402,10330559516384411435016),(403,1148554810150625470),(410,80273342496835),(411,262470492295739760873408970758),(412,188022797295683),(413,8376949633909195151592244694401028),(414,548888),(415,887298196832829572),(416,896305396087570564),(418,2576128489249363536905600749805621),(419,75264044941119233077092393),(425,419244659253953566905695262797196106547206),(426,56494218272293882079840806851290644484),(431,9445795942808457650352),(433,1026937276964864197),(434,584377824689800799288105926788),(435,1026932878649892996),(436,1026937276696404100),(437,262466865185996300688509943812),(446,12027664488512367419398),(447,77378373754325568209567901),(453,1148545463832207567),(455,963883583378350214),(456,1035941177416278150),(457,1035945575865442438),(459,115758447712288025130352676),(463,17614096554156082120614521895129235460),(466,12101532540046194319368),(467,15237582618667453587521),(472,68010047270111171421732997),(474,574473699433001609407595872390),(477,15053020595190753755202),(480,11363649245956354154516),(481,932334193106534532),(483,63473212966837899587181743815665336364),(484,169328750534692),(485,14093884496543895789647),(487,12101532529050809581636),(489,484579372508127609298420768501293839138852),(492,1153052362061488304),(498,20937430271891785886033951411335774216),(502,3468379739159299039239),(505,128452427041132916653998094),(506,314470019275912684101796749334),(507,67405252188283597323616392),(508,1144045712428376238),(511,1153061707239252167),(512,1117012568047149199),(519,1720444884026400827),(521,1261055728781828116),(522,262470492148165809933201719312),(523,262472305868950137102397882384),(524,9445746393866841956512),(525,9445777914665784180911),(538,1121523312151003272),(539,1540282755445891091),(540,14757800630218742456338),(552,1121502420960256153),(553,810733700538114069),(555,1044962121707225254),(558,1013431976379072665),(575,1153058408100339881),(585,1837528577726857282),(587,314465182133603519358027825172),(593,572004987136647193),(599,262472305868963647901279993884),(601,122408425186410819356295234),(606,126034243319974085320417305),(638,69288037731720674820661510648021286918),(639,8560194570494699405457),(640,119302716456984),(642,1387141674538803220),(643,1153045214162182304),(644,13134550210372348387364),(647,3948067158065498464297),(648,119989023840511190087385094),(651,1144050651304042549),(653,140204444491991),(654,262470492037476332790977060868),(655,89464348029149190027550728),(659,124830151204883445431672919),(672,1040449724912836774),(676,5192928278081047176273927941259398),(681,9150634525732254580777),(684,4686022493254755721241),(685,105562780213273),(686,262463238002884740209226858500),(687,8302034751047320445073),(691,1639370194458083372),(695,130307430383788),(700,314465182650125865319953457184),(701,945896811412547758550583722047),(702,487322567291501352247799435107966036549698),(704,109414158876807),(708,10330505479785952739345),(709,968382232652865668),(711,1144045712428351662),(715,1148546011037573282),(725,126456589303976),(731,1878068121400131634),(738,123615875086324775648419849),(741,123315119627687931564097602),(742,89464532510089730620424200),(744,1585320401457250329),(748,1720444884026638383),(753,11806353092076257058841),(756,1153061707440677057),(758,1148548761964495038),(771,77379554359468629844836509),(772,49183545467200383874201322732220628996),(773,1787965337157812228),(774,9445768899769209946280),(775,1121523315171197097),(776,1823994134176776196),(777,1842008532686258180),(778,62870636653085369849487502),(779,29319919505397767626555414),(780,257515709381291294091886379016),(781,140754200109209),(782,116559507628072),(783,3547445),(784,89464237222577360865640473),(785,139653010145365),(786,123158187909184),(787,85772108210200),(788,69292256797301140698157940413340917796),(791,3449113),(793,3514649),(794,3547417),(796,3383583),(797,3547423),(798,3252517),(799,10330568516987066195975),(800,3252519),(801,9408911458013143376062),(802,3350823),(805,106114416132246),(806,3481897),(808,3547433),(809,15089733919008555704326),(810,1783483730447679532),(811,1819512527466643500),(812,1842030525603495980),(813,14794766178158820032578),(814,972894627433619589),(816,2531609),(817,1445688469291827220),(820,2150190453584585897409895756611588),(821,14942340130748496445506),(822,3252551),(823,756685010740740136),(829,3547457),(830,210015244632126),(832,77378373691277921869865113),(833,999917329072070806),(834,1026900988382969956),(835,15200585535083281694788),(837,136904834859108),(838,3481929),(839,3514697),(840,900800198816596040),(841,954843394345042004),(842,14610298737421724516418),(843,864771401797632064),(844,1143994578694602878),(845,963850593599782998),(846,1035908187637710950),(847,77380624464302782478557360),(848,684627416702812184),(850,98966516178996),(852,15503532182),(854,31133566489239492302766102),(856,572004986935361601),(858,3514711),(860,869283249036984348),(861,1008886589873487968),(865,3514721),(866,810728206269186100),(869,3416421),(871,3481957),(873,972895727750684820),(874,109961632456776),(876,3449191),(877,3481959),(880,1040450824424521897),(882,269902968788186869195566759980),(883,10330613552982870114321),(884,68916667735239912647229591),(885,657604719426961424),(888,126034501659974902867107860),(889,1022644862607760090003017424928),(890,126034354072493372836585513),(891,51177427936563469212387987540404125700),(892,9445795942808189010065),(893,51177427936563469212387987541813526534),(894,136354073264332),(896,2109625644956453574011460675485704),(897,9150598490336890831049),(901,139650863194285),(902,574469467638996422422275620996),(908,684626312559861784),(910,136349710737540),(914,9445804950009323200717),(915,900803498021822473),(919,9445804952208077619345),(923,77380624464302782478155950),(928,8560316169884131516585),(929,70126110063686956488917124),(937,257522056684620191652565516308),(940,10330568516986596392967),(944,972885831676248197),(945,8486403092793753395252),(953,8296352310013454361379438493581316),(956,9445746397715736240273),(958,339227006414595908330892869664),(960,140202833805519),(961,983027757818548728225922727940),(963,8301958157414907936913),(965,175926222905361),(967,1148545463630962895),(969,99135643833552435346219033),(971,9408956488511255027847),(973,1932159145617375264),(976,9371972920119111884869),(977,2398355975300804935697),(979,1153058409375604951),(984,98966516015165),(992,15385052988466640101453),(996,9187518997882446618775),(997,1153045214564909263),(1004,4685864852971730444308),(1005,14094852773211485651023),(1009,9150490364358582894632),(1017,1711434935388569645),(1020,1391626030229389320),(1021,1121495269704794164),(1023,810732055700734004),(1025,93091014645392451370721300),(1027,17114652841),(1029,9150648037628500541540),(1030,9445881489758954578080),(1031,8301994206003068993669),(1032,9445602263832338890897),(1034,136349240836228),(1035,6493974569610130817105),(1042,18135842811238431282331656),(1050,1711434935388610605),(1057,15638257736),(1063,17114169494),(1068,6678500569788108218516),(1071,123709488226505),(1072,1540278906820042759),(1076,32040297616812779986280454),(1077,107598382910852910686052425),(1078,127558852591751),(1080,12618036868861838114889),(1081,29319919473846178935898120),(1082,136904298922153),(1083,210015244501054),(1084,1540282755446382614),(1085,6383316631413488566420),(1086,1720444882952806462),(1087,28412966809682178847457288),(1088,436896997308571656),(1089,1540284404713701401),(1090,1148536666665377993),(1091,3383639),(1092,2810185),(1093,3416445),(1094,8043501078399339872396),(1095,2810137),(1096,7379454317793766481929),(1097,1540282755446104086),(1098,3383679),(1099,11363464594523139842073),(1100,13208364209916567396422),(1101,977380080823631924),(1102,977386677893398592),(1103,119307279958088),(1104,119302649348120),(1105,119307280056392),(1106,119303454654488),(1107,1544781406935744532),(1108,1715907196182986784),(1109,274854729019115366590001463342),(1110,139654687866977),(1111,194072325898302),(1112,1724931989905735712),(1113,136904298537113),(1114,1153058408301666473),(1115,881516070503235676836121051156),(1116,3416405),(1117,71637415128336662732808358),(1118,972895730300788883),(1119,1040450275608436886),(1120,115465033918161135642271766),(1121,3137857),(1122,160950945671151468505186172948),(1123,26296534923592883908059156),(1124,26297272815877679858614297),(1125,972894631259349140),(1126,13134545706772720951337),(1127,262470492037476332793191841836),(1128,1148549309102653602),(1129,32039670517597262464794668),(1130,136902620020788),(1131,1153027620231151785),(1132,7933005284632488460420),(1133,77076068471913219095765140),(1134,1228863),(1135,1121514518205350023),(1136,17114341526),(1137,68915708509049480019157140),(1138,574473094970082794893887996036),(1139,122060489056413),(1140,3416373),(1141,1535760461839237140),(1142,25692699239112873404039188),(1143,13134568225872583925796),(1144,257522057164249056065618214932),(1145,7969952819276588228755),(1146,140200551743650),(1147,1724914395571945504),(1149,7895931627206777421888),(1150,1044941227764777096),(1151,3383655),(1152,2941285),(1153,15384967400829514850324),(1154,1144045712428294318),(1155,122060488810643),(1157,1335446),(1158,9445804932963134414984),(1159,1143998428126150782),(1160,6678505071188846551193),(1161,196271013724220),(1162,53174312712632994286025676203571552316),(1163,89464237222577360865640456),(1165,53199193175658590463164552),(1166,864795044384964763),(1168,7969714102104837128325),(1169,12953419926),(1170,3449175),(1171,3137879),(1172,1441221704109391904),(1173,3449161),(1174,257520848090832965900827885576),(1175,257520848090832965900962103304),(1176,11400574282943886073892),(1177,314465182133603519358027694100),(1178,851279847053607069),(1179,3449129),(1180,69825498456124),(1181,572004985794330656),(1182,9150544413602230616196),(1183,63473212966837899587181743815665393708),(1184,77379554463065167384281233),(1185,210021687222337),(1186,1153027618351874205),(1187,3468379745756368805908),(1188,89466672481051857104838697),(1189,8412616123095850721344),(1190,19647332235247982129446932),(1191,77380034150470326601253037),(1192,1153052362061512877),(1193,16711950537),(1194,136903559659604),(1195,9445746393866707673241),(1196,9445804950009255952588),(1197,4501491978482571673632),(1198,9445804950007846592688),(1200,1148541614937079953),(1201,13023730101353877544982),(1202,11806208974137992675345),(1203,6653125571957956327228293180325929),(1205,8412616116498780954676),(1206,1261083214357930004),(1207,267426484283635815526437519368),(1208,11363487112520941248532),(1209,7969952794534355206277),(1210,136901277941812),(1211,19647332181198187853430801),(1212,7416370328337436999816),(1213,1720444882952634419),(1214,1337586683192983560),(1215,1265559329550417942),(1216,89464347903048400192700433),(1217,15975263202941212065817),(1218,1540278906014343187),(1219,2629913),(1220,250079908047615781915729231880),(1221,12101951365465422479368),(1222,1445738495661514760),(1223,180758892994059742028757147670),(1224,10330505466592283009046),(1225,136903425556564),(1226,10330415389651463372805),(1227,136901278048308),(1228,14362632344),(1229,12618144960200697258009),(1230,124825649627337670324174870),(1231,140750441799840),(1232,1387137825644060713),(1233,1013430327178879174),(1234,118761685827731),(1235,136353871487108),(1236,140202833797313),(1237,136901278531636),(1238,869298643609600157),(1240,1153027620096721056),(1241,841868142865338988141386137620),(1242,257511174986999933356833144849),(1243,315820256432433954840263435291243008016516),(1244,1630343),(1245,314470321470415540720478142508),(1246,6493974569610265034833),(1247,8560302678878136598664),(1248,13208332683068834390054),(1249,140754200355032),(1250,257522661479593917990119702536),(1251,1035946675980796057),(1252,972869339471618183),(1253,136904768757976),(1254,9445602257235269124253),(1255,140203236565190),(1256,14429741209),(1257,9445746394417134690464),(1258,1153045214162165920),(1259,9445746396066469306528),(1260,1121524414547656776),(1261,7969898751339095335045),(1262,118207835963539),(1263,15237474531177354944585),(1264,972865490711134341),(1265,136904701649112),(1266,136904701649049),(1267,15503704239),(1269,17114341542),(1270,1013431976379195542),(1271,8302003195060381991048),(1272,127558852092039),(1273,140754603008222),(1274,15503376519),(1275,108202919607636519171989542),(1276,9445881488109150158982),(1277,51178016225478991900676069276831260692),(1278,1958063),(1279,140754602672303),(1280,1433750),(1281,13208364209916567396390),(1282,9445854485755523735705),(1283,4685864843627962171424),(1284,140199276593302),(1285,8301827554674377588872),(1286,16711385140),(1287,4686022481711024578585),(1288,572004986935320598),(1289,210015244443713),(1290,210015244443710),(1291,1261054627055607827),(1292,9408956492909435797708),(1293,106115490078874),(1295,9371914346387263750270),(1296,3137817),(1297,14130629332913497522198),(1298,314467298491707150252615573529),(1299,10330793692020162609172),(1300,2109551357672841624852033526038545),(1301,140754602934465),(1302,17114579137),(1303,257522057164172478927826354196),(1304,108202698242201286787850313),(1306,9445881511203122577584),(1307,972861642218151945),(1308,1153061705292939440),(1309,572004985794371613),(1310,519972560299795235629690440237428496515116),(1311,1153045213155139737),(1312,130857387614409),(1315,1783483732259881026),(1316,1441221704109482016),(1317,10330505466592283009044),(1318,175926223003680),(1319,1265563178176782358),(1320,30527775260712291088408584),(1322,1148545463832068262),(1323,1783483730917580844),(1324,1556643),(1325,65894390187793823386845316),(1326,33551602663459632861003820),(1327,1121502420960280733),(1328,140203236335782),(1329,14905446628855839596585),(1330,15571148975),(1331,981902380337037398),(1332,1445725307562344510),(1333,16644735073),(1334,257511175503540295367743766536),(1335,15089733919010300411908),(1336,1117014767875842180),(1337,118761685827719),(1338,118761685852295),(1339,28412966877236173258014740),(1340,1153061707238965410),(1341,1724914395572043808),(1342,38387896201692564689485856),(1343,89467521089827690019848200),(1344,19647332235236435579551764),(1345,122060220833945),(1346,1860056472475123774),(1347,38387453479834795660148768),(1349,1148539963723579554),(1350,257515709381282286892631638024),(1351,188022595969049),(1352,99135754586070623149301765),(1353,15348159500319019548710),(1354,1035941177416278183),(1357,15532302638996890222600),(1358,106115355779234),(1359,122060219670551),(1360,1153027620096704657),(1361,70125667467949770584162437),(1362,8560262142083443769477),(1363,574473094970082798742581878982),(1364,1860056473280561214),(1365,107598198429891477224464425),(1366,210015244632158),(1367,1153045214564884681),(1368,116558702321748),(1369,122060287959111),(1370,1585320400450560032),(1371,13208337187768711651407),(1372,1148538315999994054),(1373,140203236335814),(1374,1711434935858372661),(1375,7261914757906635710466344683380773),(1376,119859250946199),(1377,136904768684225),(1378,136903694819521),(1379,140754200207561),(1380,12986944728737324933137),(1381,1035950524204638342),(1382,1148544911525945506),(1383,9445777926760882086064),(1385,122060287959193),(1386,7969808679346279424133),(1387,140204444549336),(1388,118761685827737),(1389,1035950523265114246),(1390,8486475169636828758150),(1391,140754200338648),(1392,972865490711117959),(1394,631419546145666184945985667229),(1395,1585320400987488321),(1396,17114652865),(1397,12618036868861838041110),(1398,11363505130768278126597),(1399,1153061706903773374),(1400,77380439978843247753101464),(1402,12654934865557425012774),(1403,99135754523020228232028167),(1404,31133566480230643780583444),(1405,9445795942809799827632),(1406,18135842874288826065534996),(1408,1121520017173127321),(1412,1121520017173315792),(1413,1153045214564901065),(1414,972894630990553221),(1415,1013427027637182621),(1416,65894021054729772913016965),(1417,70126220946839223790018693),(1419,1607818055877165076),(1420,487301963811353673864738312059618219671556),(1421,1144019870952046755),(1422,26297162157915840696205332),(1423,36875853429412795251048468),(1424,11806208975237504303121),(1425,15680200877151237996552),(1426,1121523865665151129),(1427,972895727750684807),(1428,1261055728781828104),(1429,122060287959175),(1430,8523368650087532626056),(1431,1153045214162190431),(1432,1148554259522642124),(1433,1441221704109490201),(1434,720662262378037309),(1435,140754200232105),(1436,2695489),(1437,12618036865013211799574),(1438,62871706577752443885592712),(1439,7563957791726800871560),(1440,9445881511201511907504),(1441,8486502191785355886792),(1442,11141300287),(1444,1144037465621381325),(1445,8302007697010741919892),(1446,1044961020786090148),(1448,126035018141776923609833493),(1450,126034243319966938024804357),(1451,972861642218995745),(1452,118210252030105),(1453,136349642924065),(1454,1153061708312707234),(1455,586853704731496090487578239174),(1456,11363433067675876753413),(1458,591805464962424588981524570308),(1459,74961370530209113669025926),(1460,886453928013460644046087454743),(1461,17614238560735380151456110419145769004),(1462,9445746394416664813713),(1463,1148548761762758818),(1464,1585320401457192977),(1465,31133566520765789206003734),(1466,15503704233),(1467,3800466176181677662233),(1468,981897982156111924),(1469,107598235323386772274618404),(1470,139652338819167),(1471,11342651527),(1472,89766579484054497595400233),(1473,1441187619047645213),(1474,8301827550826086908040),(1475,140754603008190),(1476,1720444884026662999),(1477,10330307299411780313096),(1478,8560329699376321839238),(1479,7379508363184359145493),(1480,8560081978854747472005),(1481,1153045214564819104),(1482,38386863053417298377572372),(1483,1585320401457225760),(1484,119311306506264),(1485,1873545278104215572),(1486,1121515609998917656),(1487,1116979029519540358),(1488,8412679160296561352741),(1489,262470492037476332790507159556),(1490,77378373754336014173970577),(1491,122060287959187),(1492,11363649242107862130708),(1493,1044931881915957381),(1494,7822122094977765023765),(1495,954848886466486293),(1497,2150190453584401461496005454520324),(1498,14647012045846229434372),(1499,17114341539),(1500,9445777927860393476271),(1501,117111478493317),(1502,7969952820925856006277),(1503,1540300897388216345),(1504,10330568534581466963993),(1505,7859159740101682143365),(1506,1153061705292841120),(1507,9187491977934352736390),(1508,127008022798489),(1509,18135842811238431282348052),(1510,10331293679543891730452),(1511,89464348029142593159110664),(1512,981897982156013608),(1513,14429765785),(1514,1724914395437727776),(1515,972865490711109768),(1516,59243416400319521383055493),(1517,8264952076524132671509),(1518,13134550211474074664996),(1519,11363464594523139940357),(1520,567642165411583764375971453972632524103686),(1521,810733705034899477),(1522,8301845569623447470096),(1524,232759023736076107084845989908),(1525,28412966764657727915663385),(1526,1117002668414541833),(1528,8264848494286016135264),(1529,1261055727976554521),(1530,1265563178176503830),(1531,9445881510102470025350),(1532,140204443983974),(1533,1153061707843379419),(1534,1013398437112283152),(1535,106115691282594),(1536,900803494196871191),(1537,586815014419263926450411569160),(1538,15089819494548301324294),(1539,1153045214564835488),(1540,84633957858852360759353369),(1541,28412966764657727915630612),(1542,633902075611559374769184178350),(1543,9372022476213258363054),(1544,123708011462813),(1545,16644276309),(1546,572004987136647190),(1547,11806488200064071442464),(1548,1008892084880941089),(1549,9445602264932789985425),(1550,75264155630653002701127814),(1551,15348159483824466067464),(1552,10330415394599735599109),(1553,8560262142083443753095),(1554,12618036868861837647879),(1555,9445746397715199402129),(1557,1153058408905646249),(1558,9187491944945446731924),(1559,1121514518004048022),(1560,30528992889953937791459348),(1561,680113368560451649),(1562,77075994630892079595929736),(1563,140202833854654),(1569,123157382602804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a420bbc4470c1d 0x12565b486dd0d1e 0x5dc418852d0081 0x20bc1ca83470f6a) (w 0x5de23788748083 0xc7a1a3c54d11f9 0x186a26fcc310b62 0x8b458d45e58be2)) (q (w 0x28c4438422d8466 0x127435786d70afa 0x8433786f50952 0x1e3429683490866) (w 0xb6c2f285bb0d22 0x3c362879f0f0a 0x13ec28680130012 0x1e4434b822d0bae))) (q (q (w 0x2400785bd13a2 0x2fe411640218026 0x1e62010c7a50042 0x863d280210b72) (w 0x3c5c6422d8e72 0xf441e7457d8386 0x2a0c56d8460879f 0xe6a1e8c46b0246)) (q (w 0x1baa235cab706e2 0xfac46746058312 0x144606b851087d7 0x2aca323c5ff166d) (w 0xe44231466f8962 0x1b162ff861a8cff 0xbdc43b46cd8f12 0x113c35a871514b2)))) (q (q (q (w 0xdcc11389230216 0x1ce411689d10f22 0x2edc3d484cd0d9a 0x1ce411689d10f22) (w 0x3c0048013102a 0x137e07084de844f 0x1842366c6011855 0xc9236ec0d301be)) (q (w 0x11f4222432580e6 0x1bae2688b2a8dbf 0x2db2382c1891275 0x1a6a3b8c6030862) (w 0x1a6a3c2c0ef01fa 0x1a6a3c6c11b023e 0x302a03bc08100ee 0xe0c553479981c2))) (q (q (w 0x6744b2453d8a7a 0x9f40c48322833b 0x1ea62dd88388f3f 0x8c603480610461) (w 0x1cda43ac97d0415 0x9161128245049e 0x69406183fb0171 0xa1e14389ac8e6f)) (q (w 0x185a47cc24503c9 0x287a47ec4b70812 0x25f448b4909824a 0x13ec517491980e6) (w 0x36417182b2923f 0x5a448e816e92bf 0xb7c0ca8322923b 0x25962fe8ade85bf))))) (q (q (q (q (w 0x117a48fc1cd123d 0x1074584496989a2 0x26be14d821a92fb 0x2c8236fc0fb0dbd) (w 0x17dc51a49d18312 0xd7e2b6835e93d3 0xe0652d83810015 0x2de24b1c96309cd)) (q (w 0x2b7a20fc427083e 0x287e2fe8a1d8912 0x2ca517c3bf1621 0x12244e54a3184e2) (w 0x248251ac54b1467 0x16c038875d17fa 0x122421989c50956 0x22cc3d587cd0a56))) (q (q (w 0x25ac51985370fae 0x28d425885bb0f9e 0x28143524921943e 0x13542688b79084a) (w 0x16ec3e789210fa2 0x11743e846a58bfa 0xe44390827d0e0a 0x2c044be87790f8e)) (q (w 0x28d400284890d4a 0x22cc3d58a330a6e 0x16542f3445d8bfa 0x28144d5459589de) (w 0x16542698b79084a 0x17f422e87df0f02 0x42222ec4891466 0x6b40df45958b76)))) (q (q (q (w 0x1a9613e8704837f 0x11743ff89e50b29 0x1656137823688bb 0x13cc27c84d1083d) (w 0x614494441f834e 0x169c12985948e0b 0x163a2cac2c70b52 0x1a8a144c59f0512)) (q (w 0x26b419747ff9552 0x68440686809243 0x203623988b48d03 0x270a144c2890b51) (w 0x265c3ee49298bfe 0x265e2dd87dc92d7 0xa1e4e682871021 0x12ac3ae877f1821))) (q (q (w 0x1f744ba896b0fa6 0x1dfe2118ace8ebb 0x28c2164c2c91571 0x1843054405880a) (w 0x16fc1b3460b80d2 0x11141eb83ab06cf 0x273c02c838e8757 0xe3e26085d080b3)) (q (w 0xf7a2e8c3bd1691 0xa7c5d248118152 0x15ee2bd85dc92eb 0x1cba4d5c125057d) (w 0x1972397c29f0c06 0x12c4497465d81fe 0x270e230845f06da 0x275225ac4b5119d)))))) (q (q (q (q (q (w 0x2a7c1d049c58c06 0x28ce0d384f09463 0x28ba468c8d116dd 0x28d60d1800701ee) (w 0x98a379c4b90de5 0x4ca131c2c7048e 0x1ec3a142c79122 0x11dc2de8c1d000a)) (q (w 0x157229fc53f0916 0x2ed22aec10d0222 0xe244364743821a 0xb7e13e82de90db) (w 0xcfe1a0833f1659 0x309a448c0d91715 0x69c4b04a438862 0x139c24d8b6a92c3))) (q (q (w 0x8fc2ea4a45972e 0x2ab211fc2dd0636 0x10fa12ec87704ba 0x48c3c6443f91d6) (w 0x81611482048f1b 0x1dfa475c123185d 0x11cc45f477f8a8a 0x28be0038a2e94a7)) (q (w 0x2972131c2630b29 0x15cc1fa45958aae 0x14f61de853c87eb 0x247a47ec36f11f9) (w 0xce43c1491f8a5e 0x26d613e89b48f07 0xaba4bbc27d12ed 0xce407542af81a2)))) (q (q (q (w 0xb1e09582c681d7 0x2f82118c0730461 0x56450d433991d2 0x17dc5fd4159935a) (w 0x180c0d781ba9437 0x297647a82ba94b7 0x15ea4f4cacd13d1 0x172c37783bb0986)) (q (w 0x1bbe1a08ad88b97 0x2a2642488cd1095 0x230e50988c31665 0x2ac548c56d07bd) (w 0x34092867e952f 0x19fe5ff82ba801b 0x42244bc2e3112d 0x13544be410993ca))) (q (q (w 0x2a661808a7c92fb 0x13fa3e5c4d50f95 0x17cc3d342998532 0x10cc4538b3a89ff) (w 0x2a7e219831e914f 0x422554c533179d 0x13e2559c5bb054e 0x223c1924ab78912)) (q (w 0x44c192c4331676 0x1aac2d98982911f 0x3840e684df1862 0x22e436588b689bf) (w 0x1d4e3a988ec8d57 0x115a45bc08b1721 0x23e2476c1f50dc2 0xa6c4f589af1756))))) (q (q (q (q (w 0x18d436386f291f3 0x77c11049838c56 0x2b3e13e8a6c935f 0x221c5d484bb1125) (w 0x4c4316862b11d2 0x251e070894695a3 0x105a56dc5390725 0x211220bc49d0952)) (q (w 0x137c56fc7d10b7a 0x4c42e2813695c7 0x9541ee856e8b8b 0xf7625c825c84ab) (w 0x2bce5bc83911345 0x226a557c5f7155d 0x226e3e684851886 0x113a57fc46f13c5))) (q (q (w 0xd842224b018226 0x27f64fe85aa86c3 0x1f54307852d0fad 0x6f42dc8c2b0ff6) (w 0x111c27285bb0f9e 0x10cc507460f8bfa 0x1f7c25187ce8fab 0x1d743e382cb0b76)) (q (w 0x2ca2251c45d0e7a 0x1f3c219811312fe 0x1cc3ae87c70b76 0x183c3d5845d0e7a) (w 0x128e25183950ec6 0x18d427c824317c9 0x12c4506844b0d6e 0x226c215811309de)))) (q (q (q (w 0x10cc2fe87ab0e7a 0x117430789970f9e 0x2bca225c4a30f9a 0x11bc5bc86eb15fe) (w 0x1f42251c44b0fa2 0x1ec20bbc44b02ee 0x274418e8721083e 0x61422587d108de)) (q (w 0x117439e875d0f8e 0x1724258830114d2 0x1f7c277875d0f8e 0x11bc0bb87ab0a36) (w 0x5de2fe844b0fa2 0x10ac212841d0945 0x22c551417782ee 0x5dc4b587d2883f))) (q (q (w 0x9e4454883482ef 0x17ec2f4444b85ba 0x128e20484e688bb 0x1f722f4c08b135d) (w 0x126c455417782ee 0x183e5b287248bf7 0x27a2390c4d9180d 0x299a39ec42b0a72)) (q (w 0x20aa3aec4d309b2 0x11944eb476395c6 0x1ec604f80bc8f57 0x6d23e3c4dd1431) (w 0x1f3e19587cd935a 0x16ec09d84510da9 0x5da3e8c6c50f12 0xc345be47d38b7a))))))) (q (q (q (q (q (q (w 0x1f76250882a8faf 0x1f743cc8beb0ecd 0x2ffc17781810fae 0xccc1678263085e) (w 0x17fc563854b0662 0x2ac20c0cac508e6 0xcb417382638942 0x2b1c0c08a9d060e)) (q (w 0x2b1423989990bfe 0xcb62b086f88303 0x6063e987d10301 0x16ec40c89450da9) (w 0x2242199c7890bfe 0xcca330c8970cc2 0x228456241818302 0x1f440c084a10e8a))) (q (q (w 0x1b56255876a8303 0x254c3ca882d128a 0x6060c085ff158e 0xcca37cc1cd12bd) (w 0x12ac40c41818302 0x128440c43338b76 0x1d940d485bb103a 0x257a199c1810666)) (q (w 0x1ee23c4c5611262 0x214a3ebc7b50942 0x224c25884cd1456 0x18ac47488871752) (w 0x212408981310c5a 0x1f7e07081790942 0x1f7c3fdc4a11075 0x20d60bc8ad08fbf)))) (q (q (q (w 0x22461868ae90c19 0x260c1ee89bb0b29 0x20e45c48a8f094a 0x84c4d082cf1122) (w 0x221c44a83c91126 0x1b9c316862b11d2 0x1d9c0d287290976 0x734089883501b2)) (q (w 0x1ff4417882b105a 0x254c23987d70fbe 0x152c2ff81791586 0x2b1c2dc81810666) (w 0xd1a2cac3330bfe 0x1adc1228635144e 0x13341bf887917fe 0x384250876b0226))) (q (q (w 0x23e42eb81c102f2 0x1b9e2dc85ff054e 0x220c09780dd0089 0x18d449280c500b6) (w 0x1c5c3888693068e 0x2ffc50a88b7048a 0xdfc24d84a505ee 0x20b441887670226)) (q (w 0x1b340bc86e71066 0x175c0e0847f0536 0xa9c2a588f903e6 0x20aa1bfc5b90bfe) (w 0x1b341bf86e78ff6 0xdfe2ff880d08fe 0x1f5e2d48c0f0b41 0xeb42c9890d0add))))) (q (q (q (q (w 0xa640da44238846 0x163c1de856f048a 0x5843eb84230b4e 0x17fc45a86cd06fe) (w 0xa9c14d87410bae 0xa6c370854b0b72 0xd1a0dac5ff116a 0xa66002807f03ca)) (q (w 0x16540c087d10369 0x188c41c41b58666 0xdfe2ff847f0d9a 0x1b3404887cd1471) (w 0x2b2c1ed83b28123 0x93c545856f0532 0x169c1358091068e 0x70414d84231176))) (q (q (w 0x17fc45a880d0a96 0x1f3a048c2cb0b72 0x28e214cc42f0612 0x161c1a382990496) (w 0x2442d485a1075a 0x70445a81b506fe 0x152c2ca86cd0536 0x17fc0c087d10666)) (q (w 0x14043a34091854e 0x1d142ff8ac7158a 0x2463e987d10122 0x60626d890711b1) (w 0x17a420f88b70add 0x180c14d854f15f6 0x135c53c41b58856 0x5dc2298bac8383)))) (q (q (q (w 0xa6614a835e8497 0x2244df8adb0761 0xd6c1de8005090e 0x13402582b88667) (w 0x162c1a083ae8097 0xe021a0c127024a 0x11b409289a512d2 0xd6e2688b0a868f)) (q (w 0xc2c54e856d1819 0xdfe1de830717fe 0x153c14c83411245 0xa66236842b0c06) (w 0xcc21d6c4791195 0x5da1d8c30d0bf2 0x92c5e543b38b86 0x129411a424b854e))) (q (q (w 0xe7e06e839e846b 0xb5e60b82d705f5 0x2af217dc13b0e8d 0xb6c461441f8b5e) (w 0x114e2e485588847 0x13e2020c0411031 0xb7432c4427884e 0x107e20f82ac85bb)) (q (w 0x1f9223fc301092d 0x125e3f687e709be 0x14060e688e90c51 0x279a2c3c31313cd) (w 0x9d4522430b8616 0x634526832304f2 0x137c3b6458b8976 0x19bc30c45938eca)))))) (q (q (q (q (q (w 0x1cc4e1810b12c6 0x30c42d887528b2b 0x10bc55286ba8b5f 0x19cc05a872d00f2) (w 0x269416d82b311d2 0x38440e838508e6 0x1e60e6853709be 0x192418e8a37040d)) (q (w 0xd240f386f50ce6 0xbdc15f82db0a66 0x48c52982bd103a 0x73403c874b08ee) (w 0x16c62dd882c80f3 0x1e62dc884900f2 0x170e07086630169 0x17a62f886a510a5))) (q (q (w 0xb6c2e1874b0c36 0x10bc39685bb105a 0x5e449d45c3903a 0x281a019c0330296) (w 0xcc19f8bd702f2 0x1daa019c08f0f2a 0x2cc25580c1033e 0x23c1dc803304e6)) (q (w 0x214c4368a650e5a 0x186c165853d0bd2 0x207429b874b114a 0x16e442481cd0b86) (w 0x1e441d882d05b6 0x20ec41682db1192 0x16e442481cd00f2 0x12a42e540338b76)))) (q (q (q (w 0x2bdc42981b90fb6 0x1a24357870f0596 0xd2416d843f0dea 0x2134402850d0866) (w 0x21242d88533039a 0xcc2dc80791076 0x1d2c22886d48067 0x2442dd882d09be)) (q (w 0x21243ca80330fd6 0x28943a540338b72 0x1e42a0881c80f3 0x7d42dd882d1792) (w 0x1e6165885305b6 0x42c2dd8c150275 0x6e4461874a8373 0xb6c03c86a91076))) (q (q (w 0xb2c42985b91092 0x23b203cc0330f72 0x1e43f589290536 0x1f4c29b80330f72) (w 0xef420e89588067 0x14dc2dc8521178e 0x1cfa03cc9e30bfa 0x10441541b9892e)) (q (w 0x278c23781288083 0xcfe002800713ca 0x20f440d84df0e91 0x278c4a98456883b) (w 0x14dc16587c503ea 0x20a426f8756887f 0xb6c463449790ba 0x38426f80910fee))))) (q (q (q (q (w 0x243c0e688470eae 0xb2c42e88391212 0xcfc2dd85b9087e 0x1f1219fc5bd02ee) (w 0x284439f443f892e 0x42c25587351822 0x6e43d644978866 0x10cc3ec85928a43)) (q (w 0x36c3ad453d81c2 0x30542908c110a7a 0x125c290c9530082 0x11bc4a980410216) (w 0x125c20e87b6892f 0x11bc3e4857d0082 0x5dc4f289e312a6 0x16ec2dc833f0b7a))) (q (q (w 0x148219fc0330a6e 0x1aa421f841d0226 0x11bc02082cb1216 0x16ec19f810913c6) (w 0xcc2de817712a6 0x1bd4387441d8b72 0x304439f82db0bb6 0x12ac29983490e6a)) (q (w 0xbdc20e874d114a 0x1aa421f85c9057a 0x11bc02082cb1216 0x254c2dd810913c6) (w 0x15c42dc85bd02ee 0xcc19f89f500f2 0x3843ff8a9e883b 0x1edc39d87bb0f66)))) (q (q (q (w 0xbdc2e48571083a 0x27d415e843f00f2 0x254c23780410d52 0x4242dc89e30596) (w 0x16f40bb85bb067e 0x12f45cd40338066 0x2af42b0891480f3 0x23a430f86730e12)) (q (w 0xcfe16d85c90856 0x2e5220ec4b1128d 0x125e258843f830a 0xf7437984a50bf5) (w 0x1b0c37f88951712 0x1ba421a45218e0e 0x1aa41c283a90522 0x14fc29288ed08ae))) (q (q (w 0x16f42dc81f50b8e 0x2f545c443a98a6e 0x20e4415819b05b6 0x228221ac4a1113a) (w 0xcb455e45258942 0x172413e85210e52 0x20e441587b50336 0x128441987fd113a)) (q (w 0x244292843504e6 0x13942868af1072a 0xb2c1d485bd02ee 0x16ec01982030ae2) (w 0x4ea101c5370b8e 0x16ec01982030942 0x29141d284b28407 0x66c11e82d7182e)))))))) (q (q (q (q (q (q (q (w 0x2dc439442d780e6 0x1f9c4a281a50982 0x257c1e4876705ae 0x23a434786c30cee) (w 0x81c324864f0c9a 0x20642998073039a 0x20bc3fe88390f6a 0x79c0e184a105f6)) (q (w 0x16e42e3847308ae 0x14dc2de81770066 0x54416585bb0752 0x16ba0e1c203088e) (w 0x80e1a48533039a 0x17fc01984a10fcd 0x5da165c5bb0386 0xb2c01985bd0456))) (q (q (w 0xb5e2dd82fa8597 0xca196c341117d 0x70c2f882cb115a 0x70e1ca80908067) (w 0x2a165c2530add 0xd243da434186c2 0x1d8c41e43a58f66 0x109e0d384268753)) (q (w 0x182a168c2d11299 0x162221ac13501a2 0x225a22bc0e10c5a 0x1922259c0d90ff2) (w 0xffc5a145218de2 0x17244ad43ff88b6 0x8942b78afa88b7 0x2a9c4ac890504ca)))) (q (q (q (w 0x173c43545258856 0x1abc15486cb0b6e 0x42c453844d0d5a 0x42429584fb074a) (w 0x12242dc85c70f76 0xdcc1ca84330876 0x17f415380330f7a 0x6143d641098fa6)) (q (w 0x69c2f9877b128a 0x18d41ca82c70262 0x10cc089844d0d6e 0xaa601987bd06e6) (w 0x1cec15480e10fa5 0x275c2138bd08553 0xed2163c46f1282 0x13445e8453786ba))) (q (q (w 0x11b427c84f30842 0xc34193453d8832 0xc9e019830d13fa 0x1b2c25e85d310d5) (w 0x12ac3da453f8a5a 0x15f62dd861c8a83 0x12ac3ad45af8f72 0x16ec3da85af0352)) (q (w 0x267c1bf85aa8b87 0x2d0c2688bd1084a 0x17fc019877b13a6 0xe542d785c3064e) (w 0x30443ad45c38122 0x170c3db85cb81b6 0x16bc19387c50ef6 0x1eda2e1c5bb0f6a))))) (q (q (q (q (w 0x170c39d8109138e 0x16ec3da85af0066 0x1dec2e545c38122 0x16ec3da83270f8a) (w 0x11bc3db84890e76 0x232a193c5af0b86 0xa7c59e45af81f6 0x119c47945c3834a)) (q (w 0x1a406e81328b97 0x17a619387c28ba7 0x17ce3de80330f85 0x29da2fdc4850f85) (w 0x1edc0898185165e 0x1ed40bb80e109fe 0x16ec2a5842b0b7a 0xc9e39d83270f5a))) (q (q (w 0x2652163c1a7058d 0x12dc25145bd8c16 0x3e607c81768947 0xb261e284db0591) (w 0xd8623e80ff06c1 0x5da178c2f102ed 0x7840bb41d783ae 0x406080817683c3)) (q (w 0x5da15ac2b502ed 0x3cc0bb41038206 0x3be077817681e7 0x5da07ec0fd02ed) (w 0x7740bb44b78b82 0xba6174817683bb 0x5da0f2c2a703c9 0xa9c17a45c1926a)))) (q (q (q (w 0x1866471817685eb 0x5da179c2a705e5 0xa9c5ed461d95aa 0x18a61538be28c47) (w 0x5da32cc85902ed 0x24440bb466391b6 0x1b361538b8e8cdf 0x2472141c28302ed)) (q (w 0x1e140bb42a7854e 0x20dc019883082ef 0x1ba607b8bd88dc3 0x142a378c1c70565) (w 0xf5e2b485a907ae 0x1da2379c0dd16c1 0xbec4a286ff8956 0x23ec42285bb0c02))) (q (q (w 0x20ec18b87910256 0x1c263318b748e0f 0x11b44eb870309f1 0x292c41344198832) (w 0xb7616982dc8e07 0x25823a0cb0d1279 0x222c20f476389a6 0x135c557441f91d2)) (q (w 0x1e162dd87f48ef7 0x14bc0f385011525 0xa641bf87c30582 0x216c43184fb0c06) (w 0x16ec21085bf05c6 0x4c00389a90766 0x22f41c2836d0192 0x172c3ba83ad08da)))))) (q (q (q (q (q (w 0x2c343ba42998b76 0x16ec2368a75102a 0x16ec4d4886e8b97 0x19241bf8a7e8f93) (w 0x1b40e685010016 0x1f0c29584d108b2 0x6d44df84ef0e62 0xe1421586030ee2)) (q (w 0x1e943e485d710be 0x2eec3aa85bf10b6 0x9c2e583b305c6 0x29d440a835d088a) (w 0x2ef20dac5bb08da 0x29d440a81b50856 0xd1a0dac5bb08da 0x6d60da80130532))) (q (q (w 0xa66437843f0ea9 0x33c078837f85b6 0x135c1d687850b76 0xecc5d383470962) (w 0xd1e0da846d0026 0x1d541ef85610ab1 0x20542e48bbb005a 0x16ec1d9877b10de)) (q (w 0x10841ab83ad0f0a 0xd1c0da846d14ea 0x6cc2ce80bc870b 0x10ac27784f10772) (w 0xb40ad822f0166 0x11142688499004e 0x2c345dd835d0016 0x6d442f846d14ea)))) (q (q (q (w 0x2052016c385068e 0x29d401681b38b76 0xad2016c34708da 0x136c2f341b581fa) (w 0x21443d28c10845f 0xe1660984a1068f 0x5ba1efc6510c11 0x22bc5b844218146)) (q (w 0x129c3ba44f18e62 0x16760e385cc8ab3 0x14261a486cb0a11 0x159e55e83d50acd) (w 0x20ea1e9c3c907a5 0x1c1c3f445cb943e 0x12ac41545cd89ca 0x52c0d187690b76))) (q (q (w 0x254c40d45e78912 0x19943678aab0ef7 0x20ac50f883d1006 0x3dc07f81770ed2) (w 0x22cc3db85e7019e 0x14019883f0b9a 0xc044fc884681ef 0xb6c0c48a2905ee)) (q (w 0x1f4c3f48ba10bfa 0x1cac00287910e0e 0x13942e5800700ee 0x1edc044881b0a62) (w 0xcc41f80f7010e 0x1dc3c68ab280ef 0x1de42287d3108a 0x1dc41d85bb0fb9))))) (q (q (q (q (w 0x235c3064077908a 0x5de02b858081ef 0x21122c0c5f913fd 0x18fc32945cb8976) (w 0x12e446045c58b8a 0x1f0a2e6c895110e 0x179e3dc857d8afa 0x12be26384cf095d)) (q (w 0x1f0a306c4c10605 0xc0453d47078b76 0x11c0f647859426 0x1e360bc8a9883db) (w 0x1eb23c8c5b90f85 0x3842c447c98bd2 0x1f3e2388ad28f9b 0x11bc4d186eb0721))) (q (q (w 0x88c1f7840e8723 0x133c1dd42238dca 0xf141c843ef898e 0x17f43e143918066) (w 0xf162f381a30a7a 0x10fa16ec2dd07dd 0x17f407082db165e 0x1c1c3da87c30fa6)) (q (w 0x17a43d683c50e76 0x15f43dc842b08da 0x17dc27743c58f8a 0x10ac1e283ef89ae) (w 0xf162be87b908da 0x1e443dd852d0be5 0x27545e8440f8f66 0xf141c885fd13a6)))) (q (q (q (w 0x131e2be87b908de 0x1ecc3da853f08ad 0x1f4c3c887bb0e0e 0x1c7c26381a30e76) (w 0x15f43dc85fd058e 0x1f242f987c3078a 0x152c3c78524858f 0xf165e880330bfa)) (q (w 0xefc29284d309dd 0x1c1c1e244578856 0xc9c27143c58f22 0xf141de8a3f09de) (w 0x17ec215854b08ae 0x1f0c2fe80330f22 0x291a193c2c70e0e 0xe8423580d30c16))) (q (q (w 0x22e434686db153e 0xdcc27d86af0d66 0x191424a877281a7 0x130c26484a90776) (w 0x2cec4c282a90f8a 0xdcc39d80d30892 0x1ecc1d2840f0212 0x13ec21987af0f7e)) (q (w 0x1ed43e180330f7a 0x1eec16387b70e0e 0x34e2f383270f22 0x34c3ad87070a81) (w 0x209c575884481a7 0xaa626886fc8213 0x1d52111c223127d 0x304431342c78b76))))))) (q (q (q (q (q (q (w 0x1d2a193c7470e72 0xb1c3a383270942 0xc9e236855e858f 0xe965228ab50969) (w 0x21aa1e2c071159d 0x305441b440f8a5a 0x115e238847d108a 0xd1224ac5330a01)) (q (w 0x19c41243458866 0x16e41d4406781ba 0x130e0708afc896b 0x5d2023c0470741) (w 0x1772263c4cf015e 0x6b40dd44c99446 0x149611080d289a3 0x34a29ec7d310a1))) (q (q (w 0x89c3ce429b8536 0x15061c28836844f 0x1cc22afc7d30766 0x48440a457d8c3a) (w 0x12ec416411d823a 0x1ee03d80d28243 0x2c922a6c54d01a5 0x4ac01982270b2e)) (q (w 0x179e45980d28b2f 0x89c2f4c4510ed5 0x2f122f9c12b0066 0x12ac35c85f30b2e) (w 0x1a1a2cbc5f50942 0x13343b6834913be 0xdcc55b85b9080e 0xcc3b787650eee)))) (q (q (q (w 0x89c2288b250a56 0x1b142cb812b0066 0xcc11386b90bd2 0x11462ff84a10256) (w 0x11422cbc5b91091 0xfec05944518956 0x89414982050186 0x214a0d5c0810356)) (q (w 0x271a102c6010bea 0x1dc23b80330c8e 0x4ee2dd813b08a2 0x257210ec21d01a5) (w 0x273c2bf8059159a 0x263a149c5350bf2 0x7c42e043fb8336 0x1d52228ca590576))) (q (q (w 0xbc421045e98fa6 0x17ce26b8c3685e3 0x6f43b4812313dd 0x14ac0bf87670ed6) (w 0x75c11083b30cde 0x2340bc8225051e 0xa3e3e987748443 0x1445c242838506)) (q (w 0x23435d83c3053a 0xaec08d817f0506 0x8b411088f51412 0x17a45bf818d062e) (w 0xadc22887748443 0x6d40a087d3186a 0x5e407e81dd010e 0xaf4331828e836b))))) (q (q (q (q (w 0x6d4302811b01de 0x8b4110817f16fe 0x20520dac5e9062e 0x47c3e982218afa) (w 0x48c03b42838236 0x714374428f8bd2 0x216c51786ad06c6 0x20dc43184b71146)) (q (w 0x1dd414788150e62 0x4e409e8489090e 0x5fc0c4828308fa 0x47c0858179031a) (w 0x16aa09cc5e90236 0x23d413082bb1236 0x3e404f82f10102 0x4e43b5872d0d76))) (q (q (w 0xc5c116811f0236 0x17a40da817f0312 0x1dd209cc179031a 0x50407c876b0912) (w 0xafc0fd804d1392 0x6d40bf81391402 0x6140bc818d0bd2 0x2b041148b5c809b)) (q (w 0x19bc2e0802f02ce 0x12dc01080f90b0e 0x2ac2128a90805f 0x15402b85288157) (w 0x286c2fb802f0252 0x1340bc83170afe 0xad2017c04d100e 0xc4c47a85c110f6)))) (q (q (q (w 0x1e1c2ad871880af 0x17b426984d9002a 0x15c0b585c10b1a 0x4c064811b0196) (w 0x1340bc8317005e 0x15e0bf8774805f 0xbc02680c98066 0x1340198b5a805f)) (q (w 0xbe01781230253 0x4e60c681850e95 0x170430c4167805e 0x8407c85870e12) (w 0x12dc0bc831702ce 0x63460c4021809a 0x1962010c021005e 0x32442786a901f2))) (q (q (w 0x5e402680210252 0x3bc0bf80168043 0x122402b402f81fa 0x5c040871a809b) (w 0x52c08d817f0312 0x15e0bc814515c2 0xbc08389c9057d 0x5e402680570202)) (q (w 0x1c2c10781e2805f 0xaf415f84b70cde 0xc5c095822d1402 0x882026c02f0042) (w 0x4f43e981790312 0x136026811f0236 0x42c244845710dd 0x3e402681410296)))))) (q (q (q (q (q (w 0x860108179005e 0x86010818d0a79 0x8601081850bd1 0xbe3ba81910ea9) (w 0x2052026c5b91029 0x153c06940578122 0x3be26b875c8193 0x1c82080c23302b1)) (q (w 0x4141a041078bee 0x4f621485c28253 0x95a0acc30f0b01 0x69414341678a66) (w 0x6462fb81c082d7 0x22aa0d5c0050355 0x155437241b58aae 0x78e16d841e8383))) (q (q (w 0x2d42110c4a1082d 0x13ec116c40f0b9e 0x1a3455f80d3037a 0x2f7445386b30db6) (w 0x10cc59d86af0d96 0x34a0dec3490a5a 0xa440694233851a 0x7660ec80d284af)) (q (w 0x34a0ebc1d701a5 0x154406942618502 0xa0e2a380d28503 0x34a143c53b01a5) (w 0xa14069428d853a 0x23604680d2850b 0x34a049c09301a5 0x20c0694087810e)))) (q (q (q (w 0x1fe03f80d28107 0x34a0eec1dd01a5 0x7c40694215842a 0x7d60fa80d283e3) (w 0x34a0edc1db01a5 0x22c06941df83be 0x83e10780d28117 0x34a0f9c1f301a5)) (q (w 0x864069421b8436 0x34e10f80d28433 0x25a0fdc1fd03f5 0x7f404c409783fa) (w 0x7f614d80d28133 0x13ec4e0890116f5 0xa3e24588e4843f 0x1a4a07bc30d01ed))) (q (q (w 0x1aec2dd82918942 0xade40a85e7053b 0x122424182910d75 0x17f414e4291902a) (w 0xa7640a82910b8e 0x1a4a178c7d31029 0x30b435d430f8b76 0x1d4c250810b019e)) (q (w 0x12ac21981bd002e 0x1a742dd86930692 0x152c348852b0066 0x1a1415b82f1039a) (w 0x5e40a829d0a86 0xa4400b86ef00ed 0x4ac40a8033044e 0x13fc19f8698802f))))) (q (q (q (q (w 0x1a5c25086bb0bfa 0x1a44048854b08e6 0x15c34b4227902a 0x137c11382b305b6) (w 0x5c35080e1039a 0x15c026868480af 0x15e2fe87a6809b 0x1342a684a10d76)) (q (w 0x5ca026c30f102a 0x59c55483c90086 0x10e03981cd0c42 0x9fa0b9c6c31569) (w 0x89e10582070476 0x307a026c04d1029 0x14fc1b986a30462 0x14b454f84fb0692))) (q (q (w 0x16e44a986850d22 0xcc34e84a10d76 0x6cc34980e1066a 0x5c350804d0d36) (w 0x6ce178804d902a 0xa3411dc1a71415 0x16d41aa427f813e 0xa76049821c8523)) (q (w 0x1fba15bc2830b45 0xbc6019874f0276 0x8da187c2570a49 0x81a142c257050a) (w 0x1a243248063008e 0x2e7c1c38ad8808f 0x24c23a8123028e 0x14240853680c7)))) (q (q (q (w 0x24c06483b6840f 0x85610a82be866b 0x209c42283731601 0xaa626a82a88683) (w 0x6ca1aac1f513d5 0x2e00a80110016 0x16a2008c46f12f9 0x5614d86030506)) (q (w 0x12c42b883090c85 0x266c580899d10de 0x221c1b987a50226 0x10942b480148613) (w 0x30c02480be802b 0xe1e078814486c7 0x6ca1dbc087101d 0x47e5eb8149023e))) (q (q (w 0x6ca0a4c11b070d 0x6ca025c11f0096 0x7ba1c3c11f00f6 0x1904075800100d6) (w 0x2c9c07681b28003 0x684035c6d313c2 0x60455c40ed8246 0x5540664181961a)) (q (w 0x51c46f8bf082ab 0xf0e2dd885083df 0x47a20bc1fb0575 0xff454a441f92e6) (w 0xcc5698bd311d6 0x73458b8aaa87fb 0x3f40ee82b488a3 0x115e47b85da81fb))))))))) (q (q (q (q (q (q (q (q (w 0xafc15e826703f5 0x1f404486bb0236 0x1c04416407d8066 0x46c15f85bb03ce) (w 0x16c03d80870d76 0xcc425852d06e6 0x79c2a6821c8113 0x71435188ff1382)) (q (w 0x51c0678af9063e 0x212c0de84330216 0x16e442480890066 0x165a0fdc81d0b62) (w 0xcc425810b037a 0x7ec241882d103a 0x39c47f8216843b 0x75c5bd8af90d92))) (q (q (w 0x85e29684fb038a 0x45c10b854d061d 0x212404481bd0232 0x1ac44298a090b72) (w 0x4ec3f58795100a 0xcc425881d06e6 0x7ec241882d0866 0x17944294089843a)) (q (w 0x1d84219810b1422 0x1410383b5105a 0xcc09d87eb088e 0x22424582810126) (w 0x16ec4db828e83f7 0x24c01985b903e6 0x1c3415f848b0502 0x24c140848b03f6)))) (q (q (q (w 0x22622387950112 0x28443c2810b16ad 0x10cc16d85e510a6 0x1fac2dd87d3105a) (w 0x22403e848b0276 0x7ee235836a80fb 0x11c10bc8ff0d1e 0x12a436486d10d96)) (q (w 0x2aac1a480e701ae 0x7342dd882d0406 0x2074298812b109a 0x212c27d808900fa) (w 0x218203ec7d30066 0xdcc29881eb15ea 0x214403e85968113 0x7d414380d280fb))) (q (q (w 0x28605081aa81a7 0xafa0d5c2d50a09 0x15d433e421d83e6 0x1fe4159426785fe) (w 0xa945d98b18851f 0x159424e85cf163e 0x199447f86cf11de 0xacc1a783510cbe)) (q (w 0x13ec29781cd11e2 0x25fc3ac42d58866 0xfaa08ac11506f6 0x176c44c8aad04b2) (w 0x9662e484fb1376 0xbfe2b281d10a05 0xc3e17085651226 0x1fc06481f303f9))))) (q (q (q (q (w 0xd460f38918869f 0x16a21bdc1f10575 0xed6141856b04ae 0x24821f5c5350e49) (w 0x275400544758352 0x11f40d784f28907 0xa6c00284168917 0x12e0a483310096)) (q (w 0x6bc0a483b7070d 0x1eac241414988fa 0x2a1c3c46513a6 0x6bc4e989d712ae) (w 0x1ec043804c876f 0x9241278524809b 0x93e1b683ce8493 0x49e0f98127057d))) (q (q (w 0x1b8a03ec07d1075 0x7562b381d50c7a 0x4c004800f0365 0x3e04f88168013) (w 0x195a009c56b06c9 0x276c08f43658f16 0x121c0d18093023f 0x135c2fb8b0a879f)) (q (w 0xcc41308606882f 0x1f43a542618352 0x13414280d280fb 0xafc15d811b0622) (w 0x1094005448383ea 0x17dc26b89f289ab 0x8bc1c5800a89ff 0xf64117c57f0bf2)))) (q (q (q (w 0xa6c2fc857f050e 0x140e26b87ce8717 0x306a282c5110ded 0x141452b4511861a) (w 0x14de0f5850585fa 0xa9a29dc5f7170d 0x10f4159453d819e 0x1b2c16d8a89039a)) (q (w 0xbe41d245479092 0x286c1f5800a874b 0x1a521f5c57f0bee 0x42c3a18463049e) (w 0x2a5402a8462849f 0x2364479838080ab 0x242338b0d0302 0x13fc2fb83fe8a9f))) (q (q (w 0x1546232802d07ff 0x144200bc0ff002d 0x7d452a40ff853e 0x15565a2897a8a23) (w 0x155e4dd85d9119d 0xc7a168c2a305a1 0xc7e45c889510fa 0x1405987b1036d)) (q (w 0xf444dc8a728ab7 0x111c41b8b990eaa 0x24241875487a3 0x159c03183d08acf) (w 0xb02031c7750eaa 0x2f42ad826904da 0x6dc14684290106 0x2a600380a9111a)))))) (q (q (q (q (q (w 0x178c54b879b0cf1 0x240cd82f711ea 0x29343c588ce817b 0x1b1c497867b06e2) (w 0x10a4273873117da 0x8dc11c8a97080e 0x7c40f981b302aa 0x14b405480bd0582)) (q (w 0x16fc221844110b6 0x204c43384e5062e 0x12c4413819b0256 0x115426e84db0f8e) (w 0x2a02054c8630012 0x1a5412780bd886a 0x18bc361801b156a 0x19d433c86cb1256))) (q (q (w 0x129416d85e30ce6 0x1df200dc19b0936 0xdc2048371097e 0x8e405381d9119e) (w 0x204437e88e711a2 0xde004881310ce 0x269c0d980550581 0x16442cc800d006e)) (q (w 0xbe42f585ef0b0a 0x14b400d82f705fa 0x110c220885b09f6 0x66c40988670b7e) (w 0x18c054882710c6 0x128441b84a70eea 0x1d0a006c4a50936 0x1a5405e810d0b7a)))) (q (q (q (w 0x19e431786c3156a 0x66c16d85e30cea 0x11840bb8adc8037 0xb2426e8129134e) (w 0x4a42c285ee806f 0xb2417b803714e2 0x219c413800d0036 0x1dd424d84a51026)) (q (w 0x129c4378063106e 0x232c37e400d8942 0x1e5c44281810e82 0x148a01bc00908ce) (w 0x1562bf828703ea 0x20dc4378037001a 0x8ac25387750942 0x153c4d38460801b))) (q (q (w 0x18e233893910de 0x171c00d82f715dd 0x17c43fe88330a9a 0x20e440c849b094a) (w 0x2b5a053c4a10b76 0x16ec41c80a7173a 0x1284006854d088e 0x2b5c41c40a78456)) (q (w 0x11cc250854d0b76 0x36115800d014e 0xe6c30583710d29 0x18b43448a17026e) (w 0x258c610855c814f 0x1b1c20484bf0c6a 0xbf40cd83a5119e 0xfea00dc01b05f2))))) (q (q (q (q (w 0x6c11c827905da 0x24409886705b6 0x2f60e3823c8153 0x2a641380a90a2d) (w 0x48c5ac89490285 0xb6c0c6831d05ee 0x19240ce8731033e 0x216c29986f50ce6)) (q (w 0x3ec22285bf0686 0x209c05487551732 0x18a054c2db088e 0x1dd40548467161a) (w 0x2332031c2db106e 0x6a054c1cd162e 0x20642988073017a 0x16ec37088330ffa))) (q (q (w 0x129c252849b00c6 0x2b5a00dc00d0942 0x20e4239839513b2 0x6c25085bb0456) (w 0x129c252849b00c6 0x18c16b800d0942 0x128425384a50936 0x16fc42d400d801a)) (q (w 0x1aa031c5330037 0x1d4a035c12308ee 0x14bc0e6891f0b6a 0x17f41ad8390817b) (w 0x193433b87048253 0xfbc036820b1072 0x1094213872904fa 0x73429781290016)))) (q (q (q (w 0x11bc00885fd105e 0x1b8441687470b72 0x4a426a41778b76 0x60600885fd140a) (w 0x20b20dbc5bb105a 0x5dc2a685bb00ae 0xb6c23f4177836e 0x5de0068176836f)) (q (w 0x2d2115c4df1091 0xee205ac7cd130e 0x10bc319813912da 0x207439686670a96) (w 0x11444da82b30686 0x165c0e6852f0152 0x188c019884b05b6 0x137c2cb423d8e96))) (q (q (w 0x8f4239881d049f 0xd2c0ea423d8e96 0x240c576861283ab 0x444086849311d2) (w 0x2ccc54084cf0ce6 0x4e42298301087e 0x1d2c311880505b6 0xafc0f3851284d3)) (q (w 0x8841f1810b07ce 0x1b5c05381310b12 0x14fc29683490c5a 0x212423984fb103a) (w 0x17c409c85b90b8e 0x8f42a6826910a6 0x201442684a9093a 0x1d2c31180331096))))))) (q (q (q (q (q (q (w 0x151a053c00d02ee 0x1e7c33985b911d2 0x67c396803305b6 0x24c0f7406b80d6) (w 0x1ac091847707fa 0x1ae0bb800d014e 0x12c416d85c91531 0x73407089b4814f)) (q (w 0x217439987570a5e 0x13e40bc80a710ca 0x109421383ef09de 0x442fe81290016) (w 0x5dc23780330b72 0x29e035818100d6 0x4e6237854d1395 0x20e2035c06b014e))) (q (q (w 0xfbc27788951286 0x2c40184250cbe 0x442fe8129105e 0x2ebc09c846f0b72) (w 0x16ec41687670e8e 0x152c19f83c0814f 0x16e42fe85930eda 0x1ddc25582db08de)) (q (w 0x146c31484ab0e6a 0x29c36a81390daa 0x1e32053c06b001a 0x109427784f90962) (w 0x442fe81290016 0x4e616d85c908ee 0x16c428d87a90b62 0x4e609c86d482ef)))) (q (q (q (w 0x146c09c84ab0eed 0x1ac05381770daa 0xf54257406b801a 0x2d6c180845314fa) (w 0xb6c3aa881310ce 0x1ac00681610b92 0x21bc26b83fe814f 0x20dc232802d014e)) (q (w 0x29e006806b10a2 0x4e619089870e05 0x218c25e8a41104d 0x15c412089bb0382) (w 0x2254474867d0566 0xb4426786710ce6 0xa6418084531666 0x1d54070881316b6))) (q (q (w 0x12a424e82db0bae 0x17ca0bbc06b014e 0x9f416d831905ee 0x1cc43e686330cf2) (w 0x105c41384d712c2 0xd0c1418b4c83df 0x2094150885b038a 0x218c0c882db0a7e)) (q (w 0x1f3431681ef09fe 0x2584413873117da 0x135c3aa80e1082e 0x5dc4378b5b0012) (w 0x1ac0068851014e 0x1cc40c48a7c814f 0xa5c29e81b682ef 0x2d9a0c8c31704e6))))) (q (q (q (q (w 0x5dc052819106c6 0x10942e48301023a 0x135c154886f146a 0x11c40d182db0962) (w 0x3442880a70f9e 0x10fc43740a780d6 0x36416c84b109ae 0x20da08ec7750eaa)) (q (w 0x64623281778956 0x117c33a810b1535 0x36401782d91666 0x34428811d0eaa) (w 0x6de03580a70eea 0x133c4a68a6f0775 0x1a4030837f0602 0x1544413886f036e))) (q (q (w 0x127c2568837005a 0xb6440988670956 0x1dd43aa80d9005e 0x3442880a7023a) (w 0x29c3ba819100d6 0x186035800d10a2 0xfc2ef83f106d5 0x19c431c889502ea)) (q (w 0x2e0c06a80e302c6 0x12c40bf83011266 0x18409582d910ce 0x1ac0538775095a) (w 0x12ac41b80611506 0xfe03580a70eea 0x10940058a1b0591 0x1a61f787810856)))) (q (q (q (w 0x184238803f10de 0x36006806b10a2 0x165201fc5bb0fcd 0x15340bc87290822) (w 0x2445618a5f02d6 0x20bc29680090bfe 0x20b43a385b90122 0x16ec3b387e70dc2)) (q (w 0x98c4164061801a 0x18603081610b76 0x17fc035c54d0b8d 0x1284115874a814f) (w 0x16e404880a701ab 0x18600680610c4a 0x10a071c6250fcd 0x194430f86cb1116))) (q (q (w 0x1b1c35f80dd01a2 0x1044564887312c6 0x5ac0bc87290087 0x14c42dc882f14be) (w 0x1b8441987fd00e6 0x2442588447173a 0x2423482630bfe 0x93c416411d8942)) (q (w 0x38c048811d0e96 0x476006806108d2 0x94003815f02d9 0x7cc2928095004e) (w 0xafc11482ef048a 0x98c012c16b1246 0x153414d85d70066 0x92013c0090bfe)))))) (q (q (q (q (q (w 0x12ac3b580090536 0x4742a68027105a 0x11cc22a80e30bfe 0xcc006806108d2) (w 0x7c5d140258bae 0x21cc1b88377018e 0x13044978963125a 0x5ac0bc87290822)) (q (w 0x98c252849b128a 0x1ff441680730a62 0x2445ce86e11066 0x7e00480e30bfe) (w 0x24400f85b901a9 0x183412c401f81c6 0x2b2435e88ff112a 0xc3c260816b0e52))) (q (q (w 0x98c252849b09f6 0x20b441785c90a5a 0x2e7437088330ffa 0x16e42ff8091088e) (w 0x9e004800d01c6 0x31e09b853f0c59 0x18b43448a31025d 0x16a40f883f881ab)) (q (w 0x7142b0821b0b42 0x35436586ab081e 0x5ac0bc872d00de 0x17fc2a6829b128a) (w 0xd24019884b0a5a 0x2404885b91092 0x1d2c31184ab0ed6 0x38c00f80270942)))) (q (q (q (w 0x111c01285bb00c2 0x1bc200fc5d7001a 0x16ec071402585c2 0x3dc0ac89ac804f) (w 0xcc250883900c3 0x35600485ff04c6 0x38e1b88377073d 0x3da06ac5bb01a9)) (q (w 0x354013411d95ca 0x212206ac01f001a 0x16e40bc881d018e 0x5ac4a281c30e4e) (w 0x1d2c07080331096 0xa6c08e41618012 0x242dc80330a9a 0x20b4255876b02c2))) (q (q (w 0x1fac42982050786 0x7e006801f01aa 0x35620488b10795 0x209c3988bed03ed) (w 0x7c42cd81fc823b 0x27c04189ad0186 0xa6c0d2816b1786 0xc3c12c41618012)) (q (w 0x172427d852d0606 0x86a0b1c89511fe 0xa1c0fa80d30052 0x2b2435e816310c6) (w 0x204c43381610e62 0x8740d941618536 0x216c4138161134e 0x2c341a781b282c3))))) (q (q (q (q (w 0x586428816108ce 0xa8c1be89bb0a31 0x19b40e985b7072e 0x196c34a86130872) (w 0x5d41c783e90776 0x44431d86d90d86 0x1c5c38787110e2a 0x218c27d88770992)) (q (w 0x7d40a6823905ee 0x277449182bd03ce 0x31407a81251356 0x61c2df885b02c2) (w 0x20dc4098867088e 0x1fd426088510b92 0x1dd424d84a5001a 0x31642884a1094e))) (q (q (w 0x58641384671619 0x1b40cc85330085 0x69414f89bc8087 0x218c298811d125e) (w 0x1cc029838d009e 0x192a027c36d104e 0x89a029c00905de 0x1b2c445864d0792)) (q (w 0x2644316863111d2 0x6945e180530216 0x1cc29980430e62 0x204c433800d0fea) (w 0x20dc42d81cd030e 0x58425387750942 0x129c3ba84a1106e 0x4f420080c080a7)))) (q (q (q (w 0xa7c20380f502ae 0x24bc0d98099034a 0x13c0398533023a 0x1a0c231882706da) (w 0x16fc42d8053134e 0x129c3ba800d0fea 0x31426084a1106e 0x7c4288755030e)) (q (w 0x6ac0128556809f 0x18b431588e9112a 0x3541dd8653026e 0x14e03981870b92) (w 0x27c173815f02d1 0x41400381a51786 0x1cc40218160800f 0x3564098867000e))) (q (q (w 0x262409b8a210aa9 0xeec0b9864e820b 0x37406886530c12 0x14c43181f9020a) (w 0x61c40988670072 0xe62998073039a 0x55c270840307ed 0xe40d9809901ea)) (q (w 0x10c39881a5053e 0x175c4098867072a 0xe64288755134e 0x1d0446c81570701) (w 0x209c233846114ea 0x216c06a89a70072 0x1fd402785d10b7e 0x1dd424d84a5001a)))))))) (q (q (q (q (q (q (w 0x175c2508837094e 0x21443aa80c50982 0x18201cc009003e 0x214425387750bf2) (w 0x1fd401c886f0716 0x10e004801f001a 0x1284027c5bf106d 0x44407183de80a7)) (q (w 0x139c4b1892f0d8e 0x34406e818700e6 0x14c42d81cd10e6 0x126c252881310ce) (w 0x20dc01b882700e6 0x129c3ba81870942 0x2fc024809880a7 0xa7c003813d014a))) (q (q (w 0x101c2088731034a 0x28b425887c700a6 0xdc413800d0fea 0x129c3ba87550086) (w 0x128441b803910de 0xf62003c01f10a2 0x218c2bf822f159a 0x209c003852b0a62)) (q (w 0x21bc02180370bf2 0x129c41b87750072 0x7c42887f50942 0xcaa003c009001a) (w 0x32c0ad8165060e 0x109437e89ed0932 0x11941c384ef0f96 0x180c3ba84ab106e)))) (q (q (q (w 0x343fa829b000e 0xde0048c10803f 0x1fd4003801f803e 0xc140f64039801a) (w 0x26ec50188990bc2 0x18ac15188ff112a 0x209409b866103a2 0x5ec17180d90b92)) (q (w 0xf34258881310ce 0x1dc45f68731093e 0x1dd4255883708ca 0x14b44378755072a) (w 0xaa400a885b10c6 0x343fa80070072 0x240fa867e802b 0x5414385a90ada))) (q (q (w 0x343fa829b0c06 0x1c01c82a9084a 0x1c00687f5006e 0x5426b801e802b) (w 0x5600687f5000e 0x10ac41b80b709f1 0x7e301802d08da 0x154c0e687890511)) (q (w 0x2d0c2df84eb10b6 0xe1c3ba875510c6 0x180c23287cb00d2 0x26c1a68022805b) (w 0x4b408681110c12 0x257c31686490cca 0x18c42d81cd0a02 0x1cc4016850d0b7e))))) (q (q (q (q (w 0x11941c3877102f2 0x12ac06c82e3106e 0x1cc30188130eea 0x1fd400f8827002a) (w 0xdc3aa8007001a 0x56003800d0fea 0x244e6823317fd 0x8e3138746803f)) (q (w 0x16ec3af84ab0fcd 0xb8c0e68824805b 0x5e42dc8767105e 0x29c04883950e4e) (w 0x16ec0118baf0ee2 0x2c21284f90352 0x17f423780110252 0x164a01cc015000e))) (q (q (w 0x16ec01180390956 0x29c04881a9072a 0x2c21284f90b72 0x17f423780110252) (w 0x82a01cc007002a 0x167c13985610a42 0x2d7a021c1cd07b2 0x9941608afb08b2)) (q (w 0x10c2c7826b04de 0x1f9c0dc80e10a96 0x1ac297806d0b76 0x1fb401684270e46) (w 0x13bc01c873f0fde 0x17f4094800b084a 0x11bc28d85b90022 0x3400380150066)))) (q (q (q (w 0x1dd45cc80ec800f 0x214425084a7106e 0x1fd4003812b088e 0x180c1db400b801a) (w 0x343fa800b08e2 0x4ec013400b800e 0x4600680070016 0x440c0813b0059)) (q (w 0x1e00680070016 0x1702005c009046d 0x244d6400d8012 0x5600488f48023) (w 0x2a2a013c0091361 0x24566402d8012 0x10e0048bfe8073 0x2b92024c0090cdd))) (q (q (w 0x2434040538012 0x18e0048a7880c3 0x1cf2034c0090659 0x24149406b8012) (w 0x26e00484828133 0x11d205bc00904c1 0x2414240c58012 0x260048a5c81ab)) (q (w 0x1cba071cbb30411 0x94c1b180bf080a 0x2a84198804304a2 0x2fe30184310362) (w 0x22c2928035137d 0x106201ac0c90366 0x7c05b40ed8352 0x137c418401f8352)))))) (q (q (q (q (q (w 0x128441840b790aa 0x2fb40c7812e820b 0x194c5f4410d8e62 0x4761f688fd0776) (w 0x4a631585b50421 0xb6c18b8bcd15fa 0x4b600388450226 0x2fb408681290965)) (q (w 0x3640038827108a 0x56e14f80be8253 0x2a094c7550252 0x26442d41018202) (w 0x106c37e415f90de 0xb5442d85450efe 0x204c19780c5059e 0x180c003884510ce))) (q (q (w 0x180c5dc80c482c3 0x4bc175839c82c7 0x209c3988bed0822 0x159415b885a82cb) (w 0x101c17085d50ac2 0x17243068571046a 0xec44378aad0c2e 0xa6c2538775034a)) (q (w 0x61c08987f51026 0x21141b984bb0eaa 0x20dc0b28b77000e 0x222c34687150942) (w 0x1abc35986b50c6a 0x218c1b983410d6e 0x12ec3aa81870226 0x13942488827108a)))) (q (q (q (w 0x249c2bd4165800e 0x1a5406e86ed0f06 0x18ac252812f0cd6 0x172429388fd0936) (w 0xd54069886f00b6 0x204c14d828703ea 0x61c08987f510ce 0x143441384bb0eaa)) (q (w 0x5a6003884502ca 0x15fc294835110b5 0x1bcc19d886f0132 0xdb447488871126) (w 0x2644440862d0c56 0x594286816900e6 0x44c3fa8813104e 0x211425d8755030e))) (q (q (w 0xc344374099800e 0xac45c482cf0656 0x1142d381d30ae2 0x219c2738b97080e) (w 0x155a0b2c007108a 0x21bc158860d05c2 0xde440981650bf2 0x12ec5cb804503a6)) (q (w 0x374003884510ce 0x2a3c21b8b97008a 0x225436388831126 0x18ac31a88e9110e) (w 0x61c08988670c5a 0xa6c06484bb0eaa 0x2643fa884510c6 0x25e20b2c85b000e))))) (q (q (q (q (w 0x1cc40f281a5049a 0x4bc02d80650a4a 0x1294022801901ba 0x220c54784370ab2) (w 0x1d540c3811310ce 0x218c14d80c90976 0x59400387f5108a 0x1fca00cc0990b7e)) (q (w 0x2e2430689bb05c2 0x14c07b40658b92 0x2e5c032886f0bf2 0x1af438a85590936) (w 0x1abc44386b51116 0x204c2df885b0032 0x32425d8755030e 0x1fd442288630536))) (q (q (w 0x6653580070132 0x10c065824d02d9 0xaec15f80f50022 0x129c41b87750616) (w 0x86c04587e30942 0xa6c00c81f501a6 0x6604c87f50192 0x44c0c98bf517e5)) (q (w 0x158c1a940538976 0x23344778c251126 0x18ac47486cb110e 0x42032c1cd0c5a) (w 0xa7c4ba85a504e2 0x3d625283ba8023 0x17e424d886f07ea 0x28c12a80430022)))) (q (q (w 0xa7c0d280c30182 0x171402d8731085e 0x1dd403281350486 0x14bc0e682af00a6) (w 0x20dc2df885b09f6 0x219c4098863128e 0x1d540c381130fea 0xe5400388450976)) (w 0x8c0190132 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,65969876607802838155950695660552364073),(1,1805979735667294212),(3,1761333),(4,17114169510),(5,12483674284),(6,103915527053364),(7,53198639728292135961665617),(8,9150620972043626610741),(9,574473397053927716613052989572),(10,17114325164),(11,959350843269857414),(12,9150269661033907265576),(13,16644743268),(15,1153045212618268712),(16,4362502177),(17,116558702772248),(18,1387137825308483604),(19,140750441906336),(21,564563529583925776382690467982),(22,140202632290476),(23,1116978479695929377),(24,25388475337673277540712452),(25,2040039),(26,68010047252083025527226408),(27,15101075613),(28,140203236270257),(30,19647332235236435579535368),(31,136902083248192),(32,9187505487084370067540),(33,12953575596),(34,262474421489161483201370275844),(35,125732122491488924701327367),(36,783716505653289012),(37,5192866376242752344921518994882713),(38,689131016530862120),(39,16644874324),(40,13825794191),(42,17114652712),(43,136904768757975),(44,9408879935014238273736),(47,31133308234798268361678855),(48,9445881489758954430617),(49,140754602934444),(50,3133394913512134186746978414513706838962389010),(51,18135842833758628912242693),(52,70126220906306276918108292),(53,1148544913673625793),(58,178283314408939000453610389508),(59,14362550358),(60,2048738797228021553199101069434900),(61,84121834545192),(62,123159664394264),(63,110510113611816),(65,79723788017704),(66,62871559003799854209179781),(67,84121834528808),(68,31133455808773400778055687),(69,110510113595432),(70,84122371432488),(72,16711688264),(73,110511187370024),(75,7379346223155702169641),(76,9150485864054805495861),(77,1148544908840575016),(78,1153061707238924439),(80,869289846107152517),(83,136903694753832),(84,31133566403657354145243156),(85,1013422629254963357),(86,47522051017484428944849675546773340177),(90,210471871973069588414983249937),(91,569521334664871854867128590361),(94,31133566480222945857052692),(95,123708011577489),(98,77379554359468629979152541),(99,2089338278756424830636102177161224),(100,15638011944),(105,127005405282344),(106,12483698728),(109,572004987136352281),(113,3300654586388159899672982579552849538878341124),(114,8486204891529061244949),(116,15717068780757343856017412),(117,14648255077280830267396),(118,77380403053824954267607197),(119,1148541615004549206),(121,86321663205428),(122,15053020599039849775170),(123,1153061707776008380),(124,86321931657268),(126,846760851511083048),(127,1153061705292652689),(128,986394432944570525),(129,86321663090740),(130,126458065109089),(131,140202833731744),(132,103372308125991632708026390),(134,693321382779975224727099850772),(135,3468379728164182761491),(138,31133049957863237821300743),(142,9683530061420486110305043533878771789551070552086),(143,7969898751339095335048),(144,1008922871139590228),(147,14429511720),(148,5030594715176704794810305313218582),(150,614049392018921090927793741844),(156,5030532777368660598447066291838996),(157,16711688345),(158,923344037020311688),(164,1013427027099983912),(167,257522661590274381332865359910),(168,876630),(170,842259452048605331),(171,986374640124461203),(172,17114341551),(173,15101075601),(175,74961924175749347017736292),(176,185596186699558540498440173528006575501736025629466644),(177,574474001996470880395448418461),(179,89464237222577361268318233),(187,16644735005),(206,11806353092076122742801),(213,169328750534676),(217,9798992004),(218,33551455035463848864268334),(221,1153045213155164313),(222,3800484190580992712726),(223,1153045214161739921),(224,32946918338680239438708780),(231,107598235323386772274356229),(234,517249470475213616668678894807685083234341),(235,95118829191208),(236,95118829854760),(237,125905692565544),(238,90718635196456),(239,125905155432488),(240,95118292983860),(241,1878060422603907092),(242,1026915284114505781),(248,11745419304),(249,11208286248),(250,15503515688),(253,267917366081851534907446237599729432248934993884135428),(256,96717939678192776861974537),(257,3726625148993387438100),(259,574473699359210129510244614277),(262,7969952812676565639318),(263,91820295004200),(265,11363649245956354228265),(266,128103172087848),(267,321053637829552838211739545714305557833009375828033540),(268,792724804889280552),(269,1044931881714614312),(270,10067435560),(271,257522661737848336671320621092),(272,3911092594130207391760),(273,34894767854671321805733466409742792947035095285804),(278,567650140759276068499129661478718937538581),(280,8376892688969767052955846304800777),(285,8301827553025110147208),(287,14020966714974589665325),(289,1261030437330010129),(292,1067480666646577192),(293,524933726977814206513796030486),(298,15906668685),(299,11879686184),(302,210015244501039),(303,126941269622481847775969294),(307,1720444883556638767),(319,8301741978034516303912),(320,136904835670056),(321,15638241320),(323,15638257704),(326,11879456808),(327,18135842811234582790307848),(328,6896266878941755256873348539400196),(333,12953460776),(334,8560194564996805632040),(336,15384967400829514850329),(339,58034785742125818446970933),(340,1117016417613045964),(343,3209972179399069605907),(346,103365100077108),(353,210022761750655),(354,126035017979635242799374362),(355,12953255960),(357,130307430383805),(362,17614360282429496646496306924706144276),(366,314468810017930061362248523822),(367,1441187617638162449),(370,16644833365),(372,103916399468596),(376,136896043286552),(377,105565801275445),(378,103915594154037),(381,136903425425432),(383,13134550210374361587757),(388,68626425877109342248290100315597381657),(399,8458787381582317729345535205687316),(402,255041945365640239257001074710),(403,8302034750497564631185),(409,8301998716202987495557),(410,7969930299079226761256),(411,262470492295739760873408970758),(412,69288118900976797830923147639467089926),(414,548888),(415,6267898462954479821070139384143925),(418,314468809722822692427899871285),(419,136352395141216),(423,110513871708200),(431,9445777913566272553133),(432,1013427027905290373),(433,7674638256168252833927),(434,122113314174702019280207889),(435,959378884239335556),(436,1026937276696404100),(437,262466865185996300688509943812),(445,12752117800),(450,16644579413),(457,1035945575865442438),(467,15237582618667453587521),(468,68916667879307815548166169),(469,7969952821472054550660),(470,1013427027905683604),(472,140200685994144),(473,1744948),(474,1153047412648288296),(477,15053020595190753755202),(482,257513593465923039463133675537),(483,63473212966837899587181743815665336364),(484,169328750534692),(487,1013420427614298152),(489,3969951890496510226617671305375279993627983908),(491,9445777926760680521892),(494,1720444883154165807),(498,20937430271891785886033951411335774216),(501,1148544913942257870),(505,128452427041132916653998094),(521,1261055728781828116),(522,262470492148165809933201719312),(523,140202833797321),(524,9445849982156366487712),(526,8227639716774842466329),(527,972894628239057032),(528,6936754982421794029713),(529,572004985794371609),(531,9445746394416463192209),(549,4501460453284643151904),(555,38387896273750158727315488),(557,4685959419219667189792),(558,140202833830081),(565,886464203882927368394676707396),(581,9445746397715535241369),(586,1032507282617034218340138524713),(587,67402300209277263400869908),(593,12986944724889437282336),(602,75263528432284618715373593),(603,1876020),(606,126034243319974085320417305),(609,25691887514817985297719318),(611,86442881931259165788028945),(612,38387896201690913408499734),(616,1153045213155106961),(618,123709689569486),(632,74958714050410722481479742),(638,69288037731720674820661510648021286918),(640,1032507282617047744532183425065),(641,140202833797273),(642,419245490041708581165140276767419340472324),(643,1153045214162182304),(644,126034354072502719557902372),(647,3948067158065498464297),(648,1148545463832068136),(651,1144050651304042549),(654,262470492037476332790977060868),(655,89464348029149190027550728),(658,1044931881580167208),(667,28135088598325862856129281189829694053922877267972),(669,140203236532414),(671,126034317179014572138733593),(672,16644735169),(676,5192928278081047176273927941259398),(678,16712015912),(684,16644276321),(687,1581108),(695,130307430383788),(700,314465182650125865319953457184),(709,58492522448082074931991714695353958441),(718,89464532510094128935411720),(727,7969952819276588228761),(738,1012719580152844824450391343129),(741,136353803935839),(742,15237582622516415488022),(745,10330505473188882989061),(755,136904298405928),(761,140202833797310),(772,49183545467200383874201322732220628996),(775,348487696004440002534734020736067202261188),(776,1823994134176776196),(777,1842008532686258180),(778,62870636653085369849487502),(779,29319919505397767626555414),(781,140754200109209),(783,3547445),(786,123158187909184),(793,3514649),(794,3547417),(797,3547423),(799,10330568516987066195975),(806,3481897),(808,3547433),(809,15089733919008555704326),(810,1783483730447679532),(814,972894627769163909),(820,2150190453584585897409895756611588),(829,3547457),(837,136904834859108),(838,3481929),(842,14610298737421724516418),(847,77380624464302782478557360),(850,572004985794273297),(856,572004986935361601),(858,3514711),(869,3416421),(870,7379400237759766896661),(876,3449191),(877,3481959),(878,14942245541958624911366),(879,1013427027301343385),(883,123159665344598),(890,126034354072493372836585513),(892,11363649242107258052633),(893,51177427936563469212387987541813526534),(894,136354073264332),(895,117658213859413),(897,84633957858827069777190932),(898,1441221704109391897),(901,139650863194285),(910,136349710737540),(923,62569032400989367489888392),(929,1787965337627713540),(944,972885831676248197),(945,1148541614735728785),(956,9445746397715736240273),(957,1121520016635379784),(960,140202833805519),(962,572004985794428960),(967,1148545463630962895),(969,99135643833552435346219033),(972,28412966877251568299933721),(976,9371972920119111884869),(977,2398355975300804935697),(992,15385052988466640101453),(998,84627943648315083336130577),(1001,2039860),(1002,4686022481711225905177),(1009,9150490364358582894632),(1029,9150648037628500541540),(1042,18135842811238431282331656),(1057,15638257736),(1063,17114169494),(1072,1540278906820042759),(1076,32040297616812779986280454),(1080,12618036868861838114889),(1082,257506036793989633953746829320),(1083,210015244501054),(1084,1540282755446382614),(1087,28412966809682178847457288),(1089,1540284404713701401),(1091,3383639),(1092,2810185),(1093,3416445),(1095,31133049971391630768676889),(1097,1540282755446104086),(1098,3383679),(1103,119307279958088),(1106,119303454654488),(1110,139654687866977),(1116,3416405),(1121,572004985794428953),(1122,160950945671151468505186172948),(1123,26296534923592883908059156),(1127,262470492037476332793191841836),(1129,32039670517597262464794668),(1130,136902620020788),(1134,1228863),(1136,17114341526),(1140,3416373),(1150,3579060206902842753046),(1153,15384967400829514850324),(1155,122060488810643),(1163,89464237222577360865640456),(1169,12953419926),(1170,3449175),(1173,3449161),(1175,257520848090832965900962103304),(1179,3449129),(1187,3468379745757778149401),(1189,8412616123095850721344),(1191,77380034150470326601253037),(1192,1153052362061512877),(1193,16711950537),(1194,136903559659604),(1200,1148541614937055377),(1202,136904567431384),(1203,6653125571957956327228293180325929),(1207,267426484283635815526437519368),(1208,11363487112520941248532),(1211,2398355975300804952081),(1216,89464347903048400192700433),(1217,10367642179909597126688),(1221,12101951365465422479368),(1222,1445738495661514760),(1225,136903425556564),(1229,12618144960200697258009),(1232,1387137825644060713),(1235,136353871487108),(1237,14429765779),(1241,841868142865338988141386137620),(1242,31434469571377318393446417),(1247,8560302678878136598664),(1248,13208332683068834390054),(1250,1013428677173059744),(1255,140203236565190),(1256,1441187619047546897),(1258,1153045214162165920),(1261,7969898751339095335045),(1272,127558852092039),(1273,140754603008222),(1274,15503376519),(1275,108202919607636519171989542),(1277,51178016225478991900676069276831260692),(1280,1433750),(1282,9445854485755523735705),(1283,4685864843627962171424),(1288,572004986935320598),(1289,210015244443713),(1293,140203236532443),(1294,1153058409174278297),(1296,3137817),(1301,140754602934465),(1305,8302034751047790207121),(1306,1013422626637553797),(1309,572004985794371613),(1310,519972560299795235629690440237428496515116),(1311,1153045213155139737),(1313,1153045214564425873),(1315,1783483732259881026),(1316,1441221704109482016),(1318,175926223003680),(1319,1265563178176782358),(1320,30527775260712291088408584),(1322,1148545463832068262),(1323,1783483730917580844),(1325,123708548587673),(1328,140203236335782),(1329,14905446628855839596585),(1333,16644735073),(1334,257511175503540295367743766536),(1339,28412966877236173258014740),(1342,38387896201692564689485856),(1346,1860056472475123774),(1347,38387453479834795660148768),(1350,257515709381282286892631638024),(1355,936861435589664925),(1359,12544240881519320178708),(1364,89464237222577361335427080),(1365,107598198429891477224464425),(1367,1148541614937514185),(1373,140203236335814),(1391,14362001460),(1395,1585320400987488321),(1396,17114652865),(1400,77380439978843247753101464),(1403,99135754523020228232028167),(1405,9445795942809799827632),(1406,18135842874288826065534996),(1415,1013427027637182621),(1417,70126220946839223790018693),(1422,26297162157915840696205332),(1425,15680200877151237996552),(1428,1261055728781828104),(1431,1153045214162190431),(1432,1148554259522642124),(1434,720662262378037309),(1436,2695489),(1437,12618036865013211799574),(1439,7563957791726800871560),(1440,9445881511201511907504),(1445,8302007697010741919892),(1450,126034243319966938024804357),(1453,136349642924065),(1458,591805464962424588981524570308),(1464,1585320401457192977),(1465,31133566520765789206003734),(1472,89766579484054497595400233),(1481,1153045214564819104),(1487,1116979029519540358),(1497,2150190453584401461496005454520324),(1501,117111478493317),(1503,1540300897388216345),(1504,10330568534581466963993),(1518,13134550211474074664996),(1519,11363464594523139940357),(1524,232759023736076107084845989908),(1526,1117002668414541833),(1529,1261055727976554521),(1531,9445881510102470025350),(1534,1013398437112283152),(1536,900803494196871191),(1537,586815014419263926450411569160),(1538,15089819494548301324294),(1540,84633957858852360759353369),(1541,28412966764657727915630612),(1545,16644276309),(1547,11806488200064071442464),(1553,8560262142083443753095),(1558,9187491944945446731924),(1561,680113368560451649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x22542e683dd0369 0x402029c62b1306 0x28c12a85a30b06 0x4f41f080c30dfa) (w 0xeec217829f034a 0x90c2e2805b0e62 0x16fc2528053026a 0x129c24d88370eea)) (q (w 0x210c574886f0942 0xe5400c80110a1a 0x219c40981870132 0x1c42281130fea) (w 0x12c451540118eaa 0x221c4cd810910de 0x1dd406c810d0c56 0x44c4318037017e))) (q (q (w 0x180c3aa8007108a 0xa6c413801110a2 0x27c404a40198fea 0x34c05f821b0052) (w 0xa6c00c828703ea 0x663fa801110a2 0x2dcc17f83c90cd1 0x16fc42d84fb039a)) (q (w 0x1b2c2e9813301a2 0x1adc35786350c3e 0x219c40984cd1336 0xc9441b853100e6) (w 0x21140898019104e 0x312014c755000e 0xa4437830d02b2 0x218c09487750c06)))) (q (q (q (w 0x1d5400388450226 0xa600888510fea 0x1cc4184862b0485 0x14c4014829f052a) (w 0x211408987f510c6 0x444288755000e 0x57a014c019104e 0xa3c5f481cd099a)) (q (w 0x44c06c817b05c6 0x1cc3fa8007108a 0xa43aa88270032 0x1fd400883468033) (w 0x10a00cc0190eea 0x14d40b185a90ad6 0x268443440298c06 0x224c48b816706ea))) (q (q (w 0x221c32683c9089e 0x18b4315863111d2 0x1782029c1cd00e6 0x16c17b812f1442) (w 0x15bc16582490656 0x16fc23c8b6506ae 0x172426684ab106e 0x2bec00388450226)) (q (w 0x10ac06485a70ae2 0x36414d86030032 0x1fd401b877502f6 0x2563aa801110a2) (w 0xf6c01684e9075d 0x3dc1c986fd04a6 0x21bc22e8b410762 0xa6c1a78afb012a))))) (q (q (q (q (w 0x1fd430180070192 0x4442880190856 0x23a437c885a812b 0x2fcc41b862d0b7e) (w 0x1d5400388450956 0x6ac1e34099812a 0x1ad430f8715004a 0x2efc254849d0d6e)) (q (w 0x38421985c9099a 0xb40c1841c804b 0x58414f82950e62 0x94437830d08ba) (w 0x2c3c0d4883701c2 0x218c04a80990eea 0x1d5400388451026 0x643fa801110a2))) (q (q (w 0x5ec1718be8805b 0x8ea04ac11301b2 0x2bec014805b04aa 0x1cc431a829f0266) (w 0x251c43c81830d6e 0x1dd4587883701c2 0x1ac43784cd012a 0xe54215802d1086)) (q (w 0x1c42281130032 0x4442886030eaa 0x129408e40118fea 0xb6c08984bb0936) (w 0x209c42288671026 0x44428819b000e 0x17dc4f940198eaa 0x1e14096886f10c6)))) (q (q (q (w 0x21143ba802f01b2 0x643aa8007104e 0xa6258801105b6 0x76c28584071315) (w 0x216c14183b50ad6 0xb6409837307ca 0x15fc50d894f14a9 0xb4431828703ea)) (q (w 0x18c4346806304ae 0x17dc08988271652 0xb6c3aa878510de 0x6400388450022) (w 0xb45218bec805b 0x2d6c3c2886f0bee 0x1d5400388450052 0x12c400882db0032))) (q (q (w 0x12ac027885a8053 0x209c014807314a2 0x17aa016c0110eaa 0x1cc413e831905ee) (w 0x19e4016877512c2 0x2f0443786330bee 0x12c40148b5b0f0a 0x1d540038827108a)) (q (w 0xa600882db0032 0x12f4159824103a9 0x23a444581e31206 0xa1c288402d85b6) (w 0x21bc1b6837310c6 0x2d6c089878510fe 0x1d540038827108a 0xbe014801105b6)))))) (q (q (q (q (q (w 0x1d5400388c31089 0x216a027c01105b6 0xdcc4318053139e 0x44c5e0887f06da) (w 0xbc027886f16b6 0x209c008884510ce 0xbe0148755000e 0x1c42280950ee9)) (q (w 0x13d2014c7550052 0xa40d38b3f1662 0xa34027886f0bee 0x16c5f680730862) (w 0x1d544138019005e 0x1c26688448033 0x12ac55788368053 0x92457d402f8032))) (q (q (w 0x17dc03180c904ae 0x129c0178850809f 0x12c43ba802910de 0x17432980f4805f) (w 0x17600385ca80a7 0x22c37e89070fc5 0xed412b878f06be 0x18c21580c9009e)) (q (w 0x454148404f8bee 0x16fc4e7883710c6 0x13c0e681cb10b6 0x44c2da844d06da) (w 0x23a445c8887055a 0x4dc412862d0c56 0x12c41ca8755108a 0x1c00c802f05b6)))) (q (q (q (w 0x2144014886f0022 0x2584398406b80ba 0x384035804f00da 0x214455788370eaa) (w 0xbc014886f00ba 0x13d2017c0190962 0x21442fb842b02f2 0x12c4014886f00ba)) (q (w 0x302a014c02f0032 0x1d54003884516b6 0xbe00882db0052 0x13e30b840d00a5) (w 0x2114008842310dd 0x2982029c755000e 0x13c43f405d83ea 0x1294022404f8936))) (q (q (w 0x219c1b6851110c6 0x13ec28c406b8936 0xec36d805d10c6 0x1acc252841507ce) (w 0x113c30b804f00ea 0x204c064806b10fe 0x34406e839510ce 0x66c014849b00a6)) (q (w 0x38441b85bf10b6 0x1d540898019005e 0x17600388450022 0x23a444388930425) (w 0xce2035c62d0c56 0x1afc045c67b0402 0x22c35740958d8e 0xf8c441408b8d6e))))) (q (q (q (q (w 0xeec04a84e70116 0x1ac594863f0b8a 0x126c089805d094a 0x211443388130336) (w 0x216c0148395000e 0xbc07088370b7e 0x4416d80190eaa 0xeb45988aae8023)) (q (w 0x20dc029801110a2 0x6401780cf01c2 0x9740da40118eaa 0x12941b988950b9a) (w 0x126c47e86170d7a 0x12ec208818b16e2 0x227c10687748033 0x14415d4029906e))) (q (q (w 0x28405c87370086 0xa7c0a0871d013e 0x20dc39881a101f6 0x129c25080190eea) (w 0x209c008881310de 0x1cc2017c007108a 0x221c35e8b7101fe 0x12ec41380110212)) (q (w 0x14e2fc8007108a 0x218c01c80610ab1 0x4401785f900a6 0x248c1778420805f) (w 0x68407d80810e3a 0x643ba88370e62 0x204c43784a70942 0x1c42288270022)))) (q (q (q (w 0x14c57488628033 0x83200cc02f0032 0x1dd40d089db0e3a 0x12842538837113e) (w 0x1fd400c83950022 0xbe0fa82be8033 0x5bc17b80a309e1 0x248c14a82ef0652)) (q (w 0x20dc3ba81a101f6 0x21bc25c84a1094e 0x6408588270fea 0x238400388450022) (w 0xe600c810b0fea 0x4425084a70051 0xe5400c810b0fea 0x3c400b40198072))) (q (q (w 0xa628b8018802f 0x86429581e7029d 0xd345ee40398a4a 0xac442d80310a5a) (w 0x4409581c503b6 0xd0c296880a8063 0x16c10a839d125e 0x17542b080310072)) (q (w 0x112412b85b50b5a 0x222c443892b109e 0x45c08c861f0d96 0x1afc35e86c10216) (w 0x10445b886170d8e 0xdcc00c82db0876 0x209c014809b10c6 0x211400884a70976))))))) (q (q (q (q (q (q (w 0x3c30b4031800e 0xa340a0810b0e3a 0xc4398819f011a 0x26c43183730976) (w 0x1c42288270052 0x44253877501f6 0x295c0e580ea801f 0x221c18e82ab1342)) (q (w 0x1b1c35e867b0c3e 0x2f7c075403185b6 0x19cc34a888711d2 0x162c25284a30ce2) (w 0xb6c25d849b0062 0x21c41cc80008063 0x1a5444389370892 0x2b9c25186710cea))) (q (q (w 0xb6c25d849b0b16 0x9e41b788ce8003 0x221c191844904ea 0x436386bd0cf6) (w 0xc42da82a3094a 0xb6c00784bb0936 0x209c00c88671026 0x6345358007108a)) (q (w 0x87400b40018032 0x81c38e800f828e 0x1c049809b0192 0x4400084810052) (w 0x1bf40ab81b28063 0x1c7455d83830712 0x14042978bbb10c6 0xb6c01885bf10b6)))) (q (q (q (w 0x16bc07d80190052 0x400884810ab2 0x21438e81428053 0x9cc0cf808f085e) (w 0x19cc0ce83230e62 0xb6c07d818d0052 0x4424080310ab2 0x653580010032)) (q (w 0x214400881490a81 0x11f400740198002 0x3e008800110a2 0x12b413d863b0159) (w 0x284c2668a070e2e 0x27410c40298602 0x2cc4031825703b2 0xd84014886f0bee))) (q (q (w 0xb64007810b0e3a 0x6b40d187310eea 0x219c409841f02f2 0x643fa8007108a) (w 0x44000885108fa 0x131c16288ce801f 0x12b413b827b0c76 0x281c38b870f093e)) (q (w 0x6241808a130b92 0xeac277402985b6 0x213c114815d09a6 0x1dd4014886f0bee) (w 0x3340a2814d0346 0x234078811b0e62 0x11f4007804d010e 0x1c42288671026))))) (q (q (q (q (w 0x1fd4008800110a2 0x1ac43fa400f8032 0x3c41b84330032 0xa6017886306e6) (w 0x68c0a0821d173d 0x442884ab0eea 0xc600788370022 0x1494598825700c5)) (q (w 0x1dd414181df146a 0x218c0de84ab10b6 0x284443785f70136 0x2144018810b0e3a) (w 0x643fa80110002 0x209c00788370866 0xa200cc007108a 0x4400c804d0236))) (q (q (w 0xa64138007108a 0x1bf2009c3d70025 0x4c1b4878f0156 0x12ac3ba8b9f02ae) (w 0x85415f8257041e 0xa443785f7109e 0x13403d80870236 0x214400788370032)) (q (w 0x792007c0110002 0x7cc14e82b90e16 0x12ac41b85bf002e 0x51c52d83cf0eea) (w 0x24c24389bf0ec2 0x32400088510022 0x95c2a44013801e 0x4c2fb884f043a)))) (q (q (q (w 0xcd40648007005e 0x4400784870856 0x5da009c00110a2 0x1dd4009871d06ba) (w 0x24c06483cf137e 0x2144008800f090e 0x2cc4245400f8002 0x17dc23e81af138a)) (q (w 0xe141a287f48027 0x21bc41388671026 0x2ca00bc007108a 0x91c051861506c6) (w 0x660b782a705e6 0x2144008847d02ed 0xe9c33840298002 0xb64180827d0632))) (q (q (w 0x6bc0d687f50e62 0x44003884502f2 0xc60008851001e 0x704057857307e5) (w 0x140427c85d5080e 0x1c4c24f84ad1116 0x10c43b82390e1e 0x12c417a804b05ee)) (q (w 0x204c301848b004e 0xb8c29883730052 0x3c25588370b92 0x218c0188007108a) (w 0x442888270eea 0x88a013c86f0022 0x99c2ce849f095a 0x19d444a8501126e)))))) (q (q (q (q (q (w 0xb7c22d86710ce6 0x9c3fa827d032a 0x12ac41b82e30b92 0x14c401488671026) (w 0x1c43ba886f10c6 0x9e3988827001e 0x2112018c17f0f09 0x1dd443780071476)) (q (w 0x2144013815b0fea 0x27d404b40278002 0x6bc20f865d0e3a 0x2144008800f0a82) (w 0x5c41b40398002 0xe60148038802f 0x19cc41b84950035 0xe43fa82df0956))) (q (q (w 0xb8c014800f0e62 0xc43fa4029904e 0xb8c014803182b6 0x1c422886f004e) (w 0x9e3ba800110a2 0x214400880130a81 0x140400d40138002 0xc8c41b867308fa)) (q (w 0x442880110956 0x9f4413853105b2 0x4c3fa8195001e 0x1922014c775004e) (w 0xb6400d8aa90a02 0x9f441380710eea 0x9c00987f5001e 0x6e01488628027)))) (q (q (q (w 0x11f44ea8b310ef1 0x1cc40bb81ad0bee 0x2144008801b0053 0x6e01387750002) (w 0x1e0429983eb10b5 0x9c413800f0026 0x4428847d0036 0x1dd425588370022)) (q (w 0x443ba80270052 0x2112009c00110a2 0x1fd400780070d4a 0x44288013006e) (w 0x16fc015401b90de 0x28cc0d183bd0806 0xd9a013c6df08fa 0x138c00c83bf013e))) (q (q (w 0x28cc36f80fb004e 0x4c0d1803708fa 0x214421880070022 0x6c39880170002) (w 0x2aa41a48b80802f 0x2ce418c401b8a66 0xdcc29882f70746 0x1bf450d88630bd6)) (q (w 0x17dc27a8b93080e 0x72c29b4027820e 0xc644c08209038e 0x1adc33d86510c3e) (w 0x164431853110e2 0x20dc219801b10b6 0x2cc421284f908fa 0x9f40c480270962))))) (q (q (q (q (w 0x2114433881300e2 0x1c16d8827001e 0x41c2fb80370fea 0x214400981a3002e) (w 0x2200dc0110002 0xd8c05d829700a2 0x29400c8b9f027e 0x10c43b181bf0dfa)) (q (w 0xdc083801b0e62 0x5c2fb80110346 0x2600088510026 0x3c3528a5b0fe9) (w 0x442880110012 0x1cc4003884510de 0x1dd417180308027 0x44288013108a))) (q (q (w 0x2e7a00bc86f000e 0x1c740a180cf13f6 0x8fc1398275010a 0x19ec30f888b0636) (w 0x284c18087170e1e 0x5c01b87f505b6 0x10b404781ad0b92 0x219c409886f0026)) (q (w 0x121c0078007108a 0x442880110012 0x10ac24384ee8027 0x214400880090bee) (w 0x231200bc0130002 0x5da00cc0cf11ba 0x5f40e68019075a 0x2cc4199871d05b2)))) (q (q (q (w 0x1fd413e8007002e 0x24009800f035e 0x443ba800110a2 0xd641f5860e801f) (w 0x1364007885b0a8a 0x121c00380171662 0x17dc004842b0022 0x6ec00088510026)) (q (w 0x4400480130bee 0x1cc2007c00110a2 0x44004800f09a2 0x442880130bee) (w 0x2400985f7147e 0x6008800110a2 0x1fc2004c1cb00cd 0x1fb2007c7510276))) (q (q (w 0x171a008c74d0276 0x1dc3a440138502 0x12143008012802f 0x1d1409d87e48027) (w 0x6e082884a8033 0x2552013c601003d 0x1bfa014c001000e 0x29c1ca848d004e)) (q (w 0x1c09587e90122 0x9e00080290876 0xa3452182c30b4d 0x1c3c3e6872b0862) (w 0x12ac01687690c5a 0x17f42a680e10b92 0x1c21d80270dce 0x16a2015c0290002)))))))) (q (q (q (q (q (q (q (w 0x10c4146884f0492 0x1bc098872b0216 0x14fc063862d00b6 0x211c2dc883d030a) (w 0x384019883f0056 0x9c37385fd0a9a 0x400380290876 0x1c00086e70ef6)) (q (w 0x242013c0290876 0x1c00087e9096a 0xae01380290876 0x1da439584971485) (w 0xb6c07084ab016a 0x9c01586e70bfa 0x4014843b000e 0x193407182ac805b))) (q (q (w 0x18b431881c711d2 0x9f43e689b50012 0x1cc29880e1032e 0x15a407789608063) (w 0xd0c255850b0ed2 0x209431681c50542 0xc43958185026e 0x1cc2a1802d108e)) (q (w 0x20fc42088010752 0xb6c01380e10066 0xa421d802b0dce 0x211a016c0070002) (w 0xcfc1d78c2317ee 0x73405482b30686 0x121421585b9107a 0x17f4016881b0a96)))) (q (q (q (w 0x9c01582db0dce 0x20fc014843b01c2 0x9e0008033000e 0x4ac2a6839515e1) (w 0xfa014c0070002 0x4014802b8122 0xb62dd80008053 0x401485ff007d)) (q (w 0xc62dc80408053 0x1c053801308f6 0x4014803f0002 0x14b4037896e8027) (w 0x1c6c1b984fb0692 0x1584255876f0eda 0x7c2dc80bf0d3e 0x9c2a680330bae))) (q (q (w 0x4ac053848d0536 0x2441ca80070876 0x13a41d8401f8002 0x300a014c29b1456) (w 0xdcc27d852d00de 0x21743d087330d3e 0x16e405f802910ca 0xa6c1ca848d003e)) (q (w 0xcc0038091014e 0x10ec000854d0256 0x4c312801f804e 0xdcc1188b228053) (w 0x13ec29686a30d4e 0x1fb44a589b30fca 0x1fbc01485b912a6 0x4019801f0fc2))))) (q (q (q (q (w 0x9c00980e10866 0x17f42ff8624803f 0x4e0008013003e 0x1b6c01d83e70a31) (w 0x13c3598075082a 0x114227887f0c2e 0x2fa425280dd01a2 0x66c09081130936)) (q (w 0xb6c1ca8485105a 0x20cc3fe804109f6 0x16e42dd882f1062 0x9c01980070b8e) (w 0x7e00980010a9a 0xa942548b550089 0x2bf458e862d098a 0x44c014c4130f32))) (q (q (w 0xcc00d884d1092 0x128407084330876 0x4c013801f05b6 0x215200dc0010b72) (w 0xe616d80e100f2 0xe41b981131639 0xe607084330066 0x208c40f8c010051)) (q (w 0x6c4a980391042 0x384219812b0066 0x4c013801f05b6 0x4c0c280010b72) (w 0x7e21180268037 0x22b442940138026 0x6c2f880130bfa 0x19409a40138002)))) (q (q (q (w 0x2da00dc1cd055e 0x4c00080330b72 0xa444780308053 0x9c0098001072a) (w 0x1f9a01cc02d000e 0x2443f787e1004a 0x400980330072 0x7e00f802d004e)) (q (w 0x1c1ca85bb0061 0x96000802b0002 0x10ec009888f0051 0x92014c025004e) (w 0x308c5fb402b8942 0x1fb405e8343075e 0x1fac242842b0b72 0x1fbc2a585f10056))) (q (q (w 0xa404887e50fee 0xcc003802501c2 0x9600f80010026 0xa601985bb1061) (w 0x54a015c9510029 0x19ec31d8171149a 0x220c30b86b707d2 0xc02283bb0c6e)) (q (w 0x17c0878613094a 0x2425381210226 0x20cc3fe82db0936 0x4c272819b005a) (w 0x9c0008029004a 0x23a436583d28007 0x18b426584c504ea 0x734594801b10ea)))))) (q (q (q (q (q (w 0x61408984fb0a5e 0x1ca40d384f88013 0x614125800900da 0x264c0e682db0226) (w 0x20b42f884850856 0xb441c87fd1032 0x4c01380290006 0xe4012801f0002)) (q (w 0x130c27e862c8007 0x2152004c1850826 0xcc2dc88c7039a 0x202408980088037) (w 0x2616d80e10b72 0x45400481cd118d 0x10cc07082db0036 0x4c01380390006))) (q (q (w 0xbea001c0250002 0x260018001005a 0x22009c5b90001 0xb1c39f401b8942) (w 0x1c00d807d0bce 0x240a00fc0030002 0x270436b86cb045a 0x42c15f81e7043e)) (q (w 0xd2427d81bd0a5a 0x7c16d80130e9a 0x10cc01985e70e9e 0x6c03e80170012) (w 0x7e00080070006 0x17f4502850709a9 0x7ac10b40258912 0x39c10f86c90da2)))) (q (q (q (w 0x2aac27d84a901ae 0x441018349039a 0x3c17885310026 0x7c00b80090002) (w 0xd12007c0070006 0x46004800f067a 0x15dc53180b104bd 0x184437d85050db2)) (q (w 0x2ecc0448515066e 0x6ac1a585b3054a 0x23a448182ad12e2 0x3c16d8433067a) (w 0x5c1b987510012 0xcc3a78531000e 0x4e00f80030002 0x45c521833712cd))) (q (q (w 0x2cec43084b10996 0x10cc34486af10e2 0x9e2988373072a 0x14c4430888915ed) (w 0x27dc0ff82aa8053 0xe8423583e70b66 0x1acc34686db0736 0xa41b584cb10e2)) (q (w 0x4c06b80e7087a 0x1274011802711d2 0x17f4219843b0952 0x3c16d801b00fa) (w 0x5c1b987510012 0xcc3a78531000e 0x4e00f80030002 0x19240a5805b0c11))))) (q (q (q (q (w 0x39437a80470346 0x73406780d701ce 0x14ac34582030692 0x17f419e80330b8e) (w 0x2400782db003e 0x1f400080130912 0x8e00380030036 0x5a013ca1d10ad)) (q (w 0x4600380030022 0x9c0088a1d10b9 0x6c03e85fd0026 0x4600080070006) (w 0x17f427984d30049 0x1db4012c1a30912 0x2400885b90956 0x6c03e80010026))) (q (q (w 0x7ea008c0070006 0x11c25486890dae 0x143c06b80e70dea 0x80c1a481cd09f6) (w 0x8c1b985310022 0x2400f800f05b6 0x3e0038003002e 0x1c001801b00f9)) (q (w 0x3c3a289530023 0x62009c0030002 0x17f400780030c36 0x6600880010026) (w 0x3c019861b1041 0x400980110bfa 0x33c6198c2c8037 0x1d944b2881f05aa)))) (q (q (q (w 0xcf441188290956 0x179c244800f0866 0xb6c00880010026 0xc00b80090032) (w 0x17f430d801b000e 0x7e00080130022 0x208c40f86cd05a9 0xb6c2f3800f067a)) (q (w 0xc00b80090032 0x9400d85b9000e 0x40098011003e 0x4c00885fd0c36) (w 0x7c418a40018002 0xe4d58155057a 0xeca003c0010fa5 0x425b40098002))) (q (q (w 0x460008ade801f 0xad2009c00103c1 0x417440198002 0x36000800c8037) (w 0x12200fc00101d1 0x446a40238002 0x9e00080f2804b 0x40a014c00101f1)) (q (w 0x42af402d8002 0xce00081dc8063 0x75a010c0010041 0x407e40398002) (w 0xee0c483c48003 0x6ca01fc5f7147d 0x20c13f402d805a 0x9601288268083))))))) (q (q (q (q (q (q (w 0x1d52021c007106d 0x2441b4045800e 0xb2024c2e5008f 0x1c0244027804e) (w 0xb4c602803c805b 0x12a424e88d30776 0x3c003885a8097 0x304c0148b4a809b)) (q (w 0x11c40048123106e 0x5c0228007005a 0xcc00d8018802f 0x9c01a81b301aa) (w 0x6c09280028037 0x2c4c034401b804e 0xd6215846d0a72 0x11b409385d70035))) (q (q (w 0x53459a401b805a 0x12c42768a7d0992 0xc0d94045805a 0xe0938027134e) (w 0x3418e898d1401 0x10400c8bed059e 0xc0401380030066 0xdc09387f50036)) (q (w 0x21da001c02d0bae 0x27443388895165e 0x11b420c81a70e62 0x12a00dc301005a) (w 0x7a40f5857300da 0x1b413e8a6d08ae 0x20dc40983270e62 0x1724225802d0012)))) (q (q (q (w 0xd8c01340418602 0x9cc3a180a5008a 0x1c140e786550e62 0x19ec3658c1713a2) (w 0x29f438b870f05a6 0x12c415484ed0bba 0x112c180801b0082 0x2441b88130b92)) (q (w 0x3b200dc4fb005a 0x218c00d87f50c06 0x6e016842b006a 0xeec020c40b0f25) (w 0x19d40888c051256 0x1cc44e889770f46 0x204c24e84a91486 0x24ac0208a3c808b))) (q (q (w 0x19c433a825b112a 0x9f401d89d1150e 0x18aa01dc301009a 0x209c381862d063e) (w 0x37c267851c8083 0x5c4bb87a30076 0x9d416e403b8602 0x204c01e81390082)) (q (w 0xf6180882700e6 0x24ac2ef83e70f25 0x29243388675112a 0x4443a1804b0caa) (w 0xc042e4844b00e6 0x8841f38a848083 0xd2409a8a8d0c56 0x9d42bc404b809a))))) (q (q (q (q (w 0x12c3a18041148e 0x1061808073009a 0x133c110851d1519 0xec01e80df0082) (w 0x1cc409849d0952 0x112c4138349002e 0xc00d804d0b92 0x20dc01b87f516b6)) (q (w 0x4ac026802d0012 0x1dd200dc151002e 0xf6004803b82ee 0x218a00dc0070036) (w 0x14cc2978827006a 0x5c0958b5b0006 0x13400d80370fea 0x14ac02b803d005a))) (q (q (w 0xe008802d0036 0x218400f801d0a11 0x8454f88790f0a 0xf3c45c8925004a) (w 0x284c3ba870f0e22 0x13401684cd0956 0x10cc3aa80310fea 0x4600488370006)) (q (w 0x21e4431810b005d 0xf3c49280250a5a 0x12ac50987750e22 0x1fd4026802d099a) (w 0x4400187550062 0x20da008c009106e 0x5e2e480090faa 0x11a00dc0030022)))) (q (q (q (w 0x7601b877501b6 0xb4008801b0fea 0x23c08f40118006 0x6e3aa8827114a) (w 0x71400d85330a11 0x1c3c16780290032 0x1e14398877517fa 0x139435284ab1426)) (q (w 0x1fd4010804d005a 0x1d5400488370062 0x1fd2008c0110006 0x740164017802e) (w 0xe0018011002e 0xa008ca4f0269 0xc4c1bd4003800e 0xcc4d3884e802f))) (q (q (w 0x6e001886f0072 0x66013800d0031 0x49c00d801d9826 0x2441b8017108a) (w 0x304a00dc00310de 0x1c7442780390046 0x21bc0048837002e 0x34609401f8006)) (q (w 0x5c3aa801f0002 0xc4378009106e 0xe40f980188003 0x7e00b884f057e) (w 0x5401c80d50431 0x7cc03f82bb0622 0x216c00d81bd104e 0xc4378009106e)))))) (q (q (q (q (w 0xb340054025801e 0x640658039002a 0x3400f80250366 0x44378113002e) (w 0x20dc60980030036 0xcc00e40018012 0x20dc00b8001000a 0x6001886f0012)) (q (w 0x4437805510c5 0x21ba000c0070006 0x2402140038006 0x12420b8002800b) (w 0x2cc427b400b904e 0x233a00ac1a7084e 0x132c26281c90f82 0x21d431682f905fa))) (q (q (w 0x9f412189770022 0x14297811300da 0xa2c00640178002 0x16c067823b02de) (w 0x2cc40088a77014a 0x1cc40d389610962 0x204c42d8867002e 0x1d5442281130042)) (q (w 0x360078005007e 0x14ec2bf85390055 0x304a008c5f70856 0x209c0088863001a) (w 0xc00580490fea 0xbdc022400b800a 0x140c3aa803b0be6 0x2c43387f50bee)))) (q (q (q (w 0xc02484d710b6 0x3c00480050002 0x218c0f3821e801b 0x1c744f981c5057e) (w 0x18c11280130046 0x3c002885b0a66 0x2a5c42740118002 0x109451a83690e3a)) (q (w 0x17dc1ca80111662 0xd92008c00f0012 0x2bdc52687310dba 0x19e400a8a9f0a3e) (w 0x101c45c864d0d1a 0x2a3431686310c66 0x123c03981131812 0x219c2fb80110eaa))) (q (w 0x14cc1a483951026 0x14010884510b6 0x1fd400780010012 0x2c00680030092) (w 0xc400380051826 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h46 h58 h59 h62 h64 h91 h92 h120 h122 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4083,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1008,(R u101 Z1997 101),Z3309⟩,⟨Z178,Z1213,Z2264,Z3635⟩,⟨Z501,(R u15 Z1563 15),(R Z2562 u58 58),Z3874⟩,⟨(R u15 Z781 15),Z1796,(R u120 Z2838 120),Z3987⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4107,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1041 u92 92),Z2048,Z3341⟩,⟨Z285,Z1229,(R u62 (R u46 Z2341 46) 62),Z3703⟩,⟨Z547,(R (R Z1631 u28 28) u64 64),(R (R Z2641 u113 113) u123 123),Z3901⟩,⟨Z815,(R Z1842 u44 44),(R u120 Z2907 120),Z4008⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4127,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1083 21),(R u122 Z2157 122),Z3501⟩,⟨Z404,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u15 Z2392 15),Z3760⟩,⟨(R Z612 u92 92),(R u101 (R u65 Z1698 65) 101),Z2683,Z3926⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),(R u122 (R u121 Z2981 121) 122),Z4029⟩⟩,⟨⟨⟨Z150,Z4149,Z150,Z150⟩,(R u85 Z1156 85),(R (R Z2220 u105 105) u123 123),Z3564⟩,⟨Z475,(R u62 Z1518 62),(R Z2432 u79 79),Z3810⟩,⟨Z671,Z1756,Z2753,Z3947⟩,⟨Z926,Z1958,(R Z3237 u59 59),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4087,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1014 u28 28),Z2016,Z3319⟩,⟨Z182,(R u120 Z1217 120),Z2268,Z3653⟩,⟨Z510,Z1583,(R Z2567 u58 58),Z3879⟩,⟨(R u15 Z785 15),Z1801,(R u120 Z2842 120),Z3994⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4113,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),(R u120 Z2053 120),Z3412⟩,⟨Z291,Z1296,(R u62 (R u46 Z2346 46) 62),Z3713⟩,⟨(R Z560 u79 79),(R Z1653 u92 92),(R (R Z2646 u113 113) u123 123),Z3907⟩,⟨Z819,Z1853,(R u120 Z2911 120),Z4016⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4133,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1106 85),(R (R Z2191 u44 44) u59 59),Z3509⟩,⟨(R u65 Z434 65),(R u85 Z1481 85),Z2399,Z3775⟩,⟨(R Z616 u92 92),Z1726,Z2689,Z3930⟩,⟨Z896,(R u101 Z1901 101),(R u62 (R u57 Z3106 57) 62),Z4036⟩⟩,⟨⟨⟨Z156,(R Z4157 u60 60),Z156,Z156⟩,(R u85 Z1167 85),Z2252,Z3570⟩,⟨Z480,Z1532,Z2468,Z3821⟩,⟨(R Z719 u110 110),Z1762,(R u120 Z2791 120),Z3951⟩,⟨Z943,(R u37 Z1962 37),(R (R Z3259 u123 123) u125 125),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1021,Z2029,Z3325⟩,⟨Z186,(R u120 Z1221 120),Z2274,Z3661⟩,⟨(R u15 Z517 15),(R u91 Z1592 91),(R Z2616 u59 59),Z3883⟩,⟨Z789,Z1814,(R u120 Z2887 120),Z3998⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4117,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u120 Z2057 120),Z3436⟩,⟨(R u15 Z320 15),(R Z1313 u58 58),Z2382,Z3719⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1657 u92 92),Z2657,(R Z3915 u60 60)⟩,⟨Z823,Z1866,(R u57 Z2926 57),Z4021⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4138 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),(R Z2196 u59 59),Z3515⟩,⟨Z462,Z1501,Z2409,Z3782⟩,⟨(R u15 Z622 15),Z1732,Z2693,Z3934⟩,⟨Z901,(R u46 (R u37 Z1910 37) 46),(R u62 Z3167 62),Z4040⟩⟩,⟨⟨Z160,(R u85 Z1171 85),Z2256,Z3614⟩,⟨Z489,Z1543,(R Z2483 u110 110),Z3830⟩,⟨(R u15 Z746 15),Z1771,Z2806,Z3955⟩,⟨(R u91 Z967 91),(R u37 Z1974 37),(R u120 Z3295 120),Z4073⟩⟩⟩,⟨⟨⟨⟨Z35,Z4103,Z35,Z35⟩,(R Z1036 u92 92),Z2042,Z3333⟩,⟨Z191,Z1225,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3668⟩,⟨(R u15 Z530 15),(R Z1627 u28 28),(R Z2620 u59 59),Z3895⟩,⟨Z795,Z1824,(R u120 Z2893 120),Z4002⟩⟩,⟨⟨⟨Z88,Z4123,Z88,Z88⟩,Z1076,Z2086,Z3460⟩,⟨Z400,(R (R u91 (R Z1388 u89 89) 91) u92 92),Z2388,Z3742⟩,⟨Z595,(R u37 (R u1 Z1672 1) 37),(R u120 Z2679 120),Z3921⟩,⟨(R u21 (R u1 Z836 1) 21),Z1870,(R u122 (R u121 Z2974 121) 122),Z4025⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),Z2214,Z3525⟩,⟨Z471,Z1512,Z2416,Z3787⟩,⟨Z654,Z1750,(R u37 (R u21 Z2719 21) 37),Z3942⟩,⟨Z921,(R u101 Z1934 101),(R (R Z3232 u59 59) u64 64),Z4044⟩⟩,⟨⟨Z174,Z1193,Z2260,Z3618⟩,⟨Z497,(R u15 Z1556 15),(R Z2487 u110 110),Z3861⟩,⟨Z777,Z1782,Z2826,Z3981⟩,⟨(R u91 Z982 91),(R u101 Z1987 101),(R u120 Z3299 120),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4084,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1010 u28 28),(R u101 Z1999 101),(R u120 Z3310 120)⟩,⟨Z179,Z1214,Z2265,Z3641⟩,⟨Z502,(R u15 Z1569 15),(R Z2563 u58 58),Z3875⟩,⟨(R u15 Z782 15),Z1797,(R u120 Z2839 120),Z3988⟩⟩,⟨⟨⟨Z61,Z4108,Z61,Z61⟩,(R u21 (R Z1059 u5 5) 21),(R u120 Z2049 120),Z3351⟩,⟨Z287,(R u57 Z1242 57),(R u46 Z2342 46),Z3707⟩,⟨(R u91 Z548 91),(R (R Z1632 u28 28) u64 64),(R (R Z2642 u113 113) u123 123),Z3903⟩,⟨Z816,(R Z1843 u44 44),(R u120 Z2908 120),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4128,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u122 Z2159 122),Z3505⟩,⟨Z405,(R u21 Z1449 21),Z2394,Z3762⟩,⟨Z613,Z1712,(R u120 Z2684 120),Z3927⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),(R u122 (R u121 Z2982 121) 122),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z151,(R Z4151 u60 60),Z151,Z151⟩,(R u85 Z1157 85),(R (R Z2222 u105 105) u123 123),Z3566⟩,⟨Z476,(R u62 Z1519 62),(R Z2434 u79 79),Z3813⟩,⟨(R u46 Z678 46),Z1759,(R u62 Z2770 62),Z3948⟩,⟨Z932,(R u37 Z1959 37),Z3247,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1015 u28 28),Z2018,Z3321⟩,⟨Z183,(R u120 Z1218 120),Z2269,Z3654⟩,⟨Z512,(R u91 Z1584 91),(R Z2590 u113 113),Z3880⟩,⟨(R u15 Z786 15),Z1808,Z2849,Z3995⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4114,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),(R u120 Z2054 120),Z3432⟩,⟨Z293,(R (R Z1310 u28 28) u58 58),(R u62 (R u46 Z2348 46) 62),Z3715⟩,⟨Z565,(R Z1654 u92 92),Z2647,Z3908⟩,⟨Z820,Z1857,(R u57 Z2923 57),Z4017⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R (R Z2193 u44 44) u59 59),Z3510⟩,⟨(R u65 Z443 65),(R u85 Z1487 85),(R u15 Z2400 15),Z3776⟩,⟨(R Z617 u92 92),Z1727,(R u120 Z2690 120),Z3931⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),(R u57 Z3117 57),Z4037⟩⟩,⟨⟨⟨Z157,Z4160,Z157,Z157⟩,(R u85 Z1168 85),Z2253,Z3589⟩,⟨Z481,Z1537,Z2470,Z3823⟩,⟨(R Z720 u110 110),Z1763,(R u120 Z2792 120),Z3952⟩,⟨Z946,(R u37 Z1969 37),(R (R Z3260 u123 123) u125 125),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4097 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R Z2032 u56 56),Z3327⟩,⟨Z187,Z1222,(R u46 (R u37 Z2278 37) 46),Z3663⟩,⟨(R u15 Z519 15),(R u91 Z1597 91),Z2617,Z3884⟩,⟨Z790,Z1817,(R u120 Z2888 120),Z3999⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1069 85),(R u57 Z2067 57),Z3437⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1314 u28 28) u58 58),Z2385,Z3721⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1658 u92 92),Z2663,Z3917⟩,⟨(R Z824 u79 79),Z1867,(R u57 Z2927 57),Z4022⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),Z2201,Z3517⟩,⟨Z463,(R u62 Z1504 62),Z2411,Z3783⟩,⟨(R Z643 u5 5),Z1734,Z2697,Z3935⟩,⟨Z903,(R u37 Z1911 37),(R u62 (R u46 Z3178 46) 62),Z4041⟩⟩,⟨⟨Z161,Z1182,Z2257,Z3615⟩,⟨Z491,(R Z1548 u126 126),(R Z2484 u110 110),Z3833⟩,⟨(R u15 Z747 15),Z1773,Z2823,Z3956⟩,⟨(R u91 Z970 91),Z1983,Z3296,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4104,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1037 u92 92),(R u120 Z2043 120),Z3334⟩,⟨Z258,(R u120 Z1226 120),(R u62 (R u46 Z2332 46) 62),Z3670⟩,⟨(R u91 Z541 91),(R (R Z1628 u28 28) u64 64),Z2626,Z3896⟩,⟨Z796,(R Z1839 u44 44),(R u120 Z2902 120),Z4003⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4124,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),Z2117,Z3467⟩,⟨Z401,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),(R u15 Z2389 15),Z3756⟩,⟨Z598,(R u37 (R u1 Z1677 1) 37),(R u120 Z2680 120),Z3922⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2975 121) 122),Z4026⟩⟩,⟨⟨⟨Z141,(R Z4145 u60 60),Z141,Z141⟩,(R u21 Z1142 21),(R (R Z2217 u105 105) u123 123),Z3539⟩,⟨Z472,(R u62 Z1513 62),Z2420,Z3789⟩,⟨(R (R Z665 u69 69) u79 79),Z1751,(R u37 (R u21 Z2720 21) 37),Z3943⟩,⟨Z922,(R u101 Z1937 101),(R (R Z3233 u59 59) u64 64),Z4045⟩⟩,⟨⟨Z175,Z1196,Z2261,Z3619⟩,⟨Z498,Z1557,(R u57 Z2490 57),Z3866⟩,⟨(R u15 Z778 15),Z1785,(R Z2829 u56 56),Z3982⟩,⟨Z985,(R u101 Z1988 101),Z3300,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4085,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1011 u28 28),(R u101 Z2000 101),Z3317⟩,⟨Z180,(R u120 Z1215 120),Z2266,Z3645⟩,⟨Z503,(R u15 Z1573 15),(R Z2565 u58 58),Z3876⟩,⟨(R u15 Z783 15),Z1799,(R u120 Z2840 120),Z3991⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4109,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1060 85),(R u120 Z2051 120),Z3372⟩,⟨Z288,(R u57 Z1245 57),(R u62 (R u46 Z2343 46) 62),Z3708⟩,⟨(R u91 Z554 91),Z1640,(R (R Z2644 u113 113) u123 123),Z3905⟩,⟨Z817,(R Z1844 u44 44),(R u120 Z2909 120),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4130 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R (R Z2165 u105 105) u110 110),Z3506⟩,⟨Z406,Z1470,(R u15 Z2395 15),Z3763⟩,⟨(R Z614 u92 92),Z1723,(R u120 Z2685 120),Z3928⟩,⟨Z883,(R u101 Z1895 101),(R u122 Z3090 122),Z4033⟩⟩,⟨⟨⟨Z152,Z4153,Z152,Z152⟩,(R u85 Z1159 85),Z2250,Z3568⟩,⟨Z478,Z1527,Z2435,Z3816⟩,⟨Z700,Z1760,(R u62 Z2771 62),Z3949⟩,⟨Z934,(R u37 Z1960 37),Z3257,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1016,Z2020,Z3322⟩,⟨Z184,Z1219,Z2271,Z3656⟩,⟨(R u15 Z513 15),(R u91 Z1586 91),Z2594,Z3881⟩,⟨(R u15 Z787 15),Z1811,Z2850,Z3996⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1065 85),Z2055,Z3433⟩,⟨(R u15 Z308 15),(R (R Z1311 u28 28) u58 58),(R u62 (R u46 Z2349 46) 62),Z3716⟩,⟨(R Z586 u28 28),(R Z1655 u92 92),Z2650,Z3909⟩,⟨Z821,Z1862,(R u57 Z2924 57),Z4019⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4135,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R (R Z2194 u44 44) u59 59),Z3512⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1496 u89 89) u125 125),(R u15 Z2401 15),Z3778⟩,⟨Z618,Z1728,(R u120 Z2691 120),Z3932⟩,⟨Z898,Z1905,(R u57 Z3118 57),Z4038⟩⟩,⟨⟨⟨Z158,Z4161,Z158,Z158⟩,(R u85 Z1169 85),Z2254,Z3591⟩,⟨Z486,Z1538,Z2471,Z3824⟩,⟨(R Z722 u110 110),Z1765,(R u120 Z2795 120),Z3953⟩,⟨(R Z957 u27 27),(R u37 Z1970 37),(R Z3261 u125 125),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4098 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1025,(R Z2034 u56 56),Z3328⟩,⟨Z189,(R u120 Z1223 120),(R u37 Z2287 37),Z3665⟩,⟨Z521,(R Z1603 u79 79),(R Z2618 u59 59),Z3885⟩,⟨Z791,Z1818,(R u120 Z2891 120),Z4000⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4119,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1073 85),(R u57 Z2076 57),Z3439⟩,⟨Z360,(R (R Z1335 u89 89) u92 92),(R u15 Z2386 15),Z3722⟩,⟨(R (R Z590 u28 28) u44 44),Z1659,(R u120 Z2674 120),Z3918⟩,⟨(R Z825 u79 79),Z1868,(R u57 Z2928 57),Z4023⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1112 85),Z2203,Z3521⟩,⟨Z465,(R u62 Z1507 62),Z2413,Z3784⟩,⟨Z650,Z1735,(R u37 (R u21 Z2710 21) 37),(R Z3937 u60 60)⟩,⟨Z906,(R u46 (R u37 Z1913 37) 46),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4042⟩⟩,⟨⟨Z164,Z1187,Z2258,Z3616⟩,⟨Z492,(R Z1551 u126 126),(R Z2485 u110 110),Z3835⟩,⟨(R u15 Z748 15),Z1774,Z2824,(R Z3958 u60 60)⟩,⟨(R u91 Z971 91),(R u101 Z1985 101),Z3297,(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4105,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1039 u92 92),(R u120 Z2045 120),Z3335⟩,⟨(R Z272 u5 5),(R u120 Z1227 120),(R u62 (R u46 Z2335 46) 62),Z3684⟩,⟨Z542,(R (R Z1629 u28 28) u64 64),Z2630,Z3899⟩,⟨Z797,(R Z1840 u44 44),(R u120 Z2903 120),Z4004⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4125,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),(R u46 Z2135 46),Z3491⟩,⟨Z402,(R (R (R u91 (R Z1390 u89 89) 91) u92 92) u123 123),Z2390,Z3758⟩,⟨Z600,(R u37 (R u1 Z1678 1) 37),Z2681,Z3923⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),(R u122 (R u121 Z2976 121) 122),Z4027⟩⟩,⟨⟨⟨Z146,Z4147,Z146,Z146⟩,(R u21 Z1144 21),(R Z2218 u105 105),Z3545⟩,⟨Z473,(R u62 Z1515 62),Z2425,Z3791⟩,⟨(R (R Z668 u69 69) u79 79),Z1753,(R u101 (R u85 Z2736 85) 101),Z3944⟩,⟨Z923,(R u101 Z1941 101),(R (R Z3234 u59 59) u64 64),(R Z4047 u60 60)⟩⟩,⟨⟨Z176,Z1199,Z2262,Z3620⟩,⟨Z499,(R u15 Z1561 15),Z2541,Z3868⟩,⟨(R u15 Z779 15),Z1787,(R Z2830 u56 56),Z3983⟩,⟨Z989,(R u101 Z1995 101),(R u120 Z3307 120),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4086,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1013 u28 28),Z2011,Z3318⟩,⟨Z181,Z1216,Z2267,Z3652⟩,⟨Z507,(R u91 Z1580 91),(R Z2566 u58 58),Z3878⟩,⟨(R u15 Z784 15),Z1800,(R u120 Z2841 120),Z3993⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4111 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1061 85),Z2052,Z3395⟩,⟨Z290,Z1288,(R u62 (R u46 Z2345 46) 62),Z3712⟩,⟨(R u91 Z558 91),Z1641,(R Z2645 u123 123),Z3906⟩,⟨Z818,Z1849,(R u120 Z2910 120),Z4015⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4132,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),Z2170,Z3508⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),(R u15 Z2398 15),Z3764⟩,⟨(R Z615 u92 92),Z1724,(R u120 Z2686 120),Z3929⟩,⟨Z894,(R u101 Z1896 101),(R (R Z3103 u92 92) u123 123),Z4035⟩⟩,⟨⟨⟨Z155,(R Z4156 u60 60),Z155,Z155⟩,(R u85 Z1166 85),Z2251,Z3569⟩,⟨Z479,Z1529,(R (R Z2460 u44 44) u64 64),Z3820⟩,⟨Z718,Z1761,(R Z2776 u56 56),Z3950⟩,⟨Z936,(R u37 Z1961 37),(R (R Z3258 u123 123) u125 125),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1018,Z2022,Z3323⟩,⟨Z185,Z1220,Z2273,Z3658⟩,⟨Z516,Z1588,(R Z2615 u59 59),Z3882⟩,⟨Z788,Z1813,Z2858,Z3997⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u120 Z2056 120),Z3434⟩,⟨(R u15 Z309 15),(R (R Z1312 u28 28) u58 58),(R u46 Z2351 46),Z3718⟩,⟨(R Z587 u44 44),Z1656,Z2651,Z3913⟩,⟨Z822,Z1865,(R u57 Z2925 57),Z4020⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R (R Z2195 u44 44) u59 59),Z3514⟩,⟨Z459,Z1500,(R u15 Z2402 15),Z3780⟩,⟨(R u15 Z621 15),Z1729,(R u120 Z2692 120),Z3933⟩,⟨Z899,(R u46 (R u37 Z1907 37) 46),(R u62 (R u46 Z3166 46) 62),Z4039⟩⟩,⟨⟨⟨Z159,(R Z4166 u60 60),Z159,Z159⟩,(R u85 Z1170 85),Z2255,Z3613⟩,⟨Z488,Z1540,(R Z2482 u110 110),Z3825⟩,⟨(R Z723 u110 110),Z1770,(R Z2804 u126 126),Z3954⟩,⟨(R Z962 u27 27),(R u37 Z1972 37),(R (R Z3263 u123 123) u125 125),Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4102,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1034,(R Z2035 u56 56),Z3331⟩,⟨Z190,(R u120 Z1224 120),(R u101 Z2317 101),Z3666⟩,⟨(R u15 Z525 15),Z1606,(R Z2619 u59 59),Z3886⟩,⟨Z794,Z1819,(R u120 Z2892 120),Z4001⟩⟩,⟨⟨⟨Z87,(R Z4121 u60 60),Z87,Z87⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2080 57),Z3446⟩,⟨Z375,(R u91 Z1384 91),Z2387,Z3724⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),(R u120 Z2678 120),Z3920⟩,⟨(R Z828 u79 79),Z1869,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4024⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),Z2205,Z3524⟩,⟨Z469,Z1511,Z2414,Z3786⟩,⟨Z651,Z1749,(R u37 (R u21 Z2716 21) 37),Z3939⟩,⟨Z920,(R u101 Z1932 101),Z3211,Z4043⟩⟩,⟨⟨Z172,Z1190,Z2259,Z3617⟩,⟨Z496,Z1553,Z2486,Z3854⟩,⟨(R u15 Z749 15),Z1775,Z2825,Z3960⟩,⟨(R u91 Z980 91),(R u101 Z1986 101),(R u120 Z3298 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4106,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1040 u92 92),Z2046,Z3339⟩,⟨Z284,(R u120 Z1228 120),(R u62 (R u46 Z2339 46) 62),Z3689⟩,⟨(R u91 Z546 91),(R Z1630 u64 64),Z2639,Z3900⟩,⟨Z814,Z1841,(R u120 Z2906 120),Z4007⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4126,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1080 21),(R (R Z2141 u44 44) u58 58),Z3500⟩,⟨Z403,(R (R (R u91 (R Z1391 u89 89) 91) u92 92) u123 123),(R u15 Z2391 15),Z3759⟩,⟨Z606,(R u101 (R u65 Z1692 65) 101),Z2682,Z3925⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),(R u122 (R u121 Z2980 121) 122),Z4028⟩⟩,⟨⟨⟨Z149,Z4148,Z149,Z149⟩,Z1154,(R (R Z2219 u105 105) u123 123),Z3563⟩,⟨Z474,(R u62 Z1516 62),(R Z2430 u79 79),Z3792⟩,⟨(R (R Z670 u69 69) u79 79),Z1754,(R u101 (R u85 Z2742 85) 101),Z3946⟩,⟨Z925,(R Z1957 u110 110),(R (R Z3236 u59 59) u64 64),Z4049⟩⟩,⟨⟨Z177,(R Z1206 u56 56),Z2263,Z3632⟩,⟨Z500,Z1562,Z2560,Z3873⟩,⟨(R u15 Z780 15),Z1788,(R u120 Z2837 120),Z3984⟩,⟨Z992,(R u101 Z1996 101),(R u120 Z3308 120),Z4082⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
