import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2613271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136352327729216) (lf 57349) (lf 57349)) (lf 1532077) (lf 15906611405) (lf 1153054011731607728)) (node (lf 110512261111941) (lf 106114751733905) (lf 46734747664404) (lf 141303956250817)) (node (lf 954862087049461892) (lf 106115557138605) (lf 8389369941) (lf 3326271)) (node (lf 10625756967207516176400) (lf 47834058006599) (lf 468430992672604198) (lf 138548129792016))) (node (node (node (lf 4630814725) (lf 138552693194836) (lf 4630814725) (lf 4630814725)) (lf 12684992677) (lf 14966972615) (lf 1892567)) (node (lf 26940249612297) (lf 270245118056103956) (lf 51682885550102) (lf 3326211)) (node (lf 819738705199775878) (lf 11732696719620923932726) (lf 69825498701911) (lf 3293515)) (node (lf 11611218085) (lf 118211393151111) (lf 68727060930605) (lf 1376296))) (node (node (node (lf 4765048839) (lf 139653412798566) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 62127843385361) (lf 563017030879117372)) (node (lf 5570224147) (lf 104465886920854) (lf 123709622395033) (lf 3211553)) (node (lf 7969714099905612644488) (lf 35738289143856) (lf 53332690051105) (lf 3309923)) (node (lf 10846928735012546469894) (lf 114912455614601) (lf 69826572574799) (lf 109962437656616))) (node (node (lf 40134925950981) (lf 62126769446957) (lf 123709085524113) (lf 69826371108926)) (node (lf 29138736029701) (lf 4094124085) (lf 122060556427418) (lf 3244331)) (node (lf 6241296397) (lf 42336097181701) (lf 9445746396616225063072) (lf 3195259)) (node (lf 468400752277372964) (lf 14631420108) (lf 62129856946257) (lf 139650057355316)))) (node (node (node (node (lf 1106053) (lf 117661166649416) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 6376005711) (lf 1007667)) (node (lf 110512261243017) (lf 8855234388183685070992) (lf 120960776315076) (lf 9482770506747171700928)) (node (lf 30238247673863) (lf 864795044787683500) (lf 139103322218715) (lf 3293509)) (node (lf 123708011454609) (lf 47833655336967) (lf 62129454243913) (lf 98966247473176))) (node (node (node (lf 13221568645) (lf 131955757547606) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 1712209) (lf 17181909208)) (node (lf 2951695233922430500872) (lf 12148048020) (lf 119311441764505) (lf 3326217)) (node (lf 18143619768341) (lf 106115691405495) (lf 12913153249393756520526) (lf 3293521)) (node (lf 12148121765) (lf 44535120453701) (lf 16980517101) (lf 1638472))) (node (node (node (lf 13355786375) (lf 138555109113976) (lf 13355786375) (lf 13355786375)) (lf 12819226767) (lf 101553901350691461298487312) (lf 140754468831452)) (node (lf 10403111059) (lf 8254890043) (lf 8265118743802991411352) (lf 3227941)) (node (lf 972865490711117960) (lf 35738154827808) (lf 436900847076114464) (lf 3309933)) (node (lf 96218610196615) (lf 7969930299079227113608) (lf 13503521126143398363182) (lf 131952670539816))) (node (node (lf 40134926082057) (lf 62126769446929) (lf 8855378520966094717072) (lf 141304359002337)) (node (lf 5704425477) (lf 4362575925) (lf 6510321755) (lf 3178801)) (node (lf 414364152811913228) (lf 1459212463857246212) (lf 1933476) (lf 3342715)) (node (lf 97318121808009) (lf 7315529805) (lf 62129722499121) (lf 117659958689846)))) (node (node (node (node (lf 1089541) (lf 136352864600136) (lf 1089541) (lf 1089541)) (lf 3020201997) (lf 5302181903) (lf 67076786634802)) (node (lf 9887797121270329483268) (lf 3959873587) (lf 990910679573102740) (lf 3187075)) (node (lf 47832446984199) (lf 35738356244535) (lf 139103322218701) (lf 3227975)) (node (lf 1351717) (lf 12027664488512367419398) (lf 57731273269289) (lf 116558433779736))) (node (node (node (lf 13221798021) (lf 126458870415456) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 53331750412305) (lf 8523833435)) (node (lf 7674638256168252850316) (lf 34638307680295) (lf 119311441666201) (lf 3162391)) (node (lf 144128933447761928) (lf 140200686117039) (lf 123710025162959) (lf 3211615)) (node (lf 30239724216359) (lf 44535120453641) (lf 139104396091565) (lf 1884262))) (node (node (lf 7305658333200028598407) (lf 35737416622121) (lf 132506252353743) (lf 1153060608667254972)) (node (lf 29138736029715) (lf 8254873627) (lf 6241869907) (lf 3162407)) (node (lf 2214813717) (lf 869299194305052832) (lf 123709890961617) (lf 3244399)) (node (lf 127004935774343) (lf 972891882211803272) (lf 132507192058063) (lf 100067638165556))) (node (node (lf 84122371432583) (lf 106114751783081) (lf 5704933395) (lf 141304358772929)) (node (lf 117108257235091) (lf 8389140541) (lf 53332555767885) (lf 3326257)) (node (lf 6509830169) (lf 14295834821) (lf 1892455) (lf 100065222246416)) (node (lf 92919873962120) (lf 7315628109) (lf 508966138500743216) (lf 138550679928886)))) (node (node (node (node (lf 4630585349) (lf 123159530176596) (lf 4630585349) (lf 4630585349)) (lf 3984766962290204639244) (lf 4058707078566841466894) (lf 2039991)) (node (lf 96216999387271) (lf 33538661720085) (lf 52232641372183) (lf 3252619)) (node (lf 100615582834835) (lf 69823350956079) (lf 1826911) (lf 3162443)) (node (lf 29140078338053) (lf 127007486189767) (lf 66527500509225) (lf 131951596797976))) (node (node (node (lf 2617319431) (lf 139653010145376) (lf 2617319431) (lf 2617319431)) (lf 4228243471) (lf 62128917192781) (lf 2072701)) (node (lf 1543675923) (lf 34088551858214) (lf 136903762026697) (lf 3293463)) (node (lf 17593863929864) (lf 35738356260897) (lf 1144037465621479630) (lf 3342687)) (node (lf 56628540153895) (lf 468414498119122952) (lf 1957999) (lf 2080894))) (node (node (lf 40134925950983) (lf 35737416605737) (lf 114912724066449) (lf 69826438225983)) (node (lf 46732801122323) (lf 1548349) (lf 8255135771) (lf 3309863)) (node (lf 6241624091) (lf 1153027620231053472) (lf 8302034753247350751392) (lf 3342703)) (node (lf 26940786663461) (lf 181425459019852) (lf 132507191861423) (lf 126455917625396))) (node (node (lf 110512261111943) (lf 106114751766697) (lf 1744981) (lf 141304224686305)) (node (lf 117110136316053) (lf 8389107757) (lf 6510321741) (lf 3162431)) (node (lf 35736342700049) (lf 13758931077) (lf 56631493189671) (lf 117657408552976)) (node (lf 483373) (lf 14027432077) (lf 1153054011731837136) (lf 117660629778496))))) (node (node (node (node (node (lf 155653) (lf 138551351017536) (lf 155653) (lf 155653)) (lf 1532079) (lf 15906480269) (lf 1153054011597390000)) (node (lf 92919001391241) (lf 132504104607913) (lf 50583239688212) (lf 141303956119745)) (node (lf 1237015) (lf 139101174472885) (lf 8389369933) (lf 3350935)) (node (lf 106113677861009) (lf 56630151028807) (lf 495453140528185382) (lf 139647641436176))) (node (node (node (lf 9463472261) (lf 139652204838996) (lf 9463472261) (lf 9463472261)) (lf 15906218149) (lf 16040714439) (lf 1892535)) (node (lf 44532435656713) (lf 32988905898004) (lf 999917878962077846) (lf 3350935)) (node (lf 963853893275631750) (lf 11732696719620923932718) (lf 69825498701903) (lf 3342667)) (node (lf 99517145063557) (lf 1035941177416278150) (lf 62129722466349) (lf 1474612))) (node (node (node (lf 9597689991) (lf 136355548954736) (lf 9597689991) (lf 9597689991)) (lf 16040468655) (lf 62128917192721) (lf 68726725247036)) (node (lf 3025491222364862709779) (lf 1531963) (lf 136904298930329) (lf 3244321)) (node (lf 972865490711134356) (lf 35738289143840) (lf 53332689952801) (lf 3342691)) (node (lf 10847144907794660253702) (lf 119311039013061) (lf 69826572574767) (lf 117659019165736))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 132505178546321) (lf 1153061708313116862)) (node (lf 46730922074117) (lf 68723570860085) (lf 1810525) (lf 3260715)) (node (lf 6241624085) (lf 46734143692805) (lf 23757373539) (lf 3219847)) (node (lf 468396903785332744) (lf 1679437) (lf 62129856946225) (lf 105565330604086)))) (node (node (node (node (lf 1204357) (lf 123158724870216) (lf 1204357) (lf 1204357)) (lf 3288702989) (lf 7449747535) (lf 811091)) (node (lf 6198790635083801870468) (lf 3691421747) (lf 120960776315028) (lf 9482770506746634698944)) (node (lf 47830433718279) (lf 1135012671898730668) (lf 139103053766869) (lf 3342661)) (node (lf 105563922038928) (lf 56629748359175) (lf 62129454243881) (lf 100065759117336))) (node (node (node (lf 13221601413) (lf 136353804124246) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 53331750412361) (lf 8523849851)) (node (lf 2951695242168969052172) (lf 103366241058964) (lf 123709622509769) (lf 3178765)) (node (lf 13745439023113) (lf 140200686117051) (lf 12913288357932669026382) (lf 3162451)) (node (lf 12148056197) (lf 57729259987013) (lf 16175177933) (lf 1736788))) (node (node (node (lf 11208417415) (lf 139654620758136) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 123709085573321) (lf 140754468831420)) (node (lf 84672462880915) (lf 4228341811) (lf 9150593986187843240088) (lf 3260709)) (node (lf 1270064576834265106) (lf 106115691323553) (lf 53332622934048) (lf 3342701)) (node (lf 127005338443943) (lf 936859236700815496) (lf 13503584177088541343790) (lf 136350717116456))) (node (node (lf 79790579942186610048679940) (lf 91880723694654925561987088) (lf 8855446076609906966672) (lf 141304359002305)) (node (lf 5704687637) (lf 68723839311925) (lf 68725718605909) (lf 3211569)) (node (lf 1318945) (lf 117111747322053) (lf 1605796) (lf 83572547584016)) (node (lf 792726454291169416) (lf 6241755205) (lf 508967238281003088) (lf 123157516910646)))) (node (node (node (node (lf 872488965) (lf 138551887888456) (lf 872488965) (lf 872488965)) (lf 7315234853) (lf 7449862223) (lf 2089209)) (node (lf 112161729937549) (lf 3691405331) (lf 1761367) (lf 3195139)) (node (lf 10256632912558071889926) (lf 69823350956091) (lf 139103053717709) (lf 3260743)) (node (lf 29140078370853) (lf 12027736546106405347334) (lf 66528037642313) (lf 117657945423896))) (node (node (node (lf 7231862348606289805445) (lf 131956428636256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228243495) (lf 62127843434513) (lf 8523833403)) (node (lf 7674638256168252850312) (lf 34638307680279) (lf 123709622493385) (lf 3211543)) (node (lf 17593863946260) (lf 1144019321196298414) (lf 140202833862871) (lf 3277151)) (node (lf 25841275035655) (lf 44535120437257) (lf 16980484301) (lf 1966192))) (node (node (lf 1122313) (lf 26941189333009) (lf 123709085573265) (lf 2089087)) (node (lf 46730922074131) (lf 4501284810151336230938) (lf 8255152219) (lf 3211559)) (node (lf 4093911067) (lf 1153027620231151792) (lf 123709890961569) (lf 3260783)) (node (lf 1035923583082487942) (lf 647245) (lf 132507192058031) (lf 105565196386356))) (node (node (lf 110510650499207) (lf 132503030849705) (lf 6107619411) (lf 141304224751857)) (node (lf 117110136283283) (lf 4094074925) (lf 68725987057749) (lf 3227955)) (node (lf 4362346513) (lf 117111478853765) (lf 61029942616135) (lf 105562780467216)) (node (lf 96768366002312) (lf 14027432133) (lf 132507192107185) (lf 139650191573046)))) (node (node (node (node (lf 4630618117) (lf 126458065109076) (lf 4630618117) (lf 4630618117)) (lf 11879686309) (lf 14027448519) (lf 2089191)) (node (lf 113811198713999) (lf 32988906012708) (lf 51682885648454) (lf 3260675)) (node (lf 118207768879251) (lf 69823216705591) (lf 53332690034775) (lf 3195211)) (node (lf 1315075283132653572) (lf 113812943986823) (lf 13282160193960348811304) (lf 136349643374616))) (node (node (node (lf 4764803079) (lf 131956831289446) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 53331750395921) (lf 68727664902236)) (node (lf 3422724115) (lf 34088551858198) (lf 119311307448473) (lf 3326231)) (node (lf 119307280507017) (lf 35738356162593) (lf 1144036915530088654) (lf 3162467)) (node (lf 56627600613383) (lf 468418346611163144) (lf 69826572574823) (lf 98967321215016))) (node (node (lf 13745036271621) (lf 26941055115281) (lf 132506252353741) (lf 69827176546398)) (node (lf 1677893637) (lf 35738222026805) (lf 4501428942933745877018) (lf 3326247)) (node (lf 4093911061) (lf 1153027620096835744) (lf 9445746397716005191840) (lf 3252619)) (node (lf 22542605918217) (lf 1695949) (lf 140203773255855) (lf 131953475846196))) (node (node (lf 84122371432581) (lf 132503030833321) (lf 51132995510293) (lf 141304224686273)) (node (lf 117110136283269) (lf 106115557187765) (lf 8389402717) (lf 3211583)) (node (lf 53328528744465) (lf 14295801989) (lf 61029808136231) (lf 123154966773776)) (node (lf 483375) (lf 14832738501) (lf 1153054011731837104) (lf 123158187999296))))) (node (node (node (node (node (lf 155655) (lf 139650862661696) (lf 155655) (lf 155655)) (lf 12483674284) (lf 1695823) (lf 1007715)) (node (lf 110511187435657) (lf 132503030800529) (lf 121510599237829) (lf 141303419248833)) (node (lf 30238247673875) (lf 139101174472877) (lf 105181121531399715726983244) (lf 3178821)) (node (lf 123705863905425) (lf 43435608825863) (lf 130857387475110) (lf 1245208))) (node (node (node (lf 10000343173) (lf 123159664394326) (lf 10000343173) (lf 10000343173)) (lf 12684992653) (lf 16040845519) (lf 1761463)) (node (lf 44533509529617) (lf 12617949348) (lf 123709622509781) (lf 3178761)) (node (lf 963870385950048390) (lf 11732696719620923899950) (lf 69825364451415) (lf 3178833)) (node (lf 12148088997) (lf 1035945575865442438) (lf 1639371844329504812) (lf 1490998))) (node (node (node (lf 10134560903) (lf 138554572243056) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 101553310987325458780586000) (lf 141304224653533)) (node (lf 10134659219) (lf 4228358203) (lf 136903761928345) (lf 3178789)) (node (lf 972861642219094152) (lf 292768064666468384) (lf 53332555735073) (lf 3342697)) (node (lf 10847144912193109417990) (lf 119311039013001) (lf 69826438291535) (lf 123156577386536))) (node (node (lf 40133852274697) (lf 62126769446953) (lf 132506252353681) (lf 141304359002361)) (node (lf 46732801155093) (lf 8389107771) (lf 53332555817045) (lf 3309867)) (node (lf 270233571573268492) (lf 46734412128261) (lf 15906414757) (lf 3277179)) (node (lf 468400752277372936) (lf 5436448837) (lf 62129856716849) (lf 109963377180726)))) (node (node (node (node (lf 1204359) (lf 126457259802696) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 6375989319) (lf 811059)) (node (lf 7379382255801213173892) (lf 3959857203) (lf 118761551593620) (lf 9482770504547611443392)) (node (lf 47832447000599) (lf 1135011022429913260) (lf 123709890928845) (lf 3162439)) (node (lf 123156108083344) (lf 56630687948871) (lf 66527500755017) (lf 105563317338136))) (node (node (node (lf 11074183301) (lf 138552827412566) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 62127843434569) (lf 8389615707)) (node (lf 114910844690577) (lf 103366241058964) (lf 123709622509721) (lf 3211535)) (node (lf 18143619751945) (lf 106115691372719) (lf 123710025195735) (lf 3277139)) (node (lf 810742502202318980) (lf 40136939708425) (lf 16175177901) (lf 1753174))) (node (node (node (lf 13355901063) (lf 139654889193596) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 132505178595529) (lf 140754468700348)) (node (lf 1220629) (lf 4228341787) (lf 1794139) (lf 3309861)) (node (lf 12483518610) (lf 141300197728433) (lf 53332622835744) (lf 3162479)) (node (lf 100616656707719) (lf 972888033719779464) (lf 13503584176538181550126) (lf 138549740404776))) (node (node (lf 79791760533807327459983364) (lf 91882494582086001678942224) (lf 5839167571) (lf 141304358904033)) (node (lf 46732801122309) (lf 4362575917) (lf 6241869909) (lf 3244337)) (node (lf 2214797329) (lf 13758963909) (lf 15839297700) (lf 1179664)) (node (lf 96768366002340) (lf 7315497029) (lf 508967238281003056) (lf 126456051843126)))) (node (node (node (node (lf 1409359877) (lf 139651399532616) (lf 1409359877) (lf 1409359877)) (lf 7315365933) (lf 6375989263) (lf 2040039)) (node (lf 112161729912964) (lf 11289668611578937106450) (lf 52232641470535) (lf 3219847)) (node (lf 10256777027746147745798) (lf 35738356211759) (lf 1008927827197329612) (lf 3293511)) (node (lf 24741763391493) (lf 12027736550504854511622) (lf 66528037642281) (lf 123155503644696))) (node (node (node (lf 1105927) (lf 136354475212896) (lf 1105927) (lf 1105927)) (lf 3154436111) (lf 53331750395977) (lf 8255135803)) (node (lf 7674638256168252833928) (lf 30239992635415) (lf 136904298930389) (lf 3227927)) (node (lf 13745371906056) (lf 1581121) (lf 140202833862863) (lf 3293535)) (node (lf 56628003282983) (lf 468418346611163204) (lf 16980484269) (lf 2031736))) (node (node (lf 22541666164743) (lf 62125695688745) (lf 123709085556937) (lf 69827243663455)) (node (lf 3556941843) (lf 12819341499) (lf 6376087635) (lf 3227943)) (node (lf 4093861909) (lf 1153027620231151776) (lf 141302345474257) (lf 3285391)) (node (lf 1035927981531652230) (lf 745549) (lf 140203907735759) (lf 109963242962996))) (node (node (lf 92919001325703) (lf 106114751783057) (lf 5839151123) (lf 141304224751841)) (node (lf 99516071190661) (lf 68723570810925) (lf 6510321749) (lf 3277107)) (node (lf 6509830161) (lf 13490495621) (lf 61029808365639) (lf 109960827043856)) (node (lf 96768365985928) (lf 14832771277) (lf 141303419347121) (lf 109964048269376)))) (node (node (node (node (lf 2483200005) (lf 131955623329876) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 14966989007) (lf 2089175)) (node (lf 113261375774854) (lf 32988906012692) (lf 51682885648406) (lf 3293443)) (node (lf 100615582834823) (lf 69823216672815) (lf 69825498701915) (lf 3244363)) (node (lf 1315079681447600132) (lf 118210990497927) (lf 1941613) (lf 138548666662936))) (node (node (node (lf 2617434119) (lf 136354877866086) (lf 2617434119) (lf 2617434119)) (lf 4058562945784431820814) (lf 62128917192777) (lf 68727664902204)) (node (lf 1812127763) (lf 30239925518358) (lf 136903762026649) (lf 3244315)) (node (lf 119307280490633) (lf 35738221944865) (lf 1843297) (lf 3195235)) (node (lf 56628540203047) (lf 468418346611146760) (lf 62129856897103) (lf 100066832859176))) (node (node (lf 22541666164741) (lf 62125695672361) (lf 123709085556881) (lf 69827176546366)) (node (lf 3556974613) (lf 4362575931) (lf 14967087323) (lf 3162411)) (node (lf 6241394709) (lf 1613893) (lf 9445746397716005126304) (lf 3162491)) (node (lf 57727112241189) (lf 1794253) (lf 1144045712428351662) (lf 136351522422836))) (node (node (lf 92919001325701) (lf 106114751766673) (lf 50583239802948) (lf 141304224555201)) (node (lf 810731505810817156) (lf 139101174472891) (lf 68725718556749) (lf 3277119)) (node (lf 53330676293657) (lf 954875284611965060) (lf 495453140528414790) (lf 126453501706256)) (node (lf 163831125229612) (lf 15906480325) (lf 1085498367919390896) (lf 126456722931776))))) (node (node (node (node (node (lf 141838207991812) (lf 116561655005256) (lf 141838207991812) (lf 141838207991812)) (lf 3288703013) (lf 5436465223) (lf 1007699)) (node (lf 110512261177481) (lf 132504104607889) (lf 119311307415701) (lf 9482770506747171700960)) (node (lf 47830433718291) (lf 139100905971885) (lf 123709890978005) (lf 3227973)) (node (lf 123708011454617) (lf 56630687899719) (lf 66528037642343) (lf 92369177608216))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 15906349229) (lf 16040714383) (lf 2039929)) (node (lf 2951623176328392572936) (lf 12617949332) (lf 119311441764553) (lf 3211529)) (node (lf 1253401) (lf 11732696719070832541742) (lf 69825364418639) (lf 3211601)) (node (lf 11342749829) (lf 1646665) (lf 1639378441399271468) (lf 1572928))) (node (node (node (lf 11208302727) (lf 139654083887216) (lf 11208302727) (lf 11208302727)) (lf 16040452263) (lf 101553901283135817486237712) (lf 139104127525053)) (node (lf 10403094675) (lf 4094124083) (lf 9150593986187843240136) (lf 3195173)) (node (lf 972865490711134344) (lf 35738289045536) (lf 53332622934096) (lf 3178861)) (node (lf 100617059377319) (lf 972891882211819716) (lf 69826438291503) (lf 126455112319016))) (node (node (lf 40134926016521) (lf 62125695639569) (lf 8265082710607389065360) (lf 141304359002353)) (node (lf 3556941829) (lf 35738221977645) (lf 68725987057755) (lf 3326251)) (node (lf 414364153214615564) (lf 1459208065542299652) (lf 1933508) (lf 3309947)) (node (lf 468400752277356552) (lf 6241787981) (lf 62129722695729) (lf 116560447045686)))) (node (node (node (node (lf 9798992004) (lf 131954818023496) (lf 9798992004) (lf 9798992004)) (lf 4094009381) (lf 7449731143) (lf 679987)) (node (lf 7379454313395251101828) (lf 3557187603) (lf 120960574849172) (lf 3162371)) (node (lf 47832446984211) (lf 1564735) (lf 139103322218709) (lf 3211591)) (node (lf 123158188531856) (lf 56630687883271) (lf 66527500754985) (lf 109961363914776))) (node (node (node (lf 13221666949) (lf 139652339056726) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 62128917192783) (lf 8389615675)) (node (lf 6493974569610265067656) (lf 1499191) (lf 136903762043081) (lf 3244303)) (node (lf 144128933447761928) (lf 140200686117047) (lf 140202833862875) (lf 3277149)) (node (lf 1368103) (lf 57729796874311) (lf 139104396091597) (lf 1835104))) (node (node (lf 13356032135) (lf 1450033) (lf 114912858284177) (lf 139104060407996)) (node (lf 1677893651) (lf 8254906427) (lf 6376104027) (lf 3326245)) (node (lf 14631256219) (lf 141300197728417) (lf 53332488618016) (lf 3211631)) (node (lf 127005875314855) (lf 972891882211819656) (lf 140203907735783) (lf 139649252048936))) (node (node (lf 79791760605864921497911300) (lf 91882494649641645491191824) (lf 6107603027) (lf 141304358904001)) (node (lf 99516071190675) (lf 68723839311917) (lf 8389369947) (lf 3309873)) (node (lf 4362346521) (lf 112713432342661) (lf 15839297700) (lf 98965710602256)) (node (lf 792726454291169416) (lf 5167947789) (lf 508967238012370992) (lf 131953610063926)))) (node (node (node (node (lf 2483101701) (lf 117661971955796) (lf 2483101701) (lf 2483101701)) (lf 7315234829) (lf 7449731087) (lf 2040023)) (node (lf 1216014783430647814) (lf 1482805) (lf 52232641470487) (lf 3227907)) (node (lf 10256777044238822162438) (lf 69823350956087) (lf 1135030266232520908) (lf 3342663)) (node (lf 29139809902597) (lf 118211393167559) (lf 62129453998121) (lf 126454038577176))) (node (node (node (lf 1543577607) (lf 138553498501216) (lf 1543577607) (lf 1543577607)) (lf 7449468967) (lf 62127843418185) (lf 13946306041455445753914)) (node (lf 1204243) (lf 34638307581975) (lf 123709622493337) (lf 3277079)) (node (lf 17593863946248) (lf 35738356260913) (lf 1008928926708973774) (lf 3318163)) (node (lf 30239321546759) (lf 360328107062231048) (lf 1135039063399170220) (lf 2064508))) (node (node (lf 40133852209159) (lf 62126769446959) (lf 132505178579145) (lf 69827243532351)) (node (lf 5704425491) (lf 12685107355) (lf 8255168603) (lf 3260711)) (node (lf 6241345557) (lf 9445602264933595480224) (lf 9445746397716005191888) (lf 3309935)) (node (lf 1384489) (lf 745551) (lf 140203907735727) (lf 123157382692916))) (node (node (lf 110511187370119) (lf 132504104607919) (lf 12470404365078758055954) (lf 141304224751809)) (node (lf 117108257235077) (lf 8389107765) (lf 68725987057741) (lf 3309875)) (node (lf 6510092321) (lf 14295867589) (lf 61029808365607) (lf 116557896908816)) (node (lf 385069) (lf 15906513101) (lf 132507057660081) (lf 116561118134336)))) (node (node (node (node (lf 4630683653) (lf 136353669906516) (lf 4630683653) (lf 4630683653)) (lf 15906250925) (lf 16040730831) (lf 2089143)) (node (lf 1187857) (lf 29140413874196) (lf 47834259308566) (lf 3318163)) (node (lf 118207768879239) (lf 11732417495893935570990) (lf 53332690001999) (lf 3260747)) (node (lf 99517413531813) (lf 127007083520135) (lf 68727060930637) (lf 139648178307096))) (node (node (node (lf 4764917767) (lf 138553901154406) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 53331750363153) (lf 68727664771132)) (node (lf 3422740499) (lf 34088551759894) (lf 136904298930377) (lf 3277083)) (node (lf 720660063086346376) (lf 292768064666468384) (lf 53332690051153) (lf 3228003)) (node (lf 56628540137479) (lf 114912455614661) (lf 62129856897071) (lf 105564391079976))) (node (node (lf 40133852209157) (lf 35737416605713) (lf 132506252353737) (lf 69827176415294)) (node (lf 5704458261) (lf 68723839311931) (lf 14832853147) (lf 3195179)) (node (lf 6241624097) (lf 46734412161093) (lf 9445746397715736690848) (lf 3187075)) (node (lf 26940786663433) (lf 1794255) (lf 1974385) (lf 138550545711156))) (node (node (lf 110511187370117) (lf 132504104607917) (lf 50583239802900) (lf 141303956250849)) (node (lf 954846693886673028) (lf 139100906021045) (lf 6241820749) (lf 3309887)) (node (lf 53330676293649) (lf 1630279) (lf 495453140528414758) (lf 131951059927056)) (node (lf 1433773) (lf 13758931085) (lf 9445818464107209818288) (lf 131954281152576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x126a427c3870935 0x1fba428c38d0a3e 0x3a429c7ed0b0e 0x18ac32f485580f6) (w 0x2166236849c90af 0x216e31d860708f9 0xcae19583310409 0xa7242ec6070cbd)) (q (w 0x2186145885f81ca 0x4ca431c3870941 0x6c415c486581ca 0x1b840cd81fd063a) (w 0x1a5c34886990d8a 0x4ca433c0070d1e 0x16ec32e4869821a 0x21b62d4864890d7))) (q (q (w 0xaea063c0c70299 0x183c24e486f8c12 0x21ce14582ba90e3 0x3a43ac46d08fd) (w 0x128a43bc0ef01ea 0x123243cc531072e 0xa7243dc0fb06e6 0x183c174887d81ba)) (q (w 0x1b5e3aa86d690ff 0x22063ed85a90fbd 0x220e25e84c5100d 0x220c40884bb103d) (w 0x1e3c25c87909107 0x202a441c8830f36 0x2042442c4c50986 0x221644288350982)))) (q (q (q (w 0x1e6c3c784bf0f29 0x19ac3264887910a 0x222e07c848a9113 0x1f5c3ef86750c51) (w 0x21b43ff488d8fba 0x1c6a448c803111f 0xf6435688938ec6 0x1eba44ac001012e)) (q (w 0x22660a38897830e 0x1e7c44dc3031111 0x156a44ec78d0f3a 0x12c4412489f8ce2) (w 0x130440448a19016 0x1fea450c8a1095a 0x61c3d348a39132 0x228e0a388a3114b))) (q (q (w 0x1e94453c6230f61 0x1fd425d87f69153 0x1364168814a9157 0x1366303865a85a3) (w 0xdac24448ad8936 0x1fd426087fa915f 0x205426088389163 0x1ea426087ae9167)) (q (w 0x22de1ce84a2916b 0x193245cc3170cbd 0x1acc08948bb8cd2 0x22fe3598114917b) (w 0x1f72460c2790409 0xae2461c7d5098a 0x124211ac239046a 0x117c2b0423986d6))))) (q (q (q (q (w 0x2316145829e86d7 0x231e271859d0c9d 0x1824146865b064d 0x184c30b882e9193) (w 0x23362d486509197 0x208a34fc69f0d71 0xa9235cc7e101f2 0x3e440e48cf834a)) (q (w 0x1cdc39048d18fb6 0x234e0fe83d90dca 0x22b246ac0f3001d 0xd4a20bc411082e) (w 0xe7400748ad8506 0x2366181864c91af 0x1b9e0fe86a30dcd 0x126a46dc04f03e1))) (q (q (w 0x73416048dd90ba 0x1ad63ad86b491bf 0x23861e683f3079d 0x81235dc6a30d75) (w 0x71c16048e38436 0x239e279879c91cb 0x23a63eb81870fa5 0x23ae41281870ff1)) (q (w 0x1202476c28303e9 0x14b445b48ef88da 0x23c6318865e916f 0x155a479c5a90bf1) (w 0x16a42fd48f58a22 0x23e6307848091ef 0x1802372c6e503f9 0xfec1f048fb8d0a)))) (q (q (q (w 0x157c2b0842109ba 0x23fe42e849c91fb 0x240608f811b001d 0x240e08e8119001d) (w 0x18fa482c28303e5 0x242627d890785ee 0xf8246ac0fb11a9 0xdc4246490b86ee)) (q (w 0x3dc078800e921b 0x24462ce8568921f 0xf42489c16b0691 0x51a48ac42900a6) (w 0x18ac31f4917810a 0x246e1fb85669233 0x122248ec317068d 0xae248fc3e106ee))) (q (q (w 0x8fc1a84921862e 0xff42db4923848a 0x249e1b8856a924b 0x1d3a494c60f0539) (w 0x1724495c3d91126 0x24be0c881e0925b 0x2484498c6091171 0x19c3b549338a42)) (q (w 0x24de3ad8696926b 0xda249cc0070dc2 0xf6438c86910e0a 0x15ac11185b69277) (w 0x88c0fa493d8ace 0x81249fc5b7043e 0x1c724a0c2ff060e 0x24de1ec8007126e)))))) (q (q (q (q (q (w 0x22f24a1c02103c5 0x1a5600386930d2a 0x126a4a2c28b0535 0xa2c15c49478a42) (w 0x252e0d482a49293 0x2492350c6a30d41 0x7d42b5821f0bea 0x18ea351c1a50ad2)) (q (w 0x1c141b349259222 0xf6438c894d8d22 0x2546236849a929f 0x25224a9c62b0c75) (w 0x3ac23f4955862e 0xf824acc4f512af 0x183c14f495b8b66 0x10f42a7495d81ca))) (q (q (w 0x2586175834892bf 0x258e2cb843d0775 0x4343d2496580d2 0x25a608684a092cf) (w 0x4344b5c28b0579 0x25a6290896892db 0x168431e496f8fde 0x25ce21e854c92e3)) (q (w 0x15324bac59703c9 0x10a42a749778886 0x25ee175886092f3 0x1a5e34c8697000d) (w 0x11fa34cc1911249 0x6442b7497d8c1e 0xa7a4c0c59d12ff 0xd7442d498392fa)))) (q (q (q (w 0x26162b4856b0b3a 0x127a4c3c063026d 0x262e2368989821a 0x1d624c6c0310359) (w 0x40c099498f8dce 0x264e1f6863a9323 0x1a444cac7470b49 0x8124cbc3d90e32)) (q (w 0xc3c32e49998396 0x266e12785e306a2 0x7f24cec0e51189 0xff41be49399272) (w 0x268634087a6933f 0x260a4d1c43f0a9d 0x182414e49a581ca 0x26a6145829c934f))) (q (q (w 0x1b840fe49ab85d6 0x26b630682b88dc3 0x26be23f86070c75 0xf624d8c0690771) (w 0xbec102471d8e3a 0x26d621f87829367 0x11f44dbc6070c7d 0x26ee27a84829373)) (q (w 0xa7a4dec03106f9 0x1b140cd49bf81ca 0x2706003868f0d22 0x270e21e84430ee9) (w 0xd224e2c5b50ad1 0xd7424049c785d2 0x272e304865e9393 0x1a4e6c4f108f9))))) (q (q (q (q (w 0x424348c6910d1e 0x274627a847e939f 0x1a3e003894d0d1d 0x152a4a6c4f50a95) (w 0x14844a849d382e2 0x13cc072887493ab 0x276628c854a93af 0x1e9a4edc109026d)) (q (w 0x1bec18f49dd8cee 0x2786236849e93bf 0x4e24f1c10d0f59 0x17c09c49e581c2) (w 0x27a60b1854a93cf 0x144c4f5c50b07c1 0x27be290854c93db 0xaf24f8c1ab001d))) (q (q (w 0x15aa4f9c49f0c1e 0x27de00789f586f6 0x27ca4fcc60f093d 0x182431f49fb821a) (w 0xaf24ffc29d13fb 0xbdc14e4a018206 0xa2c502c0dd1407 0x28262908546940f)) (q (w 0x1242505c43d0f51 0xdc41e84a0d86f6 0x28461b88488941f 0x1f3a505ca0b0f65) (w 0x152a509c7c30a42 0x13d443a4a158a42 0x159a50cc0eb142f 0x89c2db4a1b931a)))) (q (q (q (w 0x287e075829c943b 0x263c2e44a2185ee 0x168417a863c931f 0xf6444987309447) (w 0x289604481489127 0x289e2a784430ed9 0x26ca514c5210f71 0x6ac15449b38602)) (q (w 0x7fc101830a9457 0xc2e0c882a28407 0x16742f64a2d8ad6 0x28c60b78348945f) (w 0x3ac519c50110e9 0x18041fb85fa946b 0x25d60348974946f 0x15f251cc06903c9))) (q (q (w 0x17ba51dc49f0c16 0x9d44d94a3d8b76 0x28ca51fc35906aa 0x9f41954a4181be) (w 0x192a521c35506b6 0x140423f4a45843e 0x29262dd865a948f 0x292e194832d0409)) (q (w 0x48e00580090245 0x29361ad821b0559 0x293e03480630ee9 0x234a528c0df148d) (w 0x1602529c5c50b8e 0x6e42c14a558c16 0x2966023814694af 0x15f252dc27706b1))))))) (q (q (q (q (q (q (w 0x11542b04a5d8c0a 0x18ac32d4a5f8a22 0x298e228855e94c3 0x299622885310abd) (w 0x299e0a380250285 0xef2534c67f0c51 0x8fc1ac4a6b8882 0xcb413f820494db)) (q (w 0x29be1aa835b0652 0x2462538ca55093d 0x117c3004a738a02 0x29de194820494eb) (w 0x29e601280270559 0x29ee2cc858f1019 0x192a53ec59d0ad9 0x11b44134a7f8b52))) (q (q (w 0x9044714a819036 0x2a0e07c848c91c7 0x1582542c5bb14c1 0x1a840034a8787ee) (w 0x2a2603383bc8d43 0x2a2e16c830f06a9 0x26ca546c2771365 0x2a3e1ad8359065a)) (q (w 0x2a4642382670f05 0x160a549c387093d 0x117c3014a95870e 0x28f62208a3c952f) (w 0x2a6600580090249 0x2a6e0d7830f0581 0x1dfa54ec5bb0bd9 0xb0254fc26504c6)))) (q (q (q (w 0xb645394aa1847e 0x2a962dd8a949547 0x1daa553c45f079d 0x143c2454aa98882) (w 0xc1417e82049557 0x2abe0758a46955b 0x2a861968aa106b1 0x1972558c0290919)) (q (w 0x12fc3144ab38c56 0x2ade178883e956b 0x2ae62cc8595101d 0x2a3e5478a8d14dd) (w 0x2aee180827f06b5 0x211255ec303054d 0x12ac43c4abf948e 0x2b062548a8290f3))) (q (q (w 0x2912561c67f1569 0x22144464a45860e 0x105e2938416910b 0x28f2446c5891549) (w 0xa2c4644a3d8b12 0x1a7634e80069193 0x1a349c693000d 0x1b740fe40078d36)) (q (w 0x1b7636f81fc8d37 0xa520fec6e303f9 0x1bd414a46df8de6 0xa5637b82948dc7) (w 0xf62379c71907b1 0x1c7c1ec46f58e36 0x1c6639083d88def 0x11da1ecc72307b1))))) (q (q (q (q (w 0x1cac23b471b8e5a 0x1c7e39f856288ef 0x158a390c7430ac5 0x1d042b147238e7a) (w 0x158e39d85628e57 0x18da396c7650c6d 0x1d8431b473b8ed2 0x1cfe3b386368e7b)) (q (w 0x1be231bc75d0c6d 0x1d7c35846f98ebe 0x1b463af86d08d63 0x1d32386c75f0e19) (w 0x1d7c34d47418ebe 0x1bce3af86f28d37 0x158a23bc75f08ed 0x1d7c31b45638ebe))) (q (q (w 0x1b1e3b186c68c6f 0x1b72349c7630d25 0x1d8c37a46dd8ec6 0x1c8e3b187228deb) (w 0x1b2239ec7630e79 0x1d6c36a46c98eb6 0x1c1e3ad87068dab 0x1b7a388c75b0e21)) (q (w 0x1d6c38f46df8eb6 0x1b2e3aa86ca8e3f 0x1c4a3a1c7550ea5 0x1d5400347138eaa) (w 0x7f63aa81fc800f 0x1c2237bc7550ded 0x1cdc38a47098e6e 0x1ca639b87288e2b)))) (q (q (q (w 0x1a7239ac7370e69 0x1cdc38c469d8e6e 0x1c0638187008e33 0x1b6a367c7030d9d) (w 0x1c0c35446db8e06 0x1bc638186f08d53 0x24e2381ca7d0c85 0x65c39bc28f051a)) (q (w 0x283a3a6c2a3053a 0xdd41e8475388be 0x694154475588be 0x14bc29a83e08eb7) (w 0x1d7e07b800e8ebb 0x1d863ea83870fb1 0x1a5a2e7c5cf0bf5 0x128423a87638712))) (q (q (w 0x16ec3ec4765893a 0x9a41a347678fb6 0x283e08e800e8ed3 0x155a552c1a30551) (w 0x11042f84ac588a2 0x9f453b4ac78b26 0x29de1ad835504ea 0x9d4564c32d06b1)) (q (w 0x123a565ca77155a 0x16e432e4acd86ba 0x2b460be895e959f 0x2b4e1208249015d) (w 0x2b56238846f126d 0xa7256bc43d0779 0x6ec49c48f991f2 0x9d41024ad9836a)))))) (q (q (q (q (q (w 0x41434b427d84fa 0x2b76187835095b7 0xf6256fc51d11e1 0x4e2570c42f0872) (w 0x231c2f84ae381b6 0xadc0f248c78a9e 0x9941a44ae5826e 0x2ba613e877095cf)) (q (w 0x45c575c0070d6d 0x1c643a485a695db 0x2bc6237847e95df 0x414579c2930575) (w 0x26460b5899095eb 0x152a57bc4e508f9 0x2bee2728af98a3a 0xc9257ec1c503c1))) (q (q (w 0x1ee2190c32103f6 0xaea192c7a5065e 0x13a457c4aff8c1e 0xffe1ff809495f3) (w 0x22ba580c39b0791 0x33c34e4b038a26 0x2c1e30482b8960b 0x11fa584c1b70579)) (q (w 0x18cc18f4b0b89c6 0x10e42a74b0d8e02 0x2b6e0848ada961f 0x1bf2588c069026d) (w 0xb14589c32303fa 0x2c5e317863e962b 0x8c432e4b1985ca 0x8c43304b1b845e)))) (q (q (q (w 0x19ac3254b1d845e 0x8b45838b1a963f 0x1a6c3744b07845e 0x1c92591c26f1643) (w 0x2c9e2238b258de6 0x2ca6148831b0571 0xafa595c60d0b01 0xae2596c22f045a)) (q (w 0x8243214b2f845e 0x2cce16f8b169663 0xaaa59ac03f0b01 0x38c09c4b378606) (w 0xf459a4b3980ba 0x1bb634b86ec966b 0xc8a59dc30f0571 0x10ac38e4b3d859e))) (q (q (w 0x2d0618182a4967f 0x1fc43f1867b0fdd 0x1c7406786969687 0x2d1e18f865c968b) (w 0xc4c5a4c6330cbd 0x199c33587fe9697 0x201433d8846969b 0x19bc4264b4f969a)) (q (w 0x2d3e5a788451006 0xeea5a8c59d0c91 0x102c32d4b5380d2 0xd0a5aac5230a9a) (w 0x1a409c4b578626 0x2d6e02a89da96b3 0x2cc25aec01d03c5 0x76c15e4b31841a))))) (q (q (q (q (w 0xdfc28c84a296bf 0x19725b1c10316c3 0x16c43254b658c66 0xfa442d4b67860e) (w 0x8544cb485b87ca 0x2dae177893896d3 0x2d5a5b6c62d0c7d 0x9643724b5785be)) (q (w 0xc641a34b6f84a2 0x2dce37e832696e3 0x234a5bac0f31219 0x55426d4b779696) (w 0x2de6237847c82ab 0x78a498c9310575 0xdfc2514b7b8372 0x6cc0f24b7d8206))) (q (q (w 0x2e06178863e96ff 0x2e0e291851d0e31 0x2e16291851d0e39 0x198257bc46f15ed) (w 0x138c2a54b878b72 0x2e2e279854a9713 0x152a5c6c43b0a9d 0x9dc1024b8f89f6)) (q (w 0x10fc3bb427f84fe 0x2d9e5b3832a9723 0xf825c9c4f30fe1 0xbbc1a44b95872e) (w 0x24c618b8930972f 0x2e660398463079d 0x2e6e1e78029078d 0x7825cec0f30919)))) (q (q (q (w 0x16ec3d84b9f8372 0x2e8e02b81369743 0x1d225d2c0410721 0x2e9e2d283670e12) (w 0x2ea623f8215003e 0xae20f7c05303dd 0xaf25d5c315037a 0x1a7456d8bad837e)) (q (w 0x15f25d7c6e50dc2 0xd225d8c40b080e 0xbac31e4bb384be 0x265634d8994976b) (w 0x18a25dbc6810c51 0x10fc2a64bb98972 0x2cc01180949777 0x5dc4a640238162))) (q (q (w 0x2efe18b8342977b 0x6bc5e0c1030581 0x21404a80b49787 0x2f1e225855e978b) (w 0x4025e4c4210749 0x1dc0074a999532 0x1fc07a81489797 0xcac1808a4c979b)) (q (w 0x143c2484a4d8ce2 0x404006808e979f 0x299e5338143028e 0xd6c328821f0511) (w 0x2ab413f8ac897a3 0x29be33d8a6f05fa 0x2f4e2de83830af9 0xd525eac5bb0cc1)))))))) (q (q (q (q (q (q (q (w 0x1f1a5ebcabb0656 0x5225ecc7c10b1a 0xe4a5edc143008a 0x18cc4694bdd881e) (w 0x198432f840f0b86 0x29544274bdf8936 0x40c16081af14ab 0x215c5f0c863061e)) (q (w 0x1f225f1c3870b1a 0x3ec5154be58b26 0x2fa61b8849097cf 0x2fae2dc824f0bd9) (w 0x1a825f6c5c10cb5 0x1d945f7c1070216 0x10625f8c71d07b2 0x17041c08417882e))) (q (q (w 0x2fce364871c8833 0x28425fac35d0911 0x12cc5f44bf78966 0x29ae0328a6a97f3) (w 0x74a471c32911c5 0xa920e9c2c1047e 0x62456548e391c6 0x139c28d854a9597)) (q (w 0xbbc598834897f7 0x2ffe22f855e97fb 0x300626784d508fd 0x122a601c67b1199) (w 0x153a602c489005e 0x3740994c0782e2 0x4ca605c1711813 0x37c4dd4c0d82fa)))) (q (q (q (w 0x303e2908bbc9377 0x198a608c67711b1 0x12dc4454c138bae 0x305e0d282ac982b) (w 0x6b260cc5350cc5 0x2240a24c1b8446 0x16d4182864a983b 0x3086364819a983f)) (q (w 0x157a611c3710add 0x16cc3284c2588a6 0x12d45554c278a22 0x122c1fd848c9853) (w 0x30b631588b89857 0x130c617c6830c51 0x93c18783589863 0x30d618b886a9867))) (q (q (w 0x128a61bc50d0921 0x16a42b44c398742 0x30f603281369877 0x24ca61fc3710acd) (w 0x148461649338372 0xa74066848c9883 0x311603a81f29887 0xa2c623c2e90539)) (q (w 0x312e2538b029893 0x1942622c2831889 0x61c2ad4a87950e 0x5bc1a14c4d8cfa) (w 0x280e1458a02989f 0x314622a836d0791 0x180a629c5bb1565 0x3e45f44c558506))))) (q (q (q (q (w 0x46c07780ca97d3 0x21e445b83e098af 0x7b41228358916f 0x30e608f8c3898b3) (w 0x22da3aac07f0ea9 0x1dc08f839d18a2 0x314629684e0916f 0xd0262dc67d11b1)) (q (w 0x14bc2704c5d862e 0x107420f866298bf 0x318e1b883c698c3 0x25c21f9c3f30911) (w 0xc5c15d4c6585de 0x434634c28b18cf 0x9a422085ee98d7 0x31be13285ee98db))) (q (q (w 0x17ea638c2d914fd 0xa2c43e4c73883e 0xe5c2268c6290fb 0x31de2ec85fa98eb) (w 0x17fa63cc1770685 0x7440f84c7b98c2 0x2fa625d8be883a3 0x122a63ec4f308f9)) (q (w 0x159a63fc0f90952 0xf4260dc56b1836 0x3c44864c8188be 0x321603b81469907) (w 0x19e44664c87823a 0x16a433386489913 0x323619782c09917 0x1222647c08907a1)))) (q (q (q (w 0x19a43244c918a1e 0x3e41544c938a1e 0x325e28c8558992b 0x32660d280ef0551) (w 0x130464dc089028d 0x121e243856a993b 0x24e264fc8710579 0x2eac15e83110172)) (q (w 0x9c44604ca18572 0x108c02483a49183 0xf62651c3c707a2 0x234a652c3f1099e) (w 0x702653c31b063a 0x32a62be8581046e 0x1e125e9c58917a5 0x3b43504cab82fa))) (q (q (w 0x13cc4dc4cad81b2 0x32c617585a6995f 0xf82628c50918a1 0x20ea659c44b08aa) (w 0xaea65ac58d0b26 0x32e60868cb790e2 0x32ee016802503d5 0x242239bc7370539)) (q (w 0xbd431f4cbd8c56 0x22425d8148997f 0xa3c01086949983 0x11ec14e82a30516) (w 0x22be28688ae9987 0x1b240888b090335 0x331637286e10d3a 0xbd414d82130c85)))))) (q (q (q (q (q (w 0xaf4020849e998f 0x101c1c94cc98222 0xc5c29088fe9997 0x22f637a88bc91ff) (w 0x123c666c4e31231 0x333e07c82a705b2 0x21ea07dc0fb1549 0x6945a0487b894e)) (q (w 0x33463888750954b 0x1272479c67911e5 0x18c09c44d989b2 0x33562878c7e99a7) (w 0x305a66bc4a71219 0xb643274cd981f2 0xd24271859d19b7 0x110c0bf854f0be2))) (q (q (w 0xfb41da4cdd84d2 0x338628c866299bf 0x61c1ac4ce38b72 0x339e180832a99cb) (w 0x33a631585211491 0x33ae31585210cb5 0x21d2676c4fb0a9d 0xbec4674cef89e6)) (q (w 0x33ce0b6813899e3 0x296a67ac3a90a8d 0x2f5c55d89b30656 0x2aee49585ca94b7) (w 0x17aa5ebc075027d 0xdc42474cf78b72 0x33e60d381f4891f 0x327a651c3711945)))) (q (q (q (w 0x130c3144cfb821a 0xdae260836a99fb 0x289267fc67910d9 0x2242634a258982) (w 0x2c3a263c143027e 0x199c53f4d0189e2 0x34161bf89469a07 0x1582683c4b71555)) (q (w 0x18c43084d09883a 0x117c25985609a17 0x101c30389469a1b 0x10a42a64d0f96aa) (w 0x344e27989fe9a23 0x2fda68ac07d0291 0x14445434d178a1e 0x614232855e950f))) (q (q (w 0x346e2528aaa9a33 0x284260fc66b183d 0x12ec6414a11894e 0x1d4e25987529907) (w 0x21b21f9c3f507e5 0x13043aa4d1d8ce6 0x31d62538c748eab 0x22da68fc50b10d9)) (q (w 0x2d3c44848b78962 0x296e3378a5a9123 0x31625b3c66f16cd 0x19f45654c5984e2) (w 0x32c61078cb09597 0x216a20cc5270831 0x1484427485b89fa 0x106621684189a43))))) (q (q (q (q (w 0x348e27284f107b1 0x2f62582c0db1609 0x24d43c74bd994f6 0x1c843084935949e) (w 0x43c15986a1149f 0x127442b8389070e 0x11f423683630936 0x43442c4d2588da)) (q (w 0x19461fe86509a4f 0x4d2694c0f30eb5 0x34b60868d2b80d2 0x15a44dec3fb1379) (w 0x34be2d48d1d0ace 0x34c623a8107093d 0xb1c15c4d33870e 0x26b42bf4d35858a))) (q (q (w 0x15f24d6c231045e 0x2b341da4d37870e 0x34e60868134959b 0x127269dc0390381) (w 0xe3449b4d3d820e 0x1bd4398852a9a7f 0xf64275847c9a83 0xaf26a1c6a10d1e)) (q (w 0x11f26a2c10f0526 0x2daa6a3c4fd1326 0x11fc23e863f003e 0x352611b85cc96d7) (w 0xe044a884090775 0x3536103819c9a97 0x353e08d80ef0285 0x354625b81870291)))) (q (q (q (w 0x7aa6a9ca290f59 0x32640074d55834a 0x355a6acc0751aaf 0x3ec6ac8d550392) (w 0x336417d88c11366 0x33660ba876c81f7 0x3556221843f101d 0x151a684cd090ab5)) (q (w 0x17ba6abc4d109aa 0x2fb26acc22d046e 0x12946484d5b8c0e 0x17bc1068aee9abb) (w 0x135438d4d5f8bd6 0x1c6e0bc8bb289ab 0xaec15c803d0229 0x12c02784a29767))) (q (q (w 0x11402484a29ac3 0x18c4292865a9ac7 0x359e437865c9acb 0x234a6b4c7170725) (w 0x217a6b5c5250a4e 0x114c1f0485f851a 0x16d43244d6d88ba 0x15341f3854a9adf)) (q (w 0x35ce26e85369ae3 0x35d630c86150fd9 0x35de34e86d90385 0x1a926bcc9271011) (w 0x35f60378d7b8d22 0x35fe30c86130fe5 0x360637086d50381 0x17ba6c1c5270cc1))))))) (q (q (q (q (q (q (w 0x18544204d85887a 0x37c4344d878c26 0x16bc22b85f89b13 0xd241888b6e9b17) (w 0xe041da4d8d8686 0x5dc5c74d8f8856 0xaf4306857e9b23 0xcaa6cac1b91b27)) (q (w 0xc744a44c1f983e 0x16a43014d97837a 0xfec3284d9988be 0x1e64554878e8ca3) (w 0x61c25685609553 0xa7400e89c09b37 0x10242f54d9d8536 0x126a6cfc5c10cb6))) (q (q (w 0x2dca6d0c5270702 0x146c38e41fd83fa 0x8c42e44b738a3e 0x140407589fe9b47) (w 0x28ae07a8a2a9b4b 0x287a114c2290125 0xd7c49b4da785d2 0x11f407480d71b53)) (q (w 0xe241c0846d1466 0xa401781489b57 0x12ec2484dad86fa 0xf226d7c37301ee) (w 0x36c61b98491004a 0x36ce145810d0575 0xe4a6dacd5310ad 0x1c726dbc71d0e22)))) (q (q (q (w 0x15dc15c4db98e3e 0x18ac2908d248aef 0x51c06281489a4b 0x36f60dc89489b77) (w 0x5d46dfc4f50a9d 0x370e0ba854e9b83 0x234a6e2cb250889 0x183469b4dc78b42)) (q (w 0x372e0dc81e49b93 0x35426e6c659057d 0x3dc0a44dcf81ee 0x253c01082a29ba3) (w 0x37560c485609ba7 0x7926ebc37f0b09 0x1a846b44dd980c6 0xaf430789889ad3))) (q (q (w 0x286e50d85689bb7 0x18426eec4750c21 0x43c24e4ddf8e3e 0x12e0258a589bc3) (w 0x296608d80f10289 0x24c6290810d1261 0xae26f1c409126d 0x2bfc4c44de59396)) (q (w 0x143c6024de7821a 0x1b4c10786dc980b 0x37ae24c82be9bd3 0x37b616d82e70dcd) (w 0x2b626f7c85d109d 0x2e126f8c28d051e 0x5f41a34df38d2e 0x6e459589209beb))))) (q (q (q (q (w 0x37e635087169bef 0x79a45fc693117d 0xe1c52a4dfb832e 0x35ee6bd806c94ab) (w 0x29c61c7811114e1 0x37f631684eb0c75 0x2cae0dc8b2b0571 0xafa6ffc5191bc9)) (q (w 0x1a40f34e018372 0x381606c86949c07 0x37925e0c30f1781 0x6e418b8df71bd6) (w 0x381e0c8829a9bd7 0x314a704c62b0c79 0x1a7436c4e0b862e 0x6e44464e0d9952))) (q (q (w 0x213c3058d36911b 0x282621e8a089c1f 0x51a708c0e511f1 0x3445d74e1380e2) (w 0x385e56d86e09c2b 0x2f8a70cc1050265 0xa3414d4be38a42 0x387614882b89c37)) (q (w 0x196a70fcb291645 0xda2710c5230b8a 0x2bb2711c6a10e16 0x2c942244e25851e) (w 0xef41f5854e964b 0x15c3764e27886a 0x2d92376c26d00be 0x356c24d4e298626)))) (q (q (q (w 0x1a41de4e2b880e 0x38be11981e49c5b 0x38c637081b70d2d 0x18ea719c2650681) (w 0x21d271ac62d099e 0x2b8271bc8590252 0x38e62a5854d09ce 0x38ee31782e30c79)) (q (w 0x234a71ec5c30dc1 0x8342f54e3f8412 0xd744774e418bde 0x391627d89d29c87) (w 0x41c08580190d41 0x13c42a74e478272 0xec01c8dda9c93 0x1b743694ddb821a))) (q (q (w 0x393638d806e9c97 0x167c31d83e70bd5 0x102420683b49c9f 0x392e72581c29ca3) (w 0x394e18c83130dc9 0x351a72aca5d10d5 0x103c1ec4e5788da 0x396e0d782be9cb3)) (q (w 0xa6a72ec4650bfd 0x98c4e34e5f840e 0x398e302857e9cc3 0x2952732c5bb1492) (w 0x13dc5c64e678372 0x39a60888696971b 0x29c2610cc210dc1 0x8ec2bf4e6b837e)))))) (q (q (q (q (q (w 0x76414d4e6d8466 0x2eca0ecc3411292 0x12c460e4aeb95d6 0x39be10a85f0983b) (w 0x39c66d3860f12b1 0x1a5a739c19b1189 0x42c09a4e7581da 0x1040f24e7780aa)) (q (w 0x39ee1c9803b1cf3 0x17ba73ec4ed0de9 0x394a73fc4130812 0x79a740c34905da) (w 0x56c1a04e838042 0x103424f4e85868e 0x3a266fc8cca9d0f 0x127a745c1110d41))) (q (q (w 0x133c5bc4e8d871e 0x3a3e38583d906ce 0xa5416582c70681 0x3a4e26986109d23) (w 0x126c74ac40f14c1 0x117c2654e978a4e 0x782265c3cd0796 0x5bc09c4e998466)) (q (w 0x3a76665849a9d37 0x394c2938da316c9 0x2db2750c6e11d3f 0x1ccc2954ea389d6) (w 0x3a9e2678b449d4b 0x2104754c6230fe5 0x3aae3d383031112 0x712756c2cb0529)))) (q (q (q (w 0x3abe0f181e7045a 0x2af45a0802d01fd 0x3ace03181e69d63 0x3aaa75ac0550269) (w 0x1040f14eb78a4e 0x3aee37d83229d73 0x348c32d8b0d0cc1 0x6740fc8294961b)) (q (w 0x134c75786111d7b 0xe045f886d30d9a 0x1a4c34e872100d2 0x41c0868bef0d1e) (w 0x3afe1f5849b0216 0x1a3c760c16f1671 0x3b0475f4ec3870e 0x11b424d82971d86))) (q (q (w 0x3b061f5810b020e 0x1e9a761c62f0c79 0x11b423f84811d82 0x7dc0e24ec190b2) (w 0x3abc6a6819d03ca 0x83c193833e9d8b 0x35340ce81f903ee 0xcfe06f8ec0864f)) (q (w 0xd6c760c67d0f5d 0xcd45868ec78606 0x2c36271889b0f72 0x2c32764c4f51d8d) (w 0x5ac0da857b049e 0x8459c81e303ce 0xe1c1c6868f0032 0x21640858107021a))))) (q (q (q (q (w 0x11fc24083eb0936 0x93c7644b0d88da 0x8459c81e702d6 0xa5c5868ebf0032) (w 0x11b423f848110b2 0x3afe51987b6961b 0xcfe19f80df161a 0x1a3c5a9840907b1)) (q (w 0x2c3624c810717de 0x2c3459c816f0f4d 0x12046008e7707d6 0x3b2619f846d08fe) (w 0x3b245238ec70f6d 0x79c0b58541049e 0x2c3400c80211672 0xfac73b833f1802))) (q (q (w 0x3b26236847f0902 0x1034034805d129d 0xfac764849f026a 0x11b423f84811802) (w 0xf942a7433f867e 0x18cc2bd865c9d93 0x2dbc19d81e31d97 0xd02766c6cd1a9a)) (q (w 0x674308820f0cae 0x7940f38e910af2 0x1a746b486cd1d9a 0xb1c3084e91881a) (w 0x18cc5b283430aea 0x3b3612c8b6f1ca6 0x1842767c3170cb9 0x1b347624ed18e7e)))) (q (q (q (w 0x3b4e349869d0da6 0x6dc1ec835f1ad1 0x149418b8deb057e 0x3b56236849f081a) (w 0x6e46e58d4d03c5 0x3b5e34e8d690d9a 0x1fca76cc52507b1 0x79276dc7f11136)) (q (w 0x198a76ec1e31a9a 0x37c19f4cf799ee 0x641d6868e867f 0x641d6894e9dbf) (w 0x3b8624f8135081a 0x1e82771c0190271 0x3004770433f867e 0x11fc24083eb10b2))) (q (q (w 0x15ec15f4ee588da 0x3a041a34ee79ace 0x3ba65a58b6f1d03 0x2fc2775c2e90545) (w 0x11b424d838109da 0x216408581070d1e 0x11b423f848107d6 0x3bbe2bd86609ddb)) (q (w 0x1e8a778c15f0545 0x3bb67768ef381ca 0x3aba77acef10f45 0x103c4694ef78af6) (w 0xe344694ef994c2 0x12040108ef49df7 0x3bb40718b3908fe 0x3b82776c33f08da))))))))) (q (q (q (q (q (q (q (q (w 0xfac6008e77161a 0x3bb4236847f0902 0x3b8634e8294961b 0x149c3158e5707b1) (w 0xcfc7794ef58a4a 0xcfc3d14b0d961a 0x1b4c2be8eae867f 0x8b446986dd0826)) (q (w 0xa3410481e303ce 0xcfc4df82a30c1a 0xfac010849903ce 0x12046008d39026a) (w 0x4071805d08fe 0xcfe2368eed161a 0xf646af86db1ded 0xf9434749bf83c6))) (q (q (w 0x1a3c1c083d8961b 0x3bb6085810717de 0x197c33084d31cb1 0x3be272cc69d1ca6) (w 0x3bde53088570476 0xdaa77cc33f0f41 0x117c1e34efd8cf2 0x3c0633c88469dff)) (q (w 0x211a781c4c11dfd 0x15d43084f059dfe 0xf5c2698d650726 0x3b140b9806c9e0f) (w 0x3c1c4a7838d1dd2 0x1b4438686cf0d52 0x2fc382870b0e12 0xfc1f5868f06ce)))) (q (q (q (w 0x1b547624ee98936 0x3c26379871d0d8a 0x1b6c350810f1d89 0xeb41c383d90d9e) (w 0x14bc1f04f0b8702 0x184415a8edc9e1b 0x1b1436d8ec49e1f 0x1844788c5630e42)) (q (w 0x3ba405f83ad070e 0x126c01f88b90d2a 0x1a3c0878ee89e27 0x3c2c24d803f07d6) (w 0xfc1f58f1309a6 0x11b442c87a70936 0x188c77787fc9dd3 0x3bbe0d782c1061e))) (q (q (w 0x6e43fe8b870b09 0x40c77787e3056e 0x6bc236849b06fe 0x7147838efa970f) (w 0x1b7436986e10dbe 0x37ac5ee86608dbf 0x2dbc38a86df062e 0x8b45c38b4b04b2)) (q (w 0x6401081e703c6 0xfac774800306c6 0x2164236849b007e 0xe34276894e8dbf) (w 0x7ec57e4b8787d6 0x98c0b98637064e 0x1cac1eb806d0c22 0x11b45c383931d8a))))) (q (q (q (q (w 0x1a3c0878709017e 0x1c3436886f9007e 0x1c2c35486cf0e0a 0x3c22193c3eb06ce) (w 0x2fc788861109a6 0x134c78746a99da6 0xf64368c7210d9a 0x1aa408786a10d3a)) (q (w 0xc9c1c083ad070e 0xfc1f5846d0f4e 0x1b6434f8112864f 0x13b445e838d1d5e) (w 0x1c5439546a9807e 0xf5c26983930c22 0x20544598f048df3 0x22f643687b29167))) (q (q (w 0x211257ec2650cd2 0x22cc57e88131e06 0x186c41848b384ca 0x1aa40dc88b31072) (w 0x840f381e30f4e 0xc9c00183630032 0xfac1ae84e310b2 0x1b7c236849b06fe)) (q (w 0x1aa60ce81e0864f 0xe1c0dc89430d1d 0xe0449b46df9dbe 0x28cc19348b386c6) (w 0x1e14236847f0902 0x15e476e43279df2 0x134c38586110d9e 0x1a3c4a78367017e)))) (q (q (q (w 0x1fc24a1c03f07d6 0xd6c18189b31542 0x19f4342884495fb 0x300a57ec18715fa) (w 0x2bf441b88330606 0x26fc133844495fb 0x3bf43ed49bf83ce 0x1f5c3ea87df11d2)) (q (w 0x1bcc39289bf15fa 0x78c127857b1aca 0x40c4a1802103ce 0x216401f83eb09c6) (w 0x126c1c68387066a 0x15d46b2472588da 0x253c05f84d30c22 0xe3439280191dbe))) (q (q (w 0x126c01f83eb070e 0x20c2269c85908da 0x250e3f587258c46 0x134c3d187b718b6) (w 0x103c6c144d389c6 0xadc15a86f91b6e 0x3b7c347802103c6 0xfac01f810f0dbe)) (q (w 0x1a8434e86d08df3 0x3b7c23683631166 0xfac01f810f0dbe 0x1b7e12e8bde8da3) (w 0x126c26986d10df1 0x2132269c85908da 0x3b6c30f883918b6 0x1f8464687d08df3)))))) (q (q (q (q (q (w 0xe1c75546f98df2 0x1c241b387b70f46 0x78c0108d4d0d9a 0x2e1c7554afd83ca) (w 0x641d687b70f46 0x40c37c81af15fa 0x2bf619a83eb09c6 0x2e1e181867d06b5)) (q (w 0x20e25eec1870f6e 0x1e8c5ee88371136 0x1a3c01081e7049e 0x2bf408786d11dbe) (w 0xfc1f584e309a6 0x28cc42c846d0936 0x120477c8785064e 0x3962193c46d08fe))) (q (q (w 0x6d446944d38d42 0xb2430846d1871a 0x1aec001811295fb 0x13941f58d23129e) (w 0x300e00c8e8297bf 0xc9a646c40f1b6d 0xc9e236847f09ea 0x360e7328a9b17a9)) (q (w 0x3a427684ff126d 0x2d7600a8b5c9cb3 0x79a741c0e90d29 0x3a0a755c015003a) (w 0x11b424d803f0172 0x5746c64e8390b2 0x3b6e074869d02c6 0x3b6a774c1850ed9)))) (q (q (q (w 0x11b424d803f0172 0x3be43d38e8310b2 0x215c3db4edb864e 0x101c20785ea9ddf) (w 0x3c160668abc9df7 0x50c1c084c11025 0x20dc3ce81871cb2 0x126c01f85011e0a)) (q (w 0x216476d81030172 0xc9c0668ef908da 0xfc34a4f07852e 0x2dbc7424f098936) (w 0x3c243d38b4b062e 0x11f400f80b90d3a 0x11b424d803f1e0e 0x3be414b832710b2))) (q (q (w 0x3c3e11d86e09e17 0x298442b8b1905f2 0x11b47844a7394e6 0x94c3704f0990b2) (w 0x3c4e77c878484a7 0x1ebc78ac187170d 0xa5c78283269e2f 0x29cc3ce4f059e16)) (q (w 0x2c645988f0e9e33 0x20da787ca6110ae 0xadc4784a7394e6 0x1b341af8edd1166) (w 0x11b424d803f0d3a 0x3c3c4094f1b90b2 0xfc34b847d1e36 0x3c3e42c846d0936))))) (q (q (q (q (w 0x204c0f282b710ad 0x13040298f1b1e1e 0x40c0c38143027e 0x29cc236847d10b2) (w 0x3c2c7828f191e12 0x126c00f803f0d2e 0x11b442c80b908fa 0xa5c19380cd1df2)) (q (w 0xb9c1514a739e0e 0xcdc4e54f058326 0x8414f82a303ce 0x3b47024f078032) (w 0xfac78384d29c0b 0x1e8a783c4811e0a 0x8241514a7394e6 0x18c41ec4f0b8326))) (q (q (w 0x198432f840f1e1f 0x3c7610681e69e33 0xe342dd8d65129d 0x369c3d34f1f870e) (w 0x23c2790cf09051e 0x1a3c43388b30636 0xa2c08788c50326 0xfac42c849b007e)) (q (w 0x23c6236847f0902 0x29247574f219e42 0x322437087ff0daa 0xa3416c8209045a) (w 0x79c0f187fb0c12 0x3c1c462829f0546 0x3c8400181970032 0xfc23f848109c6)))) (q (q (q (w 0x3c1e42c846d0936 0x29cc78380eb14e5 0x7c7694f079df2 0x126c1d68f1a9da7) (w 0x65c4784f1b88da 0x19f432648f1918a 0xa74791c2d91e43 0x11fc2718f09051e)) (q (w 0x3c8c1514f2588da 0x11fc2718f25032e 0x3aba791c8f108da 0x1a52792c3ad070e) (w 0x35ea793c03f01da 0x3ca60f380ab8156 0x219a795c31b1691 0x3c8a796c28b0326))) (q (q (w 0x29cc7838ef901d6 0xb8c77b4f078f5e 0xa3c14e87b709d6 0x11fc24083eb0936) (w 0x13b43684ef788da 0x3c2c37086d51d5e 0x79c14686d1845a 0x65c00c829f03c6)) (q (w 0xfac42c849b007e 0x3c2e236847f0902 0xa3c14f81931ded 0xfc7028f0b1e12) (w 0x3bde42c846d0936 0x215c17a831d0dc1 0x3cac796829b0f6e 0x43c47880ed0d2e))))))) (q (q (q (q (q (q (w 0x3c1c5398ef70516 0x11b442c849b007e 0x103c38c48f19df2 0x18244e5865b1d5a) (w 0x151c78d8b0c94e7 0x126c01f84f508fa 0x3a0c42c80b908da 0x9743ab8da2961b)) (q (w 0x103c31986e70e32 0x13c4330865f1e32 0x2bdc58e82b70372 0x7475581e308fa) (w 0x3a0c5868015003e 0x126c42c8ef9064e 0x197a586c8f108da 0x2c3277bc633058a))) (q (q (w 0x23c6478846d12b2 0x22ca586cf250d1d 0xfac0cb868f09da 0x1a4c3698b0c9e0f) (w 0xfc23f848107d6 0x2c3642c846d0936 0x640f186d103cd 0x3c1c14f828d161a)) (q (w 0xfc23f848107d6 0x1b4642c846d0936 0x2c361c083871b71 0xe0458687191da1) (w 0x3c1e39586109da3 0x1c14384838d0c6e 0xb847688367129e 0xa3c14e8aaf09da)))) (q (q (q (w 0x12041f586d10006 0xc9c236849b08fe 0x954370463791e2 0xfc42d346d184ba) (w 0x13f4275871c9e13 0x94e12d82529e17 0x78a12dc5a90add 0x1b84129822d1af6)) (q (w 0xb8c70d4f1b8d2e 0x1ffc78187f49c37 0x3b4a791c7fb0f1a 0x3c9a769c387075a) (w 0x2ac0f24f258172 0x3c96792849a8157 0xd0a793ce5908f9 0x2e434a4f2f85ba))) (q (q (w 0x18dc77c8e829e63 0x22cc3958e928c6f 0xa2c23f848107d6 0x1a3a741c38708da) (w 0x3a4e23f848107d6 0x15b2799c1b91941 0x65c4624f358c8e 0x3a0c7494f3781da)) (q (w 0x3ac79b869d08da 0x190a79cc10f0222 0x350c23e8f3b87da 0x1eda79ec6971e16) (w 0xeb47934f3f917a 0x4fc3c24f2783ce 0x1a3c1f280ab02d6 0x39640dc805308fa))))) (q (q (q (q (w 0x40c6b48ed7012e 0x1abc066846d0936 0x2164088810f0d2e 0x3d0e16786109e83) (w 0x3c5c41b4f458572 0x3c5e3ca87fb0fae 0x18440c082d102cd 0x2a415b82b50682)) (q (w 0x11f41d683a91dba 0x8440fb80971cb2 0x1abc793819d041e 0x1b3434b86c30d7a) (w 0x18d445946af8d3a 0x3b7415a861116de 0x3b6c23e83ad06be 0x1cac35786cd066a))) (q (q (w 0xc9c1c0869d070e 0x43c088849b1e72 0x11b477c863710b2 0x3d1e0c081669e4f) (w 0x1b8412982090416 0xad430882d10c6a 0xd7c4598edd0362 0x3c9c72c847d075a)) (q (w 0xe041c3872b0d5e 0x11b424d8f39064e 0x1b3434b86c30d7a 0x44477c810f0d3a) (w 0x1aa2105c63710b2 0x35a47a081b903ee 0x126c34783d307de 0x43c34e86cd08da)))) (q (q (q (w 0x1cea357c8590222 0xad40ce861103f2 0xe340558f290e56 0x57472c84070822) (w 0x1abc23e816109da 0x1b34350846d0936 0x2164088810f0d3a 0x11f41e9868e8157)) (q (w 0x98c6bd8edb1dae 0x2ac088810f066a 0x126c79c83270416 0x23c431b885908da) (w 0xb340b341619df2 0x94c1488d350572 0x3b5c0dc8d7b0142 0x1a3c1e983ef1ad2))) (q (q (w 0x1e8a208c69708f6 0x3c5c3d3878517ba 0x82c055824f02c2 0x126c79c83271df2) (w 0x18dc478885908da 0x3a8c31681548157 0x1aa20aac50108da 0x39ec79e81b905f2)) (q (w 0x36ac347841107a6 0x2ac280847d02aa 0x11b424d8f39064e 0x1a7436686a10e2e) (w 0x21640888ef9021e 0x3ce419380e90c6e 0x11b431b88590936 0x3b4457e829c8157)))))) (q (q (q (q (q (w 0x11b458688b3051e 0x1a3c76f8dfa82ab 0x82e12d87fe82c3 0x2aa208ca190155) (w 0x7c798463789ea 0x5d46bd46a9807e 0xf4c1f28ed70a92 0xfc3548cf50d1e)) (q (w 0x2e423e849b003e 0x2ac77c846d10b2 0x2ae31b8411064e 0xc9e1818a7f0fdd) (w 0x1046436861f0fdd 0x18de33486671065 0x552354c28d16dd 0x199c3d941558712))) (q (q (w 0x138c3db84110d5f 0x584354829e8d7b 0x253c0018001032e 0x1af423f415582aa) (w 0x336c661416188da 0xeec1b346bd89c6 0x126435e8001006e 0x55424f46bd87d6)) (q (w 0x2dcc38c87070d7a 0x33fc41c851f0a7e 0x58442688470b52 0x120460084e307d6) (w 0x22ca0aac46d08fe 0x159a0b0c35f0712 0x13045ff46bd8b52 0x3be407581548d87)))) (q (q (q (w 0xec75c41558156 0xf401b81e291e3 0xd02478c8f1093e 0x394c1748da70d52) (w 0x3c141f586a98e32 0x149c075847f0902 0x11b40aa80ab0a4a 0x2114208884682ab)) (q (w 0x2f7443687b697bb 0x2d3c236847f09c6 0x19ec3fd4cf581d6 0x1ecc4368dab8cf2) (w 0x3ac23f84e30f6e 0x5542368cf50a42 0x1aa429541558156 0x1bd42f887310a7e))) (q (q (w 0x300478283eb15de 0x99473f847f0902 0xf641f685f08d53 0xfb45774cf595c2) (w 0x11b407586a89bf7 0x15fa354c1550156 0x1834147828d15b2 0xa743f681970326)) (q (w 0x187c30d85b90546 0x1ee4326866305b2 0x1edc28c87a7064a 0x19f441c4ad989c6) (w 0x20da75cc7a70cd6 0x3ae442688030ce2 0x2b66236847f15b2 0x3b5e33586690ff5))))) (q (q (q (q (w 0x1e9a56cc0eb15b1 0x3c166a98edb8cd6 0x354c78bc61f0f49 0x1aa4055849315b2) (w 0x3c9e02c83ba95b3 0x184414786a102c2 0x357c32a85bb0e3e 0x157445a842906c6)) (q (w 0x146423687af189a 0x149c292871d07b2 0x1e9c3c28521112e 0x336e66d829c9e73) (w 0x3cf60c982f30545 0xfac79c8ec10f4d 0x11b423f848109c6 0x2ac29086a91df2))) (q (q (w 0x1edc075815515b2 0x30e08780c282ab 0x184420985830e55 0x1cb474183d90362) (w 0x3a4c3508f2d198a 0x56406180070d3a 0x30046648f3705c2 0x12041f5828b053a)) (q (w 0x23140c9846d08fe 0x1cb6087849e8d53 0x6e4527c657149d 0x1aa256cc2bd0576) (w 0x5560aa80ab01d6 0x234c02c8b6f16fd 0x1a6a354c94f0e32 0x16940f2874704a2)))) (q (q (q (w 0x127c6378037007a 0x1aa420684090826 0x2ccc751864307da 0x1641dc46a988da) (w 0x2abc0aa4b7f8712 0xeb4762415588da 0x2fc741c49f1526 0x127a760c3670d42)) (q (w 0x1acc089852b1d96 0x1b6475786f50e62 0x9ba765c1e30e32 0xd0c053857b1abe) (w 0x14fc2a08895093e 0x7ec1638ecb17be 0x78c0f38eaf03f2 0x6400d82951d5a))) (q (q (w 0x3b04001802106c6 0x1b3436c86ef0e0a 0x300438c86f307b2 0x11b423f848107d6) (w 0x6436b8eae8037 0x44c34a86b70042 0x104c24f857d017e 0x1204306801b081a)) (q (w 0x1b3475e401b88da 0x10342048f26814f 0x29c384871906ce 0x6c002800111e2) (w 0x11fc2408c0107d6 0x5540558ef908da 0x29e1f58d408037 0x20e214ac86d17b9)))))))) (q (q (q (q (q (q (q (w 0x31bc14a86371e02 0x29c20484130f6e 0x138c45e40a789c6 0x1bbe0b98e80852b) (w 0x1bba44ac6790f65 0x394c5b246ef84c6 0x127c12c8b6f0af6 0x44c75781e703c6)) (q (w 0x1b6400180210032 0xa5444a87ae917b 0x19542dd8f06852b 0x2bbc10981e68cab) (w 0x195463785ed0766 0x1eda44ac71904ca 0x22f44a78895052a 0x149c38c86f50d66))) (q (q (w 0x300400d8ef9014e 0x11fc24083eb0156 0x1c2436640a788da 0x3b7444ac367052b) (w 0x127c01b803d0776 0x22f6000840d0812 0x16476e803d093d 0x1c644a786cd0712)) (q (w 0xd6a5eec001117a 0x3ac444b835511c6 0x3222471c88f0606 0x1fac3f787e30606) (w 0x20cc33e87fe97bf 0x1e8c5ef88e31b56 0xb14048816491c7 0x181432e831f03f2)))) (q (q (q (w 0x15f40c081b5017a 0x11047628edd093e 0x19546af83b30752 0x1a844a780b711c6) (w 0x1bfc36c86cd08f2 0x1bcc35586c10e32 0xf6437a87310a56 0x11fc27183eb17ba)) (q (w 0x24623684811802 0x3b1c62d88970f29 0xdfc4df8f230f46 0x44c0f3849f049e) (w 0xc01083630032 0x1c9c359835d0122 0x138c1f58bdd0dea 0x11b42408c0108fe))) (q (q (w 0xfac5ee80a70f6e 0x6c2408c0108fe 0x11b477c80ab02aa 0x160c0d786f88037) (w 0x1edc0818eb70f4e 0x104c293849f0f46 0x2f74053801b081a 0x120460084e307d6)) (q (w 0x554055846d08fe 0x1b64741401b942e 0x127a048c0b90d9a 0x7c23686951da6) (w 0x1aae78b87b8814f 0x1f4237cc0a70d1d 0x29a37fc7e10c3e 0xd7c5ee87190122))))) (q (q (q (q (w 0x253c048c46d003e 0x3b340f348e3803e 0x127c03683931d22 0x1a54352870f0dde) (w 0x23c434886930d3a 0x33415480d70322 0x7c048846d0a4e 0x3962036c5250a4e)) (q (w 0x644478809181ae 0x11f4066846d0552 0x1aac293806d08da 0x2af43d3406d8f46) (w 0x1b4352c0cd0f46 0x5540558ef90f6e 0x5dc2a7401b8036 0x1aae27a847c80db))) (q (q (w 0x20ea377c6570c21 0x26fe31b886d0c36 0x26fc5efc6bd108d 0x3a041328e7e9d03) (w 0x3a06206841314ae 0x43c5794e839a82 0x99474f8b6e95e7 0x8400c81e704b2)) (q (w 0x1c641ec87570d42 0x37ac579852717ba 0x3a0e1ae8e83062e 0x226c748c61b0ff9) (w 0x104c52b87b91d3f 0x2bca756cd41081a 0x223a377c2930dde 0xad424f488f91b2)))) (q (q (q (w 0xd8c00c81e30726 0x1bbc30886a10042 0x3ac6293846d0e56 0x1a84010801903c5) (w 0x3c543ff4eb79a8a 0x223c6d587991066 0x79c127825d111f 0x1a846b580210032)) (q (w 0x1cac75886ef0c66 0x1c3c75b81b10372 0x2f7438c86f507b2 0x3a0c756852708da) (w 0xfac2718c010f46 0x1edc236847f0902 0x3ab61328e849d07 0x3ac63f0861b0fb1))) (q (q (w 0x3af600f81611ad1 0x2012760c0150779 0x29341aa4ec5957a 0x2af43fd4a4d830e) (w 0x29361818a4c9d8f 0x6dc765c03b1db9 0x6dc765849e9d9b 0x3b2e36386930222)) (q (w 0x1e8a769c5b50359 0x9942f84f0182aa 0xea454989bf1e0f 0x3c9e0dc83929e47) (w 0x1c147668eb70e1a 0xf5474783670d9e 0x19242ce8f229d1f 0x64479a82aa9e47)))))) (q (q (q (q (q (w 0xa445b781e71e6b 0x1a8434e87210c22 0x35c00f835d019a 0x2a4c1c486691e46) (w 0x79a791c3ad08da 0x2f7c13285f11302 0x2f7c79187ae97bf 0x126474783a9075a)) (q (w 0xea626b801f06ba 0x26fc30882b31d59 0x2cec33142b38e42 0x295c2c085b90c1a) (w 0x3cd40f04b3b8372 0x184414882b516de 0x19a459d87210566 0x1a74350835d019a))) (q (q (w 0x7825efc01f0172 0x99479985f10426 0x3b7431b860d0766 0x7c0dc8b3b0b02) (w 0x2dbc497856c8c6f 0x145414882b50b66 0x18dc39082b30c22 0x2ac28c847917be)) (q (w 0x55434e86a106ba 0x44405c86910d8a 0x1ee400f846d093e 0x127c05c81110d1e) (w 0xf5426684d70752 0x7c0aa80ab08da 0xea61af83928567 0x351424f81b91a82)))) (q (q (q (w 0x3b2c3898005021e 0xacc29587310e66 0x7c0aa80ab08da 0x18de28483e08567) (w 0x3a043d7892f8a22 0x3a0c1ae82b3080a 0x3be405581550036 0x13fc6a042b39e02)) (q (w 0x3b2a5efc4cf081a 0x133c295873101d2 0x11f45ef849f0172 0x1ee2740ce8308da) (w 0x104c52b8c6f137e 0x138c5ef8e810812 0x6c23682b308fa 0xace77c80ab02aa))) (q (q (w 0x3b5415f81b70d41 0x3a824dfc31715e6 0x1a74742825104b2 0x26fc0888ead0d2e) (w 0x11b400f8ecb0e9e 0x26fe6f5831715e6 0x2f7e0b1815d0685 0x11b418b89bf08fa)) (q (w 0xacc3db4e819d06 0x2ac0aa801b1d02 0x29343fe42b39df2 0x3b1c526c61b0f2e) (w 0x3a0675c8eb11d8a 0x3a02750cec50fc1 0x3a3c7524e81819a 0xe3c5498d45000e))))) (q (q (q (q (w 0x11b424c8e810372 0x29343d14e81803e 0x14647408b3b0f5e 0x29360668ea11d72) (w 0x1ebc3d1892f1d3d 0x2934202840d1676 0x33428c8eb91d42 0x3a064408566949b)) (q (w 0x2cb412982071645 0x3b3473d82910d92 0x3af40b08cc911e2 0x7c2368ecb0e1e) (w 0x1c541d487189d3f 0x3a7c00286ef0e56 0x1264293852508da 0xa4436486d08753))) (q (q (w 0x1c3c6648ecd1cf6 0x3b2c75e81611d4b 0x17b2758c01f08da 0x1b8436887190b46) (w 0x196418d872b0e3e 0x351457986ef0362 0x149423683a91d62 0xea67418a4d0a4e)) (q (w 0x3a843d3889b0f45 0x293423e84e3019a 0x6c19f80ab1d06 0x55431c82b308da) (w 0x2e472c46ef83ae 0x3a0c24f8111149b 0x1bbc293833f02aa 0x18e400d847d0156)))) (q (q (q (w 0x184272cc46d03ae 0x1c8c3198ec58522 0x97438787150dca 0x47558393165a) (w 0x3b2c7528d689d8f 0x2dfc0484ea59d8e 0x3aac127888e9d8f 0x2cb410386e0911f)) (q (w 0x3b3473d82910d92 0x35a43878cc911e2 0x3b1c752888f1d96 0x11f427186ef0a4e) (w 0xacc72c849908da 0x55431c801b1d06 0x35c0eb833f0156 0x6c19f81551d06))) (q (q (w 0x223e0eb80ab0c72 0x31342608ec70fa9 0x223c3eb87890fa6 0x1464236847d09c6) (w 0xcfc0aa801b1d06 0x1bbc29386390566 0x1b42447c1d70156 0x17ac2f886550522)) (q (w 0x77c59482529cb3 0x3d1a594c6971af6 0xb4478d82530412 0x3b7415a86110c66) (w 0x1afc34b8d4d1652 0x3a9634886c5000e 0x1b94794815b0431 0xae40d881db012e))))))) (q (q (q (q (q (q (w 0x1a7430886330cae 0x64459b820a8433 0x2cde15a820b83c2 0x25c0b380a90301) (w 0x79443381b1041e 0x86431982d103ce 0x39647528b370c22 0xf941af83ed07de)) (q (w 0x11ec1ae80cd07b2 0x1afc34e86970d42 0x25e00f80b9000e 0xf641f283ed1cb1) (w 0x1b0439080971d02 0x1a8434b869d0d5a 0x127c05c81111d96 0x223c1ae801f0752))) (q (q (w 0x55400d8e8308da 0x149431c82b3067e 0x75c05586ef0a4e 0x2ca472c820a812f) (w 0xf641f2835f07da 0x149406682b308da 0x3adc1ae86ef0a4e 0x1b1476e869d0d2e)) (q (w 0x6e46a28a710d22 0x554741801f012e 0x18e400d833f0156 0x1b0c3ed40a983ae) (w 0xd7c1f687d51cb2 0x23a433e83d907ca 0x2a43eb87890fa6 0x7c75b86970d3a)))) (q (q (q (w 0x554741851908da 0x149c29282b3067e 0x29c46a280ab0dde 0x18e400d80970372) (w 0x24423e40a983ae 0x25c0dc8a710152 0x11b474186ef0a4e 0x6c19f81550156)) (q (w 0x3d1204bc1d70c72 0x2cdc30840a98522 0x35ec054873b04a6 0x1a5c35086391dba) (w 0x79a054c6910d8a 0x59c0ba8d7b04de 0xb440fc82c9033a 0x6c415a86110e76))) (q (q (w 0x1afc35086390152 0x2a634886c5000e 0x17ac2f882310b99 0xd7c1f683ef0152) (w 0x1c841ec849f07ca 0x148428f86a11d7a 0x33405580970a36 0x1d3c375847b06ba)) (q (w 0x18e400d801f1d96 0x11b40eb833f02aa 0x127c7588e9e8153 0x55423680a90222) (w 0x146c28f86390036 0x2a60eb80ab012e 0x1c040b3cb3d0c21 0x60638787170e46))))) (q (q (q (q (w 0xd7c5868f431da1 0x127c0d881810726 0x43c05d8d4515e6 0x11b43d180a9000a) (w 0x147c31c801b02aa 0x2ac04b851b0a42 0x8ec15c40a983ae 0x295c2c085cb0c1a)) (q (w 0x370c6bd41818372 0x147c1ec83e506be 0x11ec05580970a36 0x1a443628edd1d6e) (w 0x55419f8d4514e2 0x18e400d801f0372 0x11b435580a903ae 0x25c23689d1012e))) (q (q (w 0x5dc76483d88153 0x39ea105c01f0d42 0xf941af854f0676 0x6dc5ee849f057e) (w 0x3b2c387820b0222 0x18e400d815508da 0x75c055851b0a3e 0x7c23d80970152)) (q (w 0x1c8c39e86108433 0xe4c1af8ed084a7 0x127c18882530e1e 0x1408780bb15e6) (w 0x18e400d846d0432 0x25c28d85210a3e 0x86605481d70156 0x1842129c29115f9)))) (q (q (q (w 0x2dbc39f83470562 0x864355425384a6 0x3ada10cc09708da 0x2f743958d8d04a6) (w 0x15042788d230e32 0x11b410c847f0902 0x147c31c801b02aa 0x75c055851b0a42)) (q (w 0x1a3a10cc0970152 0x153c76e83e50766 0x13d40bb86c508fa 0xf62129cb5d0d22) (w 0x11fc24084f11d6e 0x6e46a28a7104a6 0x147c28d80a90432 0x11b431c801b012e))) (q (q (w 0x25e0eb81550156 0x6c405d816715e5 0x1c0400f8eb70d42 0x2dcc38f8bdd0153) (w 0x146c290851f07b2 0x8660ad854e82cf 0xfb43db82538c86 0x59c23d809707ca)) (q (w 0x75c0aa80ab08da 0xf941f6825282cf 0x59c00d88e304a7 0x146c28f8155067e) (w 0x59e23d81d70156 0x1eda0cec2130339 0x25c236816718fa 0x184416386e282cf)))))) (q (q (q (q (q (w 0x67436286cb0ac6 0x238c26b8e351d46 0x1400f801b067e 0x2ac0aa88bd11e2) (w 0x3c42164c46d03ae 0x2ec24f8611075a 0xcfc23680a70172 0x29e00f81d702aa)) (q (w 0x2ec38285630c21 0x135c0538d4306ce 0x554055846d11c6 0x7c0eb801b067e) (w 0x3cc474340a78592 0x7c05582c9014e 0x29e23681d7067e 0xf405dc0371db9))) (q (q (w 0x23c46a68e7b093e 0x3cc41c9849e8593 0x1ccc36387130592 0xfb44a9852b0e62) (w 0x29c1e983d506be 0x554055833f08da 0x7c23d81d70036 0x9542f840a782ce)) (q (w 0x11f2168c5eb0b9a 0x6c053833b8a02 0x3a3a00dc1d708da 0x4445ee849f0712) (w 0x75c0aa80ab08da 0x3a8c10a85a4814f 0x225c09f43a98c76 0xb440ce81e0875b)))) (q (q (q (w 0x3b741d983a90da2 0x2ac26b8155056a 0x3c721d4c29103ae 0x1b9417c86410426) (w 0x127c76f8edd0362 0x135c30882910752 0x3bd439083d90d8a 0x1a4434e868f0e96)) (q (w 0x2ac05386a10d2e 0x75c0aa8ecb0e9e 0xeb43c240a788da 0x40c6a580530f4e) (w 0x103445e849f0d1e 0x55423680d7014e 0x3340eb80ab067e 0x7c23d801b02ce))) (q (q (w 0x2a2053c0970f6e 0x1b1c39187130592 0x14ac39887330e72 0x254c3db40a9803e) (w 0xf541af83ed0152 0x2ac23680a707a6 0x59c04b81d702aa 0x1eda00dc47b0036)) (q (w 0x11f404b80a78a02 0x3b1200dc46d0036 0xbe42d240a98c5e 0x258c302863b0c7e) (w 0xe1c02c8747166a 0x253c37986a11526 0x147c06b825307b2 0x13cc0eb80ab0a36))))) (q (q (q (q (w 0x59e2368c7d003e 0xd440c8824f03c1 0x59c00d4253855a 0x3a8a0b3c0970f6e) (w 0x225c192825305b2 0x94c0dd86f884a7 0xcfc0aa80ab1a82 0x3a406b80cd03ae)) (q (w 0x94e236850108fa 0xe3c0dd80bb093d 0x1e2a05dc6c70d26 0x94c3cf82c98c3e) (w 0x1cc4055852b07aa 0xcfc06b80e90176 0x2ee23681d702aa 0x127a129c8970f09))) (q (q (w 0xf4c20688bd1e62 0x6c05d87a68753 0x140423e83a902ce 0xcfc055815501d2) (w 0x5543d1846d03ae 0x395c47140bb83ae 0x2ec29285270c56 0xcfc236850108fa)) (q (w 0x2ee0eb81550156 0xc8a1d4c685151d 0x60458c82b90b7e 0x295c2c084130c1a) (w 0x3a3c29541818372 0x59c0c0840d070e 0x3b2c3a787310df6 0x11f405586a11dea)))) (q (q (q (w 0x75c0aa8b5d0a02 0x6c0dc8d4514e2 0x25c3db846d0176 0x2ee12783508037) (w 0x25c3db801b1465 0x82c5fe86a88037 0x147c06b817705e2 0x6c27980ab0a36)) (q (w 0x11b463e801f03ae 0xfb45ee86f8812f 0xbc423e8ea30c86 0x11b406b80e90a02) (w 0x75c19f81550156 0xadc0f041678036 0x1b145b7819d1d0a 0x1034348869d093e))) (q (q (w 0x1cc4304852b1992 0x3b2c751863f0c86 0x3a42808b1905e2 0x554055846d01ae) (w 0x59c04b801b03ae 0x59c4df833a812f 0x554055846d012e 0x25e519801b03ae)) (q (w 0xbbc0b3c3150dc9 0x6065b78d8d068e 0xf9406b8bdd0415 0x13d42a7847f08fa) (w 0x147c0aa846d02ee 0x25c15980ab0a36 0x2aca00dc01b03ae 0x350204bc2370466)))))))))) (q (q (w 0x24424040ab994e 0x676072847e82ab 0x32b4105c28b1991 0xc8e0448c808567) (w 0x1e5219fc1a50ad5 0x1d6c78943ad81be 0x13c60e389b287df 0xcaa320cef30f09)) (w 0x1aa61aa835b04f2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(13,57180443811881),(17,62871669684270893737582734),(37,972869339471618183),(54,53332488618049),(72,418881499824300038),(75,69827377356839),(83,16912195669),(84,563003834994483255),(85,237713202851774116047855476780),(93,869299194304921649),(97,26297162090371741957390355),(99,12483518613),(125,959372835650085017),(145,117657945956485),(170,3431477248763514880006),(176,27204041057644087159070738),(179,14905261980171605827628),(192,122106119759861839340838944),(206,414377900465627161),(232,1040424433662099591),(233,69520245214845237038596230),(236,19647332235249081842548777),(247,792726454291169289),(254,4648863265240792809516),(257,138551351550127),(261,391858251249393671),(268,436899746759024661),(276,130305819279501),(282,30239925592079),(284,8117540287063462060180),(297,106113677393944),(301,139104395755684),(318,106115355779217),(319,132504104681649),(330,2662693),(345,123615875171915710570340373),(356,140197933531160),(360,7423673909982550660257605707481129),(389,90713736257556),(400,1432213955031851062),(401,72846082639502610659614873),(402,106115690905654),(403,77380587377132360002568246),(405,140200686117036),(413,68725181661252),(415,13154820265),(437,77380144799410671112683673),(468,8892344059559316725920),(470,1008889885857849365),(492,224306412503116),(503,6678405983197058490453),(505,118761551700173),(511,108313439215748),(520,9445881522747255685174),(523,38387453479846891496267846),(524,572019280922140745),(571,14351972260597132320786),(579,119311307145365),(583,120960574890132),(611,5030592243528567645568295047970964),(613,5030634333489903492633723300675720),(617,21103401209868102256751613842127110148),(618,14757823148216879308818),(620,572017632124526614),(632,7121294493398921978023),(689,26106183779),(699,4095641109555126394930),(743,9445881516151260635312),(795,1139534415615606988),(800,98966247743509),(808,1153060606586691772),(810,122106193763040056035655730),(839,2804229396311381688324),(840,213856219611140),(841,216055242866692),(842,1992356458997280194564),(843,218254266122244),(844,68727664771109),(845,213858904293420),(846,222652312633348),(847,3318039),(848,224851335888900),(849,1157563654847406216),(850,139092516306965),(852,9445881489759759835296),(853,53332018872388),(855,141304359002224),(856,3186967),(858,3252503),(860,9371635122109512581172),(861,3350807),(862,16980517060),(865,77380144799411770624311449),(867,3219749),(868,3252517),(871,3350821),(872,1783487578738401321),(874,3252519),(875,3285287),(877,3350823),(878,216057927548972),(879,21103786578130683547801469739321401385),(880,217707194990636),(882,222105241501740),(883,224854020571180),(886,18610672678221916912980718385530798089),(888,3350833),(889,213861052039244),(890,216060075294796),(891,220458121805900),(895,98964502659124),(896,3350847),(897,882795695307456572),(899,3252549),(900,3318085),(902,3187015),(904,3252551),(906,3318087),(908,222657145061452),(909,292766964148019217),(910,217709342736460),(911,26643054691),(912,27381252195),(913,26374619235),(914,123157584068704),(916,3318097),(917,27112816739),(918,391858252256043027),(922,3318111),(923,18135842856281024290144260),(928,3187055),(929,3285359),(934,18135842856281025699545094),(937,1085491219550249096),(938,1085491218744549509),(941,12148088980),(942,140202833862860),(943,959350843269857414),(944,8486403092793753395252),(945,14647106647829904506884),(946,14647138180724011745284),(947,8855473082259450224692),(948,508942496181780497),(1063,463922444504809545),(1064,463924093772251215),(1065,8855473083358559150134),(1066,689131017068421254),(1067,69827377741886),(1068,51682885672982),(1069,68725181653069),(1070,69825297276990),(1071,382838957635182617),(1072,382838957366747161),(1073,463922444504735766),(1074,382835107532316694),(1075,2576009637332894140240437096529924),(1076,391843406298685460),(1077,572024230469492798),(1078,140754468872412),(1079,67624126308374),(1080,51682885394454),(1081,34088551882774),(1082,50583374045204),(1083,99516071190662),(1084,1013428127551529110),(1085,968391031363379333),(1086,32989040255001),(1087,45634095063065),(1088,1067452076055724084),(1089,977347095474798616),(1090,54407307144857198919221300),(1091,977347096280104984),(1092,1148557007965921468),(1093,990910679572979865),(1094,38387564200843729929953321),(1096,8117432152838212812864),(1097,192970331111500),(1098,1319596477093814276),(1099,106113677860960),(1100,7969862718693315772512),(1101,1148557007965921461),(1102,66497598484775708381413400),(1103,77077323035185857238147232),(1104,977365238222078024),(1105,7969682573058013659200),(1106,123705863905344),(1107,1499238),(1108,835638),(1109,8006751703236677795904),(1110,9445818439365111021737),(1111,1013428677710029001),(1112,8006751703237483102272),(1113,1825632291587963895034968969199622),(1114,119307280056392),(1115,1013428127148482695),(1116,572024229194113079),(1117,1148557008301686972),(1119,3172948079714691497988),(1120,106115355779241),(1121,8006697660043565269044),(1122,30240126828564),(1123,626454483561356895021456293920),(1124,96113661366432238636785710),(1125,16711139414),(1126,1153060609002799292),(1127,12617949353),(1128,8855126288044705611828),(1129,3320765255823988736044),(1130,117110136283270),(1131,968384434159108228),(1132,1153060607593291957),(1133,896309245586243719),(1134,572008835561603134),(1135,855784545856962695),(1136,972890232944377992),(1138,855784546259771542),(1139,9297843613625530097688),(1141,7895931627206777421888),(1142,1085473624411111560),(1143,47834460618772),(1145,1139543212849635536),(1146,77380587521269540660576461),(1147,1153060609002946736),(1148,382843355748802580),(1149,8892402623948336406704),(1150,77379554463061318557016224),(1151,4685909891719199383574),(1152,118207768879236),(1153,100615582834820),(1154,1085473624411127944),(1155,68727664771125),(1156,68727664812085),(1157,119861063303365),(1158,118761551634580),(1159,117108257235078),(1160,1343597),(1161,88515048603696),(1162,972888033584619529),(1163,7969898751338826875025),(1164,69827377725500),(1165,14027432132),(1166,571992890495336480),(1167,990911779286196430),(1168,571992890495352870),(1169,869298093920936096),(1170,90168343085148),(1171,14295834788),(1172,45633759518740),(1173,201766424133708),(1174,33854018585810625662386222),(1175,139103322218702),(1176,4685909891719199383577),(1177,38387195238940657437827113),(1178,900803498021822473),(1179,3320765255821304053764),(1180,2140029502323630850052),(1181,3320792278522472734724),(1182,138554572898500),(1183,9298240007366002417800),(1184,139100905971886),(1185,123152148201526),(1186,32989040255012),(1187,572010484829143110),(1188,34088551882790),(1189,12617949357),(1190,53332622876704),(1191,3320765255824928448516),(1192,51682885673030),(1193,69827377856604),(1194,571992890495377446),(1195,50583239802933),(1196,53332018872373),(1197,139104127500494),(1198,382851601616109593),(1199,508960090381426720),(1200,562985691106377760),(1201,4169401049959085973512),(1202,4169401049959085973529),(1203,100061396803607),(1204,4685909891719534927897),(1205,30240126844950),(1206,391843407708078105),(1207,594266229667752448791673356313),(1208,563017031214399533),(1209,508960090515644448),(1210,4169292949822187552793),(1211,508960090515308561),(1212,114905475416096),(1213,4612068860133533720601),(1214,50583239548948),(1215,15839297573),(1216,13154230309),(1217,414377898519330836),(1218,90168342839381),(1219,184665178586136593),(1220,391858252256043033),(1221,391859901523484697),(1222,887308094182588581),(1223,33854018585804027250196524),(1224,88520819679252),(1225,563017029805252677),(1226,4132561606655657492524),(1227,4132561614353581309996),(1228,1040433780048076967),(1229,477901680581208801499799199793),(1230,382836208453320729),(1231,1067469673342738564),(1232,141303956250688),(1233,436899746289025041),(1234,414377898519330841),(1235,67623992074260),(1236,32989040254996),(1237,562985691240636436),(1238,3837386668333064380454),(1239,563009333223923732),(1240,3837251568591855493145),(1241,106115557138606),(1242,9371594577066536345673),(1243,68725651431484),(1244,563000536661000252),(1245,53332018757657),(1246,995412079304810661),(1248,1623493642813708484612),(1249,900799097895395409),(1250,16979959972),(1251,35737685065760),(1252,108307600261140),(1253,69825297104947),(1254,436895898602676292),(1255,14351814601070975533060),(1256,53332018872340),(1257,53332622934041),(1258,572010484829167686),(1259,4612122915425703338009),(1260,122602056810528),(1261,247715573369208839),(1262,141304224751680),(1263,14462535618802949210158),(1264,47834460635158),(1265,117651435364375),(1266,238708374114467845),(1267,328780366661976069),(1268,436900844995346453),(1269,1139532216055480524),(1270,139103053717710),(1271,572010484829126688),(1272,99516876472454),(1273,391851654179504150),(1274,14295531653),(1275,117108995408006),(1276,47833453846550),(1277,391851654179504153),(1278,68725651243059),(1279,563000534983155732),(1280,83016819294246),(1281,68723168157716),(1282,68723033915417),(1283,68723168157721),(1284,4685981954812607651913),(1285,131954817900625),(1286,990910679572709509),(1287,824242854582960260),(1288,120960709206217),(1289,9371909852130196578344),(1290,572010485164728352),(1291,53332153114644),(1292,53332153114677),(1293,129754453082280),(1294,1135039063399170237),(1295,46733271146546),(1296,68725181423666),(1297,563017031214342189),(1298,8301940149613870915732),(1299,648580475258634272),(1300,139644487065687),(1301,12147957893),(1302,107756166488084),(1303,1067415241476603952),(1304,35738154827801),(1305,68725315903508),(1306,68725315903541),(1307,1153054011731583152),(1308,3837251556495415623705),(1309,4058752127208035762198),(1310,4685981958109867147281),(1311,9445602264933125587089),(1312,68725315903513),(1313,9445881489759759761553),(1314,1153060604975915181),(1315,68725181661204),(1316,572024230469492830),(1317,106115691372716),(1318,3431477246560800251910),(1319,123315119533106292343693362),(1320,68725181661209),(1321,38387490413869084560539692),(1322,3837386689776091471910),(1323,4058752127206894788649),(1324,7969961830870668173448),(1325,1148550409084117152),(1326,554003234286264390),(1327,77380587521266241387438240),(1328,69827377872990),(1329,77380144799411771631329440),(1330,77380144799408473029337248),(1331,4381525421418350378099866277691536),(1332,136905372737752),(1333,4169432575156343218193),(1334,9445602264932722991264),(1335,1139543209829392544),(1337,2576098779594782961546606078746642),(1338,9445818464106471563440),(1339,9445602263833748177041),(1340,103366240837765),(1341,1035937873579024425),(1342,13154680941),(1343,140754468872380),(1344,1035945576267300947),(1345,972894630655205529),(1346,572025879736934494),(1347,77380587521266241387331744),(1348,3837283095438514528273),(1349,1153027618216861757),(1350,1085473625753428145),(1352,9372026932528314458153),(1353,463918595878494230),(1354,4058752127208035786790),(1355,9445818463006959935664),(1356,64685353588624012059254930),(1357,100615380787239),(1358,4685981960860727042096),(1359,1080943079768596521),(1360,9445602261084432236694),(1361,103912372674645),(1362,139101174407337),(1363,8892344072204908544136),(1364,8855337958878606925848),(1365,1139534415280119956),(1366,139101174472878),(1367,68725181661237),(1368,972894627433619589),(1369,69827377872958),(1370,140754200305865),(1371,1135033556780195901),(1372,1080973869852729385),(1373,38085295888482371839295534),(1374,139101174407316),(1375,9298239938638539014164),(1376,968391031027835033),(1377,136905372737737),(1378,77380144799411771899838671),(1379,4464621031974131597329),(1380,9445602261084499468448),(1381,1139534413736370321),(1382,66498779058369929702613062),(1383,131400163344446),(1384,4169401060404647960601),(1385,7047444454062500708488),(1386,3136320334185749331972),(1387,4169432588350818648072),(1388,1010197458956893768208167018518),(1389,1787959290313760772),(1390,869298093987987519),(1391,69825498669118),(1392,1837530776884428881),(1393,17593863831557),(1394,257510570782376071020819980296),(1395,508942496047636512),(1396,7121280982050014674960),(1397,212944427136656475319624056836),(1398,3173083187703512612868),(1399,4575283472122610548780),(1400,50583642480660),(1401,47832917008403),(1402,34088551653395),(1403,53332421550148),(1404,69825498669088),(1405,572010485097603104),(1407,45633893752854),(1408,65289669037080275546341511),(1409,1139529467276402889),(1410,222652782518278),(1411,69822679752751),(1412,247725470047715335),(1413,121501739794452),(1414,3652860698394811244615),(1415,508960090381459488),(1416,328785314934104086),(1417,4648867771589467684908),(1418,4648867771589669011500),(1419,68725651243067),(1420,8389361723),(1421,69827176046639),(1422,69825296998447),(1423,1148557009039663292),(1424,167679415926828),(1425,33852284393686771224117264),(1426,33853465129440271045066768),(1427,33853243727977340482420752),(1429,3837386676580274069545),(1430,30239858483222),(1431,247725470584791078),(1432,68725651152941),(1433,68725651284027),(1434,468430992672219143),(1436,382828510462550021),(1437,633902377325937933076073472041),(1439,14610258205025279508553),(1440,139101174407332),(1441,9482446177196128600118),(1442,27203708975691972105781252),(1443,787368252881775604444546121774),(1444,69825297104955),(1445,69825297129531),(1446,1157565308946219072),(1447,1157494381789184064),(1448,140754468700269),(1449,3837283095438648746009),(1450,572024229395554336),(1451,572025876515348512),(1452,328785314934104084),(1453,247720521641435143),(1454,468396903785209861),(1455,2029367050631890780169),(1456,972895727079120967),(1457,972895723387936791),(1458,69826370846779),(1459,9408979020801700782261),(1460,4132561614353581310013),(1461,20771662115917615945649282286008549382),(1462,68725651497020),(1463,1819489987478298665),(1464,571992890025566240),(1465,1783478785128718412),(1466,972894630990749843),(1467,314465183056012789434441646124),(1468,50583642480708),(1469,3837386668332527419400),(1470,999917878961037335),(1471,3837314620635906121735),(1472,68727664771137),(1473,1824027674583752780),(1474,1783495277937418316),(1475,9335065917328211706016),(1476,121502545199136),(1477,563003286044188704),(1478,563003284902903825),(1479,68725987065888),(1480,7822068058931142991945),(1481,9297978721614351212598),(1482,981902929958609095),(1483,562985690770808864),(1484,8892303531561723240583),(1485,972891882211819653),(1486,972894630655205523),(1487,3837386668332997222436),(1488,126452360945775),(1489,328780366661992455),(1490,12027664488512367419431),(1491,33853944681730844303654916),(1492,2271899774345981467347977513771069),(1493,463906499438460975),(1494,463901001544548359),(1495,2089231806845254059076751080964100),(1496,468430992672694351),(1497,84023517582450822507331602),(1498,563017030878896181),(1499,136905372664001),(1500,140754200207561),(1501,436900845800652817),(1502,53332622876737),(1503,571992890830938144),(1504,100616454529047),(1505,104465885880343),(1506,4219246337850592347589356008120452),(1507,77379554490087314904653984),(1508,1035950524204638342),(1509,905307647540011140),(1510,7969898762884168753285),(1511,9335065929974743072916),(1512,42540427909024748703890405990354649232),(1513,508963389319012425),(1514,572019281996005438),(1515,6235720156976914792583),(1516,1035937876733272169),(1517,972865490711117959),(1519,51131653275669),(1520,453117490250211826354417614911),(1521,453124442385452955703035224137),(1522,8855193826645483528232),(1523,14295670917),(1524,990909029500231833),(1525,1076457625304793192),(1526,572024230469419087),(1527,1842020078028251140),(1528,232759931426677612220204130308),(1529,161084493905996),(1530,120960776314949),(1531,123709823819977),(1532,1013430876733251732),(1533,563003285842878496),(1534,563000535318634528),(1535,77380144799411771631280288),(1536,52232909922324),(1537,468412297619251205),(1538,1139534415280119941),(1539,53332488618009),(1540,29139205824534),(1541,53329870921750),(1542,436884899660742676),(1543,572010484829167681),(1544,1139547609687924917),(1545,9445881516150320775343),(1546,1013430876733087897),(1547,103366241099924),(1548,9445881514501254799550),(1549,107764220493956),(1550,7933005268139210096788),(1551,140204712665279),(1552,2140029502325107499012),(1553,129756667912356),(1554,77379554490087314904318097),(1555,1153060607928934588),(1556,1139547610023633044),(1557,118761551667348),(1558,572025878461554743),(1559,136904298922177),(1560,136904298733721),(1561,1153027618216861745),(1562,4686022496006085025847),(1563,8302007727800557535380),(1564,8191327264457945718919),(1565,16980517028),(1566,328780366661992465),(1567,15839437001),(1568,4686035998007800373303),(1569,7969952814319322701874),(1570,8892199931175960256647),(1571,35737685082132),(1572,35737819324436),(1573,1139528917520589001),(1574,76472860125378542650794137),(1575,35738289143833),(1576,1139534415481462938),(1577,572025879736934462),(1578,9445818463005819019433),(1579,968373436022988947),(1580,9445602256685983105184),(1581,1139534415548391605),(1582,571992890830938160),(1583,1148541614803345562),(1584,1153061706366836926),(1585,972894631460675782),(1586,563017031214440493),(1587,571992890495352854),(1588,571992890495377430),(1589,4685864843627626668057),(1590,4169459613796873543697),(1591,4169459613797343305769),(1592,140754468872253),(1593,9445818463005886242992),(1594,1085485721992159433),(1595,9445818463005751771311),(1596,53330676531260),(1597,633902378027517763353822347440),(1599,990910129817165977),(1600,8892344072204908527752),(1601,117111478493331),(1602,7969898751338826875015),(1603,7969898763983680381063),(1604,1139543211977179324),(1605,140204713058524),(1606,33551455035462749084246022),(1607,7969930299079092674713),(1608,1139534415280120004),(1609,1148557009039925461),(1610,117110136406169),(1611,8302025743848535490655),(1612,99517144965267),(1613,7969898756287098986646),(1614,8301940149613870915734),(1615,423386197419933718),(1616,2089249138005804045390101610545156),(1617,72241804197143181134528713),(1618,1837528577726980174),(1619,38386715538020300621275180),(1620,727940178971584252433408524294),(1621,83569393803297),(1622,1842018980395655174),(1623,563003285440069692),(1624,110016271317448633482649637),(1625,123709689569481),(1626,1080990362527146057),(1627,423386197889835030),(1628,423386197889835033),(1629,792726454291046533),(1630,69827377766453),(1631,563017029805056045),(1632,7859218291844841676948),(1633,230282539526668469289428901894),(1634,1764713253186827332293595865694212),(1635,563000534513369133),(1636,391858251249369095),(1637,12027736547755672788998),(1638,121504558719036),(1639,7859195780443304616061),(1640,3006791),(1641,184665178586120209),(1642,9335065929424987136153),(1643,118211795820692),(1644,9664471073),(1645,9335115471758928789524),(1646,9334561465236040720401),(1647,4021858626415561875526),(1648,1153061708312854623),(1649,1153061705090981983),(1650,9445746381771072995481),(1651,1148524020670898357),(1652,4686036006804967399511),(1653,572025879535558743),(1654,68725986951200),(1655,563003285574426644),(1656,106115422920873),(1657,13745237663752),(1658,1010193228048634083570570797104),(1659,633902377326325248144136011856),(1660,96768365756549),(1661,423386197419933721),(1662,140754200305817),(1663,139104395993308),(1664,508960089911697440),(1665,140204713058492),(1666,896286151345365074),(1667,1139534415078301844),(1668,9445746396616225054880),(1669,572011034853392434),(1670,77380144799410671918325920),(1671,4685909891720273322016),(1672,114905475432480),(1673,4612122914324513988628),(1674,7969754636150751002757),(1675,139103322153161),(1676,77380144799411771630887057),(1677,1139534415213011092),(1678,139104932995292),(1679,1153060609002791125),(1680,4685936918815998361673),(1682,314474552489432276285918879799),(1683,423386199433338905),(1684,117110136447123),(1685,328785314464317460),(1686,3210062261837581459476),(1687,1139547611097366728),(1688,47833453633555),(1689,463918595274121235),(1690,33539064520742),(1691,4058752127208774099017),(1692,391843405828882440),(1693,10846928735012546469897),(1694,423386199231766547),(1695,255042852133805447216663412740),(1696,4649011904371877331020),(1698,47832447107091),(1699,563017029335531597),(1700,13503584176538181550119),(1701,3837314627233714348040),(1703,7969961813278951940243),(1704,8301994206003069091976),(1705,139652338819167),(1706,1080973868241920017),(1707,53332421533776),(1708,508963937866604583),(1709,572019281391935567),(1710,1139534415213011140),(1711,307043285955930541509908742220),(1712,999917878961823879),(1713,999917878961578119),(1714,69826371084375),(1715,572017629976780822),(1716,30830486416546749686530052),(1717,38386900045993434027507756),(1718,123709689569425),(1719,140754468700333),(1720,53332622811168),(1721,1008928926910300366),(1722,16710942774),(1723,30829305680793252013326340),(1724,963887429252202568),(1726,21762140573662811898560516),(1727,16711139382),(1728,17531416839961858464342022),(1729,55313890842610679671480414),(1730,4169459613798484222000),(1731,16711139430),(1732,391859900516663321),(1733,9445872508952139899081),(1734,14905261978522136944672),(1735,3837359664329499680836),(1736,68725987065921),(1737,4058752127205888016406),(1738,4058752127205888040982),(1739,572013781216305199),(1740,9445872508951267451056),(1741,77379554481079565961142425),(1742,18135842874295424141901830),(1743,4686022496006420889679),(1744,572004986935435337),(1745,13503521126143398363185),(1746,68725181481013),(1747,46733606690866),(1748,222854899623056136557652131844),(1749,1157564208629153856),(1750,65289816597521516652134553),(1751,990909029500002437),(1752,66498890031625530464845957),(1753,391847256133115929),(1754,9371909829592087273534),(1755,30830929165428868883472390),(1756,459421593857802316),(1757,972865490711109768),(1758,463904850171043881),(1759,53332018855968),(1760,53332018855953),(1761,53332488618001),(1762,29017540449518823783596048),(1763,309519165997544756920166334510),(1764,4058752127208035786803),(1765,3837386668332997222408),(1766,4685972946511357853718),(1767,8301994206003068993669),(1768,7969952794534355206277),(1769,222852783929080331064949776404),(1770,77379554481080115716956305),(1771,130857387212871),(1772,3837138962656239230993),(1773,391843405828792327),(1774,549493036447842323),(1775,1787996129121157170),(1776,423386199232012307),(1777,28715308994614063085436932),(1778,572008833883758630),(1779,391851654649405465),(1780,1328595429071634469),(1781,38387232159450402621153321),(1782,1842007985816510510),(1783,4685936917166730846270),(1784,31131795439656287464644612),(1785,38386973868998523199995908),(1786,436884902143983641),(1787,38387232159441056772317225),(1788,179771359150084),(1789,4575283472122610491436),(1790,68726725238869),(1791,1004372540053184550),(1792,463904850170945558),(1793,3837251556495415607321),(1794,25691666153874806527926278),(1795,90713736257586),(1796,69827377856572),(1797,4686036006804967137335),(1798,2109625644049131880372248789434372),(1799,4058752127208505663561),(1800,382843355748802585),(1801,7969714099905612619911),(1802,17114986961677228093904426061900455940),(1803,17531453733450004876681220),(1804,247715573369307155),(1805,68723436593188),(1806,34088820334630),(1807,2576143337577404545406726624821264),(1808,572024229798355023),(1809,3099395315889243996164),(1810,25993897608793307228454916),(1811,3837359658831538552840),(1812,69826370871355),(1813,4685981953163004616783),(1814,3837283095438514528281),(1815,3837206520499544596488),(1816,143617668984422448746939432964),(1817,508942496182009897),(1818,68726725271643),(1819,3468402264857574121497),(1820,15053106176229332729888),(1821,68726724976693),(1822,14610393325660497461292),(1823,27203708975711765798461486),(1824,508967238012370989),(1825,108307734503444),(1826,68725987065881),(1827,123615875099830626728206356),(1828,436895898468458528),(1829,30829748429675369062522886),(1830,43865984355344027380876936729304547332),(1831,4612235519711716900941),(1832,468426593351049284),(1833,1819524072808636460),(1834,38387564232378275183771710),(1835,563017029469773901),(1837,91813382119446),(1838,77380144857966263972266129),(1839,270245118056210477),(1840,292763115588943889),(1841,554003234286264358),(1842,4685981958661636603942),(1843,31435871762645741338026025),(1844,14647106637931078631428),(1845,468430991934283783),(1846,468430992672546863),(1847,4169432579004164341805),(1848,53332018733109),(1849,88253614212431009995194372),(1850,14647097629632178044934),(1851,391835709247488007),(1852,3837242549296160636935),(1853,807168341448865030987638505513),(1854,1769965786552189004),(1855,508963938873499696),(1860,30830597097011191943839748),(1861,15089828495700107870212),(1862,463918595878076423),(1864,140200618278976),(1865,25692699257109127823933444),(1866,572025878461669447),(1867,572025877991931983),(1868,3837206520499544596516),(1869,35735805788168),(1870,807167736690847856388574085126),(1872,9372085481522493653044),(1873,68725584339004),(1875,235236717867562655174820413444),(1876,139653479907382),(1877,468400752277233669),(1878,508942496181854229),(1879,727940178934492589958258294790),(1881,3837138962656105013265),(1882,184661330094096391),(1883,1012666387416795292665098059782),(1884,1157564200911634496),(1885,14462814842529937571886),(1887,138544304267284),(1888,3837283095438514364421),(1889,68726724984891),(1895,572024230267854903),(1897,9335119953376042066052),(1899,1157565308946088000),(1900,15053115173532311601228),(1901,141304359002176),(1902,88255421988844984502124548),(1903,2804224892711754342406),(1904,17531416866987303042596868),(1905,310765968152494085),(1906,391859898503315476),(1907,4685936904520669257750),(1908,123705863905296),(1909,35737684967444),(1910,222855504012169960378616438788),(1911,138546988695614),(1912,418863904819781652),(1915,69825297096763),(1916,756661917842055193),(1917,508966138500735047),(1918,76473450434699699231654041),(1919,8892344072204908544196),(1921,8892344063958369992857),(1922,9482765982246688776256),(1923,4169450606598088564777),(1924,1639378441399410732),(1925,1783494178157273166),(1926,1148541615004565708),(1927,1837538475210555468),(1929,756688307261988949),(1930,9335065917328211706009),(1931,2089014),(1932,15053115172981817532478),(1934,4021858607171692167176),(1935,314470925933311837236519018500),(1936,1139534415548391612),(1938,1906761930002791852081350944415765),(1939,807160482324201356930176049158),(1941,69825297080375),(1942,2576009637333004807194080471728132),(1943,35738289135648),(1944,1992356458997481521156),(1947,382836208453361669),(1949,563000536124137532),(1950,29140078370836),(1951,140752253321328)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613271,get4 s2613271 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613271 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6a356c01b0f41 0x3ac3d146c1819a 0x15ba365c6ad0d82 0x21d2371c1a10b5a) (w 0x17cc2b446cb8d96 0x81446782d50cc6 0x7c40fa81c904f6 0x1d6c07a800f00ea)) (q (w 0x2302377cc99034a 0x2d9c45646f985fa 0xcac46083588e27 0x19ac354830505fa) (w 0xc0c33587128d53 0x1ce606688748e27 0x230239dc0eb10e9 0x230239ecb8719e2))) (q (q (w 0x1cfe1ad83550652 0xbf455688c11591 0x3943c5488f8e7e 0x11b415948bd8fa2) (w 0x238e59a8ca88567 0xcfa474c2eb0c85 0x26fe23e88f186ba 0xa6a538c6ad08da)) (q (w 0x25fc14d4a8f8c12 0x25fe2ce863f0c12 0xa6c6ce82070681 0x2bf62bc81c29593) (w 0x2ca616d82e70dc9 0x2cde3ca80e50fad 0x2a9a547ca8f0c7d 0x127a553c4c10112)))) (q (q (q (w 0x13041914b3d8712 0x2d9e3ad86ac8647 0x1f6a5c3c61f1aa5 0x198a5eec79901ca) (w 0x44459e4c7d8b72 0x348e1f28aee967b 0x1e126a1c4f50d95 0x13fc6a0840d1316)) (q (w 0x350c36584cf0f4a 0x14c6a587a89317 0x3cfa6a5ca25027e 0x1ec42c182b70ed2) (w 0x1e9c334861b093e 0x5ac0c38ee90f6e 0x352c3d0476988da 0x11b4206849f0206))) (q (q (w 0x317c1f04d4b8036 0x15741fb82ff029a 0x1edc33486490c9a 0x1ebc3b48d4b01de) (w 0x3504202840d0826 0x14643d2850109fe 0x350c36584cf09c6 0xa140f947699316)) (q (w 0x350e16f83429317 0x352e04484c10289 0x1da63d1861f0ed1 0x81246fc11d11bd) (w 0x357a13dc27304f6 0x4347724d4d8b72 0x396631187fc9af7 0x326e4588c9b0fe9))))) (q (q (q (q (w 0x61c740c61f0fc5 0x1f8c35487f09d07 0x3a1e30f87bc9d0b 0x1842742c61f1d09) (w 0x30c4e04afd95fa 0x1204010815905e6 0xa2c07588c5053a 0x11b43b48f170416)) (q (w 0x1b2e3dc86cb0036 0x7c01f8e370d29 0x2e423e849b0a96 0x13d4236885910ea) (w 0x349c3c247698d96 0x1da636587691c6f 0x3342a5816b098d 0x189c249847910ea))) (q (q (w 0x131e42c81030a7a 0x131a747c0211d25 0x1b2c3b486ad09ea 0x180c1218940898f) (w 0x16bc22b8d8b0c96 0x1da664587b28b5f 0x3c5a1e9c3d306cd 0x1e8a6c5c6cb1c6e)) (q (w 0x283c3f84a7194e2 0xe044598154941f 0x352c3d484ff09da 0x13b40b048b388da) (w 0x13041e64e9f8f52 0x12041ae8e9f0112 0xdfc3d088b3019a 0x40c08781110936)))) (q (q (q (w 0x11b43d78f1710b2 0x1b2c2638d8b0036 0x5840aa48b394e2 0x556276846d0702) (w 0x3a4a263c4c70f5d 0xa7a538c02102c2 0x22ca747c4811d1e 0x3947024e9f946a)) (q (w 0x3ac624d8ea5807e 0x22ca75ec623107d 0x3a0c7424ec581d6 0x2702741c01b1d0e) (w 0xa742408021041e 0x82c42c810f118a 0x3b1474f8e830516 0x22cc365801b08da))) (q (q (w 0xa8a263cd8b098e 0xba4276828f14e2 0x120423f803f1b4e 0x32744094a7188da) (w 0x362e75e87f0993b 0x1b2c42c8a710935 0x22cc263846d1d8a 0x2a8455644c78f72)) (q (w 0x95c1a346cb8e7e 0x9a44e348b3862a 0x3a0e11981c294e3 0x1842742cd4515e6) (w 0xf62586c4eb161a 0x2bec6b88bef080e 0x148409480e30a9a 0x2a8c0668c1695f7)))))) (q (q (q (q (q (w 0x1e8c51984c70d5a 0x2a8c55287b69547 0x2a8e3d187a70d5a 0xaf432b831d15f9) (w 0x15d43954afd8576 0x18ac32d82cb0c22 0x33c446081f48597 0x44350472b834a)) (q (w 0x3a1e11b81c28023 0x11f274fc4c1190d 0x1c541b2839302aa 0x1b4c36c86f50d26) (w 0x15ec11b80410386 0x11b424f8d67057e 0x120400a83b882ab 0xd8c6d44ebd86c6))) (q (q (w 0x120421b8ec09b53 0x1d641b283930b92 0x1b6c37a86930e2a 0x8dc0e186d30db2) (w 0x3794318840f0af6 0xc5c45c810f0cc2 0x11b424d803f0036 0x55245cc4c710b2)) (q (w 0x2bcc29385250036 0x4ca0aac4c7062e 0xf643c2816f1c8e 0x149c292887507d6) (w 0x131c23680cd0902 0x1972723caa316ce 0x9040f54ec18b86 0x1d446f81cd1282)))) (q (q (q (w 0x1edc00781a5119e 0x702762c0f501de 0x18142c1886b0632 0x1fb41c38ca90b76) (w 0x1d412d87ef03a2 0x1fc400781a5006a 0x3d4077801b1d8a 0x11b4066848106ba)) (q (w 0x2a7417685a69953 0x188c13487b1068a 0x5ac77487b3061e 0x3c643832311be) (w 0x9a63d787a9116a 0x1d245198ca90f4a 0xd741f587190db2 0x3bc07a88750902))) (q (q (w 0x2a8c2368b67019a 0x131c29385250a42 0x26fa1a2ce470d5a 0x246088846d0122) (w 0x11b404888f10901 0xd1455181550d5a 0x2c32048c4c70a4e 0x1b4a0aac46d0c56)) (q (w 0x36845198ca91cfa 0x334240887507d6 0x2a8c5b384c708da 0xe3437943458d5a) (w 0x188c13487470f62 0x131c28084ed0f4a 0xfac1ae846d0936 0x3d443a8481181e))))) (q (q (q (q (w 0xd145b380cd01de 0x2a8c23680910d5a 0x188c3cb4269898e 0x293423e43458f16) (w 0x126c42c803f0902 0x237e263846d1b42 0x2fbc77087211a15 0x237c083836302c2)) (q (w 0xfc5a58387068a 0x24442c846d0936 0x237e13484c71546 0xfbe066826907dd) (w 0x2daa478c46d0902 0x29ca4dfc0b908f6 0x36dc2ba8611017e 0x103c4df887509d6))) (q (q (w 0x215c5308e570632 0x126c01f8b4b0c56 0x131c551885908da 0x29364728940937f) (w 0x29ce00c8e9b0f09 0x1a9c1768e4d1d35 0xfc34984d30d2a 0x29ca269c46d0936)) (q (w 0x21d41f584d304d2 0x24442c88df07de 0x23c400d84c71546 0x1e640d2825a89a7) (w 0x41c3ce83451e3e 0x126c35684d30006 0xd74134885908da 0xfac04888df137e)))) (q (q (q (w 0x23c426383ef10ea 0x1e8c55180911172 0x9a654988a68123 0x11b41a2c0eb0901) (w 0x84c14d43ef8122 0x19742f1834089a7 0xbac31e8a231ca6 0x368c1a046958c56)) (q (w 0x17b422446ad8cba 0xdc0b986590776 0x84424f81650682 0x5840a58213040e) (w 0xa3c146819b1b52 0x11b41748da70546 0x11ec29080910036 0x1bdc35f86f50e4e))) (q (q (w 0x14941f583d90d9e 0x52e1b184c70a4e 0x84634286791005 0x9a2224c2e91ba5) (w 0x225c33e86cb0206 0x1484236814b0f4e 0x52e26385010f6e 0x1e9a134cb1b0681)) (q (w 0x52c45a8c4d0892 0x11ec1f585010f6e 0x148428c809109c6 0xfbc26385270a4a) (w 0x14843d780910e76 0xa3c0aa414b898e 0x52c3d2415582c2 0x84c010819a8297))))))) (q (q (q (q (q (q (w 0x586175863d0546 0x1e12224c5c30bd9 0x3bc44f246bf833a 0x3b945f780190042) (w 0xfac1ec847b0122 0x1e1426385270a4a 0x1cee0a583ef87de 0x52c39d846d0d7d)) (q (w 0x52e00d87a10122 0x36407686971e15 0xc7a35fc48108fa 0x1b2437d82cb02c2) (w 0x13ac78586f50e32 0x8ec3158e5708f6 0xfc530840f0d7e 0x24e20b0c46d0936))) (q (q (w 0x32fc77b80d901da 0x8ec0b0891908fe 0x216424d8a61007e 0x6c236862b10ae) (w 0x5860a58091098e 0x326a165c1870d95 0x1cee29e8c9d0d96 0x11b442c8eb10901)) (q (w 0x330a45cc14b0122 0xfc09388df85d2 0xb2a478c46d0936 0xe1c6c587a70cfa) (w 0x19f464d42cb8206 0x1cee29e8c9d0e76 0x1fd445880890799 0x23c4165873b030e)))) (q (q (q (w 0x2164081849b06fe 0x5840a5809108da 0xb2e29e88b906ba 0xfac2768eed11bd) (w 0x11b424d8363007e 0x1cee048814b10b2 0x4e401083390545 0x11b40838edf1d26)) (q (w 0x272c01f83eb08f6 0x1cec01f8da711be 0x11b424d8091098e 0x94a458c14b10b2) (w 0x19f427686cb17e2 0x36841c38d8b1cb2 0x40c29e83eb06c6 0x1dca478c46d0936))) (q (q (w 0x14c043813902da 0x1e343ff87f50996 0xd74313849308f2 0x26fe236849b06fe) (w 0x1e3c33e82831b31 0x132a539c79d0f32 0x1ecc0b5813900a6 0x1edc33e86cb0f52)) (q (w 0x124c23c89bf14e6 0xdfc081835d0c4e 0x277a265c46d0936 0x83431986cb8dba) (w 0x17bc32d8661163a 0x36dc203840f1df6 0x23c427684cb1b06 0x40c24d803f1162))))) (q (q (q (q (w 0x52c263846d10b2 0x22e41f5847b02c2 0x21b43cc41618596 0x66c14f42cb8f3a) (w 0x22c603a800e8997 0x1eba45ccaad1199 0x5863d2816109ea 0x103c2f78c330cc1)) (q (w 0x3c9442c48cd880e 0x11b423f819d0296 0x17720b0c09102c2 0x3814240419d889a) (w 0x3be4048873b11e3 0x2164236849b007e 0x55239dc14b02c2 0x18ac72b86bf09d6))) (q (q (w 0x2f420aac46d1b42 0x19f45378aa1155a 0x61c0aa87cd1596 0x244263873b0f7e) (w 0xfc08187bd1e26 0x58442c846d0936 0x556271814b0036 0x3be404888df11e1)) (q (w 0x2164236849b007e 0x36da35fc1610296 0x3bf43e48d83119a 0x2abc27687cd0cfa) (w 0x50c066848107d6 0x130435f87bf030e 0x131c27181550f82 0x40c3de8f130122)))) (q (q (q (w 0x2164236849b007e 0x5560a5801b02c2 0x2440aa8e0508fd 0x11b424d803f1df2) (w 0x52e0a5816110b2 0x11b40a589590f89 0x52e00d81610122 0x2bf415d86db149d)) (q (w 0xa2c2368499070e 0x5861f383b482ab 0x43c3508da907b2 0x6c0aa849f1d7a) (w 0x2440a5846d0416 0x55626385270a4a 0x1c5430885790725 0xaf415d86d90cae))) (q (q (w 0x195e293849915fa 0x24da35fc28b1b4d 0x120414f83eb0042 0x195c24f810f01d6) (w 0x6c292852702aa 0x131c236820b0516 0x198200dc14b0122 0x3c620aac9491d0e)) (q (w 0x1a8434b86e1063a 0xa7c77b8021041e 0xd1423d83eb1986 0x6c4a88859021e) (w 0x11b4105828b024e 0x6e0a58091098e 0x52c00d83ef1c6d 0x6e048846d12ae)))))) (q (q (q (q (q (w 0x1e6a048c75b0f45 0x37c3c2414b81be 0xfbe06f879e868b 0x11b442c8afb0935) (w 0x195e00d87b4898f 0x120239dc4f31429 0x186432b47cd9b52 0x2408e80fe919b)) (q (w 0xe941e540ff818a 0x23c60d089c491bf 0x21624a8c0871315 0x5fc4d149578a42) (w 0x17662ec85fe9317 0x29724dfc3e90769 0x230478a49c58b76 0x236c55349df99e2))) (q (q (w 0x250446748db8112 0x293e0f881f5047e 0x4ca52ec1a50112 0x13cc6924a6f82de) (w 0x2a8603e88b094e7 0x28ca551c4f308fd 0x18a2553c75b019a 0x20da351c4c30d46)) (q (w 0x1d6c06686a313a2 0x11b45538c991542 0x1a5c5b946a38cae 0x293e0d28a4e954f) (w 0x1a8c550cc991542 0x2b2e33986288d47 0x15ac2b4802f133d 0x6944cfc2a9005f)))) (q (q (q (w 0x74257ec47915f7 0x376c09b41d180f2 0x15a41b68a1c961b 0xa945b5c56b16cf) (w 0x215a5e8c1a51586 0x167c6e34c338a42 0x18fc64ec62d1937 0x330e309879e9953)) (q (w 0x1e2c3ce87951882 0x291c41b4d0b97a2 0x1fc2692c0cd08da 0x3494066846d1546) (w 0x30326d0cbd10eb6 0x34946d08da7821a 0x1d6c0668bd11a16 0x1e7455187949a17))) (q (q (w 0x34963ad80cd17a2 0x21c3bd816d0261 0x1fec086872b00a6 0x1ce2098c0cd0fd6) (w 0x2f443ad813109ea 0x1ce608689568263 0x11b468581311a49 0x195c57e86a3119a)) (q (w 0x342e33a8ab48263 0x1e54692c5211299 0x1dac181878d02e6 0x36860d2879f054a) (w 0x3341818a6f0ff5 0x1fac086875b054a 0x303c3f94dc7834a 0x4344ab87b89ba7))))) (q (q (q (q (w 0x2d044024dd39ba6 0x13d40b8854b0a42 0x342c6d08dc71ba6 0x4c45278613010e) (w 0x195c4668afd034a 0x342c5e841318d46 0x4c609887a28d47 0x35da57ec2370cb9)) (q (w 0x102c2f64bd19ab2 0x130c5344dd38be2 0x175c1398a749c0b 0x16ac1b6856e84e7) (w 0x7cc12286628b57 0xbfc4a0827b0bae 0xbc60b427b982e 0x38de2628628982f))) (q (q (w 0x159a723c39b07c1 0x9a21e1c6030786 0x269c5da42698632 0x95c2244e4d85d6) (w 0x3a1e02b81349cfb 0xf341e8841b0749 0x16162dc85849d63 0x3af60d383750add)) (q (w 0x4c247cc02111f1 0x75251ac7b7146a 0x7d40f88ec5847e 0x3b261c389d49d8f) (w 0x28ea3e6c10f0f99 0x234a765c5bb070e 0x2b72766c4fd09d6 0x8cc58a4add85b2)))) (q (q (q (w 0x3b564eb87b69da3 0x158274ece9d0a8d 0x12fc5ff4ee188b6 0x14c1bf83ca97ff) (w 0x3bb671b87849dcb 0x1ea2264c4c90c51 0x184c3dc4eed9dda 0x1fac55a87e49de3)) (q (w 0xc3c0b583549de7 0x34fe1c78d3e9deb 0x161277cc1bf1271 0x18c4524458586fe) (w 0xc5c0aa4efb8a4a 0x66a0aac6930da6 0x3bf614e829f05ce 0x3c0618883151271))) (q (q (w 0xf820b3c31102cd 0x3c462288f0b88b6 0xa8a789c5b30c91 0x19d43d74f19802e) (w 0x3c7e32b8a351e37 0x3c7a0aac36302a9 0x195c33b87a7181e 0x28d433287b9146a)) (q (w 0x3b8c74946658cae 0x20c251ac46d0902 0x3b8e30a86290986 0x1f3278fc0eb0261) (w 0x149c2928c690222 0x1f3678f813108da 0x1e12466c8cd0f49 0x1f344278ee39dc6)))))))) (q (q (q (q (q (q (q (w 0x2334332865708da 0x1f36466813118d6 0x23bc088810f02a9 0x1f342908d2112ae) (w 0x4c478f81d708da 0x43c7474155919a 0x3c7c2368c690222 0x55446681310516)) (q (w 0x1f3630c87a482ab 0x195c30981550f71 0x1ec47648ef082ab 0x38dc3d448cd8c2a) (w 0x19944668eec9e3f 0x3c8e61887ae919b 0x1e147918cfd0ff5 0x21a2466c665119a))) (q (q (w 0x39469388750a82 0x3bd46d94f258f9a 0x193277ac86905b2 0x21842718f2985b2) (w 0x199446680e510ea 0x70a098c7cd0262 0x65c79641c39bd2 0x21d60888e8c8ccb)) (q (w 0x1ec2466c8870c51 0x40c6c14de98c2a 0x34843d74d83893a 0x18a426187b90f62) (w 0x1e8a690c61508da 0x34843c24e8d8606 0x27764ee86131dda 0x1e924c3c17b130d)))) (q (q (q (w 0x5ec6694d218e72 0x348669089dc9ddb 0x4d2796c1b9193d 0xa2c15e899d03b6) (w 0x3cce3d280e5021a 0x1f5279ac5bb0f65 0x348279cc7d11a5a 0xc144c64d218c32)) (q (w 0x16a453f85670ad2 0x277430c8f329e7f 0x2ad2799c1310f42 0x37c79c4f418cee) (w 0x1ecc44687a89e73 0x1ec479c830314fe 0x185433b87af1e82 0x18644ee87a50c32))) (q (q (w 0x4c43d08f331a42 0x277679e874c8263 0x4c63d381311de1 0x1f92690c5b10655) (w 0x2672799c7eb097e 0xf0a0eec96d03ba 0xf0e33b85a90506 0x34bc78f85890f65)) (q (w 0x37a43148785098a 0x131633b813108f2 0x1f5c3ed8ac30fa9 0x77479f87ee92db) (w 0x7760eb8677052e 0x25b64b681711b11 0x349c25f85211065 0xc0c53f880f108e))))) (q (q (q (q (w 0x19dc314861312da 0x25b419387d092db 0x18642c5859103ba 0xa720eecde90cee) (w 0xc9e072828b1dea 0x19dc31483c31a5d 0x16247928f328787 0xc9c3de83c30fde)) (q (w 0x18a46f4861908f2 0x4c426281dd0cee 0xf0e55287a2864f 0x13140ee83270f42) (w 0x1802098c7a70262 0x4c432b41dd8ba2 0xdf41828650864f 0x159c2b48031131a))) (q (q (w 0x4c43da44c58b52 0x159c769856a8263 0x25b66dd8a988ba3 0x26361ba81ab0ad5) (w 0x6ac328c65106f9 0x3a7465687169533 0x19326c4c46d08fe 0xfc6c48ed389c6)) (q (w 0x11b4290894710b2 0x3bd62e988f69b13 0x9fc77a4f1f955a 0xbf4792caad1deb) (w 0x2ae43e04f3394fe 0x1ecc2ca87a09e73 0xc9c0988f331e7f 0x28b61ae8a2c9e83)))) (q (q (q (w 0x22d4451896d1449 0x11e439f80890f5e 0x1ea412982970926 0x1cfe3c28f411b12) (w 0x1ea2451c8c103e5 0xbf44cc88a30112 0x1e147a0873f060a 0x2a5c4ac88308e7f)) (q (w 0x16a453f82fd04fe 0x22d63e385951076 0x211a39fc73f0f61 0x1ee24b6c7cf0b2a) (w 0x186c40a4a258c36 0x362651287b0952f 0x16543cc473f8e7e 0x16543dd4f418f0e))) (q (q (w 0x29fc79f4f438fb6 0x3d0a7a2c131064e 0x3d1417e83031e4a 0x3c9639f8131064e) (w 0x7b27a1c1a51875 0x69447888c11332 0x1cfc3d18f4599e2 0x29fc41d4f259e4a)) (q (w 0x29743e34f478b2a 0x20343ec83031e8e 0x4c41938f250f2e 0xc0c54c473f8e7e) (w 0x16a426285690ace 0x19442b34a998f92 0x194661d85a9034e 0x164c54c87b308f2)))))) (q (q (q (q (q (w 0x3c9623c83a70b32 0x1ecc78fc2831e3d 0x164c54c8f250f62 0x11e439f83a70b32) (w 0x20ca39fc131064e 0xfc7444f2592b2 0x21642a380b901d2 0x1484236847f128e)) (q (w 0x19f44198e8989ea 0x3d1e33d866b12da 0x3d1a7a4ce890f89 0x25b433e8f490b2a) (w 0x20ea7a3c67b0cd6 0xc9a7a4c7c70b2a 0x3d1e39f81311e8e 0x3d2e1ba81a70ad5))) (q (q (w 0x3a3c14e81590185 0xa2c23680eb08fe 0x30e236828b1992 0x30c50c86230fd5) (w 0x1ee2061c7a30cfa 0x3d1406141598cd6 0x30e3d88f470e7e 0x164c7a3c67b0f65)) (q (w 0xc9c098873f0186 0xc9e53f87988187 0x3d1c39fca7f0f65 0x4c400d85871e9b) (w 0x91c2fd4f4f8186 0x3d462d488a39146 0x3d4e3e08d990f89 0x3d4c3d480891ea1)))) (q (q (q (w 0x2ab43d9827f1432 0x163c7a7878505fa 0x30c098801b0b0e 0x2ab446088a29ea3) (w 0x1eec3ed88810112 0x18e47a887d50f12 0x163c7a7830305fa 0x30c098801b0b0e)) (q (w 0x19f479287da9147 0x6c2c388a30cf6 0x11b47a783030262 0x163400d48a38186) (w 0x30e06188a30262 0x196a451c6051491 0x251c1b284e5191a 0x3a3c749847f0c12))) (q (q (w 0x1cfa1b2c46d11de 0x131455c44e58b2a 0x139400d44c583ae 0x1f6477a87da89cb) (w 0x22d477a87b28e7f 0x6c55682fd08da 0xc0c55684c50e7e 0x16542c784e505fa)) (q (w 0x131600d847903ae 0x11fa272c16b0265 0x41c51a473f89fe 0x223c0b581330216) (w 0x28d631187bc916b 0x186c4294c8d9e92 0x3d144204ef58fe6 0x1e8445a87a49e4b))))) (q (q (q (q (w 0x4c426280df1af6 0x3946bd44c58186 0x3d3e06187a3116b 0x3c9642385871e49) (w 0x2c2e2368b0b10d9 0xc2e0e3830b03d9 0x35ec6938521166d 0x188c3ec4b37824e)) (q (w 0x22f47a9c5871ea3 0x22f609380e517ba 0x196c2b983651285 0x42c0838e8f0c12) (w 0x6c23688590936 0x20cc2c3872486cb 0x6c1b285210fd6 0x1f447a987da86cb))) (q (q (w 0x2cdc00d88bd06ca 0x19f433d81310186 0x16543d94365898a 0xeb46bd47258036) (w 0xeb60938d270a42 0x233c3e485871919 0x30c1b28725075a 0x19f433d81310036)) (q (w 0x35ec75443ad898a 0x3c9442087e101ca 0x18e45a7896d0b0e 0x19ec098801b0186) (w 0xeb2262c4c50cd6 0xd9626283650606 0x27721d6c4e310d9 0x174c55644c58456)))) (q (q (q (w 0xa0c392c6510bf6 0x18e43ed87d91102 0x1fb42d48724917b 0x188c3f747258506) (w 0x6c2c98b0b196a 0x2a6445e80e5116a 0x6c2cc85930b1a 0xe9c06184790262)) (q (w 0x188c5a148b586ca 0x6c2c98cb5166e 0x22d433d867d0262 0x22d61b280c30c72) (w 0x2a64585c1a5182d 0x166418183a708f2 0x1f2259bc01b0b26 0x164c59b867b1616))) (q (q (w 0xc0c098801b0b32 0xd941d38479116a 0x3bd430f8846916b 0x2d3c54c8f4f0ca2) (w 0x164c2cc8639116a 0x4c400d8365074e 0x1c943f7465188f2 0x2ab446088610616)) (q (w 0x39432882d905fa 0x2a642c680c3117a 0x166431c88b5169e 0x6c1b283a70b26) (w 0x2c2a061c4790262 0x2d3c54c80c30606 0x4c400d85990b26 0x11e41b283a7116a))))))) (q (q (q (q (q (q (w 0x88453f40c38c72 0x4c62d485691436 0x772061c0c30f4d 0x29743c641dd889a) (w 0x8fc2fd42218f7e 0x19cc098423f848e 0x286c10d85688263 0xc2e0d785848437)) (q (w 0x20e21b2c67314fd 0xb6414e46518c26 0x22d6769847e8e4b 0xa6a45ec42f15dd) (w 0xfa45774a998cca 0x2f7602a8136966f 0x36f2263c521098d 0x1a474d4c17861e))) (q (q (w 0x3a3e16a8308991b 0x258a74dc6590bdd 0x165c6c24ef580b2 0x3d3e12b8b289e4b) (w 0x7927a9c1930535 0x64c3724f5580b2 0xae01583fe9eaf 0x3012114c4030451)) (q (w 0x12a452c43ff894a 0x296633f8bfe8807 0x2a725ffc6791b31 0x163c6e54a9d8b0e) (w 0x9ce3368272980b 0x3a124d6c1bd1359 0x10247154005800a 0x19d425a86289b33)))) (q (q (q (w 0x38ae01d8ede9b97 0x21a26d2c2f71b49 0x3a163d280c302de 0x233276fc2430409) (w 0x3a140618673181e 0xd02466cef10c32 0x1e6413288b505b2 0x30c18b846d1c6e)) (q (w 0x18643d28e85119a 0x303c3d748b59de2 0x3bc406188b50cea 0x233623c8d2e916b) (w 0x22d63d088b50f51 0x1f32466c3a71199 0x18449b4d2d9a5a 0x120a742c437126f))) (q (q (w 0x2cdc2f74f5982be 0x20cc499883a966f 0x3d7649987b09eb7 0x22344184f5f8186) (w 0x233430a8f5b1ebe 0x1e5a7adc0c30f9a 0x1eca7b0c799111a 0x33f47b04f6384ca)) (q (w 0x3d6c33a88cd0c2a 0x22d43d08d2d0f9a 0x303c06148b59de2 0x186477948cd8f5e) (w 0x3bc4466853d0cea 0x34b663587a2919b 0x3c6c3144ef38186 0x23347798a19110e))))) (q (q (q (q (w 0x1d9c3304a199de2 0x230c30a8acb0a42 0x3bcc50c8789110a 0x18e477888cd062e) (w 0x369c46647678186 0x184c40a8d0b1072 0x29743cf48858186 0x1d9c3098815110a)) (q (w 0x342c6e34885916a 0x2bec0868957055e 0x2246d048c388f2 0x14f43098a4f010e) (w 0x255c550878e92af 0x202c52e879492af 0x255c44386290cea 0x1d9c46688851186))) (q (q (w 0x19409c4767916a 0x162469787ee910b 0x11e40aa86191aea 0x30c69683a70186) (w 0x23364e4856a9187 0xd8c34886c51df9 0x2164088810f0902 0x14840eb846d0516)) (q (w 0x64414f49578f46 0x255c3eb828b119a 0x3bc406187cd08da 0x3b8a3ebc8b50ece) (w 0xd92466c6750a7a 0x1e243cc828b0e4a 0x33f40aa88cd0b12 0x230c3e687d70cea)))) (q (q (q (w 0x30c45a87671de2 0x22d43b383a715f6 0x35a20aac7b508f2 0x17b21b2c5c10b76) (w 0x33442e44725842a 0xed474283b88ecf 0xd7478147d78b2e 0x230e0bb854a916b)) (q (w 0x51a466c197053d 0x5dc5df49039206 0x27260dc82bc92af 0x3d7a50cc34502a9) (w 0x1ee43d087a50c2a 0x184c3da86190f5e 0x13743314a5d8f6a 0x16bc2fd85150482))) (q (q (w 0x25042eb886d0b52 0x1e3a28ac66714fe 0x3ab440745af81be 0x28f2668c3170f82) (w 0x3ba43d887b3153e 0x28f60818143030a 0x28f45498ead1075 0x1e8418b80cd08da)) (q (w 0x18543e687b919a2 0x28642618e371a5e 0x297433a815508f2 0x1f5250cc6130186) (w 0x3ac3f04a3d81d6 0x286650c87b494bb 0x2052668c0eb02a9 0x33443d14d0b8c26)))))) (q (q (q (q (q (w 0x3344360815499a3 0x37c3cb41559432 0x28664a082a68d83 0x33463e2858f1061) (w 0x34b63c3858f0f2d 0x35d62c3858f0f91 0x36863e7858f1081 0x2f9655c8be51e71)) (q (w 0x19824d3c339134d 0x14844a38de50616 0xd7452e88ee9b4f 0x17e252ec5a90ace) (w 0x29fc22f89410bae 0x371e2d486670a2a 0x3ac1748a2d11dd 0x3a1679f801a945b))) (q (q (w 0x2972756c3171b4d 0x199c2d4821b0b9e 0xeb423e421b94ba 0xeb62d4856706ba) (w 0x14542e7c5991015 0x86c35588390f8a 0x11b423c856706ba 0x86e2d481550036)) (q (w 0x138c23e835d0d79 0x11b410d8da11916 0x3a2210dc1550036 0xc5c5ef45158ae2) (w 0x11f41d385150fd6 0x86c2b3835d11de 0x11b406185a90c46 0x14542cc87bc8d57)))) (q (q (q (w 0x6c06186231d5a 0x1f1228ac46d02aa 0x6c35585150b9e 0x334228ac21b02aa) (w 0x86c00d8515181e 0xeb210dc1550186 0x3a14236821b0cf2 0xe7c007415582aa)) (q (w 0xeb67038c3a8437 0xd2412789790c05 0x15ce2b9849a8a2b 0x173e3ed85870fb1) (w 0x1aae0fc82db1b39 0x30e3d18a2d0185 0xcfa4bcc5870f65 0x28b60aa80c31c86))) (q (q (w 0x29763cc8089101d 0x55455083451459 0x161c40640c38186 0xa3c14f4155901e) (w 0x303e7298346945b 0x4ca703c1070265 0x134424d4e898216 0x134638a87191996)) (q (w 0x1242665c6150f69 0x15c44544ead805a 0x3b8e3508ae09153 0xec45f88473128d) (w 0x2ab2779c05f0856 0x1532262c2d9098a 0x11cc5704efd9a1e 0x20e274ec5471d3a))))) (q (q (q (q (w 0xd1a78dc6790cce 0x3ce672983431e9e 0x17c27a7c1971d5d 0x1db27adc213040e) (w 0x3d7e09c87a100c6 0x131633e84c50c99 0x2fc27b0c2410409 0x93c0f74f658856)) (q (w 0x394a0f7c3490272 0x69c4fa4f6784c2 0xb7417686e4834f 0xd0c7b3834893eb) (w 0x11cc31884da9ecf 0xbcc3724f698a4a 0x7dc5944f6b85c2 0xa7279ccf391ece))) (q (q (w 0x375c6f34f6d851a 0x396c0868d670b72 0x11d46bb4d67821a 0x83c1628e4a9baf) (w 0x34e44d482331bb6 0xa2c4628db3057a 0xc2c26c4e5b821a 0x3dbe4b48c9f0617)) (q (w 0xa2c4628b5f1cb5 0x15c469c87a3021a 0xc746eb4b5f9152 0x43465c8c9f093a) (w 0xa8c10383489baf 0x4347b74f7185ce 0x2d7c3c24f6f8a42 0x3dce52f83e096bf)))) (q (q (q (w 0x369a7bacd590479 0x12826d3c52110ba 0x44415e8f778082 0x3dee2c985ea9ef3) (w 0x1e825afc0dd16bd 0x5f41a14a9f953e 0x3dfe1f283b89efb 0x2e8a5eec10b17b9)) (q (w 0x11cc5934ba38216 0x261c24e84d9081e 0x1e8a7c0c5210942 0xc5c6d34b5f96be) (w 0x327c7bb8dd69f07 0xbb46074dd7821a 0x28ba607cf6704ca 0x376c6bb4a2f8476))) (q (q (w 0x3dde6d987a49aef 0x12727c2c2d70611 0x3e262928f8788e6 0x17c42f785a31c79) (w 0x1b4638e86d1086e 0x378271ecb5f0f09 0x2be459f4de188ea 0x251a59fcd710a9a)) (q (w 0x217433081af0b0a 0x161618b85211242 0x3e2e18e81b11291 0x15842ce84291e0d) (w 0xd746484f8d8c92 0x61454f89c69923 0x31343d34a9f82d6 0x272c66d4f8f8a32))))))))) (q (q (q (q (q (q (q (q (w 0x33462487a499b7 0x1ecc5388ee89893 0x31245554a7182d6 0x312671e84b70c46) (w 0x3782057c099015d 0x19942f78af30cb2 0x1fd417082670882 0x3c843ff87730f7e)) (q (w 0x2f9446289a905b2 0x1ef426287e29f23 0xb6475c864c898b 0x1dc26289a91f22) (w 0xd40a3807100ea 0x143c311800f114a 0x3c40668c49096e 0x13163da8e3d01ee))) (q (q (w 0x131445284b70285 0x13163d18e3d1892 0xa7416c8f210f4d 0x143c0668f8f10e2) (w 0x31245558103096e 0x1e8c2628e3d096e 0x2b6411986e6898b 0x43c6a28af31bc2)) (q (w 0x83c145866508ea 0x2c223dec8c51352 0xa2c3de8ad98222 0x125c34e86548f7b) (w 0x3bdc15d8af3036e 0x1ef418d8d3516ca 0x1ef614588c5032e 0x3c2a262c4c50f5d)))) (q (q (q (w 0x143c2b08d091a3e 0x2efa584c679096e 0x1e9445287b905d2 0x1314584816b0c46) (w 0x39c34e44c59c7a 0x13143d748a581aa 0x3daa262c6150f46 0x3e0c3f748a5914a)) (q (w 0xd6c1228aac9613 0x31841e84c4986b2 0x11aa785cc1f06e2 0xdc478583d107e6) (w 0x3e4628584889e17 0x21a27c9c2f31629 0x10742ff4f9581ba 0xabc4b38c0a9f2f))) (q (q (w 0x27227cdc7851f33 0x34841a949c98516 0xa2c1d64d21963e 0xeb61418d2105b2) (w 0x1ea42eb8ce114a9 0x33453f890d155a 0x36f41878c711352 0xeb43d0858f0372)) (q (w 0x3344d443ad8f62 0xeb61d687a698e3 0x142c3238c7b0a6d 0x14de2eb8c8b0cc6) (w 0x186c1d6c3ad1e2d 0x31ee04489048c8f 0x2772670c60b0935 0x37409980dd0216))))) (q (q (q (q (w 0x3e6e7cd8f169f3b 0x2ab4195827f0a6d 0x14f4249830505fa 0x1db421f87a88a6f) (w 0x198c28c85491f3f 0x348414385f319b2 0x2c7c27185b10656 0x1ecc25d85371112)) (q (w 0x5c47ce45b19f36 0x17ce16c8aad0456 0xa9229bc53714fd 0x8041994889833e) (w 0x3e455e4b1f83fe 0x347424285669a43 0x37460644858b52 0x3e6e25e86289a3b))) (q (q (w 0x277606e8e7713b9 0x3e2c4628ad91149 0x9fc2ec4fa18516 0xa9a2ecc2fd155a) (w 0x27b44364fa381f2 0xa0c63b8aac9f4b 0x30661988c1898ef 0x21b261ec16d1879)) (q (w 0x12ec5814fa78a1e 0x3ea66718a3a9607 0x143c25b8f0d1899 0x1e92786cc930b66) (w 0x22ec16c878510fa 0x27ea7d5c61f0a1e 0x186c3ec87610372 0x3eac3c287bb0dfe)))) (q (q (q (w 0x226c7868bf70ca6 0x30547c247bb8a1e 0x317e28788bb18be 0x3e160dc838713f5) (w 0x2be0078071015d 0x2ab43f0822b13b9 0x143c3268c5b05b2 0x12dc0c38d0893bb)) (q (w 0x2ab42ed8c189f57 0x3a3a60cc50f1176 0x12dc2ab8c61182a 0x27743cf4e8f8a6a) (w 0x16e451d49dd8f9e 0xcac3ec87610cc6 0x35bc086887d0c36 0x16e46e447619136))) (q (q (w 0x3743f68663053a 0x1bfc3f2861b0656 0x226c6b786530ec2 0x32d40aa47618c3e) (w 0x1e143b0861b02ab 0x3c344ad852f17ee 0x143c64988bb05b2 0x28ec1878c7c8ec3)) (q (w 0x155a4adc10d1bce 0xf8263ec4b30896 0x3f26e4cc5f1d1e 0x11542ab4f0d818a) (w 0xe1c4184fad8966 0x256c28c84a09f5f 0x9dc556495b821a 0x3ece18d86e49f63)))))) (q (q (q (q (q (w 0x21727dac30f19c5 0x2954431884f056e 0x10d421583d89f6f 0x5440ae8f690a8e) (w 0x743508697167e 0x3de46f089a90536 0x5c43cb4fb98516 0x36364fa8d8c9f77)) (q (w 0x10d47dec4f90a9d 0x3f0612883469f7f 0x2fba6c6cd8d062a 0xc4c7974fc381b6) (w 0x2c9c02d86a09e5f 0x4e47038e8907b2 0x15346b88af901ba 0x14dc3d34e898a42))) (q (q (w 0x3f1e0b887849f8b 0xe4a7e1cfc31dd9 0x15ec11b840f0ece 0x19844e582b9128e) (w 0x23fc18b811110ba 0xbb438d47678a42 0x343c38dcb2711a6 0x2d2c2a68d7115f2)) (q (w 0xc647e048ff8a42 0x3f262ef85b09f83 0x2a627e2cfc50f71 0xa2c56c8de10636) (w 0x2b645a486649533 0xa2c6f08a990536 0x29fc2ec89ec9533 0x89401145d98b52)))) (q (q (q (w 0x17643d34b498162 0x21b427185470852 0x1ee22eccfc50a42 0x10a42ff83e10baa) (w 0xb641a4854f049e 0x144c28585a902ee 0x16a4325886d09c6 0x175429088c28bab)) (q (w 0x1ebc2ec886d09c6 0x4cc06d8b448bab 0x8a2ecc10d16b6 0x198a461c27d0136) (w 0xc14556832b0bb6 0xbf44618aac8bb7 0x5c443448c3860a 0x16ec0b887989f8b))) (q (q (w 0x1daa7e5ce3d1f76 0x359438c4fcd82ea 0x3f3e1a48f670bca 0x1c627e8c23b0bd9) (w 0x303e6b88c0f15f2 0x1a827e9c5d50f65 0xa2c4d48ad901ce 0x12ec3c54fd59bc2)) (q (w 0xdc41158f9d0912 0x3f543f187e5155a 0x153416c861f15c2 0x3f5e2a584e912e6) (w 0x2f127eacfd515c1 0x1dc43f281831b5e 0xb0c4694bc58fc6 0x3f5c3d143098612))))) (q (q (q (q (w 0x22742ec8e809faf 0xc0c3fa84e917d2 0x35c42a586391fae 0x17662a6842f12e6) (w 0x12ec0c18c87001d 0x1fcc44ecc831b5e 0x13a42f98fd50f3e 0x20543c183030fc2)) (q (w 0x25cc22185d9100a 0x176616c854b0a9a 0x9741848c1f0cc5 0x17c427c85b90462) (w 0xc262ca854f0bd6 0x2b6407380d51dc5 0xc243d2828b1352 0x187c28d851f05b2))) (q (q (w 0x12646c943098a32 0x6e433185b914ae 0xc2618487a28be7 0xc24771c3030f4d) (w 0x354c6b786490b3a 0x1e847e985d90926 0x1e9c2ed83e08613 0x354c2a585190bb3)) (q (w 0x142c28984930a96 0x1b92184c30909c6 0x181431a8dbd1cda 0x3f5423984db1d3a) (w 0x5440ae8547087a 0x1a8434e81931352 0x65c6f086930e1e 0x16541458ad90536)))) (q (q (q (w 0x173460b866282a3 0x17ac2f885b90462 0x146428f85430eae 0x26a406a81510d3a) (w 0xa2c14d819715b2 0x19242ce82d90b2a 0x1d3401f849a82a3 0x3cf4118860f10e2)) (q (w 0x5742f585f1053a 0x2f143c544db8a8a 0x10a421e861f15d2 0x5c40ba84db0a8e) (w 0xb64324859d1ade 0xc9467b454585fa 0x16742a285190a86 0x16540a887a70c92))) (q (q (w 0x1e9a0a8c6490b66 0x5463dc81511d1a 0x176c6b988c30ed9 0x151c4f685130852) (w 0x124c0ba85d90a32 0x144c28584e302d6 0xc240a887b90f4e 0xf220a8c7a11fa6)) (q (w 0xdc425d8309810a 0x1db43d48fc70842 0x10a40ba84931ae6 0x10f427185190a8e) (w 0x144e27185190a8e 0x307c1ab8beb0cc5 0x1934325859d0a26 0x17cc3d8451382d6))))))) (q (q (q (q (q (q (w 0x14643d2861b183e 0x1934271854b0c3e 0x5443d08fd30b2a 0x165428945458f4e) (w 0x15140a887a11fa6 0x1e120a8c7b90f4e 0x1e943d4876d113a 0x2924167831e8a27)) (q (w 0x3e7428942cf97aa 0x25cc2a584e31532 0xb64115852112ee 0xd622a2c7b3155a) (w 0x15143d145d98306 0x17622a2c3030f42 0x33643d28a4b04ea 0x2bbc3048bec8bb3))) (q (q (w 0x136c2748f3d053a 0x136e29084f902ba 0x176655683050bb1 0xa6c09481971e61) (w 0x18243028b35053a 0x38f47dd865b09b2 0xb6429085d91f96 0x2a643d985950606)) (q (w 0x1e843d182d90a42 0x17540a885450606 0xf24723800e8a8b 0x320c5818daf1f22) (w 0x30c45585d9810a 0x360a2edc7f506e2 0x1e9a2f9ca490c0e 0x181c42745458a8a)))) (q (q (q (w 0x12ec24446359492 0x3b4c2a5489d86e2 0x230e0a885450a42 0x2a643de82991f41) (w 0x29dc66c47bd8a42 0x1e843de87a502d6 0x25dc69087a292ef 0x2a660dc8e6492ef)) (q (w 0x17543d989771f8d 0x1e9c461854502a2 0x2be4687871882a3 0x964729854d1ae2) (w 0x151629083490686 0x17661b884bb0bb1 0xb640a88ae70f41 0x230e0a881771fa6))) (q (q (w 0x138c2f68ce30a95 0x25de325864d0b3a 0x1ee2574c23b03f9 0x9941a3830f12ee) (w 0x230c0a887a102ee 0x186c7a448c39fa6 0x230c4b68d7512ef 0x10bc60745d58baa)) (q (w 0x1e840bb85210a9a 0x1ebc0a88fd30baa 0x17565a88a9c82a3 0x59a461c5bb1b29) (w 0x25b61a4834304c2 0x2f167798ae317e1 0x23fc18c8b1d1be9 0x15346878bc511ff))))) (q (q (q (q (w 0x284c5f5caf91ae2 0x124c2ef86670f9e 0x28bc3274bed82ee 0xd246fa82d913ea) (w 0x4c0b24a2f82ee 0x231a009c0db0272 0x28bc16c87190872 0x3ef20b2c1770692)) (q (w 0x3f0c59348c78872 0x343c5e283d91f02 0x5c457c8d710a9a 0x5741514bc58a42) (w 0x19ac6a94c0f82be 0x1e62671c493182f 0x2fba5e2cb4f178a 0x37847454cf780ba))) (q (q (w 0x343c4388f789a1f 0x151a6b9cde10d42 0x2b8a21cc43909f2 0x1744f24ae380ba) (w 0x33c02a86a09b07 0x2b8c5f78133026e 0x5c44638dbd87b2 0x1e32745c79f1c8f)) (q (w 0x2d3c745866b1c8e 0x2be45bb4e478c72 0x151477e82ed1f82 0x1c6a2a2c1770a42) (w 0x98c1a383130632 0x148457c854d164e 0x148477e471b82fa 0xbb412c834896ef)))) (q (q (q (w 0x14840bb8d709d17 0x138c27481649d3b 0x2f5411982ce9da7 0x36bc2e842cf9cca) (w 0x1e9a5f4c37117d2 0x36be29e81510cf6 0x3bce32d823b0b91 0x1e0a7c0c60710ba)) (q (w 0x1dca2ecc8150bb2 0x2a6416745db8bb6 0x153421786f70dfa 0x36da7cec54b09d2) (w 0x3e8624d849d007e 0x1ef47e1c6230fc9 0x34844b987d5101a 0x19ac2ec8f9d113a))) (q (q (w 0x1ecc4b984430bb6 0x152c2a684e30852 0xed403083688bb3 0x2bba2edc43d12c6) (w 0xe1c16885cd03ee 0x1bd4382874f0bb6 0xb4621e8d5f0de6 0x189c6718edb0d19)) (q (w 0x391a2ecc5d90a7a 0x1e2a3dec54b09d2 0x64431181e1056e 0x36f43c78797124e) (w 0x196c2f28e7b0942 0x3e84387860710ba 0x10bc3de8f9d0dea 0x15345e284e9087a)))))) (q (q (q (q (q (w 0x1ef62ec86390a96 0x148428f851b1c8d 0x1e846d785d90f7a 0x3c122ecc53d02a2) (w 0x5442ec8d710926 0x19145f445d98a7a 0x19165f283710ace 0x19ec2d48c3f0fe9)) (q (w 0x188c7b787ee8f7b 0x1ef47a486451e82 0x16542c78599169e 0x54431c87a10bb2) (w 0xa7435c45d98a7a 0xe0424d8acd0c1e 0x13a40af815d05a2 0x10f42a384e30872))) (q (q (w 0x329a4b1c0c30c72 0x840f38eaf04ba 0x2174350806115ae 0x1b641ec863508ea) (w 0xadc36f4bc58e32 0x2b5c0108eb703ce 0x12741ec8d7300c2 0x136a36fc419178a)) (q (w 0x3e43d144db82be 0x14c26d813f17d3 0x44c001836915ae 0x2f1424e81030dbe) (w 0x1c1435b85db0712 0x10e427486f30dee 0x49c0b580c30c72 0x136e20c843d0a8e)))) (q (q (q (w 0x17c40f3835d1301 0x176e13380671512 0x17647a384db12c5 0x14f40a8866b0f42) (w 0x544249866b1aa6 0x1d5c7c044db8a7a 0x136c3d346df8e32 0xe1c5fa83b889b7)) (q (w 0x136c7e385d892c7 0x5447a387a689b7 0x113c1f04a898a7a 0x3dac14e445988b2) (w 0x1c6411d80cd0f46 0x217432d848d1506 0x183c30384731ab6 0x2a0e25d83710872))) (q (q (w 0x151c21483090ed9 0x126c1bf889d09c6 0x1ea41b884bb1506 0x54426d8a8902b2) (w 0x305c2ec81750a7a 0x1e9c29e81510926 0x3cfa0acc5d91f8e 0xc2629e81510cf6)) (q (w 0x16542cc87bd0ffd 0x5440ac83090f7e 0x25cc3b441598a7a 0x182c47184a08613) (w 0x1ee226dc84f070e 0x56418487a10a8a 0xb443d943099f7e 0x30c31c8c8b0f42))))) (q (q (q (q (w 0x146c28f85211f7e 0x124c1848d530612 0x10f43578d5285a3 0xb44271854f0a96) (w 0xb4629e81510926 0xc2628d84e90a95 0x1b9c2eccaef1fa1 0x10bc1a382ed05ba)) (q (w 0x15341328ae715c2 0x199c40a42dd9ae2 0x35c416e880f0a8a 0x1ea23b4c3090c72) (w 0x138c24442d185a2 0x1ef625d83710a96 0x1abe29e86af02a1 0x6440668eeb0d71))) (q (q (w 0xcd4346825b121a 0x27d212dc4bb06e2 0x1c641a382ed0bb2 0x17663d0826515ce) (w 0x147c12d86af118e 0xc2416887bd0a42 0x54431380c30c72 0x2fc212dc1590a7a)) (q (w 0x1f243cc842b15c6 0x2fb43c342d1901e 0x2b8c7b287688d5f 0x199c35785450f3e) (w 0x35c42a6830905a2 0xdc435e87b285a3 0x14f40a882d10a8b 0x4da168c15904b6)))) (q (q (q (w 0x1a457183d917de 0x20543cf87699f7e 0x148418486670d5e 0x1da43cc4a838a3e) (w 0xc24541880f0f92 0x54416885450a3e 0xb460ac825b0a7a 0x4dc250803b1689)) (q (w 0xb340098bef14de 0x9844fa88d31efa 0x2b8438c8a2f04ae 0x138c46383090f0e) (w 0xb742a6842f0a96 0x1762009c3090c72 0xb4446380130a3e 0x96c0ac86390612))) (q (q (w 0x4c0bb81588027 0x20543b38fc28027 0x5643de859917b2 0x14f40a886670bbe) (w 0x5640bb80130f42 0x4c29e81510c8a 0x96c357815884b7 0x1c6a166c53d02a2)) (q (w 0x1e3c40a8e9d16ee 0xb340bb8599187e 0x177c12d801302b2 0x16a429e81510cce) (w 0x35d44bb868c84b7 0x14f40a8862704b6 0x5660098159066a 0x284c2cc8c3f1029)))))))) (q (q (q (q (q (q (q (w 0x148479f86670b52 0x544249801302b2 0x2aec69b40138a7a 0x213c0de860b08e6) (w 0x3f241d6415194aa 0x19ec19a884102b3 0x18042e988b884b7 0xb46141867b059b)) (q (w 0x544168825b0fb1 0x35c4214842b09c6 0x177c009854d0a96 0x5d47e4878282a3) (w 0x33409f81430106 0x5ac1ad82d91352 0x1e8c00982830cf6 0xd641878cb70206))) (q (q (w 0x19ec07d815102d6 0xb320a8c0130506 0x15342a5842909c6 0x5ac1ac425b8cf6) (w 0x369c187825b059b 0x19ec0a88fb70f62 0x5620a8c0130506 0x5663dc867b066a)) (q (w 0x5ac46289e90535 0x31ec0fa8c490322 0x1e8c3d4828b0112 0x3ec33d828302a2) (w 0x5744d441518026 0x10f42a3825b82be 0x13a457042d192e6 0x2ab216ec54d0a96)))) (q (q (q (w 0x2cc1ad83590492 0xeb614080830306 0x15160b5888f0f49 0x1adc24d803f0225) (w 0x1bdc307828f10e2 0x57c0ae84e9053a 0x22ac32344398872 0x1b7a2e9c0c3100a)) (q (w 0x388438e45d988e6 0x136c30384730daa 0x36ec3af4645909e 0x1f8c0448cc1190e) (w 0x27d2357c7f51156 0x1b7e38c896d1166 0x315238dc1770f4d 0xc747b547698cf6))) (q (q (w 0x1f4c7dc80e719b6 0xf646b987691122 0x18e42d48aa10e32 0x10ac21489731ae2) (w 0x152c27484e30a9a 0x4c4b987b30f7b 0xba407389a890e3 0x2a841ec8d730f46)) (q (w 0x35c421584e910e2 0x21c6009854d0a96 0x19846b282f3194d 0x17f45a785b91f72) (w 0x10a421a842b0c06 0x1f4c142825b0a8e 0x16a455081510ee6 0x5dc00986390bbe))))) (q (q (q (q (w 0x1eca0a8c87102ea 0x4c07d87a305a2 0x21c40bb87a702a2 0xb46354884682a3) (w 0x1f422fece591685 0x232472f48719ea2 0xd0c1178da304da 0x17f443882e9138e)) (q (w 0x1b6c378874f09b6 0x21b41ec86f50e02 0x10fc27184e90ed2 0x152c6b884290856) (w 0x16a40eb86390a9a 0x15122fec5df1542 0x5dc3d385458cf6 0x17f60a880130bfa))) (q (q (w 0x1b6c26d86231075 0x10ac27487ef07b2 0x15342a58d7112e6 0xe0421c44db83ae) (w 0x57414e860f0936 0x10e621e854702be 0x4c378c0fb0f45 0x1f4c07c875a90e3)) (q (w 0x5dc3d9843910e2 0x49c00985fd09b6 0xdc4647415182a2 0x16a43b487f51156) (w 0xdc425d83d08873 0x136e0938a5d101e 0x323a2fec1510f51 0x17f4438c3710976)))) (q (q (q (w 0x17f6009854d0852 0x177c64587671029 0x22e612d87a29123 0x151c21488710f51) (w 0x1c6c07d88b912ef 0x22e60a880130bfa 0x21c406188910871 0x49c28948918026)) (q (w 0x25da289c0c30d5e 0x5ac0ba851309c6 0x54445c85fd02ee 0x1bc43e941518026) (w 0x138c2a745139542 0x19ec3b4842910da 0x23443ad45fd8b52 0x3ec3fa46af8fb6))) (q (q (w 0x43c73440fb8faa 0x1e8c07c8a189173 0x25de4fa896c91a3 0x8ac7df89e98e32) (w 0x1452509c7b311a2 0x199c53f84e305b2 0x354c28ac5a91916 0x4c24985fd0f4e)) (q (w 0x35343314a1982a2 0x19ac60f843d1f7e 0x28be31c87a70f66 0xeec1da801906d1) (w 0xe1c6a482bc94ab 0x1d3c6af8a550932 0x14845b986f50e0e 0x2a0e21e851b0a3e)))))) (q (q (q (q (q (w 0x146c28f8519145d 0x1ec2517c4931aa6 0xed41c38a898c36 0x2a0c21e854f07d6) (w 0xc4436e4b438f66 0xe1c2e688730e9e 0xed412b82610932 0xfc41f585eb0be2)) (q (w 0xa2c28f85211506 0x30c31c8b428b9b 0x2a0e0a8828b1432 0x211c21e85cd0a9d) (w 0x18e450c8a2f1506 0x17360a885210186 0x2a8428985150fc1 0x144c50987a68a27))) (q (q (w 0x148400985cd0de2 0x144e0a8851b0a3e 0x173652a870716e5 0x54451485131e2d) (w 0x1aa635487a68a27 0x28660b58a1382ee 0x4a396c4750e59 0x144e289816b1426)) (q (w 0x1ac353872d0d25 0x39ac1da83bb0032 0x144c514406b870e 0x191c785451382a2) (w 0x12ec04481830cd6 0x14f43d486a90f4e 0x174a323c5130026 0x174e333861b02b2)))) (q (q (q (w 0x1bc4110c2210fa5 0x4c0eb864701f6 0x25b207dc513024e 0x153c17484f90e32) (w 0x21c428a84290f66 0x146c28f80130f52 0x13e607d851302a2 0x191e38c8b2912d9)) (q (w 0x13e607d817709f1 0x1e8c04480f904f5 0x27a213dc6670f52 0x23443d9822b118e) (w 0x147c28c801304f6 0x3ec28981510a36 0x354c0098a1909f2 0x3ee78b81510926))) (q (q (w 0x354a13dc01d0335 0x3ee249815101f6 0x54607d8f950f09 0x1a8227cc38712b5) (w 0x542289c0e101a2 0x12820a8c0fb1f8e 0x3efc5b9854d0762 0x101c2748b448ccf)) (q (w 0x15342a58d710942 0x2dcc21d8fbc89d3 0x1a9c333806f09d2 0x5406786970d26) (w 0x434352813280df 0x3ec0a887851f8e 0x10ee07d878482a3 0x4dc00981d700dd))))) (q (q (q (q (w 0x43460681371bb6 0x5440bb81510876 0x35a40708e5a82a3 0x13a6020840f0af6) (w 0x75c27484d90f71 0x4342508de10026 0x199e1b883ca89d3 0x35f2352c9671811)) (q (w 0x4cc09b847501c2 0x1a9e250838f093a 0x1bfc21d861f0d49 0x2d12352c1510ca6) (w 0x4cc23986a981c2 0x1e9a37fcd71093a 0x17f63d980130bfa 0x16ec37d8d650de9))) (q (q (w 0x17f421787b9059e 0xb3e0a8854d1ae2 0x3ec71e87b10d4a 0x1a9643f884e8bfb) (w 0x1284218803b0dfd 0x1a9e2a686a7026e 0x4e4593805b1a7d 0x16e1c680dd0612)) (q (w 0x4cc250803b00dd 0x2ddc744406f826e 0x16a37fc7f30613 0x35c40eb86a7020e) (w 0x10ec00986a50a9a 0xa7438088c880b7 0xb742f282571efa 0x15344e382e901ba)))) (q (q (q (w 0x10ec43f849b00b6 0x38f43d885fd0f46 0x54478b405b81f6 0x16c24980fb9aa6) (w 0x1f8c38987ee80b7 0x54402d85150c3e 0x1caa083c7b30026 0x2e2444d45fd80f2)) (q (w 0xdfc2c146a580b6 0x179412b86670382 0x75c16e8ed30db6 0x153421784290a96) (w 0x1f9466e8771010e 0x1bc085810712e6 0x75c0a886a51d02 0x41e30f843b0026))) (q (q (w 0x191447f42cf859e 0xb3c6b881510fe6 0x10ec00981d7020e 0x19161878a4c8bcb) (w 0x233c333c2d91efa 0x359419b81648d4b 0x2ddc2dd8fcf17aa 0x40c35287f30bca)) (q (w 0x152c6b8806f09c6 0x75c08382cf0a9a 0x16c21d81510026 0x5460a887a4820f) (w 0x3ee24980fb020d 0x16c07d8aa50ff9 0x2102083c6230026 0x59630f862317d6))))))) (q (q (q (w 0x1bc08186670c99 0x5942ef861f0d1a 0x41c19a854b09c6 0x10ec0eb853d0c4e) (w 0x4c02d815101f6 0x5c42498151170e 0x16c4785405b8876 0x55452e82d10306)) (q (w 0x2d3429b87990fb6 0x161c2b8853d0ca6 0x1be009805b0b1a 0x15c43f08159108d) (w 0x241207dc05b0b0e 0x2ab40448107847e 0x4c53f87a90b52 0x54633d805b0b1a))) (q (q (w 0x31dc165845713d5 0x1e3c19385a90ed2 0x161c31c867b02a2 0x546009805b0b1a) (w 0x161c3cc8d1109b5 0x3e441f041598b1a 0xdc4226845702cb 0x1e3445587f50872)) (q (w 0x4c061815902a2 0x3ea0a8c05b0b1a 0x174c402406f80de 0x1bc3c687d30ffe) (w 0x161c2c681510a42 0x19ac29b406f80b6 0x54671e879681f7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10847144930335655264275),(3,220453289377796),(8,224859053506566),(9,9335011860384760733783),(13,66527433515093),(17,62871669684270893737582734),(21,13221855373),(23,116561655660693),(37,972869339471618183),(45,9335011834545096630359),(53,2109625640724954896890133483814928),(54,53332488618049),(55,42041155965638530235629616723183009816),(72,11342610484),(75,69827377356839),(83,16912195669),(84,563003834994483255),(85,237713202851774116047855476780),(87,435807790236709231395010084996),(93,869299194304921649),(97,16979255381),(99,12483518613),(125,77078356138418528058089559),(127,954863736451145863),(131,77380144848935421862027400),(145,117657945956485),(152,1139547611097104552),(165,1116976278525354005),(168,810731502656217112),(170,1080990367828877417),(172,39881160445253361151696567594620551192),(176,3837341644433029382212),(178,9335025395928359600324),(179,1819489987813892140),(192,122106119759861839340838944),(206,76775681952659249403863214),(211,14295572613),(225,252558206272996199300352745478),(232,1040442026183917703),(233,69520245214845237038596230),(236,19647332235249081842548777),(238,9445818460256972906672),(247,418473909750797363166662828052),(254,4648863265240792809516),(257,138551351550127),(261,391858251249393671),(264,1157557610485874752),(268,436899746759024661),(269,1040442028197036164),(272,76471974546469242857127960),(276,15905980557),(282,30239925592079),(284,8117540287063462060180),(287,1153054011597119655),(297,106113677393944),(301,51130982113313),(308,572024227247915055),(313,9408924968810616053929),(317,1315075283132653589),(318,106115355779217),(319,132504104681649),(330,2662693),(345,15089828512194930057237),(356,140197933531160),(358,1153027620231053345),(366,1837530776884461600),(388,314470623480496002494479204377),(389,69820151979125755559075862),(400,1432213955031851062),(401,8892344063958235553945),(402,106115690905654),(405,140200686117036),(413,68725181661252),(415,13154820265),(418,10201243669),(434,314470926228392185669124931588),(437,77380144799410671112683673),(468,8892344059559316725920),(470,77380587444692400922108049),(481,139101174308916),(489,1459209714809741316),(492,224306412503116),(503,1143997876692230165),(505,118761551700173),(511,1139534415213011077),(513,968391028141875336),(520,9445881522747255685174),(523,38387453479846891496267846),(524,572019280922140745),(548,4685981960860726591535),(556,119860794826897),(571,14351972260597132320786),(578,1139547611097407701),(579,119311307145365),(583,120960574890132),(610,76776124638478873618284631),(611,4685909891720541315093),(612,77380439942808953041780888),(613,88253540411943916274876420),(616,67294236325151776657194310137004228614),(617,490925348289396781),(618,14757823148216879308818),(620,572017632124526614),(626,88512363937812),(628,2832539041361862928224268712096698812854493209),(632,7121294493398921978023),(636,633902372972501819285100224537),(649,1842001386330562566),(650,9408979020795257298976),(674,9335137974921443328033),(689,26106183779),(697,4095650118955552137298),(699,4095641109555126394930),(706,69820151992636554038665266),(725,132504910110884),(727,900803494062653461),(742,2109610787862593415526467190202438),(743,8855473082259047522356),(744,1139518469945229444),(746,633901772789344742156568158256),(748,314470623664994976677317165132),(749,4169432579004969590801),(761,55313042229327946379411543),(766,905329640121639047),(794,4685981958111276752969),(795,1139534415615606988),(800,98966247743509),(802,76471531784143406464417855),(803,2292135137996567806704209902288928),(808,136904231075936),(810,122106193763040056035655730),(811,136346421878869),(818,314454301432251563378183651334),(839,2804229396311381688324),(840,213856219611140),(841,216055242866692),(842,14905541237437054328885),(843,218254266122244),(844,68727664771109),(845,213858904293420),(846,222652312633348),(847,3318039),(848,224851335888900),(849,1121520015763742889),(852,27203708975707365537128454),(853,19647221523256692541898758),(854,7423676388582859890083266424193084),(855,8855198347837766795316),(856,3186967),(858,3252503),(860,9371635122109512581172),(861,3350807),(862,16980517060),(863,46733606707253),(864,1035911484024725525),(865,77380144799411770624311449),(867,3219749),(868,3252517),(869,2361467000100808409132),(871,3350821),(872,8032148673972031706720393975250985),(874,3252519),(875,3285287),(878,216057927548972),(879,34155475169369098644021280),(880,217707194990636),(881,132504305901737),(882,222105241501740),(883,224854020571180),(886,18610672678221916912980718385530798089),(887,77380661380303427187581081),(888,959372834844647476),(889,213861052039244),(890,216060075294796),(891,220458121805900),(892,1139516821281841321),(895,42206680542046832029821626587529084953),(896,3350847),(897,882795695307456572),(899,3252549),(900,3318085),(902,3187015),(904,3252551),(906,3318087),(908,222657145061452),(909,12885696545),(910,217709342736460),(911,26643054691),(912,27381252195),(913,26374619235),(914,4169459613796068098093),(916,3318097),(917,106115020169352),(922,3318111),(923,18135842856281024290144260),(924,4685909891720541560857),(925,4686035998007800537120),(926,9335065917328211648672),(927,46734747738132),(928,3187055),(929,3285359),(934,18135842856281025699545094),(937,1085491219550249096),(938,1085491218744549509),(941,12148088980),(942,140202833862860),(943,959350843269857414),(944,42540468506036442838453442480066994263),(945,14647106647829904506884),(946,14647138180724011745284),(947,38387527280333984679600183),(948,9335137998563561709737),(989,631425892895628778646432710743),(990,344405801745468807604679463313763908116512),(998,2039862),(1003,2292135137996457148764911801876486),(1063,463922444504809545),(1064,463924093772251215),(1065,8855473083358559150134),(1066,689131017068421254),(1067,69827377741886),(1068,51682885672982),(1069,68725181653069),(1070,69825297276990),(1071,382838957635182617),(1072,382838957366747161),(1073,463922444504735766),(1074,382835107532316694),(1075,2576009637332894140240437096529924),(1076,391843406298685460),(1077,572024230469492798),(1078,140754468872412),(1079,67624126308374),(1080,959381083329470617),(1081,34088551882774),(1082,463918595878346759),(1083,99516071190662),(1084,1013428127551529110),(1085,968391031363379333),(1086,32989040255001),(1088,1067452076055724084),(1089,977347095474798616),(1090,328780366661976081),(1091,977347096280104984),(1092,103366241132713),(1093,990910679572979865),(1094,38387564200843729929953321),(1095,9445872482560169549984),(1096,344405802780020283745497263810301957570615),(1097,192970331111500),(1098,1319596477093814276),(1099,106113677860960),(1100,7969862718693315772512),(1102,120960574890137),(1103,77077323035185857238147232),(1104,977365238222078024),(1105,572019281996046430),(1106,274748717414916102),(1107,1499238),(1108,1892406),(1109,8006751703236677795904),(1110,9445818439365111021737),(1111,1013428677710029001),(1112,761192459464155268),(1113,508942495712141344),(1114,8892344063958369640517),(1115,1013428127148482695),(1116,1787976884513071108),(1117,1148557008301686972),(1118,307043285919005528165165137964),(1119,3172948079714691497988),(1120,106115355779241),(1121,38387564205356124442271766),(1122,30240126828564),(1123,62128917159968),(1125,16711139414),(1126,238718270792957957),(1127,12617949353),(1129,3320765255823988736044),(1130,117110136283270),(1131,968384434159108228),(1132,1153060607593291957),(1133,72846082571931021915398279),(1134,572008835561603134),(1135,569517103277397695814928760966),(1136,972890232944377992),(1137,727940178971584252433408524311),(1138,855784546259771542),(1139,9297843613625530097688),(1140,563009333223759925),(1141,7895931627206777421888),(1142,1085473624411111560),(1143,47834460618772),(1144,16979959977),(1145,1139543212849635536),(1146,77380587521269540660576461),(1147,1153060609002946736),(1148,3136216737647807332357),(1149,8892402623948336406704),(1150,77379554463061318557016224),(1152,118207768879236),(1153,7969817686545534091396),(1155,68727664771125),(1156,68727664812085),(1157,119861063303365),(1158,118761551634580),(1159,117108257235078),(1160,1343597),(1161,88515048603696),(1162,972888033584619529),(1163,7969898751338826875025),(1164,69827377725500),(1165,14027432132),(1166,571992890495336480),(1167,990911779286196430),(1168,571992890495352870),(1169,869298093920936096),(1170,90168343085148),(1171,14295834788),(1172,45633759518740),(1173,201766424133708),(1174,33854018585810625662386222),(1175,139103322218702),(1176,4685909891719199383577),(1177,38387195238940657437827113),(1178,900803498021822473),(1179,222852783929084819268595425286),(1180,2140029502323630850052),(1181,3320792278522472734724),(1182,138554572898500),(1183,9298240007366002417800),(1184,139100905971886),(1185,123152148201526),(1186,32989040255012),(1187,572010484829143110),(1188,34088551882790),(1189,12617949357),(1190,53332622876704),(1191,3320765255824928448516),(1192,1085478022457639057),(1193,69827377856604),(1194,571992890495377446),(1195,572010483352567863),(1196,53332018872373),(1198,382851601616109593),(1199,508960090381426720),(1200,562985691106377760),(1201,544758907138607917323252211720),(1202,4169401049959085973529),(1203,100061396803607),(1204,4685909891719534927897),(1205,30240126844950),(1207,594266229667752448791673356313),(1208,563017031214399533),(1209,508960090515644448),(1210,4169292949822187552793),(1211,14905478154053029838880),(1212,131949516365927),(1213,4612068860133533720601),(1214,50583239548948),(1215,7231686686777123766325),(1216,13154230309),(1217,414377898519330836),(1218,90168342839381),(1219,436871705521209361),(1220,391858252256043033),(1221,436899746289295377),(1222,13490364549),(1223,33854018585804027250196524),(1224,88520819679252),(1225,563017029805252677),(1226,4132561606655657492524),(1227,4132561614353581309996),(1228,1040433780048076967),(1229,477901680581208801499799199793),(1230,382836208453320729),(1231,116561655799972),(1232,141303956250688),(1233,436899746289025041),(1234,414377898519330841),(1235,4538191810746502094868),(1236,32989040254996),(1237,562985691240636436),(1238,468430989786751023),(1239,563009333223923732),(1240,3837251568591855493145),(1241,106115557138606),(1242,9371594577066536345673),(1243,68725651431484),(1244,563000536661000252),(1245,53332018757657),(1246,995412079304810661),(1247,4021858624766025973828),(1248,1623493642813708484612),(1249,900799097895395409),(1250,4686026999605779816518),(1252,463901001746030614),(1253,69825297104947),(1254,436895898602676292),(1255,14351814601070975533060),(1256,53332018872340),(1257,53332622934041),(1258,572010484829167686),(1259,4612122915425703338009),(1260,122602056810528),(1261,247715573369208839),(1262,42540448223622305272147513018361561175),(1263,9335065917328211648665),(1264,47834460635158),(1265,117651435364375),(1266,238708374114467845),(1267,328780366661976069),(1269,1139532216055480524),(1270,139103053717710),(1271,572010484829126688),(1272,99516876472454),(1273,391851654179504150),(1274,222105711386670),(1275,117108995408006),(1276,47833453846550),(1277,391851654179504153),(1278,68725651243059),(1279,563000534983155732),(1280,83016819294246),(1281,68723168157716),(1282,68723033915417),(1283,68723168157721),(1284,4685981954812607651913),(1285,131954817900625),(1286,990910679572709509),(1287,76167972019532010070442038),(1288,120960709206217),(1290,572010485164728352),(1291,53332153114644),(1293,129754453082280),(1294,1135039063399170237),(1295,46733271146546),(1296,68725181423666),(1297,563017031214342189),(1298,1892478),(1299,648580475258634272),(1301,12147957893),(1302,29139474219027),(1304,35738154827801),(1305,68725315903508),(1306,127004867739688),(1307,1153054011731583152),(1308,3837251556495415623705),(1309,4058752127208035762198),(1310,900818887225442325),(1311,9445602264933125587089),(1312,68725315903513),(1313,9445881489759759761553),(1314,1153060604975915181),(1315,68725181661204),(1316,572024230469492830),(1317,106115691372716),(1319,139100369002632),(1320,68725181661209),(1321,38387490413869084560539692),(1322,97926828689898649003040838),(1323,4058752127206894788649),(1324,9187564039927510933664),(1325,1148550409084117152),(1327,77380587521266241387438240),(1328,69827377872990),(1329,77380144799411771631329440),(1330,77380144799408473029337248),(1331,4381525421418350378099866277691536),(1332,136905372737752),(1333,4169432575156343218193),(1334,9445602264932722991264),(1335,35735805804564),(1336,8855450553817697361973),(1337,38388006895679902000422967),(1338,9445818464106471563440),(1339,9445602263833748177041),(1340,103366240837765),(1341,1035937873579024425),(1342,13154680941),(1343,140754468872380),(1344,1035945576267300947),(1346,572025879736934494),(1347,77380587521266241387331744),(1348,2089062),(1349,1153027618216861757),(1350,1085473625753428145),(1351,563000534983155748),(1352,9372026932528314458153),(1353,463918595878494230),(1354,4058752127208035786790),(1355,127007015813192),(1356,38387564205356127059632169),(1357,100615380787239),(1358,4686017992406793510960),(1359,72543850968404178133065781),(1361,563003285440184340),(1363,29319956398883712532529156),(1364,8855337958878606925848),(1365,1139534415280119956),(1366,139101174472878),(1367,68725181661237),(1368,972894627433619589),(1369,69827377872958),(1370,140754200305865),(1371,1135033556780195901),(1372,1080973869852729385),(1373,38085295888482371839295534),(1374,139101174407316),(1375,9298239938638539014164),(1376,968391031027835033),(1377,136905372737737),(1378,77380144799411771899838671),(1379,4464621031974131597329),(1380,160950945671151469604966121478),(1381,139104932995288),(1382,66498779058369929702613062),(1383,131400163344446),(1384,4169401060404647960601),(1385,7047444454062500708488),(1386,3136320334185749331972),(1387,4169432588350818648072),(1388,391843407506776071),(1389,1787959290313760772),(1390,869291495843684413),(1391,69825498669118),(1392,1837530776884428881),(1393,22542136057861),(1394,257510570782376071020819980296),(1395,508942496047636512),(1396,4649079440771954163756),(1397,212944427136656475319624056836),(1398,3173083187703512612868),(1399,4575283472122610548780),(1400,50583642480660),(1401,47832917008403),(1402,34088551653395),(1403,53332421550148),(1404,69825498669088),(1405,116561655799977),(1406,572024227046481959),(1407,45633893752854),(1408,65289669037080275546341511),(1409,1139527817472057497),(1410,222652782518278),(1411,69822679752751),(1412,594281041038252138348533178433),(1413,954873084783272105),(1414,3209981184398831304711),(1415,508960090381459488),(1416,328785314934104086),(1417,4648867771589467684908),(1418,4648867771589669011500),(1419,68725651243067),(1420,8389361723),(1421,69827176046639),(1422,69825296998447),(1423,139650796011693),(1424,167679415926828),(1425,33852284393686771224117264),(1426,33853465129440271045066768),(1428,1819489987679658030),(1429,3837386676580274069545),(1430,30239858483222),(1431,247725470584791078),(1432,68725651152941),(1433,68725651284027),(1434,468430992672219143),(1435,2515298598551167526545801852878892),(1436,382828510462550021),(1437,633902377325937933076073472041),(1438,391858252457369607),(1439,14610393316863263711264),(1440,139101174407332),(1443,787368252881775604444546121774),(1444,62871669742819887916654734),(1445,69825297129531),(1447,1157494381789184064),(1448,140754468700269),(1449,3837283095438648746009),(1450,572024229395554336),(1451,572025876515348512),(1452,328785314934104084),(1453,247720521641435143),(1454,468396903785209861),(1455,1040430480170344473),(1456,972895727079120967),(1457,972895723387936791),(1458,69826370846779),(1459,9298239987574323519652),(1460,4132561614353581310013),(1461,1135039060983128228),(1462,68725651497020),(1463,1819489987478298665),(1464,571992890025566240),(1465,1783478785128718412),(1466,972894630990749843),(1467,572010484829118496),(1468,50583642480708),(1469,3837386668332527419400),(1470,999917878961037335),(1471,3837314620635906121735),(1472,68727664771137),(1473,1824027674583752780),(1474,1783495277937418316),(1476,121502545199136),(1477,563003286044188704),(1478,563003284902903825),(1479,68725987065888),(1480,7822068058931142991945),(1481,9297978721614351212598),(1482,981902929958609095),(1483,562985690770808864),(1484,8892303531561723240583),(1485,972891882211819653),(1486,972894630655205523),(1487,3837386668332997222436),(1488,126452360945775),(1489,391853301903335431),(1490,12027664488512367419431),(1491,33853944681730844303654916),(1492,2271899774345981467347977513771069),(1493,463906499438460975),(1494,463901001544548359),(1495,2089231806845254059076751080964100),(1496,468430992672694351),(1497,84023517582450822507331602),(1498,563017030878896181),(1499,136905372664001),(1500,140754200207561),(1501,436900845800652817),(1502,53332622876737),(1503,571992890830938144),(1504,100616454529047),(1505,104465885880343),(1507,77379554490087314904653984),(1508,1035950524204638342),(1509,905307647540011140),(1510,7969898762884168753285),(1511,9335065929974743072916),(1512,2292169807571370176393482675994628),(1513,508963389319012425),(1514,572019281996005438),(1515,6235720156976914792583),(1516,1035937876733272169),(1517,972865490711117959),(1518,391835709717291015),(1519,51131653275669),(1520,453117490250211826354417614911),(1521,453124442385452955703035224137),(1522,1080973873006977129),(1523,14295670917),(1524,117108257234996),(1527,1842020078028251140),(1528,232759931426677612220204130308),(1529,161084493905996),(1531,123709823819977),(1532,1013430876733251732),(1533,563003285842878496),(1534,563000535318634528),(1535,1139543211977023664),(1536,52232909922324),(1537,468412297619251205),(1538,4464575966839121977352),(1539,53332488618009),(1540,29139205824534),(1541,53329870921750),(1542,436884899660742676),(1543,51130847756321),(1544,1139547609687924917),(1545,9445881516150320775343),(1546,1013430876733087897),(1548,77380661434348274131263681),(1549,107764220493956),(1550,7933005268139210096788),(1551,140204712665279),(1552,2140029502325107499012),(1553,129756667912356),(1554,77379554490087314904318097),(1555,1153060607928934588),(1556,1139547610023633044),(1557,118761551667348),(1558,572025878461554743),(1559,136904298922177),(1560,136904298733721),(1561,572025878663061566),(1562,4686022496006085025847),(1563,8302007727800557535380),(1564,8191327264457945718919),(1565,16980517028),(1566,40133852315665),(1567,15839437001),(1568,4686035998007800373303),(1569,7969952814319322701874),(1570,8892199931175960256647),(1571,35737685082132),(1572,9445872482559699771552),(1573,1139528917520589001),(1574,76472860125378542650794137),(1575,35738289143833),(1576,1139534415481462938),(1577,572025879736934462),(1579,968373436022988947),(1580,9445602256685983105184),(1581,1139534415548391605),(1582,571992890830938160),(1583,631425892895655804092420554905),(1584,1153061706366836926),(1585,972894631460675782),(1586,563017031214440493),(1587,571992890495352854),(1588,571992890495377430),(1589,4685864843627626668057),(1590,4169459613796873543697),(1591,4169459613797343305769),(1592,81917643251765),(1593,9445818463005886242992),(1594,1085485721992159433),(1595,633901773564598932896122118313),(1596,53330676531260),(1597,8892235973167320187033),(1598,77379554490089514330611913),(1599,990910129817165977),(1600,8892344072204908527752),(1601,117111478493331),(1602,7969898751338826875015),(1604,1139543211977179324),(1606,328798509677617172),(1608,1139534415280119877),(1609,1148557009039925461),(1610,117110136406169),(1611,8302025743848535490655),(1612,99517144965267),(1613,37783101318059662709833774),(1614,37783470270965980770811950),(1615,423386197419933718),(1616,2089249138005804045390101610545156),(1617,72241804197143181134528713),(1618,1837528577726980174),(1619,38386715538020300621275180),(1620,309519165997553764118347333678),(1621,83569393803297),(1622,1842018980395655174),(1623,563003285440069692),(1624,110016271317448633482649637),(1625,123709689569481),(1626,1080990362527146057),(1628,423386197889835033),(1629,792726454291046533),(1630,69827377766453),(1631,563017029805056045),(1633,136899399237656),(1634,1764713253186827332293595865694212),(1635,563000534513369133),(1636,391858251249369095),(1637,1892472),(1638,121504558719036),(1639,7859195780443304616061),(1640,8486511172590022500448),(1641,184665178586120209),(1642,9335065929424987136153),(1643,118211795820692),(1644,9664471073),(1647,4021858626415561875526),(1648,54432134520902),(1650,9445746381771072995481),(1651,1148524020670898357),(1652,4686036006804967399511),(1653,572025879535558743),(1654,68725986951200),(1655,563003285574426644),(1656,106115422920873),(1657,13745237663752),(1658,1010193228048634083570570797104),(1659,15089828488003660734473),(1660,96768365756549),(1661,423386197419933721),(1662,140754200305817),(1663,139104395993308),(1664,508960089911697440),(1665,140204713058492),(1666,896286151345365074),(1667,1139534415078301844),(1668,9445746396616225054880),(1669,136902620463176),(1670,77380144799410671918325920),(1671,15089860038491833032708),(1673,4612122914324513988628),(1674,7969754636150751002757),(1675,139103322153161),(1676,77380144799411771630887057),(1677,1139534415213011092),(1678,436884901539815446),(1679,1153060609002791125),(1681,37480722203630075017469996),(1682,572010484829167648),(1683,423386199433338905),(1684,117110136447123),(1685,328785314464317460),(1686,8486258962214796730392),(1687,1139547611097366728),(1688,47833453633555),(1689,463918595274121235),(1690,33539064520742),(1691,4058752127208774099017),(1692,391843405828882440),(1693,10846928735012546469897),(1694,423386199231766547),(1695,31133160660864922755940356),(1696,4649011904371877331020),(1697,562985691710447648),(1698,47832447107091),(1699,563017029335531597),(1701,8301940149613401129108),(1703,7969961813278951940243),(1704,8301994206003069091976),(1705,139652338819167),(1706,1080973868241920017),(1707,53332421533776),(1708,508963937866604583),(1709,572019281391935567),(1710,1139534415213011140),(1712,999917878961823879),(1713,999917878961578119),(1714,69826371084375),(1715,8522967767039405907993),(1717,38386900045993434027507756),(1718,123709689569425),(1719,140754468700333),(1720,53332622811168),(1722,1080956277666685031),(1723,16949421652080503519083001931184021508),(1724,963887429252202568),(1725,391859900516605972),(1727,16711139382),(1728,17531416839961858464342022),(1729,238713322386694149),(1730,4169459613798484222000),(1731,16711139430),(1732,1032294),(1733,138546787434550),(1734,1819489987276906528),(1735,3837359664329499680836),(1736,68725987065921),(1737,4058752127205888016406),(1738,4058752127205888040982),(1739,572013781216305199),(1740,572019280922157135),(1741,77379554481079565961142425),(1742,18135842874295424141901830),(1743,4686022496006420889679),(1744,9371981909726180876393),(1746,8389304373),(1747,8522967772538641825847),(1748,27203967239142594794635270),(1749,1157564208629153856),(1750,65289816597521516652134553),(1752,66498890031625530464845957),(1753,391847256133115929),(1754,9371909829592087273534),(1755,30830929165428868883472390),(1756,459421593857802316),(1757,972865490711109768),(1759,53332018855968),(1760,53332018855953),(1761,53332488618001),(1762,29017540449518823783596048),(1763,9408979020802975932597),(1764,348491518001413400020274755862430928437401),(1765,139104932864213),(1766,4685972946511357853718),(1767,8301994206003068993669),(1768,7969952794534355206277),(1769,508966138500735024),(1770,77379554481080115716956305),(1771,314467601055266492132563820548),(1772,3837138962656239230993),(1773,391843405828792327),(1774,549493036447842323),(1775,1787996129121157170),(1776,51682885427219),(1777,28715308994614063085436932),(1778,572008833883758630),(1779,391851654649405465),(1780,2039910),(1781,38387232159450402621153321),(1782,1842007985816510510),(1783,4685936917166730846270),(1784,31131795439656287464644612),(1785,38386973868998523199995908),(1786,436884902143983641),(1787,38387232159441056772317225),(1788,179771359150084),(1789,4575283472122610491436),(1790,68726725238869),(1791,1004372540053184550),(1792,463904850170945558),(1793,3837251556495415607321),(1794,136905372737689),(1795,391830761445163027),(1796,69827377856572),(1797,4686036006804967137335),(1798,2109625644049131880372248789434372),(1799,4058752127208505663561),(1800,382843355748802585),(1801,7969714099905612619911),(1802,17114986961677228093904426061900455940),(1803,17531453733450004876681220),(1804,247715573369307155),(1805,68723436593188),(1806,34088820334630),(1807,2576143337577404545406726624821264),(1808,572024229798355023),(1809,3099395315889243996164),(1810,25993897608793307228454916),(1811,3837359658831538552840),(1812,69826370871355),(1813,342312608973602825),(1814,3837283095438514528281),(1815,3837206520499544596488),(1816,143617668984422448746939432964),(1817,508942496182009897),(1818,68726725271643),(1819,140754200109209),(1820,15053106176229332729888),(1821,68726724976693),(1822,127005673848919),(1823,27203708975711765798461486),(1824,508967238012370989),(1825,108307734503444),(1826,68725987065881),(1828,436895898468458528),(1829,30829748429675369062522886),(1830,563009331411722260),(1831,4612235519711716900941),(1832,468426593351049284),(1833,1819524072808636460),(1834,38387564232378275183771710),(1835,563017029469773901),(1837,30830818381368988665061396),(1838,77380144857966263972266129),(1840,292763115588943889),(1841,554003234286264358),(1842,4685981958661636603942),(1843,31435871762645741338026025),(1845,468430991934283783),(1846,468430992672546863),(1847,4169432579004164341805),(1848,53332018733109),(1849,88253614212431009995194372),(1850,14647097629632178044934),(1851,391835709247488007),(1852,3837242549296160636935),(1854,4685981960860726730799),(1855,508963938873499696),(1857,10847144917140509089798),(1858,1080956277666537557),(1859,328776518169952263),(1861,35737148137504),(1862,139101174472756),(1863,42540468436705755566625186876199633049),(1864,140200618278976),(1865,25692699257109127823933444),(1866,572025878461669447),(1867,572025877991931983),(1868,3837206520499544596516),(1869,38387564205351728073662512),(1871,8301940157310452310151),(1872,9372085481522493653044),(1873,68725584339004),(1874,3136266277794537988117),(1875,235236717867562655174820413444),(1876,139653479907382),(1877,468400752277233669),(1878,8117540287062857785477),(1879,727940178934492589958258294790),(1880,69521204585161854402232454),(1881,3837138962656105013265),(1882,184661330094096391),(1884,1157564200911634496),(1885,14462814842529937571886),(1886,129755862343813),(1887,138544304267284),(1888,572024230469156911),(1889,68726724984891),(1890,1035927981732978822),(1891,8486322021958314688646),(1892,4685936918815998386249),(1893,38387564205356126590017558),(1894,37782363340203724858834988),(1895,572024230267854903),(1896,4648867771589668995111),(1898,9297595910147929448473),(1899,1157565308946088000),(1900,15053115173532311601228),(1902,88255421988844984502124548),(1903,131404123218092),(1904,77380144799410672119685280),(1905,139100905971776),(1906,936859236565573641),(1907,4685936904520669257750),(1908,123705863905296),(1910,436871705521192977),(1911,138546988695614),(1912,2039934),(1913,906210496653181138927253831743),(1914,4169401049959085973511),(1915,69825297096763),(1916,255033179546521786635035754500),(1917,572019281995980887),(1918,4685909895568966672416),(1919,8892344072204908544196),(1920,19647369106213181461676036),(1921,8892344063958369992857),(1923,4169450606598088564777),(1924,1639378441399410732),(1926,810731505945059460),(1927,1837538475210555468),(1928,132506252427473),(1929,140754468700365),(1930,9335065917328211706009),(1932,270245116042616837),(1933,1157564208629399648),(1934,4021858607171692167176),(1935,77380587593332080957169833),(1936,1139534415548391612),(1937,136902150922336),(1938,4169459609948582707241),(1939,807160482324201356930176049158),(1940,140754468700221),(1941,69825297080375),(1942,3800452665381587591190),(1943,69823350923296),(1944,1992356458997481521156),(1945,1153060609002889409),(1946,131949919068263),(1947,382836208453361669),(1948,14905541230836763238432),(1949,563000536124137532),(1950,29140078370836),(1951,131952670613609),(1953,139104395632809),(1954,1139537712271237289),(1956,8855473075661977755750),(1957,13490266245),(1958,139101174464624),(1959,5963285945831363350983996258435077),(1961,270245118056177705),(1962,3837251556495415623687),(1963,14905230449475850674213),(1964,382843355815747604),(1965,508963937866588197),(1966,69517920537732896744988713),(1967,756683904383131668),(1968,105015844151468),(1969,131945757810729),(1971,14905541230836763295776),(1972,572007736318550042),(1973,222105442885678),(1974,32989308690452),(1975,8522967772538641768473),(1976,292763115857379348),(1977,633901772974222062692798636192),(1978,279807698175818433819364941838),(1979,819702965098422297),(1980,423386197420032007),(1981,4464621033075992297545),(1982,436884902144081945),(1983,3837287601237500936200),(1984,110621398472192531379150926),(1985,8522967772538641850423),(1986,3800421132487614603289),(1987,51683154124822),(1988,69825095983126),(1989,571987392802971689),(1990,42540427871886548373753090805053530153),(1991,76472860116369140144136256),(1992,1139531116745236676),(1993,4648867771589669068846),(1994,391843407708028953),(1995,77380144857966263838302384),(1996,436896996302168089),(1997,140754200207513),(1999,109960827248721),(2000,252568181091784311385539313736),(2001,117110606307481),(2002,1153060609002741966),(2003,1153060609002840277),(2004,5192928265382676990855906528378902),(2005,77379554481078466382405785),(2006,77379554490089514330595529),(2007,8486511133005321936967),(2008,1139543209829441713),(2009,14905541203348301398060),(2010,1153061699789250623),(2013,1035911484024823841),(2015,53331481927712),(2016,571992889958408224),(2017,127007015370806),(2018,436896996301938708),(2022,684626314707345432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613271 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec433d8f1f14fd 0xb2e03787b30026 0x320c1b8821b0799 0x86e0d384bb0112) (w 0x16c2c980130f52 0x1bc0a882cb0f62 0x164c10d87f48597 0x14843de8012859f)) (q (w 0xf3c7c08d0485a3 0x1fd426880890eae 0x35c421482d11156 0x3bf47bc854d0a96) (w 0x1ffc30d88050a42 0x1ff43f1828b059e 0x1bc0a882cb0fa6 0x1be02d80130186))) (q (q (w 0x3ec2e78f9510a5 0x1bc0938b5f00b6 0x16342748c9e81f7 0x21b2165c10d00b6) (w 0x1da463b845713d6 0x18e444087d514fe 0xc2433d858d0b0e 0x16342c380130f72)) (q (w 0x148416542cf80b6 0xb3c42385cf10a6 0x49c5af805b0b0e 0x396a07dc0fb00de) (w 0x3ec3f687d901ba 0x49c5af801303ae 0x1454037c7a700de 0x16c2c387b301f7)))) (q (q (q (w 0x146c1f186468597 0x106c2a683e10a3e 0x22cc21483cd1f22 0x12ec044887106e2) (w 0x1fb43ec81551076 0xb3e037805b0026 0xb463f785930fc9 0x16c184c5930f51)) (q (w 0xc9e009821b0f66 0x1f6c10d85930fa9 0x3ec19382ce866f 0x1f92165c2cb02a2) (w 0x10a427188711122 0xc9e009854d0a96 0x12ec1748c711219 0xc9c29087f3102a))) (q (q (w 0xc9e02d858d00de 0xc9c3e887670fc1 0x16c2c6858700de 0x1e2c3b3879e864f) (w 0x211c29081588873 0x161c2c68439064e 0xb2c037805b0026 0x15341d788dc82b3)) (q (w 0x21042908767062e 0xba414d43278fda 0x176424d44398516 0x2ddc2a68d71075e) (w 0x10e43f987e50a42 0xc9c10d85690322 0x1bc02d80130b52 0x177c0ac81510596))))) (q (q (q (q (w 0x1f847c187d8864f 0xb2c03783270fa2 0x2c24423432782b2 0x161410d8814875f) (w 0x1f9221cc0130516 0xebc2c984390436 0xb2c037805b0026 0x5640a88327059e)) (q (w 0x54419382cf066e 0x54602d801302b2 0x177c0a88f950dfd 0x56607d805b0b1a) (w 0x5643e889310fc1 0x3ee0a8806f01f6 0xc5415e8d77026d 0x396c43980e101a2))) (q (q (w 0x1fb43ec810d0516 0x1fbc0868d1c82b3 0x5642c380fb0fb6 0x1bc0a8812716be) (w 0x1be02d801303ae 0xc0c07dc67b14fd 0x1bc7a1801282a3 0x5540d2892682b3)) (q (w 0xb3e7a287fe8597 0xb3c2c98f450fe9 0xb2e16581a5124e 0xb3e3cb85870f31) (w 0xc9e3d8897900b5 0xcde64c88b1149d 0xcdc3c743af8f32 0x211a19bc3af0b26)))) (q (q (q (w 0x164c54b43af8c36 0x249c19b8f6f075e 0x4c0d28327034e 0xdc43f243af80b6) (w 0xebc3f7833f0b26 0x16c009806f02b2 0x5662c687a880df 0x16a43d88c3f00b6)) (q (w 0x19ec78f835a867f 0x56c14d43af8506 0xebc3e9828b118a 0x5ac2d485690322) (w 0xcfc009806f1e86 0xebc2a287e2875f 0x1ba1d7c06f0026 0xf821d7c3af02ee))) (q (q (w 0x3e441e6841b1606 0xdc425d808910e2 0x10e40b882ce8873 0x1bc02d801302aa) (w 0xc243d9443b875e 0x38f410dc21b0613 0x16c009843b0596 0x10e416742cb875e)) (q (w 0x5f410d843b82aa 0x16c1d7806f0596 0x249c19b421b8026 0x86c71e81a5034e) (w 0xebc165817d0876 0x4e02d801300de 0x16e3fe858d0fe9 0x1be420858d1029)))))) (q (q (q (q (q (w 0x69e3cb858d0f1d 0x86e0098623067d 0xa8c147810b1381 0x37414e81331ee2) (w 0x3c6409c42cb85d2 0xba406e82cb066f 0x188c10d83268597 0x3e143d840138026)) (q (w 0xc9e1c389b08437 0x33fa19fc0130f5d 0x134619f83af8a1e 0x3dea26dc5650c91) (w 0x157421486490b3a 0x10a464883b489d3 0x61c25b85610a2b 0x1eea29bc3870a1e))) (q (q (w 0x94c27445459832 0x277431a85bb0a32 0x143c00985370f32 0x2d442f544e98a8a) (w 0x61c25b85610852 0x2054407878f0b76 0x15142878be509d2 0xf6400885d089d3)) (q (w 0xf9420c85830376 0xc9c6998b5306ba 0x1ea42dd8d65070e 0x13a409389dd0f66) (w 0x3722008cbe50a8a 0x324c45d8d6f0b66 0x3e3c31a44e98a1e 0x1ec400887a68b0b)))) (q (q (q (w 0x463d0833f09a2 0x442d8c67d0f4d 0x143c62d4011867e 0x463d38011067e) (w 0x22ec7c682d91225 0x143c7c645d184ca 0x175425b87e1153e 0x12dc3d982650ba2)) (q (w 0x2f943d087850a1e 0x6ec0cb8e228ba3 0x9944ba81e70f46 0xc9c5a983e50f66) (w 0xe1c69987a100d2 0xcfc00885d10186 0x17463d484d117ca 0x1e1407cc0f91a0d))) (q (q (w 0x17565f7870a8ba7 0x5bc571813706d2 0x1a41938b5307ca 0x30c1c385d30f42) (w 0x13445f285d10f52 0x1bd22e8c011067e 0x1b4c54e85ef07d2 0xc5c6c081c104c2)) (q (w 0xf443583130632 0x28ec2c18d650c0a 0x1f3c20c85bb1a6e 0x213a2ecc3870f92) (w 0x182c2148185192e 0x31b469b8c6f0f06 0x16741ae85668bcb 0x199e78383b50c8f))))) (q (q (q (q (w 0x11cc23a8b35126d 0x213c43189630c16 0x1e0c0c285590a32 0x199c21484370882) (w 0x143c25b85e50b7a 0x8471145e5870e 0x25d40f384370376 0x34cc034832716a6)) (q (w 0x17943cf4667870e 0x30c42382650cce 0x2e405e81688bcb 0x85410b81130a0a) (w 0x1bdc57786bb0e5e 0x31bc1f481bb07b2 0x199c51d85831aca 0x99420c85bb153a))) (q (q (w 0x17642f28deb0f66 0x4c0618639070e 0x79a05ec66917ca 0x84c22283490146) (w 0x1bd45778727042a 0x2a7463783e91b32 0x20542dd82651aca 0x19a405e87c1101e)) (q (w 0x2f9400986390ba2 0x1ec4008833f09a2 0xf4402483c68023 0x2f6274878c8147) (w 0x31f41f041138a8a 0x4468b833e82d3 0x85e35c879e8023 0x2eb2222caff1525)))) (q (q (q (w 0x59c370869d1172 0x12642be44d18622 0x81c54e44e98c0a 0xc5c7738de68a0b) (w 0xe3c2504545821a 0x11d469e45d18216 0x29bc58289768bb3 0x34cc70645e582de)) (q (w 0x5bc1654667870e 0x42c1c78a3a8597 0x3c6c7d387ae871f 0x1a9660c87608d1b) (w 0x1be41ac40bd817a 0x20143cf81871e42 0x1a3419f850f017a 0x20e2353c0131d72))) (q (q (w 0x316235cc7fb183e 0x14ec5568f9109b6 0x61c7d58c4d1e42 0x2f4402879f096e) (w 0x3ae435386b90a1e 0x136e009868d0926 0x3a3c62f890b179d 0x143c45d8669096e)) (q (w 0x3343c28c930b6a 0xcd445d82d91352 0x19a46e4468d8a1e 0x16d42d9850f1176) (w 0x1a3416485b59926 0x136c19f87b9066a 0xadc2c142c98022 0x181469b44db9476))))))) (q (q (q (q (q (q (w 0x3e9a346c5bb0cba 0x16ec26d46a79b56 0x10e43d483870f66 0x1e1400980110d4e) (w 0x14da35cc33f0592 0x3e3c2f945378cfa 0x143c29b87ff0fc6 0x1a9c21c87a9096e)) (q (w 0x1ae43c280130022 0x203a35cc33f0592 0x1ea229bc7ff0a6e 0x16ec32e86051a6e) (w 0x4435384390a6e 0xcfc35c87850026 0xd8434e45378592 0x10a45948d6b076a))) (q (q (w 0xe1c6f785190ab2 0x2bcc735828b1756 0x2f52353c2e7062e 0x203c2dd886b09d2) (w 0x29c456486ab0d4e 0x31a41458e6b15e6 0x9842f744e9862e 0xf42ac8d810852)) (q (w 0x18d451d85830a32 0xc6418987ef0b76 0x2f0c2c146a7870e 0x1a9c3d985bb1476) (w 0xc3c25b81d7070e 0x14542ac46a78f52 0x143c1c38def0a32 0x29c435387a9096e)))) (q (q (q (w 0x12dc28781d709d2 0xebc29b82c90872 0x2a72164c011067e 0x1b4c13086f50b46) (w 0xf4274c1c11b02 0xe1c20c8a3b0b06 0xc6418985bb1aca 0xb2616487848a2b)) (q (w 0xebc40584390f29 0x3a8221dc43b0b1a 0x30c75c80bd042e 0x1ffa05ec3af0026) (w 0x1fd229bc7db13be 0x14dc2c287d513be 0x4c21d82c9017a 0xcfc25b83af0a1e))) (q (q (w 0x2aaa05ec0110872 0x1eca10bc4b7042e 0x1f522c2c3170d1a 0x145434645a3982a) (w 0x168c2c286af0a2b 0x2f419a85b5042e 0xb240eb80c30872 0xebc28780130876)) (q (w 0x2f63c28011067e 0x1e9a10bcc731f49 0x4c75c83af0d4a 0x28ea164c33f0f72) (w 0x4346d988630cb2 0x17c1dd4439870e 0x1b4c37a8693086e 0x181432e82330382))))) (q (q (q (q (w 0xe3c6b28d370b06 0x10e43d985bb0832 0x75c1c38d330592 0x1ea20e0c33f075e) (w 0x70428782c997ee 0x196425041c1867e 0x10e60868de71476 0x143c3d38c5b0f45)) (q (w 0x4405e81c1067e 0x70468b81548383 0x10420e0c33f075e 0x104628788470cd2) (w 0x1ccc1dd86d71a75 0x16046a0852b086e 0x218c549860b08e6 0x17c1dc443b870e))) (q (q (w 0x2cdc73e458586c2 0xb2a0fbc1f704ae 0xc6427442cb83ae 0x70416580108b47) (w 0x161434942cb817a 0x104c2958d410e62 0x262451d84a108e6 0x34cc1c3810d1cd6)) (q (w 0x16fc2de843a8b0b 0xd0a21dc3871476 0x259c46782d90c8a 0x1e8c21d810302de) (w 0x75c00985850822 0x1e8a208c33f075e 0x1d6c3ea443b834a 0x104416445bd97f2)))) (q (q (q (w 0x29ba164c33f0a1e 0x2d2c2744411819a 0xe3424c81f71cca 0x168a0fbc5bb1aca) (w 0x228c43585270626 0x7dc2c1857d0c0a 0xe3c6b285bd0822 0x15143d985bb0a2a)) (q (w 0x75c31c82cb0592 0x4419f83af0a1e 0x552008c0bd0382 0x143c1d7801117ee) (w 0x1792008c7b1067e 0x99c75940bd961a 0x7de18b8d668383 0xb640b78f630691))) (q (q (w 0x2c144f3869c8593 0x5bc4348a348597 0x5bc05e4411819a 0x3b5c08940bd821a) (w 0x4c71e84c5024e 0x3b8c32641138022 0x16c419f81130a1e 0x316c3d34113867e)) (q (w 0x38f42da84c489d3 0x174c28ac0110026 0x1516089833f066a 0x143c67f87a10592) (w 0x79a164c33f0226 0x1e843c280691ec6 0x32241568be50322 0x145407c850f0592)))))) (q (q (q (q (q (w 0xb2619f8113066a 0x3342a28c8d0821 0x1ea400881130592 0x145433586a48227) (w 0xebc0088013098a 0x143c2744013867e 0x211a164c33f0026 0x8ac3c281f7017a)) (q (w 0x3d9c5d18b04817b 0x1fbc3f9816f03de 0x25044cc80bd0f16 0x69447882d905fe) (w 0xebc30d88cf0c46 0xcfc089801301f2 0x2f63d482c90022 0x3c659839f078d))) (q (q (w 0x12cc5fc8f9101e6 0x4c0d5833f0a1e 0x4405e892706e2 0x4e590826c8023) (w 0x11fa05ec1df0779 0x5c0f040f99252 0x77e0d88e308227 0x1c720f7c59d1769)) (q (w 0x1ee2136c69709de 0xcfe27d82c99232 0x33821d7c3ed0b49 0x1532208cbb10812) (w 0x2b6c15e44c582fe 0xa2c06880e103be 0x9161228a6c89d3 0x32606482d70299)))) (q (q (q (w 0x11840c545158c9a 0x14242ad83350aae 0xb5c06381448a8b 0x145425183c10c9a) (w 0x168e284855718a2 0x151606185450f5a 0x156c29e85a311d5 0x30c3d645a38a12)) (q (w 0x1e9446287a28b63 0x18941df856b0322 0x145446c84a30c82 0x155c230855b0316) (w 0x15142d185b118a2 0xe8a0c5c5090186 0x3240a684a3001a 0x3144310864d05ae))) (q (q (w 0x14241ef818b0b62 0x138416b80c68193 0x19343d585091556 0x3892063c0c90a12) (w 0xa7401b805f0516 0x1eaa064c1330272 0x5cc730414d8022 0xb5e0318cf28317)) (q (w 0xe8e3d381790ed9 0x1eaa1dfc0c30299 0x18943d644619b96 0x145630c87b489c3) (w 0x1ed22a2c4e1077e 0x372c3da45a3896a 0x2aaa2dac7ab0022 0x16f625283ff01fa))))) (q (q (q (q (w 0x1972270c5b509c1 0x174e2dd85b59cc6 0x138631285b109c1 0x7922f2c6170f69) (w 0x176a0d9c1b31636 0x1e3c3b587991552 0x19a6179819a8c8b 0x11bc38e829d0d92)) (q (w 0x11fc1b1835f0c1e 0x19ae20289830906 0x1a362558531178d 0x406080808f0291) (w 0x15aa352c02d0ad5 0x4043528149004e 0x36b4533811f0236 0x40628884ad030e))) (q (q (w 0xf841fbc3f70c91 0x156c2968d091b36 0x1a9633e8187095a 0xb8443341018202) (w 0x14c461281008d4f 0x61c33e850f125e 0x3092080c6a5095a 0xa2449786a58a62)) (q (w 0x29fc1aa864d0482 0x40478a8303148a 0x40633e84ad030e 0x2b4c22e8cbb0129) (w 0xc1455683ad1892 0x20c1ad83590292 0x9060c3867d0502 0x9c41ac824b11ed)))) (q (q (q (w 0xa260c381010cfa 0xa2423486371b35 0x19f408084ad0482 0x14441fb8d9a8513) (w 0x31a144c67d0512 0x2ab454343ad8a5a 0xf840c3867d095a 0x12b433e83ad0512)) (q (w 0x2b1c2ce864a8513 0x21cc3f287710fde 0x1ed418784a30206 0x14dc563876e87ef) (w 0xcd41fb87dd0faa 0x90439e861709c2 0x4041ad824f06aa 0x106c325859d14ca))) (q (q (w 0xa2429881870abe 0x906556867d095a 0xb4138824503d5 0x3c120807d1a2a) (w 0x106c251811f0236 0x40414485310abe 0x40633e84ad030e 0x1a3425683ad1ee5)) (q (w 0x40633e81870202 0x1a340f5c3ad07c1 0x358c1e7424194be 0x3c65983e10a62) (w 0x19f425583ad172a 0x19f42888f12848b 0x264443c4245848a 0x2409042898d1a)))))))) (q (q (q (q (q (q (q (w 0xbc417c8b148243 0x148c2e0866087ef 0x4dc00a813288bb 0x18de12c8b968a6f) (w 0xf84485850d0911 0x1abe17a8f528d57 0x24e235ccb2d068d 0x14dc09b82910072)) (q (w 0x2bd435c82bb057e 0x1fa406187e68daf 0x1be600d87f88db7 0x169a220c4410bb5) (w 0x18d22d3c6e70e96 0x184c41145db8a42 0x13ec58c8ca88dff 0x1c9e3178c9c8e27))) (q (q (w 0x213a396c2eb0681 0x15ba397c4730a4a 0xa740c8860903de 0x29ba0f7c2eb0546) (w 0x4440c473181ba 0xbac14d47338186 0xe4438886e08eaf 0x5861f581608ec3)) (q (w 0x14a23b3c5e914a9 0x3b4575476b9126 0x39d23b7c28b01b2 0xe2c2c147bb81b2) (w 0x11c423f47bd837e 0x38da3e4c0d90f83 0x2f0451d47cf8d02 0x11fa3e8c5bb18a6)))) (q (q (q (w 0x181432d47d5936e 0x9aa3edc57f081a 0xc6c5b247dd9642 0x15fc5d2857c8fc3) (w 0x21c63418ab490cf 0x156e29685070ab5 0x27f243fc5010fa9 0x38c34e488189c6)) (q (w 0x162c54c40d381a6 0x224e25c84889123 0x226e17b80dd13fd 0x228e2398e350935) (w 0x22ae21e851b0a8d 0x127a44fc187113d 0x165c42148b18c0e 0x2326236847c9177))) (q (q (w 0x2982468c91b1279 0x18f246ece7f0b82 0x23ae3738c9b05f2 0x23c634284651ba9) (w 0x1a4a47bc0f70919 0x25f415048ff81a2 0x2416279884c8543 0x15c33349138186)) (q (w 0x13dc2a7466780be 0x361a494c4351237 0x3ab249bc8cb1f0a 0x994396495b8062) (w 0x258e28f84a08e5b 0x4da4b6c06916f5 0x3b824bbc057007a 0x156c1f0497d8a1a))))) (q (q (q (q (w 0xd222adca6512fa 0x276a4c8c215041a 0xbdc15149b180ae 0x1cc1e549b781ba) (w 0x10346db439f873e 0xbe42d086428797 0x1d5e14587569383 0x111a4e3c5991c05)) (q (w 0x111e2a7854b0812 0x268e0ba84fb1345 0x276e38e826d16d9 0x14c0ed8a010281) (w 0x27761f283688283 0x277e17881730691 0x279e477835d03dd 0x23da4f4c1710a99))) (q (q (w 0x115449f48f786e6 0x11561ba8ebd07a2 0xa8a49fc0f30915 0x2efa4f5c209040e) (w 0x216c2a74a0185e2 0xf7c28b485b89e6 0x107423543df87b6 0x11ae0628cd6883b)) (q (w 0x24f2509c377186d 0x272457c8af06e2 0x92c102409d849a 0x3f600480fc8497) (w 0x180c30082270495 0x33342ae424b85aa 0x160c0d787d0849b 0x156e252855a9433)))) (q (q (q (w 0x17762fc82770bb9 0x77a514c1830169 0x31842af4a2f8522 0x29361338dd8946b) (w 0x17c22eec5dd0c05 0x29fa52ec59704ba 0x151a52fc277155a 0x109c04e44318862)) (q (w 0x17c02b8696813b 0x11c40ef82bc884f 0x1c1c52a4a658c1e 0x29b62dd8e5494cf) (w 0x2eb2036c43d00d9 0x19ec52f4a71966a 0x11fc00f894e94bf 0x3d2c0074a8388fa))) (q (q (w 0x21be4378ece950f 0x197a4e6c35f1399 0x103c1da4a999de6 0x2a7e291842b0cb6) (w 0xed41de803b0729 0x148c2158546872b 0x2a9611280949543 0x3972563c17d177d)) (q (w 0x2ac2564c2870d0a 0x3407e4ab181ee 0x2bfe383836881fb 0xee2581cb85167d) (w 0x174a4eec3bb13ba 0x38447f4b09862e 0x101e203841091ff 0x87616a821d1ec1)))))) (q (q (q (q (q (w 0x104623984750fad 0x1f5e63286090d5d 0x279407080171189 0x2c3606e879293cb) (w 0x128424d860b11c5 0x27c64f889f691c7 0x27de03485990771 0xde60d583790ad9)) (q (w 0x1eb22b6c2651461 0xc1c1554a318036 0x26cc4a541a98352 0x30c3c943079496) (w 0x16c43d5494b8f22 0x2c861788ae6962b 0xeba593ccd90f5d 0x28844094b2d8e96))) (q (q (w 0x22ec4084a21900e 0x1eaa3e5cbe50f96 0x3943d548bb8036 0x20743208abe966f) (w 0x104c267892c957f 0x197c32e82310bc6 0x18ac5da83f10682 0x277a32fc2eb1232)) (q (w 0xfa446949df84c6 0xd241a18643045e 0x27ca59fcbfd1666 0x1a9201cc03b0072) (w 0x37467946a58312 0x2b8c5ee869693e7 0x159c4de8c3a9687 0x182449049bd8b52)))) (q (q (q (w 0x1ab41f8892a968b 0x133c31589190c7a 0x215c209862b0c7e 0x183c59e46ad9566) (w 0xaec74182bc9257 0x254c1b089be969b 0x294c37281610d3a 0x83431e43618b8e)) (q (w 0x2a24dfc2ef0682 0xd8424b82910aee 0x215c57984450a4a 0xd82054ce6b070e) (w 0x19646f0884f08e6 0xe1c73580a90636 0x254c1f48cde8153 0x8ec530436182c2))) (q (q (w 0x35d47a4449790ae 0x239619688e48aef 0x3eb2444c3011111 0x12e46314af38a1a) (w 0xc1e196830696a3 0x92a193c591064d 0xba47c9424b843a 0x2d7e33d886c865b)) (q (w 0x22ba5b6c58f14ad 0xe044b148af8972 0x25b62c8896c92c7 0x1ae2516c0d11459) (w 0x162c46146b9862a 0x115604084549187 0x1d9a333c0690ccd 0x165c36845e78bce))))) (q (q (q (q (w 0x204c2c6883e8da3 0x1a1453a878e8ecf 0x91c3cb82cf0b1a 0x230418089b31332) (w 0x744543499999e2 0x1f942c687ec83a3 0x13472183cc950f 0x52422a80cd001e)) (q (w 0x30c04481471b76 0x6c79f81870982 0x2e1e044872a88ab 0x20fa2fec5fd001d) (w 0x34e44294b978b0e 0x7b447289990396 0xa94460820500a6 0x694678872b1112))) (q (q (w 0x17f43ad80cd018a 0x1caa062c4550036 0x1ec2062c0c50102 0x35ec3f845fd92f2) (w 0x115451980c30f3a 0x190606284550c82 0x2afc2c38aaf107d 0x30c00d84790b9e)) (q (w 0x314320862308da 0x1a3a062ce8508aa 0x11f4321845587da 0x173e17880e90a02) (w 0xd7423d897f11d1 0x2e5c422464185d6 0x26a431187f08d1f 0x1cae40182e901d6)))) (q (q (q (w 0xdfc24f81031a95 0x33423e835d079a 0x13042368a330a02 0x7423adce850112) (w 0x1cac3ef81a51932 0x31400d875b0d1e 0x1eda062ce850186 0x1a3e52081d18186)) (q (w 0x31634780c50f09 0x1b0e34281870d85 0x149c395c5011505 0x11b419d475b8a4a) (w 0x37f42ce85668677 0x11b474b85711f42 0x1cae292872a8fbf 0xe9c19d835d0fbe))) (q (q (w 0x11b474b862b1cae 0x1cae236872a8677 0xcee061833b0f6d 0x3a8c6fe8ba916f1) (w 0xf5623683d509d6 0x11f219dc33b1449 0x30c191835d014e 0x2a0a053c0c508da)) (q (w 0x1ec23efce571d2e 0x214e3d088458b1e 0xcec3c2801b014e 0x395c293872a91cb) (w 0x1e940e8862b1a4e 0x23961d387b911ca 0x1efc3778aaf0fa5 0x1bbe3c687fd0b1e))))))) (q (q (q (q (q (q (w 0x2abc1028cf10f11 0x9cc14186030b5a 0x1b0c3cb858f0f0e 0x9ce297866d08be) (w 0x291c06b88750b9d 0x1e261d385cf88da 0x1e5c04488db1d8d 0x9cc37781a50f12)) (q (w 0x2394336852f1482 0x6c23680c50676 0xe9c2e787c68f13 0x34644ef877c8f7f) (w 0x1f4e2c787970982 0x1f643a282b313cd 0x1e242e7801b0b36 0x9cc37787d30f7e))) (q (q (w 0xe9c236801b1482 0x314336833b0bbe 0x1e940e888e50a5e 0x3a5c3958fa084e7) (w 0x11b4420862b1cae 0xace266833b074e 0xe9c3158e570eb5 0x15cc530459b88da)) (q (w 0x11b400d859b0ae7 0x30c3db87b90566 0x1e12139c2730c3e 0xdfc45a42b38d1e) (w 0x1464271849b08fa 0x1a140c386c306d6 0x14040e8459b88da 0xd7419187a08b9f)))) (q (q (q (w 0x31423685cf08fa 0xc8e00d858f0566 0x1f7a053c0a70565 0x1f4c3368da10c56) (w 0x11b400d85190b9e 0x29c3e382b3024e 0x177c1ea833b0646 0x29e0e883a7018a)) (q (w 0xf8427e84051f41 0x3c0c1ae836d08fa 0xf54053849b06fe 0x3142ef83a708da) (w 0xc8c15981d104e6 0x29c2cd87fc814f 0x31419d82b30646 0x186c0ac87b0814f))) (q (q (w 0x1eda062c01b014e 0x56623680c3155e 0x1842139c5930f65 0xc2400d42b39b72) (w 0x1d6476c8a988647 0x254c65f85a48677 0x364656826d0e96 0x36a21b6c62b01da)) (q (w 0x13ac4f082b3017e 0x11b4477847f0756 0x22a21d5c01b1cae 0x29c3d4846d167a) (w 0x3a5c31583aa8b37 0x3143dc43ab88da 0xeac1b687a2818b 0x15c42ef847915f6))))) (q (q (q (q (w 0x18ac72b846d1d2e 0x166c00d85990f42 0x1ea406280a70646 0x3c3c19d40c5814e) (w 0x30c06287b68647 0x1ea400d858d0f62 0x84c4a240c5814e 0x23aa19dc2f51c12)) (q (w 0x18fa1b6c3d90c56 0x133c31f43ab89e6 0x10d472444cf8c5a 0x1fdc06287f88b37) (w 0x2cbc0f045cf9002 0x1784205898e8ddf 0x29842a38a530476 0x47c007472b90ae))) (q (q (w 0xb1c16282ba8e8b 0x26241e5849c858f 0x34c0c043cb821a 0x206a0c0cbdd10d2) (w 0x1fb23adc0c30022 0x30043b547898c4a 0x1f1e2068e948f7f 0x1f4e0ad815d1231)) (q (w 0x1f66205840914c1 0x16a43b4867b042d 0x85e0aa8bd90506 0x1da6119823b0b05) (w 0xa2c15d8a8b0539 0x22d60dc8b0890eb 0x141c5fb48db8b16 0x33c446081ec91cb)))) (q (q (q (w 0x15ec26c41a5834a 0x23be1f2894e91d7 0x3cb2268cbab09a1 0x1a824bcc10d0a42) (w 0x464507497f832e 0xdc01c49998fe2 0x251445288c48073 0x1a845b982dc914b)) (q (w 0x141c60a49df8d2e 0x14845f08dee93c3 0x11c46d449e7870e 0x283e241847f08de) (w 0x291e08f84b11909 0x2f345238d4f001d 0x2c1470c4a838962 0x2abe27b863a9517))) (q (q (w 0xf6465386bb1765 0x2afe307846f08e2 0x2bee0998cf70271 0x146c1ec8ae11235) (w 0x246248dce390a3e 0x139c7b4854b02a6 0x148424b41538a42 0x109c7bf83ba95c3)) (q (w 0x172c3a787510dea 0x245e0c189169613 0x1c624fcc9f90575 0x5dc6764b2f89ee) (w 0x232627988c8967b 0x1532596c6e71659 0x16946fe4b798856 0x38225cbc74b07b2)))))) (q (q (q (q (q (w 0x16645a94ba59322 0x2ea627d8c0696a7 0x2cfc2a74bad887a 0x2efe2818642967f) (w 0x13dc2a383e90c75 0x173629f85cc9783 0x2e5a5e1c08119f1 0x11c45d94bc58dce)) (q (w 0x168452e4bc78c1e 0x2f8628e8c9a979f 0x163c6fb8b7d057d 0x7525bec3170372) (w 0x17c1de4be5808e 0x283c0848e8697d7 0x17bc10687dc97db 0x373467d47dd8bd6))) (q (q (w 0x102c6534bf5821a 0x26a442e865b05e6 0x120c303846f07ca 0x13d42a380eb12b2) (w 0x2ff607782a68817 0x2b4c05983f90129 0xd62059c1ff04ea 0x7fe3408355151a)) (q (w 0x298a13ac1b10ddd 0x296c3d143f98a6a 0x227e297889e8ddf 0x26cc3d14a638a0e) (w 0x2a36206857c9367 0x264a569ccf10f45 0x2d1432e499387d6 0x1eda5a2c3170372)))) (q (q (q (w 0x4145d74c078022 0x30667138b02982f 0xb4a60fc6970da1 0xb4e31982910636) (w 0x2c42495c92b15b1 0x30645ac80db15b6 0xab260cc06902e2 0x13d441042ad890e)) (q (w 0x23d633c88f4890f 0x265a612c17d0691 0x197420988d31d82 0x27145244c3790ae) (w 0x4ee09d8ab0938b 0x1ea2517c293145d 0x3bba3e7c7b30f9e 0xd6a524c7af1aa6))) (q (q (w 0x1ee2181c30314be 0x7fc1878a5b1492 0x12fc25786810606 0x25a20ffc7a9176e) (w 0x7fc3d94a498af6 0x3e6436d41ff8f46 0x1eb43dc88570f6e 0xc3c525832b1aa6)) (q (w 0x194c6a9866094b7 0x21943d54c3f861e 0x354c19787ad12ce 0x13cc2a4486599b2) (w 0x36cc1924549902e 0x33644328549061e 0x1edc2fd85b9187e 0x118c52d8305044e))))) (q (q (q (q (w 0xd641ad824b0852 0x2edc25786811772 0xca47bb87ac8497 0x3946894325861e) (w 0x14840bd8b8e8653 0xca619488170eee 0x3943098cef105d 0xbf43db83290dfe)) (q (w 0xa1c192835505b2 0x1a045dc824b04fe 0x1eda125cbb7095e 0xb460d43258b62) (w 0x12e41b8890d124e 0x7fc12587b28653 0x7fe3e787850f52 0x23f45e480491901))) (q (q (w 0x117c30a8b5108be 0x1eaa125ca59097e 0x43452c851910b2 0x185c3d686810496) (w 0x7fc3c287cd0f5e 0x7fe3d487cf0f66 0x1eb2098c2970261 0x394519424b8c2e)) (q (w 0xca43db824b0f56 0x4c63d48131052e 0x32f44128a411031 0x180c0ce85fa8653) (w 0x2ee44388328833b 0x41a194c6810c2e 0xa0c301819d078a 0xca43db86150b52)))) (q (q (q (w 0x1ea409886290ca6 0x30c41141078d02 0x20e2098c6131196 0x21c4417882313ae) (w 0x185c5dc81310f6e 0x1ea408386130d02 0x1eda083c7cf0f0a 0x252c443879f0e76)) (q (w 0x2edc30987930f22 0x189c3c786171772 0x1edc0b58a410d02 0x4c63408bb90f56) (w 0x138c4118a151031 0x184c09888d90186 0x1e8c3408bb91586 0x1f3c0ff87a902d6))) (q (q (w 0x41e3d9824b020e 0x1994462812b03c5 0x272418d81050212 0x8f2098c1b91292) (w 0x8d42e381bd135a 0x2c1c11e41ff863a 0xc7411a85c7037a 0x44061881c846b)) (q (w 0xca61718b16847b 0x3be2257c3ed174d 0xa2c43982bd0466 0x8e628682388a93) (w 0x2a9a2dcc39b078d 0x4246f14665819e 0x11c4237801907ca 0x2534099854f0272))))))))) (q (q (q (q (q (q (q (q (w 0x13d406f89d11376 0x10242a746ff82e2 0x69627881a48e77 0x281417b84fb13f9) (w 0x1dde487814289e3 0x120c0cb8993174d 0x181c663863b1306 0x1f3e55184f30c1e)) (q (w 0xf22432c28f1bb9 0xf22443c04f008e 0x221c1608045009a 0x221e1418bc2809b) (w 0x1eaa465c2f71c11 0x6444db48fd818a 0x237a2d5c5ab1377 0xf6c00480810c46))) (q (q (w 0x16ac3db408186de 0x29c3c945ab89c2 0x1fc64040a78f22 0x334a1b7c36f0982) (w 0x205c3e1877901be 0xea40b5818911fa 0x20405385ab0f46 0x206312836f08be)) (q (w 0x36c429d861b0749 0x2042598af30a1a 0x117c34283db07ba 0x3202040c6250012) (w 0xf842838491004a 0x3bfa053c3730966 0xd2c0e9436f8732 0x1b0c2af812314ea)))) (q (q (q (w 0x117c3428bc90846 0x29c1b788870012 0x12cc5cd84b306e6 0x31441140a788be) (w 0x23f43d64123905e 0x189404080a703a7 0x36943d540818f66 0xdc42598efe814f)) (q (w 0x117c342855f0842 0x114160434b8966 0xe6c0454045808e 0x117c1b88753078e) (w 0xdbe0c481270966 0xa0c53a81dd1945 0x12cc22f868506de 0x74c1f0834b07c2))) (q (q (w 0xd2e29e825283bb 0xc3c31f82d906a9 0x1dda1b7c62b10ae 0xdbc3ce89991d3e) (w 0x34342af84e30a32 0x138415787b90696 0x774259845f0d0a 0x74c47281d30c3e)) (q (w 0x20631280810f66 0x14ea0eec4b30471 0xf6c3428af30c3e 0x20431281d307ba) (w 0xa8a040c7a90f66 0xbd470482398426 0xdbe07287ce8697 0x3a0d2c1a5119d))))) (q (q (q (q (w 0x1caa1b9c93f12b6 0xb940a989531782 0x13ec315891905f2 0x215c56e891882a7) (w 0x5ac66c82870733 0x194c6a984fb0a96 0xa1e3db87b30c4a 0x1eba1cdc4e3091d)) (q (w 0x1ee2143c081050e 0x54414383dd8c3e 0x3a0a8c7b30f46 0x1d6c4134025804a) (w 0x10863998824850f 0x54414b85a91435 0x12463d98f4d060a 0x71c63d89510319))) (q (q (w 0x3d345568491111e 0x1ecc33d87a90102 0x12463658856838f 0x14ee14e80d11b39) (w 0x20922d5c6411371 0x3ce2320c7ab0186 0xbbc37346c39706 0x1dde57d891a8e57)) (q (w 0x5245ed811910a9 0x30c76a47c38286 0x30c4bd87b68f9f 0x221e07982aa90ab) (w 0x2c82447c51b1f0d 0xc446a148df82de 0x4441c484a0927f 0x254627385468223)))) (q (q (q (w 0x27fa4adce050f65 0x16ae27982eb0b56 0xa7c3b7c03d0edd 0xa2c18b8c6912aa) (w 0xaec3b782b89333 0x28bc15f476f8516 0xa2c0ec49d18576 0x1e8a4ebc2eb03b3)) (q (w 0x339c51f42a7854e 0xc5c4eb49fd9486 0x76456c8f0093af 0x18c43b541d98516) (w 0x1fdc06187f89437 0x2d6c59c8938945f 0xc5c5ab8fc115ea 0x1dfe6aa877e9467))) (q (q (w 0x29064fa81090595 0x21f2521c5c11935 0x24bc2b04a5985d2 0x296e0c486a51ada) (w 0x329a553c1070fe9 0xbdc31e4add86be 0xbd4269863c962f 0x2ce627486e089a7)) (q (w 0x1fb43f78a850fe5 0x146430986150c32 0x382c3d84b518f6e 0x2a143fe4b9b8c2a) (w 0x1edc43886151736 0x1ee45a887a90a32 0x57414e4b9b8c26 0xbc41458a011232)))))) (q (q (q (q (q (w 0x1a8e35187a2974f 0x2e6c3ff8c2d108d 0x184c3d4887116a2 0x1e9a5a8c7b70a32) (w 0x2ad43d4487190e2 0x1ea45618b510cea 0x1ea431c88ae956b 0x5a25a8c5df115f)) (q (w 0x19d428780c715e6 0x2ad45a880c78f6e 0x252a0b4c7a9097e 0x2bce33a8cfd0c2e) (w 0x37a43db8e0b0f99 0x1ea20b4c16915e6 0x1e620b4c16910e2 0x12fc0b4895b14d2))) (q (q (w 0x5a630987b90f52 0x1fb24adce0b0f49 0x39430a895b1352 0x26a43f74af385d6) (w 0x5a417580e515e6 0x138c34c4af39de2 0x19fc22f85570546 0x18ac175861915e6)) (q (w 0x1ea425f8ab50f6e 0x1a660b480e51de2 0x186430b8a590db5 0x1ea443881690d32) (w 0x5a63d587a90d46 0x1ea425f8a69115e 0x12fc55a8169018e 0x30c75f40c78f52)))) (q (q (q (w 0x1a6625a8a6882d3 0x1232351c52113a5 0x33246ce48af86f6 0x18fc4d4860701aa) (w 0x274e14582f7198e 0x10be217851f0a8d 0x3b424e9c4fb13a5 0x38409a4ab5998e)) (q (w 0x3ec41aa4af380be 0xb6407d4b5186b2 0x1f6429185469737 0x149c18e836c9787) (w 0x298455987e11c9e 0x17ba5e4c62b1aca 0x254a58ec5c3163a 0x13cc1b083ab16d2))) (q (q (w 0x2da6291851d0c56 0x394a4dec9bd16bd 0x133c2954b5f974a 0x21be18b886e8a57) (w 0x2de222dc45b11e9 0xbac4ff48f58a3e 0x306e273854a974b 0x17ba61fc60f09a5)) (q (w 0x14ea624c5c31636 0x288c1718c4d851a 0x3a6c1a34c518c56 0xe1c2c6843898ab) (w 0x31661098a9c8873 0x316e0b780dd1ee1 0x317e4c984370779 0x104415980bf093d))))) (q (q (q (q (w 0xec41d986970ed2 0x3b0462486d11c9e 0x106431585990b86 0xdb21d9c06100b2) (w 0xecc64d89530a06 0x2fc6ef43b38832 0x2f3c37286e10d3a 0x18d424b849d0762)) (q (w 0xecc23985250936 0xece03080590c56 0x1e8a0cfc19f0f45 0xaa43d142a5854a) (w 0xbee17d87a28553 0x1e8a180c3010f45 0x3bc3d142ab8556 0x3ce07987a281df))) (q (q (w 0x1e8a07ac0f50f45 0xa5c18641a38346 0xbfe17f87a2861b 0x6b20d5c1ab0f45) (w 0x29e43d141ad852e 0x1b4656087a28823 0x1e8a522ca450f45 0x28fc3d149419282)) (q (w 0x222e44587a2947f 0x1e8a53ccabd0f45 0x2dd43d14abd9682 0x235646a87a29583) (w 0x1e8a46cc8d90f45 0x315c3d14b41982a 0x305666a87a296eb 0x1e8a43bc8770f45)))) (q (q (q (w 0x32543d14c57999e 0x21ee43d87a298c7 0x1e8a634cc7f0f45 0x34a43d14c6d9a9e) (w 0x2f365e687a298e3 0x1e8a515ca2b0f45 0x1cf43d148cf919e 0xea61d487a28e7b)) (q (w 0x1e8a608cc110f45 0xa5c51e499f933e 0x26364c687a2947b 0x1e8a639cfa30f45) (w 0x22243d14c779b8e 0x293e52787a29113 0x38f25f3cbe70f45 0xa5c7864c7b852e))) (q (q (w 0x16f614b85bc98fb 0x1e8a5cecb9d0f45 0xde43d14307860e 0x27c64f887a286f3) (w 0x3f20d4c1a90f45 0x27843d140fd852e 0x278654187a2852f 0x1e8a0d2c1a50f45)) (q (w 0xab43d143038606 0x221e44387a2855b 0x1e8a1b9c3730f45 0x2e1c3d14a8397fa) (w 0x27f64fe87a2970f 0x12023d1cb0b0f45 0x6400b895d92ba 0x207c30a881a8033))))))) (q (q (q (q (q (q (w 0x287e1458a1e9617 0x3ad25fec0df17d9 0x104c3b54c7f8212 0x3206315865d10ae) (w 0xeea460cad31181 0x4d2642c7d90f8e 0xe1434e4c8795b6 0x1c9c2f486e50776)) (q (w 0x322631f86430c5e 0x23e607688f90545 0x322e4a98cbf132d 0x4da647c06513e5) (w 0x3e2c70b4c918fa6 0x2332649c28b057a 0xc6c64948cd81c2 0x324e0cb81931292))) (q (q (w 0x14d419786711469 0xb1458d8e3e865f 0x38246cf85ed1c6a 0x18ac7278a611566) (w 0x2c2c0618826946b 0x137e26f814e992b 0x27c264bc4a5123d 0x2e741e383d10092)) (q (w 0x32765ac88109933 0x2f32395c2df0e55 0x3dc5064ca3830e 0x31e47458e52941b) (w 0x381a654c1770e32 0x1b845ee8697160a 0x3f0457183131ca6 0x2c160bb8c791d16)))) (q (q (q (w 0x141c1f0846b10f1 0x92235ca110a1a 0xdc448683c91ac6 0xf846598b950a62) (w 0x284428685070956 0xc2c250402588d6 0x2fd46c9430b993e 0x359c32c830a8793)) (q (w 0x3a3407d430b821a 0x8a41bc809288d7 0xaac01981830602 0x6ac5e6807f06ea) (w 0x24e17b8a8e8067 0x8545298ca71565 0x8a648c89530a3a 0x1c721bac1830ddd))) (q (q (w 0x38409486971ae2 0x1ebc27087a486f3 0x22fa508c31d0f6e 0x183c23882bd14e2) (w 0x2e560c98f1c917f 0x11fc24183ed157d 0x2d4633d8b50979b 0x123401682230359)) (q (w 0x1692016c56b0ace 0x2d544694bf587e2 0x32b621d856e98f3 0x9de337827706a5) (w 0xaa265bc3170b69 0x1a047cd4cbb819a 0x22fe30588be997f 0x330611b823b1291))))) (q (q (q (q (w 0x18fc663862f1841 0x95466085ee8c5f 0xa4c08a4ccd8b2a 0x2cac49082bf007e) (w 0x263c35a81b90b1e 0x38ea667c3170dc2 0x30625fac1f917ea 0x182431e4c198b32)) (q (w 0x336e27d864299ab 0x337617b84fb13fd 0x2c0266fc4431b85 0x27b449e444f889e) (w 0x22741fa83710836 0x320c0078077079a 0xf441b884bb11ee 0xdc4641800f00ee))) (q (q (w 0xf42580c4bb11ee 0x33642a743d19796 0x10a427187af1797 0x23dc1e8846308be) (w 0x12ec580889d1906 0x27cc3ce43d186e2 0x246441c44bb8f02 0x1dec4f98794913b)) (q (w 0x2c067e6854e91ef 0xf4425d83d109e2 0xf8428588f700a6 0xfd422f8463089a) (w 0xf341e380530852 0xf1e27183d106e2 0x188c4628cdd0fe1 0x249c0c8890d019a)))) (q (q (q (w 0x124c00883df074a 0x4e21fac53d078e 0x337225dc54f122a 0x312c0b2450b819a) (w 0x12ea0b2cc7506e2 0x5943ce84bb82e2 0xdc466b80cd0a16 0x1e4a285c4e307a2)) (q (w 0xfd42858b0d0976 0xfd627183d106e2 0x249a25dc50f0841 0xf4441b87951376) (w 0x4e225dc3f50976 0x108c30086850746 0x6b41f0808703d2 0x24340138223019a))) (q (q (w 0x117c1b8856b0ace 0x1d4c029850d11ca 0xf443c283c70976 0x18ac2ce8b16835b) (w 0xdc430e88390ace 0x940b28837004a 0x212a0d6c3f5035a 0x18744248835197a)) (q (w 0x6b40b280250c2e 0x6b60d687b482cb 0xdc41d380c70059 0x16a433985f8805b) (w 0xf04211802d07be 0x6b430a8eb1074a 0xb61b883c702ca 0xf4401680fd1219)))))) (q (q (q (q (q (w 0x16e2016c3710912 0x3a063c3e1089a 0x3f61b8802d173a 0x3f406384570145) (w 0x31e016898d06e2 0x1f1207ecb010f29 0x3f45e5877b05ae 0x33447283d10852)) (q (w 0x28c23184e3121a 0x12245ce898d001e 0x5960638371005a 0x6b64b389e30fd1) (w 0x59465685f703e5 0x3c0518049009e 0xdc40168b9d131a 0x5b466c877a8093))) (q (q (w 0x14c21480fd0272 0x23941e88049079a 0x1224271890d019a 0x31c00780a308c6) (w 0xdc40168b9d131a 0x1e140bd876c805b 0x28e1e8854f0093 0x12623183d10091)) (q (w 0x138c24780cd1ebd 0x118c05180490f0a 0x10ea024c3d10852 0xe6a051c049197a) (w 0x7bc063ca8f019a 0xa8a07ec37105d6 0xcac45640c7818e 0x31c16c87a70cde)))) (q (q (q (w 0x6441b886e301fa 0x28c3dc80490876 0x15bc2fb81f48147 0xdc402483c50146) (w 0xdc435e4049805a 0x1ebc02487b70147 0x1eba024c02d0966 0x24b2063c02d0966)) (q (w 0x25a426c87c70af6 0xc7427b84e719f6 0x4342908c3312a6 0x16a42ce85df0f6e) (w 0x59627d895281fb 0x167406380fd0f3a 0x20b207ec3d10b52 0xb425380fd02ca))) (q (q (w 0x3f62d4859d018e 0x33ec4b488eb1bad 0x7a60708521021a 0x6e40f18ee50b01) (w 0x163c0dc83c883df 0x3f42b34223821a 0x7bc3d840fd86e2 0x214c3d0804906e2)) (q (w 0xf2c557883e8093 0x262415e888f0af2 0x182c302860d021a 0x139c69a8e3e83df) (w 0x18ec31e81e109ee 0x1e740dc885104ea 0x7bc3c387971a5a 0x182c66485670b3a))))) (q (q (q (q (w 0xe9c024860d0c0a 0x441e880c706e2 0x1240c889268093 0x129c3d680fd144a) (w 0x1d5c21d4049805a 0x129c3d641ef8322 0x7bc55a42d7805a 0x10ec14581910536)) (q (w 0xb9c47f8eba83df 0x7bc41f8baf037e 0xb1430d848f09c6 0x36cc4b5829b0466) (w 0x231406680d101c2 0x3f43dc81910022 0x124493843b0516 0x1e7207ec2d7021a))) (q (q (w 0x249c21d80fd13a6 0x1240eb82d70022 0x1eb2024c0c707a2 0x1243d240fd8022) (w 0x75e6da87b88093 0x1ee40b2c59d02c9 0x31c1b8861f0ace 0x12605187b70092)) (q (w 0xb601684b90f6a 0x113a051c0f3001d 0x21ec051407380e6 0x2f7428940a399ae) (w 0x1362063c91b15f6 0x37c414f41ef8a42 0x14840a942d783b6 0x1260248bd882a7)))) (q (q (q (w 0xc7a1cdcb5f0685 0x11cc380849d021a 0x1a82191c92d0646 0x10fc26243a38076) (w 0x8345ab8c78874b 0x9a41a484f709ce 0xbac48c8bb502fa 0x147460d420d8c56)) (q (w 0xf166598c988783 0x3db21e3c0411b01 0x8541a043c985b6 0x2e021a0c2610bda) (w 0x10f47bd43cb8a02 0xd740c8895c87bf 0xfd607285670ad2 0x398a211c0e50edd))) (q (q (w 0x11362dd8c491ab2 0x113e1af84350769 0x283c4cb815b0b35 0x2da44a9838b042a) (w 0x147429184f30756 0x219a0adc62b0b1a 0x197436e86050e1e 0x8b4731445796ca)) (q (w 0x171c559422d9636 0x11bc1af8bf28977 0x11fc24180210336 0x21ca262c0e5134a) (w 0x37e226cc949007a 0xe54238803b01da 0x2734227848315ae 0x283a227c43d06be)))))))) (q (q (q (q (q (q (q (w 0x329c5e3450b8f76 0x11bc37a86b30dfe 0x15be62081d08a1b 0x183c23f84e311b1) (w 0x13843c5867d0572 0x17de2cc8f548b73 0x532120c4ab0481 0x2c522fcc7ad0b62)) (q (w 0x1e6a31ec78507a2 0x94c12046bd8c2e 0x90633e853d0c7a 0x32e06582fd029d) (w 0x53e33e84ab03d5 0x4ba005c00b0241 0xf0c06e83cf00a6 0x48404583ce8243))) (q (q (w 0x5ac0058245001a 0x21e434686a50206 0x16cc0a783970896 0x904093867d055e) (w 0x21843d5400b8956 0x19f432582d91d1a 0x2c5400580250482 0x6b4272400b9a2e)) (q (w 0x6b4099400d855e 0x34240b582af0a62 0x128a045c67d0a1e 0x341ff812198fa) (w 0x3eac04585570836 0x33433e850f1a12 0x168c006c50f0916 0x3600684a501fa)))) (q (q (q (w 0x155c245841b0241 0x1e4c29883ff094a 0x346e5879b0022 0x3633e850f1f56) (w 0x22e3c281010bf1 0x22c00686bd1295 0x4860808b148117 0x1ed2045c00d0116)) (q (w 0x135c294412f9bd2 0x1eaa0a7c65d0cc2 0x3ca414e400d801a 0x138c5fe41eb81ca) (w 0x22c202828b03d6 0x1db2006c00d0cfa 0x343d4408b910a 0xeb4355400d8016))) (q (q (w 0x21b20f5c67d094a 0x906006892f0cfa 0x443d6800d03d5 0x287a0f5cdcb0f6a) (w 0x19f4613424585b2 0xe5e0f58791048a 0xf0e1f085090c99 0x19f43c88245072e)) (q (w 0xf0a122c1eb001a 0x218416c800d0cfa 0xb6433e8c27048a 0x7ac3d5824510c2) (w 0x344978f2083d7 0x48609081ea848b 0x9f455580f1015d 0x28341f98469154a))))) (q (q (q (q (w 0x2ab409084b70ac2 0x61c497824505fa 0x19f4006824103d6 0x2fa43d5400d8016) (w 0x16c4090ca79015f 0x23620f5c00d0202 0x3433e87ab0a1e 0x22e04587a8848b)) (q (w 0xbf633e800d11b1 0x341cbce8d14fd 0x68c15543c38cfa 0x191406f813487e7) (w 0x24d420d84a30206 0x19141a281388837 0x106c2af816b126a 0x7ac00587a10f96))) (q (q (w 0x1a942988617048a 0x14441d683c307c2 0x22a1e1c67d05fa 0x1cf40b58785068a) (w 0x14441f086a50786 0x3433e83ad05fa 0x22e00581eb048a 0x19f439e855311b1)) (q (w 0x81217ec08b001a 0x8e1ed80230136 0x26e0f583450489 0x26c50781b70bed) (w 0x1e84122840509c6 0x16e204dc5e505fa 0x345f68a0f036e 0x1e8412284e303d6)))) (q (q (q (w 0x2d449a434585fa 0x6ac0f1809500a6 0x25615581a90322 0x2540dc86210d81) (w 0xd5c1878345019a 0x154c288809b049e 0x19f4746808b0aa2 0x101417e87a10b32)) (q (w 0x914005800d0bca 0xf8400587a903d6 0x19f446c85110a12 0x16c4122400b801a) (w 0x11d4549400b8016 0x2cea006c4d1056e 0x434765408b870e 0xc7457e8948812b))) (q (q (w 0x7ae53981d08137 0x91638e8b2514cd 0x1f642e28527082d 0xd1646787a085fb) (w 0xef41da80150745 0x55c1698cc486af 0x26c4d4894501ce 0xa2c31589190676)) (q (w 0xc5c32f415785ee 0xe8e08289ce85a7 0xf0e18e833b1f65 0x121a1edcb930fcd) (w 0x30c417441789f6 0x3143f4441b9046 0x241a225c7eb0fce 0x2b6c581446989c6)))))) (q (q (q (q (q (w 0x4e40998fbf00be 0x134621d87a0890f 0x135e00584e10fd1 0x2dc2272cacf0bfd) (w 0xf641cd872b1636 0x5fc5c683c10e32 0x148c218417f8c56 0xbec26f8b748737)) (q (w 0x2fa463482a7001e 0xa9c74685168783 0x5140c38d6309ba 0x12a45f4811f17b6) (w 0xfee63486d107f6 0x1b441fd837b0781 0x1e821fdc7ad06f7 0x140438141f583ea))) (q (q (w 0x104416c80290863 0x5243db87ab004e 0x1ebc0c38a79095a 0x13761fd87ad01ea) (w 0x12b40c38c6d001d 0x142604887a089bf 0x2a0c00745118b32 0x32240f3451789ba)) (q (w 0xaa43d089c10322 0x20cc43f80e90122 0x140448c88390dde 0x145c16c89b30456) (w 0x4fc45080530a22 0x1edc05b890118da 0x206400780ef14f2 0xfec3d684dd09be)))) (q (q (q (w 0x185c41a41e7912e 0x1eb426e84df03ce 0x13766a38bc483cf 0x2caa26fc077149d) (w 0x1e8c3d045118b1a 0xc1c3f545178b32 0x154e30d88388aa3 0x1a7458c89c10dc9)) (q (w 0x20cc43f80e901ae 0x140448c88390dde 0x3a344d987b70456 0x64415240d785b2) (w 0x163412781b903c2 0x157c46087a08abf 0x188441880d706a2 0x202c01a86250fd6))) (q (q (w 0x206430b8835148e 0x2b4c444820481af 0x78c27f8e2a8abf 0x3340c88a0f0902) (w 0x2fc30782a7054a 0x14441c182bf0572 0xd42af87a10372 0x20d41878a471016)) (q (w 0xbc155455f8c2e 0x168e31088308ac3 0x291c40585170abe 0x206406b8617106a) (w 0x1d45bd87a08abf 0x144426845b180a6 0x6442d8805106fe 0x9243108831054a))))) (q (q (q (q (w 0xc3c08f855f1246 0x291c405851701ae 0x35c2a88617106a 0x1eb41fd81e7112e) (w 0xcac280889c80a3 0xb6474683010f6e 0x206444b80d700a2 0x1460f383fb0f5a)) (q (w 0xb64066887f0f55 0x3014310884081af 0x1d43d0805310ae 0xc3c12788570fe6) (w 0x35c342835506b6 0x18946b185190a66 0x1edc5ed811f028e 0x17940c38101095a))) (q (q (w 0x99c46e8a0e81af 0x1f943f787710fe6 0x188460287b084cf 0x1d4288c7a100a6) (w 0x93c1cc8a908a2f 0x1eac28082670a2e 0x1e842f280d70f96 0x1c403a85190a66)) (q (w 0x51c3128d63019a 0x12b452387b717b6 0x14430b81870202 0xfec0f38035023e) (w 0x2943c140518f5a 0x13ec2a585470732 0x1e0a06bc24f00e2 0xe64052800f00f6)))) (q (q (q (w 0x79e127854b0a8e 0x79c133c4f30f55 0xe6655883c083cf 0x35e63680d703ce) (w 0x13ec48c84311045 0x9c208802905b2 0x14646b18399001e 0x1e0a013cc6d01ae)) (q (w 0x2464014c8151346 0x104403d82d909f6 0x2c8c0748c8881af 0x26cc58c887f0456) (w 0x13cc59882a705b2 0x3c4118815016e 0x1d042e441e7866a 0x78c13781b90dd2))) (q (q (w 0x1a1c0c8865d0bbe 0xd441ad82ab061e 0x2cc448c8aa105b2 0x18e4313853d066a) (w 0x1ea4583862b049e 0x23c04f81e704ce 0x12a406b813d00a6 0xa9a04fc7a1004e)) (q (w 0xa4133891905b2 0x12a409e809f00e2 0x268c3d44027804e 0x9e01381830eda) (w 0x9a014c2d90549 0x2c6411440278c3a 0x5ac3d8885b0a96 0x13cc63686210736))))))) (q (q (q (q (q (w 0x1db43dc87ab001e 0x2141cc861d0962 0x9c03f84b100ee 0x1ec2013c0510f5a) (w 0x3bc15440778c42 0x1eb4013851080ff 0x1e842c78076804f 0x1f92013c7ad004e)) (q (w 0x2162ca859902a2 0x1e9204fc61d0fe5 0x1eb401380d78c4a 0x12c407a8032804f) (w 0xce3d689010f5a 0x13ec46b89d90945 0x51466c80f501de 0x1eb42588033122e))) (q (q (w 0x3dd2019c02700a2 0x104c1d7832104aa 0x1d1c37e86e5082a 0x1c34e863b0a8e) (w 0x11c4550842b0d22 0x11fc50783630c0e 0x1f5417c82e50906 0x13ec0668335006a)) (q (w 0x21dc31287e500a2 0x2afa042c7ad010a 0x187440a413d9786 0x4541638a6483cf) (w 0x79c1b180070d6e 0x11c42418127006a 0x4f4007821508fe 0x120c1f687ad024e)))) (q (q (q (w 0x11fc303863f042a 0x3340428051135e 0x14427d80ef01ea 0x1e01987a1015e) (w 0x5ac0c18b910a9d 0x4f61bd87aa810b 0x26e4321835d14f9 0xaac127c2d90453)) (q (w 0x47c00784f30356 0x46e09e813f0236 0x153a09fc9c30efd 0x46c0b581831f3e) (w 0xcc003813d09e6 0x1e02887ad004e 0x1e0a013cdc10ee9 0x153c50781751542))) (q (q (w 0xd409f802709ea 0x33407a80ef001e 0x1c3db8a7900a2 0x1c3db8e8d01f6) (w 0xce33d8302804f 0x143415c835f0179 0xf7c2f88a5d0cb2 0x1da01ac60f0a46)) (q (w 0xd44cd8f250b76 0x33415340358c0e 0x1ecc3d2803508fe 0x282c2a387b90f52) (w 0x60c0198e8d0f42 0x14400387b7004e 0x3bc53c40278f5a 0x14427a80268067))))) (q (q (q (q (w 0x2ca013c7ad0c4a 0x2403883330132 0x4843db40098306 0x13d45134035800e) (w 0x5ac0c1846b0f66 0x26f455c409993c2 0x14401a8099004e 0x1edc7468c730f42)) (q (w 0x1eb430e87ad000e 0x9e66c854a800f 0x1eb201ac13f0a9d 0x23b400340998c3a) (w 0x242059c0070876 0x1f403a800f01de 0x2f5a059c0070166 0x3a341f9800f023e))) (q (q (w 0x13d43d540bd8066 0x48627a88068237 0x307208dc6f10235 0x3a09ec3f30e8a) (w 0x3a3409e80f509be 0x60c01a413d8066 0x4f408d813f82d6 0xd666c803484cf)) (q (w 0xa041a88ad30011 0x3d40078e8d006a 0x99c05e86250066 0xd6a004c11b027a) (w 0xb641644033827e 0x1a1c08d88c10066 0x243db86270a7a 0x1c04c80b3170e)))) (w 0x1e3da80510f5a 0x1a004c417004d 0x3c7ad0c2e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,10847144930335655264275),(3,106113140441140),(4,1135023663994380382),(5,139103321989175),(6,17115575196125202663735135928985116676),(8,139102516093015),(9,33852062992223840661471248),(12,3136185197056112009221),(13,66527433515093),(17,62871780409773532097282193),(18,123709488275657),(20,11006353460),(21,13221855373),(22,16174981321),(23,116561655660693),(28,47832446869511),(34,104465886683271),(36,8892366588551562731625),(37,972869339471618183),(38,65289669010055928600780935),(45,8486403099393105141824),(53,2109625640724954896890133483814928),(54,508960090381426753),(55,9371981927318366920809),(57,7969925795479465107591),(59,1761382),(63,90170222338100),(64,8301904128510815764552),(66,524944913268338338224860201033),(69,5192928275054083547768540939870249),(72,11342610484),(73,68725651185700),(74,314470925970277389025424105497),(75,69827377356839),(76,2089046),(77,572024226576769071),(78,16040190086),(79,118209714831414),(81,968391031362994228),(83,14228103221),(84,2576175538225112369901912153579564),(85,237713202851774116047855476780),(87,84122639433780),(93,869299194304921649),(97,16979255381),(98,123703179010133),(99,309519165554809374606010613785),(100,25994598616594405698773012),(101,76472601740340074663542931),(105,1824004580007124998),(107,1761334),(119,84122639949876),(121,117107988783156),(122,84122639835188),(124,414377898989232148),(125,139104395731132),(126,139102583955577),(127,954863736451145863),(128,1139534415212847257),(131,136902150586440),(136,423386198628032519),(137,3837138962656239099909),(144,954873078675644488),(145,9371959417022582866041),(151,983142),(152,38387232159432809629687833),(157,959350843404001413),(160,4381396661448205217491428005158921),(165,1116976278525354005),(166,139096341798996),(167,105785695184723516353790014),(168,7121267437711665987636),(169,69827377766487),(170,1080990367828877417),(171,4686035992508094652434),(172,5839167541),(173,2576175541247722066849163477950537),(176,468425493705203782),(178,130300651741281),(179,1819489987813892140),(180,5839167508),(191,4686035998007196393489),(192,2535516627715366463940708771561497),(197,35737685008401),(206,633902075796053849198336278702),(207,95119098552372),(209,92919806599220),(210,106115154386996),(211,8486403077402872586264),(212,139099831959604),(213,11074052148),(214,117659958190103),(217,38387896246718663948828679),(224,4169432557562009690129),(225,252558206272996199300352745478),(227,9334921796638550655048),(232,8322211925),(233,123709421158521),(235,1144031961485680702),(236,1764730585858719101101665677361156),(238,1013427027905683604),(239,17531453724441157293981700),(243,118210922790984),(244,314466089639593440526574231573),(245,4685909891720541708343),(247,572017632325853206),(250,96768030212136),(251,8522967767039607234585),(254,4648863265240792809516),(255,4685941425712012869679),(257,138551351550127),(261,391858251249393671),(262,4686035998006323879961),(264,1157557610485874752),(267,76473044552275886439604329),(268,436899746759024661),(269,8485894127209840713753),(270,12819341489),(272,76471974546469242857127960),(273,38387859348748908074704921),(276,738659064540209212),(278,4685968447862754123823),(282,572013781216280623),(284,490925348289355796),(286,1139542655241158743),(287,1153054011597119655),(288,9335137992515239993397),(290,18611301549299293467516058235602255888),(293,2039894),(294,633893310382759229058416877628),(295,851270497915863125),(297,106113677393944),(301,51130982113313),(308,572024227247915055),(310,37782363308677425270931460),(313,131949516365897),(314,3837170492802037260324),(315,9408924951217691918511),(317,1315075283132653589),(318,106115355779217),(319,132504104681649),(323,1139537163924217958),(324,77379554458557169306640404),(330,2662693),(331,1013430326977044532),(336,3394583748519789887508),(338,12617809972),(339,12617678900),(340,11007066164),(341,103365100077108),(342,977398229745565748),(345,36876001039406278252265522),(355,33539064520726),(356,139646366089276),(357,14942191480071398768646),(358,1153027620231053345),(359,8855473066865884733464),(360,8855337975369738035254),(361,4686036000755102965813),(363,255031667983396377978766172164),(366,1837530776884461600),(381,106115557187636),(382,4686036001306335371334),(383,139100906020916),(384,106115557072948),(387,106115691372596),(388,131954818097257),(389,8522967780235223162905),(390,1135011022429847605),(401,11601918239147480104742537701976965884848447537177),(402,14362312789),(403,3800421132488487018521),(404,68725651234869),(405,140200686117036),(406,567488191759032366),(407,77077323008157111104757920),(411,2213847997219260760069),(413,572025875844210733),(415,139646366130236),(416,4169459613796336648237),(418,12616892456),(421,572025875709927444),(427,123616502338691271628070930),(432,4686036001855420047430),(434,314470926228392185669124931588),(437,77380144799410671112683673),(438,314474553079719074496963362862),(439,309518863323345474195628040217),(441,8117540287060777156660),(442,9408924951215208538164),(444,16118796218247631296296920847959080966),(455,4058752127208035393543),(458,807168341448901064183173947460),(459,1153060609002577972),(463,8523332621290379026567),(465,1751930493294796804),(466,436900845800923153),(468,8892344059559316553780),(469,563017030140862524),(470,9445872500154771898583),(471,1639371844329447468),(473,2576175541247758888266520236204041),(479,16979533911),(481,14905541237433698803765),(482,68010121106633659432599604),(483,21460573363691889757585447),(484,35738087759892),(485,68727664713793),(488,14295834777),(489,1459209714809741316),(490,4612190471619271630920),(492,224306412503116),(493,9298113876332685008950),(494,1499262),(495,4464621033075992436809),(503,1143997876692230165),(506,129748076765209),(507,567522276753776686),(508,77380661380305078804144288),(511,1139534415213011077),(513,968391028141875336),(515,468430991934496847),(517,4685909895568832258101),(523,138552692973661),(524,572019280922140745),(525,1144053407936053374),(526,8855446084306689687696),(528,1139533865389334624),(529,3173222820734921252885),(531,1787969185918369801),(535,508960090381541455),(540,38387859348748909282779161),(544,508963937396793361),(546,3800421132488084480022),(547,831929559901807477600748306448),(548,4685981960860726591535),(549,7896161326732369723446),(550,4685981958661636489263),(551,153824911881255357140351893032896446406709),(554,4021714505176212094980),(555,21103725755664602350500046195415957548),(556,119860794826897),(557,9335137992517187469517),(558,572019281593229374),(560,139104932864084),(564,121504424476725),(565,139104395730996),(571,14351972260597132320786),(578,1139547611097407701),(579,38386973769907787465433108),(583,120960574890132),(584,314474552378625695109095997484),(587,69827377741871),(599,4132561604457372418052),(605,572025879065509935),(610,227806659780197648862900715545),(611,4685909891720541315093),(612,77380439942808953041780888),(613,88253540411943916274876420),(615,68725852823612),(616,11073388584),(617,563017027187785773),(618,14757823148216879308818),(619,1139534415145738326),(620,34088551882759),(621,33249297426088228964261943),(622,2535603291679103700820683603165228),(624,16980385975),(626,633898146602546530435076145214),(628,982941922646356913473246666773),(632,68725986730009),(636,633902372972501819285100224537),(642,38387859393796452441759781),(644,9932537896),(645,119989282180510362326441990),(646,2576106206026424949663344349339692),(649,1842001386330562566),(650,1499256),(661,105785658358789363949223996),(667,17593863946245),(669,18135842874295424141959174),(674,2072759),(676,255033179546553311831286497284),(681,127008626425952),(685,9445818456958974992544),(688,954873084783132724),(689,26106183779),(694,508942496047636505),(695,4685909891720541642807),(697,38388006931717495716503634),(699,1080990365681393769),(706,311992325771687482215172071449),(717,436895898267099168),(721,123159731552352),(723,4575283464424686731308),(725,563003285440045109),(727,900803494062653461),(730,4685968447862754230310),(734,76472860093849492673151029),(742,2109610787862814789968349610188870),(743,9150598488138068787264),(744,463922444504342535),(745,4685981958661636341798),(746,1463717709329129476),(748,51682885181459),(749,4685981958111478079561),(750,633902075796053849198806286529),(754,1761400),(755,802219301633099083632540696625),(761,55313042229327946379411543),(763,4464440855001540378631),(764,16980295801),(766,131956831363177),(791,2535528999559530187260511503294468),(794,4685981958111276752969),(795,562985690569449504),(800,1139533865390080096),(803,892997),(808,136904231075936),(810,122106193763040056035655730),(811,136346421878869),(818,240189082819655376915776192516),(819,257522661627167865630718369801),(820,10773173287763390537732),(821,62565305748812726406545428),(839,5839167513),(840,213856219611140),(841,216055242866692),(842,14905541237437054328885),(843,218254266122244),(844,136905372737749),(845,213858904293420),(846,222652312633348),(847,3318039),(848,224851335888900),(849,572010485164728345),(851,21102731796260786667618108036480024580),(852,27203708975707365537128454),(854,38388006963242141405921340),(855,562979093835259945),(856,3186967),(858,3252503),(860,292764215503224854),(861,3350807),(863,46733606707253),(865,314470925711986937148620578848),(867,3219749),(868,3252517),(869,2361467000100808409132),(871,3350821),(874,3252519),(875,19647332212725034982252566),(877,1139528367697477686),(878,216057927548972),(879,34155475169369098644021280),(880,217707194990636),(882,222105241501740),(883,224854020571180),(886,18610672678221916912980718385530798089),(887,1148550409083945012),(888,959372834844647476),(889,213861052039244),(890,216060075294796),(891,220458121805900),(892,7896071221203576725568),(895,53332018651161),(899,3252549),(900,3318085),(902,3187015),(904,3252551),(905,37783101318063511000547374),(906,3318087),(908,222657145061452),(909,12885696545),(910,217709342736460),(911,26643054691),(912,27381252195),(913,26374619235),(914,4169459613796068098093),(915,4612240023311276949550),(916,3318097),(917,1842040971433844782),(918,4612194960923569856553),(919,572013783632502857),(920,35737684877334),(921,1139533859148005463),(922,3318111),(923,18135842856281024290144260),(924,4685909891720541560857),(925,436901396831920160),(927,46734747738132),(929,3285359),(934,18135842856281025699545094),(938,1085491218744549509),(939,562985691240636452),(941,1139537157682937943),(942,140202833862860),(943,959350843269857414),(944,212949263467218826628199448582),(945,14647106647829904506884),(946,14647138180724011745284),(947,9298194951023394496617),(948,468430990793498671),(949,3542202753600629358668),(951,25995041347460474903658517),(955,309519165554809368008336810004),(964,126458266435638),(990,4058752127207096115207),(991,29017724939481407440912404),(992,50583239294995),(993,7969817686545534189713),(995,69827377619015),(996,50583239565331),(997,1117024662406365289),(998,2039862),(999,436896998315434009),(1000,3712091991949305401580456589844550),(1001,69827377242133),(1003,4612194960922965811241),(1004,69827377635407),(1005,38387453524891683795820582),(1006,2292184663456304618860934349520912),(1007,2576175541549215593437579004493896),(1008,69826370822199),(1058,126451958226985),(1063,463922444504809545),(1064,463924093772251215),(1066,3210116310531607797785),(1067,69827377741886),(1068,51682885672982),(1069,563003285440143392),(1070,69825297276990),(1071,382838957635182617),(1072,382838957366747161),(1073,463922444504735766),(1074,549493036447866899),(1076,391843406298685460),(1077,572024230469492798),(1078,140754468872412),(1079,572017630178107414),(1080,136904298799168),(1081,34088551882774),(1082,77378373619154899574112276),(1083,84122639843380),(1086,32989040255001),(1087,68725181480980),(1088,121504423968819),(1089,977347095474798616),(1090,328780366661976081),(1091,959370085729984564),(1093,990910679572750388),(1094,38387564200843729929953321),(1095,53332421566486),(1096,4685981958111276490793),(1097,1121517267790143684),(1098,1319596477093814276),(1099,106113677860960),(1100,7969862718693315772512),(1101,68725651185689),(1103,77077323026178108227592345),(1104,977365238222078024),(1105,563009333156831302),(1106,247727119650816006),(1107,1499238),(1108,1892406),(1109,4169401060405856100425),(1111,118761551200389),(1112,67625804152854),(1113,508942495712141344),(1114,38387564205356125113475113),(1115,1013428127148482695),(1116,1787976884513071108),(1117,116556353568855),(1118,307043285919005528165165137964),(1119,2109625640422907954463209425141764),(1121,4685981958108659130390),(1122,30240126828564),(1123,62128917159968),(1124,563003285574426692),(1125,69827377856565),(1126,238718270792998917),(1128,138554572939460),(1129,3320765255823988736044),(1130,117107988676660),(1131,968384434159108228),(1133,4685981958109330333737),(1134,4686036006805034360880),(1135,563012080190693401),(1136,972890232944377992),(1137,727940178971566247381821734952),(1138,123709756711113),(1139,9297843613625530097688),(1140,563009333223759925),(1143,3320778767723322187780),(1144,8892344074404938391697),(1145,1139543212849635536),(1146,436896997912944672),(1148,46733271146501),(1149,8892402623948336406704),(1150,123709286195287),(1152,118207768879236),(1153,7969817686545534091396),(1154,9372080965826292457557),(1156,68727664812085),(1157,119861063303365),(1159,117108257235078),(1160,1343597),(1161,9371513496330056687701),(1164,69827377725500),(1166,571992890495336480),(1167,990911779286196430),(1168,571992890495352870),(1170,90168343085148),(1171,14295834788),(1172,563003284903239712),(1173,391853303446970375),(1174,33854018585810625662386222),(1175,139103322218702),(1176,4685909891719199383577),(1177,38387195238940657437827113),(1179,9187046042396271124505),(1180,2140029502323630850052),(1181,3320792278522472734724),(1182,138554572898500),(1183,562985691509088288),(1184,139100905914420),(1185,123152148201526),(1186,32989040255012),(1187,572010484829143110),(1188,34088551882790),(1189,1139528367697231896),(1190,53332622876704),(1191,3320765255824928448516),(1192,563003286044237904),(1193,69827377856604),(1194,571992890495377446),(1195,572010483352567863),(1196,53332018872373),(1197,6715186868710013722689),(1199,508960090381426720),(1200,562985691106377760),(1201,436896997912944662),(1202,4169401049959085973529),(1204,4685909891719534927897),(1205,30240126844950),(1206,3800358072196287201305),(1207,594266229667752448791673356313),(1208,563017031214399533),(1209,508960090515644448),(1210,4169292949822187552793),(1211,328784215422476295),(1212,38387195238940656766623769),(1213,4612068860133533720601),(1214,77380144799408472895103136),(1215,15089675365617135403014),(1216,13154230309),(1217,414377898519330836),(1218,90168342839381),(1219,436871705521209361),(1220,391858252256043033),(1221,436899746289295377),(1223,33854018585804027250196524),(1224,59927746158624),(1225,68727664648261),(1226,4132561606655657492524),(1227,4132561614353581309996),(1228,314462765019847561098163421208),(1230,382836208453320729),(1231,116561655660596),(1232,141303956250688),(1234,414377898519330841),(1235,4538191810746502094868),(1236,32989040254996),(1237,562985691240636436),(1238,468430989786751023),(1240,328793011515498503),(1241,106115557081140),(1242,9371594577066536345673),(1243,68723033800729),(1244,563000536661000252),(1247,563017027993190445),(1248,68727060791341),(1250,4685981958661636603974),(1251,4464440855001540362265),(1252,463901001746030614),(1253,69825297104947),(1256,2287643987311497232388),(1257,4612122915423690072104),(1258,572010484829167686),(1259,4686035980413466746921),(1261,980486292923918516938743005188),(1262,97926828689894800309157892),(1263,279803768539697356875224891396),(1264,968384431541919796),(1266,247727118711201797),(1267,55313042188794999574552649),(1268,53332622835737),(1269,29140346839060),(1270,139103053717710),(1271,572010484829126688),(1272,117107787350068),(1273,29138735996936),(1274,222105711386670),(1275,4464440867097980248089),(1276,391851654649405462),(1277,391851654179504153),(1278,9445881489757880590388),(1279,563000534983155732),(1280,572025876515315744),(1281,68723168157716),(1282,68723033915417),(1283,68723168157721),(1284,4685981954812607651913),(1287,3394583758416736583686),(1288,572025328839942191),(1289,1013428677710028948),(1290,572010485164728352),(1291,53332153114644),(1292,3711995432021335496743131959451718),(1293,38387933104204405648506956),(1294,1135039063399170237),(1295,46733271162933),(1296,9298113886226611609650),(1297,563017031214342189),(1298,1892478),(1300,62871263855890825760309384),(1301,10268745780),(1302,29139474259987),(1303,1139528367697559616),(1304,117655865196629),(1305,2576175530365655480172649411510297),(1306,4686036006805437251688),(1307,1153054011731583152),(1308,3837251556495415623705),(1309,4058752127208035762198),(1310,900766659550552085),(1311,9445602264931716177972),(1312,1480776851709827138538265917972498),(1313,314474553079813667132507897902),(1314,1153060604707446836),(1316,314470321470447071964445335577),(1317,106115691372716),(1318,4169432557562143907857),(1320,68725181661209),(1321,38387490413869084560539692),(1322,97926828689898649003040838),(1323,4058752127206894788649),(1324,35737819324441),(1325,633901772974222062693402550417),(1327,139104395731121),(1328,69827377872990),(1329,77077323021672859131453593),(1332,136905372737752),(1333,4169432575156343218193),(1334,4685981958661636407358),(1335,35735805804564),(1336,3837386691972967055367),(1338,9445818464106471563440),(1339,9445602263833748177041),(1341,1035937873579024425),(1343,140754468872380),(1344,1035945576267300947),(1346,572025879736934494),(1347,8486403093895547002934),(1348,2089062),(1349,14942110415278106107910),(1350,4058752127208774164559),(1352,9372026932528314458153),(1353,463918595878494230),(1354,4058752127208035786790),(1355,127007015813192),(1356,110621398517234025747955790),(1357,100615380787239),(1358,4686017992406793510960),(1359,38387896246746154290192452),(1360,572010485164662857),(1361,563003285440184340),(1363,1121506265894813760),(1364,8855337958878606925848),(1368,972894627769163909),(1369,69827377872958),(1371,1135033556780195901),(1372,1080973869852729385),(1373,38085295888482371839295534),(1374,139101174267956),(1376,972894630990471220),(1377,136905372737737),(1378,77380144799411771899838671),(1379,4685909879624235933721),(1380,8892402629996791210129),(1381,139104932995288),(1382,66498779058369929702613062),(1384,4169401060404647960601),(1386,3136320334185749331972),(1387,4169432588350818648072),(1388,391843407506776071),(1389,1787959290313760772),(1390,2576088874563385199977861585756204),(1391,69825498669118),(1392,572025878663061551),(1393,22542136057861),(1394,257510570782376071020819980296),(1395,508942496047636512),(1396,4649079440771954163756),(1397,212944427136656475319624056836),(1398,3173083187703512612868),(1399,4575283472122610548780),(1400,50583642480660),(1401,328791911534084101),(1402,34088551653395),(1403,53332421550148),(1404,69825498669088),(1407,1787975236655292420),(1410,38386973832963681685938201),(1411,69822679752751),(1412,171520924371698959144977193805692927156242),(1413,116556286443604),(1415,508960090381459488),(1416,328785314934104086),(1417,4648867771589467684908),(1418,16980295892),(1420,8389361723),(1421,69827176046639),(1422,4685981958661032509487),(1423,139650796011693),(1424,563012080190693408),(1425,33852284393686771224117264),(1426,33853465129440271045066768),(1427,15033565217),(1428,1819489987679658030),(1429,3837386676580274069545),(1430,4132561602807366795308),(1431,14942425702990713929806),(1432,68725651152941),(1433,68725651284027),(1434,468430992672219143),(1435,116551789518869),(1436,143617669242685874627529613333),(1438,68725986951233),(1439,309514329667076999896604573728),(1440,1013430876732858420),(1441,14647106630235101274130),(1442,4685968447310448222249),(1443,787368252881775604444546121774),(1444,62871669742819887916654734),(1445,69825297129531),(1446,88859811125191751070040070),(1447,1157494381789184064),(1448,1139543209829449888),(1449,4464472393944773500953),(1450,572024229395554336),(1451,572025876515348512),(1452,328785314934104084),(1453,247720521641435143),(1454,468396903785209861),(1456,972895727079120967),(1457,972895723387936791),(1458,69826370846779),(1459,9298239987574323519652),(1461,1135039060983128228),(1462,4464607518426269147177),(1463,1819489987478298665),(1465,1783478785128718412),(1467,572010484829118496),(1468,436900846203641888),(1470,4503229787092090940668270696914985),(1471,3837314620635906121735),(1473,1824027674583752780),(1474,1783495277937418316),(1475,905329639316201524),(1476,121502545199136),(1477,563003286044188704),(1479,68725987065888),(1482,4021858611570007154696),(1483,123315045791160495952724012),(1484,8892303531561723240583),(1485,139104395731005),(1486,972894630654926900),(1487,3837386668332997222436),(1488,126452360945775),(1489,391853301903335431),(1490,563000535318700052),(1491,572025876515315765),(1492,68725986951193),(1493,463906499438460975),(1494,563012082338439193),(1495,2089231806845254059076751080964100),(1496,468430992672694351),(1497,84023517582450822507331602),(1498,563017030878896181),(1499,136905372664001),(1500,140754200207561),(1501,436900845800652817),(1502,53332622876737),(1503,68726725124156),(1504,563017030140936269),(1508,38388006967750141697253431),(1510,21103705443539299784353635982117109780),(1511,4612194969170645196841),(1512,2292169807571370176393482675994628),(1513,508963389319012425),(1514,572019281996005438),(1517,972865490711117959),(1518,391835709717291015),(1519,51131653275669),(1520,2576175538829759720132764454305838),(1521,453124442385452955703035224137),(1522,1035927981531652233),(1523,14295277620),(1524,117108257234996),(1525,3837283095438514397189),(1527,1842020078028251140),(1528,232759931426677612220204130308),(1530,13429792697192867651637),(1531,123709823819977),(1532,1013430876733251732),(1533,563003285842878496),(1535,1139543211977023664),(1536,52232909922324),(1537,468412297619251205),(1538,4464575966839121977352),(1539,117106310848599),(1540,29139205824534),(1541,53329870921750),(1542,436884899660742676),(1543,51130847756321),(1544,1139547609687924788),(1545,9445881516150320775343),(1546,9335065929424986906676),(1547,2089231806845254059076751081005060),(1548,38387859321719613729087513),(1549,563003286044237856),(1551,21103786568223535939442643953273323524),(1552,2140029502325107499012),(1553,129756667912356),(1554,436884902009765913),(1556,1139547610023633044),(1557,118761551667348),(1558,572025878461554743),(1559,136904298922177),(1560,136904298733721),(1561,572025878663061566),(1562,4686022496006085025847),(1563,2576175541549842782730036271595564),(1564,8191327264457945718919),(1565,16980517028),(1566,40133852315665),(1567,563017029201076269),(1568,4686035998007800373303),(1569,7969952814319322701874),(1570,8892199931175960256647),(1571,35737685082132),(1572,4686022496006152257583),(1573,1139528917520589001),(1574,18136064248735107538690054),(1575,35738289143833),(1576,314474553079579449162203340806),(1577,572025879736934462),(1578,314470925970241356379577516064),(1579,7859195765048396980276),(1580,38387859393793699971702821),(1581,35737685041177),(1582,571992890830938160),(1583,37783433377475084505653256),(1584,1153061706366836926),(1585,117108995465268),(1586,563017031214440493),(1587,571992890495352854),(1588,990910129816936500),(1589,4685864843627626668057),(1591,4169459613797343305769),(1592,117109330960436),(1593,117110606078004),(1595,9408979020802975932468),(1597,127003794268213),(1599,247720521171632135),(1600,38388006891177951707627582),(1602,4686036001855554265096),(1603,14646962506250126950404),(1605,2576175541549953472209375438929973),(1606,328798509677617172),(1607,40135731388433),(1608,4686035958421019336712),(1609,38385424153325907137044505),(1610,9335088446873300566118),(1611,8302025744948517314766),(1612,7969952820925855989812),(1613,37783101318059662709833774),(1614,74960780054190990072946708),(1615,423386197419933718),(1616,2089249138005804045390101610545156),(1617,68010047252092371845816372),(1618,1837528577726980174),(1619,38386715538020300621275180),(1620,314466089750377500406322790441),(1621,83569393803297),(1623,563003285440069692),(1624,110016271317448633482649637),(1625,123709689569481),(1626,1080990362527146057),(1627,38387453524891682856165414),(1628,423386197889835033),(1629,11006279701),(1630,69827377766453),(1631,1121528812662169753),(1632,61026586763311),(1633,136899399237656),(1635,563000534513369133),(1637,1892472),(1638,36574175367821401210085417),(1639,11602018593863498179444122817326170702677121769496),(1640,8486511172590022500448),(1641,184665178586120209),(1642,68726724984883),(1643,118211795820692),(1644,9664471073),(1645,68726725287996),(1646,68725986730004),(1647,62128917282833),(1650,9445746381771072995481),(1652,4686036006804967399511),(1653,572025879535558743),(1655,563003285574426644),(1657,13745237663752),(1658,1010193228048634083570570797104),(1661,423386197419933721),(1664,508960089911697440),(1665,140204713058492),(1668,9445746396616225054880),(1669,136902620463176),(1671,15089860038491833032708),(1676,77380144799411771630887057),(1677,1139534415213011092),(1679,1153060609002791125),(1681,37480722203630075017469996),(1682,572010484829167648),(1685,328785314464317460),(1687,1139547611097366728),(1688,47833453633555),(1689,463918595274121235),(1691,4058752127208774099017),(1692,391843405828882440),(1695,31133160660864922755940356),(1696,4649011904371877331020),(1697,562985691710447648),(1698,47832447107091),(1699,563017029335531597),(1704,8301994206003069091976),(1705,139652338819167),(1707,53332421533776),(1709,572019281391935567),(1710,1139534415213011140),(1712,999917878961823879),(1717,38386900045993434027507756),(1718,123709689569425),(1724,963887429252202568),(1727,16711139382),(1728,17531416839961858464342022),(1729,238713322386694149),(1730,4169459613798484222000),(1731,16711139430),(1732,1032294),(1733,138546787434550),(1734,1819489987276906528),(1735,3837359664329499680836),(1736,68725987065921),(1738,4058752127205888040982),(1739,572013781216305199),(1746,8389304373),(1747,8522967772538641825847),(1749,1157564208629153856),(1753,391847256133115929),(1759,53332018855968),(1762,29017540449518823783596048),(1765,139104932864213),(1767,8301994206003068993669),(1768,7969952794534355206277),(1769,508966138500735024),(1772,3837138962656239230993),(1773,391843405828792327),(1776,51682885427219),(1778,572008833883758630),(1779,391851654649405465),(1780,2039910),(1781,38387232159450402621153321),(1782,1842007985816510510),(1783,4685936917166730846270),(1785,38386973868998523199995908),(1786,436884902143983641),(1787,38387232159441056772317225),(1789,4575283472122610491436),(1791,1004372540053184550),(1792,463904850170945558),(1793,3837251556495415607321),(1794,136905372737689),(1796,69827377856572),(1797,4686036006804967137335),(1799,4058752127208505663561),(1800,382843355748802585),(1801,7969714099905612619911),(1802,17114986961677228093904426061900455940),(1805,68723436593188),(1806,34088820334630),(1807,2576143337577404545406726624821264),(1808,572024229798355023),(1811,3837359658831538552840),(1812,69826370871355),(1814,3837283095438514528281),(1815,3837206520499544596488),(1817,508942496182009897),(1818,68726725271643),(1819,140754200109209),(1821,68726724976693),(1824,508967238012370989),(1826,68725987065881),(1829,30829748429675369062522886),(1830,563009331411722260),(1831,4612235519711716900941),(1832,468426593351049284),(1833,1819524072808636460),(1837,30830818381368988665061396),(1841,554003234286264358),(1843,31435871762645741338026025),(1845,468430991934283783),(1846,468430992672546863),(1847,4169432579004164341805),(1848,53332018733109),(1849,88253614212431009995194372),(1851,391835709247488007),(1852,3837242549296160636935),(1855,508963938873499696),(1857,10847144917140509089798),(1861,35737148137504),(1862,139101174472756),(1864,140200618278976),(1865,25692699257109127823933444),(1867,572025877991931983),(1868,3837206520499544596516),(1874,3136266277794537988117),(1875,235236717867562655174820413444),(1876,139653479907382),(1877,468400752277233669),(1879,727940178934492589958258294790),(1888,572024230469156911),(1889,68726724984891),(1890,1035927981732978822),(1892,4685936918815998386249),(1894,37782363340203724858834988),(1895,572024230267854903),(1902,88255421988844984502124548),(1903,131404123218092),(1908,123705863905296),(1910,436871705521192977),(1912,2039934),(1914,4169401049959085973511),(1915,69825297096763),(1917,572019281995980887),(1923,4169450606598088564777),(1924,1639378441399410732),(1928,132506252427473),(1937,136902150922336),(1939,807160482324201356930176049158),(1941,69825297080375),(1943,69823350923296),(1944,1992356458997481521156),(1945,1153060609002889409),(1946,131949919068263),(1947,382836208453361669),(1948,14905541230836763238432),(1949,563000536124137532),(1950,29140078370836),(1959,5963285945831363350983996258435077),(1963,14905230449475850674213),(1964,382843355815747604),(1965,508963937866588197),(1966,69517920537732896744988713),(1971,14905541230836763295776),(1973,222105442885678),(1974,32989308690452),(1976,292763115857379348),(1982,436884902144081945),(1986,3800421132487614603289),(1988,69825095983126),(1989,571987392802971689),(1992,1139531116745236676),(1994,391843407708028953),(1995,77380144857966263838302384),(1996,436896996302168089),(1997,140754200207513),(2002,1153060609002741966),(2004,5192928265382676990855906528378902),(2007,8486511133005321936967),(2010,1153061699789250623),(2013,1035911484024823841),(2015,53331481927712),(2016,571992889958408224),(2017,127007015370806),(2018,436896996301938708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613271 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x742013c1831c25 0x2440c40339192 0xf443d440098c72 0x14647e87b4806b) (w 0x354c5c740b3800e 0x2ca05ec4930f5e 0x2f6c651800f1582 0x130461784c1030e)) (q (w 0x242c2298b488237 0x4f614b848d1856 0x14209fc0c50f69 0x9f451f8249027a) (w 0xa9c17d80071366 0x2ca09ec1871862 0x2ce618813d096e 0x1c61888fd103d))) (q (q (w 0x2ac45ed808e827b 0x23e0c38d51096e 0x1c618813f0279 0x46c059808f811e) (w 0x23e08d808e8167 0x284c2aa802307c1 0x1eac25b82971116 0x2cc1a6808f027e)) (q (w 0xbec18080071862 0x142011c187054e 0x1c249812518e2 0x30c40c38bdb0286) (w 0x12dc02840238046 0x8e61880070046 0x28dc3008c6108cd 0x1f2c1ba827f0bae)))) (q (q (q (w 0x1ed400d832b1366 0xbec18080070122 0x1eca047c023054e 0x184c04740b392be) (w 0x195c2ca87b4811f 0x184c3d98b870f42 0x184c3da411b800e 0x186c66d8cd0824b)) (q (w 0x175c2fd8b870b3a 0x3a343db82d91366 0x46c092801b04fe 0xa9c17d8007011e) (w 0xb4004408f8046 0x180428c8c6108ce 0xdd42eb8c13146e 0x1edc18089b30656))) (q (q (w 0x23c01182a71d1a 0x2615382fb04fe 0x337a047cb8f0f5d 0x1ecc3d7876d09f6) (w 0xd640c18e8d0f6e 0xa9c00483010656 0x2c9c04740098046 0x9f40118e8d0f6e)) (q (w 0x90c331851905f6 0xc0419589b30012 0x10bc3894009854e 0x6a047c4fb0c86) (w 0x8c3d7411b8b2a 0x1ebc18781d6827b 0x1edc0038493147e 0x2401182a71d1a))))) (q (q (q (q (w 0x2f400341d78306 0x2c9c0048e8d0f6e 0x26153802303ae 0x1edc16c808f0f65) (w 0x8ac003813d1d1a 0xa9c004866f1366 0x1edc16c813d067e 0x2b32004c2a71d1a)) (q (w 0x69466840238fb2 0x186441a40bd8036 0x1c40c8623017a 0x145400440bd8012) (w 0x2143778822827b 0x23c40e81511232 0x2416c89b30456 0x3a343db84fb000e))) (q (q (w 0x16640a84085854e 0x1e84042801b0236 0x1c05e813d0122 0x1242bb40858012) (w 0x13ec48c83dc8093 0x3a343db82d9011f 0x2b32048c009054e 0x21431186f10092)) (q (w 0x16ec50c40bd8012 0x202c1c3861f1072 0x1bc4024800707a2 0x2404286231062) (w 0x3a343db80911066 0x315c41c4091854e 0x21474687b70c3e 0xee41ae8009054e)))) (q (q (q (w 0x8c05e8b2500ce 0x24641b084e309de 0x20c41c3861f1072 0x3a343db87a105b2) (w 0x21431186f10092 0x2442ef8151054e 0xb6404780070012 0x241538e8d0f6e)) (q (w 0x186400440858f6a 0x4ec6a84085810a 0x2408c811d001e 0x1141b9408f810a) (w 0x138c3d58d51096e 0x292c16c82a90c7e 0x2400380c50602 0x1edc315813d010a))) (q (q (w 0x50a048c2a71d1a 0x2140c384b7011e 0x23c0488822811f 0x21409e80c50c3e) (w 0x5a2004c0070012 0x2bc0044085819a 0x2462c7801a811f 0x23a057c5870035)) (q (w 0x1e0048007010a 0x26425806f0035 0x1a03ac0750f41 0x74412540859b4a) (w 0x1ea2042c085011f 0x176c3f640bd8bb6 0x1edc33b8f9a823b 0x1eaa09dc0850f56)))))) (q (q (q (q (q (w 0x14841254085810a 0x4ee09d8a851e46 0x37a209ec3d10fc9 0x32fc042413b8276) (w 0x336a042c13b0f66 0x2143dc413b85ee 0xd3c32740858c26 0x7c43d041698c92)) (q (w 0x75e04287b4834b 0x1260248c4502a9 0x1e8452b8f350f71 0x5a42b285a903e2) (w 0x7c650187b682d3 0x12400380cd02d2 0x3584251837f0f62 0x51c0a286210c3a))) (q (q (w 0x122406b81d7023e 0x1ea45dd876c8093 0x51c0b580270a32 0x2262013c049023e) (w 0x2e240134169823e 0x51c0b5851902d2 0x27b40f84027823e 0x1c0138c390092)) (q (w 0x47c0a280cd01ae 0xb145b2402787a2 0x5a6209898e8093 0x284476041d79d9e) (w 0x316c117873683e3 0x4cc1a480370686 0x8ae06e82e90272 0x20f2117c0df10fd)))) (q (q (q (w 0x3202124c5890b26 0x1db2133c4eb09fa 0x1443d6426f82e6 0x9f60b7878480a3) (w 0x14213fccab0f5d 0x14625b84c3095a 0x3c0b9807b0ed9 0x50c5ed81490232)) (q (w 0x1c4137407b82d6 0x2fa443b80ff028e 0x1ebc0b5805100f6 0x5bc3cd405182ee) (w 0x146028827c80f7 0x2aca011c3810045 0x138c19c89530bc2 0x5ac214855d049a))) (q (q (w 0x5ce600852881ff 0x1eaa126c5450f6d 0xb43d4426f9a36 0xa9e22f88f284fb) (w 0xb163f480110db5 0x141c25b889f163d 0x1dbc26c8a0e85f3 0xc0e2678c1a8603)) (q (w 0x3252190c0070f09 0xcc413b4333850e 0xcc65c581d084ef 0x74219fc02d18ed) (w 0x1644733434f87aa 0xdd61d68a5a86e7 0x290a116c2310459 0x18ac134437b8b86))))) (q (q (q (q (w 0xbf61c682fc84d3 0x179a1c6c5870be5 0x163405443998b3e 0x6607180188153) (w 0x1e82071c2790f41 0x9c43d0419f833e 0x9e614087a084e3 0x1e82140c2830f41)) (q (w 0x20c3d04283850a 0x21e04387a08107 0x1e82044c0890f41 0x1e43d0407d80fa) (w 0x68e0d187a080f3 0x1e820e4c1c90f41 0x73c3d041cb8396 0x6860d087a0839f))) (q (q (w 0x1e820e6c1cd0f41 0x7cc3d041ed83da 0xa161488cce83e7 0xe6e17a8b951c11) (w 0x1fda1e0c4d10ad5 0xc321eac7f507a2 0x73c16043f385aa 0xb061a586ca839f)) (q (w 0x6060be893f0301 0x2cfa009cb1b0025 0xfee2a78409099e 0x2f04795840f0645) (w 0x30cc5708ceb12d2 0xc8e31585211882 0x6544e3825d1531 0x181c1c38ca71d06)))) (q (q (q (w 0x327c2508cb90eca 0x1c7436a849d0222 0x4347c486f50e9e 0x27dc00f86a08223) (w 0x30f459241959256 0x27741b48593076e 0x4d40ca8b4d0002 0x11b424a84270872)) (q (w 0x1b541ec860f08ea 0x4347c4871d0e0e 0xa7a0cac1110a42 0x9760708135002e) (w 0x8aa1dbc0df19e5 0x8ae06e82e9066e 0x1f0434e433782de 0x3124469440981a6))) (q (q (w 0x13dc291853f081f 0x2143fe44118c56 0x66a20ac6150f2e 0x1a6c08a86c50006) (w 0x2ca416d82e70d3e 0xaec0df829d053e 0x6fe14582b90846 0x295215dc4f311d1)) (q (w 0x1a8438e870b085a 0x10c602f8057084e 0x10e05a80430161 0x4344c4857912d5) (w 0x35ac08840b58c16 0x167c2d082e50b86 0x1ea448c89531792 0x1e9418487b70f66))))))) (q (q (q (q (q (q (w 0x114e33887b88877 0xdb438c82910ca9 0x10ec2818111032a 0x2f242e185c10f52) (w 0xc247c487b30f6e 0x19f434284530f4a 0x1a0c3da81ad0f5a 0x26a406a81568223)) (q (w 0x1ee40abc7b705ee 0x19f43c280070f5a 0x326a088c6710222 0x4443d2419589de) (w 0x3c607881428223 0x3c20d6c07d1b9d 0x2e843d940f18232 0x443c8443b9566))) (q (q (w 0x4419944538f3a 0x3a233c49318f6 0x6b4078890300ea 0xefc0ab87a481e3) (w 0x2a6a0abc7b10c46 0x28ec2c1843b0206 0xefc3db87a9070e 0x161c2dd85710bbe)) (q (w 0x2f243d241ad82ae 0x161c2dd83bf0f6e 0x9a0abc1ad02ae 0x13843c5402780ea) (w 0xec01f8134835b 0x10ee01688188077 0x3340728cd71031 0x202c01688328913)))) (q (q (q (w 0x13064688c98892b 0x27b432444df86e2 0x10947cb44eb9872 0x16a452f84eb0a72) (w 0x2f545b08a6c884b 0x144611b8e4a89d7 0x240a28bcdff16f9 0x10dc2d345339ba2)) (q (w 0x15162688c628a73 0x3d607a81a30555 0x243a0d1c68b0c51 0x51e0a1814700ea) (w 0x15460fa8ec50349 0x2c921f3c3e71a81 0x136c559455587ca 0x2312054c3870152))) (q (q (w 0x3db22afc021003e 0x103424e456585c6 0x25fc1ec4577893e 0x15e664d859f1c36) (w 0x1c740008aff16fd 0x322c8c59f0af2 0x59c70e400d8562 0x2c82158c25916de)) (q (w 0xc6425d45b180a2 0x12ee69984268633 0x202a2d9c5210ba1 0x163424a45b9805a) (w 0xcaa24ac8310b0e 0x67c0fa432b833e 0x67e0e48047040a 0xc161828b1f06a5))))) (q (q (q (q (w 0x16a407c82d90c95 0x20522e8c4f501d6 0x98c60245e1805a 0x14c456245e780ce) (w 0x2c27087e48be7 0x2c27087e68bff 0x134461d463d8fee 0x1d5445b800e8c8b)) (q (w 0x192e0c489fc8c93 0xf821adc18706b5 0xb5418682f907f2 0x61c1ad8ce512fa) (w 0xb5614084b7000e 0x7b2046c1c90119 0x298c1f0419f833e 0xbe625b818712fa))) (q (q (w 0x141e283852f0ab9 0x3c625b818701e1 0x183c23988cd17e1 0x16b42b4452f909e) (w 0xb43d941a18342 0x1d403e800e8abb 0x193637c87f68b5b 0x193e3f3801b0fd1)) (q (w 0x6fa117c2d9045d 0xd5a0dfc28b1756 0x39ba23dc0d908f6 0x3dc460b46558412) (w 0x5f4028878a8caf 0x33416c887e8cbf 0x1eb2284c509068a 0x6bc54a4663818a)))) (q (q (q (w 0x1a1e11b8d808d07 0x1e72284cda50a11 0x2c3db41ad835a 0x5c00a88c48d1b) (w 0x2a1a00ac55f15ae 0x7443d789d30c3e 0x1eac30e87ad0036 0x267a352c61d03a6)) (q (w 0x1a9635286ab89a2 0x385235bc6250f15 0x30944d4831104c2 0x2794459828b1efa) (w 0x2654726426182fa 0x16ac0e846bd8aca 0x20fa360c8331052 0x20c4368c3330b56))) (q (q (w 0x1b0651886c10b0e 0xb641758d030f6d 0x21441f6894e8dc7 0x11b41a780330576) (w 0x23e42ef87ad03a2 0x1ebc36886e3074e 0x198c30e86a50d82 0xce3d587a70c3a)) (q (w 0x20a2360c61d1461 0x1b4606182870b0e 0x1404114c2f10451 0xcc26886d10f6e) (w 0xa92368c61d0d82 0x1edc3d78417049e 0x1a94368833f09a2 0x187433187a70066)))))) (q (q (q (q (q (w 0x13c2a840338f56 0x2bc04c404f834a 0x17f400d424f8f66 0x93e127861d104e) (w 0x21e13c808703e9 0x3082127c24f0f55 0x26a4462856505ea 0x1b460b888c68cc7)) (q (w 0x56630e81590f59 0x7d40f6807903a9 0x1eaa0eac28104ee 0xcac0ea415982b2) (w 0x544337828106a6 0x6320eac3a70bbe 0x175c3008a7508c6 0x1c33786ef1366))) (q (q (w 0x93c0ac828103aa 0x186c019c6a50066 0x364076845482b3 0x5421e8bd081b3) (w 0x1e642c9878e831b 0xff450e82aa83ab 0x13442b4856b005e 0x93e2688984805f)) (q (w 0x13d45de873b0dbd 0x2c543db42779a02 0x1b5400286968657 0x11561fe8a1c800b) (w 0x17da29cc5390bd9 0xe2c77a45d78376 0x1641c283ba8c03 0x76c4624385885a)))) (q (q (q (w 0x333419689488d4b 0xcb6170843d03be 0x1e9a371c11b0f59 0x187437146ef800e) (w 0x343c38546e382b2 0x253c1b3851f0aee 0x285c49e801f07c6 0x1fbc1a7847d06ba)) (q (w 0x1664279883b0c46 0x11b406188330b1e 0x20a4062801b03a2 0x1eac0ac861d0dc6) (w 0x1b8e27b8b0e86cf 0x9d614582751149 0xe8c09586c51db9 0xa4458943a396ba))) (q (q (w 0x1272378c2bf057a 0x3c1c6e9864307ce 0x31942d086070c5a 0x7921f3c26505de) (w 0x39fc29541138226 0x1747558d38893b 0xce40348ae48a57 0x34c473f849d0726)) (q (w 0x6e40db81df1bc2 0x1cd438a831104ca 0x6de08683e702ce 0x35140f280390d39) (w 0x4341f38167036e 0x27442ca82650a56 0x165413283e70a56 0x33c5a14039821a))))) (q (q (q (q (w 0x331c25782ba836f 0x32bc1d786428577 0x2e415e431189e6 0x5dc1a343e78526) (w 0x12be14586ae893b 0x85631f82150c75 0x186c0ac88450d81 0x111c2158b9682b3)) (q (w 0xc4419e885b0a9e 0x1a6c37387290e8e 0x9442798b330dca 0x9462798b3104c6) (w 0x1eaa188cc870dc1 0x195c606415982b2 0x10ae0be828b1756 0x27d2032c0650dd9))) (q (q (w 0x13ec1fd4447935a 0x10aa1fdc2f11b22 0x5f44f289a905b6 0x18b627887ae8857) (w 0xfea31dc22b0fc5 0x13640c643fb82ee 0x18ea0c6caf51292 0x109c1dc463b82de)) (q (w 0xb2e54582ca8caf 0x1b060fc89971c75 0x1a7207bc0f7115d 0x1c4c06a86e5070a) (w 0x13ec66e813b1632 0x3745ac438585ee 0x1be65d687ee8ddb 0x522380c97715d9)))) (q (q (q (w 0x336404184030ebe 0x1bb2201c4a902d6 0x2e0c4b946ed82e2 0x1c4e30e87b88e07) (w 0x1ca64028e711045 0x3e239bc4f51045 0x19a607589830cd2 0x1474291862b1915)) (q (w 0x142c00086688e77 0x2e143668dbf0a7e 0x1474291859b0e32 0x1ea43d5894d0e26) (w 0x33040e189a88a17 0xf43308423037e 0x319c4cc8955062e 0x17ba0dfcb4b0516))) (q (q (w 0xd7c56b40bb8176 0x17bc3ee8ca70142 0x28618d831d1c82 0x56c1af87150729) (w 0x56e550873b0786 0x2ee18786590175 0x1acc241855f0d25 0xa2c26c8bb30846)) (q (w 0x3bdc42f41c38f92 0xc6c2dd818c8847 0x269c330453f8fc2 0x15040e1459b8cb6) (w 0x5f43948317037e 0x142c30e8493066a 0x9e41a841bf81ae 0x70c3c182d9061e)))))))) (q (q (q (q (q (q (q (w 0x1cdc3948175143e 0x15060b5861d0926 0x96e285825b01ad 0x120c23782f315b9) (w 0x3ac4ac8a1f0602 0x1eca179c7f51542 0x1432180c7b716a2 0x56c180450d86be)) (q (w 0x150c0b584930142 0x1964187851d0a46 0x96c17981c30f52 0x142c06b81bf0a82) (w 0x35c2a0840b0926 0x1eac28581710a16 0x1ea42c680768143 0x11ec24040a18142))) (q (q (w 0x18456a83d908fa 0xed41de83e30706 0xc41ae837d15ee 0xf7c2ce85690ace) (w 0x1ec421e86010b76 0x1ea438987b30142 0x31bc574872c8063 0x113c170840e82b7)) (q (w 0x2a8407c860708de 0x13d40758f3d12b2 0x1ee42498571087a 0x1ecc30e80a10062) (w 0x6ec0f140318f52 0x2d3c2e841bf80b2 0x177c6d28e71109a 0x1640d988d284b7)))) (q (q (q (w 0x283c303835f05c2 0x3cf44ac848301f2 0x1b2a02cc51d01d6 0x2174170865b0476) (w 0x3cf44ac80f90c0e 0x39c4550805901d6 0x284018825b09ea 0x2e6c3fa40598c3a)) (q (w 0x369473880f91026 0xc402c8121147a 0x287c19688468063 0x3cdc075825b1e7a) (w 0x2564286848280b3 0x16455080eb1e7a 0x187424984f50f92 0x203a02cc0a10062))) (q (q (w 0x2f341f280fb0bd6 0xb6429186591706 0x3dac24187f50386 0x1afc37f8a1f0816) (w 0x28f45108f8b1e7a 0xa2c02c88150242 0x28430e84930062 0x1c241b48a9e8063)) (q (w 0x386c3a48197132e 0x18ac0fc8e3b17ea 0x263a02cc4e709ee 0x16a41fa40f98462) (w 0x48673f876a81f7 0x116c1d685f307c1 0x13cc40141b38cf2 0x13cc40d41c38ff6))))) (q (q (q (q (w 0x239c3c841f9907e 0x8ee0dc88408463 0x1aa212dc9051045 0xda2179c3830716) (w 0x14c464b43018042 0xd8c5f5432d8a5a 0xeb61c1852886fb 0x1e421dec5010f55)) (q (w 0x1f448043e38a02 0x156a0a1c1490286 0xbd437041498d0a 0x1041dd43f585c6) (w 0x2c404e8ac88817 0x292c11282270086 0x11940c48a7706b2 0xcb40d940438d0a))) (q (q (w 0x2baa04ec4a50a1e 0x2c614580d501ce 0x6ce0da822d03c9 0x283a112c1710271) (w 0xba44ab422798fe 0x103e084839086b3 0x7d2227c0250f5d 0x20fa22dc1ed17ca)) (q (w 0x1f42232c7ed13ae 0x11be1c385bb0d06 0x26dc14783010cad 0x140c38e8707140a) (w 0x142e06e8d2a88f7 0x142c5f78197136d 0x26a42b2831e8a17 0x125c42b8bf101c2)))) (q (q (q (w 0x1b2a18fc6f70dfa 0x14362928857092e 0x2d62296c865175d 0x1cbc21a83d90a26) (w 0x23d42908ba30a9a 0x22e44e8453182fa 0xbac15d89b88a83 0x3b62798ba501da)) (q (w 0x61c44f8d09123d 0x46608c85ac8577 0x12dc4be875d1a31 0x1eca2e8c1850cda) (w 0x1ebc3dc8de9017a 0x2f63da85e50f5a 0x1eca04ac5890129 0x2f22f7cde90bb6))) (q (q (w 0x17943d640bd824a 0x18067ca87f28be7 0x208c30083d10f3d 0x224a300c1d10a42) (w 0x1f9c2a584e306e2 0x152e3da81d11f32 0x18a433b83d50f19 0x1ed40e883a71106)) (q (w 0x195c1ac87b88caf 0x2014042879e8caf 0x1e7404281a28cb3 0xe9c44187b50cae) (w 0x4f43c541a383a2 0xe9c0d187e70caf 0x17cc300854b03a2 0x19dc38d41a3817a)))))) (q (q (q (q (q (w 0x1e7404288028a97 0x18042a586288c03 0x68c0b881771106 0x17cc0e880bd074e) (w 0xf443ce41a38f6a 0x68e09281a28a97 0x180657782550891 0x1fca0d1c5150345)) (q (w 0x19a627d8f99142a 0x19a420a8ce90cb1 0x19de3da87b30c26 0x38dc3cf8a010f15) (w 0xcd431c86690d16 0x68c05e8677024a 0x196205ec7b50be6 0x10543d98ce9024a))) (q (q (w 0x1ed405e817102ee 0x2f628a81a30be6 0x1eba092c0850f09 0x372c31e40bd817a) (w 0x2f43db85f303a2 0x12d461741a38f6a 0x19a434787e68cd3 0x1ed40d18a070fc6)) (q (w 0x68e28a80bd0be6 0x1e9c0d181250f69 0x49609287a68347 0x1ed43db81d108c1) (w 0x37a2230c5e50f5a 0x762334cef112b6 0x1abc14e80d501ce 0x11820ecc2e90516)))) (q (q (q (w 0x68c05e87b50cd2 0x6140418532817b 0x1c6038890e830b 0x2f63d985150179) (w 0x3745fb84e313fd 0x3e4403983e08347 0x10f40be89ee80e7 0x14562a5881288c3)) (q (w 0x25a412e888f1a7d 0x14842ec828b021a 0x19a609484a08a97 0x1fd233bc19b1289) (w 0x20e2042c78f010a 0x3b2341c8230f9e 0x292464f40ed8516 0x1fda0f7c52103de))) (q (q (w 0x41c3fa868b805a 0x21a418782cc8d53 0x7a43d742cd9b66 0x2f414085f3059a) (w 0x7a63da86190f4a 0x1ff43f1838712d1 0x17cc30a81e90ff6 0x177c35487b50c32)) (q (w 0x1ed20f4c7b5017a 0x26840f486a99de2 0x1eaa0f4c0bd0f6a 0x2f43da8bb7096a) (w 0xb320f4c1e90f4e 0x2f414087a501ca 0x1e9c3da86190be6 0x70c23f42cd83d2))))) (q (q (q (q (w 0x394166867f0d02 0x1ed40f480c308da 0x1cc2061c5f3017a 0x1e9406185f3021a) (w 0x1e92061c7b50c32 0x17cc3d881e99f0a 0xb3606187b50c2a 0x41c3fa87cf0d15)) (q (w 0x2f42ef87b5059a 0x2b0c3fd447f8be6 0x11fc16681070fea 0x11fe05e85df0f6a) (w 0x14c663585310fd9 0x20c42328dcb1a5d 0x11fc29883a7017a 0x1ed430a85f30186))) (q (q (w 0x30e06185f303d2 0xcc43f2802d0fcd 0x2f40be85211262 0x7a623f80c30be6) (w 0x19cc6e58bb91015 0x190456188068663 0xcc60e887b70662 0x16e45618c6b0fc9)) (q (w 0x17cc23f80c303d2 0x2062232c7b5017a 0x201a298c7eb12f6 0x16e656187e510aa) (w 0x7a419884650a62 0x1ed42f2847f0186 0x1782061c5f3017a 0xb3406181e98c26)))) (q (q (q (w 0x1a0a198c7b5017a 0x1ed406185f30c26 0x11fc19885b90662 0x17cc05e87b5059a) (w 0x1d32061c7b50c32 0xba458242cd84d2 0x8de11b858085d3 0x37ba198c4850c51)) (q (w 0x17943d68521062e 0x1ed4061812488cb 0x186423287a488ff 0x1ed46f487b90f6a) (w 0x30c3c2446588fe 0x1ed43098464890b 0x30c016808488cb 0x1782298c7b5017a))) (q (q (w 0x1eb423280bd0a42 0x2b2c28a45b98bca 0x14563da80bd0186 0x14542988c2d0f71) (w 0x119406188830b72 0x184c3d587b50f9a 0x38143c245158f6a 0x30c3d780bd0a63)) (q (w 0x1eba28ac5150f6a 0x30c3da84650a62 0x18643f940c3817a 0x13cc17587b51232) (w 0x14542f287ad03a2 0x30c05e85df01da 0x14542f287ad03a2 0x1ebc3da847f0c26))))))) (q (q (q (q (q (q (w 0x1ed470284848187 0x1e1205ec0c3017a 0x30e145829d01ba 0xaf2076c31d1841) (w 0x2b6c21386970816 0x10f40c6831d0dc2 0x3b2205c28b0a7e 0x1ecc0c680150a7e)) (q (w 0x6360b8848681db 0xa7c107830901d9 0x3b605e828b074e 0x38421e86550815) (w 0x3b43d9859301a2 0x3b63d787b9017a 0x1c0a0b1c1630431 0x3b43c242199f7e))) (q (q (w 0x323c3ee40c38186 0x7fc21e853f0b76 0x1ecc05e828b0b1a 0x33044d68d8481db) (w 0x1ee2205c0bd0b1a 0x2b1c42340ed81da 0x26c434e8b2904c2 0x2eac0be80e101a2)) (q (w 0x3b614580ed0856 0x3445d782130a09 0xa2c4a2829d003a 0x9ac29c4213817a) (w 0x1a6c3748c8f0fba 0x1f84145858d03fe 0x98650380bd0b76 0x982104c2090e49)))) (q (q (q (w 0x1f84109820914b2 0x20cc41c85bb03fe 0x30c2c6828b01da 0x5473940ed817a) (w 0x19dc0b186e10d92 0x390437086c9002a 0x16ec20587e1087a 0x3b43cc87950f3e)) (q (w 0x30e05e80c30b1a 0x4d41dd803b022d 0xa3c4e584270a42 0x3b635a843d053a) (w 0x2b5c0bd826b19e9 0x3b406884271c4e 0x1ba456f845d0e32 0x1b94373869b0d96))) (q (q (w 0x119c6c540ed8dc2 0x355c23b4163817a 0x66c36285630c22 0xa6c14e801d01a2) (w 0x3b4319828d10be 0x148c32d417b887a 0x13dc18f42138b82 0x1484504816312a2)) (q (w 0x3b4319821302f6 0x37ec56b417b887a 0x1824315853b00ae 0x31241ef851d0a46) (w 0x2f40bd85c3163a 0x374151417b887a 0x5ee21e817b1eb6 0x86637281710431))))) (q (q (q (q (w 0xc7e02f802115ad 0x102e02b803b0775 0x5ec32a82e10431 0xe52215c5c3087a) (w 0x66c1f686c50e1a 0x182414f831f15de 0x2c74624851d0a46 0x10f432a81630432)) (q (w 0x58e05e804907be 0x18ac5598c490d95 0x1954215804902c6 0x1ecc06e843d02f6) (w 0x188c16841638186 0x30c0b183a702aa 0xfac1ca4163817a 0x3ce436185230e2a))) (q (q (w 0x10f4568846112e6 0x58c13987b302fa 0xeea0b1c7b9017a 0x3b20bdc38b00ae) (w 0x16ec720844d189a 0x2f42c6843d02f6 0x3b4024821881db 0x10f42dd844d1c82)) (q (w 0x3b63d980bd0b1a 0x25cc1ef83f10d85 0x5f405e85bb15a2 0x58c3dc80ed0f66) (w 0x30e3c287af0186 0x30a018c0310f55 0x233435340c38dda 0x26a446281050212)))) (q (q (q (w 0x3b606e8f3d0516 0x1d34576815f0f91 0x3cf42058b1d06fa 0x1a406e813501da) (w 0x3842076c0bd0b32 0x1eba0b1c0dd1eb2 0x95471740c38186 0x15b42778c370d96)) (q (w 0x281c44d88cb0aca 0x317c51180dd05ee 0x2f42cc80690c56 0x9547178ec082f7) (w 0x30e06187848433 0x9ce1ca83570e2d 0x2f41b3861d01f9 0x30e27880c30f6e))) (q (q (w 0x2c22143c287107d 0x11cc6a042d18a3e 0x30e06187ae863f 0xd5e1c0842d16a5) (w 0xdf61c38fa910c5 0xe5644d84ef08f5 0xe12061c0c30f09 0x10f45e78015199a)) (q (w 0x139c4554015817a 0xf7e3108788870b 0x19f427083750ee1 0xd745354375894a) (w 0x1fe21f6cd5d06ea 0x18843d643f189ae 0x1efa215c7b10817 0xd7c5a980ed081a)))))) (q (q (q (q (q (w 0x2f40728b5902c6 0x118630088d281db 0x108c23084ed15e1 0xd7c076842d0f7e) (w 0x2d642c98f3d02c6 0x482076c0bd01ca 0xdec3658a611636 0x15942cf84ef1902)) (q (w 0x18ac06e88cb1136 0x1f1c6528a608243 0x1c241cc85e30dce 0x25845ab82691232) (w 0x288c1758695176a 0x159418843998c56 0x2bb405b85bc8623 0x98402b805f0f6e))) (q (q (w 0x3741158c090272 0x33468d87b68847 0x164c21182090192 0x2f52211c5bb017a) (w 0x7c421684371436 0x11862c9844d1422 0x1f746c083b10b05 0xb847b5822b0596)) (q (w 0x164c06488850b76 0x82405e813900ae 0x108c3d580e50192 0x2f42c9853d08c2) (w 0x3164151422b8b76 0x374211c0bd13d6 0x16ec05e85930412 0x30c11587ac88cb)))) (q (q (q (w 0x18943f1422b8856 0xdd63db837508ef 0xa8a23dc63d1041 0x1f7223fc85f1842) (w 0x57c02484c5085a 0x11ec0b1836308fe 0x323c0b7826106ea 0x14f423085bb0b26)) (q (w 0x18c41d6447f817a 0x16ec18b8ecf14da 0x15f41e3857e875b 0xa7419c886a878f) (w 0xeb41e3860d0c0a 0x39413787b6875b 0x9be232847f019a 0x1cd42c983ad0b35))) (q (q (w 0x16ec05e8e290dca 0xf1e1c589dc875b 0x34409684658d3a 0x1c241d680e501c2) (w 0x2f471485930dca 0x9bc3d643ad8b76 0x8ae115842b0186 0x108a137c3f11059)) (q (w 0x13843f942098412 0x8ac3dc43f18016 0x11341d887688457 0x32417582610d96) (w 0x314c2c985650272 0x32605e862b1446 0xbcc3ec84310775 0x18ac7278a850ed6))))) (q (q (q (q (w 0x39405e85930b76 0x2bb409b42f381a2 0x11343b4838b0762 0xbcc26782e30d96) (w 0x384068839904c2 0x314c2c980c901ca 0x2f43158a23150a 0x288c13081208193)) (q (w 0x48605e85930c56 0x18ac51183190759 0x14f43dc81210192 0x32621580c30456) (w 0x4861c581bb0b05 0x323c1ba80ed08f5 0x822076c26f0a7a 0x4c407641bb8b76))) (q (q (w 0x32c2076c0bd0b26 0x9946378a9d086e 0x1d2c08b8a2d01da 0x12437286e70d3e) (w 0x1a409a81bb0e9a 0x164c2dd81210262 0x12605e853d08c2 0x3b61378d1b08f5)) (q (w 0x9947148f57138d 0x3443db869d01da 0x12406680e501c2 0x16ec090853d08c2) (w 0x30c3dc80bd0b26 0x1ee2024c0c90856 0x264064804902f6 0x1b547a786968093)))) (q (q (q (w 0x30e23387b68133 0xe9c05e81570f71 0xd2c3b486ca8193 0x122076c56518a6) (w 0x1d8c1dc40c98192 0x2772090c93b0e3a 0x301c1b3417b8baa 0x82605e80490192)) (q (w 0xa72115cc8f0ee1 0x2a24064426199aa 0xbce31d87e28193 0xe52095c12b02f5) (w 0x6c502860d17a6 0x5ee05e83870b26 0x1221b3c0e10255 0x126064820902f6))) (q (q (w 0x32600584e10fdd 0x2aca024c0490f65 0x5a6365885702d2 0x294c46987691565) (w 0xbf439783610696 0x2f42b283870b1a 0x38425d812082f7 0x1cbc1b0817b0e3a)) (q (w 0x34cc1c3858d05fa 0x2c3ce4209817a 0x1243c241ad835a 0x8646b584908093) (w 0x18ac51183b318be 0xc7c2504375817a 0x17dc1d88f31093e 0x10b421b823303ca))))))))) (q (q (q (q (q (q (q (q (w 0x1cb43eb815b03fa 0xc7e05e82651d56 0x28ec3b480b90b21 0x5ec2dd8c53146a) (w 0x2f405784190e5e 0x30ec3db4395870e 0x37446281910733 0x1eda1d6c7a50092)) (q (w 0x23c417942418482 0x8ae252850f0456 0xbce420861d104d 0x1fa21d8c7130f59) (w 0x18941d6409f813e 0x187441643ad8f5a 0x323c3c043b3909a 0xeb2021c2810086))) (q (q (w 0x2a621d6c0bd0186 0x79220cc751170a 0x25e3158b1b012e 0xeb63d28a070759) (w 0x5a61a5856502d1 0x1eba1d6c8a70759 0x18743fc4423841a 0x187441c4431900a)) (q (w 0x107c7d24461904a 0x2842d485fb0c06 0x1eb43d7867b0502 0x1241d387b70f4e) (w 0x19ac497441f817a 0x11ec072886d09c6 0x12410884e10456 0x10e02187f08423)))) (q (q (q (w 0x1eb402482410422 0x21f2108c7a7083e 0x32f4108422b85c6 0x3c4427242418f5e) (w 0x14a42668e350b3a 0x2acc42b87350b8a 0x14f431586cb0dca 0x39b43068a0485c7)) (q (w 0x1a1417185c71566 0x2f42c6834b0aca 0x90406e8a070502 0x84610883ad0092) (w 0x215c39a85c502e5 0x5ce36586e51566 0xcdc1d882110f4d 0x1a7421383c68423))) (q (q (w 0x1192120c6e10e12 0x284472980650e12 0x1962c683430692 0x9062c682410dc9) (w 0x9041168a11068d 0xb6e16d80bd0b1a 0x251c30586670449 0x2f41c384390b1a)) (q (w 0xb8e3998836844b 0x11ec00880431005 0x5ec112804385c6 0x2f421c858d0036) (w 0x218c2e28378844b 0x163429085b31c1e 0xd2e05e872f1a66 0xd2c10480430179))))) (q (q (q (q (w 0x10e42c6801b044a 0xb143f84043817a 0x5360a687b6844b 0x2f42c6801b02f6) (w 0x2f416d806486f3 0x183c0958a9280cb 0xb9c1a482070536 0x8240708d3300ca)) (q (w 0xe1c2c6801b0696 0x149c2aa4065817a 0x4b443183b90776 0xd2c03281790252) (w 0x177c397804306f2 0x10e05e83870b1a 0x1a44384805713b9 0x1a1a032c6c50d9a))) (q (q (w 0x34dc2c08a93007a 0x66c14f860d0c1e 0xf605e83870b1a 0x26a4579820f0a91) (w 0x1594699810d118a 0x34dc343858082f3 0xa8c14f82f50c1a 0x402f83b90042)) (q (w 0x2f42b283870b1a 0xbd411c826080bf 0x17c032803d0413 0x6c1c3856502f2) (w 0x53405e8d330b1a 0xf605e858d0036 0x11cc20982371611 0x218c5498a3b0c16)))) (q (q (q (w 0x2f469983870b1a 0xf4070812b00bf 0x6c1c385df0086 0x12410880bd0b1a) (w 0x27ac701403d875a 0x18c429440438326 0x7942bd814e80cb 0x3dac59186cb0e6a)) (q (w 0xe0c3768c8f05c2 0x6cc021838b0e9a 0x2f42c6813100d2 0x166c032865c829b) (w 0xcf439a8a390af6 0x1d340a68b290672 0x10c5ac838b0706 0x2f42c680690366))) (q (q (w 0x183459a40658dda 0xc020a6c74d053a 0x271c2eb8c030812 0x3dac0af8b230e12) (w 0x5345ac8c8f05c2 0x163403481350086 0x2f44fb8b5307ca 0x1942c680690366)) (q (w 0x177c1d88337017a 0x19601e83ad0092 0x1920a6c4d50c21 0x27cc592406581ba) (w 0x1a42ef872f0a42 0x101c19383e50a5e 0x2f41c3858d16a6 0xb8c603847a829f)))))) (q (q (q (q (q (w 0xebc285874a82f3 0x6c2ef81791146 0x350419b8043017a 0xf942978b590a86) (w 0x16345a98407064e 0xd9c05e814f070e 0xe1c00d814f00be 0xeb42c6803d00ca)) (q (w 0xf602485df017a 0x2be45c18b790e31 0x83c46240439f7e 0xf43c240499352) (w 0x17e0bb8042807b 0x2a2032c67b1e65 0x213a054c0bd0b1a 0x181c1368d370826))) (q (q (w 0x134c0cc81610c0a 0x39ac4a2810f198e 0x2f42c683870516 0x394c5ef410f85ea) (w 0x1cbc48c817b0e32 0x16341c382fd06c2 0xed20a7c2eb017a 0x58621a84f71e76)) (q (w 0x5e63158c3f128d 0x134a0bdc7d302f5 0xe1c145810f1162 0x166402c8328821f) (w 0x6c57086e5017a 0x234a02cc0bd0b32 0x91436080670366 0x16405e859906c2)))) (q (q (q (w 0x1cbc17e83610e32 0xe1c05e85990036 0x5e4033824480b3 0xbf41b080590736) (w 0x2f42cc801b0e5e 0x9ec4d44059870e 0x45c09a4179928a 0x66c1478001002e)) (q (w 0x64e06e82a3053a 0x10cc4698631168d 0x169c2f585ed04d6 0x66636e86fb0dd6) (w 0xa7208bc11704b9 0xb720f2c28d05c2 0x79437386e51706 0x84606e81710da2))) (q (q (w 0x8de09980370271 0x206211cc26f1049 0xfc441c424588f6 0x9b61d982390c3a) (w 0x206a001c003022d 0x45e4068287004a 0x1faa137c0250f51 0x1874423427b8c4a)) (q (w 0x3d644f2428d9052 0x13fc44a429b8abe 0x3043e4819b0902 0xdc00c8aed145a) (w 0xde07281330272 0x30e05e80c30855 0x4344b586a51a71 0x4144f289388547))))) (q (q (q (q (w 0x5c40f280490212 0x1122082c0dd1816 0x844226822d117a 0x5c44638af90376) (w 0x30c05e858701ba 0x1e940e387a68213 0xa2c11a81048423 0x842082c3b10186)) (q (w 0x41405e803d0212 0xcdc05e83bf0762 0x4260ac841a820b 0xb6e3fa85ff1015) (w 0xa6c0cd42dd889e 0x3940f286e10d92 0x12411a899d10c2 0xb7412280e50516))) (q (q (w 0xa7410780368537 0x3024576828f145a 0x39409c8019046e 0x840af89a48033) (w 0xf943ee403791f2 0x3942dd81bb0332 0x18c45d88d228333 0x7c422684490c0a)) (q (w 0x3940dd8199045a 0x640b1816d0422 0x3940f2829b0926 0x6605e82dd048a) (w 0x2f42c380fb0f65 0x6616e82450032 0x8e4062801108f5 0x2f400c80fb8842)))) (q (q (q (w 0x253c3ed85828033 0x120427684ff14a6 0x15fa0ccc0c10f92 0x1a7430586e50b8e) (w 0x360c16b81991d26 0x3cf46048139046e 0x2f42c780e503ca 0x1c241e984568273)) (q (w 0x7c20ccc6e50d96 0x16ec0cc81b51cc6 0x4e40b18211006e 0x79479e81310926) (w 0x3ec16e824501ca 0x6605e80190b1e 0x171c0da8a110b69 0x9b421840378b1e))) (q (q (w 0x3ec24980190263 0x18145464019817a 0xc5c76784570cc2 0x4e6244880a81f7) (w 0xf408283370031 0x9441140198186 0x30e30e88151072 0x254a00cc0190f6d)) (q (w 0x215c56f837b0822 0x159416041059566 0x1f1c3348b7682c7 0x79c40441998a42) (w 0x6ee2788018836b 0x308a0f2c1591045 0x24620f3c1910b3a 0x1a5c1ec83f509ce))))))) (q (q (q (q (q (q (w 0x152c0b180e10a26 0x8342ec88571782 0x16cc7108ae10a42 0x101c2a641f18c56) (w 0x9f43d9420f8a3e 0x1ac436781928423 0x64e2d287470e96 0xadc2c187c70721)) (q (w 0xf0c000825d0e2a 0x614582350cc6 0x1b1c35d80030335 0x18343878717053e) (w 0x1f1c01d8e6d0722 0x82400080ed02c6 0x2f42c385bb18a6 0x140c0c940018762))) (q (q (w 0xbdc50189191c12 0x61d880010412 0x1ea43d680250271 0x640dd8001166e) (w 0x2032000c42b007a 0x73c22540039f86 0x4d40818c231036 0xc3c364819b002e)) (q (w 0x6443158c370e3a 0x183c2818e970b3a 0x28144db89191c12 0x396c286849305ee) (w 0x2f406282090aca 0xe72d89430006 0x98200bca971019 0x5c17b89b703ce)))) (q (q (q (w 0xc4a180c503ca 0x1f92001c0bd1cb6 0x79200bc7f50102 0x374001403b805a) (w 0x40dd8019007a 0xc6c12e852c8007 0x43405a8d970676 0x2d6315828b1b66)) (q (w 0x1264306825d0995 0x144c37380ed1cda 0x1c741ec8c510d92 0x2a145118e4f071e) (w 0x161c6298efb0b76 0x2d405e82fd0c56 0x1fdc040844a826b 0x1ebc0628017005a))) (q (q (w 0x1ecc05a80bd0926 0x187c3f240b5826a 0x6442ce8c23102a 0x79417b89b704c2) (w 0x2d450380bd015e 0x5e00b880a826b 0x2f400b868f0075 0x2d450381350f66)) (q (w 0xf4000800301ba 0x23ea000c1bb0032 0x42c1c940038502 0x14942398f890936) (w 0x138c5fc401787ae 0xee06682eb1232 0x1eb2000c3370001 0x5643dc40b5804a))))) (q (q (q (q (w 0xf405a87a88217 0x165413288dc816b 0xf2413486bd1d9a 0x3945d284fd0412) (w 0x4d63d582eb017a 0x1e9a09cc4e907e9 0xf43d280bd0102 0x1efc12a8e7e8103)) (q (w 0x16ec54281731c9e 0x16542b282090c56 0x14f40408077017a 0x1eac07281350f5a) (w 0x20600c8001016a 0x4d618881db1925 0x20479b809b133a 0x18ac3d580e50412))) (q (q (w 0x20600c8001016a 0xa3c06080ed0565 0x1c4434b81330722 0x393c28e8b850a86) (w 0x312402e805514c2 0x41436580970b86 0x84c2ca85650412 0x1ebc04dc0bd0c56)) (q (w 0x41205ac4230aba 0x260471d40c18d96 0x393c6f940ed9c36 0x25c2e1805514c2) (w 0x20941b880ed0182 0x18ac05e8a230b2a 0x384068855d19ae 0x15621180b5019a)))) (q (q (q (w 0x25e43e822b0271 0xcec7c581351189 0x3e2c04b828b119a 0x15602a80978676) (w 0x26a05ac36f0f55 0x1ebc10680b5166e 0x6401e800100aa 0x6400080970102)) (q (w 0xb3202ac03d0f52 0x82435e408185d6 0x1a7402e80988137 0x1b84629872110ca) (w 0x16540b186e50dce 0x288c73b80810aca 0x371202ec0bd0c56 0x312429380631c9e))) (q (q (w 0x17424b82190b86 0x39dc2b280810a1a 0x18ac05e8a230b2a 0x95474c8ec080bb) (w 0x24644a98c9b0532 0xf84271850d080a 0xdc44728bf901da 0x17406681dd0076)) (q (w 0x18ac2ae85951446 0x2ce201dc53d017a 0xa8c7c5833b0636 0x20201dc03b1b66) (w 0x2f2031ce770412 0x356c74b408191fa 0xec04040998a4e 0x176151805c8077)))))) (q (q (q (q (q (w 0x402a803b0f51 0x5a201dc03d0032 0x18c3d78ae103e2 0x10ec41940638546) (w 0x1c4400b408181ca 0x6645e08419125a 0x2b84675852103e2 0x5e03180810c56)) (q (w 0x17600b80dd00b9 0x12842bc85e31cf1 0x4a40968e3b111e 0x30cc0b180c10bb2) (w 0x33ac29082e9012e 0x165402e80c715c2 0x5c04c862b1446 0x15401d87a9017a))) (q (q (w 0x60008019007a 0x182451140178762 0x68c0f2403b8d5e 0x6417b80bd018a) (w 0xf43d48001002e 0x63c280190c5a 0x114a00bc46d0ae5 0x2d8c52b401983a2)) (q (w 0xd6a01ec8911392 0xa043428ce507e6 0x61c0a440558002 0x49c0588c4680bb) (w 0xc5c26c828b0002 0x407887a680c7 0xb5204bc7a50103 0xb4c3db40b18ce2)))) (q (q (q (w 0x10ac00886230f4a 0x1543d340b5817a 0x1ebc05e80110342 0x1eca02ac0b50856) (w 0xf4405e805502ae 0x15651280010856 0x1eaa05ac1470001 0x10ac3d780c500aa)) (q (w 0x1eda02ac7b1017a 0x15445480c193a6 0x31e05e80110ae2 0xd6402a40d18762) (w 0x37606888a90ae2 0x152070c3d10001 0x3743d340e593a6 0x15c4484805481bb))) (q (q (w 0x1eb2068c0d10c56 0x19406e40c7818e 0x2ca032c0d10f6e 0x2ce3d4848b09c6) (w 0x12a4013890f0806 0x15c402a8065018e 0x41e8800101ba 0x15c407287ac80cb)) (q (w 0x31e31080650656 0x2f403281591d51 0x3a9442c40d1818e 0x3764ea8521142e) (w 0x15c402a86230fce 0x1eb406880c700ca 0x81c0bc40658c42 0x1b246f689450692))))) (q (q (q (q (w 0x150c21a8b7307b2 0x146c28f828b1756 0x262c1f585cc818f 0x49c063806b076a) (w 0x2aea063c3870002 0x1ac203843d086a 0x213c70783a508e6 0x200c4098bab018e)) (q (w 0x49c4e98767050e 0xa2c23c80650002 0x2f7a035c0bd0022 0x39ac650862f001a) (w 0xa2c5d5858d021e 0x1d5c4d5801d05d6 0x1543d387a9017a 0x1ac05e80110f6e))) (q (q (w 0x2f400880c0801b 0x138c15d881480d7 0x742a48cc7021e 0x16b44a282c3016e) (w 0x354407182d9061a 0xc3c0668ce506aa 0x44145887310ea 0x12dc05a8103017a)) (q (w 0x1ba00ec001030e 0x405e81550162 0xc3c1be406f80ca 0x74426881310e6) (w 0x2d4081811100de 0x1543d78187096e 0x4008800d00d6 0xf443d680bd055e)))) (q (q (q (w 0x46405a400d8002 0x1ec200ec0010a66 0x343d2406b80ca 0x1be65e800d87ba) (w 0x1fd4058c10f0151 0x1545d380b58fc6 0x53c0bd8990816f 0xbac05b87e51c12)) (q (w 0x340378055016a 0x1be05e80110f6e 0x238c369872f0de9 0x29841c385c506c2) (w 0x274c3f68a870fca 0x2d603280bd0a42 0x1ebc04b80b10f51 0xcd400680b500aa))) (q (q (w 0x2f400887b700de 0x1ea2037c00107a2 0x53a04bc0bd17c6 0xd243d4876d04be) (w 0xbdc0b581850102 0x1ebc00084b7003a 0x1bc006806b012e 0x443db800107a2)) (q (w 0x5d4021400d817a 0x3600687ac803b 0x1eda004c0091045 0x201a035c0bd077e) (w 0x112c062833b0152 0x1ac05a80550f5e 0x3401986270012 0x1ee202ac0bd00ca)))))))) (q (q (q (q (q (q (w 0x2f4032800d0066 0x1eba037ccbd00d7 0x34037808191fa 0x3644a9406f817a) (w 0x7e4677820b08fa 0x1943f6881b1502 0x1ac02a83a7001a 0x5c32740558c72)) (q (w 0x148402a89d30fce 0x204035800d017a 0x34195800d017a 0x3ac17b82a080ab) (w 0x201414081f50322 0x224423825b0b56 0x240e880af0f5e 0x208c08481231082))) (q (q (w 0x19400680330c4e 0x206a004c001017a 0x5c326403381ba 0x5e29080bd0fee) (w 0x5c17583ab0f55 0xabc00680650066 0x204004862b00aa 0x279a00bc00d017a)) (q (w 0x5c19540338b1a 0xcc0e34017801a 0x7441228521071a 0xcd403787b7050e) (w 0x3402a8009002e 0x263d680bd00ca 0xf4440a400d8e26 0x3403187a6802f)))) (q (q (q (w 0x363d280090926 0x1a5a02ac49300c5 0x120c3708a710abe 0x12417087c90c16) (w 0x287c27a895901d6 0xa2c0ff80e10f56 0x28a2024c0650f62 0x10fc015876d0106)) (q (w 0x19ec2a783050852 0x100c05984e30502 0x1edc3d4848b091a 0x2842548027121e) (w 0x34004861d0092 0x7ca013c0bd0002 0xa0433d819d047e 0x2243db85fd0b52))) (q (q (w 0x2f4004861d00ca 0x85c3b3402b8002 0x2f4013802b0142 0x32f4006800900ca) (w 0x1eba013c0090e26 0x2400087b70202 0x12625687ae8057 0x2450180cd0285)) (q (w 0xac0248001112e 0x3401380090002 0x2600486250f4a 0xec43d380550f49) (w 0x22006c6250926 0x22fc4ac40278316 0x49c0dc87ab1e6e 0xf443d280090002))))) (q (q (q (q (w 0x22015c4930002 0x1ec201ec5bb007a 0xae31087af0056 0x61c342846906d5) (w 0x126000800d0056 0x1ecc258803d0f61 0x4043db862b0092 0x1e9400680010056)) (q (w 0x189431084930762 0x188405e8009108a 0x3c0658a7e8057 0x40c21280f7121e) (w 0x40430e80091392 0x3433d8d1f0002 0xc405e40498f62 0x12a402440318056))) (q (q (w 0x1edc08087af0062 0x1eba024c00d0002 0x340008cbd00ba 0x29c024400d8092) (w 0x3624983b1001a 0x343d8803d0f65 0x12b401887ae801b 0xec4000800d0952)) (q (w 0x189431087a50926 0x166401587a8801b 0x3605e8009001a 0x2f4015cc070f59) (w 0x2e9c3fc4031801a 0x2201ec3b1001a 0xc401e87a703b2 0x343d6403d8f4a)))) (q (q (q (w 0x15601a80008093 0xfa40b084990a8d 0x77c3a5896b0b4a 0x35407383290d42) (w 0x280c27d82f70276 0xa2c56c84af00aa 0xd202ec0490012 0x4004805d002a)) (q (w 0x140c6428120802b 0x39c48c814109de 0xbdc13a80cd01aa 0xa2c56c80011406) (w 0x61c23c80550012 0x400a87af096e 0xfe417c405d8092 0x12dc0c386850f72))) (q (q (w 0x543d787b30002 0x176018803d00ba 0x2efa031c69713b5 0x27741c080630b3e) (w 0x39c0a086a10e16 0xbdc13a80cd01aa 0x61c23c80351406 0x174145804915b2)) (q (w 0x543d784b70012 0x1e940188001007a 0x36006832a802b 0x2f400a88bb0091) (w 0xf60c187c2802b 0xfe44be850707c1 0xcbc17c405d8cda 0x644488813a80c7)))))) (q (q (q (q (q (w 0x1ebc032c4fb0126 0x2d5c4ca406b8062 0x140c04d815d1d16 0x24465891904d2) (w 0xc4c0ca406f85ee 0x232c48c826911ba 0x24132872d05ee 0xc403787b88103)) (q (w 0x1744013876c80df 0x9e000806b00de 0x15402c88a70029 0x16602480090062) (w 0xee4307835d1885 0x1ac25b8387109e 0xbdc02480550002 0x16602c87b880df))) (q (q (w 0x146462188810aad 0xeec037835d0852 0x1dcc1c380670772 0x1ac25b80090ffa) (w 0xbdc02480550002 0x12dc0c3806280cf 0x19a031c66d0002 0x19b42e880630c36)) (q (w 0x1ac00a802700b2 0x9e3d980310002 0x49c4ff8329063d 0x14f400a82af0002) (w 0x12400482f700d6 0x9c018808100aa 0x1c742fb869680b3 0x7f4147842d0466)))) (q (q (q (w 0x65c1e48c4702b6 0x13bc2818c0f02ba 0x994573808100b2 0x15400a82af0e5a) (w 0xc417b80270076 0x14ca01dc0bd0012 0x1e0c0c3803d00e2 0x164201ec4b7100a)) (q (w 0xdd438f81fb10ca 0xe542cf84ef0e3a 0x18ac46589190132 0x15400d8015055e) (w 0x2401882f7004e 0xc601d80bd0092 0x1104018861f0079 0x401d80550012))) (q (q (w 0x1eac0358015004e 0x5605e80490036 0x4013c5990069 0x600a8009017a) (w 0x122004c065001a 0x400487af11fa 0x263228001817a 0x3618b81b90a2d)) (q (w 0x2be402f89f51951 0xd42a784351f82 0x27b420284e302ee 0x5600087b718d2) (w 0x243d3861d0f72 0xc600087b7000e 0x20c201dc0010a89 0x1fec3f58839001a))))) (q (q (q (q (w 0x305425486210062 0x1c3db803b0c3a 0x1b442340318002 0x31a42718015002e) (w 0x153a00ac0010c3a 0x1fd43ff843d0e36 0x1c63484e3002a 0x236c41840158002)) (q (w 0x1fec3f588391066 0xf440038031002a 0x1edc310803b182a 0x179431280010c3a) (w 0x9640898692802b 0x2fc08a8ccf0d66 0x248415f838b0522 0x17140dc8df70b8e))) (q (q (w 0xc618b8599168a 0x3e6a01ec0150055 0x20f2024c7b50ce6 0x204442185db1996) (w 0x1fba02ac04907a2 0x3d7430c813d023a 0xec02480550c2a 0x1ed2024c7ad0d52)) (q (w 0x2fa402487af1852 0x5401e87a70002 0x5600080070f6e 0x136c699888f1611) (w 0x16341c38de7062a 0x290201ec10d12c6 0x247458386d715ea 0xc5c0b7834305da)))) (q (q (w 0x10460f83648093 0x2bd415f85c1058e 0x21bc62e8f891bce 0x994295810d062e) (w 0x12cc26040418b2a 0x4aa02ac00106e2 0x2d641c38137003e 0xaa200fc069064e)) (w 0x7d4023805991aa 0x11e268828103da 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,8892402623948336406568),(2,119989651124386389173518340),(3,12953264180),(4,16980516904),(5,139103321989175),(6,534855081420106551980911419433),(8,139102516093015),(9,314473646348316744244521140240),(10,14295441532),(11,1144031413609152584),(12,684615321202122776),(13,66527433515093),(14,1824027674583572497),(15,257522661221325985209353764889),(17,4462657519995044427008637865156681),(18,123709488275657),(19,959350841390473257),(20,11006353460),(21,117662039375993),(22,16174981321),(23,9298239993621837676584),(24,21103948881977283147418272166668738584),(25,55313042265356193239851081),(26,14295441480),(27,38387970110286942469218345),(28,20937876534428526660670805463234060313),(29,14295441448),(30,20937795382504169069196720699244732441),(32,314473344153885941920671539225),(33,1824027674583572512),(34,104465886683271),(35,1085484621137084456),(36,571997289212993561),(37,972869339471618183),(38,65289669010055928600780935),(39,8486398590298805567528),(40,100609676443681),(42,1135039062593937609),(44,117108995309620),(45,8486403099393105141824),(46,77077913344504815601451168),(47,1824027674583572545),(57,626462949731893429312716677255),(58,84121834545192),(59,1761382),(60,110510113611816),(61,1116976278525190177),(62,84121834528808),(63,90170222338100),(66,1121506263210393624),(67,905329638980591656),(68,110511187370024),(69,5192928275054083547768540939870249),(70,495228912380657396922425835560),(71,16711123029),(72,544992185599828009),(74,38387564200843729929953305),(78,1139543211977138389),(79,100064014549046),(81,968391031362994228),(85,237713202851774116047855476780),(93,3914970567321262461349009656774719),(97,968343195560345672),(98,123703179010133),(100,1139542662221144176),(105,1824004580007124998),(107,1761334),(119,84122639949876),(121,117107988783156),(122,846760851511083048),(124,33854018585804027250221100),(125,21103725755664602350473020748891275308),(126,139102583955577),(127,5192853998652575074272923622055969),(131,136902150586440),(132,1139528367697019001),(133,14228111481),(139,69521536221187227937046600),(141,544997683157966889),(145,9371959417022582866041),(146,16710631448),(151,983142),(152,567521729212760128),(159,136354542051413),(164,8892344071655957995680),(165,1116976278525354005),(166,990388907281792193805437779986),(168,7121267437711665987636),(169,69827377766487),(170,1080990367828877417),(172,17114497145),(176,37782769222615993248432188),(178,130300651741281),(179,1819489987813892140),(191,4686035998007196393489),(192,309514329482587034013875380249),(198,4685909884021946654740),(207,6862981519123384008744),(210,91270472073256),(211,8486403077402872586264),(212,139099831959604),(213,11074052148),(214,1013416029232005144),(217,4685941425711475925000),(218,109959619199048),(219,14647106630235101274133),(223,3837386678228132069383),(224,4169432557562009690129),(225,9298167925025503092800),(228,96218475716648),(229,127005338427432),(230,100616522227752),(232,8322211925),(233,123709421158521),(234,8855337958877063618584),(235,21103969164386584899639153138088656940),(242,116556689252436),(244,1121528812661620808),(245,4685909891720541708343),(246,96768164659240),(247,38387195238940656766492694),(250,96768030212136),(251,8522967767039607234585),(257,138551351550127),(263,3837386691425358962720),(264,14295105608),(265,572024230469443663),(266,68727664771117),(268,38387896287282397079478280),(269,8485894127209840713753),(270,12819341489),(272,76471974546469242857127960),(273,38387859348748908074704921),(274,963870384137904182),(275,227806659780197649962210893844),(276,738659064540209217),(279,103912238129177),(280,9298113859840010592280),(285,9371981886631671308327),(286,1139542655241158743),(288,20106662732432020335905103843214639108),(292,1117019159009239113),(293,2039894),(294,1499260),(295,563000536660869160),(296,37783064370525570110726185),(297,106113677393944),(307,38388006891179600975142974),(311,123709488275528),(312,106114751782952),(313,2109623164542644893753822012416018),(315,34155733477834273908514848),(316,106114751537192),(317,123159731503158),(318,16174981192),(319,123155503390753),(320,132504104607784),(321,132503030603816),(322,11602018593863498179444122817215472223836354977816),(324,77379554458557169306640404),(326,131949851967574),(330,2662693),(331,1013430326977044532),(338,12617809972),(339,1139543212849635529),(340,11007066164),(341,103365100077108),(342,977398229745565748),(344,14905261975772955222054),(354,1139528365683712054),(356,139646366089276),(357,14942191492716252307462),(359,8855473066865884733464),(360,11510574386814631040220793107667329253878427492370),(365,1139520663330553920),(377,126452293746774),(381,106115557187636),(383,139100906020916),(384,1459212463857246245),(385,563003285842657312),(387,106115691372596),(388,131954818097257),(389,8522967780235223162905),(396,572025879065534511),(400,12952436760),(401,314474553042879639991171342361),(402,14362312789),(406,1013432526470570197),(408,1153060609539842261),(409,1139537163924963430),(415,1148557009375273012),(416,4169459613796336648237),(418,12616892456),(423,504453191883726920),(427,36574175399359794083340313),(438,314474553079719074496963362862),(441,3800452665382795665449),(450,4612194978517702336585),(459,1153060609002577972),(460,16174579836),(463,8523332621290379026567),(465,257508152820024850473084444693),(468,8892344059559316553780),(472,1032278),(473,138546921832534),(475,46730922041352),(478,14228103261),(480,13153763368),(482,68010121106633659432599604),(485,68727664713793),(488,14295834777),(490,864775246732394560),(493,9298113876332685008950),(494,1499262),(495,14429241398),(497,954846692275626008),(499,30239120072723),(502,42041399441237385419988460012365594649),(503,1143997876692230165),(507,567522276753776686),(509,8389402689),(511,1139534415213011077),(517,1892438),(519,807162900397206027469699883031),(522,136896043286552),(523,138552692973661),(525,1144053407936053374),(526,8855446084306689687696),(535,508960090381541455),(536,105561572687936),(540,38387859348748909282779161),(544,508963937396793361),(546,3800421132488084480022),(547,122105345167751378073215025),(550,4685981958661636489263),(554,1135039063399112893),(556,119860794826897),(557,8486322025807276703784),(558,572019281593229374),(560,123153758814294),(565,139104395730996),(567,453124442385416927456174727241),(571,118210385412150),(573,1013426472713093184),(583,120960574890132),(586,8486511197329034125408),(590,53330676531248),(611,4685909891720541315093),(612,77380439942808953041780888),(615,68725852823612),(616,11073388584),(621,33249297426088228964261943),(622,2535603291679103700820683603165228),(623,9298239995821734567988),(629,534855082268683806469490794558),(636,633902372972501819285100224537),(644,8389304360),(646,314474552268048816757071593516),(648,33551454891329966674599942),(667,17593863946245),(672,119989097609474187471429636),(680,8486322019207656554536),(681,127008626425952),(685,9445818456958974992544),(688,954873084783132724),(695,4685909891720541642807),(699,47834259382294),(706,311992325771687482215172071449),(721,123159731552352),(727,900803494062653461),(728,6752071343057886674985),(743,9150598488138068787264),(745,4685981958661636341798),(750,633902075796053849198806286529),(752,1144046810798473288),(754,1761400),(755,36573806401420227319767057),(759,9187559482443424260169),(764,16980295801),(794,4685981958111276752969),(795,562985690569449504),(803,892997),(804,8892344071655152361618),(805,9445881507352281227316),(807,7896161326732369788982),(808,136904231075936),(811,959366781020323864),(812,1144051203006005272),(815,5608247083309310836769),(818,240189082819655376915776192516),(838,123708011151415),(839,5839167513),(843,218254266122244),(844,136905372737749),(845,213858904293420),(846,222652312633348),(849,572010485164728345),(852,1032312),(853,116561654743080),(854,38388006963242141405921340),(859,118207700975640),(860,292764215503224854),(861,3350807),(872,62128917159961),(877,1139528367697477686),(878,216057927548972),(879,34155475169369098644021280),(880,217707194990636),(881,563012082338471968),(882,222105241501740),(887,10268180532),(888,38083524748825525051768854),(889,213861052039244),(890,216060075294796),(892,72542264354723865393807385),(895,53332018651161),(896,1744467981481716876943775601147908),(904,3252551),(905,1761406),(908,222657145061452),(910,217709342736460),(913,26374619235),(915,4612240023311276949550),(917,1842040971433844782),(923,1144030862041161821),(924,4685909891720541560857),(927,46734747738132),(929,3285359),(941,1139537157682937943),(944,212949263467218826628199448582),(948,468430990793498671),(949,3542202753600629358668),(955,309519165554809368008336810004),(990,4058752127207096115207),(991,29017724939481407440912404),(992,50583239294995),(995,69827377619015),(998,2039862),(1001,69827377242133),(1006,2292184663456304618860934349520912),(1007,2576175541549215593437579004493896),(1008,69826370822199),(1067,69827377741886),(1073,463922444504735766),(1076,391843406298685460),(1077,572024230469492798),(1079,572017630178107414),(1080,136904298799168),(1091,959370085729984564),(1094,38387564200843729929953321),(1095,53332421566486),(1096,4685981958111276490793),(1104,977365238222078024),(1114,38387564205356125113475113),(1115,1013428127148482695),(1121,4685981958108659130390),(1128,138554572939460),(1129,3320765255823988736044),(1131,968384434159108228),(1133,4685981958109330333737),(1134,4686036006805034360880),(1135,563012080190693401),(1136,972890232944377992),(1138,123709756711113),(1143,3320778767723322187780),(1146,436896997912944672),(1152,118207768879236),(1157,119861063303365),(1160,1343597),(1161,9371513496330056687701),(1164,69827377725500),(1168,571992890495352870),(1170,90168343085148),(1171,14295834788),(1172,563003284903239712),(1174,33854018585810625662386222),(1176,4685909891719199383577),(1177,38387195238940657437827113),(1179,9187046042396271124505),(1181,3320792278522472734724),(1182,138554572898500),(1183,562985691509088288),(1184,139100905914420),(1189,1139528367697231896),(1193,69827377856604),(1195,572010483352567863),(1199,508960090381426720),(1202,4169401049959085973529),(1206,3800358072196287201305),(1207,594266229667752448791673356313),(1208,563017031214399533),(1209,508960090515644448),(1210,4169292949822187552793),(1212,38387195238940656766623769),(1219,436871705521209361),(1223,33854018585804027250196524),(1225,68727664648261),(1231,116561655660596),(1241,106115557081140),(1242,9371594577066536345673),(1247,563017027993190445),(1248,68727060791341),(1250,4685981958661636603974),(1263,279803768539697356875224891396),(1264,968384431541919796),(1268,53332622835737),(1272,117107787350068),(1274,222105711386670),(1276,391851654649405462),(1277,391851654179504153),(1280,572025876515315744),(1289,1013428677710028948),(1291,53332153114644),(1294,1135039063399170237),(1298,1892478),(1301,10268745780),(1303,1139528367697559616),(1305,2576175530365655480172649411510297),(1306,4686036006805437251688),(1314,1153060604707446836),(1318,4169432557562143907857),(1320,68725181661209),(1327,139104395731121),(1328,69827377872990),(1332,136905372737752),(1334,4685981958661636407358),(1335,35735805804564),(1341,1035937873579024425),(1343,140754468872380),(1344,1035945576267300947),(1346,572025879736934494),(1352,9372026932528314458153),(1354,4058752127208035786790),(1361,563003285440184340),(1363,1121506265894813760),(1364,8855337958878606925848),(1369,69827377872958),(1371,1135033556780195901),(1372,1080973869852729385),(1374,139101174267956),(1377,136905372737737),(1379,4685909879624235933721),(1382,66498779058369929702613062),(1387,4169432588350818648072),(1391,69825498669118),(1392,572025878663061551),(1393,22542136057861),(1404,69825498669088),(1413,116556286443604),(1416,328785314934104086),(1420,8389361723),(1427,15033565217),(1429,3837386676580274069545),(1430,4132561602807366795308),(1431,14942425702990713929806),(1434,468430992672219143),(1438,68725986951233),(1439,309514329667076999896604573728),(1440,1013430876732858420),(1442,4685968447310448222249),(1450,572024229395554336),(1451,572025876515348512),(1452,328785314934104084),(1453,247720521641435143),(1459,9298239987574323519652),(1461,1135039060983128228),(1462,4464607518426269147177),(1465,1783478785128718412),(1470,4503229787092090940668270696914985),(1484,8892303531561723240583),(1486,972894630654926900),(1487,3837386668332997222436),(1492,68725986951193),(1494,563012082338439193),(1495,2089231806845254059076751080964100),(1504,563017030140936269),(1508,38388006967750141697253431),(1511,4612194969170645196841),(1514,572019281996005438),(1518,391835709717291015),(1520,2576175538829759720132764454305838),(1523,14295277620),(1524,117108257234996),(1533,563003285842878496),(1535,1139543211977023664),(1536,52232909922324),(1537,468412297619251205),(1538,4464575966839121977352),(1544,1139547609687924788),(1548,38387859321719613729087513),(1553,129756667912356),(1558,572025878461554743),(1559,136904298922177),(1561,572025878663061566),(1562,4686022496006085025847),(1563,2576175541549842782730036271595564),(1565,16980517028),(1568,4686035998007800373303),(1573,1139528917520589001),(1575,35738289143833),(1577,572025879736934462),(1578,314470925970241356379577516064),(1582,571992890830938160),(1585,117108995465268),(1587,571992890495352854),(1588,990910129816936500),(1593,117110606078004),(1602,4686036001855554265096),(1606,328798509677617172),(1608,4686035958421019336712),(1612,7969952820925855989812),(1613,37783101318059662709833774),(1614,74960780054190990072946708),(1619,38386715538020300621275180),(1625,123709689569481),(1626,1080990362527146057),(1627,38387453524891682856165414),(1629,11006279701),(1633,136899399237656),(1641,184665178586120209),(1643,118211795820692),(1652,4686036006804967399511),(1653,572025879535558743),(1655,563003285574426644),(1661,423386197419933721),(1669,136902620463176),(1677,1139534415213011092),(1682,572010484829167648),(1687,1139547611097366728),(1688,47833453633555),(1689,463918595274121235),(1692,391843405828882440),(1697,562985691710447648),(1698,47832447107091),(1699,563017029335531597),(1710,1139534415213011140),(1712,999917878961823879),(1718,123709689569425),(1724,963887429252202568),(1727,16711139382),(1731,16711139430),(1732,1032294),(1734,1819489987276906528),(1735,3837359664329499680836),(1736,68725987065921),(1738,4058752127205888040982),(1747,8522967772538641825847),(1749,1157564208629153856),(1765,139104932864213),(1772,3837138962656239230993),(1773,391843405828792327),(1778,572008833883758630),(1780,2039910),(1781,38387232159450402621153321),(1786,436884902143983641),(1787,38387232159441056772317225),(1792,463904850170945558),(1794,136905372737689),(1796,69827377856572),(1797,4686036006804967137335),(1807,2576143337577404545406726624821264),(1808,572024229798355023),(1814,3837283095438514528281),(1817,508942496182009897),(1824,508967238012370989),(1826,68725987065881),(1831,4612235519711716900941),(1832,468426593351049284),(1833,1819524072808636460),(1851,391835709247488007),(1861,35737148137504),(1862,139101174472756),(1864,140200618278976),(1875,235236717867562655174820413444),(1879,727940178934492589958258294790),(1889,68726724984891),(1892,4685936918815998386249),(1895,572024230267854903),(1902,88255421988844984502124548),(1903,131404123218092),(1908,123705863905296),(1910,436871705521192977),(1912,2039934),(1923,4169450606598088564777),(1924,1639378441399410732),(1939,807160482324201356930176049158),(1943,69823350923296),(1971,14905541230836763295776),(1982,436884902144081945),(1986,3800421132487614603289),(1992,1139531116745236676),(2007,8486511133005321936967),(2010,1153061699789250623),(2013,1035911484024823841),(2015,53331481927712),(2016,571992889958408224),(2018,436896996301938708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613271 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x129c1ce80790799 0x18e00083710146 0x17c4ab8447068d 0x1e32032c31704fe) (w 0x69c3cb8065157a 0x134404e86210f2a 0x18c3c7861d0f3e 0x19600080110f26)) (q (w 0xc5c437810309d5 0x3efc36f40678b76 0x1e5422e8adf04fe 0x1e7c3c683170f32) (w 0x1ae00887930c3a 0x129403386210f2d 0x18743cf878d00d6 0x1ae3cc80110f26))) (q (q (w 0x3904372801d0fb9 0x10f42dd844d0fc2 0x75455e806a803b 0x18c3c784d100ca) (w 0x543db80110f26 0x543c986b70002 0x1ea2032c7b70022 0x188465a406b80c6)) (q (w 0x4402483b080db 0x1be032806b0f6e 0x33c291893b04e5 0x7457c897301b6) (w 0x10f40b886d1031a 0x7600884790ffe 0x3a3415580cd0319 0x403684d1003a)))) (q (q (q (w 0x1b600587a6803b 0x2400e80718f5e 0x1bc032806b0f6e 0x7455e8430803b) (w 0x13443db801100de 0x27d47b3401d8002 0x153462a825700be 0x43f7843d0cbe)) (q (w 0x10dc266876a80cb 0x27141da890b1ca2 0x128c1ef837f0742 0xd74537800f0206) (w 0x357406680f3065a 0x346c1ff850f094a 0x4404f80650fd6 0x35a032c0010fde))) (q (q (w 0x763db80fd003a 0x1ae00084d1124d 0x1db2037c0150f09 0x129c06680731dda) (w 0x335c62583710146 0x188441d40798002 0x20e2ca858f0103 0x334a03cc0790f51)) (q (w 0x334039877b164e 0x312c1b880a3094e 0x96000802519ae 0x12940338621022d) (w 0x94407880b05b6 0x9f404180790186 0x743db847900de 0x20e312865680f3))))) (q (q (q (q (w 0x1cc0128eed0ee1 0x28c25380cd0c4a 0x466b8c4b06e2 0x9412687e4804b) (w 0x1edc00e80790106 0x1ce60c87b8804b 0x3a2c4fa8e531ef9 0x1bc0be8fc100be)) (q (w 0x11aa03cc01d004a 0x1e43d340838002 0x1fca03cc7b70106 0x18740398079049a) (w 0x1ce00e802500de 0x1b3405c87011db9 0x2b8c0218b591622 0x1a40088c1902e2))) (q (q (w 0x3a9a021c0010b32 0x25cc4af803f081a 0x2b8c7df8b591622 0x10c146896502e2) (w 0x1bc3db801100e6 0xe5a01fc01d004a 0x402487fb1b56 0x3a2c79782408087)) (q (w 0x2d6409b80b915c6 0x20e4034847900a2 0x27431088310c3a 0xc1c1a940738002) (w 0x1fec6d58a5f1d1a 0xdc02187eb00e6 0x27431088391062 0x74012806f007e)))) (q (q (q (w 0xde00087b70c3a 0x1bc3db804900e1 0x192021c03f004a 0x12623b85990c4a) (w 0x12413d83ed0191 0x1bc01f80150086 0x1edc00e80250b32 0x8ec04f4015806e)) (q (w 0x994312862112ea 0xdc00a828d0262 0x1874012806f007e 0xac00e87b70022) (w 0x1ed200ac5e50023 0x14c0d240118022 0x764fd83bb035e 0x3042012c6730661))) (q (q (w 0x24c435187f509c6 0xae000880b0fca 0x148431a838712dd 0xdc4b9883a806f) (w 0x1faa01bc52102e2 0xdc4198831012a 0x9403586190056 0x543d6806f0c2a)) (q (w 0xae3db80111b96 0xde40589310fc9 0xfe00082ff14fd 0xdc464c842913d1) (w 0x186400087e50972 0x1df2021c9790a42 0x1fb422c810d130e 0xdc464c86191f22)))))) (q (q (q (q (q (w 0x1854021880d0972 0x29343bd40438002 0x3e443f584590372 0x12e41b88c990c32) (w 0x20cc40588310b16 0x46e586150086 0x10c2f787ae8087 0x1eb4037802b004a)) (q (w 0x1edc0088dcb002a 0x10e0358d0a8057 0x2a443c1858b1bb1 0x3e443098459108e) (w 0x425c83711932 0x10c01281b90f52 0x72021cd7f1b0e 0x184c4238589087a))) (q (q (w 0xe1c0128f8509a2 0xac02187cd0002 0x543d687b700de 0xac6e586510022) (w 0x18543d880110f6e 0x318c3c240118022 0x23200ac00109a2 0x7b422d81f50312)) (q (w 0xa04342855b17ce 0xec03184d10c42 0x4190401d8002 0x239425983c4804b) (w 0x2ada015c00106e2 0x215c48c851916fa 0x18843da83170c72 0x442548c6909c6)))) (q (q (q (w 0x1e9c00a87ad0002 0x1260a980108087 0x6c40f081910555 0xb6416f80f9131e) (w 0x2acc6f586ad137e 0x19600083170c56 0xf8420285df004e 0x12dc5f48a13052e)) (q (w 0x17c2013c0010022 0x317407f82df1936 0x14942e18265068e 0x215c55980650a32) (w 0x18e401386891572 0xf8420283d10ca6 0x12dc5f48a13052e 0xc5c00880490f5e))) (q (q (w 0x10c3d387b50002 0x24b2013c785002a 0x9401340238046 0x15a422a856a804b) (w 0x1344013c0110c72 0x402340438002 0x190c18a8726808f 0x1bd439581608093)) (q (w 0xc542e5874f0eb2 0x2a5428f851b1656 0x16640dc8373070e 0x177c00883b11b12) (w 0x1bd41fb816080cb 0x2cac3b485cb0e9e 0xe1c54a851f0a36 0x3a442cc81b906e6))))) (q (q (q (q (w 0x1c2ef8065100a 0x19600080110762 0x1c6403081670a81 0x1be6c78ad70e3a) (w 0x10bc1c084e31599 0x167c0378c031276 0x10f41c28bcf1e0e 0x2fa423c87b304ca)) (q (w 0xec401a859900ca 0x400880250076 0x1be00086ee80cb 0x1743dc406580ca) (w 0x114425b85e71dd2 0x12dc50983e11b12 0x176000829717d2 0x186c336808b0ff9))) (q (q (w 0x1c02e88050a6a 0x2fa425b8a1307c2 0x1760008599052e 0xbc471980490c7d) (w 0x1db46b6855909c6 0x14d43d984411dd2 0x284c1f084050f72 0x166414b8be9096e)) (q (w 0x1ebc01a805d0022 0x9401d83b100ca 0x400387a70002 0x192a012c7850f6a) (w 0x4a01ac0010ce2 0x5f44df817f1a86 0x4e31583171bea 0x9f44148063101d)))) (q (q (q (w 0x28d41098be08093 0x28d202ec62b1016 0xc7402e8c230b3a 0x314c2dd8a850636) (w 0x17600084d10022 0x35e403186211019 0x402484d100ba 0x35e4031830880bb)) (q (w 0x1242ef84d100ba 0x1e9a024c3b10002 0x4e01280110026 0x16202ec0f30551) (w 0xa040f6845b0392 0x426882af0026 0x18ac71087b30027 0x1663d785710022))) (q (q (w 0x18840098fbb16a9 0x443158025024e 0x168c02c808100b2 0x5942b4401380b2) (w 0x442688013104a 0x42009c3b10002 0x4c02487af175a 0x7bc1914013804a)) (q (w 0x12600887af021a 0x14dc02b80050e39 0x5f449488f5026e 0x16086888f007a) (w 0x218c26d876905a1 0x1ff41c38d33088a 0x223c402861b00b6 0x12400283a7021a))))))) (q (q (q (q (q (q (w 0x32ec69c40058022 0x134414081f500a6 0x143d9803d8002 0x1601280130422) (w 0x186c24a85851061 0x20e4419802d1016 0x4c0128049000a 0x33c6ed89de800b)) (q (w 0x1b447e280db026e 0x4c024c10d02e2 0x163d78005004a 0xbc462783170761) (w 0x4e01287a70022 0x4c3d6801d0f65 0x203a009c005055e 0x144200ec27d0056))) (q (q (w 0x26fc15f82910712 0xc5c7678c6713f2 0xae086862b0872 0xac6c4858d0b09) (w 0xae29e8011003a 0xaac066815f10d1 0x16744a98e0905b2 0x426880110ad2)) (q (w 0x16c27c87fc80af 0x15c402861b0cda 0x741d3803d0056 0x1401280130f66) (w 0x2ac01484ce800b 0x1bac0b6826b11ba 0x168437286dd0596 0x393c18e831b146a)))) (q (q (q (w 0x1ef400085930c56 0x1ec41858bc88027 0x80410f819e803b 0xff444385b713e2) (w 0x18e42b480430782 0x42ef84d10022 0x172002c7b5000a 0x1f1c3b040298002)) (q (w 0x20346fb8fc116ae 0x263a015ca7b036a 0xbcc5598d43190a 0xe8c0dc81b1056e) (w 0xac0348b59026e 0x453d8b5b0c6e 0x2d5c0eb8c2c8057 0x18dc512862b1f82))) (q (q (w 0x44016802b0ae2 0xac500828c8057 0x4446f816f0022 0x3c9a015c025000a) (w 0x11d46a28d310aee 0x1b8408687110d2e 0x14dc5ee863700d2 0x43409b86b9127e)) (q (w 0x10401c403d8022 0x5f4008827d0f66 0x7dc6c44039807a 0xac01c8f850436) (w 0x532015c005004a 0x17243a787430e46 0x18ac6428ab310ae 0x6e40d882f30073))))) (q (q (q (q (w 0x2e41d182b7056a 0x1a42cc8b59026e 0x81c70f403d8002 0x6e44b68c050366) (w 0xda2020c0690b32 0x844c98edd052a 0x301402080a51c5a 0x1a42cc81b912da)) (q (w 0x20c2010c0010c56 0x10e41387fd0292 0x1eb4218814908c1 0x5c40b680430082) (w 0x4423c803d02d6 0xe41d840438422 0xe8c0d882b7056a 0x11e45ac81370172))) (q (q (w 0x84403485990022 0xe600080430ae2 0x1eb43d381490f5d 0xe601c816b02e2) (w 0x1eca010c0210079 0x329c61b40398072 0x2be44a982151632 0x18ac5aa86e309f6)) (q (w 0x1eba01ec0390022 0xf601e804384de 0x1b7415e870f081d 0x15fc2d087c70c1a) (w 0xc6c18e8a350b06 0x209c0dc8c530b76 0x5c402140578b2a 0xe402b803d807a)))) (q (q (q (w 0x1eb2021c3b10022 0x94002802b007a 0x27c4079848e807b 0x18742008779073e) (w 0x24f42b388d10382 0xdc449381910f72 0x18e4021803d036a 0xac01c85950bbe)) (q (w 0x40028011004a 0x6444888a34807b 0x1ec42ca896d0b76 0xac01e80110072) (w 0xec42058025000a 0x4346488d388073 0xf6008821100d2 0x72021c0550f51))) (q (q (w 0x44111803d0b2a 0x167c2818952803b 0xe400e8004807b 0x3ed467d401d804a) (w 0x20340dc8e011b2a 0x1fd430d866f14f6 0x4343d9802d0bc2 0x1547c28d8880ab)) (q (w 0x9401c802b000a 0x12401c4055803a 0x1bc202bc055004a 0x16fc30483f712e2) (w 0x6e46ca82bf057a 0x154a02cc595021a 0x15c02c87b10086 0x9401c802b0c72)))))) (q (q (q (q (q (w 0x1542ef801d0022 0x1243d74043800a 0x96012803900aa 0x1e9c3dc80350ed9) (w 0x1654220801d004a 0x1401580550086 0x17a471640058f6a 0x1406b87ac803b)) (q (w 0xae00287a4804b 0x5c7298b2f167d 0x18dc10783030686 0x29ec028861f05b2) (w 0xf441ea8c73101a 0x443118479000e 0x5e00a87850002 0x138c27385b10045))) (q (q (w 0xcc48c8bc10ffa 0x18ac6758ae10a42 0xb640038be90b32 0x441ee800118e6) (w 0x1ebc00b87850c46 0x56012802b002a 0x2d0430f84e30591 0x1e140008c7305b2)) (q (w 0x56008802b002a 0x2b8c5ee86650eed 0x5e0b88e450da2 0x72011c1b716b1) (w 0x71475789750602 0x3b0c01187d31cee 0xdb436c870505ca 0xd5c38c86f30e3a)))) (q (q (q (w 0x1a43158219007a 0x69410e8044803b 0x2f9c00781cd03da 0x426883450052) (w 0xcc46f82108067 0x5443fa40358022 0xe600085df005a 0x1ecc00880170065)) (q (w 0x943d780350072 0x3a00bc0150056 0x2e741838be7009a 0x32cc3d3800106e2) (w 0xac01a84b311ca 0x5e3d48017002a 0x4028801f0f61 0x8c7df8b72806b))) (q (q (w 0x9400b8e4502e2 0x4400a802b0066 0x1ec40b5801e8047 0x188c3d380010752) (w 0x7e3d987af08f2 0x13bc58c89c10a19 0x8c00f846f003a 0x5c23c8623006a)) (q (w 0xac0028033004a 0xac1ee8011002a 0x29ec016883a800b 0xcc00285950b1e) (w 0x163da802b0c46 0x185c0024015824a 0x28742fa845a802f 0x15ac2b483770406))))) (q (q (q (q (w 0x18e426882a50c52 0x400286150022 0x5e00b87ac803b 0xa941a682fb033d) (w 0x67a00fc0010c52 0x8e17d89b304e2 0x134415682d912ad 0x400284b50f5e)) (q (w 0x7401d878b1986 0x27e2012c005066a 0xc5c56380371f5e 0x26d459e402b821a) (w 0x20e4101845b0506 0x4431c861303d2 0x7425a82ad0c2a 0x400284d1066a))) (q (q (w 0x185401580270067 0x9416c806b002e 0x7426882ad096a 0xae0008005066a) (w 0x1be201ac5211b21 0x1f943f580350066 0x7425a80250056 0x1400b801100d6)) (q (w 0x29a43d74025866a 0x434700402b9882 0x4401580168067 0x24cc3d7402b800a) (w 0x3e1441840398f2e 0x12d401c8c33006e 0x44016802b097a 0x9400b80050c2a)))) (q (q (q (w 0x30d43d94025862e 0x1ec401280110c56 0x12012c0050c2a 0x963d280251de2) (w 0x7bc402402b802a 0x185402386130ffa 0x5c015810d004a 0x86c5534037800a)) (q (w 0x18542ef802d006e 0x5c0158025000a 0x3c00f801c805b 0x145f384d10052) (w 0x9c156401d8002 0x401684d1003a 0x18e425c84de803f 0x1ea400080050022))) (q (q (w 0x5c01580119f0a 0x146f4801f005a 0x1434c87ae803f 0x3c01187fa804f) (w 0xa41568be7096a 0x400284d1003a 0x540138010803b 0x9400f801d002e)) (q (w 0x1e9400286150f62 0x4430c80048023 0x464888952800b 0x15445cc818f0095) (w 0x1884044804f034a 0x56258800109a2 0x5e007807d0aa1 0x267a00ec2291045)))))))) (q (q (q (q (q (q (q (w 0xcd42688005002a 0x4200ac0010a7a 0x1400a879f0462 0x1eb400487b709a2) (w 0x563d6861d0002 0xa9200fc0ad0839 0x1d40d281c91282 0x72c4a040238002)) (q (w 0x5c03e80f5034a 0x403f8023001e 0x203c0bb82768047 0x134401187b6804b) (w 0x238400f40278002 0x6940278d61079e 0x2244f0801703ea 0x4268807f0c42))) (q (q (w 0x18e4017401f8962 0x7c0138001000a 0x1e1429e87ad002a 0x7e00883b0802b) (w 0x206a014c58f173d 0xae41188070062 0x1ec2016c3fb0f6d 0x1aec38b402f801a)) (q (w 0xa4c59a8391022a 0x248415f85c50aea 0x6e45a280311bee 0x17c6c64037862e) (w 0x5643da403982ee 0x64401487b08077 0x1edc2798251003e 0x1431087ab0bbe)))) (q (q (q (w 0x3bc46b83ce803f 0x14c3c1814508c6 0xa40f1890104c6 0x12c42c781b9001a) (w 0x6440d587b10002 0x564310801f1876 0x7e3d28001000a 0x18434e83e70f81)) (q (w 0xdc39b81b5037e 0x6e401481e30562 0x1ec453d81590056 0xb461d81910c42) (w 0x1e9400f80050bbe 0x1e143d680150f6a 0x12c4310802e803f 0x1eb400a87850762))) (q (q (w 0xae00287aa8053 0x2b7c01580390049 0x7c00a8029062e 0x1bc3da87a50762) (w 0x7e0e481a4802b 0x200200ac0150f09 0x72012c79b000e 0x243db8417006a)) (q (w 0x54002815909a2 0x369c3ad401d8002 0xbe18b8deb0053 0xc5c017858f0051) (w 0x1f7a014cc410f6e 0x11b43158599069e 0x894162864f07b6 0x124c00280290fce))))) (q (q (q (q (w 0x42401640298bbe 0x14249801d0052 0xd4013401d802a 0x244c12787b6804f) (w 0x124c01381091046 0x9e000800502b2 0x1edc11e82650939 0x1fba014cc41062e)) (q (w 0x211a016c7e70236 0xb401488230236 0x56400a801d004e 0x310400c401d800a) (w 0x56400e878b0f3e 0x23ba00cc015000a 0x11b450b847d01d2 0x13cc2a781d109e6))) (q (q (w 0x147c0bb81d117f6 0x1ed200ec1d11b22 0x191c4a940198032 0x11b40ac880508fa) (w 0x14f43fb81c303a2 0x142498007145e 0x6400a87850002 0x560008019004a)) (q (w 0xaa00cc0050215 0x563d280150dfe 0x431584d11249 0x24641778a32804b) (w 0x1874415402782fa 0xa6002881f03a2 0x1962016c56f0249 0x1e941d3802d003a)))) (q (q (q (w 0xac30b86130f5a 0x15bc042401d802a 0xac30987b903d6 0x5430b87ad003a) (w 0x1f9476487f2805b 0x184c015802d0fda 0x7430a86170f5a 0x24c420d401d802a)) (q (w 0x208430b833f0f5a 0xe9c08380050fee 0x1b6a016c08f0002 0x1401687f10c2e) (w 0x1eda016c01d002a 0x5401680051a5e 0x962798024805b 0x94017c68f105d))) (q (q (w 0x9601586130c2e 0x1ee4013c4f3004d 0x1e9c309802b004a 0xb43d283a7020e) (w 0x1ee2012c01d002a 0x13cc26886130022 0x1ea201ac0010056 0xac01a8027126e)) (q (w 0x1a0430b84c8804f 0x14f400a81270f4e 0x940168027000a 0x1ecc3d28015003a) (w 0x40028560804b 0xb639c87ac804f 0x1edc2368cbb1545 0x1344002841b105e)))))) (q (q (q (q (q (w 0xac01686130002 0xb600a801d0c2e 0xac19281810f59 0x5400e8617005a) (w 0x110c5d4402d8f4a 0x33a43fc80870ef2 0x430b832509a2 0x185c309802e806b)) (q (w 0xbe00a801d0056 0xbc01a8a8114a1 0x18540028617064a 0x74012802d0056) (w 0x143554025802a 0x96012802d8002 0x33ba017c9790495 0x185c1928827098e))) (q (q (w 0x3bc40158615005e 0x1e9400e8015004a 0x1edc31085f8802b 0x9600080ee803b) (w 0x2502017c0011489 0x415240358002 0xe6000899e806f 0x6a201ec0010441)) (q (w 0x40a840438002 0x11e00084d0808b 0x142003c001000d 0x403f40498002) (w 0x1360008a2a8097 0x5a000c0010745 0x13e023804b116e 0x5c01a8075003d)))) (q (q (q (w 0x13c023804b004e 0x1eb400488330f32 0x7443db8571002a 0x3441a40178056) (w 0x940218204803f 0xa9c324803f0486 0x12c400f867917fe 0xc4405401f8c2e)) (q (w 0x343da4025906a 0x185c00f8025095a 0x5401581d10f5a 0x1c3d380170f6e) (w 0x12ac018878e803f 0x185c3c6879b001a 0x7c3ca894b035a 0x7443db8015000a))) (q (q (w 0x210a00fc0170056 0x12b43ff800d0c2e 0x20cc3cc88290016 0x1edc00a8017003e) (w 0xec200bc02b03a2 0x5e00b802b03a2 0x11c002804f0071 0x7c09f87ac803f)) (q (w 0x15c400a87af1c0a 0x1eba00fc02b0f0a 0x343894025802a 0x185c3da806f095a) (w 0x24844df8284801b 0xc5c5a285c70b8a 0x31409185cf0c56 0xc60dc862702b2))))) (q (q (q (q (w 0x1ed201aca690f69 0xc401ac0350986 0x940068005000e 0x360158017003e) (w 0x26fc307829109b9 0xc5c49083190f8e 0x163c31581b91bee 0x360068784802f)) (q (w 0x1eca00fcb6b006d 0x743d8400d801a 0x1eb430b8621107a 0x2adc356401d83a2) (w 0x7431083170c72 0x3141d8802b001a 0x1c3d380250056 0x9401580c50f5a))) (q (q (w 0x7401a8024803b 0x3143108792803b 0x743cb86150f36 0x36012800d0056) (w 0x1eca00ec0470045 0x1cfc3df400d801a 0xc602383988047 0x143d582670021)) (q (w 0xc4008c317002a 0xc63898493008e 0x430780230f55 0x17146f282bf1242) (w 0x540028b450b1e 0x8e0dc83170926 0xa9c5ff802f1dbd 0x3274017c679007e)))) (q (q (q (w 0x207c424814b00f6 0x49c30b80050046 0x32340da402380ee 0xecc0f2802f07de) (w 0xd6093800502b2 0x8c01a80291095 0x1ec2011c6170926 0x143d58621002e)) (q (w 0x3401280310046 0x1efa00bc7130bca 0x5bc51940239a8e 0x1eac0628011008e) (w 0x17e43db862b137e 0x140ac8123062e 0x4600b800d004a 0xa60168ac30f69))) (q (q (w 0x205a018c0250022 0xd618b8b0b0066 0x1eb201fc0110f69 0x209a019c3170066) (w 0xfc30a80330d1e 0x5c0088005006a 0x443548031001a 0x116c12381ec8023)) (q (w 0x117c3d382810006 0x9a001c0470c42 0xc01587b7045e 0x240238011001a) (w 0x1b43db4003804a 0x1a3401788028013 0x167414485dc802f 0x1a14280895301be))))))) (q (q (q (q (q (q (w 0x854596402788be 0x9c3d3402f8906 0x188400281590f56 0x4401280170762) (w 0x9200bc00d0926 0xc600880278012 0x15c40028021100d 0x10403483b68043)) (q (w 0x430780228067 0x215c15f82b90b8a 0x6e42c7862b1566 0x140401789528047) (w 0x8c18d831d0b5e 0x4400a80210066 0xc09380170926 0x86018862b001a))) (q (q (w 0x321406f8501044d 0x188453d880d00d2 0x5c01880210056 0x124c1d8800d0006) (w 0x74a001c6170f6a 0x41c3da4017800a 0x2042010c017074e 0x1eb2011c82b1f0a)) (q (w 0x8401181071f0a 0xc00b87a70052 0x4bc00680250022 0x1ecc0128003002e) (w 0x165c45a40038f4a 0x182c39f876a801b 0x2db42bf8c01081a 0x42ca85bb1122)))) (q (q (q (w 0x2eba000c1b91186 0x2704307847106c6 0x462808a510906 0x206c027815500cd) (w 0xc01284ad0bbe 0x860028617103e 0x1edc002801d0f21 0x1e5c16780668047)) (q (w 0x177c01e804f0956 0xa6012800b0006 0x1e3c3fa88a100cd 0x3c2423e402f8926) (w 0x10dc1af87470bd6 0xe0c0de88d30d36 0x29b42e986070c62 0x1f8418b834110d6))) (q (q (w 0xbc00480318b76 0xa40aa80250016 0x8c00185df0f6e 0x2e31087b1002a) (w 0x128c08f804d001d 0x1464302857d06fe 0x3e2dd8bd50cba 0x2c30b801d0f35)) (q (w 0x13c3c2400b8f6e 0xf2c010401d804a 0x8600387a70c56 0xd4405d82791551) (w 0x94c1f1891905b2 0x29843c68c53061e 0x843cb85bb1c16 0x177c00a800502aa))))) (q (q (q (q (w 0x2e00e80030016 0x204418b8249001d 0x185c0258801107a 0x1e6c0238007095a) (w 0x185c001801d0016 0x19a003c621004a 0x2425587b10b0e 0x2492005c003004a)) (q (w 0x2c3158005077a 0x3ea005c5e5008e 0xd043d581bd0062 0x1418b8e0b0ba6) (w 0x9c007c0030b76 0x2c00185df02aa 0x4c403401d8926 0x16ec5308047002a))) (q (q (w 0x4e001800518a6 0x1b943de80d30021 0x1f8451a85a10f52 0x4c629831d0b76) (w 0x554249800f003a 0x1c00580030bbe 0x1e31085e50f62 0x1c00188db0f61)) (q (w 0x2631080250012 0x18e47198621156d 0x18ac0038c35062e 0x2004c0030012) (w 0x1eac3c287b10b2a 0x1bc2498015000a 0x188400180070012 0x92000c6170f6a)))) (q (q (q (w 0x2d9a003c001002e 0x18a42b580370cea 0x14403881f097e 0x11c00f4009808e) (w 0x3e00387b48017 0xc9431c800b0071 0x1402380070012 0x401280030bbe)) (q (w 0x2e65b847a8013 0x18ac61a8c2f0fed 0x6e42dd858b0016 0x201c40f8b0b097e) (w 0x37a4007400b800a 0xc94008c62b186a 0xc01280090016 0x3a003c001000e))) (q (q (w 0x1ea4003802510e2 0x1c1d3802c800f 0x11ec00683328013 0x1eb430a87b703a2) (w 0x40038009001e 0x2e0028003004a 0x2e00580110005 0x1eb4005888d0829)) (q (w 0x40038009001e 0x18543d6821b0006 0x1c0008009001e 0xe0f2881e8003) (w 0x3bc43da80010031 0x1894000c7a50002 0x260158325000f 0x2600485090055)))))) (q (q (w 0x188c42080911095 0x1400180090002 0x1e00387ac8007 0x124692813f0f5d) (w 0xec001400b8002 0x1c002802b0016 0x1ff2001c0010c32 0x6c2c78599008a)) (w 0x4311802b0236 0x1c3da80030012 0x10c32 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h59 h64 h79 h92 h114 h116 h122 h123 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4076,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1062 85),(R u101 Z1939 101),(R Z2910 u116 116)⟩,⟨Z183,Z1225,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3308⟩,⟨(R Z510 u78 78),Z1537,(R u14 Z2348 14),Z3612⟩,⟨(R Z802 u15 15),Z1770,(R (R Z2618 u59 59) u179 179),Z3916⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4122,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1107 85),(R u101 Z1995 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨Z370,(R (R Z1313 u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨(R Z559 u79 79),(R Z1576 u15 15),Z2388,Z3668⟩,⟨(R u114 Z922 114),Z1809,Z2768,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4153,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),Z2030,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u1 Z421 1),(R (R Z1388 u89 89) u92 92),Z2267,Z3470⟩,⟨Z613,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2439,Z3773⟩,⟨(R Z957 u17 17),Z1851,Z2814,Z4022⟩⟩,⟨⟨Z157,Z1197,Z2055,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z473,(R u14 Z1506 14),(R (R Z2325 u105 105) u125 125),Z3521⟩,⟨(R u14 Z689 14),Z1725,Z2487,Z3867⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2862,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4104,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨Z187,Z1231,(R (R Z2164 u105 105) u122 122),Z3312⟩,⟨Z520,(R Z1547 u78 78),Z2358,Z3639⟩,⟨Z823,Z1774,Z2653,Z3923⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4129,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),Z2011,(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨(R Z376 u136 136),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2253,Z3359⟩,⟨Z566,Z1580,(R Z2404 u15 15),Z3694⟩,⟨(R u114 Z927 114),Z1819,(R u114 Z2790 114),(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4165,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1169 85),Z2035,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),Z2271,Z3491⟩,⟨(R Z617 u92 92),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2457 u44 44) u176 176),Z3816⟩,⟨Z968,Z1866,(R Z2829 u53 53),Z4030⟩⟩,⟨⟨Z161,Z1202,Z2060,Z3293⟩,⟨(R u14 Z477 14),(R u14 Z1512 14),(R u14 Z2333 14),Z3545⟩,⟨(R (R u14 Z696 14) u142 142),(R (R Z1737 u33 33) u50 50),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3872⟩,⟨Z1027,(R u37 Z1908 37),Z2875,Z4055⟩⟩⟩,⟨⟨⟨⟨Z35,Z4111,Z35,Z35⟩,(R u21 Z1082 21),(R u37 Z1971 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z270 u5 5),(R u57 Z1248 57),(R Z2169 u122 122),Z3318⟩,⟨Z532,Z1554,Z2369,Z3645⟩,⟨Z883,(R Z1787 u33 33),Z2657,Z3929⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4134,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),Z2020,(R u57 Z3117 57)⟩,⟨Z403,Z1352,Z2258,Z3422⟩,⟨(R (R Z587 u44 44) u140 140),Z1588,Z2413,Z3752⟩,⟨Z941,Z1825,Z2794,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨Z139,Z1187,Z2045,(R Z3210 u122 122)⟩,⟨Z462,(R u21 Z1467 21),(R u37 Z2281 37),Z3498⟩,⟨(R u14 Z672 14),(R Z1653 u92 92),Z2472,Z3821⟩,⟨Z972,(R Z1870 u116 116),Z2838,Z4034⟩⟩,⟨⟨Z172,Z1213,(R u57 Z2074 57),Z3300⟩,⟨Z489,(R u14 Z1516 14),Z2340,Z3551⟩,⟨(R u14 Z790 14),(R u114 Z1752 114),Z2594,Z3902⟩,⟨(R (R Z1039 u92 92) u116 116),(R u37 Z1913 37),(R (R Z2885 u64 64) u184 184),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1102 u150 150),(R Z1983 u167 167),(R u123 (R u121 Z3029 121) 123)⟩,⟨Z332,Z1305,Z2188,Z3322⟩,⟨Z541,Z1562,Z2382,Z3661⟩,⟨Z900,Z1797,Z2667,Z3936⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1143 21),Z2025,Z3158⟩,⟨(R u1 Z408 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2263,Z3428⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1609,(R Z2432 u79 79),Z3757⟩,⟨Z945,(R (R Z1842 u44 44) u164 164),Z2806,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z151,Z1193,Z2050,Z3231⟩,⟨Z469,Z1500,(R u37 Z2296 37),Z3505⟩,⟨(R u14 Z681 14),(R Z1657 u92 92),Z2483,Z3825⟩,⟨Z990,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2842,Z4043⟩⟩,⟨⟨Z177,Z1219,Z2117,Z3304⟩,⟨Z501,(R u14 Z1520 14),(R u14 Z2344 14),Z3606⟩,⟨Z794,(R u114 Z1757 114),Z2610,Z3908⟩,⟨(R u21 Z1046 21),(R u101 Z1935 101),(R Z2906 u116 116),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4077,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1066 85),(R u101 Z1941 101),(R Z2911 u116 116)⟩,⟨Z184,Z1226,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3309⟩,⟨Z512,Z1539,(R u14 Z2349 14),Z3613⟩,⟨Z820,Z1771,(R (R Z2619 u59 59) u179 179),Z3917⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4123,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z371,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2218 u105 105),Z3328⟩,⟨(R Z560 u79 79),(R Z1577 u15 15),Z2390,Z3670⟩,⟨Z923,(R Z1814 u97 97),Z2769,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4162,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1159 85),Z2031,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z429 u137 137),Z1447,Z2268,Z3471⟩,⟨(R Z614 u92 92),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2444,Z3774⟩,⟨(R Z959 u17 17),Z1855,Z2815,Z4024⟩⟩,⟨⟨Z158,Z1199,Z2056,(R Z3261 u125 125)⟩,⟨Z474,Z1507,Z2329,Z3522⟩,⟨(R u14 Z690 14),Z1727,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3868⟩,⟨(R (R Z1013 u28 28) u148 148),Z1905,Z2863,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4105,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1079 21),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨Z188,(R u57 Z1239 57),(R (R Z2166 u105 105) u122 122),Z3314⟩,⟨Z521,(R Z1550 u78 78),Z2361,Z3641⟩,⟨(R (R Z824 u78 78) u79 79),Z1775,Z2654,Z3924⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4130,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,Z2016,(R u57 Z3106 57)⟩,⟨(R Z377 u136 136),(R (R Z1339 u89 89) u122 122),Z2254,Z3372⟩,⟨Z567,Z1583,(R Z2406 u15 15),Z3697⟩,⟨(R u114 Z929 114),Z1821,(R u114 Z2791 114),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4166,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),Z2042,(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R Z455 u89 89) u105 105),(R u21 Z1458 21),Z2272,Z3493⟩,⟨(R (R Z644 u5 5) u15 15),Z1640,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3817⟩,⟨Z969,(R Z1867 u116 116),(R Z2830 u53 53),Z4031⟩⟩,⟨⟨Z162,Z1203,Z2061,Z3294⟩,⟨(R u14 Z478 14),Z1513,Z2335,Z3546⟩,⟨Z777,Z1749,(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3895⟩,⟨(R Z1036 u92 92),(R u37 Z1910 37),(R (R Z2880 u64 64) u184 184),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4112,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1083 21),(R u37 Z1972 37),(R u123 (R u121 Z3026 121) 123)⟩,⟨(R (R Z297 u69 69) u78 78),(R u57 Z1251 57),Z2170,Z3319⟩,⟨(R Z533 u15 15),Z1557,Z2372,Z3647⟩,⟨Z894,(R Z1788 u33 33),Z2664,Z3930⟩⟩,⟨⟨⟨Z87,Z4137,Z87,Z87⟩,(R u21 Z1140 21),Z2021,(R u57 Z3118 57)⟩,⟨Z404,Z1353,Z2260,Z3424⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1605 u79 79),Z2414,Z3754⟩,⟨Z942,Z1831,(R u114 Z2796 114),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z141,Z1188,Z2046,Z3211⟩,⟨Z463,(R Z1470 u157 157),(R u37 Z2284 37),Z3500⟩,⟨(R u14 Z674 14),(R Z1654 u92 92),Z2474,Z3822⟩,⟨(R Z985 u81 81),(R u37 Z1873 37),Z2839,Z4035⟩⟩,⟨⟨Z174,Z1215,(R u57 Z2076 57),Z3301⟩,⟨Z495,(R u14 Z1517 14),Z2341,Z3557⟩,⟨(R u14 Z791 14),Z1753,Z2600,Z3903⟩,⟨(R (R Z1040 u92 92) u116 116),(R u101 Z1932 101),Z2889,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4117,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u123 (R u121 Z3036 121) 123)⟩,⟨Z336,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨Z542,Z1566,Z2383,Z3663⟩,⟨(R (R Z906 u17 17) u50 50),Z1798,(R Z2670 u50 50),Z3937⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4150,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),Z2026,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z414 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2264,Z3430⟩,⟨Z600,Z1614,(R Z2434 u79 79),Z3765⟩,⟨Z946,(R (R Z1843 u44 44) u164 164),Z2811,Z4017⟩⟩,⟨⟨Z152,Z1194,Z2051,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z470 14),Z1501,(R Z2299 u173 173),Z3506⟩,⟨(R u14 Z683 14),(R Z1658 u92 92),Z2484,Z3854⟩,⟨Z992,(R u101 Z1889 101),Z2852,Z4046⟩⟩,⟨⟨Z178,Z1221,Z2135,Z3305⟩,⟨Z505,Z1527,(R u14 Z2345 14),Z3608⟩,⟨Z795,(R u114 Z1758 114),Z2613,Z3909⟩,⟨(R u21 Z1050 21),(R u101 Z1936 101),(R Z2907 u116 116),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4078,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1958,(R u57 Z2923 57)⟩,⟨Z185,Z1227,Z2154,Z3310⟩,⟨Z515,Z1541,Z2350,Z3632⟩,⟨Z821,Z1772,(R (R Z2643 u113 113) u116 116),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4124,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1110 85),(R u101 Z1998 101),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z373,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2250,Z3351⟩,⟨(R Z564 u79 79),(R Z1578 u15 15),Z2394,Z3689⟩,⟨(R u114 Z924 114),(R Z1817 u97 97),(R (R Z2776 u50 50) u53 53),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4163,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),Z2033,Z3198⟩,⟨(R u65 Z434 65),(R u21 Z1449 21),Z2269,Z3488⟩,⟨(R Z615 u92 92),(R (R Z1630 u64 64) u160 160),Z2450,Z3800⟩,⟨(R Z962 u17 17),Z1862,Z2823,Z4025⟩⟩,⟨⟨Z159,Z1200,Z2057,Z3291⟩,⟨Z475,(R u14 Z1510 14),Z2330,Z3524⟩,⟨(R (R u14 Z692 14) u142 142),Z1730,(R u114 Z2586 114),Z3870⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1906 37),Z2869,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨Z189,(R u57 Z1242 57),(R (R Z2167 u105 105) u122 122),Z3315⟩,⟨Z522,(R Z1551 u78 78),Z2366,Z3642⟩,⟨(R (R Z825 u78 78) u79 79),Z1782,Z2655,Z3925⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4131,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),Z2017,(R u57 Z3111 57)⟩,⟨Z399,(R (R Z1340 u92 92) u122 122),Z2256,Z3384⟩,⟨Z576,Z1584,Z2409,Z3703⟩,⟨(R Z930 u81 81),Z1822,(R u114 Z2792 114),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4167,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),Z2043,(R (R Z3207 u122 122) u125 125)⟩,⟨Z459,(R u21 Z1461 21),Z2276,Z3495⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1647,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3818⟩,⟨Z970,(R Z1868 u116 116),(R Z2832 u53 53),Z4032⟩⟩,⟨⟨Z163,Z1205,(R u57 Z2067 57),Z3298⟩,⟨Z479,(R u14 Z1514 14),(R u14 Z2336 14),Z3547⟩,⟨(R u14 Z788 14),(R u114 Z1750 114),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z1911 37),(R (R Z2881 u64 64) u184 184),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4113,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1085 21),(R u37 Z1973 37),(R u123 (R u121 Z3027 121) 123)⟩,⟨(R (R Z298 u69 69) u78 78),(R Z1256 u17 17),Z2181,Z3320⟩,⟨(R Z534 u15 15),Z1558,(R Z2377 u78 78),Z3649⟩,⟨Z895,(R Z1791 u33 33),Z2665,Z3931⟩⟩,⟨⟨⟨Z88,Z4138,Z88,Z88⟩,(R u21 Z1141 21),Z2022,(R u57 Z3124 57)⟩,⟨Z405,Z1355,Z2261,Z3425⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1606,Z2416,Z3755⟩,⟨Z943,(R (R Z1839 u44 44) u164 164),(R u114 Z2797 114),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z149,Z1189,Z2048,Z3225⟩,⟨(R u14 Z465 14),(R u85 Z1475 85),(R u37 Z2287 37),Z3501⟩,⟨(R u14 Z677 14),(R Z1655 u92 92),Z2475,Z3823⟩,⟨(R Z988 u81 81),(R u37 Z1875 37),Z2840,Z4038⟩⟩,⟨⟨Z175,Z1216,(R u57 Z2080 57),Z3302⟩,⟨Z499,Z1518,(R u14 Z2342 14),Z3559⟩,⟨(R u14 Z792 14),(R u114 Z1754 114),Z2606,Z3906⟩,⟨(R (R Z1041 u92 92) u116 116),(R u101 Z1933 101),Z2900,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4120,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨Z546,Z1571,Z2385,Z3665⟩,⟨(R (R Z908 u17 17) u50 50),Z1800,Z2753,Z3938⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4151,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1154 u151 151),Z2028,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z417 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2265,Z3445⟩,⟨Z606,Z1620,Z2435,Z3767⟩,⟨Z954,(R (R Z1844 u44 44) u164 164),Z2812,Z4018⟩⟩,⟨⟨Z155,Z1195,Z2052,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z471 14),(R u14 Z1503 14),(R u101 Z2304 101),Z3517⟩,⟨(R u14 Z684 14),Z1712,Z2485,Z3865⟩,⟨Z993,(R u101 Z1891 101),(R Z2858 u117 117),Z4047⟩⟩,⟨⟨Z181,Z1222,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3306⟩,⟨(R Z506 u78 78),Z1530,Z2346,Z3610⟩,⟨Z796,(R Z1760 u97 97),(R (R Z2615 u59 59) u179 179),Z3911⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1937 101),(R Z2908 u116 116),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4103,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1077 21),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨Z186,Z1228,Z2158,Z3311⟩,⟨Z516,Z1544,Z2356,Z3635⟩,⟨Z822,Z1773,Z2652,Z3922⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1111 85),(R u101 Z2000 101),Z3052⟩,⟨(R Z375 u136 136),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2251,Z3352⟩,⟨Z565,(R Z1579 u15 15),Z2399,Z3690⟩,⟨(R u114 Z925 114),Z1818,(R (R Z2778 u50 50) u53 53),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4164,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1168 85),Z2034,Z3204⟩,⟨(R u65 Z437 65),(R u21 Z1452 21),Z2270,Z3489⟩,⟨(R Z616 u92 92),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3810⟩,⟨Z967,(R Z1865 u116 116),Z2824,Z4027⟩⟩,⟨⟨Z160,Z1201,Z2059,Z3292⟩,⟨(R u14 Z476 14),Z1511,Z2332,Z3525⟩,⟨(R (R u14 Z695 14) u142 142),(R (R Z1735 u33 33) u50 50),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3871⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1907 37),Z2872,Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4110,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1081 21),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨Z190,(R u57 Z1245 57),(R (R Z2168 u105 105) u122 122),Z3317⟩,⟨Z528,Z1553,Z2367,Z3644⟩,⟨(R (R Z827 u78 78) u79 79),Z1785,Z2656,Z3928⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4132,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),Z2019,(R u57 Z3112 57)⟩,⟨Z400,Z1341,Z2257,Z3385⟩,⟨(R (R Z586 u28 28) u140 140),Z1586,Z2411,Z3746⟩,⟨Z936,Z1824,Z2793,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z130 65),Z1182,Z2044,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u14 Z460 14),(R u21 Z1462 21),(R u37 Z2278 37),Z3496⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1648,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3820⟩,⟨Z971,(R Z1869 u116 116),Z2837,Z4033⟩⟩,⟨⟨Z164,Z1206,(R u57 Z2070 57),Z3299⟩,⟨Z488,Z1515,(R u14 Z2339 14),Z3550⟩,⟨(R u14 Z789 14),Z1751,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3901⟩,⟨(R Z1038 u116 116),(R u37 Z1912 37),(R (R Z2884 u64 64) u184 184),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1086 21),(R u37 Z1974 37),(R u123 (R u121 Z3028 121) 123)⟩,⟨(R (R Z326 u5 5) u15 15),Z1288,Z2183,Z3321⟩,⟨(R Z538 u15 15),Z1560,(R Z2379 u78 78),Z3651⟩,⟨Z897,Z1796,Z2666,Z3933⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4139,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1142 21),Z2023,(R Z3129 u53 53)⟩,⟨Z406,Z1358,Z2262,Z3427⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1608,(R Z2430 u79 79),Z3756⟩,⟨Z944,(R (R Z1840 u44 44) u164 164),(R Z2803 u117 117),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z150,Z1191,Z2049,Z3227⟩,⟨(R u14 Z466 14),(R u85 Z1481 85),(R u37 Z2290 37),Z3503⟩,⟨(R u14 Z678 14),Z1656,Z2482,Z3824⟩,⟨Z989,(R u37 Z1879 37),Z2841,Z4041⟩⟩,⟨⟨Z176,Z1217,(R Z2086 u33 33),Z3303⟩,⟨Z500,(R u14 Z1519 14),Z2343,Z3560⟩,⟨(R u14 Z793 14),(R u114 Z1755 114),Z2607,Z3907⟩,⟨(R u21 Z1044 21),(R u101 Z1934 101),Z2901,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4121,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨Z353,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3326⟩,⟨Z547,(R Z1574 u15 15),Z2387,Z3666⟩,⟨Z920,Z1801,Z2767,Z3939⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),Z2029,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z420 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2266,Z3446⟩,⟨(R Z612 u92 92),(R (R Z1627 u28 28) u160 160),Z2437,Z3769⟩,⟨Z956,Z1845,Z2813,Z4019⟩⟩,⟨⟨Z156,Z1196,Z2054,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z472 14),Z1504,(R u101 Z2311 101),Z3519⟩,⟨(R u14 Z687 14),Z1723,Z2486,Z3866⟩,⟨Z995,(R u101 Z1895 101),Z2859,Z4048⟩⟩,⟨⟨Z182,Z1223,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3307⟩,⟨(R Z507 u78 78),Z1533,(R u14 Z2347 14),Z3611⟩,⟨Z797,Z1765,(R (R Z2616 u59 59) u179 179),Z3914⟩,⟨(R u85 Z1060 85),(R u101 Z1938 101),Z2909,Z4075⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
