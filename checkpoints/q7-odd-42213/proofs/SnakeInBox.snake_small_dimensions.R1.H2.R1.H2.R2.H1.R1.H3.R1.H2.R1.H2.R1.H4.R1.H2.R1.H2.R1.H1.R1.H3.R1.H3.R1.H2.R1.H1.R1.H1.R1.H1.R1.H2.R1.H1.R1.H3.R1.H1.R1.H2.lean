import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2612788 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359063) (lf 286725) (lf 286725)) (lf 35736342749201) (lf 140200551866527) (lf 127558517031076)) (node (node (lf 92919001325701) (lf 117657408552976) (lf 92919001325701) (lf 92919001325701)) (lf 100616656707719) (lf 14564253893) (lf 110621361578709332567638062)) (node (node (lf 10182981046450943836164) (lf 1597475) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11879702671) (lf 14027448465) (lf 141304224768189)) (node (node (lf 720660063086346376) (lf 16912449603) (lf 720660063086346376) (lf 720660063086346376)) (lf 100617260679318) (lf 53332555767885) (lf 3473689))) (node (node (node (lf 2483200005) (lf 3408231) (lf 2483200005) (lf 2483200005)) (lf 123705863954589) (lf 106115691421873) (lf 1071984270166999206)) (node (node (lf 774704907479523460) (lf 13087473688) (lf 774704907479523460) (lf 774704907479523460)) (lf 10920688686960707141640) (lf 1679555) (lf 9372022478413690945710)) (node (node (lf 14295408773) (lf 117659019165736) (lf 14295408773) (lf 14295408773)) (lf 35737416605713) (lf 14430134419) (lf 1153061709118554302)) (node (node (lf 837756402579759250) (lf 15772336214) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311931) (lf 69825498701855) (lf 3424553))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (lf 123708011454609) (lf 1630403) (lf 1974505)) (node (node (lf 1187857) (lf 10469531676) (lf 1187857) (lf 1187857)) (lf 1925293) (lf 6241755149) (lf 141303419363505)) (node (node (lf 87421443301523) (lf 12214689846) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766673) (lf 188022797295638) (lf 1157564758318907584)) (node (node (lf 88521223397525) (lf 138553901154406) (lf 88521223397525) (lf 88521223397525)) (lf 139101174472861) (lf 140202699612375) (lf 3522871))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611185285) (lf 56630687948871) (lf 16175177933)) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (lf 12684992677) (lf 14966972615) (lf 137454121795762)) (node (node (lf 6715326495144419672198) (lf 138551351017536) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12684927125) (lf 15101272277) (lf 3383707)) (node (lf 87421577519247) (lf 69823216705591) (lf 1585320401457348640) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (lf 35736342732825) (lf 140200551768223) (lf 61029942616135)) (node (node (lf 10268844169) (lf 15771762704) (lf 10268844169) (lf 10268844169)) (lf 127005875364007) (lf 15638143185) (lf 132507192058031)) (node (node (lf 10537312403) (lf 15435874339) (lf 10537312403) (lf 10537312403)) (lf 16040452263) (lf 16174948557) (lf 140754468946108)) (node (node (lf 972865490711134344) (lf 117661971955796) (lf 972865490711134344) (lf 972865490711134344)) (lf 4094124059) (lf 53332555702301) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (lf 106113677910161) (lf 106115557105825) (lf 1908841)) (node (node (lf 87420906365063) (lf 126454038577176) (lf 87420906365063) (lf 87420906365063)) (lf 10920940892388331913224) (lf 1794255) (lf 62129856913457)) (node (node (lf 30238247673875) (lf 15771959336) (lf 30238247673875) (lf 30238247673875)) (lf 62125695639569) (lf 1531274456545656852) (lf 141304359002353)) (node (node (lf 981886983952621714) (lf 139652339056726) (lf 981886983952621714) (lf 981886983952621714)) (lf 11658900734477227884572) (lf 52232641437727) (lf 3162411))) (node (node (node (lf 4764917767) (lf 3424633) (lf 4764917767) (lf 4764917767)) (lf 8265006124671624741008) (lf 1459212463857246274) (lf 1925227)) (node (node (lf 82209907429036952849055752) (lf 123155772080156) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 128655344124076) (lf 15906480269) (lf 9445818464107210014928)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607913) (lf 119311441649815) (lf 3195139)) (node (node (lf 103914386137229) (lf 983147) (lf 103914386137229) (lf 103914386137229)) (lf 139100905906333) (lf 122609976598687) (lf 3277119))) (node (node (node (lf 22541666164741) (lf 3506559) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 14430101703) (lf 132507057627309)) (node (node (lf 14161207443) (lf 123155906297886) (lf 14161207443) (lf 14161207443)) (lf 15906218125) (lf 16040714383) (lf 25233924200)) (node (node (lf 13745439023113) (lf 14362001475) (lf 13745439023113) (lf 13745439023113)) (lf 103366039732372) (lf 1008925627905638552) (lf 3326217)) (node (lf 8191075032088930599054) (lf 96114251522628260181950494) (lf 1153045214564909264) (lf 3162443)))) (node (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (lf 53330676293661) (lf 1581121) (lf 1612349146718330950)) (node (node (lf 1155085) (lf 139647641436176) (lf 1155085) (lf 1155085)) (lf 1035923583082487942) (lf 972891882010476680) (lf 140203773452495)) (node (node (lf 10537345173) (lf 983075) (lf 10537345173) (lf 10537345173)) (lf 8781505959783715618958) (lf 15101206673) (lf 210015244632158)) (node (node (lf 10404369013426501148690) (lf 15772319828) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16845873339) (lf 53332690034775) (lf 3490079))) (node (node (node (lf 11074117765) (lf 3342701) (lf 11074117765) (lf 11074117765)) (lf 106113677893785) (lf 1153027620231151776) (lf 66528037642281)) (node (node (lf 113810124972175) (lf 10201530392) (lf 113810124972175) (lf 113810124972175)) (lf 8560081976655523119240) (lf 1053962173398220994) (lf 13577312605488510992464)) (node (node (lf 47830836387863) (lf 139649252048936) (lf 47830836387863) (lf 47830836387863)) (lf 97318524493969) (lf 118761551708356) (lf 141304358904001)) (node (node (lf 33537050976269) (lf 131956428636256) (lf 33537050976269) (lf 33537050976269)) (lf 12685107357) (lf 140202833862875) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3539321) (lf 11208302727) (lf 11208302727)) (lf 1351717) (lf 13758931077) (lf 1958123)) (node (node (lf 7674638247921714299016) (lf 131951865233436) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009381) (lf 6376005711) (lf 9445818464106941382832)) (node (node (lf 118209782161559) (lf 116561118134336) (lf 118209782161559) (lf 118209782161559)) (lf 8855234388183685070992) (lf 999917878962077846) (lf 3293443)) (node (node (lf 846764701413228684) (lf 17046683755) (lf 846764701413228684) (lf 846764701413228684)) (lf 35738356244511) (lf 8265145767599913156766) (lf 3408193))) (node (node (node (lf 84122371432583) (lf 86871082516496) (lf 84122371432583) (lf 84122371432583)) (lf 56628540203047) (lf 14430036103) (lf 9298240007368015970476)) (node (node (lf 15944596496403) (lf 131951999451166) (lf 15944596496403) (lf 15944596496403)) (lf 4228259887) (lf 53331750412305) (lf 17114816731)) (node (node (lf 1261025489527685128) (lf 15435874371) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1396149973036613654) (lf 14967070931) (lf 3457297)) (node (lf 8191210140077751713934) (lf 106115691372719) (lf 9445746397715736690848) (lf 3293515)))) (node (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (lf 53330676293649) (lf 1441187619047702560) (lf 1612349146650951718)) (node (node (lf 112710479126669) (lf 92369177608216) (lf 112710479126669) (lf 112710479126669)) (lf 26940786663433) (lf 1044953874766004360) (lf 9372026984762366017742)) (node (node (lf 14295441557) (lf 105564391079976) (lf 14295441557) (lf 14295441557)) (lf 35737416622097) (lf 14430150867) (lf 141304358887615)) (node (node (lf 120409073885339) (lf 139652204838996) (lf 120409073885339) (lf 120409073885339)) (lf 16845856923) (lf 69825498701911) (lf 3227943))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123708011454621) (lf 1597507) (lf 15638257833)) (node (node (lf 113811198828687) (lf 10469269532) (lf 113811198828687) (lf 113811198828687)) (lf 385069) (lf 7315529805) (lf 13577312604388730732592)) (node (node (lf 47832446984211) (lf 116560447045686) (lf 47832446984211) (lf 47832446984211)) (lf 132503030849681) (lf 118761551593620) (lf 141304224555201)) (node (node (lf 85835946946058649289785356) (lf 15435915366) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12953559197) (lf 123710025162911) (lf 3408183))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (lf 11611218085) (lf 14295867589) (lf 68727060930637)) (node (node (lf 1204243) (lf 10603487262) (lf 1204243) (lf 1204243)) (lf 11879686309) (lf 7449862223) (lf 2056371)) (node (node (lf 100615985488007) (lf 12885778496) (lf 100615985488007) (lf 100615985488007)) (lf 12550856883) (lf 119311441764505) (lf 3482023)) (node (node (lf 86441664369572614550798358) (lf 139654083887216) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956087) (lf 9371950412022486253726) (lf 3522881))) (node (node (node (lf 10268778631) (lf 105562780467216) (lf 10268778631) (lf 10268778631)) (lf 88859811120685952352403462) (lf 127007486173319) (lf 69826572574799)) (node (node (lf 46731190542357) (lf 11274616867) (lf 46731190542357) (lf 46731190542357)) (lf 4228243471) (lf 12396644407632502292496) (lf 2072701)) (node (node (lf 88520954929289) (lf 16107044931) (lf 88520954929289) (lf 88520954929289)) (lf 1396149973036613654) (lf 1126021967331868826) (lf 3211543)) (node (lf 53328528793629) (lf 140200686117039) (lf 15906709669) (lf 3375445))))) (node (node (node (node (node (lf 286727) (lf 3424599) (lf 286727) (lf 286727)) (lf 53328528793617) (lf 105015642808479) (lf 129757540286628)) (node (node (lf 10268778629) (lf 123154966773776) (lf 10268778629) (lf 10268778629)) (lf 127005875314855) (lf 15638143175) (lf 110621361574202983892762670)) (node (node (lf 86321931657363) (lf 14227767331) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 132506252353743) (lf 141304224653501)) (node (node (lf 7969714099905612644488) (lf 16913031292) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465886920854) (lf 68725987057749) (lf 3490073))) (node (node (node (lf 4630814725) (lf 3424615) (lf 4630814725) (lf 4630814725)) (lf 88521357598865) (lf 106115691323553) (lf 1044962122311188646)) (node (node (lf 918828891648401540) (lf 116558433779736) (lf 918828891648401540) (lf 918828891648401540)) (lf 10920940892388331929636) (lf 1794253) (lf 1974385)) (node (node (lf 7822122132367603810436) (lf 123156577386536) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62126769446957) (lf 14698569875) (lf 1153061709118423230)) (node (node (lf 981871590655615122) (lf 131955757547606) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221912093) (lf 69825364451415) (lf 3457321))) (node (node (node (lf 4764803079) (lf 3539313) (lf 4764803079) (lf 4764803079)) (lf 7084274890716363292816) (lf 1728707) (lf 16175145129)) (node (node (lf 44532435656713) (lf 13087506460) (lf 44532435656713) (lf 44532435656713)) (lf 1532079) (lf 14027432133) (lf 141303419347153)) (node (node (lf 100615582834835) (lf 15772074038) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607917) (lf 188022327394326) (lf 1157563658807279808)) (node (node (lf 103914654638235) (lf 139653412798566) (lf 103914654638235) (lf 103914654638235)) (lf 12684992669) (lf 122610245099679) (lf 3277117))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (lf 1417381) (lf 56630687883271) (lf 16175177901)) (node (node (lf 10403094675) (lf 13087522846) (lf 10403094675) (lf 10403094675)) (lf 15906218149) (lf 16040714439) (lf 1024121)) (node (node (lf 7895918115861830975622) (lf 139650862661696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12617924772) (lf 123709622493337) (lf 3178761)) (node (lf 122606218076311) (lf 69823216705567) (lf 1585320401457250336) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 1597573) (lf 1597573)) (lf 53328528777241) (lf 7084410014100092207262) (lf 61029942616103)) (node (node (lf 11342585993) (lf 131951059927056) (lf 11342585993) (lf 11342585993)) (lf 127005338427527) (lf 14564335753) (lf 140203907735759)) (node (node (lf 117108525670547) (lf 876579) (lf 117108525670547) (lf 117108525670547)) (lf 12819226767) (lf 14027432081) (lf 139105000063164)) (node (node (lf 972865490711117960) (lf 123159530176596) (lf 972865490711117960) (lf 972865490711117960)) (lf 4228341787) (lf 68725987057693) (lf 3391773))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (lf 123705863954577) (lf 141300197728433) (lf 66528037642343)) (node (node (lf 96216999387271) (lf 10201423896) (lf 96216999387271) (lf 96216999387271)) (lf 97318121824393) (lf 1925327) (lf 62129856716849)) (node (node (lf 47830433718291) (lf 131952670539816) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446929) (lf 119311307530389) (lf 141304359002337)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 12953559227) (lf 69825364418591) (lf 3195179))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (lf 8265006124671490523280) (lf 1459208065340948484) (lf 893035)) (node (node (lf 114910844690577) (lf 126454307012636) (lf 114910844690577) (lf 114910844690577)) (lf 1417261) (lf 1062963875027648652) (lf 9445818464107210014896)) (node (node (lf 118208171548823) (lf 139650191573046) (lf 118208171548823) (lf 118208171548823)) (lf 132503030800529) (lf 999917878962176198) (lf 3227907)) (node (node (lf 6936696433977169445004) (lf 1925240) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9298023808194401632412) (lf 140202699579551) (lf 3326271))) (node (node (node (lf 22541666230281) (lf 3539327) (lf 22541666230281) (lf 22541666230281)) (lf 30239321546759) (lf 15503843527) (lf 16980484301)) (node (node (lf 14161240211) (lf 126454441230366) (lf 14161240211) (lf 14161240211)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 17114833147)) (node (node (lf 10330320810210796666888) (lf 14362894422) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12617810068) (lf 1794139) (lf 3178765)) (node (lf 8191210140627843104918) (lf 106115691405495) (lf 1013431976446263456) (lf 3195211)))) (node (node (node (node (lf 106662426886276) (lf 3408225) (lf 106662426886276) (lf 106662426886276)) (lf 35736342700049) (lf 35738356260913) (lf 1612349146718330918)) (node (node (lf 9887797121270329483268) (lf 85772107743256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1035927981128999046) (lf 1044949476048404616) (lf 140203773452463)) (node (node (lf 117108525703317) (lf 16912449571) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 16174948497) (lf 210015244632126)) (node (node (lf 87421711769747) (lf 131955623329876) (lf 87421711769747) (lf 87421711769747)) (lf 12819325083) (lf 69825498701915) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3244399) (lf 11074183301) (lf 11074183301)) (lf 123705863938201) (lf 9445602264933595480224) (lf 1621361844068098150)) (node (node (lf 113811198713999) (lf 138548666662936) (lf 113811198713999) (lf 113811198713999)) (lf 1044928033423917192) (lf 1679437) (lf 13577312605488510992432)) (node (node (lf 30238247673863) (lf 105565330604086) (lf 30238247673863) (lf 30238247673863)) (lf 132503030849705) (lf 118761551708308) (lf 141304358772929)) (node (node (lf 51129237020685) (lf 15033368672) (lf 51129237020685) (lf 51129237020685)) (lf 16980091067) (lf 123710025195679) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (lf 10773096719422698307588) (lf 1745093) (lf 1925347)) (node (node (lf 7674638256168252850316) (lf 10469965852) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7315234853) (lf 7449747535) (lf 9445818463007429755056)) (node (node (lf 100615985488019) (lf 117660629778496) (lf 100615985488019) (lf 100615985488019)) (lf 1499315) (lf 999917328870719638) (lf 3326211)) (node (node (lf 846763051944411276) (lf 17047576702) (lf 846763051944411276) (lf 846763051944411276)) (lf 69823350956091) (lf 9371954918371161194654) (lf 3440961))) (node (node (node (lf 92918464454791) (lf 9663963152) (lf 92918464454791) (lf 92918464454791)) (lf 56628540137479) (lf 15503777927) (lf 1957999)) (node (node (lf 46730922074131) (lf 10604183582) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 62128917192781) (lf 17114816699)) (node (node (lf 1261025489527668744) (lf 15436636262) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 170428463505446) (lf 14967070875) (lf 3522833)) (node (lf 1318945) (lf 106115691372703) (lf 1153045214162190496) (lf 3342667)))) (node (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (lf 88521357631641) (lf 11806208975238779502624) (lf 131407277777063)) (node (node (lf 112711552868493) (lf 100065759117336) (lf 112711552868493) (lf 112711552868493)) (lf 57727649128487) (lf 647245) (lf 9372026984762366017710)) (node (node (lf 10537312389) (lf 11274838056) (lf 10537312389) (lf 10537312389)) (lf 62126769446959) (lf 14698586323) (lf 141304358756543)) (node (node (lf 102815008776339) (lf 123159664394326) (lf 102815008776339) (lf 102815008776339)) (lf 9224227824150620029082) (lf 53332690001951) (lf 3309863))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (lf 106113677861009) (lf 565315) (lf 16175145191)) (node (node (lf 783713206245908614) (lf 92369446043676) (lf 783713206245908614) (lf 783713206245908614)) (lf 385059) (lf 5436448781) (lf 141303419363565)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766697) (lf 1761367) (lf 141303419248833)) (node (node (lf 85837127537679366701088780) (lf 15772467302) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 16980123837) (lf 140202833862863) (lf 3424567))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (lf 11342749829) (lf 13758931077) (lf 68727060930605)) (node (node (lf 1543675923) (lf 92369580261406) (lf 1543675923) (lf 1543675923)) (lf 12685025453) (lf 14027448519) (lf 1859795)) (node (node (lf 118208171532423) (lf 15772155968) (lf 118208171532423) (lf 118208171532423)) (lf 12282388627) (lf 15101272279) (lf 3514795)) (node (node (lf 86441664369572614550765582) (lf 16912449656) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738356146207) (lf 1843297) (lf 3547567))) (node (node (node (lf 11342520455) (lf 9664225296) (lf 11342520455) (lf 11342520455)) (lf 100617059377319) (lf 127008023044231) (lf 69826572574767)) (node (node (lf 46730922074117) (lf 12214255651) (lf 46730922074117) (lf 46730922074117)) (lf 7449600047) (lf 12396716465226540220432) (lf 68726792364093)) (node (node (lf 119307817394327) (lf 16107724912) (lf 119307817394327) (lf 119307817394327)) (lf 105015642742935) (lf 53332555817045) (lf 3375385)) (node (lf 18144022437905) (lf 140200686117023) (lf 15906414757) (lf 3391829))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3473751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53330676293663) (lf 140200551833775) (lf 129757942939812)) (node (node (lf 11342520453) (lf 126453501706256) (lf 11342520453) (lf 11342520453)) (lf 127004935774343) (lf 14564253833) (lf 140203907735783)) (node (node (lf 10268876947) (lf 14362001443) (lf 10268876947) (lf 10268876947)) (lf 12819226791) (lf 123709085573265) (lf 140754468946156)) (node (node (lf 972865490711134356) (lf 17046683715) (lf 972865490711134356) (lf 972865490711134356)) (lf 855784546461073558) (lf 53332555767837) (lf 3522841))) (node (node (node (lf 78582687194285503361908741) (lf 3457383) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106113677910169) (lf 141300197744817) (lf 1071984270166769830)) (node (node (lf 918828892453707908) (lf 117657945423896) (lf 918828892453707908) (lf 918828892453707908)) (lf 10920940888539839889416) (lf 1925325) (lf 62129856946257)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 8043744303020015894674) (lf 1153061708313116862)) (node (node (lf 981886983952629915) (lf 14362280022) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723839311917) (lf 52232909938719) (lf 3506473))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (lf 8264866511433774596240) (lf 1859779) (lf 1908905)) (node (node (lf 44533509398537) (lf 116558702215196) (lf 44533509398537) (lf 44533509398537)) (lf 1925295) (lf 15906513101) (lf 141303419347121)) (node (node (lf 118207768879251) (lf 131953610063926) (lf 118207768879251) (lf 118207768879251)) (lf 132503030833297) (lf 1540282755446259734) (lf 3162371)) (node (node (lf 103914386186389) (lf 16107044971) (lf 103914386186389) (lf 103914386186389)) (lf 16980091053) (lf 140202699612319) (lf 3326269))) (node (node (node (lf 22541666164743) (lf 3441023) (lf 22541666164743) (lf 22541666164743)) (lf 1351813) (lf 12027664488512300269574) (lf 139104396091597)) (node (node (lf 14161191059) (lf 116558836432926) (lf 14161191059) (lf 14161191059)) (lf 12684992653) (lf 13893165199) (lf 991317)) (node (node (lf 1253401) (lf 14227767363) (lf 1253401) (lf 1253401)) (lf 12617924756) (lf 14564368537) (lf 3211529)) (node (lf 122608365592731) (lf 69823216672815) (lf 1585320401323032608) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (lf 35736342732817) (lf 9371810785588751548590) (lf 57731273252903)) (node (node (lf 11342651529) (lf 9664659472) (lf 11342651529) (lf 11342651529)) (lf 127005875298439) (lf 15638143113) (lf 140203907735727)) (node (node (lf 14295408787) (lf 1925155) (lf 14295408787) (lf 14295408787)) (lf 16040583343) (lf 123709085556881) (lf 140754468831420)) (node (node (lf 1269787) (lf 126458065109076) (lf 1269787) (lf 1269787)) (lf 12819341499) (lf 105181121517887267174711324) (lf 3440925))) (node (node (node (lf 13221568645) (lf 3260781) (lf 13221568645) (lf 13221568645)) (lf 123708011454623) (lf 869299194305052832) (lf 62129454243881)) (node (node (lf 113809185431687) (lf 15771828248) (lf 113809185431687) (lf 113809185431687)) (lf 792726454291169416) (lf 1794243) (lf 62129722499121)) (node (node (lf 17044108140551) (lf 11275272232) (lf 17044108140551) (lf 17044108140551)) (lf 91882494582086001678942224) (lf 117112149942421) (lf 141304359002305)) (node (node (lf 33537051025429) (lf 15033262176) (lf 33537051025429) (lf 33537051025429)) (lf 106115557187741) (lf 105785658223678075989245982) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3473785) (lf 9597689991) (lf 9597689991)) (lf 303139) (lf 14295867589) (lf 909419)) (node (node (lf 6493974569610265067656) (lf 10469859356) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094042157) (lf 1695823) (lf 8892402629997261095088)) (node (node (lf 100615582834823) (lf 12885450816) (lf 100615582834823) (lf 100615582834823)) (lf 132504104607889) (lf 999917878962176150) (lf 3252619)) (node (node (lf 720662262378037388) (lf 16912449643) (lf 720662262378037388) (lf 720662262378037388)) (lf 1564735) (lf 140202699514015) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 83572547584016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 56628540153895) (lf 13893165191) (lf 16980484269)) (node (node (lf 7748434236364146507923) (lf 10604077086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 1712209) (lf 16980599003)) (node (node (lf 1261025489527685140) (lf 15033172035) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1499191) (lf 6376104027) (lf 3211535)) (node (lf 8191210140627843104910) (lf 106115691405471) (lf 1153045214564909216) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (lf 53328528744465) (lf 11806208975238779502624) (lf 1612345848116068390)) (node (node (lf 86321394720901) (lf 86871619387416) (lf 86321394720901) (lf 86321394720901)) (lf 1035927981531652230) (lf 1044953874094915720) (lf 131407143362735)) (node (node (lf 10268876933) (lf 17046683683) (lf 10268876933) (lf 10268876933)) (lf 35737416622121) (lf 132506252353681) (lf 210015244501054)) (node (node (lf 102815008792731) (lf 14228062292) (lf 102815008792731) (lf 102815008792731)) (lf 16845889723) (lf 53332690034719) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (lf 106113677893777) (lf 1153027620231053472) (lf 16175145191)) (node (node (lf 96217938911367) (lf 139648178307096) (lf 96217938911367) (lf 96217938911367)) (lf 1044931881915957384) (lf 5436448837) (lf 13577312605488510795824)) (node (node (lf 47830433718279) (lf 12214362166) (lf 47830433718279) (lf 47830433718279)) (lf 106114751783057) (lf 972894631594852500) (lf 141304224686305)) (node (node (lf 51131384569877) (lf 138553498501216) (lf 51131384569877) (lf 51131384569877)) (lf 139100906021021) (lf 123710025162959) (lf 3178801))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (lf 1315075282931302404) (lf 14295801989) (lf 2056427)) (node (node (lf 7674638256168252850312) (lf 138548935098396) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094009357) (lf 6375989319) (lf 2056419)) (node (node (lf 118208171532435) (lf 123158187999296) (lf 118208171532435) (lf 118208171532435)) (lf 1532083) (lf 123709622509781) (lf 3350935)) (node (node (lf 846764701413179532) (lf 16107110512) (lf 846764701413179532) (lf 846764701413179532)) (lf 35738356211759) (lf 9371954918371161129118) (lf 3473729))) (node (node (node (lf 9731907719) (lf 92368640737296) (lf 9731907719) (lf 9731907719)) (lf 88858040197222780681601030) (lf 127008023109831) (lf 69826572574823)) (node (node (lf 46731190509587) (lf 138549069316126) (lf 46731190509587) (lf 46731190509587)) (lf 4228243495) (lf 53331750395921) (lf 16846119099)) (node (node (lf 88520954929301) (lf 1925187) (lf 88520954929301) (lf 88520954929301)) (lf 170428463505430) (lf 14698569883) (lf 3178773)) (node (lf 18144022470681) (lf 140200686117047) (lf 1892579) (lf 3178833)))) (node (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (lf 88521357631633) (lf 1441187619047604256) (lf 131407143297191)) (node (node (lf 112710479093893) (lf 105563317338136) (lf 112710479093893) (lf 112710479093893)) (lf 57727112241161) (lf 12175328519692063703106) (lf 8855513644349823500462)) (node (node (lf 117108525670533) (lf 13087604776) (lf 117108525670533) (lf 117108525670533)) (lf 35737416605737) (lf 14295916691) (lf 140204578824383)) (node (node (lf 120407194820755) (lf 126458199326806) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 69825498701903) (lf 3326247))) (node (node (node (lf 1006706695) (lf 3441009) (lf 1006706695) (lf 1006706695)) (lf 123705863905425) (lf 581699) (lf 132506789404841)) (node (node (lf 927837190414786694) (lf 100066027552796) (lf 927837190414786694) (lf 927837190414786694)) (lf 10994736881380318609442) (lf 7315497029) (lf 132507192107217)) (node (node (lf 47832446984199) (lf 123157516910646) (lf 47832446984199) (lf 47832446984199)) (lf 97318390276241) (lf 52232641372183) (lf 1157564759124345024)) (node (node (lf 85837127663781805736280084) (lf 131956831289446) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557073053) (lf 123710025097375) (lf 3473719))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (lf 1384613) (lf 14295801989) (lf 13429788191944845393964)) (node (node (lf 1812111379) (lf 100066161770526) (lf 1812111379) (lf 1812111379)) (lf 11879686285) (lf 14966989007) (lf 1859763)) (node (node (lf 118209782210711) (lf 131954281152576) (lf 118209782210711) (lf 118209782210711)) (lf 12550824083) (lf 123709622509721) (lf 3522821)) (node (node (lf 88521357615255) (lf 17046683768) (lf 88521357615255) (lf 88521357615255)) (lf 69823350956079) (lf 53332690051153) (lf 3178821))) (node (node (node (lf 84122371432581) (lf 13087408144) (lf 84122371432581) (lf 84122371432581)) (lf 96218610196615) (lf 8486466157489704943750) (lf 69826438291535)) (node (node (lf 46731190509573) (lf 12885426211) (lf 46731190509573) (lf 46731190509573)) (lf 11879702695) (lf 15101206735) (lf 1711436585126035516)) (node (node (lf 119307280507017) (lf 983107) (lf 119307280507017) (lf 119307280507017)) (lf 104465887019174) (lf 68725987057755) (lf 3408153)) (node (lf 35736342749209) (lf 105015911309471) (lf 129757943185604) (lf 3424597))))) (node (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (lf 18143888220177) (lf 140200551833759) (lf 1892455)) (node (node (lf 92919001391241) (lf 9664552976) (lf 92919001391241) (lf 92919001391241)) (lf 100617059360903) (lf 15638143173) (lf 132507192058063)) (node (node (lf 117108257235091) (lf 15033172003) (lf 117108257235091) (lf 117108257235091)) (lf 11745419407) (lf 15101206733) (lf 1153060609606910140)) (node (node (lf 972861642219094152) (lf 17047249022) (lf 972861642219094152) (lf 972861642219094152)) (lf 4228358203) (lf 68725987057741) (lf 3244315))) (node (node (node (lf 9463472261) (lf 3539303) (lf 9463472261) (lf 9463472261)) (lf 123705863954585) (lf 141300197744801) (lf 1071983720075411622)) (node (node (lf 9961593105864873598982) (lf 123155503644696) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 10920940892388331929608) (lf 1695939) (lf 62129856913489)) (node (node (lf 17044108140563) (lf 11275165736) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446953) (lf 1744981) (lf 1148555359906676926)) (node (node (lf 981886983818403986) (lf 138552827412566) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311901) (lf 69825364418639) (lf 3522857))) (node (node (node (lf 2617434119) (lf 3375481) (lf 2617434119) (lf 2617434119)) (lf 8265006124671624773776) (lf 1613893) (lf 16175145129)) (node (node (lf 82209907429036952849072136) (lf 117658213859356) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1925307) (lf 15906480325) (lf 132507057660081)) (node (node (lf 87421443301511) (lf 12214796342) (lf 87421443301511) (lf 87421443301511)) (lf 106114751733905) (lf 1540282755446259734) (lf 3187075)) (node (node (lf 88521223348365) (lf 16108052592) (lf 88521223348365) (lf 88521223348365)) (lf 16980091037) (lf 140202699579599) (lf 3211583))) (node (node (node (lf 13745036271621) (lf 3473791) (lf 13745036271621) (lf 13745036271621)) (lf 1368103) (lf 12027736546106338197510) (lf 139104396091565)) (node (node (lf 10403111059) (lf 117658348077086) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 16040845519) (lf 1024085)) (node (node (lf 18143619768341) (lf 14228676692) (lf 18143619768341) (lf 18143619768341)) (lf 11946721428) (lf 15101272217) (lf 3227913)) (node (lf 7010483411371519295630) (lf 69823216672799) (lf 141302345441489) (lf 3342663)))) (node (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (lf 53328528777233) (lf 9371810785588751483038) (lf 61029808136231)) (node (node (lf 6198790635083801870468) (lf 138548129792016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 819750800968704134) (lf 1044953874766020804) (lf 132507191861423)) (node (node (lf 86321931657349) (lf 16107044899) (lf 86321931657349) (lf 86321931657349)) (lf 16040452239) (lf 16175079633) (lf 2089087)) (node (node (lf 10404369013426366930962) (lf 14227955796) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12685107355) (lf 1826911) (lf 3522845))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (lf 88521223381137) (lf 1153027620231151792) (lf 66527500754985)) (node (node (lf 96217938927759) (lf 131951596797976) (lf 96217938927759) (lf 96217938927759)) (lf 1044931881915957412) (lf 1925339) (lf 62129454063665)) (node (node (lf 30238650343447) (lf 138549740404776) (lf 30238650343447) (lf 30238650343447)) (lf 106114751783081) (lf 119311307415701) (lf 141304358904033)) (node (node (lf 33537319477269) (lf 15772418144) (lf 33537319477269) (lf 33537319477269)) (lf 139101174472891) (lf 123710025195735) (lf 3260715))) (node (node (node (lf 10134560903) (lf 3506553) (lf 10134560903) (lf 10134560903)) (lf 319523) (lf 1679557) (lf 1941739)) (node (node (lf 7674566190327676371080) (lf 15771861020) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7315267629) (lf 5436465223) (lf 9445818464107209818288)) (node (node (lf 118207768879239) (lf 13087801408) (lf 118207768879239) (lf 118207768879239)) (lf 8855301943827497320616) (lf 972895731106496662) (lf 3260675)) (node (node (lf 846764701413228692) (lf 16913358972) (lf 846764701413228692) (lf 846764701413228692)) (lf 35738356244535) (lf 9371954918371161194702) (lf 3375425))) (node (node (node (lf 9740061023700435124228) (lf 85771570872336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 56627600613383) (lf 15503909063) (lf 15906480301)) (node (node (lf 1220629) (lf 15771877406) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 62128917192783) (lf 16980598971)) (node (node (lf 1261021641035644936) (lf 15033983072) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 34638307581975) (lf 6376087579) (lf 3440913)) (node (lf 8191210140627843072142) (lf 140200686117051) (lf 1153045214564843680) (lf 3260747)))) (node (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (lf 53330676293657) (lf 1441187619047702576) (lf 13208364209916567142438)) (node (node (lf 95118293082253) (lf 10200834072) (lf 95118293082253) (lf 95118293082253)) (lf 1384489) (lf 1044953874766020744) (lf 140203773255855)) (node (node (lf 117108257235077) (lf 100066832859176) (lf 117108257235077) (lf 117108257235077)) (lf 62125695688745) (lf 8855446076609906966672) (lf 1720444884026638398)) (node (node (lf 120407194837147) (lf 138552693194836) (lf 120407194837147) (lf 120407194837147)) (lf 12550824091) (lf 53332690001999) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3309935) (lf 13221798021) (lf 13221798021)) (lf 123705863938193) (lf 1153027620096835744) (lf 1908967)) (node (node (lf 113810124955783) (lf 86871887822876) (lf 113810124955783) (lf 113810124955783)) (lf 1044931881915941000) (lf 6241787981) (lf 13577312605488242360368)) (node (node (lf 47832447000599) (lf 13087719478) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607919) (lf 117112082825364) (lf 141304224686273)) (node (node (lf 51131384569869) (lf 139653010145376) (lf 51131384569869) (lf 51131384569869)) (lf 12953559213) (lf 140202833862871) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (lf 11611218085) (lf 1613957) (lf 1941613)) (node (node (lf 7674638256168252833928) (lf 139648446742556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315365933) (lf 7449731143) (lf 2056403)) (node (node (lf 118209782145171) (lf 126456722931776) (lf 118209782145171) (lf 118209782145171)) (lf 1466515) (lf 14564384981) (lf 3449251)) (node (node (lf 1302559) (lf 138554572243056) (lf 1302559) (lf 1302559)) (lf 35738356211743) (lf 9371954918370892693662) (lf 3506497))) (node (node (node (lf 92919001325703) (lf 100065222246416) (lf 92919001325703) (lf 92919001325703)) (lf 88859811084653856798556166) (lf 118211393151111) (lf 62129856897071)) (node (node (lf 15944596496389) (lf 139648580960286) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 62128917192721) (lf 9372081034554964132026)) (node (node (lf 119307280507029) (lf 1925315) (lf 119307280507029) (lf 119307280507029)) (lf 170427993604118) (lf 16846119067) (lf 3277077)) (node (lf 35736342749213) (lf 106115691307167) (lf 15906660517) (lf 3211601)))) (node (node (node (node (lf 1409392645) (lf 3359079) (lf 1409392645) (lf 1409392645)) (lf 106113677910173) (lf 1441187618913386528) (lf 1071984270166999238)) (node (node (lf 112711552966797) (lf 10201096216) (lf 112711552966797) (lf 112711552966797)) (lf 57727649128457) (lf 1695949) (lf 9372026984762365821102)) (node (node (lf 14295474325) (lf 116559507521576) (lf 14295474325) (lf 14295474325)) (lf 62125695672361) (lf 14698602707) (lf 1153061709118554334)) (node (node (lf 120409073901723) (lf 14362173526) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026781) (lf 53332689936415) (lf 3375401))) (node (node (node (lf 1543577607) (lf 3457393) (lf 1543577607) (lf 1543577607)) (lf 123708011454617) (lf 1614019) (lf 15638257833)) (node (node (lf 927837191354310790) (lf 105563585773596) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433773) (lf 7315628109) (lf 132507192107185)) (node (node (lf 84022336846697872777953286) (lf 126456051843126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 132503030833321) (lf 188022797295686) (lf 1157564759124213952)) (node (node (lf 85837127663781805736280076) (lf 15436021862) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 139101174472877) (lf 140202833862815) (lf 3506487))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (lf 11342749829) (lf 1630279) (lf 16980517101)) (node (node (lf 1812127763) (lf 105563719991326) (lf 1812127763) (lf 1812127763)) (lf 15906250925) (lf 16040730831) (lf 1728691)) (node (node (lf 118209782145159) (lf 12885884992) (lf 118209782145159) (lf 118209782145159)) (lf 12013838485) (lf 14564384921) (lf 3547567)) (node (node (lf 122606352326807) (lf 139654889193596) (lf 122606352326807) (lf 122606352326807)) (lf 69823350956063) (lf 1585320401457348688) (lf 3195205))) (node (node (node (lf 9731907717) (lf 116557896908816) (lf 9731907717) (lf 9731907717)) (lf 127005338443943) (lf 14027382981) (lf 110620845065368920025317422)) (node (node (lf 10182728842672787832836) (lf 548899) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12819243183) (lf 16174948559) (lf 141304224768237)) (node (node (lf 119307817394325) (lf 1597560) (lf 119307817394325) (lf 119307817394325)) (lf 104465887019158) (lf 53332555816989) (lf 3424537)) (node (lf 53328528793625) (lf 140200551866551) (lf 129757943185572) (lf 3539285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27860fb83d70831 0x278e49f862b1289 0x20524f2c39d0e15 0xdaa4f3c77f1096) (w 0x98608d82610786 0xdaa4f4c35306fd 0x1c524f5c11b04b6 0xfe416449ed87ce)) (q (w 0x17427543ef87de 0xc0c0d485bd03de 0x17ca4f7c2c305fe 0x20042a249f18e66) (w 0x27ce0b8877b0ec2 0xd924fac59b0a89 0x218440049f78772 0x1d64412861493f3))) (q (q (w 0x21843db4759900a 0xdd44fdc77b100b 0x27b24ffc16d13fb 0x216c42c4a018b42) (w 0x281636e86209407 0x1c4a503c13702d9 0x9741b44a098cea 0x29405680d09417)) (q (w 0x1b5c38f4a0d8962 0x284632f8704941f 0x7340ea838f0351 0x28564fc877a9427) (w 0x219438a4a178a82 0x14ca50cc8030eae 0xdd250dc7050dae 0x1bac3824a1d8276)))) (q (q (q (w 0x2886430885e943f 0x288e0c981090395 0x28960a081470025 0x1502513c13b0a85) (w 0x4ec2d58a299432 0x16d423485509457 0x48422a8534945b 0x27d609889f4945f)) (q (w 0x28c64c9865f132d 0xb22519c2270311 0x62251ac3ed07ee 0x9741594a37844a) (w 0x22c42b289949473 0x28f612e86049477 0x159c4d94a3f88a6 0x1e2a521c8b11483))) (q (q (w 0x1cb4384478b90b6 0x4642994a458dd6 0x23cc116895e948f 0x216c3e84a499366) (w 0x293642a87ea9497 0x1c22416c8351059 0xeec5224a4f8dd6 0x227445988b514a3)) (q (w 0x2956430881094a7 0x29662f18a5790be 0x296e2b385651315 0x257a52ec62b0d6d) (w 0x297e4ed89dd0e5a 0x1fea530c40706fd 0x114c24a485b90b6 0x114c32f85fc94c7))))) (q (q (q (q (w 0x299e2b2895094cb 0x14fc52aca551001 0x29ae141862294d3 0x2062536c46f0c45) (w 0x29c63eb8a6f9036 0x11bc2a74a738bc6 0x29de226853094eb 0x298253cc6eb0e0d)) (q (w 0x11c42a84a7b86a6 0x29fe2b2893894fb 0x1f3a540c3d90e29 0x1cac5274a8390c2) (w 0x4fe3bc813e950b 0xdcc3bcc8050f9d 0x2a2608c88c4950f 0x2662545c33b0591))) (q (q (w 0x14e2546c99107de 0xd2421b444d889a 0x2a4610d81e8951f 0x1c2a549c7b706e5) (w 0x218441d4a958cae 0x2a6608c8994952f 0x107254dc65f0e19 0x4644cc4a9d8ef2)) (q (w 0x2a8608c8992953f 0x12743d8880f0fe1 0xa041c04aa3857a 0x2a9e1ab8364954b) (w 0xd242174aa9821a 0x2ab623880129557 0x1c22557c25706d5 0x1ff42944ab18776)))) (q (q (q (w 0x16140dd878d0eae 0xaf43aa87b28eaf 0x1ece28c85328f1b 0x1ff61f982810705) (w 0xeec12b83ef085d 0x2ad61e387089567 0x107255bc6ef0591 0x4445444ab9879a)) (q (w 0x2aee1a983649513 0x130e24a84c3092d 0x4a55ec2d90591 0x1994386497f92fe) (w 0x2b062af89a4957f 0x2ad2561c6eb1169 0xf1c1b24ac58dd6 0xe0a564c11f158f))) (q (q (w 0xffc1644acb84f6 0x2b3e541885e959b 0x1b7c29b4ad1883a 0x974229836915a7) (w 0x2ab62208aac95ab 0x2b5e4c5823f12a1 0x1f4c424c84b1091 0x2b6e2d78a7c95b3)) (q (w 0x207a56ec5bf03dd 0x197c3644adf90c2 0x2b8e36f838095c3 0xaf2572c6ed0af1) (w 0x2a5c42f47b18f62 0x19d438b8a5d10bf 0x18fc14282b4952f 0x2ba612e82b095cf)))))) (q (q (q (q (q (w 0x2bae19d8257056d 0x2822576c40703dd 0x20042a04aef959e 0x2bce4088af18ec2) (w 0x238c0094af58bc6 0x259c51288e491c7 0x2b1e1a98ac6944b 0xad257ac59915e9)) (q (w 0x106257bc6470692 0xcc3004af98ef2 0x2bf6229853495f7 0x107a57fc0890305) (w 0x2240c44b0183e6 0xdc63bc83709607 0x2a4a582c4c50bf9 0xf641b94a938ec2))) (q (q (w 0xc1417e842c960f 0xf6457c83729613 0x2166525885895f3 0x173a585c10f0315) (w 0x79c2708b0d8ae6 0x114c3004b0f83de 0x2c4e37a86e09623 0x14fa58ac2051129)) (q (w 0xdcc3df875b100e 0x200a58bc3d90b32 0x2c6643288039096 0x81458dc3df0839) (w 0x1d84400853e963b 0x2c86375871e963f 0x21943ddc84b0f75 0x1c54592c3731647)))) (q (q (q (w 0x2ca609d8894964f 0x143d688450e95 0x180417186709657 0xb8c15b4b2d8bfa) (w 0xdaa597c67105be 0x17fc30087030a5e 0xf141644b3184ba 0x2b4e56983669667)) (q (w 0x20f43d0c84b0f41 0x2cce1d98b32966b 0x8c1524b3786ca 0x1d843db83769673) (w 0x2cee1a983668ec3 0x15e259ec5990a7d 0x19ac2fe4b3f832e 0x2d0e33585fe9683))) (q (q (w 0x2d161ae86ef0dc1 0xd8a5a3c099019d 0xf241644b4984c6 0x9742ff43b5876a) (w 0x2d2e52b87148793 0x7bc0f483930819 0x1d4e3aa8752969b 0xd941fe82e10591)) (q (w 0x1d561a989e906ce 0x201a5a7c3590dc1 0x1f742254b519036 0x12743f4844b8e8e) (w 0x2a9e0848aa68fbb 0xdfc5a9c3cd0e29 0x2d5e1ac82c896ab 0x10625acc6ed0dc1))))) (q (q (q (q (w 0x17825adc5e114e2 0x85c2f04a6994d2 0x2d7e52a85e096bb 0x201c3ad87bf06ed) (w 0x201e2c785450eb7 0x23025b0c6f30591 0x1e125b1c87b043a 0x13dc2f147858ebe)) (q (w 0x2d9e27685e496cb 0x1d2e3a6874b0009 0x1d3618282fd085d 0x2da618282fd0865) (w 0x5c25b5c19503d5 0x147c5894b6d80d6 0x2dc63c6883896df 0xdfa5b9c12502d9))) (q (q (w 0xd8a5bac28916ae 0x1d7c3d34b7786a6 0x1d7e3af87c08f4f 0x9fc16447c186e6) (w 0x2dee0ca81d096f3 0x2dda595cb2b0579 0x1eb415e4b7d84c6 0x1fb63f6849c8f5b)) (q (w 0xb225bfc3ab0591 0x20fa5c0c3c30762 0x2e0e40b883f9082 0x2cfa5c2c5e50d72) (w 0xb225c3c6f10b8a 0x1eec5834b89867a 0xb841b247bb8fa6 0x2e3604b82ea9717)))) (q (q (q (w 0x10725c7c66d0e15 0x279c2f24b918fa6 0x2e5633685fe9727 0x2e5e10b820b117d) (w 0x2e661bc89fb02e1 0x125cdc85b0ef9 0x10b23a3c7470e8a 0x1d6c2a14b9d87e6)) (q (w 0x1e8e42087a2973f 0x112c3a24ba18f02 0x28542a1444b800a 0x2e8e09b8745940e) (w 0x17825d2c5850bc1 0xfd43904ba78416 0x2eae09285449753 0x2d825d6c3cd13d1))) (q (q (w 0x17143934b618caa 0x5c25d8c6f1175f 0x8a42164bb38266 0x1dfe425877e976b) (w 0x2ee60b68bb78fa6 0xf5c1bc4bbb883a 0x16645af8b3c977b 0x2f063758720977f)) (q (w 0x23723fdca4b0ff5 0xf4c5b84a4b8262 0x1c4438a82fb0cfe 0x2f0e16c8b9496e3) (w 0x20025e2c7cf083d 0x14642a64a839506 0x2f2622e8600978f 0x2f2e20f8bb702e1))))))) (q (q (q (q (q (q (w 0x15325e6c4070e4d 0x64c0e74bcf8b1e 0x151452a85e297a3 0x2f4e22e853894ab) (w 0x14c25eac4530931 0x16644984bd788a6 0x64c0764bd99242 0x14741ad8bdb8216)) (q (w 0x24cc141891897bb 0x2f8653885e497bf 0x1edc5f1c8610f3d 0x2f9628e85328f6f) (w 0x73a515c3e71455 0x29344064be7832e 0x3322d6c5ad093a 0xc1c05e480d860e))) (q (q (w 0x206c3eb841e949b 0x107a40cc5e51032 0xedc5bf4be9864a 0xb8617083ca96ff) (w 0x1aca5f5c26506cd 0x220a42fc71110be 0xdc420e4bed80d6 0x2fbe2dc85ea86e3)) (q (w 0x107a5f8c6570d65 0x146429a4bb99772 0xe9c104841e97e7 0x16ac1ef871497eb) (w 0x1b4426286ca97ef 0x10c419a8b7e97f3 0x19b41f74bfb886a 0x1bac1dd87070862)))) (q (q (q (w 0x1b6416c836297fb 0x3525ffc2df0e0e 0x19d43884c01815e 0x301642588649807) (w 0x301e004800702c5 0x152a604c6930591 0x25fa605c51f0b5e 0x16dc3914c0d82ae)) (q (w 0x2f8c4004c0f87ea 0xeec4e78b7e9003 0xeb41de82c897c7 0xef62df8722875b) (w 0xe023efc8550fbd 0x25fa608c05d00be 0xd945bb80e10066 0x138c34f4c1386a6))) (q (q (w 0x305e2fa8620982b 0x208c359884b1079 0xf942d18aa29833 0x134425c865b07c2) (w 0x1adc35987130e22 0x2184425883b10ca 0x9b430b881f1046 0x3064309465b8cea)) (q (w 0x21860288188903f 0x4540c5802b06cd 0x306e19b84349833 0x30760f385b3034d) (w 0x1c1a60fc5070be5 0x30144114c218cae 0x308e1b08602980b 0x17c2412c8411049))))) (q (q (q (q (w 0x5341484c258b72 0x309e1be837f05fa 0x30a60c480290309 0xd9c1b2838d05c1) (w 0x28d417e843485c3 0x28d2615c3b716fe 0x30b621884370682 0x28d419a80af0621)) (q (w 0x30b41db8b7f1856 0x30be36c83649857 0xfac1f883430591 0xdf2618c431086e) (w 0x27e44234c338512 0x30de32086d0986b 0x30d42a04c398a1e 0x30f61f582c89877))) (q (q (w 0x150261fc1950735 0xfd41be4b199632 0x2f1e2aa8bc69883 0x310e014802b06d5) (w 0x303a622c6730c3d 0x6540e74c0f8e66 0x31263728996988f 0x195c3014c4b8dc6)) (q (w 0xdec02d828e989b 0x197c3834c4f860a 0x193c38389ce98a3 0x15740c44c538caa) (w 0x264c33a898c98ab 0x316639c8ab498af 0x188a55ec2ff1579 0xd5455e4c5b80a6)))) (q (q (q (w 0x317621b836506d6 0x14d262fc0b503dd 0x1b741b14c618232 0xd9a632c5ff18c7) (w 0xc0c21a4c678dba 0x31ae28c8c6098d3 0x292636c3030e41 0x1d4c0024c6f8992)) (q (w 0x17d431a86228ea7 0x31ce028838098e3 0x224263ac28d0701 0xdaa63bc9d90652) (w 0x2bc0f74c7984ca 0x31f605480d498f7 0x1b4a63fc38d081d 0x10145664c818c82))) (q (q (w 0x320e184837c959b 0x321637584050e42 0xd4c4f483050701 0x2b3e5678716990f) (w 0x32263778c870591 0x31fe4f48c8718fd 0xd9a645c473092d 0x19d43594b8b9716)) (q (w 0x308e611870a991b 0x222a647c6730e4d 0x2faa648c327064a 0x1f6c3ec4c93822a) (w 0x325656689e88fb3 0x2fda64bc03103a9 0x31fa64cc5ab1632 0xd4c1b28c870eaa)))))) (q (q (q (q (q (w 0x31fe171870c8eab 0x13aa64dc3f513d1 0x32145994c9d8162 0x2d843904c9f86a6) (w 0x21fc19489929943 0x14402b80cc9947 0x340038122994b 0x32a602d837c994f)) (q (w 0xb22411c84b1045 0x26fa425c3bf075e 0xc0c5e04cab8c5a 0x17d430f4cad9096) (w 0x32c60168534995f 0x1072659c3f30705 0x1a345b04cb595b2 0xd9a65bc7250e46))) (q (q (w 0x14e450d86df0bf6 0x286e08c8563148e 0x32e65fb83df15a1 0x32ee1a9814914c1) (w 0x32f61db8343086d 0x32fe38286d50c05 0x2d8416484010e45 0x1b6432787069983)) (q (w 0xeec218836518ba 0x330e2d5871498bb 0x1bda526c0571499 0x194435046f78caa) (w 0x1a6632886988d43 0x1a7223ec44108f9 0x194434d469d8ca2 0x149622185248d37)))) (q (q (q (w 0x1a7a516c55b1459 0x193c338469f8ca2 0x31ae2ac8c6a8ce3 0x27da60ac6511829) (w 0x192c32e49f78222 0x9d612782748cbb 0x9da13cc24f04f1 0x10ec2244277849e)) (q (w 0x119621e84648893 0x1a02233c43d08cd 0x193434146818c9a 0x19fe326867e8d07) (w 0x952129c24d04a5 0x5643fe4255849a 0x2b9e03d8ae68ffb 0x2ffa662c13b1779))) (q (q (w 0x193c5974bff878a 0x30b61148c2c965f 0x30aa215c42b1959 0xc044f74c2b8452) (w 0x28360078a0c93df 0x1232dc62d0cb5 0x1d2400247518ea2 0x163a780048e93)) (q (w 0xaf2012c75d0049 0x1eac15e474f8f52 0xaf63d782bc8ebb 0x12723d4c7e90939) (w 0x1fbc24e47ab8fd6 0x1fa63f8849c8f5f 0x1dc224ec7f30939 0x206c3c147719082))))) (q (q (q (q (w 0x1e4640d87908f07 0x1dca3c7c7db0f1d 0x1f6c01247738fb6 0x1f6e42987e0804b) (w 0x1ea23a7c8530e9d 0x21543a447a990a6 0x1d7642a875c8e93 0x1d9a3d5c8550f55)) (q (w 0x21143c94767908a 0x1e6642287988f27 0x123f0c8450fc5 0x20d415e4005906a) (w 0x1ebe41a87ae857b 0x1d423f1c80f0fc9 0x203c3f44751901e 0x1f2e3e687ca8fcb))) (q (q (w 0x1e723c4c7cd0f11 0x1f343b4479d8f9a 0x1f163e687c48ed3 0x4a3e6c9770025) (w 0x110c00944a7894e 0x10fe21f80128887 0x4a3f4c9010025 0x110400944398872)) (q (w 0x111622280128883 0x4a250c4a10025 0x247400944ad895a 0x1fbe4b380128fd7) (w 0x4a3f8c94f0025 0x261c00947f39306 0x206e4bd8012901f 0x4a41ac96b0025)))) (q (q (q (w 0x25cc0094841926e 0x214e4508012908b 0x4a42ac96f0025 0x230c009487d90fa) (w 0x4600884b08027 0x12c2005c00b0961 0x2dd41c1400f801e 0x10ae210842a8963)) (q (w 0x2ff2450c00d13dd 0x1c50648c38e5a 0x143c3208bd49203 0x3c008897e923b) (w 0x126249bc9cb0016 0x253e320850f08ae 0x259e0a68143087d 0x25ae0a6814312fd))) (q (q (w 0xdd24b7c3d71439 0x25de43589738ebe 0x25ee2d885bb001d 0xd9a4c1c2e70e11) (w 0x27be12e898786ae 0x1062506cacd06fd 0x96c1b34b7595b2 0x110a5fec35317ab)) (q (w 0x10fa656cae30502 0x331e29c8a470a3a 0x13dc1548b350d71 0x10d259ac32900d6) (w 0x10ae425842b07f2 0x10c419a83411879 0xfc421a4c3d886e 0x30f44258335086b)))))))) (q (q (q (q (q (q (q (w 0x10ae2158430987b 0x1c4a664cca50701 0x332e36a86270ce6 0x14a2666c03306c5) (w 0x3e40b98b9b9736 0xb7c55b4ccf8b0a 0x2caa55bc70d0e12 0x1c8a595c26904de)) (q (w 0xcd41644cd18dd6 0x4a43a54cd38682 0x335e2c9871499ab 0x336627784f30939) (w 0x1c2a66dc1090fdd 0x1b5c2a74cdd8db2 0x338607b817299bf 0x178254aca950d71))) (q (q (w 0xd5461f4ce38b2a 0x10cc66986ef19cb 0x33a6193841e99cf 0x33ae325864d0d65) (w 0x33b6127824d0545 0x1bb42e1851f167d 0x33c60aa80ec99df 0x4240c983570a42)) (q (w 0x272c669888c99e7 0x33de237862699eb 0x20be3f2882f0cb9 0x335c67cca570bc1) (w 0xdd267dc57b0b26 0xfcc1bf4cfd8252 0x213267fc35302ba 0x164c2f04d018f46)))) (q (q (q (w 0xa8a682c57b1a07 0x172c6684d0784f2 0x252c1fd88dc9a13 0xfcc1fa88f69a17) (w 0x15ec6714d0b9a16 0x3cc093816c99c7 0x343e03182a89a1b 0x1f0a688c6ef0e11)) (q (w 0x3342689c3a9057a 0x345639685cb07f6 0x340a002c0050eed 0x87445f47778afe) (w 0x9b430a4d0390f2 0xf9c2d087169a2f 0x43409084389a33 0x347623684909a37))) (q (q (w 0x24da68fc11f0a65 0x1d42690c5c90b86 0x443f84d2381e2 0xdda692c00b001e) (w 0x3c4074d2784d6 0x35a694c9d30016 0x3342695c09500fe 0x1d463e4d2d8e5a)) (q (w 0x34be33a861098fb 0x1fc005850101ad 0x25c0664d31812a 0x13cc2f24d338152) (w 0xf8e1f187149a6b 0x34de032812d02e1 0x14da66ac13319a9 0x87c4384d3981de))))) (q (q (q (q (w 0x4bc1ba4d3b846a 0x29f60ad8a7c9a7b 0x1c5269fc29902e1 0x1ab42f24d419442) (w 0x35162e485509a87 0x351e6958c7d12fd 0x5560aa815b12fd 0x1c5a606c15f1819)) (q (w 0x29e26a4c2f105e6 0x25c51a4d4b8e5a 0x13ec3d487f49a9b 0x35464e289791a9f) (w 0x33426a9c7291641 0xc245994d55880e 0xedc65b4d578ca2 0x356639883f5085e))) (q (q (w 0x356e0af81570fe5 0x1852002c0050201 0x3ec0b941018092 0x13643084d5d80d2) (w 0xeec55d44d589aa 0x11e023810089b3 0x2dda080c78510a1 0x1cdc4a24d5f8776)) (q (w 0x16326b0c9491266 0x1d2c40580f301e2 0x25326b1c7ed0f5e 0x35964c089790e6e) (w 0x359e1b486d90e11 0x1c526b4c64d0e21 0x29444e84d6b87a6 0x25726b6c9cd12b2)))) (q (q (q (w 0x27626b7c7290e5a 0x35be6b789630e6e 0x275c4b0873113bd 0x4043744d6f9ade) (w 0x35c6237861e8203 0x14da6b9c6850c76 0x134c3884d758a32 0x126bbc59d0bc6)) (q (w 0xdc21f4d7981b6 0xe841e88418806f 0x2ece0328bb29af7 0x1c8c39386850e85) (w 0x14642ab8a749afb 0x360609087f29aff 0x360e3d1884d0dd1 0x36163c087a3054d))) (q (q (w 0x2e860b98ba10551 0x1ba26c3c21f0351 0x362620f8ad995b2 0x15426c5c15d0709) (w 0x34926c6c1250b1e 0x167438a4d2592b6 0x36461ed841c9b1f 0x29e26c9c12f06ed)) (q (w 0x293a6cac3c50cce 0x442204d978e52 0x366e3778c3e9b33 0x367618a831d0f61) (w 0x367e08f83c706d5 0x368634482890c41 0xfd46ac8343196d 0x3c41a4d598e62)))))) (q (q (q (q (q (w 0x368e4d080110016 0xfa26a3c21d1a8d 0x1b5439347c98f92 0x369e52b8a809b4b) (w 0x153a6d4c10d15f9 0x10626d5c47102be 0x35ac5514dad8fb2 0x1dfc3e984189b5f)) (q (w 0x2ede5db81729b63 0x10726d9ca210e2d 0x1bbc3854acf959e 0x36de40283749b6b) (w 0x32de39883ef196d 0xd0c19b83ef1941 0x47c55d4ca18e62 0x19cc3884db98772))) (q (q (w 0x49422f85509b77 0x18ec23784969b7b 0x13fc28489369b7f 0x28065918a009b83) (w 0x1c1a6e1cabf126d 0x33e438a4dc58dde 0x23d42d089de99f3 0x2ede5db841c9b8f)) (q (w 0xb2459986670e0d 0x34346ae874a9b93 0xf1c4674d0d9a6e 0x372e00780369a6f) (w 0x1f926e6c75f104d 0xde26e7c59d0b26 0x164c3f64dd193f6 0x2a4c3cf45938b3a)))) (q (q (q (w 0x274c0088d289527 0x36ce6d988109a53 0x374e4cc85cb11c9 0x2dfa538ca710bc1) (w 0x30b46158bfb061a 0x13d42f24bfb8452 0x37562c585e09857 0x375e1a183370591)) (q (w 0x194432a871f13a5 0x36566ca83ee9bb3 0x376e08f81210025 0x366623484711b31) (w 0x271c008800f1035 0x377e66c85e49bbb 0x11026f0cdb70f9d 0x14645174de3821a))) (q (q (w 0x379e23785509bcb 0x376a6f4c075092d 0xf646db4ddb821a 0x187c184828e9b6f) (w 0x1dfc5c84deb8c46 0x1d428984969723 0x125c26185169bdb 0x125c016848e9bdf)) (q (w 0x36dc3e7841c805b 0x43429a4df187b2 0x333666683649be7 0x10726fac30d0d39) (w 0x57c2a84df795de 0x14842214df988e2 0x178452b87109bf7 0x287a6fec67514af))))) (q (q (q (q (w 0x2bc0694dff8cca 0x100c6194e018672 0x16841ef8ace9c07 0x381e2c78a569c0b) (w 0xa92704c12f11cd 0xf5c1ba4e0b8f6e 0x178a707c12f1c1b 0xf5c0ed44d589aa)) (q (w 0x9c41b941db825e 0x9cc1bb4e1187aa 0x134c26786109c27 0x34a26ac4d51c2b) (w 0x107a70bc0d5004e 0x167c2f14e198642 0x386e13d837c8b3f 0x2ef270ec5c10a95))) (q (q (w 0x19cc3094bbd825e 0x3886537884e9c3f 0x34c06a80270149 0x38961088ba49c47) (w 0x17c2713c1250705 0x38ae2de8e2989fa 0x7ac0f4830b0179 0x11f2716c4a90b66)) (q (w 0x4540c54e2f89c2 0x1ce462e4e318106 0x197c39a87049c67 0x10ae1fa842a9c6b) (w 0xebc4258dd70869 0x1a146504c319862 0x316e0288c5a9c6f 0x1532579caf30bc1)))) (q (q (q (w 0x19b43834e3982a2 0x10bc35f8d4a9c77 0x1afe5e0868d1096 0xa42215c72d0855) (w 0x352e02f83090c3a 0x30c271ec72d1781 0x1f40c54c318e6e 0x390627b86b89c7f)) (q (w 0x622721c0790885 0x1c41118e45828e 0x392633a87169c8f 0x392e35b8b830bc9) (w 0x10c2726c30306a1 0x1502727ccbd07de 0x13c0c54e518276 0x319c3004e53830a))) (q (q (w 0x395e27684929cab 0x146c29b4e59888e 0x39762c787229cb7 0x397e33182630bfd) (w 0x1c2c730c5fb0a6d 0x398e1b286d90dbe 0x3996102859b0bc5 0x17f2733c5f50bfd)) (q (w 0xbf40664e698bea 0xc346414e6b815e 0x54c0ac87ea9907 0x39be0908bea9cdb) (w 0x14e2738c5190a9d 0x4343f54e7388a6 0x32a44f44e758242 0x30143094ca986a6))))))) (q (q (q (q (q (q (w 0x186c273869c980b 0x38f435f8cd1190a 0xa4230dcc4107ea 0xf0452246bf80b6) (w 0x38402d87ea9cef 0x14c273cc37f06fa 0x46c5f54e7b8a32 0x39fe1db8b489cfb)) (q (w 0x3a061148cd30859 0x3320c6c18d0379 0x15845eb40318062 0x2f5e2b08e72837b) (w 0x2af23d9c5550f65 0xbf41484e8387d6 0x2dda743c3831d0b 0x163c2a04e839d06))) (q (q (w 0x30f61208c3c9d13 0x2bca745c3c316f9 0x17c2746c57d0b22 0x93c1b94e8f8a1e) (w 0x3a4e09b85429d23 0x1b8274ac805108d 0xf644c24e978bea 0x333e1058cce9d33)) (q (w 0x82c2c28b9b02d9 0x2045854b9b81f2 0xd941ab80369617 0x65c4704e9b86d6) (w 0x85c0b64e9d9182 0x7fc1058e9c9d3f 0x3a6674c894c9d3b 0x151a750c3d70839)))) (q (q (q (w 0x2e8a751c5ab1432 0x16142944ea581f2 0xf6450c4ea781f2 0x10f47494ea98b32) (w 0x38962cc8e249d57 0x1c924b9c9731011 0x80c5b24ead8d1a 0x166c0fc8af29d5f)) (q (w 0x2592759c13b1d63 0x158c5234eb58dca 0x3ae637189809d6f 0x227a75dc11d17a5) (w 0x155c2b289691d26 0x10f442389f91d7b 0x3b0622985369d7f 0x3b0e2ba8eb51a36))) (q (q (w 0x1ba275ec43d1d79 0x259261ace93186a 0x15d4762c6e5037a 0x3b0e761897c9d8f) (w 0xda2513c43d144d 0xe741b24ec984ca 0x3b36235861e9d97 0x9741b54ecf8d22)) (q (w 0x1ca4342871e9da3 0x18c4317897912e2 0xf1c0d34ed38dd6 0x166450c4ed5871e) (w 0x2f2250cc43d167a 0x3b5e76082650db6 0x284a76cc45318d5 0x13f42f54edb813a))))) (q (q (q (q (w 0x4ec21e8ea29dbb 0x1a2c2dd87249d47 0x4400584389dbf 0xe3c1dc81a69dc3) (w 0x11bc2fa8dea9dc7 0x246c314862f12e2 0x3b9e1e0870c9dcb 0x3ba63728ec112c9)) (q (w 0x1c92775c29d0dd1 0x3a4a776c68b0b9a 0x1c1a777c84713f2 0x3bc633686eb077e) (w 0x10e2779c38f0e11 0x3ad277ac0e3023a 0xe3c1b24ef78aaa 0x3b2e76584189df3))) (q (q (w 0x97477dc5f51621 0x3bfe22986049dfb 0x3ba607580e31dd1 0xd9276aced51d91) (w 0x69c1cb838f1a36 0x1b944b28ec30356 0x1b7c76a4f019dd2 0x3c044608ef51d82)) (q (w 0x3ba421c86e512ca 0x1c2a761cec31d72 0x46c7644ed58cd6 0x75401381829dd3) (w 0x1f6420f4027821e 0x4dc4b98eaa9deb 0x285650a816c92e7 0x3c062a684e10a9d)))) (q (q (q (w 0x33e2781ca150a85 0x2bfa782c21707ae 0x28542a34f078446 0x3c2620481ee942b) (w 0x3c2e11180870301 0x3c363e8885b1d4d 0x4dc21e820b0e89 0x37866f084188e8b)) (q (w 0x1072787c2050bc1 0xe4c3914f11864a 0x4dc2a343998732 0x34f61f38d3c8a8f) (w 0x25f2789c3d91411 0x1742a64ec39d86 0x81420e4f158a96 0x1e443df4f1787ae))) (q (q (w 0x383c1eb81d91e33 0x13740074f1b825e 0x3c7e0ad85529e3b 0x1892790c65f0bfd) (w 0x163c2f44f238ce6 0x37d43914f2589da 0x114c2fe4df58e3e 0x2c5e1368b169e4f)) (q (w 0x300a794c3d91431 0x1ec51c4f2b8b32 0x18c44b8891b050a 0x18a43888d650cea) (w 0x211c43486e90dc6 0x166459e89f916a2 0x1cb475c4a39887a 0x28e64a68a39130a)))))) (q (q (q (q (q (w 0x3cb62b281190a71 0x2b4c797c25d1235 0x3a7c37480ef0c62 0x20244fc8785108e) (w 0x3cb444f81371d26 0x25e4372896508a6 0x10f437189810e52 0x3b0c51c8f29130a)) (q (w 0x35d251cc93512fa 0x17240074ad388a6 0x3cb62ab85309aeb 0x2594798c51908a6) (w 0x155c53b4f338dca 0x3ccc4be4f358a32 0xb2251cca3912d2 0x317e4ba8a3518be))) (q (q (w 0x69a799c6e512f9 0x14ca79bc6ef0aee 0x35d40d14f398226 0x11c479a85510ae6) (w 0x1b5c3844d75801a 0x15cc77981a69e77 0x14ca779c6eb001a 0xe5c77c4f3d8aea)) (q (w 0x46479e800d034e 0x3ce436b8ab49df3 0x259437189811df2 0x3b0c79989650aca) (w 0x1ba277cca3912fa 0xeec7684f39908e 0xd9279fc6e31302 0x2dfc164852f072e)))) (q (q (q (w 0x9f42498ded072f 0x2bdc2898aeb00be 0x3d0603d89750c8e 0x289c0778ad312d1) (w 0x211c3c289f902da 0x25e431586e910a2 0x25c409781ff1e82 0xd1c5fd8ae711c2)) (q (w 0x11c45314a2792ea 0x3af437489690c52 0x20544fc88491d56 0xe5c2494a639022) (w 0x2bac02f827d092e 0x13dc4bc864715ee 0x85453185e309da 0x25d403d8a2710f6))) (q (q (w 0x211c7758b9e872f 0x4dc75589f313f2 0x146479649f3887a 0x27ce4f98a2792d2) (w 0x1d40668d4d0865 0x21ec054819519a6 0x8544708ee31182 0x7cc0ff8e9d0416)) (q (w 0x114c4f9800d12ea 0xe5e44f83971236 0x33441cc83fb0341 0x3cdc55843999cee) (w 0x19b462f4a63801a 0x298c10f81950e1a 0x26142d088e102b6 0x163c00683bb0732))))) (q (q (q (q (w 0x3bc79f43999d72 0x230476987451236 0x211c4c08e770dd2 0x16644fc86e3130a) (w 0x163c1cc89691d56 0xe5e75a889f072e 0x154a1ccceb912f9 0x6a40ad86d708e2)) (q (w 0x298e2bb800d0dde 0xe743578abf12f1 0x106420e86e90bc6 0x21a43ec884914de) (w 0x2a04007886b10ca 0xf64531858f0b92 0x1bac2bb81a9130a 0x85c00689750dde))) (q (q (w 0x227c4be8397129a 0x3ad42ab8d7494c7 0x1c241c781a102b6 0xe64531800d12ea) (w 0x25f449a8a391df2 0x7147604ae79d86 0x2b9c75a85190e12 0x28e477c8ec314c6)) (q (w 0x7161cc893512fa 0x2b141e68ef319a1 0x20244c2875f06ea 0x25a409b8eab1e52) (w 0xe5c4a68399038a 0x3b0c51c8ef9113e 0x69a0e2c93512fa 0x3cdc384838f1d8e)))) (q (q (q (w 0x3c2de8b4c872f 0x69c22c804d0586 0x4642ba85390306 0x158c0068975148e) (w 0x51c0e2896d044e 0x23844b9889f1d86 0x1cac4c283d91d46 0x3b0c0068411072e)) (q (w 0x7144b6893512fa 0xe6639c8ab0872f 0x7144b68397129a 0x3ad4761800d1e6e) (w 0x131c78e439792fa 0x28e638285f30bda 0x3a8c47081470309 0x1cac4a6898507b2))) (q (q (w 0x14e436b8a390e72 0x158c0898f3d0a66 0x25d41198f3312ca 0x25b41cb89351d86) (w 0x3a644b94a39838a 0x2612523c7390e56 0x291c4b983d9158a 0xf0479d8ec492e7)) (q (w 0x227c5238973129a 0x24d44be83971472 0x68a1cbc1c512da 0x3a4b9c5730b72) (w 0x154438584770cd6 0x69c0ad838f1dee 0x344b98f370346 0x3bdc78a41a392ea))))))))) (q (q (q (q (q (q (q (q (w 0x68c2ba800d12e6 0xe5c77b89688347 0x25ce0e2896d12fa 0x1b944b285191a3d) (w 0x1b5c78a4a3992d2 0x68c4b98a3894c7 0x7144b6839712d2 0x3c6a0d1cec312fa)) (q (w 0x3c641ba41c583fa 0x16e453e439783b2 0x25f40d18eb892e7 0x28e622784908347) (w 0x158475a4ae78a0e 0xf5c0fe841895d7 0x2fee08c8e7295ef 0x4141ab852101d9))) (q (q (w 0x2b6c00740ed828a 0x1bbc6eb4adb945a 0x347e0078ee098bf 0x347a6a6c65f1b89) (w 0x20c4a74d1f92ea 0x11c45738ada9aeb 0x259256dc079029e 0x19c2573c6e517f6)) (q (w 0x2bac5734dc585d2 0x3a662fa860095cf 0x253452386d71561 0x1b8c10489810a62) (w 0x3a4c404878502da 0x230473d8969026e 0x14e421e80ef023e 0x227c372896508a6)))) (q (q (q (w 0x291e575893515ce 0x2b92573c5bd0bd5 0xf6420b4ae58b5e 0x16c4378857895d7) (w 0x3a8e235848e9d3b 0xdd2761c8051c1d 0xb9c3384ec587b2 0x291e523897c9d8f)) (q (w 0x1852769c3270d6d 0x148453a4ee195be 0x3bae1ec87129dc7 0xdd252cca590e2d) (w 0xf1c54d4ef3824a 0x1bac1e38c509def 0x3c6e27f86d09df3 0x3c7636984df0d95))) (q (q (w 0x3594794c3bb1535 0x3cde4a686a31302 0x3cf649a8ebd1bc9 0x3cde4be86e31e6d) (w 0x1ba279fc45d0c09 0x27e479e4f418c52 0x3cfa79ecf3312ca 0x3b944c0825b0cbe)) (q (w 0x211c37486e30c52 0x3ccc4b2897d1e7a 0xe745058ee49e7b 0x1f3c4238af70dd2) (w 0x2384761897d126a 0x3cf421c835719e2 0x3cdc49a81a31a36 0x10e679989650a32))))) (q (q (q (q (w 0x282e4b88ebd14e9 0x347c2c78a630af1 0x125c27684ff0bc6 0x11c4323807b0986) (w 0x291c4b681a31d7a 0x27ca0d1c519126a 0x3af42298a7d0b1e 0x25f47998965126a)) (q (w 0x291c4b68f37042e 0x27cc0d1891a93e7 0x213c5378e0f11c2 0x25b479b8217126a) (w 0x10e47998965148e 0x28fa0d1c9f9100a 0x18bc50549f38c52 0x197c0ad89f31236))) (q (q (w 0x1b8c707898111c2 0x20144fc81a30dd2 0x14644be8f37126a 0x68e21c8f3312ca) (w 0x25c421cc4531cd1 0x197c4f9891b0c5e 0x1ba437186291302 0x25944be81a3108e)) (q (w 0xccc57441a39e66 0x18c14e8b331236 0x19040b886e918a2 0x211c39486eb04ce) (w 0x26145cf89810f0a 0x3aa4371880913f2 0x68c4b48eab026e 0x25f449a8975087a)))) (q (q (q (w 0x291c4b68f37042e 0x18c479786008347 0x1b6c75f86e90c52 0x25942298ec10a72) (w 0x24d40d189790dca 0x1d1451341a392fa 0x68c077811f1182 0x24d4372896508a6)) (q (w 0x68e4be8a4712da 0x1c7a3a2c2110831 0x60a49ac4e109c6 0x166c2f049f380f2) (w 0x289e2b28bfa9417 0x227c523c6e512ca 0x39ea0d1c97d0346 0xf341c24a6388a6))) (q (q (w 0x29f628f854c94eb 0x2f92574c50f0931 0x1e40c44af7820e 0x3bd2678c14d17f7) (w 0x291c4be4d1b864e 0x347e39a8a9a948f 0x197c734c7290e09 0x1cac50f4e7b8dd6)) (q (w 0x3af614183809d57 0x175275fc11906cd 0x166c29f4ec38946 0x4141b34ee5887a) (w 0x2340c44ef584ba 0x34be21e8d2e9e5f 0x25e448d865f147d 0x3cce314862b0c5e)))))) (q (q (q (q (q (w 0x2b8279bc4070709 0x3cf628787350c82 0x1664697896d12f2 0x99c4708f37130a) (w 0x185409281310ce6 0x2b7c2a1853f0c22 0x3ccc374884713f2 0x1b8c372898112ca)) (q (w 0x25a4523889f087a 0xe02799c1a306a6 0x4940d18f3f86a6 0x26042fa8a649e87) (w 0x18a431886e312f2 0x2cf44fc88470dd2 0x246c75a856112da 0x68c21e8f430506))) (q (q (w 0x3d0e799897112d2 0x26127a2c19b0735 0xd4c0928f4314c2 0x29944bc4f438346) (w 0xa0c48d8f478c62 0x3d262fa86290346 0x2cca7a3c6291e8d 0x246c12e8b771c06)) (q (w 0x26044b285f51e8e 0x211c37486e30dca 0x10f47a1854313f2 0x25c41a9896912ea) (w 0x2cda7a1c1a31e66 0x26142fa86210d26 0x25945fb89811e92 0x1b9407786290dc6)))) (q (q (q (w 0x211c434816d0dd2 0x20244fc8b510f0a 0x238409881fd0a86 0xd4c79989711e86) (w 0x68c4ba843d12d2 0x2cde2ab8a47113e 0x3ad2799c25d1675 0x12c44b84b37966e)) (q (w 0x5b437481250c5e 0x27e41e68785108e 0x261459e8a191012 0x2304528896d0416) (w 0x155c6dc856112d2 0x3bc48d86e512ca 0x357c26c825d04c6 0x25340d18975087a))) (q (q (w 0x2866523889f166e 0x3ae2297c52f0c01 0x1fc2484a199432 0x2c00887ee966f) (w 0x339275ac991001e 0x4543f74ce58802 0x11ec6fd4eb9820a 0x7327a1c5510a9a)) (q (w 0xd541b14f478132 0x2a2a7a5c25d1e93 0x14c23e4a8b865e 0x3d36247849909c6) (w 0xaca7a7c3c7117d 0x2ccc1b082b705fa 0x185417b82749ea3 0x17d45354f538c22))))) (q (q (q (q (w 0x32762808c9c94d7 0x36d258ac2171629 0x214a6dac2c9076a 0x22b4005800f0022) (w 0x2b9628f8ae49eab 0xef21c9c393034d 0x3a1dec6d70e56 0x308a7abc4fd0a0e)) (q (w 0xdd2611c6db0dae 0x3d6e4028f59826e 0xb9c7aec38d0591 0x37727afc7090e0a) (w 0x38726eec9c70016 0x15940c54e1d8a3e 0x2240c04f61811a 0x5442ae85509ec7))) (q (q (w 0x19be33786029ecb 0x94a535c63914d5 0x1d443c9813d1a4e 0x1a72129c7b10f5a) (w 0x119a693c30f09d2 0x16642a04f67899e 0x1efc5a885409ed3 0x23e27b5ca1d0276)) (q (w 0xcac1938873010e 0x3dbe5108bf69edb 0x3dc61b280e10fd1 0x5340a18c930fd1) (w 0x13b40684f7386a6 0x56408d87e89eeb 0x7f410488d91172 0x36c40b64f7781c2)))) (q (q (q (w 0x3de61f88e1a9b63 0x2ede0358325176d 0x71e06a81c701a1 0x243c48486750c25) (w 0x18a412786410c6e 0x3df637189109ef7 0x3dee4238adf1ef5 0x37925eac12117a9)) (q (w 0x360c6764de58aae 0x3d927bfc90f064e 0x33347b84f658b6e 0x3e0612e8d5e9ee3) (w 0x21ca7c1cf7d1226 0xc4c19582ad00e6 0x2ccc3f48d8904fa 0x3ccc1b1810d073a))) (q (q (w 0x2f5445c821104ba 0x24441a9890d1592 0x23f47be89130c52 0x2b26321890f1f06) (w 0x2b247c1c6e51205 0x1b944884ac99222 0x1ca464f8c509f0b 0x186a7c3c6eb121a)) (q (w 0x33b419388fd0e5a 0x243c37488510f4e 0x18a41a9890d1f0e 0x2b2447c8f7d1226) (w 0x3dec374461b9222 0x18a4488861b122a 0x2b261948cec8c37 0x225a7c3c5f90e19))))))) (q (q (q (q (q (q (w 0x243c0358c31047e 0x9341278ac9054a 0x243439c8c3d10e6 0x1ce47c38d5e9863) (w 0x241c7be89130776 0x387c3674f878c36 0x145432f86351212 0x33b4189832510e6)) (q (w 0x214442387a715be 0x244412787351e82 0x241c7be89130c52 0x3dfc7c388fd0c36) (w 0x3e1c47e86291222 0x18a437489109c3f 0x24543958c9e9e83 0x243412e8f7b06c6))) (q (q (w 0x241c7be891306a6 0x387c47c8f410c36 0x387e08a8bfc8c37 0x3d0608281150fd1) (w 0x3dfe488810d1f05 0x1fa45ea8f851205 0xd4c1c082811efe 0x96c01482b29eff)) (q (w 0x23f464c89149f0b 0xd8412b8e83159a 0x241415982b511b2 0x1fa40af804f02b2) (w 0x186c486837b1f0a 0x3e0a7c3c0e1024a 0xdf402d87e917aa 0xd4c7bf80e11f0e)))) (q (q (q (w 0x1b8c4894f7f9222 0x3e2617f82ae9f0f 0x58a7c5c1311931 0x3cca7c6c28101ce) (w 0x17ec2494f7f9efe 0x243c43985130d9a 0xc9c192806308be 0x2b7c67682a50c2a)) (q (w 0x1ba442888470f4e 0x17ee47c824d049e 0x305a7c7c50f0d99 0xbfc2fd4c178512) (w 0xdf417e85fa9f23 0x23f460b89091f22 0x1b8c1b3891309b2 0x186c7bf83531906))) (q (q (w 0x305c48445fb9222 0xd4c64185fb0c5e 0x3dfc47c861b1222 0x3e4e6418c168bf7) (w 0x3e0a7cac61b06a6 0x38414387e90242 0x3e5e64389110bf6 0x3e441b1839d1b61)) (q (w 0xf341f888fd1eee 0x3dcc44b8f9706fa 0xd4c6418c87024a 0x18bc2fd80ef0c36) (w 0x23e44888f951212 0x4040b645fb9efe 0x3e4608c8f829eef 0x3e1a7cac7e11065))))) (q (q (q (q (w 0x144c3668f978cbe 0xc94339890f10e6 0x33b43098313064e 0x214442387a715be) (w 0x240a7ccc911049e 0x1b8c372891314ca 0x14845ac801094cb 0x17fc2fe8037089e)) (q (w 0x186c5324b598cbe 0x243c31789090bea 0x24447bf88f90c62 0x3e767c889109f37) (w 0x7cc11d8ecb11f9 0x236466189049d97 0x326c1f9855f122a 0x3b2c439832511fa))) (q (q (w 0xf347ce81870302 0x28843ec835313d2 0xa940318ced108e 0x244437488510f4e) (w 0x23e47cd824d049e 0x2362661cf731efe 0x241c0ac816d03fe 0x13646188f7101de)) (q (w 0x24345bf8f7d1226 0x17ec7bf88f906a6 0x1ba442887a70f0a 0x330c44b8f9b1222) (w 0x1cd47c34ecb824a 0x15042cc89071ee7 0x1b343698685122a 0x3e6448789090a26)))) (q (q (q (w 0x49476588fd064e 0xc4c42389f90c36 0x225c035887319da 0x21443d382a51986) (w 0x3e6c126824f0dd2 0x3e764888f7f11f2 0x288448385990e21 0x1a1448a8673108e)) (q (w 0x1ac43985130d9a 0xc4c126824f054a 0x1e9c6768327121e 0x23f47cc890910a2) (w 0x24447cd88970dd2 0x186c7bf88f91986 0x243c28986d31ee6 0xc4c30d88fd064e))) (q (q (w 0x225c035887319da 0x21443d382a51986 0x3e6c126824f0dd2 0x3dce4888f7f11f2) (w 0x1c52618cc311f0d 0x211c5d6ca21175a 0x24547cd89110dd2 0x30c448385991936)) (q (w 0x3dcc618cc9b122a 0x1ba442887a71f3a 0x24447bf88f91f36 0x1e9c7658c309ee7) (w 0x23e47cd86e910a2 0x243a618c9111efe 0x3b2e47e83271f2e 0x1e9c6768f731862)))))) (q (q (q (q (q (w 0x3e6c48886e910a2 0x3dc2618cf7f11f2 0xb241f589e902be 0xd4c5bb82e31ee3) (w 0x3b2c2fd890d16fe 0x1ba442887a719da 0x3dfc47c8f9b1222 0x1cfa765cc31120a)) (q (w 0x31c42ad828d16b2 0x17d46df8d730d0e 0x184c4844b5988de 0x1b343398b5918e3) (w 0xc9c48785130da6 0xc4c486824f11fa 0x2ddc1318f7096b3 0xd4c4868b5916fe))) (q (q (w 0x17ec7bf88f90c36 0x30c44828ecb1f36 0x330c44b806b10e6 0x2b7c67682a500c6) (w 0x1ba442888470f4e 0x23e4488824d049e 0x5ca2fdcf9b1efe 0x1edc583461b80d6)) (q (w 0x18c41938cec8f6f 0xf342db8cd096b3 0x93c5838e91122a 0x330e41286129863) (w 0x1b7c1b34d738f7a 0x244450d8f829b7f 0x3b2e7a58a8a9437 0x3dc65998f411d35)))) (q (q (q (w 0x319c631808d1ea1 0x974486865f0bfe 0x9fc1428f709ea3 0x3dc62fa82b30c02) (w 0x9fc16487031e95 0x9741598b950bfe 0x18ac484808d0bea 0x2c427b9c90d0c52)) (q (w 0x1ba27bfc25d0c72 0x211c5ac88f91ee6 0x2c1c3de88050f46 0x1cac48788fd122a) (w 0x244450d87350e72 0x286e2fd88fb049e 0x243c48a87b716b1 0x1ede12787350e56))) (q (q (w 0x2c1c7b9c8051e71 0x3e0a7ccc24f1f0f 0x24242fa825d1622 0x3e76314862b1f37) (w 0x24543db88f91f32 0x1cac488890f11fa 0x17ec47d87350e72 0xddc09b89048f6f)) (q (w 0x298a618c24f1862 0x3a242f44a638ac2 0x23e477e89089d13 0x143c48786310c56) (w 0x298c48281371d12 0x30c43df8b510ac2 0x23ec50d88970f6e 0x18a437289030bf6))))) (q (q (q (q (w 0x30c440288470dd2 0x23ec50d88970f6e 0x1b5c0de4a1b8bf6 0x23f43db8a639562) (w 0xaba3dbcf831436 0x3d2c1648a8b04fe 0x18ac47c890904ba 0x197c336890f0c62)) (q (w 0x286e31483bb121a 0x15023dbc7b71221 0x98c5ca475b8eb6 0x3a267b983769863) (w 0x342277ec3bb18a1 0x364c74888d9079a 0x17d45324d93849e 0x18a4317890914cb))) (q (q (w 0x18c44874f838dd2 0x2f027c1c6e91f06 0x1da40364f998d0a 0x33b434083251072) (w 0x184c30a8461054a 0xc000824f0c5e 0x21443d382bb049a 0x21ca000c84715be)) (q (w 0x13b428985e30432 0x19cc29e864715c2 0x2b7c12786130c2a 0xe4278a6f108e) (w 0x23e400186291ea1 0x241409b88970002 0x241c1eb88d91a12 0xf3448a86a30f6e)))) (q (q (q (w 0x2444428875f06ee 0x612785fb11f6 0x3e5c47c8a3f1205 0x1ba47c186290dca) (w 0x3bf447e80010007 0x648a86eb1222 0x9360018e951d21 0x17ec47d89110002)) (q (w 0x1ba43148a648003 0xf347488805108e 0x245400089091f32 0x62fd88fb1222) (w 0x10ba15dc24f160d 0xeec4868efd18be 0x20144238002947f 0x28fc1e6824c94cb))) (q (q (w 0x93648885fb11f6 0x93447e8a650575 0x24442fd88fb0002 0x18ac7cd88f88003) (w 0x1ba4314824d8c62 0xaee4888001121e 0x2424046825d1ee1 0x18a4318862b11f2)) (q (w 0x44878911121a 0x23f41dd842e947f 0x243c6768b590626 0x3a441e687a70002) (w 0x244415d88510ebe 0x299651f85fb11f6 0x21cc13e8f411e15 0xc4c7b6832b055a)))))))) (q (q (q (q (q (q (q (w 0xf1c45c82111b12 0x241c486839d1666 0x494000890f0f6e 0x97451f824f06ee) (w 0xf5c46c8a6511f2 0xaec428875f1d22 0x28fe2fd88fb1222 0x23e451f8f911da1)) (q (w 0x10ba51fc91114ca 0x28fc47e83bb1d96 0x3a441e68a6511f2 0x243415d88510ebe) (w 0x3a4215dc5fb11f6 0x1c1c1e68a1b1ee6 0xd8c54586d9085e 0x23ec486825d1e96))) (q (q (w 0x28fe1dd89110bf6 0x33b41e68313085d 0x21443af87a71d22 0x28fc47c8f830c62) (w 0x243c2fd88fb0776 0x2d6251fc9110002 0x44878f831a02 0x299651f88fd1222)) (q (w 0x245409b8d931209 0x2b861278b0706ee 0x20144238f9d0dd1 0x23f453288f915c2) (w 0x23ec15d8897147e 0x2444000890f0bf6 0x362432b89e48003 0xcac27b82190d72)))) (q (q (q (w 0x9743228c648577 0x29962fa8d70947f 0x2ed2570c20f16c9 0x2b2467688730626) (w 0x8a45b288729593 0x2cc45e74bb583e6 0x4dc7bd8bb5120a 0x2a2c36f8897085a)) (q (w 0x3d2c1b18c630232 0x2b2447c825d1da2 0xf341f3812511b2 0x1e9c5378e9106ee) (w 0x1ba4428884f0ebe 0x244448a86e51206 0x243412783bb0e5a 0x1edc48385fb11f6))) (q (q (w 0x17c1564ac98002 0x241403185cb0aa6 0x1b7c09b81730fd2 0x225c0778121021a) (w 0x974111836b06c6 0xf5c09288f911b2 0x3a441bb8b5910e6 0x1e143d3883f0576)) (q (w 0x214442686eb0ebe 0x1b9437487411206 0x241c2fd88fb049e 0x23f435180010f6e) (w 0x2cc648881f31592 0x30125dac8230c25 0x93c5e7ca090cea 0x2d647bf88f898bf))))) (q (q (q (q (w 0x240c42885f50f4e 0x23f448886e50dd2 0xcc45c44ced9592 0xaec47c88731e96) (w 0x21343d3883f16b2 0x1bac48886e910a2 0x2e263db8907121a 0x2e2448a83d918bd)) (q (w 0x23ec5988ced1212 0x2cc656488fd0bf6 0x1a8c00087b70e81 0x24142e581ee9713) (w 0x225c3f481370152 0xdac08c8121021a 0x23e443988d904ba 0xaec1e683d7024a))) (q (q (w 0x20fc748837716b2 0x2144426875f0f4e 0x244437286e91206 0x93c5988b890dd6) (w 0x1edc48385fb11f6 0x31c23f4cac911fa 0x225e12786730d26 0x14f42b685890b59)) (q (w 0x135435585e30bca 0x9fc48486130c2a 0xf3405788970622 0x278420c837711b2) (w 0x2b7c53788f910e6 0xc9c19587d90ebe 0x2144423884f0626 0x1c3c48886e91b12)))) (q (q (q (w 0x84448588ff049e 0x16b457c89148b5b 0x2ccc1e388b90422 0x2b2447e87e9073a) (w 0x17ec47d890d049e 0x24522d6c7b7120e 0x1ca448888fd1f0e 0x93c2d6890f0e6e)) (q (w 0x16b600085fb11f6 0x1edc48880030e81 0x2c1c40288470002 0x17ec47d8411049e) (w 0x286c51f4003922a 0x243c488863111f2 0x93e00083bb0e6e 0x1ca4487824d1221))) (q (q (w 0x18a412788fd0006 0x1c4a000c0010b5a 0x1b5c2a940039646 0x163c601424d8e4e) (w 0x47be8912849f 0x16b628e8da88003 0x306a2fdc3ab1e95 0x393c65e8b7f07de)) (q (w 0x1fa60ff8a0a8f6f 0xada439c68b1e35 0x114c7a6425f84be 0x22e62c08d34912f) (w 0x2366037876919b1 0x4dc47ccea91ed1 0x23f61988c0091f7 0x106247fc4dd0be5)))))) (q (q (q (q (q (w 0x12dc2c6490387be 0x241e2cc8b5c920b 0x242628785610be5 0x1502485c359187d) (w 0x514771490d824a 0x227e523889e921f 0x25ca488c4c91b89 0x1cb477849138ab6)) (q (w 0x25ce08c8eb8922b 0x243a505c56515ed 0x158448e490f8abe 0x286e2b38d74923b) (w 0x3d1a51fc7291df1 0x7f40ed4a47846e 0x2b262af8ada83b7 0x2aca450c4a91141))) (q (q (w 0x4646634ab38e5a 0x20be325882e95b7 0x1eda57bc2051c09 0x1cc46ca47b78e62) (w 0x2d6639c8c3c9663 0x339a5aec213176d 0x12a42eb4b89843e 0xd5c77a45d38ba6)) (q (w 0x2e261e08b888baf 0x2ede496808b1119 0x3006496807b12fd 0x127260dc2571abd) (w 0x348a61ec57b0b02 0x398262fc00101ee 0x1c243868d670dae 0x32f608f83c718e3)))) (q (q (q (w 0xa92663c0111b95 0x112a137c26f00ca 0x1cac590444b8002 0x33b6136837699cf) (w 0x17ca680c6ed1569 0x4ac2a14d098a22 0x34d628785ee9a47 0xdca50bca1702d9)) (q (w 0x4dc0b74d71870e 0x199c1e2870c9aeb 0x365609585409b27 0x378a6d4ce9506e9) (w 0x12042994dc58242 0x154a6e5cdc50a6e 0x86c0d34de38a3e 0xdda702c1ef03e2))) (q (q (w 0xbdc3414e4f8272 0x1d1c3ba80fe8d07 0x45471f40ff8002 0x51408281848eeb) (w 0xe432189109c7f 0xeec22e8bc90c06 0x20412d836b18ce 0x10fc29b4e618232)) (q (w 0x16842cd89a89d23 0x239c2cc88f69d2b 0x1b8c4e54e959d2a 0x2a2c765cbe31d73) (w 0x3a4402d82ad065e 0x175c12e83670dbe 0xeac730811902fa 0x2dfe7658b7e9dc7))))) (q (q (q (q (w 0x60421482ad04fa 0xd9c36f8e9100ee 0x398408c85d704ba 0x162c44744299dc6) (w 0x1a4c3934e6190de 0x4642148ed09d23 0x3b2e2d585408853 0x1b7c2994ee38276)) (q (w 0x10a408c825d06ce 0x3bc637189a68853 0x3bd6438820f116d 0x3bd40fc820310dd) (w 0x189c3288c089deb 0x2c008887c9813 0x17b277cc889001e 0x4f407f48ff91fe))) (q (q (w 0x14c277ec1370272 0xb3c4174f1b8aaa 0x38627a0c6b10d6e 0xb947ae4e198426) (w 0x2a440e681cf0616 0x17c2a841cd83d6 0x11bc6054a9180b6 0x2cde22a8b369817)) (q (w 0x7a27a3c5a30e21 0x4c47654f518456 0x4c42d285409d97 0x3d763f384668b4b) (w 0x3db628685050015 0x1c127b8c72b1aa9 0x1b6c29b4f738cda 0x178c25b85e09ef7)))) (q (q (q (w 0x2dc60008b709efb 0x2caa32dc0010cb5 0x43a34b2b8002 0x1d2600087488e8f) (w 0x1d2a3a9c0010ea5 0x43a8474b8002 0x1ec600087b08ea3 0x1eb23c6c0010f19)) (q (w 0x43a747ad8002 0x1d76000875c8e9f 0x36ba15ec0010579 0x45514daf8002) (w 0x36760008d9c9547 0x3432689c0011a25 0x46b14d0d8002 0x1600080049ac7))) (q (q (w 0x33526bcc0011af1 0x41294cd58002 0x1d443cd82768003 0x1ebe3d7880a84a7) (w 0x3bec4ce480b920a 0x299631b8a64920b 0x188277dc3211545 0x3dfe2fa82830c72)) (q (w 0xb226d6cdad10d5 0x1b64377838104f6 0x1d1e3a387629f07 0x4dc50b476380de) (w 0x21527c8c0f91f0f 0x26bc008800b001e 0x3e663a9849c9f2f 0x106420f83cf1b39))))))) (q (q (q (q (q (q (w 0x37561088dd49f37 0x1ba27cec6e51145 0x3d5241ec83d1092 0x55c2a64f9f8b76) (w 0xb9c0ea4fa18a42 0x2de43124fa385d2 0x3ac2ba81a69f4b 0x1b7c0a8837e9f4f)) (q (w 0x4fe3a4813e9f53 0x7f47d5c131142d 0x2bfe2af8afe9f5b 0x1fb207fc0db01fd) (w 0x19fa7d7c5970b22 0x9ec5ab42f385e6 0x1c9a5abc383141a 0x1de44f04fb1959a))) (q (q (w 0x2a4f0c3d706ea 0x160c7874fb39bb2 0x45c2b285389f6b 0xa42484fb788aa) (w 0x14da7dcc4550a72 0xd244944fbb8242 0x28c0e54fbd938e 0x193c32a87069f7f)) (q (w 0x3f0e37289ca9f83 0x108421286e318a5 0x314e74a87148843 0x273a7e2c6350c41) (w 0x1b7c6304fc78dc6 0x3f2e08888ac9f93 0x1f863f687e108cd 0x26423e0c7c110a1)))) (q (q (q (w 0x3f3e08c8fcd8dca 0x3f460c480e10315 0x3f4e0a1814d0f99 0x3ef27eac26d06e5) (w 0x3c9a7dec62b0c5e 0x272a793c6530c9e 0x3c9c7e644218842 0x273c1dd87069e4f)) (q (w 0x3f5e32786550dc6 0x272a7ecc1fb02e1 0x1cdc7e34fdb9fae 0x3f6e4e58fdb1fbb) (w 0x99c136837d1285 0x6240a787cc9fbf 0x114c7e64fe19fa2 0xa8c12886031396))) (q (q (w 0x271c31686530c9e 0x3c9c4e54fe39252 0x250c1a98fde9fcb 0x5ba7efc92904da) (w 0x3f7c7f14fe78f0a 0x10867ed84210626 0x21347efc6e91395 0x271c31684210f46)) (q (w 0xdf2210c9291fb6 0x9b41534fe38522 0x3fae22f8e569fd3 0x1afe1be86bf06fd) (w 0x3f8e65483531fc5 0xb144e78be31f81 0x3fbe0a387cc9fdb 0x273c5f1872d1f81))))) (q (q (q (q (w 0x1cb47eb4fc1858a 0x272c7f8ceb9139e 0x3fd608b818a9fe7 0x3e5c27b883d14b9) (w 0xc4c7de8fd70e72 0x12bc25583471df2 0x3fcc4e98675094a 0x273c2108349138e)) (q (w 0x146437044219396 0x20f61a986530caa 0x1d82210ceb90841 0x1d4c7ae4fbd826e) (w 0xe1422f8baa9ebb 0x18dc4dd4bab8c4e 0x10864e58f270842 0x3fce32786550e09))) (q (q (w 0x14fa7fbc1390a81 0x4543e64ff988be 0x4140d34ffb820a 0x1c2c4e741a78222) (w 0x21827fec64f0caa 0x101c477486180b6 0x19542c7859b0e4e 0x4dc6f84fff8ca2)) (q (w 0x3aa42a24df1842e 0x35043e74ea98b32 0x40c2205001883a 0x400e1178183021e) (w 0xf26329864f0791 0x3c6a7e5cfcb119d 0x2940674f1b8a32 0x274c2e58726a00b)))) (q (q (q (w 0xf341eb83d911de 0x2c1a803c6510caa 0x2c1e428875f04da 0x150a3a3c74700d9) (w 0x1c82804c463027a 0x1072805c6510caa 0x8447e5500d842e 0x391c58587cc9f97)) (q (w 0x5047854b0b9fa2 0x158c7e6500f8206 0x404e3228fe4a023 0x1ba280ac3cd0e41) (w 0x19041a7501790a2 0x108416282c12026 0x20f44c842c19fca 0xf3471344218dca))) (q (q (w 0x406658386e89c4f 0xaae02882ab0521 0xd927e5c2171f95 0x25dc38b501b8232) (w 0x40762cc813707b2 0x1664754860f164d 0x3aa609b83d9203a 0x3f8280ec3c91251)) (q (w 0x38fc3ba87cd00e2 0x3b644c84fe18476 0x233c0438b0aa03f 0x844456888911de) (w 0x7cc10b8219040a 0x29c6538841e9617 0x2ea2810cbb30ea1 0x256a5d4c6510caa)))))) (q (q (q (q (q (w 0x151a811c9cb1fae 0x3f744ad45478b32 0x1c427eec9cb138e 0x408a812c59d0cfa) (w 0x19043664fdd9fba 0x2f6a813c5132047 0x2f6e28e835b02a6 0xb0432786512045)) (q (w 0x13046b15029938e 0xa9c0b98045003e 0xc9403580c70192 0x178c444856d0b3a) (w 0x40a427685130bca 0x1e143d3877314de 0x19243748851109e 0x1ca44e9892912ea))) (q (q (w 0x1cd44d78fdd042e 0x272c4e38eb9139e 0x18a4793401f915a 0x195450889cb003e) (w 0x7e75c89cf138e 0x7c4e386430791 0x1161e3870a803f 0x1c4a1e4c64f0caa)) (q (w 0xf2446744c187a6 0x2fba1e4c8ad0412 0x133c29f456d8ab6 0x193c32a870a97df) (w 0x1f641e4841f073a 0x272c31886e910a2 0x3f1c00f8929064e 0x1ce47eb43c99396)))) (q (q (q (w 0x1ac27c4f279396 0x5cc03487509faf 0x40a628885ea9fbb 0xf244ad8f271f8d) (w 0x33621e4c9af1396 0x1a943884f278f1a 0x1c2c5f187408d4b 0x193c16286551fe6)) (q (w 0x7c2ed870f0d46 0x272c37183c9139e 0x40ae3278eaa97c7 0x273a676c13719d9) (w 0x279420f4eb99d72 0x1f643278655042e 0x18c445686e910a2 0x7c4e583c91252))) (q (q (w 0x40b471e895aa05b 0xf345f189d30ca2 0x274a816c9cb1f8e 0x1d4a5f1cbe31f82) (w 0x2f8a7e0c12b026a 0x40345f1c95b0dc6 0x18c437488510fb2 0x22b449483c9003e)) (q (w 0x2f8a1e4c9cb205a 0x7c49483c9064e 0x12e432e401f9396 0x22b666c85e28793) (w 0x1ba200fd013003d 0x1d9c3d64be39876 0x30ee5108c028ecf 0x40b63749013908e))))) (q (q (q (q (w 0x1cb45d4502f9396 0x376420385d09753 0x12ac32886550e42 0x2e9a818c9d3095e) (w 0x3ffc4e94ba78b16 0x1041bb4fff8b32 0x34dc3855033826e 0x13cc2f28589206b)) (q (w 0x17ba81bc64f0caa 0xf4c3d850398a22 0x3fec0c2503b87ba 0x40f600f856719e2) (w 0x40f281fc14913d1 0x40f600f82270292 0x272c3748f6f108d 0x1f327b7d03d11de))) (q (q (w 0x103c1138c1910c2 0x1b841c089e90a42 0x3dbc4d0855d02a2 0xb1c162865512b6) (w 0xd4c00f870f0ca6 0x273c39c8fec9edf 0x19544f284169fdb 0x4044519503d8c9e)) (q (w 0x3bcc00f80871396 0xc9c19589291112 0x273c3ec875f207a 0x272a808cfed12b6) (w 0x28744775017a02e 0xf6480b875f2022 0x3fb44ad8f6f1286 0x271c39a8ff2943b)))) (q (q (q (w 0x3f3250ec9cf143a 0x7c50e89a11db2 0x40fc00f4a1d9396 0x60403b80bc9edf) (w 0x7c25582c51e16 0x12bc5a681eb034e 0xb14163840d003e 0x7c7e789ca817b)) (q (w 0x272c3718a1c834f 0x103639c8ee683d7 0x26420f5c1eb135d 0x272c3728fd317aa) (w 0xde250ec353003e 0x40ac7e34ee784ce 0x272c0f589d3135e 0x193c3288f8e83d7))) (q (q (w 0x7ac31489af0582 0x271c318901c935f 0x7ac31489cb135e 0x211c5108a8083d7) (w 0x40041e68f6e935f 0x233c5638fc69edf 0x250c7b782111f96 0xc9c58e88ef135e)) (q (w 0x274c37488510fb2 0x3ff24d7c9cb03d6 0x3ae675c86f90776 0x274c2cc89af12b6) (w 0x86444449af83d6 0x7ac27685130bc6 0x193c32890231edf 0x29bc2cc8f8f8582)))))))))) (q (q (q (q (q (w 0x272c0f586e9109e 0x24a44d789d3138e 0x3f3c7ed895a9f9f 0x26be49489af138e) (w 0x3e3a7b7cf6f0d99 0x271c374884f14de 0xd4c75e89bb205e 0x274c2cc89af143a)) (q (w 0x222250ec9cb03d6 0x135c7be90011df6 0xbdc59e81f30446 0x1f0438b8cd7017a) (w 0x3b8c1ec812511de 0x35ac50e89431b6e 0x7c4ba86490822 0x12bc25585db0b9e))) (q (q (w 0x28844fc85990a76 0x1ba44278a6f108e 0x26bc4e581eb13a6 0x256c2148fcc817b) (w 0x272c00f89af017a 0x19443238f6e817b 0x2a8a4d7c2c10c9e 0x32ec2e844d389a6)) (q (w 0x194432a83cd0e4e 0x14ec00f84af0956 0x17460f585db017a 0x273c6bd857d1545) (w 0xc7418a89c70e52 0x10742f08f7d064e 0x14fc1028e65099e 0x25d43248cbb11de)))) (q (q (q (w 0x14ec8188fff003e 0x29bc0f585db0e1e 0x1f6442389f9109e 0x24a44e586e910a2) (w 0x15f605e895b0ba2 0x3f4c37085d71959 0x7c32986551c3e 0x3f1a2bec57d06a6)) (q (w 0x2f44e5857d1752 0x195410890348afb 0x36222e8c1eb0c9e 0x193c32a85d113ca) (w 0x271a2e8c3271396 0x193c32a85d11cd2 0x402c05e45d1817a 0x102c0f281ce8baf))) (q (q (w 0xe9c0f988cf1bb2 0xf3420b841d073a 0x271c3a183270bae 0x1c3c2ed82c7058a) (w 0x1ba442887d9017a 0x256c4e781a70afa 0x3f1a0f2c1eb1396 0x175e4e589290ba2)) (q (w 0xf1c80789eb1fdd 0x8447e588cf1e16 0x34da50ec01f03d6 0x13bc551870b0afe) (w 0x192432a85e30bc2 0x7ac81b89750c9e 0x165c2c88aa29753 0xbc419183cf1752))))) (q (q (q (w 0x25d43248d890832 0x29bc81b88510fb2 0x15f44a186e9109e 0x28744f281eb1396) (w 0x174415d89291112 0x213441f864f0caa 0x21443af896f11de 0x272c2be89430dd2)) (q (w 0x122406b45d183d6 0x1f3412d8095056e 0x403c0438f0b028e 0x86458588cf1112) (w 0x7ac16081f30422 0x405420c4489803e 0x1f6405e86510caa 0x272c4ad86e910a2))) (q (q (w 0x27941ce8ed093cb 0x1d0c0d389290912 0x176c4e385d103ca 0x21443af896f11de) (w 0x15f44a1895b0dd2 0x1b2a0f2c1eb1396 0x193c32887290c8e 0x18f414a44898582)) (q (w 0x1f3412d82b7055a 0x3c2c80785d1828e 0x8644678889010e 0x7ac16082c50422) (w 0x5042e8464f803e 0xb0416280871e16 0x2c1803e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017640905964235219188644524998660),(1,170982581846078),(2,25389877308237277976117252),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,702641815212294172),(15,1925272),(18,130868728892618215167950853),(19,65288930955623952536486021),(22,1044953874766020741),(24,53198824209243672341971077),(27,108312969494662),(34,139105000063133),(35,1612345848115683335),(94,139653748162647),(118,118207836004499),(127,19948309149408545967489028),(128,18858582120),(159,163424406791147737239764647940),(170,968361341193584760),(198,85839452097665674579779604),(209,1491011),(211,1925269),(222,15101239506),(226,3468280650071825137689),(227,62870636581021727692275848),(230,4746633540994833144396132799135892),(237,86441664383096057816621070),(242,1080993116070936663),(245,1925216),(294,77077802650529023699435670),(295,1720497661725778023),(297,252559716987521837668862312452),(298,160531650748420),(303,1044931881915711621),(304,11611119749),(311,89464348038143194538647559),(314,10846928735012546469894),(315,10847144907794660253702),(316,10847144912193109417990),(341,1035925232752582793),(349,7464553207366021465375787568341009),(350,1806001728584532012),(352,72846451421244102850805905),(368,9298023809293376258196),(377,13503521126143398363185),(440,19647332212727234408218646),(457,981889732597473426),(459,28412044404924499362005014),(460,139104999973057),(470,1053948428361777309),(474,1139539361270186141),(478,9408979012006815711391),(484,1639378441399312428),(497,1720444882952609823),(503,1148546560793501868),(518,1139540463197888669),(528,129207046168697),(532,117110941753497),(533,9408979016953410019488),(538,9445602261084499468448),(540,129757943226581),(543,108311694327940),(544,109411205955716),(545,116008275722372),(546,124804368744580),(548,178126521466949),(549,2804215883863232135172),(550,118761551667348),(562,1468220762757849094),(563,1468229558850871302),(574,1035945575865442438),(580,1148557009375551657),(590,15053020595190753755202),(592,112709740839044),(595,113809252466820),(598,120406322233476),(600,8634116662475879710870),(608,1720444884026400827),(609,1044953874564694152),(617,2251609936497483573855380341899308),(618,108211847831768195266109472),(620,139101174423700),(658,981902380739747986),(663,8560307183028324827285),(675,103367843486942513972305945),(694,1013428127618302111),(702,129204898037847),(713,119688342092277903713206338),(719,12986944721041146249247),(722,1540281106178498585),(726,14497259667),(745,1144037465621446814),(747,1058438278388834369),(765,12953542825),(781,10330361346455935025169),(807,596758130042831690553801318433),(813,172884213875445638383925584918761343156265),(814,1639378441399271468),(823,1017926228882333860),(824,1135039063399170220),(831,13503521126143398363182),(832,13503584177088541343790),(833,13503584176538181550119),(844,1144046262788341966),(845,1144046262788341934),(846,1080995317645164718),(847,1144046262788145326),(848,1144045712428351662),(850,14093884491596496093265),(863,8486358058452854882472),(891,1144052860663316666),(930,11806353092076257116189),(931,19948161548430509430849540),(932,1769950938648330244),(933,1787965337157812228),(934,1153027620096827559),(935,1751958533056086060),(936,1823994134176776196),(937,1842008532686258180),(938,9371999937322655334548),(939,240186059803931909357631078412),(940,1544791853705510950),(941,423386197419933718),(942,1769972931565568044),(943,3547447),(944,227052842434582),(945,19948751844240868136501252),(947,1193512179262144556),(948,3350793),(952,3481873),(953,3547409),(954,972865490711093381),(955,12987079838376621506589),(956,2629943),(959,3449113),(961,3514649),(962,3547417),(964,3350811),(965,3416349),(966,1842030525603495980),(967,3547421),(968,3514655),(969,3252517),(972,3252519),(974,3350823),(976,3449129),(977,3481897),(979,3547433),(980,14352044320389790793794),(981,14499618272979467206722),(982,1783483730447679532),(983,12876304794493026664514),(984,1819512527466643500),(985,123709488275604),(987,1148550411835678880),(989,1445725303736819750),(992,207262103035942),(994,3350845),(996,120897230824728158263427102),(997,3350847),(998,129202415255684),(1004,3547457),(1005,3187015),(1006,32039854985043497856811012),(1007,3219781),(1008,262474119257666047147430658054),(1009,3318087),(1010,14942340130748496445506),(1012,12986944727638752878617),(1013,756685010740740136),(1014,14610298737421724516418),(1015,954843394345042004),(1016,864771401797632064),(1017,1134987379439861884),(1021,2793793),(1022,869295344739147911),(1024,2810153),(1025,3449175),(1026,3383607),(1027,8227639708528639524886),(1029,20605184100368234344513846969725632540),(1030,53199193175658590463164552),(1031,1143994578694602878),(1036,29319845686888028388589600),(1037,1080944183911415920),(1039,34156213174255431560069158),(1041,3449191),(1042,3481959),(1046,3285357),(1047,37480722203628425615786028),(1050,963850593599782998),(1054,129207046414519),(1055,3481969),(1056,819735405523927094),(1058,1035908187637710950),(1060,3449209),(1061,1139539361538744494),(1065,684627416702812184),(1066,1008886589873487968),(1068,3121473),(1069,3416405),(1071,38387564232380474274332720),(1072,972869339471618183),(1081,9445881516150992003248),(1086,657604719426961424),(1099,72241878047170970334699728),(1103,548888),(1104,557135889458790364289495687303),(1110,8276094662233603991441755060322336),(1116,12987016787981436035104),(1121,1148557008905445536),(1132,153825244086824920865227695141825403731972),(1137,711649014467035166),(1148,4685909891719199383574),(1149,4685909891719199383577),(1150,62870599741582824055120008),(1151,1153045214162182304),(1152,38884340957047103400135936313234882695),(1153,11806488200064943783967),(1154,8560253137630484283478),(1155,106390158035981836829073433),(1156,1153054010859233440),(1157,75564874335441879613825181),(1158,188026622558295),(1159,127008022667411),(1160,138554573168781),(1161,123709487833223),(1162,140204712665261),(1166,132506252386440),(1178,1153061709118300359),(1179,119860593524856),(1191,1085491219751043205),(1203,887309742174822532),(1205,824242854582845560),(1207,1396163717603188767),(1209,84122639843412),(1211,210560637919254),(1213,9408893443614701092999),(1215,80273342496888),(1217,1153060609606918317),(1219,11007066259),(1239,12987593324605679059009),(1264,2398346975798534316054),(1265,8855473083358559150134),(1267,2892057),(1268,12752183446),(1269,103365435695237),(1270,1720444882952577055),(1271,11342610579),(1272,9408852906269245710496),(1273,7969714099905612644487),(1274,12618009843414641926169),(1275,106114818744473),(1276,3383639),(1277,2547993),(1278,154485544902678),(1279,2287643980713353723924),(1280,1400689309610598431),(1281,3416445),(1282,1071984270166614182),(1283,10330568524683647590420),(1284,1720444884228038718),(1285,14295441555),(1286,9408893420521936748694),(1287,1153061708313116883),(1288,140754468946161),(1289,65892360838755939798630540),(1290,28412966809682178847457300),(1291,3468379716618840883220),(1292,14563614787),(1293,132506251894917),(1295,140754603188460),(1296,3383679),(1297,6936696435076882391180),(1298,7822108621017824526366),(1299,1745049),(1300,572008835561537558),(1301,69824827285535),(1302,123709488226454),(1303,118761551708293),(1304,1067469668241768532),(1305,8302007698110253547656),(1306,1053948428495978655),(1307,7969862721992052097160),(1308,972891882480255112),(1309,119305065365528),(1310,129757942939817),(1311,140204713058461),(1312,119307280253024),(1313,119305065463832),(1314,140204712665276),(1315,8301958157414907936913),(1316,725145517147291678),(1317,6715326459403781218327),(1318,113260906021007),(1319,140754603188412),(1320,17114833089),(1321,684616420914888728),(1322,29319919505397767626555414),(1323,4685968444013859799072),(1324,38387453493361538668937248),(1325,119307280056404),(1326,111225640025578959729721392),(1327,1157494381789249600),(1328,1148518522240098454),(1329,1153060607929000129),(1330,15973802199),(1331,977386682524008512),(1332,3579091739247999762464),(1333,127006882062505),(1334,1044962122311327910),(1335,3514721),(1336,29319919527907518755242016),(1337,1445708813008764960),(1338,824256599484973119),(1339,118761551708365),(1340,1153061709319864508),(1341,140200014766230),(1342,999919528296767638),(1343,977381184965869622),(1344,1720444882952658999),(1345,2810177),(1346,140204712927420),(1347,176475777458214),(1348,84122639433756),(1349,1053948428160475305),(1350,7822288786995836600404),(1351,9445818439364976648352),(1352,999917878961823879),(1353,163281637924902),(1354,911200342696349283335164002352),(1355,314473344153958015459305963568),(1356,84122639728724),(1357,140754468872380),(1358,1400655222401269792),(1359,1143998427991883860),(1360,1080948033208582228),(1361,262470492037476332793191841836),(1362,824256599686299783),(1363,12617752723),(1364,14295728275),(1365,9445818439365111021737),(1366,118210855846020),(1367,103365704229012),(1368,140754468946113),(1369,77078356106882334409957541),(1370,140754468946077),(1371,9445872505100493529262),(1372,1441256888481480736),(1373,12617965716),(1374,1053947328648847525),(1375,1153060609002676412),(1376,119307280253014),(1377,1139548704635600920),(1378,140754603188381),(1379,139100503122068),(1380,1053966022292480135),(1381,855784546259771542),(1382,1148546560659218604),(1383,38387453479834795660148768),(1384,1724914395571945504),(1385,14430150804),(1386,117110606209172),(1387,7822144650911939199040),(1388,21542936680),(1389,972894627769139332),(1390,77077322891037679987900558),(1391,3383655),(1392,12987016787982039621649),(1393,116010759012502),(1394,1139534415481462938),(1395,8302007725051912388767),(1396,8892375602351109079176),(1397,11806488200064943972400),(1398,77077212179048040338997390),(1399,1445725306958438462),(1400,227055460081686),(1401,3579091739247999451158),(1402,4685909891720205828118),(1403,4685968444011913281567),(1404,4685765761687045324832),(1405,1044959371518451845),(1406,118761551708308),(1407,7932820611758193541265),(1408,1441240395807162416),(1409,972865490711134353),(1410,1044959372391325892),(1411,13909417045358889328681),(1412,869298093920936096),(1414,9371954918370892693659),(1415,5152286701149998147341654684778638),(1416,127558517170340),(1417,1017933926403367090),(1418,711652310518341665),(1419,314467903397401868480129982505),(1420,210562785665046),(1421,11806488200064138477599),(1422,11806488217657465503775),(1423,227055460081734),(1424,1153061709319880926),(1425,3137847),(1426,210560637919270),(1427,572008833883758630),(1428,5829855722268025618455),(1429,2150190453584585897409895756611588),(1430,76171182126846889913057476),(1431,76171182140357687318487176),(1432,9408979020804452262079),(1433,139103925936302),(1434,279807093712985176152765308945),(1435,7969952820925654245509),(1436,89464347885020807342129157),(1437,12282265748),(1438,1540300898059345990),(1439,9224371956382669463709),(1440,1139538264241840324),(1441,1139538264241840292),(1442,1139534964633067667),(1443,62871706505693199774892168),(1444,12617924781),(1445,194072325898302),(1446,5152281742740121736583994464714894),(1447,1126024165750956215),(1448,3514711),(1449,210019539738718),(1450,14094136728912508477534),(1451,77077654932443652016119958),(1452,9335106467317849448593),(1453,29319919527907518889558048),(1454,2398355975300804935697),(1455,1544788004811014176),(1456,140204578291884),(1457,725166955677581328),(1458,12987016787982039646225),(1459,1585381974309830688),(1460,9445602263833211363488),(1461,67102393593621030745907350),(1462,10330361346455935041553),(1463,1017933926738911410),(1464,7748194939218750706909761958846508),(1465,1261090910939324436),(1466,1697892797807820832),(1467,12617965732),(1468,8634116660276118233255),(1469,6936818032816711508108),(1470,12617965741),(1471,12953559214),(1472,128655545450653),(1473,3023201),(1474,279807093712985204193264795680),(1475,1148538315596882077),(1476,633901773306150851732080664721),(1477,11946795156),(1478,71333560125763489279221905),(1479,139104999669933),(1480,1265547233580154912),(1481,1265564827779727392),(1482,1139538264241578148),(1483,864776896871931929),(1484,18740379517029239962648584),(1485,3579051193653321211926),(1486,7121289989798958989471),(1487,391851654179504150),(1488,257506036793989633953746812936),(1489,3210048751038095368212),(1490,12986944728738130296861),(1491,12987070831177568067609),(1493,56829324605287432133439569433671221335),(1494,1860087261485326430),(1495,9408965508355296051359),(1496,1148548761561579679),(1497,10330424401798990340103),(1498,1896075923242672166),(1499,75324599894032),(1500,19647258394216945212899348),(1501,19647332181193240051105812),(1502,11437274089914821238809),(1503,4685909894469454970912),(1504,1153061709319880894),(1505,1139538264241610925),(1506,1855518784631472160),(1507,1013431976379195542),(1508,1044959372659425413),(1509,19647258394216945212899336),(1510,9408965508355497320607),(1511,4685981958661636341798),(1512,6936696435076882399379),(1513,118761551200389),(1514,117109935120517),(1515,15101239444),(1516,9371909852130196578344),(1517,959367336615452819),(1518,7859137221553789517971),(1519,8523260544995784310824),(1520,1445708812874547232),(1521,544992735825420310),(1522,118761551200403),(1523,8080520668986331078804),(1524,11806208974137992675345),(1525,11946590341),(1526,8264789916147530276873),(1527,1540282755446349903),(1528,13577871053491706593328),(1529,972895731307806868),(1530,11806479192864883712025),(1531,1720444882482896927),(1532,9445818464106941358256),(1533,972865490711134343),(1534,100616656552069),(1535,140754468348077),(1536,657600871001948200),(1537,1720444884228038750),(1538,1724939137402593318),(1539,963857191877664901),(1540,77077544414117043620905126),(1541,1040455223679320279),(1542,968374535333118072),(1543,9408965501208202059959),(1544,109413689344135),(1545,846777345394131064),(1546,1144046262788087982),(1547,1071984270166646959),(1548,972875386785570949),(1549,1139516820879155369),(1550,37389060829265809130654960225495433358),(1551,1153045214162165920),(1552,1153060609606516845),(1553,1139540462258389141),(1554,77379554463065167451390111),(1555,69520245214845787398537369),(1556,972865490711134341),(1557,12986944727638081798161),(1558,9445786914167584972945),(1559,16845865108),(1560,139103792021677),(1561,1040435979809603759),(1562,4464580488032411901977),(1563,1153054011731607728),(1564,1153054011731746992),(1565,1860056472676524126),(1566,123314344747336099095494722),(1567,75564874335441879278280861),(1568,1148524020133937318),(1569,12617588869),(1570,1044962122311188591),(1571,6936818032816711508116),(1572,138552693194873),(1573,16913170553),(1574,124257968619629),(1575,105014636109975),(1576,1153060609606951100),(1577,115461787683043720836161598),(1578,8302003195060381991048),(1579,8855473099851636269140),(1580,1139548159779283101),(1581,1044962122310688903),(1582,1153060605781082260),(1583,14942159953224739758086),(1584,972894631594852505),(1585,15235252388),(1586,129757942874276),(1587,15235055764),(1588,9445809432165856174240),(1589,118211795779737),(1590,9445881521095975510191),(1591,1067447680156934276),(1592,1153060607123488916),(1593,824256598411124871),(1594,1040432131183132807),(1595,9372026932528314458153),(1596,12617678981),(1597,67102393539577835217404049),(1598,7674638256169192398983),(1599,1153060605445644453),(1600,1153054011597390000),(1601,131403921899695),(1602,9445881522744773197999),(1603,12282355862),(1604,9335183033458645893270),(1605,8560329700476370092167),(1606,111225861386506744800010288),(1607,1148555358832672879),(1608,1080943079768596521),(1609,11946631301),(1610,1148546560122257558),(1611,6936718953624775065733),(1612,572004985794191382),(1613,140200686051478),(1614,8781650092015765151889),(1615,9445881522748195840183),(1616,9408924975959656374449),(1617,8855391997672062066729),(1618,6494006103054195196039),(1619,954848893111279751),(1620,12752183431),(1621,1035893892577042473),(1623,130857454854342),(1624,7969952822021810364549),(1625,869295344537821334),(1626,1697892797807722528),(1627,9408924973759827812524),(1628,4685864843627156733983),(1629,140200014766233),(1630,140754468642973),(1631,1153060608667058340),(1632,77380661348778229326250143),(1633,1914090321752154150),(1634,11437373174605322436639),(1635,8634058124478226407589),(1636,453139858071396603970599354503),(1637,115461677079162465094197310),(1638,12617924741),(1639,3579051193653321211912),(1640,1153061709319749822),(1641,1053948428160475281),(1642,14647012062339038109700),(1643,1720444883154198590),(1644,123314603042287727034376258),(1645,7822126634316956991572),(1646,139104060145843),(1647,1130522268155822230),(1648,10330320812410021150725),(1649,12986944727088862855199),(1650,9408965480865357619357),(1651,1148557009174143198),(1652,11806425149670160670752),(1653,1657386792460812336),(1654,11437445244293988294681),(1655,1139531116677685405),(1656,972878135564640391),(1657,118208171581587),(1658,869296994543140880),(1659,1071983720075550886),(1660,4685909895569302077472),(1661,4685909893919564873760),(1662,1396149973036507155),(1663,118210453495967),(1664,140754468692125),(1665,7084274891259944075280),(1666,12987079838376621940768),(1667,49187399129987718660769329979488239622),(1668,1153045214161797265),(1669,869299739899117598),(1670,983009019136208714960300400665),(1671,10921089541962830520356),(1672,140754468438203),(1673,37480611392548597035008028),(1674,1148557007630377119),(1675,13208337187766832390185),(1676,14093884489946423025695),(1677,15975389310328519335968),(1678,7969930302377627287687),(1679,139104395993276),(1680,1004420928095117432),(1681,1540278906014343187),(1682,981897982156210240),(1683,131957436235919),(1684,1144034165945630846),(1685,7674638256169058181253),(1686,1148557008100139198),(1687,13208440776058102145091),(1688,579421832369791269522193391749),(1689,435807185773826451725500874887),(1690,1153054010859307168),(1692,117112082825237),(1693,869283249304879120),(1694,1396185707164459033),(1695,84626615338612293112111126),(1696,227057674731582),(1697,106389641581193717604556832),(1698,7969961827575153287318),(1699,62870636590033325060661368),(1700,1720444882952527919),(1701,131404995559591),(1702,1153060609002537147),(1703,277330608654923736974124138512),(1704,72539681652918763341316112),(1705,1148557009375576286),(1706,9445881522747390484639),(1707,139104261480615),(1708,1148550411030372535),(1709,9298127387684947132540),(1710,10330559509787811454981),(1711,139101174423716),(1712,9482446177196128600118),(1713,168797668150216573936684183442075429158916),(1714,1157493281471881280),(1715,1153060605445570708),(1716,210015244607582),(1717,1720444882952659003),(1718,69277554925632),(1719,1157494381789184064),(1720,1396149423549374502),(1721,1400679964231917606),(1722,10330568524683177787400),(1723,14094897809208430420000),(1724,25389877308238377689071620),(1726,631425591586592153365460287678),(1727,127008023158934),(1728,9298118361793659191420),(1729,19932323944),(1730,10367538570177045381128),(1731,65893578449967793822720146),(1732,4464580475937112850464),(1733,7932955736241568268447),(1734,972895730300346391),(1735,1720444883154100286),(1736,11806208967541325561887),(1737,140754468872365),(1738,1540282755445891091),(1739,140204713058492),(1740,8634058129426028748932),(1741,76471568700152851159310493),(1742,14905446628855839596585),(1743,139102516445341),(1744,8892375605650314944687),(1745,981902380337037398),(1746,1148548762098712766),(1747,1589840493758914615),(1748,207262103035926),(1749,972895731106373767),(1750,1724914395572043808),(1751,519972560299795235629690440237428496515116),(1752,19647332235236435579551764),(1753,1589840494832894014),(1754,9335115479463631356061),(1755,1860056469454905366),(1756,117110941868189),(1757,210022760964190),(1758,999917878961037335),(1759,14161313940),(1760,132505782591608),(1761,77380587593324935003996280),(1762,117111344242822),(1763,9372080983420290474079),(1764,77380587633869977913082030),(1765,117112082849926),(1766,2941239),(1767,122408425186410819356295234),(1768,1265545583842869270),(1769,8228216247351033626654),(1770,12987070831177568362525),(1771,1085496166010273969),(1773,117107988676636),(1774,1080983771162443888),(1775,8276094662233603991440655548694560),(1776,2398355985748178763798),(1777,999919528229519510),(1778,14430150789),(1779,1040453574210543766),(1780,8560262142083242008711),(1781,70126220951332925597876358),(1782,8892375597402098376839),(1783,594281344819634416248090132616),(1784,38386973832963681350451225),(1785,972894631594852499),(1786,77380661420845722727334094),(1787,38387564200831634563792928),(1788,999917878961954951),(1789,118211661054084),(1790,38387564200849228897681440),(1791,1153061709319905485),(1792,72845455265533977341075596),(1793,1040432131183337631),(1794,4503234731298638596562915014361230),(1795,8227819874506785914912),(1796,7895918079571503816727),(1797,11474343210751126437896),(1798,1396151622303997974),(1799,1396151622303997977),(1800,1396172513696210991),(1801,1396172513024851975),(1802,1612345848116158543),(1803,7674638256168252850309),(1804,11806208974138261053457),(1805,855784546461147305),(1806,1148538315999994054),(1807,100616656593029),(1808,3088737),(1809,515044718053547161499015979150),(1810,106390158035979087915786269),(1811,100616454529047),(1812,9445746397715736682656),(1813,9445746394416597434527),(1814,557139212270719285252192338054),(1815,1035950524204638342),(1816,118757994471557),(1817,1139534413736181908),(1818,139105000104161),(1819,9408924973760431792305),(1820,8191327264458147291289),(1821,1153060609606516909),(1822,1148557009173881022),(1823,972895727750684819),(1824,111225344855152483302244369),(1825,950343643813716100),(1826,7969714103204348756103),(1827,972864940955279495),(1828,14093884491596093440062),(1829,279807698175895011507852148768),(1830,8855513613009849483408),(1831,1396163716931960851),(1832,1540282755446136863),(1833,972865490711117959),(1834,127556503502996),(1835,1044943978355556433),(1836,1044943974328574021),(1837,120410819035284),(1838,1153061709118160991),(1839,132506722255021),(1840,9297861653862831333392),(1841,1139527816330911892),(1842,12986944724889504325663),(1843,129757943226532),(1845,52896666541324006669254792),(1846,6752265023136403062824),(1847,14295646341),(1848,972895731307823254),(1849,14497259668),(1850,959359089606967336),(1851,140204712665245),(1852,57430728741758966143418408),(1853,17114833137),(1854,11946664069),(1855,12953469101),(1856,70729281746455554384191633),(1857,8633945526240131080369),(1858,1035925232349929606),(1859,69520245214845237038596230),(1860,544992733207773206),(1861,12282339485),(1862,4612122917624860639254),(1863,9445818456959444779168),(1864,9408965504507206680751),(1865,1540278906014588953),(1866,1144031963700273247),(1867,137454457340082),(1868,127558852575396),(1869,108314513014918),(1870,1148541614736162970),(1871,10330613566177009647636),(1872,11806208971389683367967),(1873,8560329700476370673860),(1874,26297272838392927807053849),(1875,12544222866020157857817),(1876,38387195238940657437827097),(1877,140204713017569),(1878,9445881516150320775343),(1879,12987016787982039638033),(1880,3579082729296207519766),(1881,3579082729297818148893),(1882,981901280825409620),(1883,123709354033305),(1884,1925313),(1885,118761551274117),(1886,1040432131183288470),(1887,117109935079577),(1888,14295908500),(1889,9371954918370355814558),(1890,1396185707835744278),(1891,1135039063399170237),(1892,103366039601285),(1893,1540300897387798553),(1894,1071984270166999247),(1895,1148545463832297679),(1896,12617851028),(1897,111225344864159681416273961),(1898,139104999809212),(1899,127557644222597),(1900,14430150809),(1901,539803820480350808250998997125),(1902,1013431976446255264),(1903,9445881516150522241214),(1904,1860043827621445670),(1905,1540300897387995167),(1906,1540284404713676831),(1907,1396207697866973206),(1908,103366039675013),(1909,1720444884026400823),(1910,9445881516149314142367),(1911,1697904892972556313),(1912,138552827387990),(1913,170434436251703),(1914,711654512695975969),(1915,140754468872349),(1916,981897982155816976),(1918,26296571794549288422514692),(1919,129757943079076),(1920,972895731106570390),(1921,3210048738393241862164),(1922,314466089898014497342797111321),(1923,7969709596305985274001),(1924,77077212143019243320033422),(1926,11843246591219194896409),(1927,12986944728738600329247),(1928,11806208975237504303121),(1929,14093884491596093202487),(1930,999917878962176135),(1931,11806353092075787255839),(1932,2547999),(1933,123709488275652),(1934,9445818463007429746864),(1935,8191322758108935348359),(1936,1139543212446990500),(1937,1044962120431878255),(1938,1153045214161264721),(1939,2292174757820739162940200808988716),(1940,140754468872385),(1941,14093884491596093464663),(1942,118211795894468),(1943,972870438983245974),(1944,1761493),(1945,12282306708),(1946,14430150861),(1947,9408663734191356371094),(1948,27649843304),(1949,140754468626620),(1950,139104396099809),(1951,12282282134),(1952,61147003104704681136571173945312116802),(1953,8523395679932774531204),(1954,75564874335441879278280851),(1955,1720444884026613847),(1956,12617998500),(1957,12617998505),(1958,72241878047170970334658756),(1959,1139516271525101596),(1960,68010268423848631332905102),(1961,886453928013460628651850924038),(1962,981897982155882520),(1963,1053966022494265479),(1964,1396163717401862169),(1965,1860034479021023257),(1966,30830486412040401280090116),(1967,9445872513899673673902),(1968,959359640101134484),(1969,720660063086346385),(1970,9408852905718818726041),(1971,1468229559052197894),(1972,1540300898059345942),(1973,423386197889835039),(1974,8634089656273022886021),(1976,9408979012007553851551),(1977,140754468946093),(1978,6493907013966452818001),(1979,4464580457792821968916),(1980,869295345343258793),(1981,124808865546388),(1982,1585320401457225760),(1983,130857387352233),(1984,139101174423721),(1985,76473819410093227157823638),(1986,1044928033423794309),(1987,3468379729263694389268),(1988,8560149533948669903012),(1989,572004985794191385),(1990,529893651406141811864989008023),(1992,28412966877248818111553561),(1993,1044962119425343663),(1994,3006791),(1995,1008926177124515936),(1996,262470492037476332790507159556),(1997,1000352269719158943043713048608),(1998,116558434082840),(1999,77077323039688356548247576),(2000,999917878961954963),(2001,1067448230181314708),(2002,589330189420618157237992784041),(2003,116010960257179),(2004,968389931113570457),(2005,3468379716619243560980),(2006,3468379734761185419284),(2007,119687567288493311217205314),(2008,77078245444454833737621676),(2009,77379443791602976377839742),(2010,106390084249006641368277023),(2011,14295441541),(2012,972894631460651141),(2013,117112082825349),(2014,1860034478551121945),(2015,4138077076589425978151056727736452),(2016,15089828501747556081668),(2017,1925205),(2018,1085498367583994022),(2019,16913358969),(2020,972894630655189145),(2021,1058427832558428193),(2024,972865490711109768),(2026,1396172513494884393),(2027,831924723608170158328480210953),(2028,10330316306611169271816),(2030,8215069155849715135436939159814150),(2031,25234858088),(2032,8670942610373454536849),(2033,1035932380182200488),(2034,1925352),(2035,1950072384023330824),(2036,89464348038150891925479432),(2037,1044942874816946247),(2040,140203504705657),(2042,7969952794534355206277),(2043,1540282755446136851),(2044,188029843783767),(2045,129202885140614),(2048,4685896368825487982624),(2049,534850246823776878918754173062),(2050,4219246329085289787507094672441476),(2051,1058464114294644791),(2052,1540287703248461831),(2054,11806353092076257017881),(2057,1697926886091186270),(2060,38387859353261304466300969),(2061,117110606282905),(2063,129207045922900),(2064,8215069155850231684807248299835396),(2066,1720444883556900943),(2067,1085498367919128721),(2068,1013431976445870225),(2070,4686017992406525075550),(2073,11437373169105750794247),(2076,1153045214564450449),(2077,14905541226988472623148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612788,get4 s2612788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a8a2c3c5871855 0x10641788321079e 0x1f644ba86491b12 0x15f44a186e910a2) (w 0xf5420e43219396 0xe841d2878d0632 0x16442c3849d0642 0xb0444489af0b2e)) (q (w 0x12244e781a70c9e 0x25bc47781e50bae 0x213c3ec875f14de 0x19244ad86e910a2) (w 0x2f44e581eb12ea 0x272c7f8857d1286 0x13bc61e40bd817a 0xbd417d8612834f))) (q (q (w 0x1f467987cc83cb 0x23bc467888900a2 0x84410c8fcb0302 0x7ac00f81f3040a) (w 0xc665ba86e88583 0x2682190cac7139d 0x10864e580bd0842 0x23bc444814b15fd)) (q (w 0x7cc10282191f96 0x401c0f5801f0632 0x10844a180bd1342 0x2642210c95b1396) (w 0x12262f088cf0b0a 0x3b2210ceb90841 0x89411887cd034a 0x61c0c280790106)))) (q (q (q (w 0x7c2af84af058e 0x233c1078ba4834b 0x69408c81111322 0x7ac2af8fe11112) (w 0x1ba44278a6f003e 0x69605e89a11396 0x233c2c181110641 0xe041608ba50bc2)) (q (w 0x54441e83531322 0x1222160c1eb003e 0x7c08c81111f96 0x33dc4dd432183d6) (w 0x194c328826704da 0xc542c18d128913 0x10745d285e1059a 0x15f649481eb0c92))) (q (q (w 0x7cc10c8aff1111 0x407a2c3c1eb003e 0x12246b885870afa 0x1d7c3ec8929003e) (w 0xb044a1900710a2 0x26844278a6f0642 0x401c7798421017a 0x1d7c53782c11286)) (q (w 0x2f44d08851109e 0x3b42160c9cb0dd2 0xe744278a6f0642 0x256c7ef82c10842) (w 0x31e43e641a5834a 0x6940a781451ff6 0xe7405e89a1003e 0x13b424841a58842))))) (q (q (q (q (w 0xc8616b86b88583 0x1c9a210c2191e21 0x6942c786510caa 0x14642ac854c8913) (w 0x268400f8fc31322 0x15f60d2858f017a 0x102c2d0848913a5 0x7ac16382c511de)) (q (w 0x1cb47e342c5834a 0x5143e6858f1f66 0x12bc25284ab029e 0x69447785a113a6) (w 0x5440a582c503d6 0x2f44d0801f0afa 0x18a47f2401f9396 0x4d40b7401f803e))) (q (q (w 0xe8c81d40bd80ca 0x6962df8f7082df 0x33420d7c1af082d 0x118c2a141eb8e56) (w 0xa42162cfc10ea6 0x101c0f78057060e 0x2ad2163c2211e6e 0x16fc163440b8e6a)) (q (w 0x14fc26b8710858f 0x12961dd8f4e8913 0x13646af80330245 0x12be3758c588957) (w 0x3bda2bec06b0551 0xd4c79b45878e6a 0x252447a89df0ba3 0x10dc39c88e88baf)))) (q (q (q (w 0x23d2324c3bb173a 0x112a327c9491966 0x6540f34651803a 0x1c4c30783788ca7) (w 0x1c9472684328cab 0x1cb451f89151712 0x7c10f83fb0772 0x144400580a28d97)) (q (w 0xba433586ed09fa 0xf0438485ef03aa 0x7c11c8739081a 0x18ec287848e8f9b) (w 0x222603c87f2907b 0x2b1a467c65f1901 0x2ce422548ef8222 0x3c1a225c65104da))) (q (q (w 0x1ce421b49298ace 0xc9c67549438776 0x277c64d894892b7 0x264600f8c8892eb) (w 0x10c24d0c28d0c45 0xfc416449af96a6 0x26ee00f837f07d6 0x271e00c80210551)) (q (w 0x123a4e5c23f1285 0x10c24e7c50f0c82 0xf8438a49d387e6 0x2796336860287c3) (w 0x226a50ec0a900c1 0xe1c38a4ac789b2 0x18d43428cae9617 0x22f41e089329673)))))) (q (q (q (q (q (w 0x2b3600f8acc96eb 0xc5e18f83170f59 0xc7e32f86410c09 0x2e261e883db0f59) (w 0x105217cc2f9014d 0x29444da41ad835a 0x159c7474ba9936e 0x1cd439b89549857)) (q (w 0x127425e86b8987b 0xfd469644bd99b2 0x320639c89b698b3 0x3226396872b12a9) (w 0x32066448c8112c5 0x1cb44998bcd11bd 0x355446f4c898dd6 0x1a147e24cad9266))) (q (q (w 0xfd43914cb38bea 0x34b6136861699ef 0x26d449e8d5f12a9 0x35ee0a687f29a6f) (w 0x339a6ecc6d50bf9 0x18d42fe4e4d8d26 0x8c00e82a49cd3 0x1ae2011ce4f0ea6)) (q (w 0x17d47344e8f864e 0xfbe00f83ee9cd3 0x2402164c01f0591 0x7c51a4901803e) (w 0x2ace00f8ab2946b 0xed2258c01f0961 0x7c5c043b5803e 0x2cb600f8b2c9703)))) (q (q (q (w 0x230a1d6c01f0759 0x7c55e48c3803e 0x30b600f8c2c957b 0x2cca425c01f1095) (w 0x7c6604b33803e 0x1d5600f87549983 0x325264fc01f193d 0x7c5064c95803e)) (q (w 0x2e00f800a941b 0x334a55bc01f156d 0x7c0074cd3803e 0x4600f8010801f) (w 0x32824bdc01f12f5 0x7c6e44ca1803e 0x34c600f8d309b93 0x375a65bc01f196d))) (q (q (w 0x7c3db4dd7803e 0x2cc600f8b308f6f 0x10aa71bc01f1c6d 0x7c6cc442b803e) (w 0x2b2600f8ac89b33 0x2d62740c01f1d01 0x7c7414b59803e 0x3ae600f8f5e9d07)) (q (w 0x3d5a545c01f1515 0x7c6da4ef3803e 0x3bde00f8f6c9b6b 0x331a0e6c01f0399) (w 0x7c7d84cc7803e 0x3c2e00f8fa49df7 0x2d5a5bcc01f16f1 0x7c7c14b57803e))))) (q (q (q (q (w 0x341e1688d06803f 0x3d3e15182d304a9 0x235a7abc1590705 0x3d7e45e88b71976) (w 0x3bea7b6c3d50f61 0x2ea44aa4f6f9906 0x3dc600887f29753 0x141c27e8ef30016)) (q (w 0x141c27e8d289f07 0x4400788449f1f 0x87c4374fa58016 0x150a681cd030452) (w 0x190c72a4fb188be 0x9ec5bf4fb384ba 0x3f1632182ae9f87 0x190c12c86630c09))) (q (q (w 0x28d4545842c9f8f 0x2acc1aa8a8a9f97 0x2ace1dd836b06ca 0x1faa598cb311555) (w 0x2cc27e6c00b0022 0x2a2a598c3bb0e5a 0x2a2a7e7c9430bf6 0x3f4e21b843107d6)) (q (w 0xebc4258a8b0869 0x102475644359fa6 0xb227edcb331fa7 0x19b453c4fdf8812) (w 0xdf40ee8f8c9fc3 0x2d5c16483590736 0x3d4e0238f5296af 0x39527c6c0950071)))) (q (q (q (w 0x3a627f2c25d0c8a 0x3c7b84e998c72 0x84c4374f718016 0x190c32f86049fdb) (w 0x3b461e38ed09fdf 0x1c927f8c27d0565 0x1bac7b74ff38812 0x3a462048e909edf)) (q (w 0x3fee10d822310dd 0x3fec45b822f10e1 0x1ca47ed8d969ff7 0x3ff612e8b769fb7) (w 0xd2e1a586470569 0x386a74cc25d1d31 0x2e045574fff959a 0x332803c405159a))) (q (q (w 0xcfc164500b815e 0x191c158900f8666 0x25c0ca82c8a023 0x40561da81d5039e) (w 0xb2280bc5672051 0x2d5a80ec40307fa 0xfd4217832f0676 0x178c03182c096af)) (q (w 0x24d423e42c182e6 0x407e12b8b76926b 0x4a811c0b500c1 0x40ae0058011001e) (w 0x37fc7ed85c50b9a 0x8645b2502f8e52 0x40d63358d24a063 0x124a0e6c1930399))))))) (q (q (q (q (q (q (w 0x46c4295037898a 0x17fa81ec8930212 0xd4c552503f8dba 0x143c32386d0954b) (w 0x35ee6bd8948a083 0xb227e6c00f1f99 0xd4c75e43eb87d6 0xed462382c89d7b)) (q (w 0x227456388b2988f 0x3f04267849c958f 0x3ec2f18d051efa 0x59e21e859902ce) (w 0x3f2e0e781951f95 0x410e49e84d91369 0xe0c0ac81530fe1 0x2aec599827b0806))) (q (q (w 0xa047ab504597fa 0x235426c88bc9eaf 0x38c1cd82c8a08f 0x3d5c1c187f104f6) (w 0x333412b901d003e 0x7e822835316ee 0xf14599901d1595 0x2a2c15b401f803e)) (q (w 0x412612e85fb0c8a 0xfaa0e6c1410399 0x159c67843eb87e2 0x27ce2b389f2a097) (w 0x41360a9815910a9 0x413e07980fb0ea5 0x3d5c565815310a5 0x2aec5c58b33203a)))) (q (q (q (w 0x22541a988b317fa 0x1f7621d87dc97fb 0x4072828c67b0e25 0x414e5998b7704ae) (w 0x29ae5358c151efd 0x140e39a85030bdd 0x415680e8b6b0591 0x26e282bc67b0d65)) (q (w 0x193413382830c26 0x52411381848c9b 0x386e80e8e1aa0b3 0x416e0ac815312fd) (w 0x417646980f91161 0x417e30289110071 0x14fa5c1cb830d6d 0x2d44537854102ce))) (q (q (w 0x41864b58c9482cf 0xd4c5c589bb0ea9 0x3de67bc8b7ea0c7 0x48a832c2571599) (w 0x419e0708007029a 0x7b27bcc3531ef1 0x21a460150699a4e 0x3841c1506b96a2)) (q (w 0xabc15982ff1802 0x3ccc14b86451f0a 0x3ff4599827b04ba 0x3de47fe4f8593b6) (w 0x1b9c3728f849ef3 0x96612c8b94a0db 0x25fa1a5c08b0695 0x3f2a837c141028e))))) (q (q (q (q (w 0x1882557c3b9155e 0x2d846724fcb8d12 0xccc15b4ce58592 0x1d6474950718c8e) (w 0x166c1028af28eb3 0x38c483750738276 0x41de75988f2a0eb 0x41e639a85150be5)) (q (w 0x370e37685bd1b85 0x34d283dc5bd126d 0xf1c20587351b86 0x140a205c22113b6) (w 0x67471645038b7a 0x34d62e28936833b 0x370e2c28ab511a5 0x25fa716c32b1119))) (q (q (w 0x1cc699507d80a2 0x41fe33682c89a67 0x3262840cb950591 0x318c8404c998276) (w 0xadc17e8b331e96 0x23432290818566 0xf646d8508384ba 0x257c469905d0412)) (q (w 0x22c41ce83bb078e 0xb246008ff0a10b 0x2e541ab8035087e 0xdac63183630c02) (w 0x191412e82971e96 0x163c6ab87249e97 0x2ee418982af079a 0x8246d8872b1f22)))) (q (q (q (w 0x257c469905d13ba 0xe741dd83c7210a 0x1b9c4ed86451e96 0x251c458813704ba) (w 0x2d9c2474db18dca 0x1e14223845f103a 0x3a7c2c28b9b1d4a 0x257c5cb88d320ba)) (q (w 0x19147a583bb078e 0x4dc6d889b30ad2 0x251c29390831162 0x1b9437389db0a76) (w 0x5044204db1a0da 0x4445c0836a9d4b 0x3fc612e90809f23 0x2022836c3030c49))) (q (q (w 0x2e445034fe79fce 0xd5412b82c8a103 0x34ca843c36506d6 0x118452a4d33867a) (w 0x3a4a52ac59709de 0x7fc579508988be 0x19dc1388612a117 0x423637389b484e3)) (q (w 0x27be7f289ef087d 0x5c27f2c59b2115 0xc6c20e4b919722 0x27fe10489fea117) (w 0x1734847c6970e4d 0x424636f8b87126e 0x2cca844c9f92111 0x4144bf5093990e)))))) (q (q (q (q (q (w 0x339e3488ce6a12b 0x425e330844f0c09 0x415a69ac5cd1a69 0x3f0424e50578636) (w 0x13b418986b8a133 0x7bc6938726a137 0x427e0c9897ea13b 0x3c3a752c1471d49)) (q (w 0x304422050a18b36 0x428e17e82949823 0x42960a981590fe5 0x3daa853c59b1f59) (w 0x1ada7b5c59b07ae 0x1792854c4ed0626 0x2daa855c21509ee 0x1d2c5c44b6b8802))) (q (q (w 0x42be2018384a15b 0x251c858ca2b11e5 0x42d628486d2a167 0x42de2df822d0bd9) (w 0x124a85cc1fd02d9 0x3eba85dc06308be 0x3e627a9cf530f32 0x3c8a85ec46308c2)) (q (w 0xcac20e4f2388be 0x86453990bf8432 0x16644d950c189ee 0x1be44af8a5f0e72) (w 0x43163a8903aa187 0x18c22f84ed092d 0x204c0b98b3d0bc6 0x1fe442d878513f2)))) (q (q (q (w 0x14ec2ed85690ffe 0x17b23ffc52702ca 0x118c5cf50c79486 0x290c60f50c984e6) (w 0x16cc49b50cb9366 0xcac7204e2b9c56 0x3db61e78f6ca19b 0x433e34984091781)) (q (w 0x26cc4588227218d 0x431c8658e2aa18f 0x26cc45882271486 0x431e2d58fac9c57) (w 0x163c2cc8d5513b9 0x2d5a865c59b11e6 0x203a21ac4350dd6 0x2e0c8184b57828e))) (q (q (w 0x3b125c1c4f70656 0x118c7814ec58ebe 0x4c485c4f03826a 0x22e467190bca173) (w 0x2c6468c50d18a7e 0x10c258cc5990276 0x4f48644d19946a 0x435617f8ab6a1a7)) (q (w 0x2e7a86bc3130551 0x188430f826708be 0x139c2748b4c973f 0x24541f74b4d8d2a) (w 0x1c842738cd0a1b3 0x2ffc51a50db8dd6 0x2db24a1c9430862 0x7fc50b4b6d842a))))) (q (q (q (q (w 0x85430d50dd8262 0x8545b289e721bf 0x4dc136875aa1c3 0x3f9e7f38540a1c7) (w 0x285a872c26307d5 0x439e09885ab03ea 0xdaa874c59b21b9 0x19ac38250eb8bf2)) (q (w 0x43be2808492a1db 0x10245998fe11981 0x13bc6b14cc199a2 0x22e4682806521e3) (w 0x3ec0b88af30bc6 0x27e440888090f0a 0x3462682c5990a82 0x1a1c3124d19845a))) (q (q (w 0x23f604588fca1e7 0x1c1c21786671469 0x43d634386d08e0f 0x38f4349884b1489) (w 0x180271ec91507de 0x2f0c1f54c97992e 0x8c40888c5c9787 0x2ffc51a9076a1ef)) (q (w 0x41de1dd8431086e 0x41dc759822511e5 0x26ea83bd0f711a6 0x251c1a98c9312d6) (w 0x1614386866d20ee 0x22c41dd90f711a6 0x2f0c21b50f98dca 0x31a460b4bc38862)))) (q (q (q (w 0x2f0c1df884b07d6 0x28ac4a343bf8bea 0x38ac31b88f3077e 0x26cc11f8e3d13ba) (w 0x34648594bc39162 0x272c2188bff1d06 0x43e44d9823f0776 0x26fc4588e3d13ba)) (q (w 0x43c64b49cb8dca 0x1e40c04c6988ae 0x9844bf906f192f 0x408a68cc111154e) (w 0x41bc23980790516 0x31a41aa897f0592 0xeec4fb8aa71a32 0x189268cc6370bea))) (q (q (w 0x98c339835105fa 0x195c41f85ff0d6e 0x2efc5c2881708be 0x30427b820f0bbe) (w 0x4012060c3130bea 0x7bc2e784dd093e 0x38c837897f0152 0xe6c0cf8ccd06ca)) (q (w 0x2241a086ef06aa 0x234c060888d19ea 0x2754396853b1a32 0xeec39c89b30e6e) (w 0x2bca060c4250c6e 0x251c67a813b0406 0x3a0e4fb88ef06aa 0x251c802c12513d1)))))))) (q (q (q (q (q (q (q (w 0x234c811ceb31d62 0x109406088f31d06 0x2812060c7391366 0x20244fb875f1dce) (w 0x3acc2a0867311a6 0x251c479813b1632 0x10961e683eb146a 0x3061dd80c10859)) (q (w 0x49409d89e9128d 0x7cc1128af311e6 0x1ce44d984250182 0x17d431b8c310dca) (w 0x281614586228183 0x25fc1648ee788e6 0x8c45538c6906aa 0x3042c288d313ee))) (q (q (w 0xeec2fa86371862 0x297c4df88b11b62 0x1ce44d990c30df2 0x408a060c6e51396) (w 0x109c46988f30b0a 0x2f0a4e5c231044a 0x27724fbc9b30e72 0x5d41df4bc39c7a)) (q (w 0x251c21284d913d2 0x16642fa90771862 0x18a487b88d30b0a 0xefe5e188b113ee) (w 0x26cc68c8e8311e5 0x1e44bf49f78e72 0xd940c0826506ae 0x9943004c6986d6)))) (q (q (q (w 0x1a9c3884d1988ae 0x3a0e00e85288d4f 0x31163148c450e21 0x29bc2948e590bbd) (w 0x3114431886910b6 0x4144bf847300f2 0x23cc8378c6901de 0x17d468c89b31d66)) (q (w 0x27a2431c629137e 0x234c431894712d6 0xeec212842d13ee 0x346461887391366) (w 0x109631489bf0bea 0x11cc431c05b0c45 0x4445538c6912fe 0xeec212858511a6))) (q (q (w 0x17d468c87391366 0x26cc4e58629137e 0xefc39c8a5f2186 0x22c44df80c10df2) (w 0x3c7466340c18dca 0x17f43768dd7089e 0x35346eb43bf8bfe 0x22ec31888d0884b)) (q (w 0x353436a83be9397 0x27621dfc65f18a2 0x22ba4fbc9310c62 0x1362622c8990c62) (w 0x2de41574cc781de 0x17ec12e82591516 0x18c44de42598bea 0x19041df4b79924a))))) (q (q (q (q (w 0x3ace4358c029cb3 0x43dc469858520ed 0x408e71590b09e3b 0xd4278ec8b11e3a) (w 0x10c41c1823b0e9a 0x25ac13183eb085e 0x41de26c8d5f022a 0x251c78e8a4513b9)) (q (w 0x22c46d88e5920ee 0x18b41df89d49e3b 0x420c49643bf8c52 0x117c72b86b6a0ef) (w 0x2c2459e83130556 0xfcc1c1906b085a 0x20ec33a86070292 0x13cc2254b099876))) (q (q (w 0x1fe440885290bbe 0x234c2c28c3b0f3e 0x4e463480ef0222 0x2cf42a08463024a) (w 0x2c64479822520d6 0x112e6d8892d0cea 0x2c244c885f90e15 0x7cc0fc88f304c6)) (q (w 0x161429485e1088e 0x234c3fc881112d6 0x23bc61d80ef022a 0x112c4a384d91abe) (w 0x1cdc4ea88b1113e 0x41da225c7391366 0x430c4ea844b0c5a 0x22c478e873714be)))) (q (q (q (w 0x30637280c10df2 0x302225ce2b11e5 0x43a447940c18776 0x8e611c821f1366) (w 0x29222efc5991451 0x7cc7c385990b56 0xc0c23586248ff3 0x19ac55b893716d2)) (q (w 0x103631b8d01081a 0x42c2584cb6920d9 0x136462e8947043e 0x12c258cc0ef20ba) (w 0x13642558b6981c2 0x10c411c87f9128e 0x8e606081650a4e 0x10dc4d9840d11a5))) (q (q (w 0x23cc3fc90e921ce 0x8e41f58a35128e 0x30431b85f51862 0x26fc06081651632) (w 0xdf211cc9bf1786 0xa0c60d840d87d6 0x3d2c49644ab86a6 0x8e61dd82388ff3)) (q (w 0x26449b85011a8d 0x73c0ea81970326 0x854740888c9787 0x28a468288f3079a) (w 0x251c1aa81371456 0x1be407784d906ca 0x177a634c97d1392 0xf344a385df826e)))))) (q (q (q (q (q (w 0x8a467a8e81173a 0x66c0914b9d911a 0xe6c6668365032a 0x2e7437783ed06aa) (w 0x149c86e90e111e6 0x2e76634819b82ca 0x26cc39b89d52186 0x8e452f80c10e72)) (q (w 0x18fc12c42398df2 0x8e2634c92d04b3 0x8e64df8c690776 0x417253cc66b14f1) (w 0xdda3e6c0ef0f9a 0x275433a8c699ae6 0x30409b826d1cb2 0x3eac5244cf5877e))) (q (q (w 0xfac0cd843103e6 0x357c72c826313aa 0x66e06081651632 0x16ac4798a4913a5) (w 0x33d44a3819b2196 0x274e87189468337 0xd4c1fa8c851fc5 0x181c14b89d31633)) (q (w 0x166c36588f293a7 0x163c82e87cd1366 0x1c943398c688d97 0x4dc2cd88f307f6) (w 0x1e0c50347cd8b1e 0xde447987bf03ea 0x19cc39283cd07f6 0x26cc25788d318d2)))) (q (q (q (w 0x274c2c786cb0f9a 0x9b409b83bf02ca 0x181c14b8b19128e 0x66e060819b13ba) (w 0x1fe21dfcc1b07d5 0x2e743fc419b8336 0x430c37c8a5f0182 0x1ce44d9873713aa)) (q (w 0x233a060c2390336 0xeec060419b8a1e 0x30c41f58e788183 0x17d426c83531a32) (w 0x8e63148b79122e 0x8e2060c6e50181 0x43ca11cc92b0c56 0x113c5a044af88d6))) (q (q (w 0x1f3627f90f48d97 0x1fe648c90831139 0x30606086e512bd 0x24da333c6670591) (w 0x73c0ea8197013e 0x233e3438ecc813f 0x2322485c90b0591 0x1bb438549d38412)) (q (w 0x2d0617e86cc9633 0x3f7a5cec2671e45 0x18d47334c1b8802 0x35ce28080ce99eb) (w 0x217e386865710bd 0x207a5e0c69d1781 0x16f42f4481f84ce 0x13c42f14e5789fa))))) (q (q (q (q (w 0x399e377907e89e3 0x1c2c336901d1215 0x3c763f2903a9217 0xc9c20e8d5d2189) (w 0x3f9a791c7850fb2 0xa827efc13500ca 0x2c8c72448019002 0x207c1c24b239faa)) (q (w 0x392625c882e903f 0x69a7c3c2171f0d 0x35742f085e31f82 0x1f5c3bf8a6f02da) (w 0x1940b841a78fa6 0xaa431682789fcf 0x1e6c81d82d10542 0x107420f875107ba))) (q (q (w 0x1f5c3d2813502d2 0x37c407980fb1a0a 0xc9c37c821702ce 0x1842682c5990182) (w 0x4ac29e8f23104e 0x8dc06a50778c5a 0x1c24733870ca0ff 0x436c5e04e67876a)) (q (w 0x2cae0958b2a9783 0x42ba724ce491da5 0x3bdc70b50b18512 0x430e7ad877aa167) (w 0x305a862c7a7138d 0x26426550cb8d26 0x4376335844f0a16 0x8045218d091119)))) (q (q (q (w 0x290e4d981f303fa 0x13dc10c8a73083d 0x4374385888d073a 0x1bac2c78d350cd6) (w 0x27e453790d094e7 0x43462cd879f0f4a 0x20c22b8afb0305 0x100c32b881e95f7)) (q (w 0x1b5436e890b0e16 0x6a62b981a8903f 0x3ae07585750a49 0xe6a292c83f1d1d) (w 0x3ae1ac8b4f01d6 0x302a155c2fd0555 0x17046f145758ab6 0x302e1a98bd4969f))) (q (q (w 0x3a92649c3531925 0x190484b4de38292 0x12be31d84ae9d4b 0x405a4adc63112b5) (w 0x1cd40cd5017847a 0x233e31d88ce8337 0x3fa284bc62b1919 0x227c3a34fe98c5e)) (q (w 0x4fe44f813e8e8f 0x3d7207fc89f01fd 0x10f43284f5d887a 0x33965c08ce48ca3) (w 0x1f820cec00d0339 0x136482247e1887a 0x3dbe15f8f6ea08b 0x42f25a6c6911699))))))) (q (q (q (q (q (q (w 0x1ccc85b50bd887a 0x2d5636c8b54a16f 0x2fba21ac72d0869 0x1b6484844d189a2) (w 0x2f0e10e8bc2a123 0x12f25b8cd6916e1 0xf1c553443b8876 0x47c731836a897b)) (q (w 0x10c3284e63878e 0x34ce10e8d328ca3 0x2aba081c1030399 0x4c47f241cd843e) (w 0x3f962049090955f 0x10ea1dac3b51215 0x393475c443b99d6 0xf341ba490b99a2))) (q (q (w 0x111c22f848e99d7 0x438e3b0877aa123 0x3722874c5c51ea9 0x16fc6604dc98802) (w 0x43d64fe8a06a1e7 0x199a87bcff90c3d 0x199e384870d0dde 0x1b2287cc46d0925)) (q (w 0x1a5c49b4f4d9e9a 0x65c38583b50cd6 0x1bac5e6840703e2 0x43ee36c83848d2f) (w 0x1c2a83dc5b320f5 0x437471650fd8daa 0x150a539cd3514e6 0x1c2a716c3770c1a)))) (q (q (q (w 0x42445df4dd99bb2 0xc245a050918a52 0x30c480e82c921f6 0x370438586d50dde) (w 0x190432f83c71632 0x1e1486f888c9683 0x3894848881d0a26 0x1ffc5a088d30b0a)) (q (w 0x85c2cc89470c82 0x1ffe06090c711e6 0x38941d18f231039 0x370c6fe4b41842e) (w 0xbf485890fb137e 0x64c0ca8d470592 0x24dc28080b103ce 0x340410e835321ba))) (q (q (w 0x2d044698d130596 0x22341e6838707ba 0x43840d3841d083e 0x1ffc4ea8741064e) (w 0x285c47981250256 0x15a410b90c71fbe 0x149c37c853b1162 0x251c208897d1392)) (q (w 0x3044ee89b30b32 0x20440928bac834f 0x16141088e2515e6 0x27742cc88ef11a6) (w 0x3e1449647ff8182 0x1be44d987ff034e 0x1be420541a7928e 0x7f410488f311a6))))) (q (q (q (q (w 0x1b54618440b9162 0x2ccc6a68c510592 0x197c32086c90606 0x1ffe39a850f0336) (w 0x98c4c84b41834e 0x2eb61a98c5106c6 0x370e33c86751eb9 0x407416486ef01d5)) (q (w 0x17d48588c311666 0x1aca6fec63706a6 0x43fe20f909185ae 0x219c3ec8f23107e) (w 0x19d4316871110d6 0x4940958dfd137e 0x2724293853b142e 0x2d044ea832712fa))) (q (q (w 0x277406090c711e6 0x1be47c2892d1fbe 0x4152791c8b1128e 0x180a63dd01d18f6) (w 0x98c3368c31090e 0x19d4316881f18f6 0x17ac1e38dfd137e 0x121e28890dd20f6)) (q (w 0xf1c2438ee920b5 0x82410988d3111a 0x207e193835303e6 0x2b7c3ec883b21fd) (w 0x14f483b8611104e 0x18b433a8f03064e 0x12e416b8f1c9dd3 0x1f5c76986b3083a)))) (q (q (q (w 0x2ee43c08783107e 0x19d43168ee902da 0x169e2d185a7064e 0x18dc6fe8d1920b5) (w 0x3c8c2d389bf0bea 0x24b486388f3103e 0x149c37c853b1f0a 0x2774060897d1392)) (q (w 0x2d044ea81a7128e 0x33c484a45a79162 0x52411390591852 0x18dc87b481f8ace) (w 0x1f3c4df89f90bea 0x2b3c20e86730cea 0x1be47c2892d064e 0x27741ef8b4113aa))) (q (q (w 0x69c40f88f303ee 0x251c2d388ef11a6 0x207c47985ab0182 0x169c0d3894713ba) (w 0xf6420590f4834f 0x277409b88f91366 0x102e0d380c11162 0xd3c239828b20d9)) (q (w 0x18dc68c8c3112fe 0x18b463445a78bea 0x26fc5a0c26d0cea 0x234c5538d470b4e) (w 0x420444682090a22 0x1044496832716ba 0x26cc86388f307b2 0x102c4ea908511f2)))))) (q (q (q (q (q (w 0x22c409b89dd0182 0x4dc8428f4b034e 0x102e4ee81a71162 0x73a2d3cf950cfd) (w 0xf1c01389f3213e 0x9e11385670222 0x405c16182ff1839 0x35406782dd069e)) (q (w 0x41408a897f0152 0x159c0448f070a22 0x437449b4c1d844e 0x26fc21084af111a) (w 0x21ac133826d0fb2 0xf1c58c8a81164e 0x102c841892d07b2 0x27742cc865f034e))) (q (q (w 0x369c7124c298182 0x3042cc8c2911a6 0x408a614c1a713ba 0x277461489b30e6a) (w 0x30a60d3840b02ca 0x340486e8b4d126d 0x18dc22f88d30c4a 0x29bc4df853f1c4a)) (q (w 0x21a4133826d1006 0x88c5408b2710ca 0x23e48608125111a 0xf644d987410b32) (w 0x30a44ea8a2b11e6 0xdb42059083125a 0x69c4ee80c10822 0x27476e800a91f3)))) (q (q (q (w 0x73c83781e3032e 0x4441e3802703aa 0x132a013c2270ace 0x44335844f0a0e) (w 0x11cc050897f033a 0x18946188afb08d6 0x26fc33985f50c6e 0xdcc504871304ce)) (q (w 0x10743e788051442 0xf6460e888d041a 0x24b44ea83270822 0x234c11385672106) (w 0x159c1139075004e 0x30a451588f311f2 0x277406081a70816 0xdcc6e686148143))) (q (q (w 0x39ec05041a784da 0x4ec09b844a8817 0x102e20589d48897 0x321c64a8b331691) (w 0x494050894706a6 0x17343488c9c91f3 0x26cc395844a95f7 0x2e42048e048897)) (q (w 0x65c336893719ca 0x1c2c5b581030992 0x86c53981d5039e 0x16144698111078e) (w 0x67c1cd41038dd6 0x10045a4c3550993 0x3a4459982c90803 0x30c43658d35126e))))) (q (q (q (q (w 0x18b44df85f51d9e 0xa9a5b5c6eb0c52 0x1074294836f0ca2 0x204c3ec87a710b6) (w 0x84453485e1103a 0x34d453984b311a6 0x4940818139064e 0x4dc4588b6b0182)) (q (w 0x284205813b11e6 0xb24200893686df 0x3b3c61886cb1666 0x1bac31b85f51d22) (w 0xe8c00d80008803 0x384415382a3079e 0x1d7c3d3841d083e 0x8442f0881d0fb2))) (q (q (w 0xb44689400184da 0x107c70882a3079e 0x1f643af87a7083a 0x194613685e1103a) (w 0x19b41a783011e11 0x864446870b1786 0x4441e3821b0ca2 0x10044df800111a6)) (q (w 0x1be40818b6b06de 0x1bac208897d1392 0x49449683270d46 0x22c409d88f30272) (w 0x28447c844b026e 0x10ea000c0c10816 0x216c41d85290046 0x208456f875f0f4e)))) (q (q (q (w 0x26fc1368615104e 0x16440818b6b0802 0x42c7853d0b2e 0x4f447988b10896) (w 0x49447c813b026e 0x24b419380a112fa 0xea2000c40b0182 0x1f2c3e283e90572)) (q (w 0x178c2c2857b19b2 0x1aca011c3870bc2 0xfa415c865d16d6 0x1ea433987cb1056) (w 0x165c2c88bcd093a 0x22e41c380230b1e 0x20fc3eb881d201a 0x1e043c187851772))) (q (q (w 0x22c44d9821702da 0x1be40eb8cbb034a 0x1bac387897d1392 0x102c06083270142) (w 0x429c4584023928e 0x161475841398182 0x251c09c88ef11a6 0x24b4000802311e6)) (q (w 0x3047d688b08273 0xd8c1318c948603 0xc046498c9f12d6 0xc06050872b06a6) (w 0x10145668b331fc1 0x1cac180858f0e46 0x8c47981391366 0x24b405086eb128e))))))))) (q (q (q (q (q (q (q (q (w 0x3f9467240238002 0x1c2c7d183690cd6 0xf1c10d811104ca 0x161408188d320de) (w 0x10044df41038dd6 0x1d6c539813984da 0x40c579821111a6 0x3e1c458840b0142)) (q (w 0x3c5c47943018182 0x150440487d90602 0xc06060840b064e 0x9b41b7c62d0545) (w 0x234c6728e91137e 0x2a8c16583a305a2 0xf543d1881d1172 0x2ee43c08785079e))) (q (q (w 0x272410b8e9f2102 0x22e2225c32712fa 0x1da43ee806d0432 0xa9c151843b0036) (w 0x1e8c41f8a6f0a52 0x1ee43de87bf10b6 0x26fc13683772192 0x22c45b581030802)) (q (w 0x165c2c888f30896 0x2724180858f0b36 0x24b419380a10dd6 0x8c000840b0182) (w 0x10ee104816c8603 0x10ec7158e0d11e5 0x1504404875f0f0a 0x234c01180010182)))) (q (q (q (w 0x26cc39586eb156a 0xdda225c0a10602 0x10ec3bd88050272 0x449680c11c56) (w 0x1bac55a88d30046 0x28418089b30e56 0x2a1209cc44b0b1e 0x20143e78415073a)) (q (w 0x23cc1eb8a4306ea 0xc044d9872b0272 0x24b419380010046 0x620580a10182) (w 0x2011cb33203d 0x8f483c40019b62 0x224a050c325111a 0x3d3a09cc211042e))) (q (q (w 0x1e5440e8b850f4e 0x15ec40888ac847b 0xc062a08af313f2 0x202482787851765) (w 0xc0609b85410602 0x102e03582131721 0x344a0d7c1af0839 0x106418a831d1616)) (q (w 0xa82225c217201a 0xe143a882671b3a 0xa860928169026a 0x2db42f1867d1a9d) (w 0x16043c288110e22 0x2bcc40489f90af6 0x30410b85990a82 0x14ec6fe89bf0542))))) (q (q (q (q (w 0x1e9407980fb0a4e 0xf7c47983d3079a 0x112c1ec894706a6 0x3e40b387d710d2) (w 0x30468286f90b32 0x416c4e4897d0002 0xf7c4a388f304ca 0xdac128844b07b2)) (q (w 0x59c3eb8869078e 0x1be4458905d01f2 0x24b44e4800101de 0x106a07cc0c10b32) (w 0x1d441ef83e31b3a 0x1f645108049027e 0x20744088bbf15e6 0x38941088585073a))) (q (q (w 0x234c1b280fd01ea 0x3bc1b688ef06a6 0x16644be89c90002 0x200209fc1650182) (w 0x1b341338b3d0626 0x13345a684af08ce 0x1b2c41489370fb6 0x1a8c30385f50c66)) (q (w 0x59e6e086410cbe 0x2c5c3048b250e2d 0x4940b389bf04da 0x16641ec8a29027a) (w 0x251c51588f30436 0x197c58c80c10822 0x12bc1338b2682cf 0x16642fa86cb126e)))) (q (q (q (w 0x2c6432080c107b2 0x2a4c15242a18cbe 0x59c15089bf04da 0xf1c07f80210032) (w 0x4f40b280010356 0x251c2cc83d91452 0x6ba010c0c1027e 0x2d6c3ec839f1b3a)) (q (w 0x8442c28751103a 0x59e2cc80fd1c4a 0x36c0b3802111a5 0x409e89c912fa) (w 0x16644a383d91452 0x427a010c0c1027e 0xbf458781e700c2 0x35404b834f05fe))) (q (q (w 0x24dc0588501019e 0x223410d808921ba 0x27543a090c11a02 0x234c07f80150042) (w 0x36c09e88f302ce 0xf645148a2b024a 0x3e40b2813f128e 0x27742cc80c10822)) (q (w 0x27244be892d1366 0x124a010c0010a76 0x432a030c17100c6 0x17d407582c90c6e) (w 0xc3c34b40db959a 0x29cc672905b0e4e 0x28fc4ea83c70dd6 0x9bc6b140eb959a)))))) (q (q (q (q (q (w 0x434452a857b0b02 0x3cc07d8131155e 0x3ac47940f98c5a 0x14ec06d89bf01f2) (w 0x1bac00085270df2 0xf1c10b897d1392 0x36e0608a3f13aa 0x413c24e84b31fc9)) (q (w 0xd54479803b0592 0x166c2cb859112fe 0x251c1808aa706ca 0x98c13289d501b6) (w 0xf1c1b58251147e 0x3bc458905d042e 0x272401080c10002 0x3fca06dc92d12fa))) (q (q (w 0x42fa075cce51a6a 0x3e610c84f717c2 0x3fe2e68409211d 0xe8c3ec8f6d035d) (w 0x3ebc2f08a71103a 0x4fe108874b0ea2 0xd4c6498b8b20c1 0x2754539840082cf)) (q (w 0xa8601080c11cf6 0x178477e90c51039 0x3b843cf430195e6 0x9b477e853d138e) (w 0x25c181834e8837 0x223404480cf01aa 0x349c72584ed09ee 0x24b44df862d0ce6)))) (q (q (q (w 0xf3454e444b93aa 0x106c225872706ee 0x6ac4be84110602 0xc9c7b588f30436) (w 0x24b44df862d04da 0x2c46b9430193aa 0x27c225c0970837 0x115c1328f8c813f)) (q (w 0x102405781ef20de 0x2234044809f19ca 0x1bac53983010432 0x3dac479821b078e) (w 0x40778167128e 0xa8408180c113aa 0x59c4a38f6b11e6 0x275400080ef01b6))) (q (q (w 0x27e06080211cf6 0x100431b86cb1a69 0x3047b588f30bea 0x22e4279823c8207) (w 0x3f4193813f0ea2 0x434c2c2821101ea 0x40c4df826d0c5a 0x59c4a3809f11a6)) (q (w 0x24b406d8e7b13aa 0x3bc06089c912fa 0x864d980210002 0x2b3a04fc3d91645) (w 0x16a47ae40db8cf6 0x15042a1826b04da 0x1f3c40289f9198a 0x762081c39d082a))))) (q (q (q (q (w 0x20143c887cf035a 0x2844b781f70f7e 0xf9c09d85ab125a 0xf1c6178ab48143) (w 0x4fe00080ef20ba 0x59401085db1c55 0x2ccc5d641ad827e 0x251c364896b0606)) (q (w 0x19040cd8a1b0a1e 0x197c2ed8a410142 0x39ec4ee858711a6 0x23cc09f80210002) (w 0x2a12050c0c1035a 0x23cc1eb813b0206 0x234c07e80f503ee 0x1bac0b38ab5128e))) (q (q (w 0x4fc010800101de 0x275419381ad11e6 0x286060892d0142 0x324c1b2896b2125) (w 0x2774515894706a6 0x4fc00080ef0142 0x28a050c1ad11e6 0xa1c24390fb1daa)) (q (w 0x8841e3905b203a 0x2f0c45089368183 0x4dc205888d21ba 0x3bcc060894707b2) (w 0x64c0ca897f0592 0x8840e781d5032e 0x3061e383270a76 0xf7c20e8a830a81)))) (q (q (q (w 0x3d609881fd0b56 0x99407a80c111e5 0x41741e3836b04c6 0x407785271162) (w 0x257c193872b13ba 0x1cd44ea892d0e72 0x23ca060c0210142 0x23bc4a38a2b004e)) (q (w 0x84050872b13ba 0x2e414740278182 0x2d3423584eb0c4a 0x25fc0ce801109fa) (w 0x41bc83d892913e6 0x17d431b8d190d96 0x26fa07ac81f044e 0x1f3c51080f51412))) (q (q (w 0x207c4a383d9035e 0x24b44af832701de 0x275439c872b13ba 0x30401080a10e6a) (w 0x9e000802711a6 0x251c649896b0ea9 0x30401388f31456 0x1cac4ee800101de)) (q (w 0x8601080a10e72 0x421a013c51311f9 0x3bc76840a19666 0x4172060c0210002) (w 0x8400080c12106 0x248c31789aa8003 0x18ac317892a8043 0x248c31889b08183))))))) (q (q (q (q (q (q (w 0x24c431789c281eb 0x23c431888da81fb 0x1f045ce87168207 0x28844fc8599167a) (w 0x78c494413f908e 0x73c0ea80a3202e 0x6761138111078e 0x20d6c4fd15cd)) (q (w 0xf6409f40018dca 0x76636e837e835f 0x1c5a0f1c19f0af1 0x1b743398385079a) (w 0x117c09286230c4a 0x27e45108b3d0a82 0x564407423d8b32 0x2ccc68882c884d7))) (q (q (w 0xc0600888e28543 0x1112200c5b11f3d 0x105600780110016 0x29aa243c6d50e11) (w 0x3e241be44cd861a 0x181438182a104f6 0x3ff41e2835304ba 0x16a604688ae8a53)) (q (w 0x178c3bb84cf1a9d 0x36c3d846099efa 0x4ac50b40dba076 0x1f8c7b3853e8c67) (w 0x194409a85408ca3 0x1a5e01985388cf7 0x2f92364c5050bd5 0x279c0b647698216)))) (q (q (q (w 0x166c09885e30f23 0x117434b8bc88f2b 0x307c83d85ec8d2f 0x26cc39c8a4911e6) (w 0xcd455b479f92be 0x144444647b98866 0x15843cf85f303f6 0x7cc4af89b30e72)) (q (w 0x1e7e2cc8b5483f7 0x287a080c10102e5 0x3eaa3dec6eb1306 0x10f459e47db8b36) (w 0x1cd439489b69003 0x20862b08d08903f 0x47604a811d03a9 0x65c0f08ef7019d))) (q (q (w 0x16f405881ee83c3 0x17d431b8b109053 0x7bc26e80d49143 0x435421b48ad8162) (w 0xaf43e448f98862 0x1f2617f82c8857b 0x2f1247ec23d1021 0x178c37486af047a)) (q (w 0x40ea494c8fd0b32 0x106433d896b8646 0x211c3ec89f9083e 0x23f42f1892910a2) (w 0x23f610b86070b32 0x782266c4cd1efd 0x1ec20f0c0950442 0x107a494c39f0746))))) (q (q (q (q (w 0x242a4b5c41912d6 0x242e375872b0b7e 0x2f424c1c0731439 0x4dc57849f38216) (w 0x1dec50fc599142f 0x1b646dd8baa947f 0x27e45108b530daa 0x3c008843e9483)) (q (w 0x399a22cc45d08b2 0x85c18c445d8512 0x292621e853e9487 0x75404a81930fdd) (w 0x1dcc40e4a69839e 0x4d47f34a6b8192 0x1bb428d8b3e94e7 0x2a4e09b8f689507))) (q (q (w 0xc9c1d1839f01b5 0x1dec0b840db92d6 0x2b3e1e98d9c953b 0x1d8a573c2fb17e1) (w 0x2bc60d189172066 0x43c2525c1371495 0x5c42f18f7d0086 0x166c4fa85a50fd2)) (q (w 0x17f23f4c13103fe 0x1b6c3654b0b9ef6 0x168e2d18540961f 0x3a3a58bc21d2029) (w 0x1c142f9865709da 0x2c8e28d8e968be7 0x2c96193832b10e9 0x33a266c4cd06f9)))) (q (q (q (w 0x1ce447c4b3f8152 0xf9c09d8a28969b 0x2d5628d81bc96a7 0x1b6437790b10591) (w 0x52438687090cda 0x11745204b5b916e 0x11762cc8b5b0e12 0x436a520c51b0a61)) (q (w 0x438c0b64b5ba1b2 0x2e4636f837c96d7 0x22b40f38b0d03dd 0x43942174b0d815e) (w 0x2eae09b8b6c973b 0x28d436c825706c5 0xeec1a48aab0e0e 0x25be402896e8e0f))) (q (q (w 0x2eb6112811918b9 0x7125e1c51b0dc1 0x102475c40dd81ba 0x1b5c29841c58dd6) (w 0x2f462e68fd2978b 0x1fc2333c84b0ccd 0x159453b4be19eae 0x2ea637c8ba894ef)) (q (w 0x3ada5f2c26d0eb1 0xeec3864bf18a36 0x158c11f88fe983b 0x137c5078eb691ff) (w 0x283e2dd85630bd2 0x1a5414584790c4d 0x11e627e85e88517 0x141c2f44c298ac2)))))) (q (q (q (q (q (w 0x361c0e94c5d8ac2 0x3aac2dd903483a7 0x342600784429a0b 0x34461eb90c32171) (w 0x1892673c5bb19cd 0x5c4133877b2112 0xa82693c1371732 0x3ad26b9c6891b26)) (q (w 0x2dc2754d878cca 0x232c10588a89b27 0x36ee4948f9a9b4f 0x10726e6c5890bc9) (w 0x36ec1ea8315862a 0x37f607b8fc09b77 0x14cc0c1851d1c85 0x10fa702c5651f6e))) (q (q (w 0x381429c81470282 0x437a706cfb70aca 0x18242a34dfd9bfa 0x1e144fc8a6f16da) (w 0x16644288847109e 0xa7454e4547826e 0x372214ec75b143e 0x18263758eed17a2)) (q (w 0x10846c481e51251 0x1f643f28d4f064a 0x8444238adf10a2 0x135c2d3846683cb) (w 0xdcc59e860f05ee 0x3da41ec813d0e2e 0x44c706413d8b32 0x2a8c1d18e1885ef)))) (q (q (q (w 0x288409e44d79a9e 0x2c9a09ec80513f2 0x4f442386e90536 0x169e2cc83d92002) (w 0x3df43bb8d7709ad 0x213c3ec8a6f0bc6 0x16645108d6b10a2 0x317c3198fdc8eb7)) (q (w 0x2f4622a8fba953b 0xc523e6c63b0f99 0xd8429b431587ba 0x2a6c36b8453197e) (w 0x278254dc65f1422 0xce416449e18276 0x5b407b8d62997f 0x237a6e4c1371766))) (q (q (w 0x163c2cd87250812 0x38961058a069c1b 0x38ae4578b6510d9 0x5b486f813710ed) (w 0x21b2721c5991c56 0x1242733c893041e 0x3a5e2b280891ff2 0x355455183cf122d)) (q (w 0x24c446d832309e6 0xbc448d89271256 0x1aac7a387e485e3 0x1aca4b5c41f12d6) (w 0x20bc5518eb185f6 0x36c3bb87e49d6f 0x1e6c68340db9efa 0x341e02486511a26))))) (q (q (q (q (w 0x2572768c3bb1231 0x349276eca9b0776 0x24ca770d02b1cee 0x289c5298dc9193e) (w 0xeec2528d6d0afe 0x178442887850df2 0x29bc2f184ef1efa 0x211c4fc8a49109e)) (q (w 0x258a774c6310dd2 0x3ba67748eed8776 0x9b4696853d18d1 0x433c70689570ce6) (w 0xecc65688df0592 0x211c56f87bd0776 0x166c2c786310dd2 0x3b4476e8ee91dda))) (q (q (w 0x82c5138a528f7b 0x1ef63de86f9094a 0x291648c8a451261 0x22d2656c7bd149d) (w 0x14c407785650fb6 0x114c38486d70a6e 0x31dc72088909a5b 0x8a43dc4c7793b2)) (q (w 0x195c3368a3518ee 0x20fc69688f70e1a 0x27dc52286e9109a 0x2eb447b4a4592c6) (w 0x235c10581f914a6 0x29144b186f9197a 0x1ef654d87bd195a 0x3edc11d8cf111c5)))) (q (q (q (w 0x21c444a85651416 0x114c74b4a4591ba 0x1f6c07b87e8995b 0xa2431b823c8fd3) (w 0x2ccc4998c0312ae 0x227425287771b92 0x13b42778879195a 0x17842f18f7d16ca)) (q (w 0x1e144fc8a2114de 0x1ba44288847109e 0x25644a685990df2 0x2434783423d8c62) (w 0x21e446f811914ce 0x83c0fc889d1b93 0x211c4fc84a50416 0x18c42cc80010dd2))) (q (q (w 0x3b441dd895d047a 0x3f2211ec7bd1536 0x245a706d01b0aca 0x16645a987db198e) (w 0x2d9400c8af0998f 0x29bc0b88e251fee 0x213c3af878513f2 0xdb42cc8851108e)) (q (w 0x1a9c57a4af1826e 0x1ba42a08b5110d2 0x1664495813715e2 0x21d45378b648d4f) (w 0x8e43748c2d109e 0x226466388db0d4e 0x114c65e88bb1c1a 0x14c2578c5991256)))))))) (q (q (q (q (q (q (q (w 0x1c2436b84530aca 0x331e2298e0c95eb 0x35dc6a880ef21bd 0x178c7be877709b2) (w 0x1e145108a6f128a 0x2144423884f0a8e 0x151e4e289790b32 0x166414ec1370539)) (q (w 0xdf4146881a9c1b 0x3a5e1a983eb021a 0x3464706894509b2 0x3045bc85f51862) (w 0x23442a386e90c52 0x2bc466388af197a 0x151e54d87bd047a 0x8a407787db11d5))) (q (q (w 0x221445487b91d82 0x1ee657a87090dae 0x2adc1228e031c85 0x3bc4d7842f19a6) (w 0x2bd43dc8cbd1d82 0x1bbc6018715079a 0x2d9438486d70db2 0x213c3c28a2114de)) (q (w 0x18c43748851108e 0x166454d8af10a8e 0xdf22a3c23d0f7a 0x7cc47c47b9851a) (w 0x23e65e287088fb7 0x26be0008a7f08a6 0x1f6a55bc28b001d 0x435a2a3c547047a)))) (q (q (q (w 0x124c71187db80c6 0x18dc235825104c6 0x3d5422980b11142 0x166461d8da7143e) (w 0x18dc7664af183e6 0x1c4469289570ce6 0x121c33586ed1806 0x211c510870d0e12)) (q (w 0x25742cc86310dd2 0x1ef411e85471232 0x2b14468423d9536 0x34fc20f45478422) (w 0x211c3ec87850ec2 0x2e7a3dec13710a2 0x3045bc85f50d26 0x4dc3de86e90c52))) (q (q (w 0x1ef464f89448f7b 0x289c457892b1666 0x8f41ce89d90a8e 0x9b463445479536) (w 0x1ddc6bb87e48f7b 0x213c5108a6f1efa 0x1ba418e903b108e 0x2bd62cc8d890632)) (q (w 0x18a40608f9316f1 0x2ccc1a988d115ea 0xe742d38945197a 0x2e7e49589c512f2) (w 0x2f161088cbd11a1 0x8f454d8547173e 0x178c2768cac8a8f 0x15140258c5e973f))))) (q (q (q (q (w 0x1e144fc87611c4a 0xc8c7b68851108e 0x4dc6c483190dd2 0x1c84182862098d3) (w 0x3045bc85f50d26 0x327c48b4cc78c52 0x2ccc45d8cc718d2 0x249c48d839d197a)) (q (w 0x3732634c8990dd6 0xf3c4278aa314de 0xc64374832305e2 0x22ec1768cc71b12) (w 0x355448b8cbd1666 0x165c2c8859b11b6 0x1bac5138c690b1e 0x2a6c48d89271262))) (q (q (w 0xbc62a3839d047a 0x31a619386311b11 0x178c3bb83231e4d 0x2884537841f1ad6) (w 0x2144423884f0fb2 0x2de414488fc998f 0x331c37486290182 0x22ec17686a7122e)) (q (w 0x289c44c8cbd1666 0x246c49382f10b32 0xe7411e8a9b18d2 0x32f445d42f18a8e) (w 0x393c00d874691fb 0x3fa480482a30e8f 0x3d7c86788cb04da 0x235c44988b70592)))) (q (q (q (w 0x81465e83c50766 0x1d7c10b82190422 0x214442389f90f4e 0x331e31883270dd2) (w 0x5248588c3b1195 0x22dc45e8b3306a6 0x2bac2cc8847197a 0x1ba442887d9198e)) (q (w 0x84447e83270c62 0x151c1ce82f1040a 0x32f44494547847a 0x85c1088547198f) (w 0x2762178c23d05e2 0x4943cf4547949e 0x1c2454089451ed2 0x2a6c17885470b32))) (q (q (w 0x1ba44238a2113f2 0x1a546ee4d3f847a 0x1c2415086ed182e 0xb8c36585a7128a) (w 0x114c2fa85fd1142 0x18a40608b79178a 0x2a6c49585471a7e 0x24c22a3c2f1047a)) (q (w 0x2a7c63845a7949e 0xbda5e2ca4f0002 0xbec15e4d3f8436 0x195c07786b31c4a) (w 0x1e141d1870d18e2 0x2f1445a838712b6 0x10745278c691a5a 0x20fc19388510fb2)))))) (q (q (q (q (q (w 0x235a5e2c6e9109a 0x2f165278bc5197a 0x1bac47b82f711ad 0x8443848ac30e12) (w 0x2f140f98217040a 0x151c178823d0b4e 0x169c52789f68b4f 0x24a22d3c2f11536)) (q (w 0x32f460188bb0cf6 0x1a9444c896b20ae 0x3df42f18b9f09de 0x21443ec89271236) (w 0x20fc4238a2113f2 0x29bc8188875109a 0x19ee2cc86e9109e 0x19ee33d821111f9))) (q (q (w 0x1bb473a828b1f99 0x17d43848c710542 0x17f445082e30d96 0x3045bc84530bea) (w 0x14fa33dc67b0c52 0x36c84b85411a0e 0x178c1ec84ef0d4a 0x1be463483152002)) (q (w 0x21443d387d9064e 0x213441f884f14de 0x35a46b589f91002 0x18c437488471442) (w 0xbdc47540db8b32 0x7cc4d7845d1196 0x217c33a8a81198e 0x1f6458e88471442)))) (q (q (q (w 0x18c4374832710a2 0x36c10882170b32 0xbc42a385a70cf6 0x362206dca9b047a) (w 0x289c453423d873a 0xc9c11e820905e3 0x3d45d489231362 0x232211ec0db1536)) (q (w 0x36c11e845d997a 0x229c0a48c86847b 0x24f41ef820911d2 0x2b645758417083e) (w 0x8f41ce80f51666 0x26c41dd8955064e 0x117406d89231536 0x6c12a423d81b6))) (q (q (w 0x3fa43d682a30f26 0x26da20bc67704da 0x117606d823d149e 0x7cc1148bed02e1) (w 0x213441f90968a8f 0x215414586e91356 0x43409082a11f2e 0x195c336866b0dda)) (q (w 0x1c34384848718e2 0x410c51588e8890f 0x169e37c8119175a 0x10ca33dc6750f79) (w 0x3b8c474854719d6 0x21443c2875f026e 0x229c374884713f2 0x2e7469b45478b4e))))) (q (q (q (q (w 0x121c1898547127a 0x26c407a89230df2 0x255422e823d1536 0x3d4243454781b6) (w 0x151c193845d047a 0x36c4918a9b1362 0x10641918f6c81b7 0x5bc806423d883e)) (q (w 0x40320b7c2111b12 0x2f643ad83dd1a92 0x14ec35187291262 0x21443ec89271236) (w 0x117610888471442 0xe744948ae70e15 0x121e1088d89201a 0x3dc0b980170371))) (q (q (w 0x2a520dcc78f0f0a 0x121c1ce87e509e6 0x24a2a3c2111b12 0x24e1c581bf0372) (w 0x1faa0dfc4f31b99 0x169e10e8d2b18fa 0xd3c03a82871439 0x1c2c08e82df0fd6)) (q (w 0x169c1898d89073a 0x4dc10e891717ba 0x150446d845f024a 0x13bc40585a50a7e) (w 0x3df42f085e309da 0x249c48d80010df2 0x1d04375892b1176 0x85c2ed80db0822)))) (q (q (q (w 0x16363d7858c8b4f 0x12747b48dfd1a9d 0x1ddc7be85e31aee 0x3812352c5990416) (w 0x1a9445747af921a 0x1a47e047bd9ade 0x1ef64e287bc8fd7 0x35da42fc06919c1)) (q (w 0x29bc42388fd9442 0x35a44e8496b909e 0x27de4ad89c4935f 0x36ba54dcfc10a85) (w 0x288453783150eee 0x213c4b583a30fb2 0x1ba457a8851108e 0x1a92561c2110b32))) (q (q (w 0x1f4c4fc8a210efe 0xf4c1ee84d70f9e 0x178c6a783252002 0x135e10b85990eee) (w 0x150433f8fc11071 0x288418a885f0e22 0x20443ec878513f2 0x85c2cc84d7103a)) (q (w 0x2cf226bcac30c5e 0x35dc26788651006 0x122233fc5990bc6 0x19fc40889f91442) (w 0xc7420f44898b32 0x18bc5b8867f8746 0x1f6451088490dd2 0x3df440e8811102a))))))) (q (q (w 0x126e24d85990422 0x21443ec857f0a8d 0x151e374884d107e 0x13641a982651cf1) (w 0xfcc61d89251142 0x1a9c3f4891711b6 0x2d9443a8b9f1132 0x213c3c289f914de)) (w 0x1be43748851108e 0x2f6449889271236 0x1cdc495853b0e5a 0x1fa62ed80db1232)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,170982581846078),(2,25389877308237277976117252),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(15,76471642464601250980872256),(16,8486511172590022500448),(17,1139511322717036713),(18,130868728892618215167950853),(19,8892118866382264983697),(22,1044953874766020741),(24,53198824209243672341971077),(27,108312969494662),(34,139105000063133),(35,1612345848115683335),(48,693316547372087957579322564630),(73,39555055130883736575190006681196216565562742087696),(79,38387564200847577683779625),(80,139099899240596),(94,10330568516986596392967),(96,1080956277666685031),(109,77380587516760990008942679),(110,28412155085388391460806675),(117,633902377916684141336640856184),(118,118207836004499),(122,8855446054064213532768),(124,4169401060404111065105),(126,9371981909726180876393),(127,1148555357825917087),(128,4464580457792821952520),(129,8855193846987522646046),(142,7859159740101682143365),(156,702645111263600673),(158,124826276852661674932969527),(159,933476915841682148304714448951),(170,968361341193584760),(179,1148518520562286712),(183,549949476640233586785370303199881065635865),(198,85839452097665674579779604),(205,139104395993264),(206,626465669482802030621150617732),(209,1491011),(210,1148557008301383839),(211,3837386676580274069545),(212,1004404982089474194),(214,1013428677307007135),(215,933476915841682148304714473527),(220,130868433726703586047631365),(222,15101239506),(223,12987016787980898795549),(226,1153061709319495839),(227,62870636581021727692275848),(230,869287647486648468),(233,4422043195277604745055464609431692),(236,124807321936022),(237,86441664383096057816621070),(240,557121078272726585324201902213),(241,9224371956382669693087),(242,2311093828806889864888398839250434747681878182818425937949),(245,1148557008301703358),(253,76472416944085431706984473),(284,626470202548779180566224748584),(286,1000352269977598010409483690016),(294,77077802650529023699435670),(295,1720497661725778023),(297,252559716987521837668862312452),(298,160531650748420),(300,139103724642473),(303,1044931881915711621),(304,11611119749),(309,76773541770015293968515198),(311,89464348038143194538647559),(312,13208377720715449131055),(314,10846928735012546469894),(315,10847144907794660253702),(316,10847144912193109417990),(325,1040455772629491847),(334,2576126016391931579083051514462233),(336,140754468323500),(341,126455716831369),(349,7464553207366021465375787568341009),(350,311992928758686608703401328670),(352,58491711424075266906401996520458231828),(354,1012738319093439244299231444996),(355,5172583969358076896419974768468118),(356,12483674284),(368,9298023809293376258196),(376,123159597285400),(377,13503521126143398363185),(379,959354692231733401),(380,9961593115210722435078),(384,65894058146376852752597022),(394,11806488200064071442464),(395,14610330271413866733609),(396,4464580475937247166496),(399,139104395755684),(400,111225344837124888237309997),(421,132502493905041),(439,89464680079540369936924708),(440,19647332212727234408218646),(457,981889732597473426),(459,28412044404924499362005014),(460,139104999973057),(470,106115557081245),(474,9335178501820867928221),(478,9408979012006815711391),(479,1139516821416108201),(484,1639378441399312428),(496,1720444882952609847),(497,1720444882952609823),(501,106115691372716),(503,140200686117036),(512,9408852910117267636248),(517,19647332181198187853430801),(518,869295345343234214),(522,124809201172684),(523,3300675004825719009566268817946404189555228713),(525,7637672709877039988872),(528,11806353092076256960529),(530,9445872508949119860913),(532,117110941753497),(533,1148557006153900192),(538,631425892489710327135999434904),(540,129757943226581),(541,10330469431197724491796),(543,108311694327940),(544,109411205955716),(545,116008275722372),(546,124804368744580),(548,178126521466949),(549,62568294459169925386870920),(550,118761551667348),(556,119861063303365),(558,513188515898186160926457597373703306584089),(562,1468220762757849094),(563,1468229558850871302),(572,1153045214564909263),(574,1035945575865442438),(579,302342308784744856652767497046742173726351495774052377),(580,572010484829118496),(589,2576165635006771215283246187487261),(590,15053020595190753755202),(592,112709740839044),(594,139100905013276),(595,113809252466820),(597,1139537712271253673),(598,120406322233476),(599,132506654990502),(600,1040435979809554582),(606,16979828883),(608,1720444884026400827),(609,1044953874564694152),(612,75565944255605904046964895),(614,76775645023116464361906342),(616,188022327484495),(617,2251609936497483573855380341899308),(618,108211847831768195266109472),(619,11602018593862667635075549735454163415871816704025),(620,139101174423700),(632,12986944728737727643665),(641,9335137992516180377759),(658,128452537784660947901095977),(660,1139538262228394153),(663,8560307183028324827285),(675,189339913405728045525860970252037144332814365212516377),(694,1013428127618302111),(698,127008694296791),(702,89464347790445215033270289),(707,139104395993245),(710,2515281262251981731506388558430236),(713,119688342092277903713206338),(719,12986944721041146249247),(721,1540300897656692758),(722,1540281106178498585),(723,17678415130087798560033678679485591919426127986707517136928793),(724,1080956828496298008),(726,14497259667),(744,1148518521434792086),(745,1144037465621446814),(747,76168451630363331237691422),(751,4685909891718998056985),(761,500938184535555203279582718762399285387305),(765,12953542825),(772,9445881522748665749663),(781,10330361346455935025169),(793,3468379716618840866835),(804,76471679358093246757339166),(806,13208693008427788361832),(807,76169447826614099730939934),(808,122416357268346466149736454),(809,57430876234641815261855886),(810,945879886450987568304639893526),(813,172884213875445638383925584918761343156265),(814,1639378441399271468),(819,1153060609002578094),(823,1017926228882333860),(824,1135039063399170220),(829,38387564205356124442271766),(831,11806208965891655467037),(832,13503584177088541343790),(833,13503584176538181550119),(843,1044959372861153413),(844,1144046262788341966),(845,1144046262788341934),(846,1080995317645164718),(847,1144046262788145326),(848,1144045712428351662),(850,34897276987983052065625526013640688429984483876889),(851,326698988608178038631100915794144705880089),(863,8486358058452854882472),(868,8302034751047723122833),(869,139103792021709),(891,1144052860663316666),(899,9445872508949119705247),(930,11806353092076257116189),(931,6287762395322985626488614850469894),(932,1769950938648330244),(933,1787965337157812228),(934,1153027620096827559),(935,1751958533056086060),(936,1823994134176776196),(937,1842008532686258180),(938,1144019870750523540),(939,240186059803931909357631078412),(940,31435871731111196889497625),(941,37729214876955908336548127140268671842114783649817),(942,1769972931565568044),(943,3547447),(944,227052842434582),(945,19948751844240868136501252),(947,1193512179262144556),(948,118761551274131),(952,3481873),(953,3547409),(954,972865490711093381),(955,12987079838376621506589),(956,2629943),(959,3449113),(961,3514649),(962,3547417),(964,3350811),(965,3416349),(966,1842030525603495980),(967,3547421),(968,1589788262325731348),(969,3252517),(970,29319661219429147404869652),(972,3252519),(974,3350823),(975,115461676862963292083855447),(976,3449129),(977,3481897),(979,3547433),(980,14352044320389790793794),(981,14499618272979467206722),(982,1783483730447679532),(983,103371016610686257658052695),(984,1819512527466643500),(985,123709488275604),(987,140203907358880),(988,1040435979809603719),(989,1445725303736819750),(990,2341916615356884452345081880056132846663986974435179831325),(992,207262103035942),(994,3350845),(996,105015844151468),(997,3350847),(998,1153054011261837488),(1004,3547457),(1005,10921269704093625294884),(1006,3911115110478942609412),(1007,3219781),(1008,32040297760945562395926534),(1009,3318087),(1010,14942340130748496445506),(1012,344401149427121924748689230012606031593501),(1013,123615875086324775648419849),(1014,14610298737421724516418),(1015,954843394345042004),(1016,864771401797632064),(1017,1134987379439861884),(1020,1139516263136296984),(1021,2793793),(1022,869295344739147911),(1023,16980517089),(1024,1540300898059345987),(1026,3383607),(1027,8227639708528639524886),(1029,20605184100368234344513846969725632540),(1030,53199193175658590463164552),(1031,1143994578694602878),(1036,29319845686888028388589600),(1037,1080944183911415920),(1039,1157564208629399648),(1040,1153045213960470673),(1041,3449191),(1042,3481959),(1044,68009715161141307633746065),(1046,3285357),(1047,37480722203628425615786028),(1050,963850593599782998),(1054,8892371098751481725124),(1055,3481969),(1056,819735405523927094),(1058,1035908187637710950),(1060,3449209),(1061,139101174472878),(1065,684627416702812184),(1066,1008886589873487968),(1068,3121473),(1069,3416405),(1071,10330361346456203501573),(1072,972869339471618183),(1073,8560329705973257265287),(1081,9445881516150992003248),(1086,657604719426961424),(1092,9297848144166145523836),(1099,72241878047170970334699728),(1103,548888),(1104,15503892644),(1110,512564606734553706001419346056),(1116,12987016787981436035104),(1121,140204712665248),(1127,132506655146191),(1132,153825244086824920865227695141825403731972),(1137,711649014467035166),(1143,139100503122073),(1148,9445872495206566756540),(1149,4685909891719199383577),(1150,15238595941778422620192),(1151,9445746392767330263193),(1152,4422080338314117699579800034803847),(1153,11806488200064943783967),(1154,8560253137630484283478),(1155,106390158035981836829073433),(1156,1153054010859233440),(1157,1148557008704381087),(1158,188026622558295),(1159,127008022667411),(1160,138554573168781),(1161,123709487833223),(1162,140204712665261),(1166,132506252386440),(1172,14905446628856040898589),(1178,77380661420840224095264902),(1179,119860593524856),(1185,77380587521253595862532255),(1191,1085491219751043205),(1197,13577348635934729969705),(1203,887309742174822532),(1205,1697926885017247776),(1207,1860034479222349855),(1209,84122639843412),(1210,9298028290349525336118),(1211,210560637919254),(1213,1148541615004549255),(1215,80273342496888),(1217,59848063818106017361830023),(1219,11007066259),(1224,1139548706716352662),(1232,8560329705973257527431),(1239,210023767433310),(1245,869295345343234198),(1251,10920940892388331790341),(1253,8855193845888011018268),(1255,1085491219751551172),(1257,8264843959344669401113),(1264,3210026235790281138205),(1265,8855473083358559150134),(1266,1139534963693428900),(1267,2892057),(1268,12752183446),(1269,103365435695237),(1270,1720444882952577055),(1271,92918665756804),(1272,9408852906269245710496),(1273,7859159740101816459411),(1274,12618009843414641926169),(1275,13577884568688433569833),(1276,3383639),(1277,2547993),(1278,154485544902678),(1279,19647332212716788175257620),(1280,1400689309610598431),(1281,3416445),(1282,8560329705973257461895),(1283,10330568524683647590420),(1284,1720444884228038718),(1285,14295441555),(1286,1148518522240204950),(1287,9445881507353623912601),(1288,140754468946161),(1289,65892360838755939798630540),(1290,28412966809682178847457300),(1291,1860038328989442073),(1292,14563614787),(1293,132506251894917),(1294,59847953106111429574983815),(1295,15237582615368918556697),(1296,3383679),(1297,6936696435076882391180),(1298,7822108621017824526366),(1299,1745049),(1300,572008835561537558),(1301,69824827285535),(1302,123709488226454),(1303,118761551708293),(1304,1067469668241768532),(1305,8302007698110253547656),(1306,106115691282591),(1307,7969862721992052097160),(1308,972891882480255112),(1309,119305065365528),(1310,129757942939817),(1311,10367642179909596930073),(1312,120411020501188),(1313,36573843402994766265679897),(1314,64382421049289885391978512),(1315,8301958157414907936913),(1316,188022797295683),(1317,819741999438700567),(1318,113260906021007),(1319,140754603188412),(1320,17114833089),(1321,684616420914888728),(1322,34155954870289456265691158),(1323,4685968444013859799072),(1324,38387453493361538668937248),(1325,119307280056404),(1326,111225640025578959729721392),(1327,1157494381789249600),(1328,1148518522240098454),(1329,1153060607929000129),(1330,15973802199),(1331,977386682524008512),(1332,4300336349791824989207301058510932),(1333,106690655276233193636855816),(1334,1044962122311327910),(1335,3514721),(1336,29319919527907518755242016),(1337,10330568516987066195975),(1338,824256599484973119),(1339,117112082899097),(1340,1153061709319610556),(1341,140200014766230),(1342,999919528296767638),(1343,977381184965869622),(1344,1720444882952658999),(1345,9335052420825128099997),(1346,140204712927420),(1347,176475777458214),(1348,84122639433756),(1349,106115355779241),(1350,7822288786995836600404),(1351,9445818439364976648352),(1352,999917878961823879),(1353,12618144956902162227225),(1354,911200342696349283335164002352),(1355,314473344153958015459305963568),(1356,84122639728724),(1357,123625283020393905364606980),(1358,67297846594059412490856930431153152006),(1359,1143998427991883860),(1360,1080948033208582228),(1361,262470492037476332793191841836),(1362,100616656568455),(1363,12617752723),(1364,14295728275),(1365,9445818439365111021737),(1366,118210855846020),(1367,436899747228540953),(1368,140754468946113),(1369,1148557006153785492),(1370,140754468946077),(1371,8523413695430057648263),(1372,1441256888481480736),(1373,12617965716),(1374,105015844151461),(1375,1153060609002676412),(1376,119307280253014),(1377,172883549119465925126881596126155520679965),(1378,140754603188381),(1379,5608476799326570856472),(1380,123709487784071),(1381,855784546259771542),(1382,140200551833772),(1383,122106193731489567728869417),(1384,1724914395571945504),(1385,14430150804),(1386,117110606209172),(1387,7822144650911939199040),(1388,21542936680),(1389,972894627769139332),(1390,77077322891037679987900558),(1391,3383655),(1392,12987016787982039621649),(1393,116010759012502),(1394,1139534415481462938),(1396,8892375602351109079176),(1397,11806488200064943972400),(1398,77077212179048040338997390),(1399,1445725306958438462),(1400,1391929024977464817024707399213246670848294653092870134659129836642337),(1401,3579091739247999451158),(1403,4685968444011913281567),(1404,4685765761687045324832),(1405,9408879922918536241297),(1406,118761551708308),(1407,7932820611758193541265),(1408,1441240395807162416),(1409,972865490711134353),(1410,1044959372391325892),(1411,13909417045358889328681),(1412,5192871332535827907674167399800992),(1413,1062977069704052884),(1414,345764107516461582118808967110381446242440),(1415,139103791898829),(1416,127558517170340),(1417,1017933926403367090),(1418,711652310518341665),(1419,9334836215053907296401),(1420,139104060399804),(1421,11806488200064138477599),(1423,227055460081734),(1424,1153061709319880926),(1425,1126026915134218418),(1426,756683909819277361),(1427,572008833883758630),(1428,5829855722268025618455),(1429,144296839149656700434263349706304727998468),(1430,9298240004618700030148),(1431,76171182140357687318487176),(1432,1148557009375207593),(1433,16980091054),(1434,279807093712985176152765308945),(1435,7969952820925654245509),(1436,140203907670214),(1437,12282265748),(1439,62870046294216368882516103),(1440,4685981958108659130390),(1441,1139538264241840292),(1442,1139534964633067667),(1443,62871706505693199774892168),(1444,9224358429639392583839),(1445,194072325898302),(1446,1139534413736411296),(1447,1148538315932745878),(1448,3514711),(1449,572008835561480223),(1450,15101288661),(1451,76772656299278158145814654),(1452,1139534413736370321),(1453,1153061709319626945),(1454,2398355975300804935697),(1455,1544788004811014176),(1456,140204578291884),(1457,725166955677581328),(1458,12987016787982039646225),(1459,1585381974309830688),(1460,8523251546599871127699),(1461,2029313002487754702868),(1462,10330613552982870114321),(1463,1017933926738911410),(1465,1261090910939324436),(1466,9334903781686459678748),(1467,12617965732),(1468,8855473075661977755750),(1469,6936818032816711508108),(1470,12617965741),(1471,12953559214),(1472,12685000861),(1473,34156213156237184156049425),(1474,279807093712985204193264795680),(1475,1148538315596882077),(1476,14610298723676822274079),(1477,11946795156),(1478,71333560125763489279221905),(1479,139104999669933),(1480,116011228913830),(1481,1265564827779727392),(1482,1139538264241578148),(1483,864776896871931929),(1484,18740379517029239962648584),(1485,3579051193653321211926),(1488,257506036793989633953746812936),(1489,3210048751038095368212),(1490,12986944728738130296861),(1491,12987070831177568067609),(1493,84628386433217748785111057),(1495,9408965508355296051359),(1496,1148548761561579679),(1497,10330424401798990340103),(1498,1896075923242672166),(1499,75324599894032),(1500,19647258394216945212899348),(1501,19647332181193240051105812),(1502,11437274089914821238809),(1503,4685909894469454970912),(1504,77380661434356521609183406),(1505,1126024166355148978),(1507,1013431976379195542),(1508,1044959372659425413),(1509,19647258394216945212899336),(1510,9408965508355497320607),(1511,4685981958661636341798),(1512,14295908485),(1513,118761551200389),(1514,117109935120517),(1515,15101239444),(1516,9371909852130196578344),(1517,959367336615452819),(1519,8523260544995784310824),(1520,475426405814287247182757134400),(1521,544992735825420310),(1522,31435871731111196889522201),(1523,8080520668986331078804),(1524,11806208974137992675345),(1525,11946590341),(1527,1540282755446349903),(1528,123709756711065),(1529,972895731307806868),(1530,11806479192864883712025),(1531,1720444882482896927),(1532,9445818464106941358256),(1533,972865490711134343),(1534,55314591931494714113769496),(1535,140754468348077),(1536,657600871001948200),(1537,1720444884228038750),(1538,1724939137402593318),(1539,963857191877664901),(1540,77077544414117043620905126),(1541,117110270664837),(1542,968374535333118072),(1543,9408965501208202059959),(1544,896316943107244164),(1545,846777345394131064),(1546,1144046262788087982),(1547,1071984270166646959),(1548,972875386785570949),(1549,140200551743647),(1550,140754468831425),(1551,1153045214162165920),(1552,1153060609606516845),(1553,1139540462258389141),(1554,77379554463065167451390111),(1555,69520245214845787398537369),(1556,1153045214564884687),(1557,9445818456959444320409),(1558,1153027620096696465),(1559,16845865108),(1560,139103792021677),(1561,1040435979809603759),(1562,4464580488032411901977),(1563,1153054011731607728),(1564,1153054011731746992),(1565,1860056472676524126),(1566,1157564208629153856),(1567,75564874335441879278280861),(1568,1148524020133937318),(1569,12617588869),(1570,8855193843688987762712),(1571,76470978332270053733671060),(1572,138552693194873),(1573,16913170553),(1574,124257968619629),(1575,105014636109975),(1576,1153060609606951100),(1577,115461787683043720836161598),(1578,8302003195060381991048),(1579,8855473099851636269140),(1580,1148557008100139191),(1581,1044962122310688903),(1582,1153045214564884685),(1583,14942159953224739758086),(1584,972894631594852505),(1585,15235252388),(1586,129757942874276),(1587,15235055764),(1588,4464621008333759127584),(1589,118211795779737),(1590,9445881521095975510191),(1591,1067447680156934276),(1593,824256598411124871),(1594,1040432131183132807),(1595,7464555680224634095876149718294569),(1596,12617678981),(1597,549700692145356836058130727057),(1599,1153060605445644453),(1600,1157564200911634496),(1601,131403921899695),(1602,9445881522744773197999),(1603,12282355862),(1604,636378258548810373966470758430),(1605,8560329700476370092167),(1606,111225861386506744800010288),(1607,1148555358832672879),(1608,1080943079768596521),(1609,12282175621),(1610,140200014872726),(1611,720660063086346375),(1612,572004985794387999),(1613,140200686051478),(1614,8781650092015765151889),(1615,1153061709319479479),(1616,1148550412104114353),(1617,8855391997672062066729),(1618,6494006103054195196039),(1619,954848893111279751),(1620,12752183431),(1621,1035893892577042473),(1622,103371016826859039570509911),(1623,130857454854342),(1624,7969952822021810364549),(1625,140203907670182),(1626,1697892797807722528),(1627,1148550411030372524),(1628,4685864843627156733983),(1629,140200014766233),(1630,140754468642973),(1631,1085469776657350801),(1632,1153061709319749791),(1633,1914090321752154150),(1634,11437373174605322436639),(1636,453139858071396603970599354503),(1637,115461677079162465094197310),(1638,12617924741),(1639,3579051193653321211912),(1640,1153061709319749822),(1641,106115355779217),(1642,14647012062339038109700),(1643,1720444883154198590),(1644,123314603042287727034376258),(1645,7822126634316956991572),(1646,139104060145843),(1647,1130522268155822230),(1649,12986944727088862855199),(1650,1148513574035120285),(1651,1148557008704381135),(1652,11806425149670160670752),(1654,11437445244293988294681),(1655,1139531116677685405),(1656,972878135564640391),(1657,118208171581587),(1658,132506990731428),(1659,9445881521098123124919),(1660,4685909895569302077472),(1661,4685909893919564873760),(1662,1396149973036507155),(1663,118210453495967),(1664,140754468692125),(1665,725166955476254736),(1666,77078356066366433256800320),(1668,8043730788922128744580),(1669,869299739899117598),(1670,983009019136208714960300400665),(1671,10921089541962830520356),(1672,3210026233039891406868),(1673,37480611392548597035008028),(1674,1148557007630377119),(1675,13208337187766832390185),(1676,15571107973),(1677,15975389310328519335968),(1678,7969930302377627287687),(1679,139104395993276),(1680,1004420928095117432),(1681,1540278906014343187),(1682,981897982156210240),(1683,4827787959666002072814074915397640),(1684,1144034165945630846),(1685,7674638256169058181253),(1687,13208440776058102145091),(1688,65893984233300869403254917),(1689,6383334645262242160775),(1690,1148540514217484408),(1692,117112082825237),(1693,869283249304879120),(1694,1396185707164459033),(1695,117108659953817),(1696,227057674731582),(1697,106389641581193717604556832),(1698,7969961827575153287318),(1699,62870636590033325060661368),(1700,1720444882952527919),(1701,131404995559591),(1702,1153060609002537147),(1703,277330608654923736974124138512),(1704,72539681652918763341316112),(1705,1148557009375576286),(1707,139104261480615),(1708,1148550411030372535),(1709,9298127387684947132540),(1710,10330559509787811454981),(1711,139101174423716),(1712,9482446177196128600118),(1713,168797668150216573936684183442075429158916),(1714,1157493281471881280),(1715,1153060605445570708),(1716,210015244607582),(1718,69277554925632),(1719,1157494381789184064),(1720,1396149423549374502),(1721,1153060609002954983),(1722,10330568524683177787400),(1724,25389877308238377689071620),(1725,76167972019532010070442038),(1726,631425591586592153365460287678),(1727,127008023158934),(1728,9298118361793659191420),(1729,19932323944),(1730,10367538570177045381128),(1731,76473450488741795987046484),(1732,4464580475937112850464),(1733,7932955736241568268447),(1734,972895730300346391),(1735,1720444883154100286),(1736,11806208967541325561887),(1737,71939277558301698171330695),(1738,1540282755445891091),(1739,140204713058492),(1740,981902929958592644),(1741,76471568700152851159310493),(1742,14905446628855839596585),(1743,139102516445341),(1744,8892375605650314944687),(1745,981902380337037398),(1746,1148548762098712766),(1747,8486204919017993150497),(1748,207262103035926),(1749,972895731106373767),(1750,1724914395572043808),(1751,519972560299795235629690440237428496515116),(1752,11342110805),(1753,1589840494832894014),(1754,1139540459775164573),(1755,1860056469454905366),(1756,117110941868189),(1757,1000352269719158940293994381341),(1758,999917878961037335),(1759,14161313940),(1760,132505782591608),(1761,38387564236863727164506116),(1762,117111344242822),(1763,9372080983420290474079),(1764,56828817448465951339004082927465381904),(1765,117112082849926),(1766,12986944721041012031517),(1767,122408425186410819356295234),(1768,1265545583842869270),(1769,8228216247351033626654),(1770,12987070831177568362525),(1771,132504104681649),(1772,1139540463667675324),(1773,117107988676636),(1774,1080983771162443888),(1775,8276094662233603991440655548694560),(1776,2398355985748178763798),(1777,716156463525953590),(1778,14430150789),(1779,1040453574210543766),(1780,8560262142083242008711),(1781,70126220951332925597876358),(1782,8892375597402098376839),(1783,594281344819634416248090132616),(1784,38386973832963681350451225),(1785,972894631594852499),(1786,77380661420845722727334094),(1787,38387564200831634563792928),(1788,999917878961954951),(1789,118211661054084),(1791,1153061709319905485),(1792,72845455265533977341075596),(1794,959354691829022868),(1795,8227819874506785914912),(1796,7895918079571503816727),(1797,11474343210751126437896),(1799,1396151622303997977),(1800,1396172513696210991),(1801,1396172513024851975),(1802,1612345848116158543),(1803,7674638256168252850309),(1804,11806208974138261053457),(1805,6752310067930179379359),(1806,1148538315999994054),(1807,100616656593029),(1808,3088737),(1810,84628386433217747979804692),(1811,100616454529047),(1812,9445746397715736682656),(1813,871582328814543361366133309464),(1814,103374595031311085921034262),(1815,1035950524204638342),(1816,118757994471557),(1817,1139534413736181908),(1818,139105000104161),(1819,1148550411634352305),(1820,8191327264458147291289),(1821,1153060609606516909),(1822,140204712976577),(1823,972895727750684819),(1824,111225344855152483302244369),(1826,7969714103204348756103),(1827,972864940955279495),(1828,4103505915361204218941152340773624211686391849),(1829,279807698175895011507852148768),(1830,9408979015306290380975),(1831,1396163716931960851),(1832,1540282755446136863),(1833,972865490711117959),(1834,127556503502996),(1835,1153045214162182303),(1836,1153060609002578108),(1837,120410819035284),(1838,1153061709118160991),(1839,132506722255021),(1840,9297861653862831333392),(1841,16980287645),(1842,12986944724889504325663),(1843,5756068777312087449624),(1844,132506990731460),(1845,52896666541324006669254792),(1846,6752265023136403062824),(1847,14295646341),(1848,972895731307823254),(1849,14497259668),(1851,140204712665245),(1853,17114833137),(1854,11946664069),(1855,12953469101),(1856,7121298999747663880337),(1857,12544200348018799616005),(1858,1035925232349929606),(1859,69520245214845237038596230),(1860,544992733207773206),(1861,12282339485),(1862,4612122917624860639254),(1863,111225344855152482161532969),(1864,9408965504507206557855),(1865,1540278906014588953),(1866,1144031963700273247),(1867,4868350297556971909379098953154672),(1868,15503753385),(1869,108314513014918),(1870,1148541614736162970),(1871,10330613566177009647636),(1872,11806208971389683367967),(1873,8560329700476370673860),(1874,16174915748),(1875,12544222866020157857817),(1876,38387195238940657437827097),(1877,140204713017569),(1878,9445881516150320775343),(1879,12987016787982039638033),(1880,111225344855152481020543023),(1881,1945624865596563550),(1882,981901280825409620),(1883,33615920458638320246121313551471489049890415575084),(1884,1153060609606541486),(1885,118761551274117),(1886,127005875314838),(1887,117109935079577),(1888,14295908500),(1889,9371954918370355814558),(1890,1950128462002315286),(1891,1135039063399170237),(1892,103366039601285),(1893,1540300897387798553),(1895,1148545463832297679),(1897,111225344864159681416273961),(1898,139104999809212),(1899,127557644222597),(1900,14430150809),(1901,539803820480350808250998997125),(1903,9445881516150522241214),(1904,77078356034831889075798044),(1906,1540284404713676831),(1907,1044962122311000199),(1909,1720444884026400823),(1911,1697904892972556313),(1912,138552827387990),(1913,123709689569415),(1914,711654512695975969),(1915,1013429776952729733),(1916,981897982155816976),(1917,9408965508355497320620),(1919,129757943079076),(1920,972895731106570390),(1922,314466089898014497342797111321),(1923,7969709596305985274001),(1925,71939646596761015184359593),(1926,11843246591219194896409),(1927,12986944728738600329247),(1928,11806208975237504303121),(1929,14093884491596093202487),(1930,999917878962176135),(1931,11806353092075787255839),(1932,2547999),(1933,123709488275652),(1934,2576128490155799620174094575067180),(1935,8191322758108935348359),(1936,1139543212446990500),(1938,1153045214161264721),(1940,140754468872385),(1941,14093884491596093464663),(1942,118211795894468),(1943,972870438983245974),(1944,1761493),(1945,12282306708),(1946,14430150861),(1947,9408663734191356371094),(1948,27649843304),(1949,140754468626620),(1950,139104396099809),(1951,12282282134),(1952,61147003104704681136571173945312116802),(1953,8523395679932774531204),(1954,75564874335441879278280851),(1955,1720444884026613847),(1956,12617998500),(1958,5192893616968946864282996160725188),(1960,68010268423848631332905102),(1961,32702281216349055335019047576339806516242026922007),(1962,981897982155882520),(1963,855784545857036423),(1964,1396163717401862169),(1965,1860034479021023257),(1966,3763487110841554223108),(1967,5756073271013224464412),(1968,959359640101134484),(1969,720660063086346385),(1970,9408852905718818726041),(1972,1540300898059345942),(1974,14905446628856175190060),(1975,9408979010355669123247),(1976,1135026966690889852),(1977,140754468946093),(1978,6493907013966452818001),(1979,4464580457792821968916),(1980,12953510057),(1981,124808865546388),(1982,1585320401457225760),(1984,139101174423721),(1985,1135030815786934396),(1989,572004985794191385),(1990,59243416400319521383055493),(1991,1144038015041675390),(1992,95668518756505),(1995,1008926177124515936),(1996,262470492037476332790507159556),(1998,116558434082840),(2000,999917878961954963),(2002,1035947774888738918),(2003,116010960257179),(2004,968389931113570457),(2007,119687567288493311217205314),(2008,188029843726358),(2009,132504305868948),(2010,106390084249006641368277023),(2011,14295441541),(2012,972894631460651141),(2013,117112082825349),(2014,1860034478551121945),(2015,4138077076589425978151056727736452),(2016,15089828501747556081668),(2017,869298644213637287),(2018,1085464278562291876),(2019,132504305901737),(2021,8892375605650314879142),(2022,981897982156013608),(2023,1139534413736255648),(2024,972865490711109768),(2026,1396172513494884393),(2027,831924723608170158328480210953),(2028,10330316306611169271816),(2029,1148557009375445151),(2033,1035932380182200488),(2036,89464975227449398050234376),(2037,1044942874816946247),(2038,5756032705080064180249),(2039,1139543210030604452),(2040,139103791554696),(2042,7969952794534355206277),(2043,1540282755446136851),(2045,725163654659670032),(2046,12617965737),(2047,9408663734191960457385),(2048,4685896368825487982624),(2049,534850246823776878918754173062),(2050,12752183319),(2051,9408699765737355714708),(2052,1540287703248461831),(2053,53199193144132843315757192),(2054,11806353092076257017881),(2055,132503634845865),(2056,8892168405978568753288),(2057,1697926886091186270),(2060,38387859353261304466300969),(2062,105015642783903),(2064,8215069155850231684807248299835396),(2066,1720444883556900943),(2067,1085498367919128721),(2068,1013431976445870225),(2069,981897982155915292),(2070,4686017992406525075550),(2071,9408979020799418794012),(2073,11437373169105750794247),(2075,8744801638765108428936),(2076,1153045214564450449),(2077,14905541226988472623148),(2078,684629065969401880),(2079,129757942800548),(2080,9445818464106471358633),(2082,9334876752948245987392),(2083,7121145855365939118108),(2084,12953395336),(2085,1013410532210974855),(2086,8264965591174996852832),(2087,15089819494548301324294),(2088,1720444884227702831),(2089,9334912789442853150879),(2093,824246153117728888),(2094,702645112807268373),(2095,623994323909180582197724250245),(2097,139650258878612),(2098,1148522920622235813),(2099,7822243731756700311687),(2100,594283460661206683532781674650),(2101,1544804498760589406),(2104,1085463728806461576),(2105,3579082729298489434143),(2109,1013432525396369528),(2110,752181411314696312),(2111,68009751991577410062631048),(2113,16979927193),(2115,103365771337876),(2117,11806425149670294937632),(2118,138553498271829),(2119,9408965499558397722799),(2120,111225344864159680141066285),(2123,111225861422538290866479152),(2124,2150158273491163044391430960373764),(2125,13577744987886713667688),(2126,5172633491494854327299237135769750),(2128,12986944727638753157151),(2129,1035927981732978822),(2130,9297983259302731743356),(2132,13577744987886713684072),(2133,12987016787981905371153),(2134,2150098845719631791801134055735300),(2135,6752310067929776644246),(2137,68010120926460533521105029),(2138,9445818463007429730480),(2139,1148541614534697119),(2140,10330568530181138620436),(2141,1044949475913162761),(2142,262474421489161483201370275844),(2149,1148545463831945391),(2150,111225344855152483302383633),(2158,139101979517073),(2159,10330613552982870097937),(2160,34155733495824480477544465),(2163,4685864824934183936020),(2164,77077249176143168443449368),(2165,130307765797012),(2166,140754468946125),(2167,8560221604188903317640),(2169,1153061709319774367),(2172,8560226112736332939399),(2173,1130507972356915350),(2174,139104060465340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x289c44c86a70471 0x1cdc39689310fd2 0x8e62ed80db1232 0x8e611c8e631175) (w 0x1b3424982510fb5 0x117c2298641063e 0x202c7a3853f0ce6 0x13b4513889d0d4a)) (q (w 0x16644b585e10bc6 0x197c6b28d6f12b2 0x437c86a30e6e 0x1e1411c85db01b6) (w 0x28844fc88510f4e 0x1ba44278a6f108e 0x1a9e65688908d4b 0x1f823edccad10f1))) (q (q (w 0x1fa629f85410092 0x3fd44074803a05a 0x159450580891c8e 0x1cb474a8891044a) (w 0x256439689d0902b 0x217c85e87e895cf 0x15045298d6d0256 0x21443c286f90a7e)) (q (w 0x17842bf884713f2 0x1fa6374884f14de 0x13bc3f48d691005 0x17842f187bd0afe) (w 0x21443c286f91492 0x29bc4238a2113f2 0x1ef651386e9109e 0x3c403282c51eb9)))) (q (q (q (w 0x3f042a1816d02e2 0x1e1442f884713f2 0xb1624e806590a2 0x68c4c28c591299) (w 0x16445298ae7058a 0x1ef42c785990b2e 0x1ef637486f9144e 0x1a9e3ed872d0d4d)) (q (w 0x3540f3819519a5 0x34a440780b700ea 0x23dc685811d13e6 0x4dc1e08d3b21ba) (w 0x22d446b88910262 0x2bb205bc1250e5a 0x24cc2e680b11a06 0x4c409b8d2511be))) (q (q (w 0x21e444e88bf21ba 0x49435380b70e82 0x13dc405856b0a82 0x1be46b78ae709de) (w 0x13b452485db0002 0x44c1188e0483cf 0x4dc6dc8d608d4f 0x1be446886a7115e)) (q (w 0x44c46546a7824a 0x159424785390c6e 0x343c24947db88a6 0x114c450863704a2) (w 0x9e403482a68fd3 0x1fa445481371f82 0x119c3cd87e70fb6 0x1a9c60186ab0ca2))))) (q (q (q (q (w 0x150417d845f0092 0x202c66b8f470a7e 0x1c3c6b4896b0e82 0x17842f184ed03ce) (w 0x1e9c00086f91492 0x211c51089f910a2 0x1ef4374884f14de 0x176c06d82390d4a)) (q (w 0x22fc17b88de83cf 0x13dc40a8ffb04f3 0x59444f858d0bca 0x16442cb80010a76) (w 0x2b9c37c8d6f0b36 0xcd458b46518b32 0x2c403a80ef01aa 0x2dc694880f02da))) (q (q (w 0x224427690dd023a 0x27cc2c690ab0bca 0x26141e08a83043e 0x1cb445a88d71d2a) (w 0x1e14000853b0df2 0x163c4278a6f10a2 0x2de2c885970b32 0x2c5c06a83031939)) (q (w 0x150c077806308be 0x21443c2816d02e2 0x1a9e058884713f2 0x4dc0f787191911) (w 0x349405886a7024a 0x21e468184ed21ba 0x163454190ab0bca 0x1d0444e88bf11be)))) (q (q (q (w 0x2b9c32880b7129a 0x165c2c8859b1ade 0x1ef40f3858f0b32 0x36c00086f90d4a) (w 0x213c53782390bb6 0xbdc74a40b78dd2 0x44c29c41e791ae 0x299c45f84530ca3)) (q (w 0x14ec7fd81e70e5a 0x79e2cd85990002 0x34a4407846d1939 0x2a0c69d8d3113e6) (w 0x235c74a8c770782 0x16642c7853b0e5a 0x140435346a58b36 0x340c09b8ee10d4f))) (q (q (w 0x237c43c8c891506 0x1a943a0889d117e 0xc4c194867303ce 0x179425f86b90d62) (w 0x35bc35184f3037e 0x3df42c785990b36 0x29bc41f80b70966 0x1be4374884f109a)) (q (w 0x2de11c85db01b6 0x1cdc32f843912ad 0x10e674b8aba83cf 0x30c421c829d1289) (w 0x17d462283bb1a32 0x79c4ae8b79144e 0x18c43178d6f0b32 0x1be411c80b70c52)))))) (q (q (q (q (q (w 0x1eba05bc5db01b6 0x140469442398226 0x1594328429d8a16 0x1b6c301443988a6) (w 0x1a962cc8c3a8ca3 0x10b403a909b167d 0x3d5238cc10d10a6 0x396c7338af10a02)) (q (w 0x28d432b8719158e 0x17f436583bb014a 0x228431b826504c6 0x114c35288a90bea) (w 0x22bc44c88b5112a 0x6ac10581f91cce 0x1cdc39681f30df2 0x3c09288ac8e33))) (q (q (w 0x146c1fb83350a82 0x1d408f8537162e 0x27cc86e881b07ef 0xf04478888b023a) (w 0x23442cc81ff042a 0x7cc37c8d6f115e 0x114c2ed80db0e6e 0x43741fb880e8f5f)) (q (w 0x23dc448811d13e6 0x235c0ff82150782 0x36c39681f3116a 0x226a1fbc4530bb6) (w 0x7fc5a988931b72 0x376c1af87b88f7b 0x287c8238a35117a 0x30ec6d388a104c6)))) (q (q (q (w 0x1ef437c8893116e 0x214c7738c468f73 0x18dc1328263023e 0x22a44f985f51142) (w 0x281449f47db912a 0x292c22f8c471082 0x19b42fc8265026e 0x1c2c1b485410a7e)) (q (w 0x3dec36b86df0a3a 0x1f6c08f8db90a6e 0x7cc3dc83c10d4a 0x1ebc1fb87bd08a6) (w 0x1e9c426883f0e32 0x289c2ed80db10a2 0x2dc374884713f2 0xcd431b869a87ef))) (q (q (w 0x11b406a8493193a 0x34a440780b100ea 0x27cc14e90dd023a 0x8541e08a831122) (w 0x166474a88b511ae 0x1c6422983f70b1e 0x36c29d872d0e6e 0x211c05b81f30bb6)) (q (w 0x213441f88510f4e 0x38021fbca270dd2 0x3dec1da870b0392 0x2e5a0e4c5fd0daa) (w 0x289c1fb889d1cc6 0x2adc22143f7816e 0x47c29b8c470a36 0x34644e5810313e6))))) (q (q (q (q (w 0x7fc36583bb1862 0x114c62285f50416 0x1cdc0608a2716f2 0x18a40f985db01b6) (w 0x18bc0f3895c8207 0x18a408189190c62 0x176c06d80b707ee 0x40e1348680816f)) (q (w 0x79e2c8857f0bc1 0x1e341fbc82f1d61 0x13bc20e83a3073e 0x1f641938c6919b2) (w 0x178c426883f10a2 0x1ba44278a6f1efa 0xe8c1fb89288d03 0x21bc723801287ef))) (q (q (w 0x3edc29c8113116e 0x1a6e505856508a6 0x2db222ec45d1131 0x271424e8d511f82) (w 0x22bc42f8bef0d4b 0x79c42887851256 0x27e45248f7d0bc6 0x1ba44278a6f108e)) (q (w 0x270c26a81e48e33 0x26bc2fe8ac30bea 0x1ca432f864108ba 0x3df452484530e32) (w 0x27e42ed80db0bc6 0x289c4238a2115be 0x1ba44278a6f03ce 0x165c16241e5816e)))) (q (q (q (w 0x117c29e80608e33 0x184408186148f5f 0x13b403288390f5e 0x270c38c85890bca) (w 0x22d44e885fd0bea 0x197c320845d130a 0x2b7c42887850e52 0x213c53781e7108e)) (q (w 0x19637485970b32 0x1ba44e289790589 0x2ccc875870a8207 0x3b0428d8ddd01fe) (w 0x14f43d7843b01de 0x166c47888af08a6 0x2dc20887410dd6 0x1742162c5db01b6))) (q (q (w 0x2f34339861704ce 0x3a4c2a18945024a 0x211c56f89f9058a 0x1bac2cd88f10b1e) (w 0x21443c284110e82 0x16242f284ed0966 0x19449588af0206 0x176c06d8a2708a6)) (q (w 0x2dc0f381e50b2e 0xb16374884f14de 0x3774164851b03c5 0x18dc7488ecf04c6) (w 0xb144de85f51142 0x23c437581030966 0x1943a0892b115e 0x163c2cb859b08a6))))))) (q (q (q (q (q (q (w 0x10442ed80db03ca 0x213c53781e7144e 0x358a032c0b70dd2 0x10ec0b885450086) (w 0x290c1c581b91f82 0xc6c19189291546 0x226466c87e5090e 0x1e143ec86f9124e)) (q (w 0x79c426883f10a2 0x211c4fc8a49037e 0x29bc2f184ef0bc2 0x1a02021c6e9109e) (w 0x1be4524804313ee 0x213441f884713f2 0x1ba44278a6f03ce 0x8f448b40438d46))) (q (q (w 0x19cc18d8bcd1252 0x1be42f28f410a8e 0x213441f88510fb2 0x246c49387e50dd6) (w 0x1ba44278a6f037e 0x2a8c0498a428207 0x1e3c18d83231252 0x1ea43b587e510a2)) (q (w 0x1ba44278a6f037e 0x36241fb900c8127 0x1f9408185dd0126 0x246c493889911b6) (w 0x6fc42887d90df2 0x213c53786eb0576 0x163c374884d107e 0x352c3f489708207)))) (q (q (q (w 0x4943398f370c22 0x23842a18bcd06a6 0x13b475b843d0346 0xe741d1839f152a) (w 0x27dc1938c69083a 0x163c2cb859b0206 0x6fc3a086eb0086 0x1be40f380650d46)) (q (w 0x2dc20885db01b6 0x27e442887a70fb2 0x213c537884715be 0x289c374884d107e) (w 0x17d415583848087 0x17f436684930dba 0x49422f84530c82 0x150429f83cd0ce6))) (q (q (w 0x202c48b8cd71e8e 0x197c49884891526 0x249c44c892b0e52 0x176c06d80010df2) (w 0x13b44fc8a491442 0x3dec1b0870a80cb 0x40e18f85fd0daa 0x6e632f84530c82)) (q (w 0x2641ce8c91083d 0x116433584cb0e16 0x25141da80ff1bba 0x16942a088f1026e) (w 0x1bac5f7880b0ad6 0x1d0446889c5115e 0x437c80650372 0x1f6420885db01b6))))) (q (q (q (q (w 0x3df40218a2710a2 0x178442389f91492 0x29bc2f184ed016e 0x21d2032c6e9109e) (w 0x27e405b88990b4e 0x1a8c0218a27108e 0x29bc2f1806509ee 0x1b20dcc6e9109e)) (q (w 0xa8c00d82d10ece 0x1fa4454860f054e 0x271c012401b88be 0x112416a82d100d2) (w 0x1f1c3ef875d0e92 0x1694095813707d2 0x12435982fb0036 0x1c2c2a0853f0cae))) (q (q (w 0x1074405839d070e 0x6e4193895b18d2 0x13bc3a0870f0dd6 0x13b403286a309ee) (w 0x17842f18f7d1492 0x176c06d80010df2 0x1e9c3ec80b70822 0x29bc42389f910a2)) (q (w 0x1ba4426883f109e 0x245a00dc043144e 0x49409b81ef080e 0x43747e680b10d4e) (w 0x8742c78a830dd2 0x1ca449582bb10ea 0x2f6445d88db0dd6 0x176c06d853b1132)))) (q (q (q (w 0x1ba4426883f016e 0x6c2cd8043144e 0x12608f8f7a804b 0x114c32080658bfa) (w 0x1664394865f11ae 0xc944e390de80db 0x1fd42f284fb0d4a 0x27144bc87a90b1a)) (q (w 0x222c10e86a68373 0x796428878516da 0x4dc4a280ff0769 0x6e42598ddd03ca) (w 0x22bc47886eb1506 0x1be4036874111a2 0x1e1420885db0002 0x213c53788510f4e))) (q (q (w 0x16442cb858f0dd2 0x9b4341406d8b36 0x20dc1f482a30d66 0xae416882d70f96) (w 0xe1c75b8cd90fca 0x19b463d41b989e6 0x2d8c2a1870b024a 0x68c46088e110f6)) (q (w 0x2a5415d81b9087a 0x1d0420e839d0dd6 0x1a8c193895b18d2 0x16442cd802500da) (w 0x6c2c785990b2e 0x36c37c8a270086 0x1f6405b84110bb6 0x211c4fc88510f4e)))))) (q (q (q (q (q (w 0x6e374884d107e 0x86410882050d35 0x226a012c0b70036 0x114c32085130392) (w 0x1ca432f88b5027a 0x7cc37488470d46 0x224c10c886d162a 0x3d52021c2170422)) (q (w 0x3b0458b851b01fe 0x1d0408f90dd0dd6 0x2c54449886d0086 0x10442ed80db004a) (w 0x6c10c8211042e 0x40740ec401b816e 0x249475489171cda 0x17f413282630bea))) (q (q (w 0x3e2c46d8453063e 0x18a405b88991262 0x36c3948a270036 0x135a012c65f0bb6) (w 0x232c4dc849b0912 0x17d407e89711152 0x18bc31484530bfa 0x6c05b80250272)) (q (w 0x36c39486a3144e 0x192012c65f0bb6 0x18a432f802508a6 0xd7c76040258036) (w 0x146c68440438dc2 0x3b3c68c80430a3a 0x1bac2fa88a10d96 0x94060874116f2)))) (q (q (q (w 0x2dc20885db01b6 0x336200dc01b0c52 0x962f185e10afe 0x3d1a032c11716ad) (w 0x51c009406d8cea 0x2c34425842c816f 0x378a07ec347010e 0x3d8446e8189022e)) (q (w 0x22f453f81f9011a 0x45c3f8413d83e6 0x2347b08cf11fa2 0x22da0dcca671266) (w 0xbdc45e41c98472 0x5242b28f2e83b3 0xf5484541d983b2 0x7963f2823d1252))) (q (q (w 0x3edc56d8147030d 0x5942d48aa10aca 0x23448681868473 0x83c6e442ab8aca) (w 0x211c4fc821103f2 0x191424c42b98dd2 0xb162298565011a 0xb5600d85e309da)) (q (w 0xbde374884f14de 0xe2e21683cd1a81 0x417b84290571 0x2dc51b42b98036) (w 0x1594505808d1f6e 0x40aa05bc1c90872 0xb142858a410a02 0x10e443784530aca))))) (q (q (q (q (w 0x2dc13c821907d3 0xae416a81f31ca2 0x29bc42389f90036 0x21f213cc6e9109e) (w 0x1ff408b810701fa 0x291415583f30292 0x6e421581650a76 0x7e4107813d0002)) (q (w 0x40f985db0356 0x2dc10183e881fb 0x7cc00081b901fa 0x8440ec81c8816f) (w 0xbdc0f980b7040a 0x1ba442389f904f2 0x46405040b78036 0x4f6494823c81fb))) (q (q (w 0x71439241b98fca 0x76671086e88393 0x80e46e8c5911bd 0x237407e83531edd) (w 0xa5c21487f8841f 0x334211ec1650036 0xe7420c8279879a 0x6e2155c7291b2e)) (q (w 0x398c17688b7037e 0x227c47680fd11e2 0x88c7b040fd82ca 0x7920dcc8870232) (w 0x3fec7b042b9837e 0xaec0dc82b91512 0x415580fd0472 0x163c0b2889f0036)))) (q (q (q (w 0x2dc2cd85910b2e 0x29bc42887d90dd6 0x1ba4426883f109e 0x2a247b040fd847a) (w 0x8f407e81f30422 0x3d8207ec01b0002 0x89451b8fd100ca 0x41c2032c08d0aca)) (q (w 0xae440789d904b6 0x1f645378141028e 0x214442780a1030e 0x235c1088a9f0dd2) (w 0x23403289631a7e 0x3f474a89d10aca 0x227c00d80010a76 0x16442cb859902ca))) (q (q (w 0x1b7c5ea4065816e 0x61c6f1845518c2 0x83c2b2808d0232 0x2dc2cd858f0036) (w 0x2a7c0c340fd80ca 0x252c2b2808d0292 0x166403280fd1d2a 0x6c000853b016e)) (q (w 0x82c73b88b680cb 0x163205bc89511be 0x256207ec6b1097e 0x15fc6b141b99566) (w 0x17847be8545099e 0x13d46e6420f8bc6 0x1d94037820f1f5e 0x64078874b0e92)))))))) (q (q (q (q (q (q (q (w 0x1bc2528ad480df 0x5c407790330372 0x68c14b86f902da 0x21ba0dcc13706da) (w 0x1cb473b8433068e 0x47c56a420f87f6 0x129405b820f117e 0x7cc10581ff042a)) (q (w 0x1e144fc8a6f0372 0x2144423884f0ebe 0x6c37c8a530dd2 0x43a205bc70f00ca) (w 0x1ca46ff8fdb0c12 0x68c0f382b88373 0xf1c56a420f86da 0x224c11ec11f0473))) (q (q (w 0x13bc107c20f0557 0x6c2f181b9115e 0x213c53788510fb2 0x211c4b788951156) (w 0x6e603280b70dd2 0x165c7ed820f115d 0x22ac44a81b90b1e 0x25bc42887d90036)) (q (w 0x1ba44278a6f108e 0x36220dcc065016e 0x143b181b5018a 0x68c7fb85e30bc2) (w 0x29bc42389f906da 0x31600c86e9109e 0x1be40378e7b1389 0x211c4fc801b052e)))) (q (q (q (w 0x1e140b8884f14de 0x32f2107c6e910a2 0xb5647888b70e52 0xbde3948cbd205d) (w 0xb5417b823911a1 0x3bc4b781a3041e 0x5c4423875f2066 0x1ba442887851d3e)) (q (w 0x2dc1b681b9026e 0x3c43b1420f8036 0x3f42f242d58032 0x213441f884f14de) (w 0x233464788d901fb 0x1467e83cd0472 0x164410782bb05aa 0x64062858f0b2e))) (q (q (w 0x3a7c0b880ef2066 0x437c81b9026e 0x1bac0d1801b052e 0x20fc42887850ebe) (w 0xdb405b86e9109a 0x85c10882aa818b 0x19400d80b7018a 0x31639b8706816f)) (q (w 0x8a40dcc3470715 0x29bc1dd80c51c56 0x2d4c423884f112a 0x166444e801b0dd2) (w 0x83e03280b7116a 0x235a155c08b2091 0x27444b1806f039a 0x40cc2a085991d2a))))) (q (q (q (q (w 0x29bc0b6817101de 0x213c3af878513f2 0x4dc3748851108e 0xa5c29d86f9041e) (w 0x2dc1b681a30036 0x398c0dc8e66839b 0x6c37488470776 0x166444e81cd03e6)) (q (w 0x6e603280b7116a 0x9dc23387e30f35 0x1ba450b8846841f 0x35217bc1b905ab) (w 0x203c03980a9053a 0x27cc5418347023a 0x258c46b88910782 0xbdc2c785991d2a))) (q (q (w 0x7cc0dc820b042a 0x2dc00d853b039a 0x22a431c81ae8373 0x1f0438b853f0c1e) (w 0x6c45a859907b2 0x211c51089f9016e 0x6be03281b90dd2 0x40cc037823911ad)) (q (w 0x2a4c0b880ef13a2 0x6bc10b81371d3e 0x1d7c3c289f914de 0x1ba44288847109e) (w 0xdb40d180b70372 0x1be00d82970df2 0x226c00d8f811139 0x124a05bc06500de)))) (q (q (q (w 0x3fc20d7c64508a6 0x3ffc59941b98c8a 0x3ff40e6c353078a 0x19444d801b0473) (w 0x434429429d80de 0x9742298fee85ef 0x22bc1e0c01b0717 0xf3451443e980ca)) (q (w 0xfde04581b887e7 0x10a633a8b8310da 0x22a4215c2830999 0x22d41f486a30852) (w 0x226c00d8353053a 0x2de05b806f00ca 0x302c5fe8f5705ed 0x166c45a8895080e))) (q (q (w 0x6c37c80b70b32 0x2de03780651136 0x5ba14ec08b035d 0x79c3ad87e51a92) (w 0x292451088510fb2 0x29bc7be884713f2 0x5be24486e9109e 0x101c30886eb191d)) (q (w 0x10f40d1898511c2 0x3f40df8f4085ef 0x213c53785910b2e 0x3f6374884d107e) (w 0x8e44998b311289 0x23c453d894487d3 0x150409281311cf6 0x1bc374884713f2)))))) (q (q (q (q (q (w 0x8e44994429816e 0x10f603d90488873 0x48408684351082 0x6c29d8ab30776) (w 0x185a224c06f00ca 0xc6c0d7827508be 0x942a3879d0d56 0x17844238adf052e)) (q (w 0x22c2f184ef09da 0x213441f82bb10ee 0x9d6374884f14de 0x9d411ec23d1179) (w 0x150409a84290dd6 0x10e4374884713f2 0x2dc00d806f0892 0x321c0118c9484eb))) (q (q (w 0x27e42a0812504ea 0x8e00d86e9108e 0xd4c1be906516ed 0x8c4a0864d039a) (w 0x6c374884715be 0x1d341a5402380de 0x32f412283bb0cce 0x35841dd80c5151e)) (q (w 0x176c37c8933128a 0x31603780650036 0xeec1df87371555 0x4c400f88de84eb) (w 0x9747e2401f824a 0xecc599900f04f6 0x257218dc01b1ffa 0x31400d831b1f02)))) (q (q (q (w 0x2d941558876818b 0x30ec40842ab9266 0x1bc00d894b0556 0x6a155c023018a) (w 0xfdc43c431b9f02 0x3142f184f70636 0x258a18dc2ab0036 0xc6c4088c3b1f02)) (q (w 0x8c00d80c50556 0x252c0b7823c818b 0x211c51089af00de 0x6c01180c50dd2) (w 0x2b2c599423d816e 0xaae1ce8a43079a 0x300c11e431b9ffa 0x2f8c092831b1296))) (q (q (w 0x31437488471442 0x2dc037801b0046 0x1cb46858cd08047 0x101c0868be0818b) (w 0x3144998c0b208a 0x43440740c58406 0x258c60590450ffa 0x163c0628e951296)) (q (w 0x177464780fc818b 0x362445e84090126 0x1be41ce83c71666 0x16442cb858f0002) (w 0x20fc15d88dd1282 0x166c06286e9109a 0x251405b853b0b32 0x1bc37580231cf6))))) (q (q (q (q (w 0x191458840938036 0x14f40df8f5281fb 0x3bc08f816d117a 0x24c07e86dd06d2) (w 0x250473d894504ba 0x2b7c4288785052e 0x1ba44278a6f108e 0x2dc00d806f0046)) (q (w 0x95c5b98a0c8127 0x73455d8b7701de 0x1e14049820386a6 0x2dc00d86e910a2) (w 0x8f60a9826a8127 0x3a544a58c0b0636 0x16642cd80c50126 0x1bc00d853b0046))) (q (q (w 0x163c17b4023816e 0x2b7c5248ee51002 0x8c374884713f2 0x24e12e88a08047) (w 0x8c037801b127e 0x9ae13a89bc818b 0x7e092801f1d7a 0x258a135c26b12ad)) (q (w 0xa0c255837d07e6 0x1bc1f4801f04d6 0xd4c00d8023016e 0x9ae566837c803f) (w 0x2ddc4ab8bdf04ae 0xd4c14b81cd086a 0x8c7c0895684eb 0x1a8c13a842b0036)))) (q (q (q (w 0x1bc032853b003e 0x7e1a9801b0046 0x26f475e812517c5 0x7360e68d9680cb) (w 0x3af4465816f1385 0x7344d78be3024a 0x1ba44238a2100ca 0x21443c2820280cb)) (q (w 0x1e7c384416f8dd2 0x49475e82ab1386 0x1a8c0b7874117c6 0x1ba44238a2100ca) (w 0x2dc2ed801f0822 0x6c0628e630046 0x270c11e8ebc803f 0x7c2cc816f1d2a))) (q (q (w 0x6c29d80c51816 0x10b200fc023016e 0xd1c4208d33146a 0x237443b811d13e6) (w 0x6c49988bd16ea 0x82c10b81f300de 0x2dc00f821503fe 0x22dc3fe8dda8047)) (q (w 0x12947318abb172e 0x85c10581ff0046 0x7e00d80b7003e 0x3f2011c453063d) (w 0x19612e83bb18c6 0x255a037c62b12ba 0x6c049806f00ca 0x83a037c3c1003e))))))) (q (q (q (q (q (q (w 0xddc2a183d50096 0x2de4fc880506ea 0x316454862b115d 0x27e43b0860d0a89) (w 0x1dec69c8e9e82df 0x80e09b816f039b 0x1dec40289f91c59 0x33043818368841f)) (q (w 0x3a7c4ec823d81de 0x166c478820f0b32 0x181431582030b1e 0x1b6c36e862908a6) (w 0x3f484180c5026e 0x80e00f801b04ba 0x73609b8a170399 0x270a05bc0b70ef5))) (q (q (w 0x2dc2cc8e9f047a 0x163c2cb859b11d6 0x31409b8203039a 0x181436e86db2106) (w 0x18a414b845301fa 0x228400d825d003e 0x278a05bc01b04ba 0xf0403780b70126)) (q (w 0x29da037c01f0036 0x136c23e800f161e 0x2341628a41092a 0x110a05bc4530aca) (w 0x3a542a040c58016 0x6c2298528839b 0x6e037801f0c52 0xc6420f8c5f159d)))) (q (q (q (w 0x1e143ec820902e6 0x2c2a00fc6e910a2 0x47c32f84530c82 0x25b400f806f9192) (w 0x229c40f8923135a 0x80e00d80db187a 0x317c3a8812b02d9 0xc6420f83d31b3a)) (q (w 0x21443c287d90412 0x1a4037820f8dd2 0x248c4d6896d0406 0x36c40f8c3d114e) (w 0x19046ec406f8036 0x1bc1ce865f08a6 0x9bc128802280df 0x8e37488510f4e))) (q (q (w 0x1ba101c7511251 0x6c49188a70046 0x6c4d58021144e 0x114c3208f4c8043) (w 0x1cd42b0850f0cbe 0x1072010c53b0042 0x2fc4692402383fa 0x1be755866b141e)) (q (w 0x13e420f80c30551 0x20bc3fb82d705a6 0x3b4c25c84d10f56 0x288441f8f47212e) (w 0x21343ec87a713f2 0xc9c3748851108e 0x317c49440c38cea 0x114c1dd88f8847b))))) (q (q (q (q (w 0x248c2b089190e72 0x7141de42758036 0x8ac0d641c58e56 0x19ac84b8fcd164a) (w 0x7144988c230cae 0x290407790b911b6 0x9d422981bd17ae 0x21444268785107e)) (q (w 0x158451388990dd2 0x30400d89231256 0x6c17841ad8042 0x1fdc7eb82a8838b) (w 0x134441787ab05a6 0x1e9c84b86b70972 0x213441f89f910a2 0x211c51086751e8e))) (q (q (w 0x4dc33d42758dd2 0x220c1148649127a 0x23a413a83130652 0x1be44aa8c811d96) (w 0x27e400d89ad12da 0x2e1a155c6e9108e 0x9bc54e42c58a36 0x1e4c77d82550b1e)) (q (w 0x105c49487ad127a 0x19b435986730cee 0xe7c1d1870b0cae 0x82442f841f073a) (w 0x1e143ec89ad12da 0x213441f88510f4e 0xb4e37583270dd2 0x3e5c03184ed21f1)))) (q (q (q (w 0x146c22182a91d1e 0x17e432b866b0a3a 0x1c2c760825104ca 0x23241e3811f1b3e) (w 0xc9c3a086eb05a6 0x26c406d82ab0822 0x20fc42887a70036 0x114c06086e9109a)) (q (w 0x7160d68021038a 0x20fc8098f250d6d 0x123a155c675109a 0x298a169c49900a6) (w 0xbde4ae82f18e72 0x1be528806f1139 0x258c45a88ff1a51 0xaae15586e88637))) (q (q (w 0x1ac4276824f0bd1 0x211c4268a21107e 0xc6c127c6750dd2 0x1c1432b866b00de) (w 0x15842298a410182 0x1be17b81bd0dae 0x1bc39c8a271139 0xbde531895c80df)) (q (w 0x29446828c291a49 0x19ac2b084531482 0xc6e0de86d70e0a 0xc6c127839912c5) (w 0x304382865705ee 0x93e0de86d70ac2 0x8ac2f5858f1875 0x237c19488790a22)))))) (q (q (q (q (q (w 0x25644ae8ecb04ea 0x93c39c8c81129a 0x1bc374884713f2 0x1584060801b0df2) (w 0x93e55088ae80df 0x289c7aa85bb1851 0x19ac2b084531482 0xbde0de86d70e0a)) (q (w 0xbdc18dca9f1169 0x412783270556 0x1bc2b08bd70182 0xaae0e28021035a) (w 0xbde6ee8e5711e1 0xbdc1938b010be5 0x1f643c2883f2172 0xaac3748851109a))) (q (q (w 0x23e4382839d0cd6 0x15842298a410182 0x2f5c07781bd0dae 0x840d681c500de) (w 0x93e1278bd68557 0xc6c51388ab0185 0x437c889f049e 0x1bc5eb80c10036)) (q (w 0xa1c0ac83848187 0x3aec1da881b0806 0x4ac101820e849f 0x82421d885f062a) (w 0x2c1c4a2824f11a2 0x1f644bc89d911e2 0x21443c290b9017a 0x1ba4426883f13ee)))) (q (q (q (w 0x80e6978274817b 0x19cc23685bd1b25 0x203c359800f041f 0x308c09086570cd6) (w 0xc9c1018f8f11ee 0x20fc85c89f7017a 0x211c426878515be 0x1cac06186e910a2)) (q (w 0x1474077806f0556 0x2f5c52086d70dbe 0x7142b08453037a 0x6c37c80c1035a) (w 0xbc44d5406f8042 0x83a05ec01b00de 0x110c3598fa51de6 0x308c09086570cd6))) (q (q (w 0x1e1441f90b911d6 0x22a43748851109a 0x2f44ab8327144e 0x2f5c520851d01de) (w 0x26f42b08453037a 0x1bc4d58b79124a 0x36da010c01b0042 0x1954777406f8276)) (q (w 0x21443af813707b2 0x28205ec8471442 0x413442a8acb021a 0x2a050cc0b1eae) (w 0x414a060c4ff0a12 0x1512050c0a10806 0x4f2061c13508c6 0x6b6104843b18be))))) (q (q (q (q (w 0x2da0e2c2372051 0x6c01088a70c8a 0x1b6c07e40b78a76 0x2dc101c25d037a) (w 0x1944aa40b78042 0x12446440658036 0x114c07e8271035a 0x8e449e81372012)) (q (w 0x26b44b68e7b1362 0x27e442887850fb2 0x194374884715be 0x24f2024c01b04ba) (w 0x3e2c05e88e90142 0x1943748049136e 0xe2c4d840498036 0x80c00d80490c56))) (q (q (w 0x82024c021016e 0x6c02489ab0406 0x126194857c8043 0x5c2032c3d91eb5) (w 0x7e104801f026a 0x2865998c7f0541 0x1ba44288785003d 0xc9c1ec8cb4803f)) (q (w 0x11cc87740b78dd2 0x146c2218c5b1f2e 0x12444180430a3a 0x1bfc37488510f4e) (w 0x248c07a89b1114e 0x24c128801b01b6 0x114c2fe865f0d96 0x228413285f50c6e)))) (q (q (q (w 0x123a00dca270042 0x4342218ef308e6 0x15845eb81bd1482 0x114c31b82650036) (w 0x9200dc0211142 0x138c34e40218ea6 0x43ec2a983090c3a 0x24e39187250dae)) (q (w 0x32ba05ec6410059 0x3cc44c740db8d0e 0x3d64cf89c90dca 0x265a09ac5bd0d91) (w 0xa3a101c9b5123a 0x83e310861f00be 0x39c1c781c30341 0x2b9453e870903ba))) (q (q (w 0x26520d0c5ed0dda 0x6844d241c396aa 0x3a620d0c1c30002 0x263448f8f0b08fe) (w 0x18a431586310ce6 0x20fc1d986e90d6a 0x107c3e987d51092 0x13b43848f73073a)) (q (w 0xcac38286571326 0x254443f850f1326 0x8e637680010036 0x262457281dd14f9) (w 0x8b411581a10472 0x7762f485ed03e6 0x7740d0c6e50341 0x6c4a941dd96aa))))))))) (q (q (q (q (q (q (q (q (w 0x18c4292424f92a2 0x420c20f891f0faa 0x2ad4558824284e3 0x2b5c195827084eb) (w 0xe7432b81c304ea 0x176c37687090e0a 0x21fc27685ed03e6 0x14445aa899303ba)) (q (w 0x6860d085e90a1e 0x70e3158e351325 0x7cc103903910fd 0xd4c70d41dd9146) (w 0x9d603287ce84e3 0xad2155c3d90832 0x72418483030c8a 0x9c449c82ab1332))) (q (q (w 0xe74031806b123e 0x1bb43848b33078a 0x72600d822b10fe 0x213c4c681c30dd1) (w 0x5c44cc87831d22 0xaae00d81370556 0x247c00f86311461 0x24e40d282711332)) (q (w 0xe7438281c90556 0x2ccc4b2898f078a 0x1bb437c87090036 0x70c13c8318803f) (w 0x3e2c4cc8e4d131a 0x40e411c41c38036 0x70c472801f0bde 0x228c4628b3303ba)))) (q (q (q (w 0xe641278d010036 0x7e3768709073a 0x68400f85611311 0x6842b381a10ab6) (w 0x84c0fe8870803f 0x72602f83848387 0x1fba0eec5b119ed 0x2ed211cc01b0002)) (q (w 0xdf2138c86504ce 0x10bc21283510e9a 0xeec39c826307d6 0x9e65ac8d5f06a6) (w 0x11e2155c4690a95 0x3e0413c42b58b6a 0xbde372897e84f3 0x269218dc6e51161))) (q (q (w 0xe3e000834b8dca 0xaae2da855b0555 0x37e47d0802d0885 0x156c27e84690556) (w 0x16d471443bd8b6a 0x1ac7ec43bf8ab6 0x10fc6cc883c8783 0x440058ddd1f4a)) (q (w 0x264a1f4c55b001e 0x475a43f38c62 0x1b6c31343f79b46 0x251a212c54b082f) (w 0x10fc78d44298dca 0x3bdc75a800f0022 0x16bc0d0442b8a1a 0x10e63728eb4886b))))) (q (q (q (q (w 0x110c49b843f0a62 0x307c005800f0022 0x8fc1df855d086a 0x16e40b043bf8e72) (w 0xefc13c854b0a9e 0x1ce42ad84351b32 0x1124155800e8893 0x112639c855b086a)) (q (w 0x112422182b5001d 0xad639c855b086a 0x156c283804f1471 0x337c382444988e2) (w 0x1ce423884490cd6 0xad615a84a10ab6 0x582224c0110016 0x15c42ea4161800e))) (q (q (w 0x1c5a22cc5510a9e 0x5ca22ec59d0cf2 0x20743c280fb1d06 0x1812233c81310b6) (w 0x10fa23cc4530c8a 0x5b2243c15f02ae 0x1d6200cc1710032 0x3312139c27308c6)) (q (w 0xf402081db1e32 0x640b88fb5000a 0x34443bd881101ba 0xf609b859b12de) (w 0x1d02020c5b703d5 0x376386870b0dd6 0x3d120edc24101a9 0x32ca0f5c6ef075e)))) (q (q (q (w 0x1eca1d7cb3900be 0xbbc1b94463823e 0x24ec000893885df 0x126e372824e8913) (w 0x197200fc5b3003d 0xd92252c78d1062 0x12ae1ce83a71512 0x2fa225fc0e102c5)) (q (w 0x6c4c544cd8426 0x2dfc84344cf8002 0x135e32f8cf489a3 0x93226dc1d91749) (w 0x9360f784e509d2 0x2e82272c6e312fd 0x309227cc217064e 0x1bc46fa44fb845a))) (q (q (w 0x14a60ae8f368a4b 0x14f61958213083d 0x15b229fc2130c35 0x1b9c3f745478a22) (w 0x10fc796456b8fe6 0x15b617b87ef0886 0x1d422b8cce31bbd 0x1a7a2bec0f301f6)) (q (w 0x169e311861f0612 0x1c522d4c75f1d65 0x25c0e545b592ee 0x162c6ed85368ba3) (w 0x13bc2c890988a6f 0x1fcc11c89368bab 0x12b42b68da309ca 0x397211cc4a1094e)))))) (q (q (q (q (q (w 0x158c29c44ad879a 0x17b637389da8bd3 0x1bc45e145f38002 0x18362f989948c13) (w 0xe3415f83f90795 0x186e14082ac8797 0x2cb20d0c72b0341 0x189e247861d960a)) (q (w 0x3102324c6e31165 0x19361a98c9b00b6 0x20d232ac14d1549 0x2cfa333c143029a) (w 0x280c37e467b80ea 0x1bf442c8ce88d03 0xd92341c3a70412 0x36a34dc6d90e02))) (q (q (w 0x382c1bb40db88ea 0xdbe193836e8d4b 0x5b2353c5c314f9 0xb0610582c11b1a) (w 0x277a355cf311331 0x139c2a846b58dc6 0x218c6f546c989c6 0x132637a84c88dff)) (q (w 0x124a380c51d1be5 0x1c66289847300ea 0x1ad23a4c5610bd5 0x266435589a90036) (w 0x16bc53e46ab93ba 0x1d36237883c8b5f 0x1f52089c1130bd1 0x19a485a45e99986)))) (q (q (q (w 0x137626e85168eb3 0x145e6cc84690015 0x3b6a254c4a90a49 0x43c0c145258946) (w 0x2fe18780be821f 0xdda187c30d0591 0x37da2d4c26d0b52 0x7f458d475b87be)) (q (w 0x1b44173830e8ebb 0x2f1a187c38d0da6 0x1e342b8476582ba 0x1d9e60287128ae3) (w 0x39a23b5cd0d0fd9 0x1e442f2479b8cc2 0x1e7e0ae85528f23 0x179205fc4e9017d))) (q (q (w 0x157c71c41d983b2 0x1ece83487268f53 0x384a3dcc6631cd1 0xf7c38b4047808e) (w 0x1cb45ad47178b42 0x16840ff85e28f7b 0x18dc18486228f8f 0x1a6434f846f0bea)) (q (w 0x1a7e24f8ec28d33 0x276228809d0995 0x114634585c71aa5 0x3b0206dc63501b5) (w 0x32c2085c51d0216 0x2d2c78744cb822e 0xf6452147cb8b42 0x1ba476288508fb7))))) (q (q (q (q (w 0x334c1d68b7a8fbf 0x36a43744335866a 0x3ae41868b208fcf 0x10823f4c6eb0e46) (w 0xf645e7442187b2 0x1fd61ec841c8fe3 0x384014804f0fdd 0x5340a187ee8fef)) (q (w 0xe3416d87c88ff3 0x1ff6285867a8f93 0x87466983ed0ca5 0x80e10189d68ca7) (w 0x49e093812d2159 0x2682096c2371041 0xb9c5bb480188e6 0x200e2fa82630bfe))) (q (q (w 0x148c589480b8c6e 0x36847b882c90a47 0x12c2407c671119e 0x3940748abb071a) (w 0x2aea258c3530dc2 0x12c41c8839516d2 0x3a41c244b18592 0x305c37b830d0dc2)) (q (w 0x12c416182892196 0x1fcc1a9880f0946 0x18dc2fa88011a32 0xc341c244b19016) (w 0x2aea186c289182e 0x3a44f4438d871a 0x27a2072c0e5071a 0xe441ca8abb01c2)))) (q (q (q (w 0xd4c2fa80e50dc2 0xa2440582c881cb 0x3841c0438d81ca 0xda21c8c38d06a6) (w 0xb9e13185ff05ce 0x1b8c1cac6e71329 0xb9c64182c88def 0x3941c686210722)) (q (w 0x2002072c3530bea 0x441a438d8bea 0xe46072838d0fde 0x202e4cc86e513b9) (w 0x203e47286e511e5 0xe462fa8d190721 0xe44072838d0ad5 0x10fa1c6c5f51a32))) (q (q (w 0x9941c8c6011792 0x188430f828d0882 0x15ae1c680e50bea 0xe461c882650471) (w 0x98c173852d0c01 0x305438e8acd0dc2 0x188c02e830d070a 0xd4c2fa8391051a)) (q (w 0xb9e2b5838d01ca 0x17f432f84e50961 0xb9c4008d1908a6 0xb9e07285f5071a) (w 0x19c2186c47b1341 0x17fc00583b30d0e 0xd401b845b06d2 0x15b201bc5f5087e))))))) (q (q (q (q (q (q (w 0x2dbc01b860104ca 0x187c14488030592 0xc3407283530c46 0xb9c23785f505ce) (w 0x39637189d6806f 0x180a144c50d20fd 0x265a173c26508b6 0x18dc01b430d8dc6)) (q (w 0x65c2d98f50806f 0x98c1e28368871b 0x12c63798c0888b7 0x19ba296c6e311e9) (w 0x3e2c4ee456b84c6 0x2dfc5be456d91e6 0x7f445b466f87d6 0x1a44304800e8d0f))) (q (q (w 0x1c760a68c748c13 0x20064f48c870cdd 0x1d52401c6e51325 0x20561a98b8b141a) (w 0x254240dc6e5123d 0x46c11c481f8dca 0x445248218212 0x98c4f2482f9146)) (q (w 0x265400089a4906b 0x41c08b84a6906f 0x45e22987b8820f 0x8243fa83130335) (w 0x140c55f8eb48f73 0x7c46283c70442 0x3e2c13a88e50f72 0x9d639a80010036)))) (q (q (q (w 0x1c12281c7351e51 0x339c38f85b11b0e 0x254413a89990dd6 0x6c0008d730a06) (w 0x1ce44a142758e6a 0x173a382c22d0776 0x1d2a2e7c49f0946 0x8e23dcc85f14e6)) (q (w 0xdac132836506ae 0x197c32085fe9083 0x1fa639587e89093 0x17ca0cac19503d9) (w 0x54433345f38dca 0x1d962dc87648ccf 0x20a20d0c5b10341 0x48476b48298456))) (q (q (w 0x77637881dc9097 0x151a0f5c3ed03d5 0x18ec38c45478456 0x1d362ad874c8e33) (w 0x3962337c3f10cdd 0x173412648598e6e 0x10ae282842a849b 0x1492252c64b0949)) (q (w 0x1f2418745258012 0x12c636a84b0861f 0xcd2325c6eb1da9 0xc942054335846a) (w 0x1e560ff87948817 0xbba431c21d14d1 0x84415c42ef87ca 0x24bc31889d68573))))) (q (q (q (q (w 0x21d6046904887cb 0x21de4eb862b1381 0x21e639d823f1855 0x83a3cdc44f0f35) (w 0x83e366862105fa 0xfa2310c00b0471 0x1d3406d8575089e 0x247a1f4c6a30c0e)) (q (w 0x1fa22bac98d0c5e 0x4cc827474d8b6e 0x85c09b8af290f7 0x222e1e381d4910f) (w 0x1802448c81f12bd 0xdd244cc63708ae 0x18dc536489b870e 0x2643fe489d8bea))) (q (q (w 0x22a62db8f148ffb 0x8241ec8dad1dd5 0x97423f820e9157 0x39a467a85f50c3e) (w 0x834788420f8c6a 0x400d898c88ff 0x208404a888a915b 0x8de11b8cf30472)) (q (w 0x222e497801b123d 0x22be378879b1ee1 0x22d6109832b0fe9 0x1fc6316826d0fe1) (w 0x3232087c083021d 0x37145e948bd8c5a 0x22fe22987010fe6 0x21dc3228be5125d)))) (q (q (q (w 0x1584303891d0932 0x265c5aa8f8308a6 0x22fa460c9db0dca 0x265c2b088c100a6) (w 0x117c4d389db0dca 0x24bc1368e88917f 0x3e0c24786290c8a 0x158445f845316aa)) (q (w 0x4dc4ed86e5132e 0x2a2c15748bf934e 0x1aec3a188c18bf6 0x16644ef87230e4e) (w 0xdd42a083cd0b1e 0x2144423875f13f2 0x11e407e86d50dd2 0x9b4497825d0c8a))) (q (q (w 0x265c4da8e8904ce 0x97446040fd8dca 0x230610a888e88f3 0x1acc12e901113ad) (w 0x20fc136860f125e 0x211c4fc8543109a 0x1d7c7278267026e 0x35f2466c6e910a2)) (q (w 0x117c46689c10962 0xb0c2a182670b1e 0x146728e4f1fee 0xb2c1d182d711aa) (w 0x258409b86e51302 0x211c4fc88510ebe 0x317c68942c38dd2 0x273420982c30f62)))))) (q (q (q (q (q (w 0xf3c1ea83cd1302 0xb0e4b083d711ea 0x393c14c80fd04ed 0x1ec43d687510f32) (w 0xb0c20f83cf07aa 0x5c4031875f2066 0x1f7c4ef87850032 0x260409b87e71eee)) (q (w 0x21443ec85db139a 0xa664b082170dd2 0x2354672821d004d 0x223c4eb876301e2) (w 0xc7470c8323125e 0xb0c20f82990596 0x5c400c80632066 0x1f643af878511ea))) (q (q (w 0x3ddc4ef885107ae 0x85c3ef86e90fce 0x4dc2ed898112c2 0xa662af8de6804f) (w 0x1dec3c2881d11f9 0x49409b89748587 0x4dc2cc85a88647 0x1bc40cb87b28827)) (q (w 0x20e0418888832f 0x12c637885c50e45 0x1fca2a1c1431af5 0x265c73780791416) (w 0x22222d4c1870be6 0x16a436f83570996 0x15942f98997030e 0x39ca2d4c5f3132e)))) (q (q (q (w 0x17cc4cb85a902f6 0x132c36f8c1882f7 0x150e2a189488997 0x16b47188e530fe5) (w 0x17cc4cb817b0aca 0x14740868ec082f7 0x1c6403f87f30b53 0x18bc4e083e508a6)) (q (w 0x371472d4799925e 0x11ac3d9cf7108a6 0x1e6c38c87990926 0x18bc4e0862908a6) (w 0x312449783e50a26 0x146c0198afc8e33 0x13fc2398f710fe6 0x282c0418499092a))) (q (q (w 0x1e6c22988a10aca 0x277c45787208067 0x349c3bd83cd143e 0x85401b89491756) (w 0x13fc35e86c3136a 0x1ac2298e690a1e 0xcc4598719111e 0x18bc4e085f3132e)) (q (w 0x1e6631483e5125e 0x3b3c1d787b31671 0x17cc4cb879b0bea 0xf94497862f1382) (w 0x28fc5d543af8c52 0xd6437a8b228fcf 0x368446782c91ee2 0x45e3cd81170bea))))) (q (q (q (q (w 0x223c1d787e713bd 0x252401988b30e32 0x27042f98997022e 0x18a41f2892f0c5e) (w 0x15847518f70875f 0x1e641d789b516aa 0x17cc4cb84530f36 0x18bc4e083e50c52)) (q (w 0x45c37f43af925e 0x312423785f51afe 0xebc4d38629022f 0xf94497862f1382) (w 0x124c03186a4875f 0xf9625784ff04ce 0x2d544da8a1f1e71 0x22cc09b83e51ee2))) (q (q (w 0x114c019879b04a2 0x269c2f989971142 0x277c01b8949022e 0xce1d7892f1672) (w 0x17cc4cb879b0f65 0x11bc2358473134e 0x14741c840338066 0x269c2f989971b96)) (q (w 0x45e2fa846f08e6 0x17f21f2c1ff1eed 0x37aa352c44f206e 0x26d459a888f00ea) (w 0x1a942b285611166 0x17f459686270cae 0x265c450845304a2 0x275c08b80370dca)))) (q (q (q (w 0xebc49785f50066 0x189e7d78024822f 0x1c66002874b0ea6 0x1d4e0a781450fe5) (w 0x20a3cccad908fd 0x20e08c81870b5a 0x269c63584550ea5 0x1594041811902f6)) (q (w 0x4540828c108107 0x20c624417b86a6 0x53c2af8bfa8107 0x20e04189da8acb) (w 0x1d4462f81291eed 0x1e1442f87d91b76 0x1d4e10486e910a2 0x19c196845d0571))) (q (q (w 0x1d4462f87b50202 0x335c17789290e9e 0x1d7c5108a6f0fea 0xe8c09981290fb2) (w 0x2144423884f073e 0x85c37487db0fbe 0x2c444cb432d87b2 0xbca3d9c6e504ba)) (q (w 0x33541298833064e 0x1ed6099836d0346 0x1fcc23d84170aa5 0x163c33987b5002a) (w 0xf842608d8f04ce 0x23546898cf31ae2 0x273416683d919fa 0x4bc47a81251382)))))))) (q (q (q (q (q (w 0xcb63a9832c882f 0x269c3ef8133082e 0x1f6c1b681a3139a 0x1f643fa875f05de) (w 0x2884549821710a2 0x105e374884713f2 0x68c3ef81330659 0x3c220432d86da)) (q (w 0x1bb4665846b0022 0xbcc35187410e12 0x1e743d588390966 0x94c13b80150f2e) (w 0x35c42608d8f04ce 0x10442ed84171a26 0x288466b839d0e1e 0x1f7c09982cd108e))) (q (q (w 0x1fd4177836d0346 0xf643af8cfd0fb2 0x85c3ed86e910a2 0x11ee3718607065a) (w 0xcac23b89831109 0x20e425982f31f4a 0x1e5c3ce88450f56 0x99c1298277002a)) (q (w 0x33bc6b884c11b1e 0x33cc37184171a26 0x267447588cb124a 0x288466b89f91526) (w 0x4bc09282cd108e 0xdb40d187df0266 0x33f43ec87f505de 0x1ba442883d90ebe)))) (q (q (q (w 0x11ec19682170fb6 0x94e17f8350802b 0x5ca019c6e30065 0x2c0a13bc16d0fd6) (w 0x11cc6f442ef8476 0x19dc134861285e7 0xbfe136876684d3 0x1afa1a8c3a11bc1)) (q (w 0xd1465f43a19906 0x11de1ef87ca882f 0x154423880892005 0x1f5c53788fc88f7) (w 0x162c40c44b38f9e 0x1d1233bc211074e 0x8b448446ed87b2 0x1ccc0ee47098e76))) (q (q (w 0x11ee2af847a83bb 0x4c46ca80192179 0x1d4e2cd81ff13ea 0xa723b3c51d1d81) (w 0x3ea43d4429d8a26 0x97e042825e8f2f 0x1d3a3cec56115f9 0x99c44e474f87aa)) (q (w 0xba61748c6e8f53 0x8862df82210e91 0x13223dacfbd108d 0x2622264ce8106aa) (w 0x4141b247cb8dca 0xb3426947df86ae 0x335c1f18f7d0bc6 0x29bc48187171a92))))) (q (q (q (q (w 0x211c42787d91442 0xf7c102900110a2 0x16c42dd8da287c7 0xbfe1ec82fe89a7) (w 0x360238bd0a9092d 0x13465bf84d11552 0x11123f3c64508f1 0x1ecc12f89ef021a)) (q (w 0x6c197827d0c8a 0x14482444458fce 0x1f9c00d844509a2 0x2d547c18490888b) (w 0x38546a744d18ac2 0x1ddc7be8825004a 0x1a45378fc10bc6 0x404427884d00d6))) (q (q (w 0x166410586e91eee 0x273422984d1136a 0xebc6dc88d51302 0x3bc04188b3125e) (w 0x17c32689df1576 0x1fcc14689c100a2 0x2dfc5548353199a 0x23d4852864e851b)) (q (w 0xa3487384d19292 0x3bc3f9864d13be 0x2dfc5548abb199a 0x25246dc88d506a6) (w 0x2f8a146c0831166 0x49473784d10b56 0xd4c620838313be 0x19d410144d19292)))) (q (q (q (w 0xa947b4861300c6 0x211c3d389f915be 0xa92101c6e910a2 0x80c0b485ab9b06) (w 0x1e744da416984a2 0x211c4fc85410b36 0x25d485288f50dd2 0x1fcc28e81690646)) (q (w 0x134413385271cde 0x3bc1b380831166 0xc20b4c94906a6 0x80e85280318452) (w 0x2704268828702d1 0x25241f883531866 0x5a6146892f075e 0x16b411485611619))) (q (q (w 0x22cc497806b111e 0x99c2d543238106 0x1fcc85283228b57 0x223a191c06307e2) (w 0x18c03583230062 0x22cc49782510b56 0xc1c14383af0106 0x4346c0403185fa)) (q (w 0xc41018c9a8647 0x223c03182fd060e 0xd9c12885ab00d6 0xebc1a982870646) (w 0xc649780831166 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,170982581846078),(2,25389877308237277976117252),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(10,21103948867122305497852509274935459865),(12,1261025489527685125),(13,139102516093015),(15,77380587521267887567216724),(16,479136350120297425260026517543042636890116),(17,11806208975237974056985),(18,8276094662233603991441753449431069),(19,5111642626576471521407304114561049),(22,1044953874766020741),(24,343040187025824363418465102708600818598009),(25,9298244508218662649977),(27,1892535),(30,20771155043292381236157362570099130393),(32,1148557008301646014),(33,1126024165952471205),(34,139105000063133),(35,13209264929842041118727),(36,89464680084040120937947153),(48,693316547372087957579322564630),(50,15237582609869884022809),(54,14093884491596093415511),(55,15237582609869884022815),(65,16912687228),(73,633902377990552206066352316566),(78,1062963875027329157),(79,38387564200847577683779625),(80,140754468323493),(91,314473344153962503114336837664),(94,1085486271412355205),(95,131402243891334),(96,132505782591621),(97,12618036868861837647879),(98,8043730788922128744582),(109,132506655056079),(110,9335133494965008072892),(114,138554572218480),(117,633902377916684141336640856184),(118,118207836004499),(122,876630),(124,4169401060404111065105),(126,5111721854738985785748196193394710),(127,1148555357825917087),(128,4464580457792821952520),(129,9335137998565172486340),(131,959380530352267398),(133,14295474323),(135,7969714102104837243013),(137,1013427027301343385),(139,9298203975268032282745),(142,7859159740101682143365),(147,2150098845719631791801134525636612),(150,1153045213960446097),(154,8302007724499002450065),(156,702645111263600673),(158,8194885795656482901271741005561885),(159,933476915841682148304714448951),(170,968361341193584760),(176,6715326495144419672197),(179,1148518520562286712),(180,5111694640913825979759318526246933),(183,124825465155388385798840342),(189,109413689139349),(198,85839452097665674579779604),(202,67102393593621030745907342),(203,5172608729671458909241187981582493),(205,139104395993264),(206,626465669482802030621150617732),(208,1148557008301678808),(209,1491011),(210,1148557008301383839),(211,3837386676580274069545),(212,1004404982089474194),(214,3568500366793346693032449944603238202729480198),(215,959381083128144008),(220,16979927176),(222,15101239506),(223,12987016787980898795549),(225,711647910324084761),(226,1013431976445845649),(227,62870636581021727692275848),(228,7342659925882862485639),(230,103372529486897427075751958),(233,4422043195277604745055464609431692),(236,4464580493531446640672),(237,68009752068149049088393352),(238,1148541614736023735),(240,557121078272726585324201902213),(241,9224371956382669693087),(242,435580207154399965940830382033066233430045),(243,12986944727088997072925),(245,9334921798841399500947),(253,76472416944085431706984473),(263,1085498367919579318),(272,9408852904619977990301),(283,76472860093819806194737286),(284,9798992004),(286,2150098845719558013830939430526982),(294,77076954032733892203765910),(295,9335016377178527531072),(297,8855297440227735699600),(298,160531650748420),(300,139103724642473),(303,127555161366661),(304,11611119749),(308,13208377720715449065513),(309,1148518522240204966),(311,89464348038143194538647559),(312,1724970473886646375),(313,3837386685925652897799),(314,626470506182443339002996514841),(315,1012719580152844817852717539348),(316,139103321989303),(324,68009641311112967805321352),(325,1040455772629491847),(326,5111694640914047538848238194581558),(332,1040453574142926998),(334,1085484621473587345),(336,140754468323500),(341,123709488251087),(346,9335065929423644672132),(348,479170744036687511012086748975743252226077),(349,7464553207366021465375787568341009),(350,311992928758686608703401328670),(352,58491711424080404915368193001464733716),(353,1265581320789680160),(354,1148538315798208669),(355,5172583969358076896419974768468118),(356,12483674284),(361,1044953874766004359),(362,4464580491881843449881),(368,9298023809293376258196),(371,129757540360325),(372,130302598029444),(375,972883632652992657),(376,139103322153153),(377,8560329700476370165895),(379,80273342496853),(380,9961593115210722435078),(383,38387453524891682856165417),(384,65894058146376852752597022),(390,138552693170260),(391,9445818460806795747517),(394,11806488200064071442464),(395,14610330271413866733609),(396,4464580475937247166496),(397,10201243672),(399,139104395755684),(400,111225344837124888237309997),(401,1135024214086041724),(406,2576165633193640785307732891901977),(410,7121240437007643189388),(421,14362001493),(424,37781330218942360132517910),(439,89464680079549715785760804),(440,19647332212727234408218646),(453,139104395894953),(454,68010157743385838343037070),(455,16980295765),(456,1044959372659277958),(457,981889732597473426),(458,14228103288),(459,28412044404924499362005014),(460,139104999973057),(464,8818579599613347905704),(470,106115557081245),(471,1134999473396588649),(474,9335178501820867928221),(478,1044958823038181559),(479,1139534415212847257),(480,10330361345906179227665),(484,1639378441399312428),(485,9408974489714014150812),(496,1720444882952609847),(497,933445176927096136221992689695),(498,36573843402976072084668436),(500,132506655138007),(501,106115691372716),(503,140200686117036),(505,8855391985029087920169),(507,9335034403677772824780),(512,9408852910117267636248),(517,2398355975300804952081),(518,869295345343234214),(521,314470925933356879279032705049),(522,124809201172684),(523,132503634845841),(525,7637672709877039988872),(528,96718751479049957876768785),(530,71939609662750368669941926),(532,12214509622),(533,8302016736099591921748),(538,9445872500154771898583),(540,981901280825409657),(541,10330469431197724491796),(542,12953395335),(543,108311694327940),(544,109411205955716),(545,116008275722372),(546,7859182263045406531671),(548,76472860107361394691244225),(549,62568294459169925386870920),(550,118761551667348),(552,1148557009375387855),(556,628941247772833425907936116886),(557,139100167708820),(558,14093884491595690663998),(561,123709488275613),(562,1468220762757849094),(563,13023815693936053395461),(571,572010485164548127),(572,127556302217382),(573,8191322728968857239697),(574,1035945575865442438),(575,11806208975237504278545),(579,968382234062151812),(580,1139528367697477686),(589,1139528366354800704),(590,15053020595190753755202),(592,112709740839044),(594,4575283464424686731308),(595,113809252466820),(596,9445881515601102094555),(597,6567730009708702474301),(598,1153061709117382719),(599,132506654990502),(600,1153061707037786271),(601,1445725305884500000),(606,16979828883),(607,7895918115861831000198),(608,1720444884026400827),(609,1044953874564694152),(612,8080543203479088521361),(613,7969952794534355214469),(614,11806208974137992618001),(615,1139533859148005463),(616,41875002498372713067736249513013862454),(617,9408852910117939150934),(618,108211847831768195266109472),(619,139104396042404),(620,139101174423700),(621,36573843403010710727557149),(622,8855446084306689687696),(626,80273342496893),(632,12986944728737727643665),(636,2292169806059659504054935750869000),(637,77379554463065167451660447),(641,139104395993281),(651,119861197504711),(657,1017933924859789459),(658,7563885733033251340421),(660,9408807852129016660127),(662,138549069291550),(663,8560307183028324827285),(667,64383048409769164197863517),(670,11806425149670160539665),(671,10330469437794794242065),(673,9297848146914588983350),(675,123709487833233),(690,118208238657671),(693,124258572861613),(694,9371657624162113429529),(696,3925084980185476502784120726723470467543597087),(698,8486457129394494054484),(702,14942245541958624911366),(707,139104395993245),(710,2515281262251981731506388558430236),(713,119688342092277903713206338),(719,12986944721041146249247),(721,1540300897656692758),(722,1540281106178498585),(723,76775645027646455489872070),(724,1745043),(726,14497259667),(727,1013430327178879126),(730,572008833883758614),(743,1144037465621446861),(744,56825896815999337094086801),(745,1144037465621446814),(746,153825244086837302079562842845804893495300),(747,76168451630363331237691422),(751,4685909891718998056985),(756,1445715960505622566),(758,16912416853),(761,712789),(765,12953542825),(772,631421661876679606973020651655),(774,14228062295),(781,6752301057431852613767),(782,9298240004618700071108),(784,981897982155833478),(787,555406626740450912682315862942615488167965),(793,3468379716618840866835),(804,138548666638360),(805,140204712763580),(806,140200686051463),(808,129756533653668),(809,58337201659966613343051918),(810,100616656593031),(813,172884213875445638383925584918761343156265),(814,1639378441399271468),(819,824242854582845526),(823,12953575607),(824,1135039063399170220),(827,4612122911576070422557),(829,7674566198024459092103),(831,11806208965891655467037),(832,1878069771338743868),(833,309519165960660268822827343897),(835,5829873724570430832665),(843,1044959372861153413),(844,1144046262788219086),(845,141304224768148),(846,1080995317645164718),(847,1144037465621373086),(848,1144045712428351662),(850,1044959372122833032),(851,986407080079646870),(853,17046683732),(858,139654889193593),(863,8486358058452854882472),(868,1076479072627450006),(869,139103792021709),(886,96718751479049958212427805),(891,1736829),(895,70126220951332925597876375),(896,118761551593619),(898,139103321989279),(899,9445872508949119705247),(900,1085491219550183583),(907,7464501203611343099515214502936680),(908,32154296157679423409392996117591381068543275614212),(910,1040432131183157383),(930,11806353092076257116189),(931,6287762395322985626488614850469894),(932,1013431976244936864),(933,1787965337157812228),(934,140204712927447),(935,117571946960034927953240108),(936,1823994134176776196),(937,56830176156968597781785874137180528665),(938,1144019870750523540),(939,240186059803931909357631078412),(940,9445818460806594298029),(941,38387564200831633624137759),(942,11806488200064138469401),(943,3547447),(944,227052842434582),(945,19948751844240868136501252),(946,1013428127954034847),(947,14295400595),(948,118761551274131),(949,381133865048022566926482073413704879431705),(952,3481873),(953,3547409),(954,972865490711093381),(956,2629943),(959,3449113),(961,3514649),(962,3547417),(964,3350811),(965,3416349),(966,1842030525603495980),(967,3547421),(968,29319845686869884097708052),(969,3252517),(970,3579060207449779937300),(971,999917327528419481),(972,36573843258877927512842257),(973,16175128781),(975,8191322758108935544991),(976,3449129),(977,3481897),(979,3547433),(980,15503908903),(981,14499618272979467206722),(982,1783483730447679532),(983,5679649156072070306680192903675929),(984,1819512527466643500),(986,1697904891965784089),(987,140203907358880),(988,8052809885368284702762095335383058),(989,1445725303736819750),(990,140204712779969),(992,207262103035942),(994,3350845),(995,12987079838375883300889),(996,12819341489),(997,117661972242518),(998,1153054011261837488),(1004,3547457),(1005,314473343821889584590508974105),(1006,3911115110478942609412),(1007,12617719955),(1008,32040297760945562395926534),(1009,3318087),(1010,14942340130748496445506),(1012,140204712927454),(1014,14610298737421724516418),(1015,954843394345042004),(1016,4685981958109330333737),(1017,1134987379439861884),(1018,11806488200064608370720),(1019,954846144130785364),(1020,7822243730107432730708),(1021,2793793),(1022,7563885733583007129735),(1023,16980517089),(1024,12953510038),(1025,131955623403632),(1026,3383607),(1027,8227639708528639524886),(1029,17047388286),(1030,53199193175658590463164552),(1031,14228373534),(1034,105565398417556),(1037,116559507824680),(1039,116561118437440),(1040,10537312390),(1041,3449191),(1044,8301967182756440096913),(1046,3285357),(1047,1139528367697231896),(1050,139103389122733),(1051,139102583947384),(1054,8892371098751481725124),(1055,3481969),(1056,12617678982),(1060,139104396001444),(1061,15571001477),(1065,684627416702812184),(1066,1008886589873487968),(1068,139104395731132),(1069,3416405),(1071,10330361346456203501573),(1072,972869339471618183),(1073,524943402037294886083166781524),(1081,9445881516150992003248),(1082,12953395353),(1083,9298240003512342618217),(1084,1085491220154163353),(1085,123615801299356177391607829),(1086,657604719426961424),(1091,29319919527919613718749209),(1093,6198664521646495924264),(1096,14228652096),(1099,72241878047170970334699728),(1100,127008760955013),(1101,1396149423549374486),(1102,15503909030),(1103,548888),(1104,15503892644),(1108,9408852906269715611783),(1109,38387453349227657217417241),(1110,1139537157682937943),(1114,96718751551107551914565649),(1116,12987016787981436035104),(1118,111225861386506744732450857),(1119,76170628634393304195588121),(1120,9297807599672186118169),(1121,140204712665248),(1137,711649014467035166),(1143,139100503122073),(1149,4685909891719199383577),(1150,15238595941778422620192),(1152,4422080338314117699579800034803847),(1154,8560253137630484283478),(1155,106390158035981836829073433),(1157,1148557008704381087),(1158,188026622558295),(1159,127008022667411),(1160,138554573168781),(1161,123709487833223),(1162,140204712665261),(1166,132506252386440),(1172,14905446628856040898589),(1178,77380661420840224095264902),(1179,119860593524856),(1191,1085491219751043205),(1203,887309742174822532),(1207,1860034479222349855),(1209,84122639843412),(1210,9298028290349525336118),(1213,1148541615004549255),(1215,80273342496888),(1219,11007066259),(1224,1139548706716352662),(1245,869295345343234198),(1251,10920940892388331790341),(1255,1085491219751551172),(1257,8264843959344669401113),(1264,3210026235790281138205),(1267,2892057),(1268,12752183446),(1269,103365435695237),(1270,1720444882952577055),(1272,9408852906269245710496),(1273,7859159740101816459411),(1276,3383639),(1277,2547993),(1278,154485544902678),(1279,19647332212716788175257620),(1280,1400689309610598431),(1281,3416445),(1283,10330568524683647590420),(1284,1720444884228038718),(1286,1148518522240204950),(1288,140754468946161),(1289,65892360838755939798630540),(1290,28412966809682178847457300),(1292,14563614787),(1293,132506251894917),(1294,59847953106111429574983815),(1295,15237582615368918556697),(1296,3383679),(1297,6936696435076882391180),(1298,7822108621017824526366),(1299,1745049),(1301,69824827285535),(1302,123709488226454),(1303,118761551708293),(1304,1067469668241768532),(1305,8302007698110253547656),(1306,106115691282591),(1309,119305065365528),(1310,129757942939817),(1312,120411020501188),(1315,8301958157414907936913),(1318,113260906021007),(1319,140754603188412),(1320,17114833089),(1322,34155954870289456265691158),(1323,4685968444013859799072),(1324,38387453493361538668937248),(1325,119307280056404),(1326,111225640025578959729721392),(1327,1157494381789249600),(1328,1148518522240098454),(1330,15973802199),(1333,106690655276233193636855816),(1335,3514721),(1336,29319919527907518755242016),(1337,10330568516987066195975),(1338,824256599484973119),(1340,1153061709319610556),(1341,140200014766230),(1344,1720444882952658999),(1346,140204712927420),(1347,176475777458214),(1348,84122639433756),(1349,106115355779241),(1350,7822288786995836600404),(1352,999917878961823879),(1353,12618144956902162227225),(1354,911200342696349283335164002352),(1355,314473344153958015459305963568),(1356,84122639728724),(1357,123625283020393905364606980),(1360,1080948033208582228),(1361,262470492037476332793191841836),(1363,12617752723),(1364,14295728275),(1365,9445818439365111021737),(1366,118210855846020),(1367,436899747228540953),(1368,140754468946113),(1372,1441256888481480736),(1373,12617965716),(1374,105015844151461),(1376,119307280253014),(1378,140754603188381),(1380,123709487784071),(1382,140200551833772),(1384,1724914395571945504),(1385,14430150804),(1387,7822144650911939199040),(1388,21542936680),(1390,77077322891037679987900558),(1391,3383655),(1392,12987016787982039621649),(1393,116010759012502),(1396,8892375602351109079176),(1397,11806488200064943972400),(1399,1445725306958438462),(1401,3579091739247999451158),(1403,4685968444011913281567),(1404,4685765761687045324832),(1405,9408879922918536241297),(1406,118761551708308),(1407,7932820611758193541265),(1411,13909417045358889328681),(1412,5192871332535827907674167399800992),(1416,127558517170340),(1418,711652310518341665),(1419,9334836215053907296401),(1420,139104060399804),(1423,227055460081734),(1427,572008833883758630),(1428,5829855722268025618455),(1429,144296839149656700434263349706304727998468),(1430,9298240004618700030148),(1431,76171182140357687318487176),(1432,1148557009375207593),(1433,16980091054),(1434,279807093712985176152765308945),(1435,7969952820925654245509),(1437,12282265748),(1439,62870046294216368882516103),(1440,4685981958108659130390),(1441,1139538264241840292),(1442,1139534964633067667),(1443,62871706505693199774892168),(1444,9224358429639392583839),(1445,194072325898302),(1446,1139534413736411296),(1447,1148538315932745878),(1448,3514711),(1450,15101288661),(1454,2398355975300804935697),(1455,1544788004811014176),(1456,140204578291884),(1459,1585381974309830688),(1461,2029313002487754702868),(1462,10330613552982870114321),(1467,12617965732),(1470,12617965741),(1471,12953559214),(1472,12685000861),(1474,279807093712985204193264795680),(1476,14610298723676822274079),(1477,11946795156),(1478,71333560125763489279221905),(1479,139104999669933),(1480,116011228913830),(1481,1265564827779727392),(1482,1139538264241578148),(1483,864776896871931929),(1484,18740379517029239962648584),(1485,3579051193653321211926),(1489,3210048751038095368212),(1491,12987070831177568067609),(1493,84628386433217748785111057),(1495,9408965508355296051359),(1496,1148548761561579679),(1497,10330424401798990340103),(1499,75324599894032),(1500,19647258394216945212899348),(1501,19647332181193240051105812),(1502,11437274089914821238809),(1503,4685909894469454970912),(1504,77380661434356521609183406),(1509,19647258394216945212899336),(1510,9408965508355497320607),(1512,14295908485),(1513,118761551200389),(1515,15101239444),(1517,959367336615452819),(1522,31435871731111196889522201),(1523,8080520668986331078804),(1525,11946590341),(1529,972895731307806868),(1530,11806479192864883712025),(1531,1720444882482896927),(1532,9445818464106941358256),(1535,140754468348077),(1536,657600871001948200),(1537,1720444884228038750),(1539,963857191877664901),(1541,117110270664837),(1542,968374535333118072),(1543,9408965501208202059959),(1544,896316943107244164),(1545,846777345394131064),(1548,972875386785570949),(1549,140200551743647),(1550,140754468831425),(1551,1153045214162165920),(1552,1153060609606516845),(1553,1139540462258389141),(1555,69520245214845787398537369),(1558,1153027620096696465),(1559,16845865108),(1560,139103792021677),(1562,4464580488032411901977),(1563,1153054011731607728),(1564,1153054011731746992),(1565,1860056472676524126),(1567,75564874335441879278280861),(1568,1148524020133937318),(1569,12617588869),(1571,76470978332270053733671060),(1573,16913170553),(1574,124257968619629),(1575,105014636109975),(1576,1153060609606951100),(1577,115461787683043720836161598),(1578,8302003195060381991048),(1579,8855473099851636269140),(1581,1044962122310688903),(1582,1153045214564884685),(1583,14942159953224739758086),(1585,15235252388),(1586,129757942874276),(1587,15235055764),(1588,4464621008333759127584),(1590,9445881521095975510191),(1593,824256598411124871),(1596,12617678981),(1602,9445881522744773197999),(1603,12282355862),(1605,8560329700476370092167),(1609,12282175621),(1610,140200014872726),(1611,720660063086346375),(1612,572004985794387999),(1613,140200686051478),(1615,1153061709319479479),(1616,1148550412104114353),(1617,8855391997672062066729),(1618,6494006103054195196039),(1619,954848893111279751),(1620,12752183431),(1621,1035893892577042473),(1627,1148550411030372524),(1628,4685864843627156733983),(1629,140200014766233),(1630,140754468642973),(1636,453139858071396603970599354503),(1638,12617924741),(1639,3579051193653321211912),(1640,1153061709319749822),(1641,106115355779217),(1642,14647012062339038109700),(1644,123314603042287727034376258),(1645,7822126634316956991572),(1646,139104060145843),(1647,1130522268155822230),(1649,12986944727088862855199),(1650,1148513574035120285),(1652,11806425149670160670752),(1654,11437445244293988294681),(1655,1139531116677685405),(1657,118208171581587),(1660,4685909895569302077472),(1661,4685909893919564873760),(1662,1396149973036507155),(1663,118210453495967),(1670,983009019136208714960300400665),(1673,37480611392548597035008028),(1674,1148557007630377119),(1675,13208337187766832390185),(1676,15571107973),(1677,15975389310328519335968),(1678,7969930302377627287687),(1679,139104395993276),(1680,1004420928095117432),(1681,1540278906014343187),(1685,7674638256169058181253),(1690,1148540514217484408),(1694,1396185707164459033),(1697,106389641581193717604556832),(1698,7969961827575153287318),(1699,62870636590033325060661368),(1702,1153060609002537147),(1703,277330608654923736974124138512),(1707,139104261480615),(1708,1148550411030372535),(1709,9298127387684947132540),(1710,10330559509787811454981),(1711,139101174423716),(1713,168797668150216573936684183442075429158916),(1715,1153060605445570708),(1722,10330568524683177787400),(1724,25389877308238377689071620),(1730,10367538570177045381128),(1732,4464580475937112850464),(1733,7932955736241568268447),(1736,11806208967541325561887),(1738,1540282755445891091),(1739,140204713058492),(1741,76471568700152851159310493),(1742,14905446628855839596585),(1745,981902380337037398),(1746,1148548762098712766),(1749,972895731106373767),(1750,1724914395572043808),(1751,519972560299795235629690440237428496515116),(1752,11342110805),(1753,1589840494832894014),(1754,1139540459775164573),(1755,1860056469454905366),(1756,117110941868189),(1757,1000352269719158940293994381341),(1758,999917878961037335),(1759,14161313940),(1760,132505782591608),(1761,38387564236863727164506116),(1762,117111344242822),(1763,9372080983420290474079),(1765,117112082849926),(1767,122408425186410819356295234),(1768,1265545583842869270),(1769,8228216247351033626654),(1770,12987070831177568362525),(1771,132504104681649),(1773,117107988676636),(1778,14430150789),(1781,70126220951332925597876358),(1782,8892375597402098376839),(1783,594281344819634416248090132616),(1784,38386973832963681350451225),(1786,77380661420845722727334094),(1789,118211661054084),(1791,1153061709319905485),(1795,8227819874506785914912),(1796,7895918079571503816727),(1799,1396151622303997977),(1800,1396172513696210991),(1802,1612345848116158543),(1803,7674638256168252850309),(1806,1148538315999994054),(1807,100616656593029),(1810,84628386433217747979804692),(1811,100616454529047),(1815,1035950524204638342),(1816,118757994471557),(1817,1139534413736181908),(1818,139105000104161),(1819,1148550411634352305),(1821,1153060609606516909),(1822,140204712976577),(1823,972895727750684819),(1824,111225344855152483302244369),(1826,7969714103204348756103),(1828,4103505915361204218941152340773624211686391849),(1829,279807698175895011507852148768),(1831,1396163716931960851),(1833,972865490711117959),(1834,127556503502996),(1837,120410819035284),(1839,132506722255021),(1840,9297861653862831333392),(1841,16980287645),(1842,12986944724889504325663),(1843,5756068777312087449624),(1844,132506990731460),(1845,52896666541324006669254792),(1847,14295646341),(1848,972895731307823254),(1853,17114833137),(1854,11946664069),(1855,12953469101),(1858,1035925232349929606),(1859,69520245214845237038596230),(1861,12282339485),(1862,4612122917624860639254),(1863,111225344855152482161532969),(1864,9408965504507206557855),(1865,1540278906014588953),(1866,1144031963700273247),(1868,15503753385),(1869,108314513014918),(1870,1148541614736162970),(1871,10330613566177009647636),(1872,11806208971389683367967),(1874,16174915748),(1875,12544222866020157857817),(1876,38387195238940657437827097),(1878,9445881516150320775343),(1879,12987016787982039638033),(1882,981901280825409620),(1885,118761551274117),(1887,117109935079577),(1888,14295908500),(1891,1135039063399170237),(1892,103366039601285),(1895,1148545463832297679),(1897,111225344864159681416273961),(1900,14430150809),(1903,9445881516150522241214),(1909,1720444884026400823),(1911,1697904892972556313),(1912,138552827387990),(1914,711654512695975969),(1916,981897982155816976),(1917,9408965508355497320620),(1919,129757943079076),(1920,972895731106570390),(1922,314466089898014497342797111321),(1923,7969709596305985274001),(1926,11843246591219194896409),(1929,14093884491596093202487),(1930,999917878962176135),(1931,11806353092075787255839),(1934,2576128490155799620174094575067180),(1935,8191322758108935348359),(1936,1139543212446990500),(1941,14093884491596093464663),(1944,1761493),(1945,12282306708),(1946,14430150861),(1949,140754468626620),(1950,139104396099809),(1951,12282282134),(1952,61147003104704681136571173945312116802),(1953,8523395679932774531204),(1956,12617998500),(1962,981897982155882520),(1963,855784545857036423),(1964,1396163717401862169),(1965,1860034479021023257),(1967,5756073271013224464412),(1969,720660063086346385),(1970,9408852905718818726041),(1974,14905446628856175190060),(1976,1135026966690889852),(1978,6493907013966452818001),(1979,4464580457792821968916),(1980,12953510057),(1981,124808865546388),(1982,1585320401457225760),(1989,572004985794191385),(1990,59243416400319521383055493),(1992,95668518756505),(1996,262470492037476332790507159556),(1998,116558434082840),(2000,999917878961954963),(2003,116010960257179),(2008,188029843726358),(2009,132504305868948),(2012,972894631460651141),(2013,117112082825349),(2015,4138077076589425978151056727736452),(2016,15089828501747556081668),(2017,869298644213637287),(2019,132504305901737),(2021,8892375605650314879142),(2023,1139534413736255648),(2024,972865490711109768),(2026,1396172513494884393),(2033,1035932380182200488),(2036,89464975227449398050234376),(2037,1044942874816946247),(2038,5756032705080064180249),(2045,725163654659670032),(2046,12617965737),(2050,12752183319),(2051,9408699765737355714708),(2052,1540287703248461831),(2053,53199193144132843315757192),(2054,11806353092076257017881),(2055,132503634845865),(2057,1697926886091186270),(2060,38387859353261304466300969),(2062,105015642783903),(2064,8215069155850231684807248299835396),(2066,1720444883556900943),(2067,1085498367919128721),(2068,1013431976445870225),(2069,981897982155915292),(2077,14905541226988472623148),(2078,684629065969401880),(2079,129757942800548),(2080,9445818464106471358633),(2084,12953395336),(2085,1013410532210974855),(2086,8264965591174996852832),(2088,1720444884227702831),(2093,824246153117728888),(2094,702645112807268373),(2095,623994323909180582197724250245),(2097,139650258878612),(2099,7822243731756700311687),(2101,1544804498760589406),(2105,3579082729298489434143),(2109,1013432525396369528),(2110,752181411314696312),(2118,138553498271829),(2119,9408965499558397722799),(2120,111225344864159680141066285),(2126,5172633491494854327299237135769750),(2128,12986944727638753157151),(2129,1035927981732978822),(2130,9297983259302731743356),(2133,12987016787981905371153),(2135,6752310067929776644246),(2137,68010120926460533521105029),(2139,1148541614534697119),(2141,1044949475913162761),(2150,111225344855152483302383633),(2158,139101979517073),(2159,10330613552982870097937),(2160,34155733495824480477544465),(2163,4685864824934183936020),(2166,140754468946125),(2169,1153061709319774367),(2172,8560226112736332939399),(2173,1130507972356915350),(2174,139104060465340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612788 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b42b083e51369 0x20c45983af0fe6 0x439c4ba8c0711ea 0x5a401888f50262) (w 0xa341f884d1050e 0x235404188b3075e 0x276c29d89491b72 0xd4c7378d5a8063)) (q (w 0x25240188801134e 0x26d448988f48063 0x27f40b6820b03ea 0xd5c5e887f282d3) (w 0x45a101ce6f0dbe 0x3f44e041178c6e 0x269c07ec137022e 0x22cc2d6856115a6))) (q (q (w 0x80c3f983af0106 0x5a2101c3230062 0x23d4077812f07ce 0x277c78a85b90a66) (w 0x155423188a911aa 0x80c01880831166 0x29bc16041698a32 0x11c42ab84530f0a)) (q (w 0x23543748851109e 0x22cc4da80ef023e 0xebc0b48ad30106 0x45c4e041698406) (w 0x22cc1d780fc822f 0x22fc08b40fd8106 0x269c07e80831166 0x397a07ec03102d2)))) (q (q (q (w 0x276a08bc5f50c6a 0x14bc1b5416981fa 0x16144cb420398c6 0xeb419a900a851b) (w 0xd0451a81948583 0x28644be419599a6 0x5f40bc84ca866b 0xd0603c8e4482f3)) (q (w 0x5061a081410471 0x265a1d6c7e308c9 0x12a21f8c9a70be6 0x27ec5d544658b82) (w 0x164a1bbc13706ee 0x484644a999aa 0xc1414a44cb9316 0x13465008d3c860b))) (q (q (w 0x2bca297ca2b11c9 0x162c57945338b32 0x16ae03581008aab 0x16b600d80011325) (w 0x43c0c180790471 0x38fc2b28238821f 0x16b407241839c62 0x11b424740e59346)) (q (w 0x39607289d48c27 0x18d62af82250305 0x27540728f311005 0x60e2af818281cb) (w 0x11e2327ce9b17e5 0x17243cf44799f86 0x1fc04a82c08eef 0x17c02884908583))))) (q (q (q (q (w 0x1e7e02e84908f3b 0x1ece0af81570471 0x97e1a4864704bd 0xe823f1c3eb13d1) (w 0x16dc60787250db2 0xa459d47e787ea 0x1fae2ad8265129e 0x22923f9c3430eb1)) (q (w 0xfc2400c8a30be6 0x2ba240cc2790dc6 0x14e423e80290c76 0x1584003850f1f72) (w 0x11ac41e482588aa 0x30e42118e869067 0x21e42f8822d180e 0x143c39d8e2f09c6))) (q (q (w 0x2094419825f000e 0x158405e856108aa 0x1b944cc40bd8a1e 0x1fac05e881884bf) (w 0x1b9446240bd81ca 0x9e43718f708847 0x114c2b089ce88ab 0x143c39d85f109c2)) (q (w 0x13c1c144e38ac2 0x11b404747eb80a2 0x143c229891d091e 0x90432081650ac2) (w 0x41043e68896811f 0x1cec320808f0692 0x138c22a85610a1e 0x1922047c81908aa)))) (q (q (q (w 0x612271c279047e 0x22cc2a1904b020e 0x9e41b684e30dc6 0x206422a808f0ac2) (w 0x2f4072881916aa 0x121c220848e811f 0x123a083c15f02ae 0x145c0078011087e)) (q (w 0x156c1de81070b5e 0x394047850f0c82 0x41c3f1408f817a 0x143c39d86470fe6) (w 0x1f9c35041078ab6 0x1d64334863b0d9e 0x1cec3f182bf0686 0x41e083849f0a1e))) (q (q (w 0x41c0af81570941 0xd0e2b0844c820f 0x58a21fc6e51319 0x8fc07085d90c9a) (w 0x317460f83430e12 0x128c24f873b0ac2 0x326c2ec40e19032 0x38440c8c5d0e12)) (q (w 0x23c24f84a3020e 0x23e072873b017a 0x3f205ec4791ff9 0x3864d383f1088a) (w 0x3f631480bd075d 0x265a05ec6470179 0x82c05e803109b6 0x27a2018c0fd06da)))))) (q (q (q (q (q (w 0xd4c3378e7d1ab6 0x33fc6e3803111aa 0x1c3c07286e301c2 0x2f604188b28063) (w 0x3f62c1858b1189 0xc601886e30179 0x26d2083c6e51315 0x23c01881638dc6)) (q (w 0x2aac71b8e848063 0x144c61b4343885e 0x111637180828883 0x77c22284410489) (w 0x1cc43db8d591936 0xc241d58dd70772 0x1ad20efc6b516fe 0x77e1a981df1882))) (q (q (w 0x31021d5c6e50d55 0xfd4398864d0686 0x39401881df0756 0x2162018c353011e) (w 0x394018808f8776 0x77e7be858c8063 0x266a1a1c8ad1339 0x148c00843ab899e)) (q (w 0x1136000899a8883 0x8e222acb5f0a89 0x8e208ec11d13e6 0x1ee223ccebb0ed2) (w 0x446344879b2a 0x162c34144a1918a 0x136e5c081d4899f 0x138e462811b19b5)))) (q (q (q (w 0xda2287c5f31351 0x1502291c357021a 0xb3c20f45438b22 0x1e0c50187d70dfa) (w 0xd42167c3a50efa 0x9741014351879e 0x15165108eea874b 0x262a2c6c22903dd)) (q (w 0x52c6a2444d889a 0xf9c0fc8cf88c77 0x74c0ea41f98b42 0x19a62358afa83a7) (w 0x7b2341cc5b1915 0x17420f6c0af0812 0x64c0f68ce51702 0x4dc70441ed8212))) (q (q (w 0x11cc62d84948813 0x1b3e0908bd28ba3 0x35406782dd0149 0x1886007862085bb) (w 0x14ca384cdb70ef5 0x1882299c137042e 0x19e452c46218022 0x1cee45c8f988cf3)) (q (w 0x11d623a86ff0d91 0x1b264a8800112a5 0x1782062c00f0189 0x2d2c3e346ff9b66) (w 0xf823acc5a107ce 0xd7422047c78b26 0x141e28386208883 0x1f3686f89e72155))))) (q (q (q (q (w 0xdba3f1c2091fd9 0xf3c3a7436f84da 0x147c2e181e28e9f 0xd541f68c3e83c7) (w 0x1b8c49643ed8772 0x1f9e372888a8b87 0x127231dc4690c75 0x3cc4490449d90f6)) (q (w 0x149c49685c31116 0x1fce2d083e28b87 0x7ba2a2c545108d 0x1bf20e0c1f10382) (w 0x1e14501881d1a86 0x20665dc816d0efa 0x263a26dc11f09b5 0x1ba2412c9cd0036))) (q (q (w 0x2662419c26d0f6a 0x1cdc59887070a5e 0x140c1d547078002 0x14ec3748847143e) (w 0x2d047e787e68a07 0x1be411685031326 0xeac51588e5026e 0x26343748847143e)) (q (w 0x1ed2281c53b0002 0x140c3648eeb0c1e 0x1ba461a88471442 0x140e000898d0a76) (w 0x403c3dac3b31a99 0x3aa41d587350336 0x1c1c36447e78a76 0x18ac2ba89930fce)))) (q (q (q (w 0x429d898d0a06 0x21641f9891e8a07 0x140c00083bb04b2 0x12844108c4684b3) (w 0x7cc104828504fe 0x18c435483711116 0x9d4312899304ce 0x3bac1d5845f0ce6)) (q (w 0x21ac6188a931d26 0x1efc3af85f516a2 0x96436483d906ea 0x4dc29d86f90c52) (w 0x140c0008a2b11ca 0x1ba4032884684b3 0x1acc3778c2080cb 0x187c58486730592))) (q (q (w 0x10cc75a831308d6 0xeac39c822d003e 0x287c3658c31079a 0x239431b85f51eb6) (w 0x213441f88471456 0x19424d83bb0dd2 0x140c29d82590002 0x7c0478992803f)) (q (w 0x14ec12c80650936 0x19ec410401f8002 0x100c80e8b17012e 0x20044c4801f1272) (w 0x196115855b0ace 0x1cac2f38999132a 0x17bc054815b03de 0x16e4677842b046e))))))) (q (q (q (q (q (q (w 0x2084431422d8456 0x20a41c68620846f 0x19400f893902b2 0x159c3fe89951146) (w 0x262411b80a90a22 0xf1c5428999045a 0x437431040658456 0x16cc1158135045b)) (q (w 0x194814423780ca 0x3dda032c2370456 0x5c3a84237972e 0x9662fa8898802f) (w 0x2e007800b0601 0x9d64ca80011339 0xc0603a8b3712fd 0xda21c6c4fd0a0d))) (q (q (w 0xe421d8c3550762 0x17d431b848f08e6 0x1b6c57e43f38e02 0x12640298dc50722) (w 0x1942215c701091e 0x48401c85351222 0xe6380897f04ca 0xb22219cadf1a2d)) (q (w 0x313c393446b86aa 0x3b3c348863f084a 0x152c36d86d70aa2 0x1f24157442588de) (w 0x9741408ffd1eae 0xb0c78e448f8c86 0xe8c0da853f16ba 0x126e2c4857f0412)))) (q (q (q (w 0x1f4c4fc877f090d 0x19fc81d44878f9e 0x1f943f684870e8a 0x16242bf85990422) (w 0x1d2c62f8632890f 0xf4c81d87ad14e6 0x1d1433f831510be 0x84424384b30586)) (q (w 0x3df46d742c38b32 0x12860788632890f 0x20444fc90050a81 0x221c4a384071baa) (w 0xeec54289988967 0x140e4ca88a3003e 0x104456b83bb1699 0x140e4c485030bb6))) (q (q (w 0x2664546872d085d 0xeec00f8999122a 0x24e454588a31312 0xeec7fe85fb10ea) (w 0x24347b14507932a 0x26241128a890a6b 0x14d629a89888a97 0x173c75a850105b9)) (q (w 0x1f041e681ef0992 0x11cc0548a1d04ce 0x14d408a8973144a 0x1c3c044854b0356) (w 0xeec2ed88e5044a 0x1ba44238c3b131a 0x141c48f89950c62 0x195c34d870a8a6b))))) (q (q (q (q (w 0x328c5708e411512 0x29bc41f853510fe 0x18c4374884f109a 0x247c1dd8993132a) (w 0x14d647286350a0e 0x10dc2188bff04a5 0xeec2838535185a 0x94e4728635044a)) (q (w 0x265c218c6e31329 0x265431886e8886f 0x94c48f89f9108e 0x18d44c984370a0e) (w 0x25cc0c2425391ca 0xd0671883410282 0x8941a0825314b5 0x1c144c5859911ca))) (q (q (w 0x169a129ca2b11ca 0x18dc2fa8a6508ea 0x1c3c1b6846f10ea 0xd0612989890abe) (w 0x2a5c1948875123d 0x21fc27b8341131a 0x2b5c11d83e70b42 0x262431a818311ca)) (q (w 0x264c208899504a6 0x1bc42e0871e84a7 0x10de7be87ec8683 0x205223ac69914c9) (w 0x108c469450782a2 0x304c1dd85ec8a6b 0x27a41be82870a97 0xdc3378f791fc6)))) (q (q (q (w 0x17f22bac94706a6 0x169e22786610c82 0x28f22d9c7c51061 0xcdc21745cf8c8a) (w 0x2a1c21045e78e62 0x10863dd84208bdf 0xd922fdc211118d 0x62a319c3c70222)) (q (w 0x289c3e5463f8222 0xca432d4643934a 0x26fc4a3888d13b6 0x3472328c9c9134a) (w 0x13fc30946618a02 0x110c2984613801e 0xb4a348c4530e02 0x28ba309c6130a12))) (q (q (w 0x1a42354cd190db6 0x190435484530c26 0x1a4637183ae8c27 0x1b8c4a446a983b2) (w 0x1a4634881008d93 0x82c4588b9321bd 0x22c44d9888d125a 0x2904309470591a6)) (q (w 0x47c760461388a6 0x3d54733851b0e0f 0x1b8c447471f944e 0x1aa6354871f042a) (w 0x21bc77c811f1cb5 0x114c38f820b042a 0x1c7e289850909fe 0x447b884430a6d)))))) (q (q (q (q (q (w 0x13fc28480c1001e 0x22ec03586908023 0x16ac49740c19126 0x3042c580bd075e) (w 0x396c077811f1cc2 0x114c354871f0022 0x142428984ed144e 0x3bc080401189fe)) (q (w 0x1b6c03582151d82 0x229449088810c5e 0x197c00d83430bfa 0x190451384530022) (w 0x4628986130aae 0x44734865f0065 0x22ca008c64108a6 0x85444040339182))) (q (q (w 0xce019801b114a 0xb2475686c30b9d 0x1bc460d8579033e 0x16642cd89df11ea) (w 0x163c1c589a71ee2 0x13fc28484ed0bc6 0xcc22980111f8e 0x184c2ab85130dc6)) (q (w 0x5bc3bd40c1944e 0x2524247832282df 0x3bc3ca88f5140e 0x30440e87851f66) (w 0x13b422989a71166 0x144c37180330022 0xe2c51386130aae 0x146c06240118022)))) (q (q (q (w 0xeac0b140338a3a 0x440b1c5570183 0x158428484ff0066 0x15840b140118c26) (w 0x1ec87c41638c26 0x12c435d8bae833f 0x14402783848717 0x1740e443ab8926)) (q (w 0x198c13186048393 0x1b8c1d782d4891f 0x58c32485990cbe 0x3bc216aca270cbe) (w 0x14de30985570cbe 0x184c2ab82d51de1 0x3844b042d58cbe 0x22cc74c89c11d52))) (q (q (w 0x197c16a85370dc6 0x184c2ab8a2708a6 0x114c2e782d582c6 0xa9485d86148a6f) (w 0x214442387a715be 0x2674317826d0dd2 0x18bc41942a59242 0x15e437189c08af3)) (q (w 0x6c324801b0b86 0x18141288537054a 0x289c22982d51cd2 0x4430985570c82) (w 0xebc0b48026854b 0x58c51386490dc6 0x39ec77840278036 0x184c2ab82a51352))))) (q (q (q (q (w 0x3dea013c02702d3 0x21425382d5821a 0x155c6d28e2f0926 0x9c0cf85f50c26) (w 0x1a2c22986410022 0x1c6c18783a4875f 0x9c32080110c26 0x13ac18580ba861f)) (q (w 0x114c320819f053a 0x443098485061e 0x9c7e38c1b0d16 0x1b1449a40bb88a6) (w 0xc1405d84930562 0x184c2ab819f075e 0x1b54013836d0022 0x190422986050bea))) (q (q (w 0x67e2048b288177 0x5b414ec0ef1ef5 0x14b4324830583fe 0xf3460d819f13fa) (w 0x289c324430b8036 0x3dda187c1690036 0x270414e816d02de 0x6c18781ff0dc6)) (q (w 0xc2c1c5819f0bea 0x181436a80271f8e 0x2ec20a864108a6 0x289c30985571d4a) (w 0x14b40b181690b36 0x181405d84150716 0x1b5400d86411d4a 0x9c7e381690616)))) (q (q (q (w 0x289c309855702c6 0x1ad4013825d08a6 0x2ee0b4801b054a 0x9c320825d1621) (w 0x6c36440278176 0x184c01385571276 0x2ee0e483aa804f 0x223c46a849b0585)) (q (w 0x269c4e6892f12c2 0x3bd437186ff1166 0x9242758a130ce6 0x174c03a804d0146) (w 0x407424986ab1d2a 0x11b419a83cd159a 0xcc32f84430176 0x17f42d38d190a3a))) (q (q (w 0x3dec7608e5b1e66 0x442b08a270a4e 0x114c320848f02c6 0x9c1a986a30062) (w 0x2ea051c6130aae 0x19042478011203a 0x5a6013835308a6 0x3e2c4ef8acd0175)) (q (w 0xc8c4b0816911ea 0x155c51388b3134e 0x190424780110c26 0xd4c351803108a6) (w 0x43f2008c0a3004e 0x197c18f85fd06c2 0x9e051864108a6 0x2b3480e8c530d55)))))))) (q (q (q (q (q (q (q (w 0x1b8c00840a3879a 0x3e2c4794011804e 0xfac80e89dd12be 0x149c51d80bb159a) (w 0x444d28453091e 0x2c4436e86130aae 0x1dec18240278c82 0x277460d88f312de)) (q (w 0x16d20b4c13711f6 0xfbc51a89dd1d2a 0x26cc1e6816912be 0x114c320848f0ac2) (w 0x155c4d28947026e 0x149c30980111476 0x35411a82e882d3 0x1d4249805901a2))) (q (q (w 0x9b41bb888d069a 0x149c51d843d125a 0x155c4d285611366 0x26fc32084530c0a) (w 0x184c4a380071142 0x162c34040d18022 0xe7474f88d30efa 0x395410180ef023e)) (q (w 0xf20b7c6050cae 0x5bc4af403d8b16 0x9c4a3813701a2 0x15844d985271476) (w 0x184c2ab8011134a 0x25fa013c64108a6 0x3467998c0b021a 0xd9a0b7c2d512fd)))) (q (q (q (w 0x25fa0cfc6dd021a 0x44013819f1096 0x24b2013c6411622 0x207421e87851756) (w 0x166447d85e312be 0x5bc0b4872113ba 0x1b542ab89a5128e 0x181436186bd09da)) (q (w 0x149c51d888d042a 0x2f442b080111366 0x2c4436d80270a26 0x5a630984530c82) (w 0x1c541e6900502e1 0x207440887851442 0x1ac10a85990bc6 0x2b34390419f9476))) (q (q (w 0x186c0cf892c846b 0x5a411a89dd02de 0x1af4361888d17a2 0x13b4289848b0d8e) (w 0x181436a86db004e 0x15844d985271622 0x184c2ab8011134a 0x9e2298641091e)) (q (w 0x47c469858b0e09 0xcc76089b301de 0x13b4289850909fe 0x184c0088561144e) (w 0x23ca0b4c02704ba 0x2ec4bf8bdb155e 0x149c4088a210146 0x3252051c353134a))))) (q (q (q (q (w 0x166447989dd20b6 0x155c4d285e12142 0x9942298641091e 0x26cc2938a3b042e) (w 0x5be30985610022 0x1bf41d380a311a5 0x28ec0b788131406 0x5a42fe86570a4e)) (q (w 0x123c01382650aae 0x444d984530c82 0x15b2051c6130ac2 0x25fc05d8acd203a) (w 0x234c08f8ec10a3a 0x149c51d80a30b16 0x5a41a985611366 0x9c1328557134a))) (q (q (w 0x19043098011091e 0x2aa483e40a388a6 0x117c1ce83830926 0x2bcc5df86fd024a) (w 0x16645d388131406 0x1b420b7c58b0416 0x277439883a11942 0x36e433788d302de)) (q (w 0x17f432b80a312be 0x149c51d864108a6 0x99412e85611366 0x269401b8353004e) (w 0x5a430985570022 0xe8419b86cc8147 0xd4c01b866f1fc6 0xdf474286cc82df)))) (q (q (q (w 0xdc22980bb0742 0x5a405185f706a6 0x67e320802704ba 0x23cc36983131971) (w 0x2b3480e89dd0e7e 0x5bc4af8217033e 0x28ec0b480a30bee 0x26942b089b30a4e)) (q (w 0x114c320848f0aae 0x184c013825d0df2 0xf483940a38022 0x257c4798b15007b) (w 0x177c4ee83ef1836 0x5a64be8a3b079a 0x1c9a01ec2170079 0x1a342d386d71a6a))) (q (q (w 0x47c6728f7b1d82 0x123c0b4858b11a6 0x23ec4ee84530c82 0x251c513803d11e6) (w 0x26cc2ab89a50146 0x149c51d897d0ac2 0xa4a0b7c0110c26 0x1b1418884eb08da)) (q (w 0x24dc0758ecf0172 0x5a42fe85a71a6a 0x23cc672868d058a 0x9c12e8a27007a) (w 0x114c320848f12fa 0x28c4a388fb13ba 0x149c51d8557134a 0x4430985611366)))))) (q (q (q (q (q (w 0x2e6229811f1ef6 0x2a8c37e84b90bc9 0xb3c1ea8a03103a 0x5c45cc877d0f0a) (w 0x1f645fa40eb842e 0x2f9430c829f104e 0x3ac031849308be 0x36944df867304da)) (q (w 0xd444e4897d0bea 0x277409b82171d1a 0x1d42075c3a711f6 0x2ecc00c87af1a46) (w 0x1f643c289f91b76 0x195c37e885d10ae 0x163c2cb80eb0bfa 0x2e446984b3074e))) (q (q (w 0x277401e88f302de 0x27244be821711f6 0x24b40b48a3b026e 0x28c4a3802704ba) (w 0x26942298641091e 0x442b089b30aae 0xf62938a270c26 0x163c2cc8cb713b9)) (q (w 0x26942298641091e 0x442b089b30aae 0x1e1403040b98c26 0x115440e845f00c3) (w 0x1904105858b0bc2 0x182075c9a5026e 0x25fc062880908da 0x396c28e85a70a82)))) (q (q (q (w 0x47c09b8ec11ef6 0x2e413280eb11a6 0x114c320803d12be 0x269401380a3128e) (w 0x28ec2b089b30aae 0x18630980110a4e 0x23cc1a689f31a8d 0x7cc10a81ff111a)) (q (w 0x3ac46983b900c2 0x28ec01e895f0172 0x155c22980a3128e 0x184c00885611366) (w 0x8545b3403d8a4e 0x22345b68785103a 0x974496803d0a26 0x28c4a38137004e))) (q (q (w 0x15844d98557134a 0x184c29380111476 0x3b0408f88d2804f 0x13fc01980270b16) (w 0x444d9803d0a12 0x40a013c6130ac2 0x114c01389db0cbe 0x1cf2008c0110c82)) (q (w 0x4d4110862121ba 0x15845aa838d025a 0x26cc469888d11e6 0x85c104821303fa) (w 0x289c458801112be 0x1ff42ec402783e6 0xf603a8661001e 0xca41288c4d0d65))))) (q (q (q (q (w 0x20fc01e888d0092 0x300c43588670f4e 0x19144df892d0cea 0x1b6c4ee86290c6e) (w 0x25fc29889f105a6 0x1d2475d87690b1e 0x15840f989d508a6 0x26cc5aa838d1e62)) (q (w 0x289c45880270022 0xc4c22f865a807b 0x10340ed8491128e 0x2a403a89bf125a) (w 0xfcc21e856b0f3a 0x25f44ea845312fe 0x26945aa838d1392 0x158485b89dd1e62))) (q (q (w 0x18dc23e40618022 0x18400386971f72 0x1b7c36d851d20f6 0x114c29885eb026a) (w 0xe34798856103e6 0x7ec4ed89b316aa 0x7d447980270822 0xf44698207111a)) (q (w 0x198201eca271162 0xc04248406180ea 0x2c46a3819509c2 0x1ff401940a38a02) (w 0x1da4051853108f2 0x223401381f308a6 0x234c0ff88f3042a 0x289c458803d0416)))) (q (q (q (w 0x1ff401987068147 0x23cc10a888d03e6 0xf410588d303fe 0x472019ca271162) (w 0x251a05cc2390582 0x5644df89dd0826 0x194c31b892d1a6a 0x351c24981af032a)) (q (w 0x1d4019850108da 0x114c05c80a90ffa 0x9c0f9801113aa 0x7fc4798215111a) (w 0x22c401e820b11a6 0x28c2ab89a5144e 0xf410588d30216 0x2cd2013ca271162))) (q (q (w 0x188c44689bf0c5a 0x14412886571802 0x2c442fe8d1900ea 0x26cc0858f7b0722) (w 0x114c2b0848d090a 0x47c51388b113aa 0x114c08f85390022 0xe7409b8bca8067)) (q (w 0xcac6008523128e 0x1ec042825d01a2 0x444ea892d176e 0x18c0138a271162) (w 0x3240d990aa807b 0x1dc4537853f0147 0x1f4c3ea87d70efe 0x42aa05cc4f7064e))))))) (q (q (q (q (q (q (w 0x13dc0da81b114d6 0x6dc3b880c8818b 0x3140b987cd0f02 0xc9c27b80b90a7a) (w 0x29cc0df87188173 0x1dfc537885f02e6 0xe7467487d30fae 0x1d44bf80d91552)) (q (w 0xf405c888d00fe 0x27244be852712be 0xcc4698063004e 0x444ea8a271162) (w 0x13dc19480a2807b 0x1d9c11c807f111a 0xec53987810ee2 0x25f429381bf0e32))) (q (q (w 0x275403180271392 0x3dc07880ef0022 0x289c458803311a6 0x26fc79589dc8147) (w 0x4dc4a380371936 0x1e145108171024a 0x2754051881d1022 0x22c403180270022)) (q (w 0xaa2051c03d144e 0x9442f286fd0d5a 0x26fc59d858b0c5a 0x2e626c803713b6) (w 0x25fc6f584850e01 0x17d431b8d1918b6 0x114c4a38ced137e 0x5cc3bd8805052e)))) (q (q (q (w 0x289c45880630146 0xe7405c40c5804e 0x1fac4bf810d1552 0x31433783531cde) (w 0x1e1450187a3103a 0x28c0b9877d0f02 0xcc4698063004e 0x444ea8a271162)) (q (w 0x43472a4033807a 0x10f4042825d12fe 0xf401985c30c8a 0x3cc44d2403388a6) (w 0x5aa019c033007b 0x28e09b826d1b0a 0x6f205cc66f0705 0xca4051894715c6))) (q (q (w 0x1444df8629111a 0xfcc2158075009e 0x3bc0148c010472 0x289c45889d508a6) (w 0xe342b08063004e 0x3cc44d2801116aa 0x114c29c80331366 0x1c0401989b30ac2)) (q (w 0xcc4d9856108a6 0x13642aa89da8067 0x27a2062c59b0262 0x217c01040d18f66) (w 0x12843bd88110186 0x25f42cc8c3b20d6 0x9e401c40219392 0x15845aa838d0f3a))))) (q (q (q (q (w 0x28344ee80211366 0x234c49684530172 0xdc73f89bf1b72 0xd4c73780d1134a) (w 0x9c01990490cde 0x444ea8a271162 0x9e43cf80388043 0x114c2b08b55071a)) (q (w 0x277201cc0330022 0x5b4326877b1876 0x166c06280ef097e 0x416c47980391366) (w 0x3444d28021024a 0x19bc46989bf1cde 0x27546dc803706a6 0x9c51388b10022))) (q (q (w 0xe607887188043 0x2044712885f037e 0x9b43b080c38ef6 0x1b7436f8042818b) (w 0xee41b583650db2 0x43411c4043823e 0x31206ccad31bca 0x30a075c62d04e6)) (q (w 0x398c4ee88d3143e 0x11cc3528b2d14a2 0x34642d4897f0076 0x114c29385f50c6e) (w 0x9c4e488b112fa 0x24b45138021128e 0x444ea80332092 0x10c07588d28187)))) (q (q (q (w 0x149c09b80c3137e 0x22c44be801113aa 0x844a380271392 0xcc824892d144e) (w 0x19444ee403d807a 0x31742f587330482 0x201c798856112fa 0x110c1cc846d001e)) (q (w 0x9b40de86cf0dae 0xfcc09b845f137e 0xe3438089a50922 0x26cc2b08b551e62) (w 0x24b40108947007a 0x444ea84532092 0x860198a271162 0x2774479822b15b9))) (q (q (w 0x22341e683d907ae 0x4dc136806b06e2 0x16419389470146 0x3bc4968c1100ba) (w 0x19144df86df0886 0x6f45eb86cf0c52 0x2694215849107e6 0x2d54798838d0e02)) (q (w 0x444ea84530ac2 0xcc0138a271162 0x251a01ec02112be 0x14c40778ae31746) (w 0x346c49640438a72 0xd9412e8809073a 0x1b7c2958dbf1d26 0x1f5c40e82b880b3)))))) (q (q (q (q (q (w 0x234c3c187850b22 0x3bc08f816d142a 0x4dc52a80591d82 0x275401389c912fa) (w 0x2694010895f0022 0x22c401e89b31e62 0xd4c6084059944e 0x26fc0218059128e)) (q (w 0x1c02e847300be 0x26940138453001a 0x117c51388b11e62 0x147424183908087) (w 0x37146e585391ef6 0x32aa021c4530086 0x195c7478b330516 0x17f42768b2d0c42))) (q (q (w 0xcc22984930d4a 0x9c67487d5107e 0x844af801113aa 0x2b340e64059873a) (w 0x2b8c5c88159024a 0x26fc133826d128e 0x16431486370546 0x1f3c3e989f90f42)) (q (w 0xe74496832719d2 0x2e2c128825d12fe 0x14ac6df8e6f06ca 0x1b7c36d851d0a36) (w 0x257c00889d5004e 0x26cc79889a50042 0x175202cc043007a 0x19dc40c8a710cb2)))) (q (q (q (w 0x276c2c583a7099e 0x17e427c80dd00d2 0x26cc4e4897d04a2 0x27544af83270c52) (w 0x251c09b80c480bb 0x27244be805d16ee 0x189a02ec9d51366 0x29bc3dc8277037e)) (q (w 0x1f4c3eb812b0efe 0x1741ce8ce91772 0x19144df892d064e 0x27244be85270c6e) (w 0x257c00889d5004e 0x26cc79889a50042 0x3bc51388b1007a 0x25fc01d811f11a6))) (q (q (w 0x114c7dd8ec1021a 0x4dc64389468147 0x30e5998bb9024a 0x2caa062c0ef073a) (w 0x33a40b682a3073e 0x1f643c287a70cfe 0x13e435c80691086 0x80c06e82510cae)) (q (w 0x18b433b89db018a 0x27544e4897d064e 0x234c07789b312be 0x131459740c5823e) (w 0x4422985cf0372 0x2774304861e81d7 0x1a941af89471be2 0x26fc2fa88a1006e))))) (q (q (q (q (w 0x3ac4968327018a 0x25fc051849309da 0x1647dd8ec1021a 0x22c400889d508a6) (w 0x257c0198027144e 0x269401e89b30042 0x276a02cc0431e62 0x17433b839d0186)) (q (w 0x234c4df892d064e 0x18dc32284ed0076 0x12444bf80ef023e 0x1c0429c86cf092a) (w 0x3cc44d2804300b2 0x289c45884530a4e 0xf44d98033004e 0x844af801113aa))) (q (q (w 0x3f043dc86268043 0x9e0df885f0256 0x6fc01380390875 0x1d4a013c85f14e6) (w 0x118458f40338b4a 0x1e34012403d8b2e 0x10e2808620804b 0x36b202cc72f1dbd)) (q (w 0x206a02ecbf707be 0x46c0ea40a38b86 0x53c0c040c3812a 0x13cc6e7407180e2) (w 0x28e051892c818b 0x3ae29081570aa5 0xfb207bcf0d0dd9 0xe3c28141038dde)))) (q (q (q (w 0x22c2096ca27023b 0x4b4452882f0036 0x4d618d88a2825b 0x4b609683bf1e62) (w 0x1ce42ad84350891 0x26004816082d3 0xad40b0c5210555 0x13f451684fb0012)) (q (w 0x1ce41b6866b02d2 0x262ad812d02ca 0x47400487391839 0xeec1b2400985e2) (w 0x401c1be411d86ae 0x6c417412d86a6 0x42ba0b4c53b0c92 0x22c20b5c15f050e))) (q (q (w 0x156c0e2416f8dc6 0x67e7fe80a2832b 0x3f607e828d11a9 0x22020d7c6e51271) (w 0xdfa0d8c87f0002 0x97405141b3a03a 0x2413c893a836f 0x1c9c2e68da28373)) (q (w 0x1f2c4d241cd975e 0x26942ed816303b7 0x61c0298e7082c7 0x61e2ac8119029e) (w 0x28a0faced90c85 0x1b8c4d941fb856e 0x9941b583bb0106 0x1b9c0414203822a))))))))) (q (q (q (q (q (q (q (q (w 0x1b944d942078776 0x8d608a8c788457 0x8fc71986f70105 0x80e0fa81150406) (w 0x157471f84e50105 0xdaa124c23f077e 0x924083425d8772 0x26cc101864303ea)) (q (w 0x80e32182030492 0x262a124ccdf1561 0x7d60fa82778456 0x1592145c3bb0889) (w 0x190c10181f5047e 0x80e082898683eb 0x92212ec11104b9 0x5444f4817f084e))) (q (q (w 0x9261dd8abb02f6 0x472038c0711081 0x61c327411d820a 0x94a0c3c1190ab2) (w 0x2664124893910b2 0x190c0c183bb030e 0x294437286e30106 0x15d2124c6e30106)) (q (w 0x3efa0fcc58503f2 0x14c2a9869f0352 0x60413186df06aa 0x44412e863300e2) (w 0x53c2ed81f911a6 0x265411a811d12fe 0x14e47989dd030e 0x14c11881f911a5)))) (q (q (q (w 0x27740c3899511e6 0x92432181f50c6a 0x1c60c3839480a7 0x38fc4bf411d8106) (w 0x4720c3c55f0aca 0x14e124864300a6 0xe5208ec0210729 0x6a61dd80831db2)) (q (w 0x14a0fac7751119 0x14e12486430352 0x153a0fcc151190d 0x53c4bf4231955a) (w 0xd541cd4145828a 0x9240d4864284bb 0x92403886428353 0x297c52740718352))) (q (q (w 0x1c3c20880710106 0x14e12480530352 0x2652038ca271329 0x4744ed41a98042) (w 0x8e40a38c968493 0x51e11a87df044a 0xfbc1648c6d085d 0x30bc1aa8263044b)) (q (w 0x47452f423586d6 0xd943878411046a 0x262c2cd88e4846b 0x8943968444851b) (w 0x8d41b28355185e 0x24e2112c36b04c6 0x1c4029801b04a6 0x17cc26c82250d56))))) (q (q (q (q (w 0x1c211ac08300a6 0x1c637180530be6 0x14bc49c4235846a 0x20c39b8c508527) (w 0xa7e2f98052853b 0x51c14f8a270525 0x1b8c4ee414780a6 0xa7455d8225028e)) (q (w 0x81c0a3c235185e 0x51e1458146840f 0x502112c6e311a5 0x81c4ca41419c62) (w 0x11120a3ca27028e 0x24222420784f2 0x46437282071272 0x1b9c54c4207828e))) (q (q (w 0x46410388370106 0x81e029853b028e 0x8d60388a510105 0x2a6449c82530889) (w 0xa2e35181470232 0x419c60182710171 0x17cc4c5828b0b32 0x18b411a880b0cea)) (q (w 0x46408881150472 0x81c0298147020a 0x23c22240538146 0x39414f8a99040f) (w 0x14e43a814700a6 0x1c7203bc0770145 0x230c4cc423586a6 0x24e4038808304a6)))) (q (q (q (w 0x25cc029898d046a 0x1a8c0a38119053e 0x26647678dee84e3 0x20c12985f50c6e) (w 0x8fc11d817f00e2 0x24e403c847304e2 0x25cc029898d046a 0x1a8c0a38119053e)) (q (w 0x14c1038aa080a7 0x51c08c829f132a 0x1c615980a280a7 0xda203cc90f0471) (w 0x54464a40838236 0x5fe0b189a2828f 0x2e02103c4b90949 0x8d61a9837d04f6))) (q (q (w 0x238c04a807d0199 0xdf40a68143060e 0x2e045668235184e 0x4441b28b8b102a) (w 0xdb465d8f5f10e2 0x214a11dc70f06a6 0x29840ac81531cfa 0x8ec58a813906a6)) (q (w 0x7cc10882050432 0x5bc05e423b8822 0x8fe11d88a7034a 0x27a420282910701) (w 0xb64664425386a6 0x2b341e1809716ee 0x15dc393427186a6 0x1a74007897b03a2)))))) (q (q (q (q (q (w 0x33c1a285050a1a 0x15c0288097194a 0x14545a3800e8517 0x1414007405980b2) (w 0x1641a7828901aa 0x2d84164825d0332 0x15c1438b810516 0x94c138838500a2)) (q (w 0x3e449841106a6 0x224c6548e8b1599 0x16611f889503ee 0x6661e1809703a9) (w 0x3d5437885b11df5 0x33c18185050a1a 0x14541a741d5819a 0x33e06680cf03aa))) (q (q (w 0x228c0eac5610ed1 0x25442988b10dca 0x75440040cf819e 0x756453885302ae) (w 0x33c0ea802b1675 0x3d52067c199114e 0x2ce3788b610166 0x301c29285b71df6)) (q (w 0x2cc2008efa83ab 0x75442980e7148e 0x40f40cc80cf017e 0x10440f9800f00b2) (w 0x7dc449823b114e 0x8fc44a820110da 0x214c073825c801f 0x6644f58c2f0592)))) (q (q (q (w 0x4b44f4823504f6 0x166449903d200e 0x2b3419e82570c35 0x164140807306fa) (w 0x7dc100886d001e 0x7cc1a9823f112a 0x1660a88c54801f 0x23144648db1118e)) (q (w 0x36c402c88e680e7 0x1cc0fb88e911ca 0xafc12b8ebf1f22 0x16604381f306a6) (w 0x8e2039cc9311c5 0x16464a81431c3e 0x3c32a8cbb0476 0x21f410088e280b3))) (q (q (w 0x50c0828814810f 0x104470f80870167 0x3c02c86551976 0x21842b1880e80b3) (w 0x32ec6438f3f0522 0x5340a18072810f 0x7dc039c8e9010e 0x3c65d823b03e6)) (q (w 0x32ec039408780b2 0x33e0fa897e80e7 0x4c4b381130ff1 0x21fa089c143029a) (w 0x62c089877502f2 0x53406786e51512 0x324c089412d8286 0x4b40bb81670dca))))) (q (q (q (q (w 0x16404380730402 0x4b600781f30476 0x309c1be880d0d7d 0x2540cc807d159a) (w 0x232444188550222 0xd4c0a68143025a 0x16404380730402 0x1ce0f9823b001e)) (q (w 0x4b608881190a69 0x3cfc14880510302 0x1640438073190e 0x22da007c1f3001e) (w 0x3c10481fd14f6 0x1ce37288e480b3 0x34c043cabd16ed 0x25c26d880e82cf))) (q (q (w 0xd4c1638acd080a 0xd4c16381c313d2 0x16400781fd03e6 0x98408488e28333) (w 0xe0464a90070502 0x1640cc89e914c2 0x16600781fd06a6 0x85c02c8a7b11d1)) (q (w 0x39f202cc00f03fa 0x2324474904d06a6 0x2234372887e8333 0x54c73e823883ab) (w 0x7d602c835302b2 0x1414479874900e5 0x291c74e800b0b76 0x238c25f80e701d2)))) (q (q (q (w 0x39e654800b980e 0xf0c04b80870199 0x1540278acd07fe 0x652005c00b01ce) (w 0x7d40e1800b0b6e 0x7f410480590332 0x7cc0078165042e 0x69411288d48017)) (q (w 0x1640cc800b116e 0x3c10b81fd0412 0x8240fb88948017 0x3c3438892801f) (w 0x23a40fe88a6801f 0x274c4534055962a 0x7dc47140598272 0x21e08a81050026))) (q (q (w 0x203a005c0370015 0x3362b1853503ee 0x238c106807d10e1 0x1f443740e7916e) (w 0x39c0fb82010026 0x614729818b0286 0x21841c040e783e6 0x39c08c808720ce)) (q (w 0x21e0f98353019a 0x25ca066c1f32095 0x205408a810505ee 0x10440438149019a) (w 0x10440a48814810f 0x1d52066c0870222 0x21c00584110222 0x324c17b811281cf))))))) (q (q (q (q (q (q (w 0x33a074c143029a 0x33e0f988f30402 0x1ca089c6e50225 0x1f40bc81d50402) (w 0x50c0be80cf0226 0x21c0d580e7029a 0x3a40c0407d819a 0x4440f9807d0356)) (q (w 0x814471407d810e 0x5340a18c9310aa 0x418a043c07d0292 0x9da066c0870016) (w 0x1f603e80cd0232 0x1f483182110259 0x214a005c00b010e 0x118c7ce407d97d6))) (q (q (w 0x7f402a8169114a 0x1ca043c00b03ae 0x21c37188f51cc6 0x21e0b488a480e7) (w 0x2cfa066ce8b2039 0x288c3f7815918e6 0xd4c13083c3012e 0x310c0f081ca819f)) (q (w 0x2fac3f740e7812a 0x27a40ac815309c6 0x6ac1a980cf203a 0x7cc0ea85110dca) (w 0x2c043821300e6 0x3a608f8bd6819f 0x3344f440cf819e 0x33c089c15d019b)))) (q (q (q (w 0x85c441407380e6 0x86445340cf90da 0x44c02a41198426 0x302089c00b00e6) (w 0x2c0898087042e 0x33402a407380e6 0x39ac1be40c18016 0x25480e8b810056)) (q (w 0xae5c5836506ce 0x6ac1a9903d10a6 0x413408d802a812b 0x5640a98095042e) (w 0x15408c80cf0182 0xae00581f306a6 0x416c05785111c2d 0xd4c201837d05fa))) (q (q (w 0x416c08d80e680ab 0x22c202ac0551702 0x7cc02a88f303fa 0xae01580730016) (w 0x5640a9903d00f9 0xd4c4368201112a 0x15601581ab0016 0x5640a98e7d10f9)) (q (w 0xac02a82130386 0x2c458402b86a6 0x334479405580e6 0x1cc015805503fa) (w 0x234c10488b08057 0x40ac04d816680ab 0x341c981e90b7a 0x2a41fe901d02b2))))) (q (q (q (q (w 0x128c63982dc80e7 0x564003835300e6 0xb9406940738152 0x2a4288807305b6) (w 0x1640f982090fc6 0x2c015800f203a 0x1d946538b8a80e7 0x1641a98073010e)) (q (w 0x2c015800f203a 0x27a4005802b00aa 0x2c015800f02b2 0x4c6ed8bea80e7) (w 0xd4c4f481530846 0x824039800b001e 0x6c21140138056 0x2ccc5be407d918e))) (q (q (w 0x26e3b28422812b 0x108c03e8ddb05c1 0xd4c10480130136 0xac02c800f0822) (w 0x2f2009c0730016 0x27a480e86e3012a 0x4c043815d190e 0x154005802b001e)) (q (w 0x73a005c00b0056 0x1ba2007c1930212 0x4242009c5a107c6 0x16543938aa30ce6) (w 0x29bc41f85e10b1e 0x213c42684ef09e6 0x1222015c6e903b2 0x188202ac93b0036)))) (q (q (q (w 0x28a02cc5c10b8e 0x17cc41240738c8e 0x21e1ae81ea80fb 0x134a04dcddb09c5) (w 0x157c31d40c18b6e 0x33e37a81e2819b 0x1ff2073c34304e9 0x171c2124109843a)) (q (w 0x4661fc85e68227 0x9a2096c3530819 0x6c00f41398c5a 0x56602985068287) (w 0x43ca0b3c1fd1d41 0x17140cb41798e56 0x60631782fe82fb 0x28a0c2c33b0145))) (q (q (w 0xcfc051418b867a 0x65e12b80a2832b 0x28a0ccc32f0145 0xd2405141c3868e) (w 0x73e31c80a28397 0x28a0ecc6450145 0xccc05141e18c7a 0x7a619880a283c7)) (q (w 0x28a045c08b0145 0x204051408d811a 0x1ee03d80a28103 0x28a0f5c25b0145) (w 0x9f405141f584f6 0x81613f80a28403 0x28a106c2850145 0x21405142198506)))))) (q (q (q (q (q (w 0x89614080a2810b 0x28a11ac2af0145 0xac4051423b855a 0x8fe14b828e8147) (w 0xd3a129c2970521 0x6dc3004257852e 0x157c046849484b7 0x986513895084bb)) (q (w 0x8e2134c2171b11 0x12042a64271844a 0x113c69082758aa6 0x181422b81550c0a) (w 0x9ee2d08f0484ef 0x6560ca81e30591 0xc9c7ea87791e2d 0x115c82f427d87ae))) (q (q (w 0x1cc24b427f83d6 0x16e44724281811a 0x2a412942839312 0x35c02680d2850b) (w 0x6240a68238809b 0x1dc11c40d39fa2 0xb411c40d381a6 0x17d434c84df0d06)) (q (w 0xb62378a650c6e 0x189206bc3130145 0x8c20a6c473041a 0xd8c08a81750dbe) (w 0x3420c4c7df06d6 0xc1ba40d187ea 0xb2001c3e7025e 0x7ac1b54231921e)))) (q (q (q (w 0x2b443894289822a 0x7ec85180708517 0xa4651384ca851f 0xdca149c1b71675) (w 0x8d214bc31d1eda 0x4b214ec37d0f92 0x4b61db8b7f03ea 0x53214fc19707dd)) (q (w 0x7ea0a6c0730d0a 0x80402882c9032e 0xaae36a8f20854b 0xab60f082051f95) (w 0x24e20acc17b02b1 0x5ee4a8800904f2 0x83e32f8037041d 0x9e603981b70c09))) (q (q (w 0xabe50d8ac90471 0xa12152c2a50469 0x4b40cf4285815e 0x25c0c582ea825b) (w 0x65c2ff418b832e 0xb8c0fd42b18cda 0x65c5bb42b385be 0xd4c60c80d2832f)) (q (w 0x3cfc08a827081a7 0x427208ac0b3102a 0x3cfa138c5cb080e 0x65a15ac22502be) (w 0xa444cd4197878a 0xade64f819e8523 0x172c203815d0125 0xafe16683208573))))) (q (q (q (q (w 0x2cc0bb817501a5 0x8e2069c293022a 0x78c15281fb0102 0x1cc0888f910762) (w 0xda208ac1b70406 0x2b431041758dbe 0x13602680d50132 0x2b615a88210525)) (q (w 0x10b40c2819919c9 0xf920bbc3fb043e 0x5ec625418581de 0xb06277859e856b) (w 0x62a163cc851781 0x115c7c6418b8cda 0xa341e88024859f 0x8444b2898f11ca))) (q (q (w 0x12dc01940259316 0x21443c28e652142 0x213c537884713f2 0x1c417e8b3285a7) (w 0x7640db81fb0312 0x6260c1855f011a 0xdf466681f51665 0x65c5068acd0f66)) (q (w 0x3fc31042d586a6 0x43740c58cef19ca 0x3c7a0c5c6eb078e 0xdac36f882108e2) (w 0x112c60d42d986c6 0xb7610e87231bea 0x346413a815b0471 0xb7436a86d704b6)))) (q (q (q (w 0x22c2e581d919e6 0x5660ac8f6485bb 0x18fa06bc26701ad 0x7d45c042338466) (w 0x7640db819f053a 0x7a467242e186a6 0x19ec054809701aa 0x80414740978116)) (q (w 0x3560468f9100e2 0x21fa171c1e303f5 0x20fc37582bb0316 0x14f20c5c6e9109a) (w 0x21fc86690ab0df6 0x62c4cb874305ba 0x29bc41f8e0f11ca 0x213c42687d90ebe))) (q (q (w 0x35445186e910a2 0x264c31581d9036e 0x254449c898b131a 0x154a056c0ad0dca) (w 0x11c40ad8ca702ea 0x40400b81ba82eb 0x4f40d68c5f0252 0x17842b78e11008e)) (q (w 0x6fc26a81e50afe 0x1e143c78adf14de 0x211c42787d90ebe 0x62445186e910a2) (w 0x264c3158965131e 0x263416a89390422 0x25444c580ad118a 0x312a00bcc4b0dca)))))))) (q (q (q (q (q (q (w 0x312a00bc0170e9a 0x5e00b80479cf6 0x7640db80d301a9 0x183c38b80a2815b) (w 0x393c691826708be 0x640b8800500c6 0x1d7c09b9009140e 0x211c4fc88510f0a)) (q (w 0x18ac374884d107e 0x24e206ac1b703b2 0x259406a813d85c2 0x15a445182170356) (w 0x26244a8898b015a 0x1b944c68993002e 0x159c0468232815b 0x195c81f836881ab))) (q (q (w 0xc4c20f86b3073a 0x348c133860f0146 0x3bc00280631c9e 0x1f64503801902e2) (w 0x20fc42887850ebe 0x402409b81b7109a 0x18ac374884713f2 0x7b413f82388313)) (q (w 0x19404b85bf0136 0x21fc47285110116 0x6ac0f9821303fa 0x1960ec80d51146) (w 0x76403281890279 0x228c0d5899312ca 0x26244a880ad01aa 0x196372898d002e)))) (q (q (q (w 0xd8c4cb8c3108d5 0x36241ce83a718c6 0x1c414783130402 0x7640db80d303f6) (w 0x2344c689930c56 0x194462898b0422 0x79a04bc6e512a2 0x68462540ad8422)) (q (w 0xa3c02f8497071a 0x2340ec81b700e2 0x504519413d8ace 0x25a0a0c567044e) (w 0x1cac15b4097827a 0xdec3e4823a827b 0x25e06980968313 0x8dc11c80ef17d5))) (q (q (w 0xdf4092805b02a6 0x24e41a9840714c2 0xf405688e503ca 0x25944c781bf05a6) (w 0x1f6446289510412 0x213c537884710a2 0xf64c9862b0dd2 0x40240d683d506e9)) (q (w 0x4f4625405b826e 0xf44c5805b1272 0x1f643af878513f2 0x228c3748851108e) (w 0x18ac03288c5012e 0x25944c789511326 0x1b9400b8989131a 0x17c1474017808e))))) (q (q (q (q (w 0x29e4310403d80e2 0x11e39687bd08ca 0x22c0fd405f8776 0xee40bb40658386) (w 0x374c757887e812f 0x5443cb82ef0b1e 0x4bc1f240d38abe 0x25c1b588e501de)) (q (w 0x4f602988a30772 0x42ac43f81d900c9 0x6dc09e805f01fa 0x262c374884f14de) (w 0x263431580531146 0x17e00b80e50dca 0xa340ff8f7d0065 0xce4c5898f11ca))) (q (q (w 0x38940df80190071 0xcc04b88c50416 0x17c4c4813704e6 0x213c3c289f914de) (w 0x262c3748851108e 0x26343158965131e 0x5c02988a301ca 0x104449c82b50dca)) (q (w 0x5c09686e5002e 0x8d403d82948073 0x72c039811903f6 0x1cc40e5842f053e) (w 0x91202fc6a30062 0x30e431085130b8a 0x1a347568bf90da2 0x21cc3db8b7f0796)))) (q (q (q (w 0xee41dd80530e62 0xe403981cb00be 0xa444534017802e 0x97422b80788073) (w 0x2274106846f039e 0x8e40f5825880bf 0x1884164851f168a 0x17d40e786cb0562)) (q (w 0x3b3c44e8205041a 0x188203cc1cf0bea 0x11443948dff0682 0x8640cb826a812f) (w 0x110411c40e586a6 0x9641568ecf0592 0x17d408b81b70f36 0x5a07ec14d03c2))) (q (q (w 0x165c2f14119806e 0x2b40df81e509de 0x16c421c412d8422 0x312c03c8016827b) (w 0x399435786e8829b 0x1f3c40888471e2e 0x29444a8415392de 0x39449c815302ef)) (q (w 0xb22072c6e5002e 0x12c474887031692 0x30c43108c1b0b8a 0x6dc3658ecf0bfe) (w 0x5c37581cf0bea 0x5344c480e511ca 0x312c37289931316 0x1eb466a81ac81cb)))))) (q (q (q (w 0x3943a6830c829b 0x278447241538dca 0x2a144858535073a 0x39400b872b158a) (w 0x54c4c481191272 0x39415a8c4b0dca 0x5e00b80fd0dca 0x7bc87d82851499)) (q (w 0x3960ae8271049a 0x3f62a8845f0865 0x94a072c40701c9 0x72439383850612) (w 0x90466990b28233 0x3b4c1e486b282a7 0x1b2a0c5c6731056 0xdfa0cbc5f50c6e))) (q (q (w 0xd4c00581511572 0x1d3c0c58726835b 0xc9c20e867f079a 0x19742d983a88317) (w 0x20b432e41bb85ae 0x1acc25c81ba8387 0xe1c393867314ba 0x18c4674841d079a)) (q (w 0x338c3b541bb864e 0x3c7a0e4c8b90582 0xaa0f0c239155a 0x10741e6838707b6) (w 0xae37488510fb2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16979255381),(1,572017629506822169),(2,25389877308237277976117252),(4,139103321989175),(5,12281454625),(7,846764701547470995),(8,1974485),(9,314473343895708103675327553567),(10,21103948867122305497852509274935459865),(11,140201960611880),(12,1261025489527685125),(13,139102516093015),(15,76472380082136227118506009),(16,1745016),(17,11806208975237974056985),(18,3925236083169897622591943309930574560941670429),(19,32156158279432902574538375452002857377925366521881),(21,190836491082354890114101543520435943963674815163007007),(22,9372026980363111424146),(24,106115153993840),(25,58492969091934876946894986414230503449),(27,1892535),(28,123159664394264),(30,70126183936238790938525736),(32,1148557008301646014),(33,119860794851473),(34,139105000063133),(35,77078356133924275756736700),(36,89464680084040120937947153),(38,539804727765020336780639010951),(41,1581209),(42,1139528365683712054),(44,140202699579596),(45,31243166039176475030297335398387464088646855139353),(46,4685864843627962040351),(47,127008022667304),(48,972891332120027271),(50,1044941227429077032),(54,14093884491596093415511),(55,15237582609869884022815),(56,1044926384022028328),(57,16175145000),(59,84121834545192),(60,1148557008704299048),(61,9195020328),(62,68177841971287),(64,84121834528808),(65,846774597487665285),(66,9195003944),(67,1139516821147476115),(69,9731907624),(70,10268778536),(71,16980517057),(73,633902377990552206066352316566),(74,139100503261357),(75,1148557009375576279),(77,81922609545244),(78,1062963875027329157),(79,38387564200847577683779625),(80,140754468323493),(81,8560081975006121230376),(86,12986944727088997343261),(89,105565398442131),(91,314473344153962503114336837664),(92,106115154362518),(93,70125372265993148158066823),(94,16912449560),(95,131402243891334),(96,1148541615004549206),(97,846764701413154949),(98,1002769819385372382696137433154),(102,118211392823449),(103,120410953179295),(104,1148536115432972420),(105,479153299927416814430562652887486309343316),(106,123705595469864),(107,8560027915310200061991),(108,14430150790),(109,132506655056079),(110,9335133494965008072892),(112,1135024766794563705),(114,5172608729671458891222941181403177),(115,1139537163924963430),(116,15101239453),(117,999917328065290387),(118,118207836004499),(122,876630),(123,2576106205723566224386490624090137),(124,4169401060404111065105),(126,8377184876975509628671066156490793),(127,1148555357825917087),(128,4464580457792821952520),(129,1139516821147476125),(131,123159530381408),(132,923325345322639495),(133,14295474323),(135,65287897924442826694885522),(137,1148544913069760719),(138,132501688492072),(139,16175128749),(140,42374213537564627163338301114913308713),(142,1024120),(147,2150098845719631791801134525636612),(150,58492522465415955934079103328558964765),(154,14228324376),(156,1612350795918204969),(158,77077323039685058148008057),(159,933476915841682148304714448951),(160,123705729687688),(161,9334624524976001572889),(162,968358042658701432),(163,1148536114761793689),(166,239478005799084819327564438349547192587862429046718468),(169,68010121003036020837564549),(170,968361341193584760),(172,1148541614467506329),(176,123709488226451),(177,132506252394582),(179,11806208971389683359769),(180,83571004596248),(181,7932924208295196221575),(183,10201571352),(186,4503227310307568701659317993144455),(187,1148557007428157504),(188,140204712927391),(189,1139534415010627648),(190,631421964071209484638166966429),(191,123709420339286),(192,38387859380282902230523945),(193,14429716633),(194,45036951361138464110354454),(195,968361891083616376),(196,57733181580107307199561768),(197,275399525375771354362797125775750491606459893850308637),(198,85839452097665674579779604),(202,132503634845736),(203,16980435149),(204,106114751782952),(205,139104395993264),(206,626465669482802030621150617732),(207,12617965608),(208,1148557008301678808),(209,1491011),(210,1148557008301383839),(211,3837386676580274069545),(212,983124),(214,11806884581709579821104),(215,116560447348790),(216,1139528367697166352),(217,824256599887700118),(219,1351720),(220,1139534415145738326),(221,33618106124972089155614885935657556575118902427676),(222,15101239506),(223,12987016787980898795549),(224,67102393467518591308046478),(225,1806011627611979820),(226,1013431976445845649),(227,62870636581021727692275848),(228,479164097896708586432537708442763116404761),(229,132504104607784),(230,631424986680883916090914365526),(231,15638257704),(233,539800194736035733280776142988),(234,14228258832),(236,1908776),(237,14363033686),(238,1148541614736023735),(239,3925099952609621029030692009547774545323360284),(240,8191322758106317996164),(241,132503030849576),(242,435580207154399965940830382033066233430045),(244,97318524297256),(245,11074052136),(250,100617059360808),(252,118209782341785),(253,1044931881580167208),(256,96218475716648),(257,11007107219),(258,127005338427432),(259,4575283467173465800748),(262,127004801294376),(263,139104396099815),(272,9408852904619977990301),(274,100616522227752),(277,15033172053),(278,1139530566317875345),(280,9372026980363111424153),(284,9798992004),(286,2150098845719558013830939430526982),(287,819750800901324841),(292,2064504),(295,9335016377178527531072),(297,1035923583015108649),(298,160531650748420),(299,8855301943827497320489),(301,127558517030952),(303,139652204839033),(304,105563384610880),(308,36573843402994766131363865),(311,89464348038143194538647559),(314,999917328870711446),(315,71335183614902702152343672),(316,132506990444584),(317,38386973855481679487164441),(318,34155954870277360027246623),(320,8892303535410014003240),(321,8302039252440206442526),(324,103364361756712),(325,4685968426419525910560),(327,70126183859667699789512744),(328,123159664861280),(329,12282134568),(331,1000349247404609903721594560550),(332,1040453574142926998),(334,70124671231164953828556840),(336,140754468323500),(338,8560127016499953066024),(341,1139548710609158308),(343,1085491219684073618),(344,1139538264241578024),(345,1067480666646577192),(348,9445881515600095142047),(349,7464553207366021465375787568341009),(350,311992928758686608703401328670),(351,13577312602188096708653),(352,12987016787981033013279),(353,172881056634404904272801227475779668123673),(354,1148538315798208669),(355,633902378470248625022430535858),(356,12483674284),(359,6051239202691822452869),(361,933438829955862691128210087961),(364,8191322746012025741469),(369,8892375574859828232232),(371,129757540360325),(377,8560329700476370165895),(380,9961593115210722435078),(390,138552693170260),(394,11806488200064071442464),(395,14610330271413866733609),(396,4464580475937247166496),(397,10201243672),(399,139104395755684),(401,1135024214086041724),(406,2576165633193640785307732891901977),(417,1139537163924217958),(421,14362001493),(439,89464680079549716725309476),(440,19647332212727234408218646),(454,15101280465),(456,1044959372659277958),(458,14228103288),(459,28412044404924499362005014),(470,1824005133320118278),(472,102815344337044),(474,9335178501820867928221),(478,1044958823038181559),(480,10330361345906179227665),(496,1720444882952609847),(500,132506655138007),(504,138552828133500),(507,9335034403677772824780),(517,2398355975300804952081),(523,132503634845841),(525,7637672709877039988872),(528,38386973733878991050555409),(529,116558702518300),(532,12214509622),(533,1044953875101647044),(536,14228103252),(539,8032705744873831707122461506551840),(541,10330469431197724491796),(543,126458065264742),(550,1139533865390080096),(556,628941247772833425907936116886),(557,139100167708820),(558,14093884491595690663998),(563,13023815693936053395461),(570,1144046262251348174),(571,572010485164548127),(573,8191322728968857239697),(575,11806208975237504278545),(579,34897276695311305196193266727534132517329560764448),(590,17614096571487847502513097820594167829),(594,4575283464424686731308),(596,21103644608692608973194863281422131204),(597,6567730009708702474301),(598,1153061709117382719),(599,132506654990502),(606,16979828883),(608,1720444884026400827),(609,1044953874564694152),(612,8080543203479088521361),(614,11806208974137992618001),(616,572010482681241625),(619,139104396042404),(620,139101174423700),(622,8855446084306689687696),(632,12986944728737727643665),(647,139652339056725),(651,119861197504711),(657,117110606168211),(660,9408807852129016660127),(665,38386973855493774786355225),(673,1540284404982276118),(674,1697926885889548343),(675,123709487833233),(677,7121267454205817192533),(696,3925084980185476502784120726723470467543597087),(702,14942245541958624911366),(707,139104395993245),(710,67102504287595721525436558),(713,119688342092277903713206338),(721,1540300897656692758),(726,1139542655241158743),(727,1013430327178879126),(744,8560329705974465593479),(747,76168451630363331237691422),(756,1445715960505622566),(758,16912416853),(759,314466088827968227580324397073),(761,712789),(765,7895909078421643730977),(774,14228062295),(782,9298240004618700071108),(784,14631420108),(801,14362550358),(805,140204712763580),(809,58337201659966613343051918),(819,824242854582845526),(820,1148544912465322129),(823,12953575607),(824,1135039063399170220),(828,314470925711982435748956061728),(829,7674566198024459092103),(831,11806208965891655467037),(845,141304224768148),(846,1080995317645164718),(848,1144045712428351662),(851,986407080079646870),(891,1736829),(896,118761551593619),(900,1265581318641999894),(925,3925084980185476497832361012339828235668865028),(931,6287762395322985626488614850469894),(933,1787965337157812228),(934,140204712927447),(936,1823994134176776196),(939,240186059803931909357631078412),(940,4685909887870237401113),(941,38387564200831633624137759),(942,11806488200064138469401),(943,3547447),(945,19948751844240868136501252),(952,3481873),(953,3547409),(955,7933045821429597528223),(959,3449113),(961,3514649),(962,3547417),(964,3350811),(965,3416349),(968,29319845686869884097708052),(969,3252517),(972,36573843258877927512842257),(973,16175128781),(974,972891881876021383),(979,3547433),(980,15503908903),(981,14499618272979467206722),(984,1819512527466643500),(985,118209782145156),(986,140754468872379),(995,8032780027623381437812186888495159),(997,117661972242518),(998,34155733486817281222803473),(1004,3547457),(1005,314473343821889584590508974105),(1006,3911115110478942609412),(1007,12617719955),(1008,32040297760945562395926534),(1012,140204712927454),(1016,4685981958109330333737),(1017,113945944449108413187104799),(1018,11806488200064608370720),(1019,954846144130785364),(1021,2793793),(1023,16980517089),(1024,117661972496408),(1025,131955623403632),(1026,3383607),(1029,17047388286),(1039,116561118437440),(1040,10537312390),(1041,3449191),(1050,139103389122733),(1051,139102583947384),(1055,3481969),(1056,12617678982),(1060,139104396001444),(1068,139104395731132),(1069,3416405),(1071,10330361346456203501573),(1072,972869339471618183),(1083,9298240003512342618217),(1096,14228652096),(1101,1396149423549374486),(1102,15503909030),(1103,548888),(1104,15503892644),(1109,38387453349227657217417241),(1110,1139537157682937943),(1114,96718751551107551914565649),(1116,12987016787981436035104),(1118,111225861386506744732450857),(1143,139100503122073),(1149,4685909891719199383577),(1150,15238595941778422620192),(1152,4422080338314117699579800034803847),(1154,8560253137630484283478),(1155,106390158035981836829073433),(1159,127008022667411),(1172,14905446628856040898589),(1179,119860593524856),(1209,84122639843412),(1224,1139548706716352662),(1245,869295345343234198),(1251,10920940892388331790341),(1268,12752183446),(1270,1720444882952577055),(1276,3383639),(1279,19647332212716788175257620),(1281,3416445),(1284,1720444884228038718),(1288,140754468946161),(1296,3383679),(1298,7822108621017824526366),(1299,1745049),(1302,123709488226454),(1304,1067469668241768532),(1306,106115691282591),(1312,120411020501188),(1320,17114833089),(1322,34155954870289456265691158),(1323,4685968444013859799072),(1325,119307280056404),(1326,111225640025578959729721392),(1328,1148518522240098454),(1330,15973802199),(1335,3514721),(1337,10330568516987066195975),(1338,824256599484973119),(1344,1720444882952658999),(1346,140204712927420),(1348,84122639433756),(1352,999917878961823879),(1354,911200342696349283335164002352),(1357,123625283020393905364606980),(1363,12617752723),(1366,118210855846020),(1376,119307280253014),(1378,140754603188381),(1380,123709487784071),(1382,140200551833772),(1385,14430150804),(1388,21542936680),(1391,3383655),(1397,11806488200064943972400),(1399,1445725306958438462),(1403,4685968444011913281567),(1404,4685765761687045324832),(1407,7932820611758193541265),(1411,13909417045358889328681),(1416,127558517170340),(1420,139104060399804),(1427,572008833883758630),(1433,16980091054),(1434,279807093712985176152765308945),(1440,4685981958108659130390),(1441,1139538264241840292),(1447,1148538315932745878),(1450,15101288661),(1454,2398355975300804935697),(1461,2029313002487754702868),(1462,10330613552982870114321),(1467,12617965732),(1474,279807093712985204193264795680),(1476,14610298723676822274079),(1478,71333560125763489279221905),(1479,139104999669933),(1482,1139538264241578148),(1485,3579051193653321211926),(1496,1148548761561579679),(1497,10330424401798990340103),(1499,75324599894032),(1500,19647258394216945212899348),(1501,19647332181193240051105812),(1502,11437274089914821238809),(1510,9408965508355497320607),(1515,15101239444),(1523,8080520668986331078804),(1525,11946590341),(1530,11806479192864883712025),(1535,140754468348077),(1537,1720444884228038750),(1542,968374535333118072),(1543,9408965501208202059959),(1549,140200551743647),(1551,1153045214162165920),(1553,1139540462258389141),(1560,139103792021677),(1565,1860056472676524126),(1569,12617588869),(1573,16913170553),(1579,8855473099851636269140),(1581,1044962122310688903),(1585,15235252388),(1586,129757942874276),(1587,15235055764),(1588,4464621008333759127584),(1603,12282355862),(1609,12282175621),(1612,572004985794387999),(1613,140200686051478),(1628,4685864843627156733983),(1629,140200014766233),(1630,140754468642973),(1639,3579051193653321211912),(1640,1153061709319749822),(1642,14647012062339038109700),(1644,123314603042287727034376258),(1646,139104060145843),(1650,1148513574035120285),(1652,11806425149670160670752),(1655,1139531116677685405),(1657,118208171581587),(1661,4685909893919564873760),(1662,1396149973036507155),(1663,118210453495967),(1670,983009019136208714960300400665),(1673,37480611392548597035008028),(1674,1148557007630377119),(1676,15571107973),(1679,139104395993276),(1680,1004420928095117432),(1681,1540278906014343187),(1685,7674638256169058181253),(1699,62870636590033325060661368),(1702,1153060609002537147),(1703,277330608654923736974124138512),(1707,139104261480615),(1710,10330559509787811454981),(1711,139101174423716),(1713,168797668150216573936684183442075429158916),(1715,1153060605445570708),(1722,10330568524683177787400),(1724,25389877308238377689071620),(1733,7932955736241568268447),(1736,11806208967541325561887),(1739,140204713058492),(1741,76471568700152851159310493),(1742,14905446628855839596585),(1745,981902380337037398),(1749,972895731106373767),(1754,1139540459775164573),(1756,117110941868189),(1757,1000352269719158940293994381341),(1758,999917878961037335),(1760,132505782591608),(1761,38387564236863727164506116),(1768,1265545583842869270),(1769,8228216247351033626654),(1782,8892375597402098376839),(1789,118211661054084),(1795,8227819874506785914912),(1799,1396151622303997977),(1802,1612345848116158543),(1806,1148538315999994054),(1811,100616454529047),(1818,139105000104161),(1821,1153060609606516909),(1822,140204712976577),(1828,4103505915361204218941152340773624211686391849),(1829,279807698175895011507852148768),(1841,16980287645),(1847,14295646341),(1853,17114833137),(1854,11946664069),(1855,12953469101),(1866,1144031963700273247),(1871,10330613566177009647636),(1874,16174915748),(1875,12544222866020157857817),(1891,1135039063399170237),(1892,103366039601285),(1897,111225344864159681416273961),(1911,1697904892972556313),(1919,129757943079076),(1920,972895731106570390),(1923,7969709596305985274001),(1929,14093884491596093202487),(1930,999917878962176135),(1931,11806353092075787255839),(1936,1139543212446990500),(1944,1761493),(1946,14430150861),(1949,140754468626620),(1950,139104396099809),(1952,61147003104704681136571173945312116802),(1953,8523395679932774531204),(1956,12617998500),(1964,1396163717401862169),(1978,6493907013966452818001),(1979,4464580457792821968916),(1989,572004985794191385),(1998,116558434082840),(2000,999917878961954963),(2003,116010960257179),(2008,188029843726358),(2036,89464975227449398050234376),(2037,1044942874816946247),(2045,725163654659670032),(2052,1540287703248461831),(2054,11806353092076257017881),(2057,1697926886091186270),(2060,38387859353261304466300969),(2062,105015642783903),(2064,8215069155850231684807248299835396),(2066,1720444883556900943),(2067,1085498367919128721),(2088,1720444884227702831),(2094,702645112807268373),(2105,3579082729298489434143),(2119,9408965499558397722799),(2120,111225344864159680141066285),(2126,5172633491494854327299237135769750),(2130,9297983259302731743356),(2133,12987016787981905371153),(2150,111225344855152483302383633),(2158,139101979517073),(2159,10330613552982870097937),(2160,34155733495824480477544465),(2166,140754468946125),(2174,139104060465340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2612788 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79e1ce8ad919d1 0x2b120f6c8211081 0x19b45c642138e56 0xb3a10cc3c704c6) (w 0x78203fc26500fe 0xee40f642278dbe 0x8d65f386208467 0x307c1c680c10be1)) (q (w 0x6ea060c72b0342 0x1bac0d590dd00b2 0xac0da8f768343 0x21443ec841d024e) (w 0x9440ba402b8dd2 0xbb417a82530546 0x23946e982bd0a52 0x231442f867f0056))) (q (q (w 0xdc43f898d0342 0x228c15d839d070e 0x2c0d68c69083a 0x1e143d3883f06a6) (w 0x1ba4428884d0fb2 0x18c44b2898f0e1e 0x264c193898b1272 0x1b944cb86eb002e)) (q (w 0x1ecc04d8ec8824f 0x49a0d0c35302be 0x29bc06941278dc6 0x18c438786e9109e) (w 0x1b941fa80171326 0x4940c28bea81a7 0x33fc64d80d111ca 0x18c406988a306a6)))) (q (q (q (w 0x1b944c580171326 0x1b9449c812712a2 0xf3401188e481a3 0x5ec02081a5064e) (w 0x156c0e2887e8047 0xe1413382a700d6 0xe741e681a10b6e 0xd4c0058ce9083a)) (q (w 0x1e9c1938bf5118a 0x5644518023132e 0x18c437488510fb2 0x5c4c9893901a2) (w 0x54c43f40238dca 0x57c3d980bf0782 0x1c9437988e5024a 0x7741fa82b90126))) (q (q (w 0x8c4a88733181e 0x21443c281591146 0x24e44c986310dd2 0x3442db80170dca) (w 0x24e01b898c8047 0x10741e682992139 0x88c0a5870f1ba6 0x213441f82bb10fe)) (q (w 0x1f6478b88e50dd6 0xc9c31886e910a2 0x1b9401180171326 0x84423d88c4817f) (w 0x374c43f814b017e 0x20fc78b82bb11ca 0x1ba4428884d0fb2 0xc9c01186310e1e))))) (q (q (q (q (w 0x265c37580171326 0x129205fc6e51316 0x1acc76982d709e6 0xf3c1ea87270ce6) (w 0x3c5c20e8dd3079a 0x214442687d9107e 0x228c10b82690dd2 0x1c3c4cb86eb017e)) (q (w 0xc9c4c580230c62 0x1b8c00b86e51326 0x11e71e80468047 0x1b9401189510776) (w 0x1744349823e8047 0x299444e86370bea 0x8c62540bf889e 0x1b943a689968047))) (q (q (w 0x92011c6e30046 0x239446283a307b6 0x32ec4778c69083a 0x1f6419389890016) (w 0x1ba44278a6f10a2 0x18c4011805312a2 0x9600b86e51326 0x40241b787471fd1)) (q (w 0x1e9c3af832704da 0x1ba442389f910a2 0x19a411a40d18c62 0xf1c32580d1131a) (w 0x23947fd88c51512 0x9449c8f17025a 0x265c37582bb10fe 0x262c4c48965131e)))) (q (q (q (w 0x21443ec832702ca 0x213441f884f14de 0x8c02989510dd2 0x5c37289930c62) (w 0x70c35940258dc6 0x344c1d482fb0f86 0x3fc11640d1870e 0x5f406882cb19ca)) (q (w 0x27e43038033043a 0x1f6480683cd108e 0x9c46282bb10fe 0x1e144c4898f12ca) (w 0xe7454a84f310a2 0x29bc4cb86eb04d2 0x1ba4426883f109e 0x228c10b86310046))) (q (q (w 0x264c00b8327004a 0x24c013c6e51316 0x1b944cb81770dca 0x13bc27987e08067) (w 0x1454a8d23004e 0x3a7c5d98019073a 0xc9c10b8269025a 0x1e143ec8965131e)) (q (w 0x20fc4278a6f10a2 0x150c4cb86eb109a 0x27e40198939026e 0x9445186e9108e) (w 0x262c00b89930c62 0x5dc37280231312 0x2a6a002c6e5132e 0x13bc2798cd90fc2)))))) (q (q (q (q (q (w 0x163718004802f 0x1fa487685bb0279 0x265c37580050e56 0x271c6ba40058dca) (w 0x1b8c002402380d2 0x960a889e8800b 0x365c04b868d1665 0x15f40948e9e804f)) (q (w 0xce1b681a30ea2 0x24e6258e7b0009 0x14642ab8f1501b1 0x7ac0fd40978126) (w 0x24a068c08503b2 0x171c2e086211e6a 0x43f47904097812e 0x3fe2ce867881a7))) (q (q (w 0x17fa093cdd11d3d 0xd641bf413d839e 0x8e20a8d01d0592 0x42404e81d10326) (w 0x87449b86650132 0x188204cc51319de 0x197c3cd809d9632 0x54e1178afe8213)) (q (w 0x722072c5cb01c9 0x21a43c2815994de 0x15cc49b417790d6 0x8e20becf010a9a) (w 0x1a9c3104087810e 0x28b42d78620830b 0x197c58c41938ab6 0x13fc23482808343)))) (q (q (q (w 0x17d409e41a58abe 0x6b61c68220827b 0x22f2033c0670ea1 0xc9c33a806d1c92) (w 0x2904030862080db 0x6d60ef85e080c3 0x6ee042807b0471 0x11320e1c2ab1421)) (q (w 0xb22000c00102f6 0x33543c341c5815e 0x74616690908393 0x231a0eec3431381) (w 0x254a0efc8d50036 0x5ec4cb41eb8372 0x7ae0f589a682f7 0x8764ef8097134d))) (q (q (w 0x8864cd8097136d 0x26ea02ac0551291 0x4020abc15706b6 0x21443c2816d007e) (w 0x7ac4cd403f8dd2 0x7ae0bd898a8203 0x6b20fec1fd1b21 0x40746c541ad858a)) (q (w 0x10e2858042845b 0x11d427485c903dd 0x36c084422f94ca 0xca427b80c88213) (w 0x1dda11ac06b042a 0x3a9436d86210a2e 0x1f44cf42379e42 0xfc095806680fb))))) (q (q (q (q (w 0x21da01fc16d02e6 0x1d402640678022 0x2662026cd2b0472 0x76477f412b8126) (w 0x10e021804c8477 0x1a82026c15d0325 0xb20c9c3bd0606 0x5862ad847502c2)) (q (w 0x2662120c1630521 0x612122c0930a1e 0x3362af814b019a 0xdfc3778287081d) (w 0x61666e870b0702 0x3d0c22c84e714c9 0x11bc2af8007029e 0x107465e85fa829f))) (q (q (w 0x176c38783d90e82 0x252443b832c849b 0x4346d588d5005a 0x2b4c06c8557023e) (w 0x273451388b30022 0x269c04b8519043a 0xf645048014805b 0x1ba480989d6802b)) (q (w 0xdc0ee80670022 0x22cc2cc88fb00aa 0x25e016853b144e 0xd4c5308e6f2149) (w 0x12b212cc2d311ea 0x2c447ac81b50daa 0x29bc02d854303b2 0x1f643af878513f2)))) (q (q (q (w 0x1ba44288847109e 0x2604293862b14aa 0x25c4ef8217139a 0x1044008874313ae) (w 0x22cc01681370bb6 0x77212ec1b7144e 0x6dc12e82699142 0xafa12ec02d0a76)) (q (w 0xf54689836f002e 0x2ecc2a1812d04a2 0xdac806889b0032 0x1e9c4fc8a6f107e) (w 0x3bc3ec875f0f0a 0x2144423884f109a 0xc9c1ce86e91eee 0x4dc12e8c690c62))) (q (q (w 0x22cc10b89cd1302 0x444eb802d144e 0x429413385d6802f 0x23d412882650546) (w 0x19c12c86e88033 0x5c02a803703ba 0xb429d809713be 0x5e51389cd1166)) (q (w 0x1ba2016cf31134d 0x9a431586750a8a 0xb429d801113ae 0x6b40ef4097836e) (w 0x27e4707805b11ea 0x211c3ec875f0f0a 0x260431586e910a2 0x277c29d89b5139a))))))) (q (q (q (q (q (q (w 0x83462d80a280b7 0x3b1c16f85230722 0x4f412d84c70ce2 0x16c0ee85f5039e) (w 0x6dc04b801113ae 0x14ec00b8a271166 0x12c6e14097805a 0x15147778cfd06f2)) (q (w 0x8c3af813707b2 0x21443c283270f4e 0x10aa011c6310dd2 0x114c2b086370c3a) (w 0x8c02d81dd0bea 0x26d404b801113ae 0x22cc016853b002e 0x8947134023944e))) (q (q (w 0x3bc19184191eee 0x2c0cf8293073a 0x19c37488510fb2 0x14ec0118055006e) (w 0x12e51388b3005a 0xb5c35b8e1500d9 0x16e19388bd0cea 0x643ce832306d1)) (q (w 0x22cc09281310bae 0x662298353144e 0x5c40318fb10921 0x33a41ce805b0032) (w 0x15844eb838d064e 0x12c008845316aa 0x27e456f8a21107e 0x21343ec87850f4e)))) (q (q (q (w 0x19c3748851108e 0x15401b800b03ba 0x26d4016853b0046 0x260451388b3002e) (w 0xb429d80e0802f 0x125200bc01712c2 0x155c0ec847100f6 0x184200cc45301b2)) (q (w 0x1d7c41183751b7a 0x2292011c86b10ca 0x289c00b801b0032 0x32f400a88d0805b) (w 0x3d420885db0e82 0x6c37488471442 0x12e0cc82c8802b 0x56387832d0029))) (q (q (w 0x1ac202dc5610a61 0x73433986111fd6 0x239c4408c1b0116 0x544d48e0f219a) (w 0x2b7c428875f00fa 0x1ba4426883f108e 0x5600d89a30c56 0x5412783bb18c5)) (q (w 0x1b5436d805b1336 0x2c4432b866d0cd6 0x114c0ec823b120a 0xb40db85270022) (w 0x5600b801b0032 0xd4c0db81d90539 0x67c59981f5033e 0x5c00c801500aa))))) (q (q (q (q (w 0x2d042548c3a802b 0x129200cc36d0346 0x31a445e84f303a2 0xc9c2608ed3062a) (w 0x288442887d90016 0x1ba4426883f108e 0xc9c126402d8cea 0x6c4d18527049e)) (q (w 0x33543e3831680b7 0x1882033c1710552 0x19c031841b0992 0x12405288810452) (w 0x30c41288265146a 0x17d44508637032e 0x6fc42f801903ba 0xeec73188c70416))) (q (q (w 0x1f426888e700b6 0x1e9c3c287d912d2 0x29bc4238a2110a2 0x268c31886e9109e) (w 0x3cc445280150022 0x6651380170036 0x15c2c7858d1d29 0x5b409280b91806)) (q (w 0x12411c820b1102 0x994077810d118e 0x13646dc866f04a2 0x774016824f1abe) (w 0x1e9c3c28527006e 0x1ba44238a2110a2 0x5400889a30c62 0x5c00d8f31114a)))) (q (q (q (w 0x152016c70f144e 0x66798802d0032 0xe8c1ea885f0299 0x2ecc80688c7070e) (w 0x85c1938e6318d2 0x1f644b48527049e 0x18c437488510f0a 0x1f4528801b114a)) (q (w 0x289c00a80111346 0x5c00d80191352 0x2ec11c402d9e62 0x1141b482650bf2) (w 0x114c1a9811f0216 0xac09c82bc808b 0x114463867f10be 0xe1c1e68a9509da))) (q (q (w 0xc9c634900d073a 0x1e143ec8969042e 0x20fc4238adf10a2 0x1bac31886e9109a) (w 0xb1a015c01b1352 0xac127866f0e5a 0x15401b835303ba 0x268c00c89a9005a)) (q (w 0x229400a85270022 0x1f451380170036 0x18dc0ee40119e62 0x1584789838d0856) (w 0x1f3c510845316aa 0x8240bf83270fea 0x266c00a8e63118e 0x3cc445280110202)))))) (q (q (q (q (q (w 0x6651380170036 0x644d481e71509 0x229473188c70412 0x5fc3188101144e) (w 0x5c00d80111336 0x29d200cc0151e62 0x1f64248847f009e 0x184421846d1102)) (q (w 0x19ac3ce88bd1b46 0x48461182390cae 0x2f5c0de838d0e02 0xc9c2298b550ac2) (w 0x90a015c35302fe 0x19ac0bc80c100c2 0x48461189a90472 0x2f5c0de802b0e02))) (q (q (w 0x3a446384530ac2 0x6402a803703ba 0x444cd81010372 0x6c51380151e62) (w 0x70a008c021002e 0x560db873500e6 0x4200bc6431149 0x4d2008c0210dc6)) (q (w 0x78c1528239020a 0x319c59983b3006a 0x197c790827918c6 0x6603981b70022) (w 0x65443080cf048d 0x1c414786211bda 0x234752803d03f6 0x1cc0db81a500be)))) (q (q (q (w 0xa3a00dc55f022a 0x6a010c2390102 0x2f40b785db0822 0x137200cc0170032) (w 0x3d24164401b8196 0x1c45ff82011666 0x2cca015c07703f6 0x2041448071040a)) (q (w 0x80c01582390042 0x125c261801a8057 0x7ec038803d1522 0x76404681830042) (w 0x157c0db820300be 0xb600886f68037 0x265401ac6e70179 0x642ed801a807b))) (q (q (w 0x660088135002e 0x3464066814f0471 0x19042fa879b121e 0x1160088c4a8037) (w 0x16842a8814b11c9 0x69c22f8b270b1e 0x26341ec862f04da 0x2ab2024c6e51332)) (q (w 0x5140be854f01da 0x3a9418f86db08ae 0x2232027c55f1092 0x9940a281530842) (w 0x157c0244055809e 0x176c00880930036 0x15202bc011035e 0x26fc13689dd0222))))) (q (q (q (q (w 0x1562ed80270036 0xe7424b87df1559 0x91c57c80890a26 0x157c20885db03ae) (w 0x17bc446405b83e6 0x15402d88f30446 0xf644df818704da 0x13c4ee801b04ca)) (q (w 0x176c08e80bd004e 0x6402b89470c82 0x4409a801103b6 0x86c679810e8037) (w 0x13e0a5855f0222 0x24c2af82310091 0x4400c8f9d0022 0x6bc00887cb0036))) (q (q (w 0x387449b40498022 0x26fc08980bf08de 0xf6008803c80ab 0x8c402bc7f1137d) (w 0x62a02dc9d50e1e 0x234c3e7883b0422 0x172c0a5804f01fa 0x1bac316827d11e6)) (q (w 0x1be402d89dd00aa 0x272400c8ac1007a 0x27544d288b1128e 0x207a00cc01b0092) (w 0x3e7400dc01100a6 0x6400d403d8022 0x16742ee8f408037 0x3e72024c6751876)))) (q (q (q (w 0x257a00dc0110036 0x6c027c8b100a6 0xb8c59940198032 0x3c840108c6300ee) (w 0x6dc101807309ae 0x156008801b9896 0x1ba4583813f1159 0xe7458c405b87b2)) (q (w 0x12bc3ec83f715d6 0x2a04133829b10d6 0x18bc456879b164e 0xf642cc864100b6) (w 0x14ec37183f10cbe 0x91400881af0022 0x64008853b00aa 0xfc40ec802a80ab))) (q (q (w 0x1b8c0db853b0022 0x22b431b805a8057 0xfc42d6809f0c62 0x166429d80110dc6) (w 0x1d0401581af04be 0x104400c85db00aa 0x640b480110126 0xb6c1598c648057)) (q (w 0x183202ac1b703f6 0x6600c80110056 0x6600c804f007a 0x20141b9860b1155) (w 0x1f6c20c88c50f9e 0xf6410b839d078e 0x24c4cc86e3132e 0x3c844c686d50e16)))))))) (q (q (q (q (q (q (q (w 0x1b8c4cb8a3109ae 0x1cc0db86a30022 0x6400881af0dca 0x24c47d89988057) (w 0x71a01ec1af0dca 0x144c20b804f80ea 0x2d746da887f016a 0xd8c077809b04c6)) (q (w 0x1c2c66e86ef0d36 0x440d583c70e1a 0x1e6c6ab809c80b7 0x263406d889d14ca) (w 0x16c462832d0c5e 0x28c44cb83d9131e 0x134447286a30dc6 0x262400880931332))) (q (q (w 0x64008803d0056 0xae00881af0dca 0x46c31085c903c1 0x37479d8d670cd6) (w 0x16e6798cef078e 0x22745ca82050541 0x18a4315898d0bea 0x1d0402d88c5065a)) (q (w 0x264c4c785db0822 0x134447286e3132e 0x6dc00880931332 0x17c31880b680bf) (w 0x24c4c489991326 0x6bc37282170022 0x4400c803d0056 0x44047830c8057)))) (q (q (q (w 0x13c201ec01112a2 0x437c66a8d630b26 0xf202fcbb316da 0x8e201ec02b0dca) (w 0x1861dc8aa71886 0x10b410f80d10245 0x4451a82c90332 0xd541ab836b02ca)) (q (w 0xac2031c1b706c6 0xeec631806303b2 0x134447281b7061a 0x18e00880931332) (w 0x437c5b689c71af1 0x194c02140678652 0x87c021ccef02b6 0x168c0da406d8152))) (q (q (w 0x262409b859911fa 0x21fc061823900da 0x1e144c78bb300ce 0x211c4fc88510f4e) (w 0x18c4374884f14de 0x3c0d586f91326 0x266426888e5043e 0x10a033c3bb0126)) (q (w 0x3c06182390152 0x2622007c3bb043e 0x85443f800f0286 0x266426888e500ce) (w 0x254402280630126 0x19ec11f40438022 0x137c34a8c31014a 0x65c31b82291a32))))) (q (q (q (q (w 0x17d4532889d08ea 0x50c4c6887f1312 0x162442f804900be 0x10c462820b0afe) (w 0x266426888e5131e 0x29bc4288785108e 0x1ba4426883f109e 0x1be44c980630c62)) (q (w 0xf40158951008a 0x68c00c80110126 0x24c00f89988087 0x1d2c0788f768093) (w 0x2ecc2f0859319aa 0x231410581bf10be 0x21fc0248989001e 0x29bc02280432156))) (q (q (w 0x1ba4428884f0f0a 0x134447280630c62 0x26644c7899312a2 0xac00880930346) (w 0x17a015c019007a 0x16042bd82151aba 0xae372802a807b 0xd540fd80550095)) (q (w 0xee4119836300f6 0x6ba021c1d9036e 0x34a015c0110056 0x160c4ed865f078e) (w 0x1cc0db8011132a 0x7ec03d80608093 0x12e03981b70396 0x1b6c13d827711e5)))) (q (q (q (w 0x9c32f8f2113ba 0x4742f989db134a 0x1cc024804b12be 0x27540088995036e) (w 0x2ac6e0804e8093 0x2d746da888d0672 0x39f407782630472 0x33741ec869b06c6)) (q (w 0x277458c870d0e16 0x9c32f83c7097a 0x160c2f989db134a 0xd92025c011132a) (w 0xe52027c0b50382 0x2d7202ac0110056 0x17e27a840b093a 0x13ac20b86c11a99))) (q (q (w 0x2646a385170162 0x167402f888d21ba 0x27242f085e50b1e 0x9c4ee83d919f6) (w 0x370410b8011132a 0x17e1e3865f1632 0x1fd45d98033052d 0x119c3ec875f0f0a)) (q (w 0x26fc136805f103a 0x85c4e489950212 0x277413d88f3078e 0x269425e8011004e) (w 0x12c02a85f313b6 0x1244ea8011132a 0xac00c81a3128e 0x12601582488067)))))) (q (q (q (q (q (w 0x257c02483b910b1 0xce01589d50066 0x197c42486db04ed 0x6dc37389db0093) (w 0x14cc4d28011132a 0x722025c9d50c82 0xe2406f819100d2 0x1d5c6678b9b01ee)) (q (w 0x16746a784bb096a 0x161413d85e10bca 0xf645ae820b19f6 0x36ec67e902080ab) (w 0x119c3ec875f0f0a 0x27240258055103a 0x9ec47983d90416 0x12e00889950b0a))) (q (q (w 0x17cc4ed80271349 0x1b9c02ac011132a 0x444ca804b13ba 0x23c124404b93aa) (w 0x251c025895f13aa 0xcc82e88d30346 0x444ca801902ca 0x1c2474f40338056)) (q (w 0x359c47980ef025e 0x160c4ed83c700b6 0x26942ed870f0e82 0x444ca895f11f6) (w 0x16e0db805a8097 0x1b7436d808303c1 0x16c2f6405f99e6 0x6dc025827b11e6)))) (q (q (q (w 0x176c351870f0e82 0x444ca88fb134a 0x1fec0f2404b92be 0x119c00e88b91d4e) (w 0x5cc09481330ec6 0x762c282170876 0x1f5c40e88b903c9 0x85c00e87830f0a)) (q (w 0x7427780fe803b 0x234c82e858501f2 0x85c1ec8cfb0096 0x444ca816512be) (w 0x1bf44ed401d9392 0x318c32b839d0776 0x3a9c223825b0c0a 0x42ac409885b1406))) (q (q (w 0x234c0328585111a 0x6dc00889950086 0x2edc051404383b2 0x49c189832b04ce) (w 0x85c09783d71776 0x339484786208097 0x16e3758cef1836 0x29bc01d82c11ac5)) (q (w 0x383c68c87bf0472 0x3ec1b486dd06ae 0x16c479804b01de 0x1c2c5c7866b00b2) (w 0x276c4d286eb078e 0x160c2bd85810be6 0x6dc4e48011132a 0x27744af821703b2))))) (q (q (q (q (w 0x16a02cc043003a 0x172c02f8b430562 0x17cc4ed89a5078e 0x16e0db8011132a) (w 0x265402588f30dce 0x257c0ec81b70022 0x17e021801d13ba 0xb240f482010145)) (q (w 0xac40dd888d0472 0x1b741ab80f91a32 0xf1c479836907ae 0xec40ec89db00b6) (w 0x17c07786e7036e 0x257c008899500b2 0xcc021801d13ba 0xac0d18019128e))) (q (q (w 0x1b7c13a860080b3 0x16e0ec81b70dba 0x17e68c8dfb0dc1 0xc2418184850145) (w 0x145c60d8bb10d3a 0x154c336866b08d2 0x17c36d82770a9a 0x1bac0ec81b700b6)) (q (w 0x26942e589db00f2 0x16e00889950be6 0x13b424c85490925 0x5543c8808508ae) (w 0x7c202fc1d9024a 0xecc7d38c1b016a 0x5d40f083c51666 0x17c02d800d000e)))) (q (q (q (w 0x17cc4ed89a50b96 0x16140b2905d036e 0x1b9c008899511a6 0x16482e804b11e6) (w 0x257c00e821713ba 0x68c0db81d90086 0x444ca801902ca 0xcc351802b128e)) (q (w 0x11746ae873a803b 0x28843bf8a6f19fa 0x1f4c3eb803b100a 0x1fd467d81ed0f9e) (w 0x68c10b832707b2 0xcc4e48011132a 0x10e01589470032 0x7fc2d0817713d9))) (q (q (w 0x29c17c90508097 0x2440e988210076 0x1dc43b680c9018e 0x1e042ce87ab1442) (w 0x43842bd85810ef6 0xca427b87cd21be 0x3c446821500d6 0x23cc6778cf30206)) (q (w 0x272400889950096 0x63c1cb403b878e 0x33ec66c83e10f12 0xf9c3ac85a102ee) (w 0xf202cc12f03fe 0x1dbc3b8877f102e 0xf60e98091046a 0x1dcc064809103a5))))))) (q (q (q (q (q (q (w 0x13dc01e90ab103a 0x223410a806b0652 0x33bc6798103001e 0x3bc079805911e6) (w 0xf1c021895f0076 0x68c2f989db134a 0x251c4e48011132a 0xac00c801d0066)) (q (w 0x3e015811d0356 0x34642278d2103c1 0x1ea44df403b8c02 0x4bc1eb827d06e2) (w 0xf61938217134a 0x1b7c60d804f19c9 0x56c16c81e104c6 0x1c01e88f30b96))) (q (q (w 0x11c4af84bd03da 0x17cc4ed89a5078e 0x1a8c4a38011132a 0x277400c801d0066) (w 0xf2007c02b001e 0x1e0c0ac403da0e6 0x1b9c007404383fe 0x3e0158011132a)) (q (w 0x276c1dd80471349 0x1b9c4ee895f0be6 0x444ca804b007a 0x1f7201ec6a31392) (w 0x11747538d5d037e 0x288442d877f14de 0x1f3c3e887d30fae 0x82c1ec87f519f6)))) (q (q (q (w 0xc0c7ba4047864e 0x195c39380af170a 0x20d43018c1b0592 0x115c621802f0c52) (w 0xd5c1aa81e10076 0xdac63183630dbe 0x26942e589db0dd6 0xbe00889950be6)) (q (w 0x21041b2800d044d 0xe6c0e281f0801b 0x341af812301c6 0x98c1328c1b02aa) (w 0x1bac4698585005e 0x17cc4d285cb13b6 0x632006c011132a 0x1f4409281f10f16))) (q (q (w 0x33a45dc8c1b015e 0x341ce83c51666 0xc9c02389dd0b96 0x223410589c912be) (w 0x161401e88f30f9a 0x594007905d11a6 0x644a38033003a 0x17cc4d289db0346)) (q (w 0x360158011132a 0x381c2a684830aa5 0x19d41368b6b024a 0xd5c01d8637137e) (w 0x82c1b186dd0dbe 0x269468a89dd0776 0x234c2c2803d11e6 0x594008899520ba))))) (q (q (q (q (w 0x2a404382c8805f 0x295c2c781ef015e 0x55411789bf0cea 0xbc1318265146a) (w 0x3468a822913ba 0x1a8c2f989db134a 0x23cc3e6888d0416 0x41744698585007a)) (q (w 0x5940088995001e 0x644a38033003a 0x2654373802b0346 0x228a006c02b0022) (w 0x4062007c0110036 0x4ac00780198c5e 0x44451805312a2 0xb24344820e801f))) (q (q (w 0x45c05e87350f6a 0x2654007898d0dc6 0x3400889931316 0x7645648020801f) (w 0xb2200dc1b70406 0xc0c1ab810508b6 0x66c79e82af0f6a 0x17cc120822b0e6a)) (q (w 0xc6c05e800d001e 0x1b944ea401d801e 0x3c373800f003a 0x340088106801f) (w 0x276a00ec00d1366 0xb400e8015008a 0x643ff89da802b 0xfa43ff89c08033)))) (q (q (q (w 0x1ffc10e40198032 0x8402a89dc8043 0x1b8c00cc53b0032 0x441ca801d002a) (w 0x5600e80150032 0x24c12f801f02c5 0x740088c4b0022 0xfc2007c015001e)) (q (w 0x4740088019906e 0x3e00a800f003f 0x4400ac6e503d5 0x8600786e3001a) (w 0xae4af80090bd9 0x440108995001e 0x44401800f803a 0x24e2007c00f13aa))) (q (q (w 0x3c010c0110852 0x58400d801c801f 0x3c35180111146 0xb6372801d0e1e) (w 0xb40b0801b1161 0x74387800f0d46 0x3c4c14180228037 0x19d431580030dca)) (q (w 0x156c21f83d90a76 0x44007801d002a 0xe371801b001a 0x257c45a85471119) (w 0x3c4c4af40238012 0x35a016c9db0012 0x22d40b38bbd176e 0xb443587d90ebe)))))) (q (q (q (q (q (w 0xb64ed800912be 0xb44798aef0045 0x276c004895f07b2 0xc4ca89bf0dce) (w 0x6dc007801103b2 0x582001c01b003a 0x3c351801d0e1e 0x315c0c040038006)) (q (w 0x44372801b931a 0x54001800f0d46 0x3a00ac00d0022 0xe00a800300ae) (w 0xc4ed800912bd 0x1c3c0b0801d002a 0xe00786a3003a 0xc00883950dc6))) (q (q (w 0x228c02982608007 0x7dc1b840098022 0x239418982670276 0x108c0a081fb00e2) (w 0x2406a808d07b2 0x7644c481b71002 0x50c18640098022 0x1b9400889890012)) (q (w 0x62004c003003a 0x4400180158dce 0x25ca004c0090352 0x8e2888f0705e6) (w 0x674211847f0362 0x1f3c64c88e5144a 0x26240a188a307b2 0x8c3cc81d4805b)))) (q (q (q (w 0x2394512819d0846 0x30c468c802d00de 0x17d40cb863714b6 0x50c1ec801b1146) (w 0x1a8c00683f102f6 0x240078631003a 0x1b8c00880031312 0xe001801f0dca)) (q (w 0x2652004c01103b5 0x8844d9400f8256 0x76373800e8037 0x4400fc6e5001d) (w 0x1d3401a40238006 0x3400d8011001e 0xc01189dd134a 0x276c008801c805b))) (q (q (w 0xc00d89dd0426 0x27fa00ec00d0046 0x5e41e688f3025e 0x27742f6872b19a2) (w 0xc007905d11a6 0x7401581650022 0x26944ee85b7005a 0x3c006801b0046)) (q (w 0x3c2f980110006 0x3a001c0030022 0x144d9400d8be6 0x7c00a4005936e) (w 0xe0018020802b 0x6200dc3270eb5 0x4421840198dca 0x30340148188803b))))) (q (q (q (q (w 0x2ccc0fa8c8706fa 0x6dc1a986e513b6 0x1b9c0018293033e 0xdf43fb8188803f) (w 0xd4c00881f5190e 0xc149819f036e 0x84599830c8043 0xc0cf8011132a)) (q (w 0x6200fc01f0043 0x1b9c010801f0022 0x5440c240198042 0x8e45998b7704c6) (w 0x324c33380b303f2 0x7e001853b0822 0xc3208b19046d 0x3672010c01111ca))) (q (q (w 0x130430b9025075a 0x144c32086cd0ce6 0xa8c189832510fe 0x98c137822d04ce) (w 0x14ec07a835304a2 0x444c680190c5e 0x21fa011c003006e 0x8b417e8309204e)) (q (w 0xe741e28b33099a 0x288447280230042 0x1fcc3ec87a715be 0x228c3748851108e) (w 0x3d41a9898b003e 0x9c4cc89650a76 0x444c680190c5e 0x7e68f8003006e)))) (q (q (q (w 0xf7c472815d190d 0x7c1ce8b330632 0x263400580190c5e 0x26645188003006e) (w 0x444cb8993004e 0x81a00fc011132a 0x130452e88bd03a2 0x288441f8ce9062a)) (q (w 0x2144423884d0fb2 0xc31683270016 0x1ba4010c6750032 0x7c3168995001e) (w 0xc01b8011131a 0x1b9400fc01d0032 0x407423b88f28047 0x2ccc2c28b7704c6))) (q (q (w 0x23bc01281f911a6 0x964d98003003e 0x864310868f1b69 0xc94366888d21ba) (w 0x190432f80190626 0xa61e381a11b82 0x1dfc5378d0d086d 0x2bdc3e987d70cfa)) (q (w 0xf7c67d85a10eba 0x234c2c284768057 0x2c00c802b0052 0x25f400f853b01ea) (w 0xa60018037137e 0xb22015c6410091 0x33cc11c816b1b36 0x98c0d9402d86a6))))))))) (q (q (q (q (q (q (w 0xa4479815d0056 0x22c44d9800306a6 0x8c4ea89db004a 0x276c01389dc804b) (w 0x94013c02313aa 0x66c3208192804b 0xa600180371e7a 0x19ac36d82e71559)) (q (w 0x1342a685511f42 0x16e4001815d0ab6 0x275401489da8057 0x9c012870f0046) (w 0x2ccc0508b76804b 0x1a8c3a0800303f2 0xa2a013c70f0822 0x26fc33a83270016))) (q (q (w 0xa600c8003006e 0x2cd408d807f1119 0xb2c16b82d1005a 0x276c29d80f51a26) (w 0xc01b89bf0c5a 0x295a016c1ab0032 0x16144948e4b018a 0x3d4005802d11a6)) (q (w 0x18b44be801f0a76 0x9c4588af711e6 0x19d400c83271366 0xf340018037137e) (w 0x276c01483d307ba 0x17a2013c0250046 0xb633a80190c5a 0xb4674839d004d)))) (q (q (q (w 0xa41e68d8b04ce 0x2bdc479800b06a6 0x19d400c83271366 0x8c0018037137e) (w 0xac4794027804a 0x26fc4ed80270036 0xc00580370046 0x51a00dc019004a)) (q (w 0x9e00181f9012a 0x161433f881d0ae1 0x46c0b688d30f0a 0x1ecc132836901de) (w 0xe1c0fe8353024a 0x33a41ce8327083a 0x3d44be80430fae 0xc005801f0a76))) (q (q (w 0x277401388b1004a 0x6401189db0036 0x9543c98b888053 0xa9c151806905a2) (w 0xf34014838504ce 0x1f5c3d2841d19d2 0x3d400583530086 0x25f4193801f0a76)) (q (w 0xc01b89bf0c5a 0x9c45880250032 0x8c4ed801b13ba 0xae1da80028053) (w 0x92c22d82571201 0x127c26f802b0246 0x94c34e800700a2 0x4641848b4f01d6))))) (q (q (q (q (w 0x14a42e580e5179a 0xa4479815d080e 0xdc1a98011000a 0x1a8c00184110032) (w 0x277401386eb004a 0x1601189db0036 0x10145668b331c75 0x1bac002872b0082)) (q (w 0x6c01189db13ba 0x1600f86e70006 0x263c007862f0025 0xfc42f980e7106e) (w 0x227c00c80370022 0x1401c8003002e 0x442f98430800f 0x202a009c005002e))) (q (q (w 0x4c003401b8022 0x17cc3ff8992800f 0x1400b801107e2 0x12ac02e4007800e) (w 0xd4c00888a3001e 0xc00280170016 0x1400b80070be6 0x5c0058cb8800f)) (q (w 0x1c1938003000a 0x4400640078032 0x1e0038005002e 0x2622006c0050695) (w 0x14003800d1f16 0x1e0038f8b0022 0x440038015001d 0x140044007800a)))) (q (q (q (w 0x23f405684868013 0x2dda006ca210b32 0x38d44c88263078a 0xc5433f800d1316) (w 0x211c42787d914de 0x23bc46286e910a2 0x264c4c780090016 0xdc4c680190c5e)) (q (w 0x4400388e50292 0x228c0078c4b0006 0x17cc44f8011132a 0x1ac0d840078012) (w 0x94418984170552 0x1bbc33988490d9a 0x4438587110daa 0x2312006c6410032))) (q (q (w 0x341ce83c70586 0x166448385e309da 0x1e9c0058965131e 0x29bc4238a2110a2) (w 0x18bc00286e9109e 0xc01b8011131a 0x8f401f400d8032 0x130420f81d50f62)) (q (w 0x19cc18984170cfe 0x3cf40cd88c50f6a 0x344c585870e6a 0x264c4c783f11462) (w 0xc544238a2112ca 0x1e14539800f0fb2 0x263431786e910a2 0x440028995006e)))))) (q (q (q (w 0x1c001800b0012 0x242f9801d0032 0x143718020800b 0x2654007862d0dd2) (w 0xc01b8011131a 0x242f980050032 0x9946af8c4a800b 0x55c4f4815f0472)) (q (w 0x26244ca866f1cfe 0xc1a9801112a2 0x57c2a54007800a 0x257c4d2866f13d2) (w 0x1c00280030dca 0x60008c4a800f 0xc400280111121 0x166400040098006))) (q (w 0x1ba442380091876 0x1401b898d0c5e 0x6c00c80030a76 0x1b9400380110126) (w 0x880070c1a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h81 h90 h92 h100 h110 h114 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612788 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3716,(R u1 Z6 1),(R u1 Z6 1)⟩,Z785,Z1595,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z181,Z3908,Z181,Z181⟩,Z970,(R u100 Z1846 100),Z2830⟩,⟨⟨(R Z484 u26 26),Z3990,(R Z484 u26 26),(R Z484 u26 26)⟩,(R u85 Z1158 85),(R u100 Z2044 100),Z3188⟩,⟨⟨(R Z612 u92 92),Z4099,(R Z612 u92 92),(R Z612 u92 92)⟩,(R (R Z1391 u92 92) u123 123),Z2340,Z3436⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3786,(R u1 Z43 1),(R u1 Z43 1)⟩,Z807,Z1634,(R Z2642 u123 123)⟩,⟨⟨(R Z294 u69 69),Z3927,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1010 u28 28),(R u101 Z1890 101),Z2858⟩,⟨⟨(R u90 Z505 90),Z4024,(R u90 Z505 90),(R u90 Z505 90)⟩,Z1196,(R u121 Z2106 121),(R Z3259 u123 123)⟩,⟨⟨(R Z665 u69 69),Z4128,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1504,Z2392,Z3510⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,Z823,(R u101 (R u65 Z1698 65) 101),(R u114 (R u100 Z2685 100) 114)⟩,⟨⟨Z353,Z3947,Z353,Z353⟩,(R u85 Z1064 85),(R u37 Z1914 37),Z2894⟩,⟨⟨Z539,Z4059,Z539,Z539⟩,Z1222,(R (R (R Z2193 u41 41) u44 44) u59 59),(R Z3315 u124 124)⟩,⟨⟨Z698,Z4152,Z698,Z698⟩,Z1542,Z2420,Z3579⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,(R u90 Z926 90),Z1782,(R u114 Z2791 114)⟩,⟨⟨(R u65 Z434 65),Z3967,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1107 85),(R u101 Z1995 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z559,Z4077,Z559,Z559⟩,(R u90 Z1331 90),(R u100 Z2260 100),Z3341⟩,⟨Z761,Z1566,(R (R Z2458 u44 44) u64 64),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,Z789,Z1599,Z2600⟩,⟨⟨(R u100 Z185 100),Z3913,(R u100 Z185 100),(R u100 Z185 100)⟩,Z980,(R u100 Z1861 100),Z2839⟩,⟨⟨(R u90 Z491 90),Z4003,(R u90 Z491 90),(R u90 Z491 90)⟩,(R u85 Z1168 85),(R u100 Z2049 100),(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R Z616 u92 92),Z4114,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u21 Z1455 21),Z2344,Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,Z811,Z1646,Z2647⟩,⟨⟨Z331,Z3933,Z331,Z331⟩,(R Z1015 u28 28),(R u101 Z1895 101),Z2866⟩,⟨⟨Z515,Z4029,Z515,Z515⟩,Z1201,(R (R Z2139 u41 41) u44 44),Z3292⟩,⟨⟨(R Z670 u69 69),Z4132,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1525 u26 26),Z2400,Z3517⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3860,(R u1 Z103 1),(R u1 Z103 1)⟩,Z828,(R (R Z1733 u36 36) u50 50),Z2700⟩,⟨⟨Z379,Z3952,Z379,Z379⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1941 101),Z2906⟩,⟨⟨Z544,Z4063,Z544,Z544⟩,Z1226,Z2205,Z3319⟩,⟨⟨Z714,(R Z4156 u124 124),Z714,Z714⟩,Z1546,Z2426,Z3610⟩⟩,⟨⟨⟨Z155,Z3885,Z155,Z155⟩,Z943,(R u100 Z1796 100),Z2795⟩,⟨⟨(R u65 Z447 65),Z3972,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1112 85),(R u101 Z2000 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z567,Z4083,Z567,Z567⟩,(R (R u90 Z1339 90) u122 122),(R Z2272 u124 124),Z3359⟩,⟨Z772,Z1579,(R Z2482 u110 110),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,Z793,Z1606,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z247,Z3917,Z247,Z247⟩,(R Z985 u81 81),(R u100 Z1866 100),Z2849⟩,⟨⟨(R u90 Z497 90),(R Z4011 u124 124),(R u90 Z497 90),(R u90 Z497 90)⟩,Z1180,(R u100 Z2055 100),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z644 u5 5),Z4119,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1482 85),Z2383,Z3465⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3817,(R u65 Z67 65),(R u65 Z67 65)⟩,Z815,(R Z1655 u92 92),Z2665⟩,⟨⟨Z335,(R Z3937 u124 124),Z335,Z335⟩,Z1038,(R u101 (R Z1904 u69 69) 101),(R Z2880 u64 64)⟩,⟨⟨Z519,Z4033,Z519,Z519⟩,Z1214,(R (R Z2164 u110 110) u122 122),Z3299⟩,⟨⟨Z688,Z4137,Z688,Z688⟩,(R u90 Z1532 90),Z2411,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,(R u65 Z117 65),(R u65 Z117 65)⟩,Z883,(R u100 Z1751 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z402,Z3957,Z402,Z402⟩,(R u21 Z1081 21),(R u37 Z1960 37),Z2910⟩,⟨⟨Z548,Z4068,Z548,Z548⟩,Z1231,(R Z2221 u123 123),Z3325⟩,⟨⟨(R Z721 u110 110),Z4160,(R Z721 u110 110),(R Z721 u110 110)⟩,Z1556,Z2430,Z3615⟩⟩,⟨⟨⟨Z172,Z3897,Z172,Z172⟩,Z954,(R u100 Z1800 100),Z2803⟩,⟨⟨Z460,Z3977,Z460,Z460⟩,(R u21 Z1131 21),Z2020,(R u121 Z3143 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4089,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z1362 u25 25) u28 28),(R u101 Z2313 101),Z3395⟩,⟨Z776,Z1584,Z2486,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,Z797,(R (R Z1629 u28 28) u64 64),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z288,Z3922,Z288,Z288⟩,Z995,(R u100 Z1870 100),Z2853⟩,⟨⟨(R u90 Z501 90),Z4019,(R u90 Z501 90),(R u90 Z501 90)⟩,Z1190,(R u121 Z2093 121),Z3246⟩,⟨⟨Z654,Z4123,Z654,Z654⟩,(R u85 Z1493 85),Z2388,Z3501⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,Z819,Z1659,(R u114 Z2677 114)⟩,⟨⟨Z346,Z3941,Z346,Z346⟩,(R u21 Z1044 21),(R u37 Z1908 37),(R Z2885 u64 64)⟩,⟨⟨Z528,Z4054,Z528,Z528⟩,Z1218,(R (R Z2169 u110 110) u122 122),Z3306⟩,⟨⟨Z692,Z4148,Z692,Z692⟩,(R u90 Z1538 90),Z2415,Z3574⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u114 Z922 114),(R u114 Z1755 114),Z2767⟩,⟨⟨Z406,Z3961,Z406,Z406⟩,(R u85 Z1103 85),(R u37 Z1972 37),(R u121 Z2941 121)⟩,⟨⟨Z555,Z4073,Z555,Z555⟩,(R u121 Z1274 121),Z2253,Z3335⟩,⟨⟨Z747,Z4164,Z747,Z747⟩,Z1560,Z2434,Z3619⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3903,(R u100 Z176 100),(R u100 Z176 100)⟩,Z962,Z1810,Z2814⟩,⟨⟨Z472,Z3981,Z472,Z472⟩,(R u21 Z1143 21),(R Z2033 u36 36),Z3158⟩,⟨⟨Z596,Z4095,Z596,Z596⟩,(R (R Z1366 u28 28) u59 59),(R Z2325 u110 110),Z3424⟩,⟨Z781,Z1588,(R u114 Z2580 114),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3719,(R u1 Z10 1),(R u1 Z10 1)⟩,Z786,Z1596,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u100 Z182 100),Z3909,(R u100 Z182 100),(R u100 Z182 100)⟩,Z971,(R u100 Z1852 100),Z2832⟩,⟨⟨Z486,Z3995,Z486,Z486⟩,(R u85 Z1159 85),Z2045,Z3199⟩,⟨⟨Z613,Z4100,Z613,Z613⟩,(R (R Z1392 u92 92) u123 123),Z2341,Z3437⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R u1 Z45 1),(R u1 Z45 1)⟩,Z808,Z1640,(R Z2644 u123 123)⟩,⟨⟨(R Z296 u69 69),Z3929,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1011 u28 28),(R u101 Z1891 101),Z2859⟩,⟨⟨Z507,Z4025,Z507,Z507⟩,Z1197,(R u121 Z2109 121),(R Z3260 u123 123)⟩,⟨⟨(R Z666 u69 69),Z4129,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1514,Z2394,Z3512⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3832,(R u1 Z92 1),(R u1 Z92 1)⟩,Z824,(R u101 (R u65 Z1703 65) 101),(R u114 Z2686 114)⟩,⟨⟨Z371,Z3948,Z371,Z371⟩,(R u85 Z1066 85),(R u101 Z1932 101),Z2899⟩,⟨⟨Z541,Z4060,Z541,Z541⟩,Z1223,(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3316 u124 124)⟩,⟨⟨Z700,Z4153,Z700,Z700⟩,(R u90 Z1543 90),Z2421,Z3602⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,(R u114 (R u90 Z927 90) 114),Z1785,(R u114 Z2792 114)⟩,⟨⟨(R u65 Z437 65),Z3968,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z560,Z4078,Z560,Z560⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),Z2262,Z3351⟩,⟨Z763,Z1569,(R (R Z2460 u44 44) u64 64),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R u65 Z23 65),(R u65 Z23 65)⟩,Z790,Z1600,Z2601⟩,⟨⟨(R u100 Z186 100),Z3914,(R u100 Z186 100),(R u100 Z186 100)⟩,Z981,(R u100 Z1862 100),Z2840⟩,⟨⟨Z492,Z4005,Z492,Z492⟩,(R u85 Z1169 85),(R u100 Z2050 100),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R Z617 u92 92),Z4115,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u21 Z1461 21),Z2345,Z3452⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,Z812,Z1647,Z2652⟩,⟨⟨Z332,Z3934,Z332,Z332⟩,Z1021,(R u101 Z1896 101),Z2869⟩,⟨⟨Z516,Z4030,Z516,Z516⟩,Z1202,Z2147,Z3293⟩,⟨⟨Z671,Z4134,Z671,Z671⟩,(R u90 Z1527 90),Z2401,Z3519⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,Z829,(R (R Z1735 u36 36) u50 50),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z399,Z3954,Z399,Z399⟩,Z1076,(R Z1957 u110 110),Z2907⟩,⟨⟨Z545,Z4064,Z545,Z545⟩,Z1227,(R Z2217 u123 123),Z3321⟩,⟨⟨Z718,(R Z4157 u124 124),Z718,Z718⟩,Z1550,Z2427,Z3612⟩⟩,⟨⟨⟨Z158,Z3886,Z158,Z158⟩,Z944,(R u100 Z1797 100),(R u114 Z2796 114)⟩,⟨⟨(R u65 Z450 65),Z3974,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1128,Z2009,(R u121 Z3132 121)⟩,⟨⟨(R Z586 u28 28),Z4084,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R (R u90 Z1340 90) u92 92) u122 122),Z2276,Z3372⟩,⟨Z773,Z1580,(R Z2483 u110 110),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3759,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z794,Z1608,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R Z270 u5 5),Z3918,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z986 u81 81),(R u100 Z1867 100),Z2850⟩,⟨⟨Z498,Z4013,Z498,Z498⟩,Z1182,(R u100 Z2056 100),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z645,Z4120,Z645,Z645⟩,(R u85 Z1487 85),Z2385,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R u65 Z69 65),(R u65 Z69 65)⟩,Z816,Z1656,(R (R Z2668 u36 36) u50 50)⟩,⟨⟨Z336,Z3938,Z336,Z336⟩,(R Z1039 u92 92),Z1905,(R Z2881 u64 64)⟩,⟨⟨Z520,Z4050,Z520,Z520⟩,Z1215,(R (R Z2166 u110 110) u122 122),Z3300⟩,⟨⟨Z689,(R Z4138 u124 124),Z689,Z689⟩,(R u90 Z1533 90),Z2412,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z906 u50 50),(R u114 (R u100 Z1752 100) 114),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z403,(R Z3958 u124 124),Z403,Z403⟩,(R u21 Z1083 21),(R u37 Z1961 37),Z2911⟩,⟨⟨Z550,Z4069,Z550,Z550⟩,(R u121 (R u90 Z1265 90) 121),(R Z2222 u123 123),Z3327⟩,⟨⟨(R Z722 u110 110),Z4161,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1557,Z2431,Z3616⟩⟩,⟨⟨⟨Z173,Z3898,Z173,Z173⟩,Z956,(R u100 Z1801 100),Z2806⟩,⟨⟨Z463,(R Z3978 u124 124),Z463,Z463⟩,(R u21 Z1133 21),Z2025,(R u121 Z3144 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4090,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2317 101),Z3399⟩,⟨Z777,Z1585,(R Z2487 u110 110),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,Z804,(R Z1630 u64 64),Z2627⟩,⟨⟨Z289,Z3924,Z289,Z289⟩,Z996,(R u37 Z1873 37),Z2854⟩,⟨⟨(R u90 Z502 90),Z4020,(R u90 Z502 90),(R u90 Z502 90)⟩,Z1191,(R u121 Z2096 121),Z3247⟩,⟨⟨Z656,Z4124,Z656,Z656⟩,Z1496,Z2389,Z3505⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,Z820,(R u37 (R u1 Z1666 1) 37),(R u100 Z2679 100)⟩,⟨⟨(R Z347 u69 69),Z3943,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1049 21),(R u37 Z1909 37),Z2887⟩,⟨⟨Z531,Z4055,Z531,Z531⟩,Z1219,Z2170,Z3310⟩,⟨⟨Z693,Z4149,Z693,Z693⟩,(R u90 Z1539 90),Z2416,Z3575⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u90 Z923 90),(R u114 Z1757 114),Z2768⟩,⟨⟨(R u1 Z408 1),Z3963,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1104 85),(R u101 Z1985 101),(R u121 Z2942 121)⟩,⟨⟨Z556,Z4074,Z556,Z556⟩,(R u121 Z1277 121),(R u100 Z2254 100),Z3337⟩,⟨⟨Z749,(R Z4165 u124 124),Z749,Z749⟩,Z1561,Z2435,Z3620⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3904,(R u100 Z177 100),(R u100 Z177 100)⟩,Z967,Z1811,Z2815⟩,⟨⟨Z474,Z3985,Z474,Z474⟩,(R u21 Z1144 21),(R Z2034 u36 36),Z3178⟩,⟨⟨Z598,Z4096,Z598,Z598⟩,Z1384,Z2330,Z3432⟩,⟨Z782,Z1589,(R u114 Z2586 114),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3721,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z787,Z1597,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨(R u100 Z183 100),Z3911,(R u100 Z183 100),(R u100 Z183 100)⟩,Z972,(R u100 Z1853 100),Z2837⟩,⟨⟨(R u90 Z488 90),Z3997,(R u90 Z488 90),(R u90 Z488 90)⟩,(R u85 Z1166 85),Z2046,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R Z614 u92 92),Z4101,(R Z614 u92 92),(R Z614 u92 92)⟩,(R Z1393 u123 123),Z2342,Z3439⟩⟩,⟨⟨⟨Z61,Z3789,Z61,Z61⟩,Z809,Z1641,(R Z2645 u123 123)⟩,⟨⟨(R Z298 u69 69),Z3930,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1013 u28 28),(R u101 Z1892 101),Z2862⟩,⟨⟨Z512,Z4027,Z512,Z512⟩,Z1199,Z2112,(R Z3262 u123 123)⟩,⟨⟨(R Z668 u69 69),(R Z4130 u124 124),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1515,Z2395,Z3514⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,Z825,(R u101 (R u65 Z1704 65) 101),(R u114 (R u100 Z2689 100) 114)⟩,⟨⟨Z372,Z3950,Z372,Z372⟩,(R u85 Z1068 85),(R u101 Z1934 101),Z2900⟩,⟨⟨Z542,Z4061,Z542,Z542⟩,Z1224,(R (R Z2195 u44 44) u59 59),Z3317⟩,⟨⟨Z703,Z4154,Z703,Z703⟩,(R u90 Z1544 90),Z2424,Z3604⟩⟩,⟨⟨⟨Z149,Z3883,Z149,Z149⟩,(R u114 (R u90 Z929 90) 114),(R Z1787 u36 36),Z2793⟩,⟨⟨(R u65 Z441 65),Z3970,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1110 85),(R u101 Z1997 101),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z565,Z4081,Z565,Z565⟩,(R (R (R u90 Z1337 90) u92 92) u122 122),(R u100 Z2264 100),Z3352⟩,⟨Z766,Z1571,(R (R Z2461 u44 44) u64 64),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,Z791,Z1601,Z2604⟩,⟨⟨(R u100 Z187 100),(R Z3915 u124 124),(R u100 Z187 100),(R u100 Z187 100)⟩,Z982,(R u100 Z1864 100),Z2841⟩,⟨⟨(R u90 Z495 90),Z4006,(R u90 Z495 90),(R u90 Z495 90)⟩,(R u85 Z1170 85),Z2052,(R (R Z3210 u110 110) u122 122)⟩,⟨⟨Z618,Z4117,Z618,Z618⟩,(R u85 Z1475 85),Z2354,Z3454⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3814,(R u65 Z65 65),(R u65 Z65 65)⟩,Z813,(R Z1653 u92 92),Z2654⟩,⟨⟨Z333,Z3935,Z333,Z333⟩,(R Z1036 u92 92),(R u101 Z1898 101),Z2875⟩,⟨⟨Z517,(R Z4031 u124 124),Z517,Z517⟩,Z1205,Z2152,Z3294⟩,⟨⟨Z677,Z4135,Z677,Z677⟩,Z1529,Z2408,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3862,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 (R u1 Z836 1) 21),(R u100 Z1749 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z400,Z3955,Z400,Z400⟩,(R u21 Z1078 21),Z1958,Z2908⟩,⟨⟨Z546,Z4065,Z546,Z546⟩,Z1228,(R Z2219 u123 123),Z3322⟩,⟨⟨(R Z719 u110 110),Z4158,(R Z719 u110 110),(R Z719 u110 110)⟩,Z1553,Z2428,Z3613⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3895,(R Z163 u36 36),(R Z163 u36 36)⟩,Z945,(R u100 Z1798 100),(R u114 Z2797 114)⟩,⟨⟨Z455,Z3975,Z455,Z455⟩,Z1129,Z2011,(R u121 Z3137 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4085,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1341,(R u37 Z2278 37),Z3384⟩,⟨Z774,Z1582,(R Z2484 u110 110),Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3760,Z35,Z35⟩,Z795,(R Z1627 u28 28),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z284,Z3919,Z284,Z284⟩,(R Z988 u81 81),(R u100 Z1868 100),Z2851⟩,⟨⟨(R u90 Z499 90),Z4015,(R u90 Z499 90),(R u90 Z499 90)⟩,Z1187,Z2057,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z647,(R Z4121 u124 124),Z647,Z647⟩,(R u85 Z1488 85),Z2386,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,Z817,(R Z1657 u92 92),(R u114 Z2674 114)⟩,⟨⟨Z343,Z3939,Z343,Z343⟩,(R Z1040 u92 92),(R u37 Z1906 37),(R Z2883 u64 64)⟩,⟨⟨Z521,Z4051,Z521,Z521⟩,Z1216,(R Z2167 u122 122),Z3304⟩,⟨⟨Z690,Z4139,Z690,Z690⟩,Z1536,Z2413,Z3545⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z908 u26 26) u50 50),(R u100 Z1753 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z404,Z3959,Z404,Z404⟩,(R u21 Z1084 21),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨Z551,Z4070,Z551,Z551⟩,(R u121 (R u90 Z1268 90) 121),Z2250,Z3328⟩,⟨⟨(R Z723 u110 110),(R Z4162 u124 124),(R Z723 u110 110),(R Z723 u110 110)⟩,Z1558,Z2432,Z3617⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3900,(R u100 Z174 100),(R u100 Z174 100)⟩,Z957,Z1808,Z2811⟩,⟨⟨Z466,Z3979,Z466,Z466⟩,(R u21 Z1140 21),Z2026,(R u121 Z3150 121)⟩,⟨⟨Z592,Z4092,Z592,Z592⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2320 101),Z3412⟩,⟨Z778,Z1586,(R u121 (R u114 Z2516 114) 121),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,Z805,(R (R Z1631 u28 28) u64 64),Z2639⟩,⟨⟨Z291,Z3925,Z291,Z291⟩,Z999,(R u37 (R Z1888 u5 5) 37),Z2855⟩,⟨⟨Z503,Z4021,Z503,Z503⟩,Z1193,(R u121 Z2100 121),Z3252⟩,⟨⟨Z657,Z4126,Z657,Z657⟩,Z1500,Z2390,Z3506⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3828,(R u1 Z89 1),(R u1 Z89 1)⟩,Z821,(R u37 (R u1 Z1672 1) 37),Z2680⟩,⟨⟨(R Z349 u69 69),Z3945,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),Z2888⟩,⟨⟨Z532,Z4056,Z532,Z532⟩,Z1220,Z2188,(R Z3312 u124 124)⟩,⟨⟨Z694,Z4150,Z694,Z694⟩,Z1540,Z2417,Z3577⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u114 (R u90 Z924 90) 114),(R u114 Z1758 114),(R Z2778 u50 50)⟩,⟨⟨(R u1 Z411 1),Z3965,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1105 85),(R u101 Z1986 101),(R u121 Z2943 121)⟩,⟨⟨Z557,Z4075,Z557,Z557⟩,(R u121 Z1280 121),Z2256,Z3338⟩,⟨⟨Z751,(R Z4166 u124 124),Z751,Z751⟩,Z1562,Z2437,Z3632⟩⟩,⟨⟨⟨Z178,Z3905,Z178,Z178⟩,Z968,Z1817,Z2823⟩,⟨⟨Z477,Z3987,Z477,Z477⟩,(R u85 Z1156 85),(R u100 Z2042 100),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z600,(R Z4097 u124 124),Z600,Z600⟩,(R (R Z1389 u92 92) u123 123),Z2332,Z3433⟩,⟨Z783,Z1591,(R (R u114 Z2588 114) u122 122),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,Z788,Z1598,Z2594⟩,⟨⟨Z184,Z3912,Z184,Z184⟩,Z979,(R u100 Z1858 100),Z2838⟩,⟨⟨Z489,Z3999,Z489,Z489⟩,(R u85 Z1167 85),(R u100 Z2048 100),(R Z3206 u122 122)⟩,⟨⟨(R Z615 u92 92),Z4102,(R Z615 u92 92),(R Z615 u92 92)⟩,(R u21 Z1449 21),Z2343,Z3445⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R u65 Z62 65),(R u65 Z62 65)⟩,Z810,Z1642,(R Z2646 u123 123)⟩,⟨⟨(R Z326 u5 5),Z3931,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1014 u28 28),(R u101 Z1894 101),Z2865⟩,⟨⟨Z513,Z4028,Z513,Z513⟩,Z1200,Z2117,(R Z3263 u123 123)⟩,⟨⟨(R Z669 u69 69),Z4131,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1516,Z2399,Z3515⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3858,(R u1 Z102 1),(R u1 Z102 1)⟩,Z827,Z1712,(R u100 Z2692 100)⟩,⟨⟨Z378,Z3951,Z378,Z378⟩,(R u85 Z1073 85),(R u101 Z1937 101),Z2901⟩,⟨⟨Z543,(R Z4062 u124 124),Z543,Z543⟩,Z1225,(R (R Z2196 u41 41) u59 59),Z3318⟩,⟨⟨Z708,Z4155,Z708,Z708⟩,(R u90 Z1545 90),Z2425,Z3608⟩⟩,⟨⟨⟨Z152,Z3884,Z152,Z152⟩,Z936,(R Z1788 u36 36),Z2794⟩,⟨⟨(R u65 Z443 65),Z3971,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1111 85),(R u101 Z1998 101),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z566,Z4082,Z566,Z566⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),(R u100 Z2267 100),Z3353⟩,⟨Z771,Z1572,Z2478,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,Z792,Z1603,Z2613⟩,⟨⟨Z188,Z3916,Z188,Z188⟩,(R Z983 u81 81),(R u100 Z1865 100),Z2842⟩,⟨⟨Z496,Z4009,Z496,Z496⟩,(R u85 Z1171 85),(R u100 Z2054 100),Z3211⟩,⟨⟨(R Z643 u5 5),Z4118,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1481 85),Z2382,Z3458⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,Z814,(R Z1654 u92 92),Z2656⟩,⟨⟨Z334,Z3936,Z334,Z334⟩,(R Z1037 u92 92),(R u101 Z1901 101),Z2878⟩,⟨⟨Z518,Z4032,Z518,Z518⟩,Z1213,Z2158,Z3298⟩,⟨⟨Z683,Z4136,Z683,Z683⟩,Z1530,Z2409,Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3863,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R u1 Z842 1) 21),(R u114 (R u100 Z1750 100) 114),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z401,Z3956,Z401,Z401⟩,(R u21 Z1080 21),(R u37 Z1959 37),Z2909⟩,⟨⟨Z547,Z4066,Z547,Z547⟩,Z1230,(R Z2220 u123 123),Z3323⟩,⟨⟨(R Z720 u110 110),Z4159,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1554,Z2429,Z3614⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3896,(R Z164 u36 36),(R Z164 u36 36)⟩,Z946,(R u100 Z1799 100),(R u114 Z2798 114)⟩,⟨⟨Z459,Z3976,Z459,Z459⟩,(R u21 Z1130 21),Z2019,(R u121 Z3138 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4086,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1358,(R u37 Z2291 37),Z3394⟩,⟨Z775,Z1583,(R Z2485 u110 110),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,Z796,(R (R Z1628 u28 28) u64 64),(R Z2619 u59 59)⟩,⟨⟨Z287,Z3920,Z287,Z287⟩,Z989,(R u100 Z1869 100),Z2852⟩,⟨⟨Z500,Z4018,Z500,Z500⟩,Z1189,Z2061,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z648,Z4122,Z648,Z648⟩,(R u85 Z1490 85),Z2387,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R u65 Z71 65),(R u65 Z71 65)⟩,Z818,(R Z1658 u92 92),(R u114 (R u100 Z2676 100) 114)⟩,⟨⟨Z344,Z3940,Z344,Z344⟩,(R Z1041 u92 92),(R u37 Z1907 37),(R Z2884 u64 64)⟩,⟨⟨Z522,Z4052,Z522,Z522⟩,Z1217,(R (R Z2168 u110 110) u122 122),Z3305⟩,⟨⟨Z691,Z4140,Z691,Z691⟩,(R u90 Z1537 90),Z2414,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u90 Z920 90),(R u114 (R u100 Z1754 100) 114),Z2753⟩,⟨⟨Z405,Z3960,Z405,Z405⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨Z554,Z4072,Z554,Z554⟩,(R u121 (R u90 Z1271 90) 121),(R u100 Z2251 100),Z3333⟩,⟨⟨Z724,Z4163,Z724,Z724⟩,Z1559,Z2433,Z3618⟩⟩,⟨⟨⟨Z175,Z3902,Z175,Z175⟩,Z959,Z1809,Z2813⟩,⟨⟨Z470,Z3980,Z470,Z470⟩,(R u21 Z1142 21),Z2031,Z3155⟩,⟨⟨Z595,Z4094,Z595,Z595⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2322 101),Z3417⟩,⟨Z780,Z1587,(R u114 Z2574 114),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3784,(R u1 Z40 1),(R u1 Z40 1)⟩,Z806,(R (R Z1632 u28 28) u64 64),(R Z2641 u123 123)⟩,⟨⟨Z293,Z3926,Z293,Z293⟩,Z1008,(R u101 Z1889 101),Z2856⟩,⟨⟨(R u90 Z504 90),Z4023,(R u90 Z504 90),(R u90 Z504 90)⟩,Z1195,(R u121 Z2102 121),(R Z3258 u123 123)⟩,⟨⟨Z660,Z4127,Z660,Z660⟩,Z1503,Z2391,Z3508⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R u1 Z90 1),(R u1 Z90 1)⟩,Z822,(R u101 (R u65 Z1692 65) 101),(R u100 Z2683 100)⟩,⟨⟨(R Z352 u69 69),Z3946,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1060 85),(R u37 Z1913 37),Z2889⟩,⟨⟨Z533,Z4058,Z533,Z533⟩,Z1221,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3313 u124 124)⟩,⟨⟨Z695,(R Z4151 u124 124),Z695,Z695⟩,Z1541,Z2418,Z3578⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u114 Z925 114),Z1765,(R u114 Z2790 114)⟩,⟨⟨(R u1 Z417 1),Z3966,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u121 Z2944 121)⟩,⟨⟨Z558,(R Z4076 u124 124),Z558,Z558⟩,(R u90 Z1322 90),(R u100 Z2258 100),Z3339⟩,⟨⟨Z757,Z4167,Z757,Z757⟩,Z1563,(R (R Z2456 u44 44) u64 64),Z3633⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3907,(R u100 Z180 100),(R u100 Z180 100)⟩,Z969,(R u100 Z1845 100),Z2829⟩,⟨⟨(R Z480 u26 26),Z3989,(R Z480 u26 26),(R Z480 u26 26)⟩,(R u85 Z1157 85),(R u100 Z2043 100),Z3186⟩,⟨⟨Z604,(R Z4098 u124 124),Z604,Z604⟩,(R (R Z1390 u92 92) u123 123),Z2333,Z3434⟩,⟨Z784,Z1592,(R (R u114 Z2589 114) u122 122),Z3715⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
