import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2693023 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 141300197728417) (lf 17248952513) (lf 141838207991812)) (node (lf 99516339626131) (lf 14027448519) (lf 3293515) (lf 99516339626131)) (node (lf 12148121765) (lf 123709890928797) (lf 3473791) (lf 12148121765)) (node (lf 1387141674136125460) (lf 139104396091621) (lf 1387141674136125460) (lf 1387141674136125460))) (node (node (lf 4764917767) (lf 11953940565911115702276) (lf 3383707) (lf 4764917767)) (node (lf 1677910023) (lf 132505178579145) (lf 3391835) (lf 1677910023)) (node (lf 11141415048) (lf 193520556818512) (lf 123155503644696) (lf 11141415048)) (node (lf 4228358203) (lf 62129856946281) (lf 4228358203) (lf 4228358203))) (node (node (lf 13490004101) (lf 113812943986823) (lf 3309867) (lf 13490004101)) (node (lf 972865490711117960) (lf 119311307415701) (lf 3408231) (lf 972865490711117960)) (node (lf 15906218149) (lf 59930430971973) (lf 1736788) (lf 15906218149)) (node (lf 68723570745373) (lf 1007699) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 29138736029715) (lf 1794255) (lf 3350935) (lf 29138736029715)) (node (lf 35736342700049) (lf 119311307448473) (lf 3506547) (lf 35736342700049)) (node (lf 11216124826914795126800) (lf 1612345847780524070) (lf 116561655005256) (lf 11216124826914795126800)) (node (lf 1564735) (lf 1711436586065690684) (lf 1564735) (lf 1564735)))) (node (node (node (lf 9798992004) (lf 1153027620231151776) (lf 3187075) (lf 9798992004)) (node (lf 117108525703317) (lf 62128917192783) (lf 3375445) (lf 117108525703317)) (node (lf 125906229436549) (lf 139103053717661) (lf 85771570872336) (lf 125906229436549)) (node (lf 12617949332) (lf 1135039063399170220) (lf 12617949332) (lf 12617949332))) (node (node (lf 13355901063) (lf 117111478853765) (lf 3408153) (lf 13355901063)) (node (lf 188423) (lf 696403) (lf 3408225) (lf 188423)) (node (lf 1433773) (lf 141302345490653) (lf 1277980) (lf 1433773)) (node (lf 1548349) (lf 13577312605488510992464) (lf 1548349) (lf 1548349))) (node (node (lf 918828891648401540) (lf 12101532526851584983048) (lf 3391797) (lf 918828891648401540)) (node (lf 1286173) (lf 118761551593620) (lf 3539303) (lf 1286173)) (node (lf 7449600047) (lf 13134550210374361710628) (lf 2064508) (lf 7449600047)) (node (lf 106115557187741) (lf 679987) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 29139004497941) (lf 7315497029) (lf 3506497) (lf 29139004497941)) (node (lf 10625612834976674545680) (lf 15101272217) (lf 3219847) (lf 10625612834976674545680)) (node (lf 16174686381) (lf 7584161865) (lf 138551887888456) (lf 16174686381)) (node (lf 4362592303) (lf 140754468831420) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 4630683653) (lf 46734412161093) (lf 3293443) (lf 4630683653)) (node (lf 99516339626117) (lf 62128917192777) (lf 3490133) (lf 99516339626117)) (node (lf 319495) (lf 1826911) (lf 123154966773776) (lf 319495)) (node (lf 4228276263) (lf 7584211023) (lf 4228276263) (lf 4228276263))) (node (node (lf 40133852274697) (lf 1026932878649892996) (lf 3293467) (lf 40133852274697)) (node (lf 1261025489527685140) (lf 1744981) (lf 3539297) (lf 1261025489527685140)) (node (lf 4094042157) (lf 141302345474209) (lf 116558702215196) (lf 4094042157)) (node (lf 68723570860061) (lf 141303419117745) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 7674638256168252850312) (lf 972891882211819716) (lf 3359031) (lf 7674638256168252850312)) (node (lf 121506840682645) (lf 188022797254726) (lf 3375473) (lf 121506840682645)) (node (lf 12819226791) (lf 15369535652) (lf 131953475846196) (lf 12819226791)) (node (lf 106115557138589) (lf 8389615707) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 46732801155093) (lf 14832738501) (lf 3227973) (lf 46732801155093)) (node (lf 106113677893777) (lf 122060556427418) (lf 3441021) (lf 106113677893777)) (node (lf 8855301943827497320592) (lf 62129722662989) (lf 138552693194836) (lf 8855301943827497320592)) (node (lf 1581121) (lf 210014909087806) (lf 1581121) (lf 1581121)))) (node (node (node (lf 13221601413) (lf 55530236715013) (lf 3449251) (lf 13221601413)) (node (lf 7822122132367603810436) (lf 101553901283135817486237712) (lf 3424599) (lf 7822122132367603810436)) (node (lf 11208532105) (lf 794719) (lf 98966247473176) (lf 11208532105)) (node (lf 170428463464470) (lf 909359) (lf 170428463464470) (lf 170428463464470))) (node (node (lf 110511187370119) (lf 598087) (lf 3178789) (lf 110511187370119)) (node (lf 720660063086346376) (lf 1531270608053633044) (lf 3457381) (lf 720660063086346376)) (node (lf 12685025453) (lf 9445746397716005191840) (lf 138548935098396) (lf 12685025453)) (node (lf 68723839311917) (lf 9445818464107209818288) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 10134659219) (lf 972891882211819656) (lf 3522871) (lf 10134659219)) (node (lf 35736342732825) (lf 1540282755110715414) (lf 3482023) (lf 35736342732825)) (node (lf 35737416605713) (lf 7449894951) (lf 123158187999296) (lf 35737416605713)) (node (lf 103915996946589) (lf 2072701) (lf 103915996946589) (lf 103915996946589))) (node (node (lf 83417800140907063963435012) (lf 1695823) (lf 3424585) (lf 83417800140907063963435012)) (node (lf 1008894837687255184) (lf 121510733455517) (lf 3359103) (lf 1008894837687255184)) (node (lf 417811) (lf 68726792429645) (lf 131956697071716) (lf 417811)) (node (lf 1441187619047604256) (lf 17249050865) (lf 1441187619047604256) (lf 1441187619047604256))))) (node (node (node (node (lf 1106053) (lf 141300197630113) (lf 17248821441) (lf 1106053)) (node (lf 117108525670547) (lf 13893165199) (lf 3342667) (lf 117108525670547)) (node (lf 15369347237) (lf 139103322218653) (lf 3506559) (lf 15369347237)) (node (lf 1387137825643986964) (lf 139104396091597) (lf 1387137825643986964) (lf 1387137825643986964))) (node (node (lf 10134560903) (lf 117111747322053) (lf 3178761) (lf 10134560903)) (node (lf 1677910023) (lf 123709085524113) (lf 3440987) (lf 1677910023)) (node (lf 11812520072) (lf 1585320401457250336) (lf 125354526933016) (lf 11812520072)) (node (lf 94905178124558541550665754) (lf 62129856946257) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 10268844169) (lf 13826056326) (lf 3309873) (lf 10268844169)) (node (lf 1270046982634954770) (lf 121510330671253) (lf 3424615) (lf 1270046982634954770)) (node (lf 15906349229) (lf 59930162274341) (lf 1835104) (lf 15906349229)) (node (lf 95507501207548606221221916) (lf 1007667) (lf 95507501207548606221221916) (lf 95507501207548606221221916))) (node (node (lf 46730922074131) (lf 14631420108) (lf 3375425) (lf 46730922074131)) (node (lf 53328528744465) (lf 14564368537) (lf 3252619) (lf 53328528744465)) (node (lf 12953460911) (lf 1612349146718060582) (lf 123158724870216) (lf 12953460911)) (node (lf 4362592315) (lf 208915598770236) (lf 4362592315) (lf 4362592315)))) (node (node (node (lf 2483101701) (lf 1153027620231053472) (lf 3195139) (lf 2483101701)) (node (lf 99516071190661) (lf 62127843418185) (lf 3391829) (lf 99516071190661)) (node (lf 1026919682631049348) (lf 139103053652125) (lf 1179664) (lf 1026919682631049348)) (node (lf 12148048020) (lf 1135037413527748780) (lf 12148048020) (lf 12148048020))) (node (node (lf 13356032135) (lf 125908377247941) (lf 3424537) (lf 13356032135)) (node (lf 1253401) (lf 6107603027) (lf 3473761) (lf 1253401)) (node (lf 1532079) (lf 141302345490641) (lf 98966515908636) (lf 1532079)) (node (lf 35738222026805) (lf 13577312605488510992432) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 918828892453707908) (lf 12101532530700077023240) (lf 3424565) (lf 918828892453707908)) (node (lf 33537051025429) (lf 990910679573102740) (lf 3178861) (lf 33537051025429)) (node (lf 11879702695) (lf 13134568226422339960868) (lf 109963242962996) (lf 11879702695)) (node (lf 103916399665309) (lf 1666398938913718322) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 46731190542357) (lf 14027432133) (lf 3522881) (lf 46731190542357)) (node (lf 88521223381137) (lf 14564270233) (lf 3375485) (lf 88521223381137)) (node (lf 16174817457) (lf 62129454227529) (lf 123159530176596) (lf 16174817457)) (node (lf 516155) (lf 140754468700348) (lf 516155) (lf 516155)))) (node (node (node (lf 4630814725) (lf 55530505183301) (lf 3326211) (lf 4630814725)) (node (lf 117108525670533) (lf 53331750363153) (lf 3539285) (lf 117108525670533)) (node (lf 11745419399) (lf 6510338139) (lf 138548129792016) (lf 11745419399)) (node (lf 3422871575) (lf 7584211023) (lf 3422871575) (lf 3422871575))) (node (node (lf 9739988966106397196292) (lf 1026937276964839556) (lf 3326235) (lf 9739988966106397196292)) (node (lf 1261021641035644936) (lf 186922681647172) (lf 3375461) (lf 1261021641035644936)) (node (lf 4094009381) (lf 141302345375905) (lf 123155772080156) (lf 4094009381)) (node (lf 35738221977645) (lf 1153054011731837136) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 1543675923) (lf 7969930299079227113608) (lf 3408183) (lf 1543675923)) (node (lf 6936696433977169445004) (lf 188022797254678) (lf 3408241) (lf 6936696433977169445004)) (node (lf 16040452263) (lf 7449944135) (lf 138550545711156) (lf 16040452263)) (node (lf 139101174472885) (lf 8389615675) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 46731190509573) (lf 15906480325) (lf 3342661) (lf 46731190509573)) (node (lf 123708011454621) (lf 123709890978005) (lf 3473789) (lf 123708011454621)) (node (lf 434227) (lf 62129722662957) (lf 125359358771296) (lf 434227)) (node (lf 35738356260913) (lf 210014908956734) (lf 35738356260913) (lf 35738356260913)))) (node (node (node (lf 13221666949) (lf 55531042086981) (lf 3482023) (lf 13221666949)) (node (lf 1237015) (lf 123709085573321) (lf 3473751) (lf 1237015)) (node (lf 11879620745) (lf 778331) (lf 105563317338136) (lf 11879620745)) (node (lf 170427658059798) (lf 132507191861423) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 13490004103) (lf 4899528711) (lf 3162411) (lf 13490004103)) (node (lf 972865490711134356) (lf 186922681532436) (lf 3506533) (lf 972865490711134356)) (node (lf 11879686285) (lf 827491) (lf 1474612) (lf 11879686285)) (node (lf 68723839311901) (lf 1153054011731607728) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 10403094675) (lf 972891882211803272) (lf 3391803) (lf 10403094675)) (node (lf 53328528777241) (lf 123709622493385) (lf 3359091) (lf 53328528777241)) (node (lf 62126769446957) (lf 7449665575) (lf 125357211287616) (lf 62126769446957)) (node (lf 139100905971885) (lf 208915598884972) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 83418980732527781374738436) (lf 5436465223) (lf 3457353) (lf 83418980732527781374738436)) (node (lf 1351717) (lf 139103053766813) (lf 3383707) (lf 1351717)) (node (lf 1482805) (lf 68726792429613) (lf 138553766936676) (lf 1482805)) (node (lf 1441187618913386528) (lf 17249050849) (lf 1441187618913386528) (lf 1441187618913386528))))) (node (node (node (node (lf 1204357) (lf 869299194305052832) (lf 1157563658807279808) (lf 1204357)) (node (lf 117110136283283) (lf 1712209) (lf 3211601) (lf 117110136283283)) (node (lf 12148056197) (lf 139103053717709) (lf 3539327) (lf 12148056197)) (node (lf 1387141674136010772) (lf 139104396091565) (lf 1387141674136010772) (lf 1387141674136010772))) (node (node (lf 11208302727) (lf 125907840344261) (lf 3178773) (lf 11208302727)) (node (lf 204823) (lf 132505178546321) (lf 3318163) (lf 204823)) (node (lf 11812503688) (lf 193520556818464) (lf 131951596797976) (lf 11812503688)) (node (lf 12819341499) (lf 62129856716849) (lf 12819341499) (lf 12819341499))) (node (node (lf 13490069641) (lf 1646665) (lf 3326257) (lf 13490069641)) (node (lf 1270064574820999186) (lf 120960776315076) (lf 3457383) (lf 1270064574820999186)) (node (lf 1433647) (lf 13134568226422340206660) (lf 1867876) (lf 1433647)) (node (lf 95509714830349899919622172) (lf 811091) (lf 95509714830349899919622172) (lf 95509714830349899919622172))) (node (node (lf 46731190509587) (lf 5436448837) (lf 3408193) (lf 46731190509587)) (node (lf 53330676293657) (lf 15101272265) (lf 3449251) (lf 53330676293657)) (node (lf 16174686383) (lf 7584161893) (lf 125357748158536) (lf 16174686383)) (node (lf 4362592303) (lf 141304224522429) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 4630585349) (lf 1153027620096835744) (lf 3227907) (lf 4630585349)) (node (lf 117108257235077) (lf 44535388905489) (lf 3424597) (lf 117108257235077)) (node (lf 1368103) (lf 8265136760400524181660) (lf 105562780467216) (lf 1368103)) (node (lf 103366241058964) (lf 1957999) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 1122313) (lf 125908377182341) (lf 3490073) (lf 1122313)) (node (lf 18143619768341) (lf 745555) (lf 3490145) (lf 18143619768341)) (node (lf 12483674284) (lf 141302345490593) (lf 105563585773596) (lf 12483674284)) (node (lf 68723839311931) (lf 13577312605488242360368) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 114910844690577) (lf 110514274869385) (lf 3506485) (lf 114910844690577)) (node (lf 33537319477269) (lf 6376022087) (lf 3309933) (lf 33537319477269)) (node (lf 12819243183) (lf 15839568068) (lf 123157382692916) (lf 12819243183)) (node (lf 139100906021045) (lf 2097368) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 29138736029701) (lf 14832771277) (lf 3547567) (lf 29138736029701)) (node (lf 106113677893785) (lf 1008925627771322520) (lf 3391869) (lf 106113677893785)) (node (lf 16174686353) (lf 1941613) (lf 125358553464916) (lf 16174686353)) (node (lf 516143) (lf 1153060608667254972) (lf 516143) (lf 516143)))) (node (node (node (lf 11074084997) (lf 55531042054213) (lf 3350935) (lf 11074084997)) (node (lf 117110136348821) (lf 62128917192721) (lf 3359063) (lf 117110136348821)) (node (lf 11678310534) (lf 6510338139) (lf 85772107743256) (lf 11678310534)) (node (lf 4228177943) (lf 7584210991) (lf 4228177943) (lf 4228177943))) (node (node (lf 9731907719) (lf 1630279) (lf 3211553) (lf 9731907719)) (node (lf 1261025489527685128) (lf 186922681647124) (lf 3391845) (lf 1261025489527685128)) (node (lf 7315234853) (lf 9445746397716005191888) (lf 125354795368476) (lf 7315234853)) (node (lf 35738221977629) (lf 1153054011731837104) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 1812111379) (lf 936859236700815496) (lf 3424567) (lf 1812111379)) (node (lf 1318945) (lf 188021991850006) (lf 3441009) (lf 1318945)) (node (lf 16040583343) (lf 7449944103) (lf 109964048269376) (lf 16040583343)) (node (lf 106115557073053) (lf 1007707) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 46732801187861) (lf 13758931085) (lf 3375433) (lf 46732801187861)) (node (lf 106113677861009) (lf 139103322218715) (lf 3506557) (lf 106113677861009)) (node (lf 3557187603) (lf 68727060930637) (lf 131956428636256) (lf 3557187603)) (node (lf 1441187619047702576) (lf 210014103650366) (lf 1441187619047702576) (lf 1441187619047702576)))) (node (node (node (lf 13221798021) (lf 55531042021381) (lf 3514795) (lf 13221798021)) (node (lf 1677910035) (lf 132505178595529) (lf 3490135) (lf 1677910035)) (node (lf 11812520100) (lf 778319) (lf 109961363914776) (lf 11812520100)) (node (lf 170428463366166) (lf 16040706222) (lf 170428463366166) (lf 170428463366166))) (node (node (lf 10268778629) (lf 647239) (lf 3244331) (lf 10268778629)) (node (lf 972861642219094152) (lf 121510599237829) (lf 3539301) (lf 972861642219094152)) (node (lf 15906250925) (lf 1876069) (lf 1572928) (lf 15906250925)) (node (lf 68723570810925) (lf 1153054011597390000) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 10403111059) (lf 181425459019852) (lf 3178813) (lf 10403111059)) (node (lf 53328528777233) (lf 15101272277) (lf 3391859) (lf 53328528777233)) (node (lf 62126769446929) (lf 1612349146718289990) (lf 131954281152576) (lf 62126769446929)) (node (lf 139100905971869) (lf 1711436586065690684) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 99516071190675) (lf 7449731143) (lf 3162443) (lf 99516071190675)) (node (lf 55528894275589) (lf 123709890928845) (lf 3408255) (lf 55528894275589)) (node (lf 33538661834773) (lf 13429734148748914294828) (lf 138554572243056) (lf 33538661834773)) (node (lf 106115557105825) (lf 17249050817) (lf 106115557105825) (lf 106115557105825))))) (node (node (node (node (lf 1204359) (lf 1153027620231151792) (lf 3162371) (lf 1204359)) (node (lf 99516339658901) (lf 53331750412361) (lf 3342673) (lf 99516339658901)) (node (lf 15369412773) (lf 121510330736797) (lf 83572547584016) (lf 15369412773)) (node (lf 12617949348) (lf 1080994217999302828) (lf 12617949348) (lf 12617949348))) (node (node (lf 11208417415) (lf 125908377215173) (lf 3375385) (lf 11208417415)) (node (lf 188435) (lf 8855446076609906966672) (lf 3375457) (lf 188435)) (node (lf 163831125229612) (lf 1585320401457250336) (lf 138548666662936) (lf 163831125229612)) (node (lf 12685107355) (lf 62129722695761) (lf 12685107355) (lf 12685107355))) (node (node (lf 13490135177) (lf 12101532530700077023300) (lf 3375413) (lf 13490135177)) (node (lf 102265051635858) (lf 120960776315028) (lf 3506535) (lf 102265051635858)) (node (lf 4228243495) (lf 13134568226422340206628) (lf 1966192) (lf 4228243495)) (node (lf 106115557187765) (lf 811059) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 46732801122323) (lf 7315529805) (lf 3440961) (lf 46732801122323)) (node (lf 53330676293649) (lf 123709622395033) (lf 3187075) (lf 53330676293649)) (node (lf 12953460909) (lf 7047258185) (lf 131954818023496) (lf 12953460909)) (node (lf 532543) (lf 140754468831452) (lf 532543) (lf 532543)))) (node (node (node (lf 2483200005) (lf 1613893) (lf 3252619) (lf 2483200005)) (node (lf 117110136316053) (lf 62128917192781) (lf 3473749) (lf 117110136316053)) (node (lf 385063) (lf 9298167940976811278492) (lf 116557896908816) (lf 385063)) (node (lf 103366241058964) (lf 925807) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 40133852209157) (lf 954875284611965060) (lf 3522841) (lf 40133852209157)) (node (lf 10330320810210796666888) (lf 679955) (lf 3514795) (lf 10330320810210796666888)) (node (lf 3288703013) (lf 123709890961569) (lf 109961632350236) (lf 3288703013)) (node (lf 68723570860085) (lf 141303419347121) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 7674566190327676371080) (lf 119311039013001) (lf 3522869) (lf 7674566190327676371080)) (node (lf 88521223397525) (lf 6375923735) (lf 3285391) (lf 88521223397525)) (node (lf 16040468655) (lf 15839568036) (lf 125356405981236) (lf 16040468655)) (node (lf 106115557138605) (lf 1024123) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 46730922074117) (lf 15906513101) (lf 3178821) (lf 46730922074117)) (node (lf 123705863938201) (lf 12765696389844703002650) (lf 3416479) (lf 123705863938201)) (node (lf 132504104607889) (lf 68727060930661) (lf 131955623329876) (lf 132504104607889)) (node (lf 12819316910) (lf 210014909087838) (lf 12819316910) (lf 12819316910)))) (node (node (node (lf 13221568645) (lf 46734143692805) (lf 3416479) (lf 13221568645)) (node (lf 117110136283269) (lf 101553310987325458780586000) (lf 3408215) (lf 117110136283269)) (node (lf 11879637157) (lf 6510338127) (lf 1245208) (lf 11879637157)) (node (lf 170428463464486) (lf 909391) (lf 170428463464486) (lf 170428463464486))) (node (node (lf 10268778631) (lf 5302198343) (lf 3293473) (lf 10268778631)) (node (lf 119307280490633) (lf 1531270608053633044) (lf 3424613) (lf 119307280490633)) (node (lf 7315365933) (lf 8302034753247350751392) (lf 131951865233436) (lf 7315365933)) (node (lf 68723839311925) (lf 1085498367919390896) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 1812127763) (lf 972888033719779464) (lf 3506487) (lf 1812127763)) (node (lf 18143888220177) (lf 188022797156374) (lf 3457393) (lf 18143888220177)) (node (lf 1450033) (lf 7047012391) (lf 116561118134336) (lf 1450033)) (node (lf 139101174472861) (lf 1007675) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 46732801122309) (lf 15906611405) (lf 3408201) (lf 46732801122309)) (node (lf 123708011454617) (lf 139103053766869) (lf 3539325) (lf 123708011454617)) (node (lf 483379) (lf 68727060930605) (lf 138553498501216) (lf 483379)) (node (lf 1441187619047702560) (lf 1720442135247568958) (lf 1441187619047702560) (lf 1441187619047702560)))) (node (node (node (lf 2617434119) (lf 11953940561512800755716) (lf 3547567) (lf 2617434119)) (node (lf 1677910035) (lf 123709085556937) (lf 3539287) (lf 1677910035)) (node (lf 96768164659336) (lf 1843297) (lf 116558433779736) (lf 96768164659336)) (node (lf 1396149972701069334) (lf 1974385) (lf 1396149972701069334) (lf 1396149972701069334))) (node (node (lf 110511187370117) (lf 581639) (lf 3260715) (lf 110511187370117)) (node (lf 972865490711134344) (lf 121510599237781) (lf 3359079) (lf 972865490711134344)) (node (lf 12684992677) (lf 59930162520101) (lf 1638472) (lf 12684992677)) (node (lf 68723570810909) (lf 1007715) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 1220629) (lf 1695949) (lf 3277117) (lf 1220629)) (node (lf 53330676293661) (lf 14564368585) (lf 3424627) (lf 53330676293661)) (node (lf 11215908654132681342992) (lf 1612349146718289958) (lf 138551351017536) (lf 11215908654132681342992)) (node (lf 9298023808194401632412) (lf 208915598884924) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 117108257235091) (lf 7449862223) (lf 3244363) (lf 117108257235091)) (node (lf 1315106069726666756) (lf 139103322218709) (lf 3441023) (lf 1315106069726666756)) (node (lf 1387141674136125476) (lf 13429788193594314162220) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 141300197728433) (lf 17248952545) (lf 141300197728433) (lf 141300197728433))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb422bfc23905a1 0x63a2c0c23d062e 0xfca2c1c091020a 0xaa41694585879e) (w 0xf6c1e082b28b0f 0x106420d84f1091e 0xdac1a584b70972 0xfca1a5c36f042a)) (q (w 0x13bc25a441b8782 0xb5a269c4d3096b 0x16262138421092a 0x9d4024458b816a) (w 0x5cc03881808093 0x163627d849484eb 0x109c228c4fb08a1 0x163e0b980b10332))) (q (q (w 0x12a42c8c4ef09d9 0xc942cac3db0b27 0x10e407f459786f2 0x3fe00084070812) (w 0xfc221cc0a50161 0x16c0634599871e 0x1634213405b819e 0xfcc1e18198818f)) (q (w 0x107427f8457019f 0x166e24c849d0832 0xad22cec3c905a5 0x13ec27c459f8552) (w 0x15622d1c4eb0b43 0x157a2d2c3fd07f6 0x169e2d285770806 0x15822d4c33b06b9)))) (q (q (q (w 0x147a2d5c2e305d6 0x16ae2d5851d05be 0x16b617582e90ac5 0x16b428e82e50a41) (w 0x16c604782c68b5f 0x15342a983fb0799 0x125427d84888aa7 0x108426d83ca8b67)) (q (w 0x16d6277846489b7 0x129a2dbc0f70a85 0x16ee27c85b989f6 0x139422545bd864e) (w 0x107425683268b7f 0x136424d45c188d2 0x114422345c3898a 0x171e277848a8b8b))) (q (q (w 0x16e424a45c98952 0x12b22e5c2d10b73 0x11a623484ad895e 0xfba2e6c5b50891) (w 0x13d41ef45cf879e 0x174e272848c8ba3 0x124420e844d0305 0x175e1e083ee8bab)) (q (w 0xfc2111c2230589 0x79c1f945d9879e 0x118a2eec3cf0bb7 0x118c0fc45df89f6) (w 0x178e27d84ea8bc3 0x152a2f2c1670259 0x5ac10645e785d6 0x17ae27d84d08bd3))))) (q (q (q (q (w 0x15ba2f6c107030d 0x12022f7c551011e 0x49c12e8441094a 0x17ce04281888be3) (w 0xfaa2fac0850011 0x7741f545f783a6 0x17ee1c783f48bf3 0x98a2fec309058d)) (q (w 0x96217cc2f9060e 0x1122135c25704d6 0xe0c1f6430789de 0x12bc226430b8616) (w 0x175415b43ed8922 0x136424745d582e6 0xd2415b85ff8972 0x177e2ef84f88c03))) (q (q (w 0x492301c4af0921 0x3bc2a1460582d6 0x182627d84be8c0f 0x49a305c3d507e5) (w 0x17ac27c44418882 0x17e22f5c3f109f3 0xd4c1fa460d8606 0x184620d82d28c1f)) (q (w 0x184e07680870181 0x13c230ac16b0245 0x139427845bf8b7e 0x18662df83de8c2f) (w 0x13aa2fac0970be9 0x79c1ef819708a2 0x79c0cb461b879e 0x187e23181f68c3b)))) (q (q (q (w 0x16d60fb85b509d9 0xd42310c2730711 0x139424c4623844e 0x189616884ff0933) (w 0x115223cc4e508f1 0x65c22ac4ff09ca 0x138c206462787e6 0xd440a083888c53)) (q (w 0x76c096462b869a 0x18a423f41cd839a 0xf720edc25d0002 0x13ac1ed462986da) (w 0x16562ca83208c5b 0x18be20b84ed07bd 0x5fa2c9c59307bd 0x138c23f463182e6))) (q (q (w 0x18ce18c82d089c7 0x18d624584ef08ed 0x62231bc1e703f1 0x5cc0cb46398352) (w 0x18f62dd83f28c77 0x1882209c4150825 0x4941a8813d075e 0x2209ec107069e)) (q (w 0xc8220ac0910102 0x1272310c503095a 0x190622b863f895e 0x24321c0810311) (w 0x191e0f3863a8c8b 0xf7a324c0750569 0x11a40fb464b879e 0x172e2e5832488d3)))))) (q (q (q (q (q (w 0xf7a326c2a905a1 0x17340fb45b58b6a 0x164c19245cd8302 0x193e2dc83248b27) (w 0xb5c328c6410335 0xf72329c0a502e6 0x107c217465586ee 0x195e14a8326885f)) (q (w 0x13c232cc2150565 0xf6c15d865b8ba6 0xd3c1a8836d041e 0xf7c1e082b48577) (w 0x106420e84f10922 0x49a225c44b089a 0x1034000443d887a 0x123415a440d881e))) (q (q (w 0x60427883c90832 0x18ca207c44b07be 0x106615482b50b66 0x12360a8814b040d) (w 0xe2a32ec2850765 0x9be1da83bb04de 0x197e2b2836f0acd 0x198603881b7081d)) (q (w 0x18e2331c26907b5 0x107c22c463980be 0x107e20f844e88b3 0x602139c273045d) (w 0x113e1e1844b8896 0x198633081b700e2 0xf6c332c65b0569 0x19a61df83448ccf)))) (q (q (q (w 0x972335c4010a79 0x71c096447f88fe 0x7640e5812c8cdb 0xacc1e083de83b3) (w 0x13b620b848b09da 0x12ac26bc4d909ad 0x112427784288957 0x19be25a84768893)) (q (w 0x11ea338c13f0311 0x18d415b447b89b2 0x19ce1e185da8c6b 0x19d607280db0a59) (w 0x233bc5c70851 0xad2203c409080e 0xb52204c4170916 0xaa40528439018e))) (q (q (w 0x105e06d8324818f 0x2c221cc65105a9 0xad2245c2b50cee 0x125416a46778cee) (w 0x108615a84890842 0x172a215c4e50855 0xaa424546798632 0x19f615486328cf7)) (q (w 0xc921d2c3a5064d 0x8b41a8467f894e 0x1a061e482d4845b 0x16d61e781e70b69) (w 0x19fa20ec41d09e9 0x1d420c468381b6 0x13ec25383208d0b 0xbac1e64495892a))))) (q (q (q (q (w 0x6fc03a844a89f7 0xd1c2ff82b48897 0x1a261b783da8d0f 0x1a2e1bb81bd07b9) (w 0xbac346c0470181 0x190632082d48d1f 0xdbc2a2419f833e 0x1a4e27a86888d23)) (q (w 0xeaa336c1cf0cd9 0xf3234ac3ef09f2 0x17140c0469785d2 0x17ae2f583aa8b8b) (w 0x1a661ae83bf07ed 0x1a6e16a83c506b9 0x13fa34ec38f07dd 0x185c25b469f89ca))) (q (q (w 0x1a862d982b48c2f 0x75409646a38b0e 0x19dc05741c98392 0xf742f184be815f) (w 0x75619d836f06be 0xf3c25fc66507bd 0x1996079820c8bc7 0x17c2337c66f0491)) (q (w 0xd8233bc3970732 0x139426a46a5878a 0x13561af84c30756 0x7561e7838f03a9) (w 0x108615482390841 0xcec1c7836f09a9 0x1a9e26983aa89ab 0xf1c25784c706c1)))) (q (q (q (w 0x67e16a819f093a 0xde415c865b07c1 0x139425b42b98436 0x12762ff834487c3) (w 0x131225bc69f0985 0xdbc1ee44c589b2 0x17fe2d982b2898f 0xf3225cc4d90971)) (q (w 0x21c0c744d987fe 0x1aa60a5820a8d3f 0xfa2352c6a505a9 0xe3c2b746ab8702) (w 0x1abe04782c88d5b 0x77a209c4130001 0x177c1fa412b8256 0x177e19d835e83bf))) (q (q (w 0x922338c6710315 0x11b423546358c6a 0x8e419d836088d7 0x1ac61b7854688db) (w 0x130a359c4b707e9 0xbfc16344c389ca 0x1a8e15486a28d6b 0x1076248841d07c5)) (q (w 0x11c2248c2e50799 0x122238c25d09c6 0xffc24840198032 0x11b61b3846c8093) (w 0x1352271c5ad0aa5 0xd940ea44d586ca 0x1046208800083ab 0x49a000c40b0001))))))) (q (q (q (q (q (q (w 0x10fc093440b8876 0x68e22d81a2824f 0x97221dc47d04b9 0x120c12e443f8902) (w 0x116e25082ee84bb 0xf2a177c4a305dd 0x137c1e5447d89ba 0xf2e27083ca8903)) (q (w 0x116a0d1c4ef0345 0x13bc23e445b89de 0x1206272848088fb 0x102a216c4af0859) (w 0x139c21d440b89ce 0x627480008877 0x10c2093c4cf024d 0x129421b4431894a))) (q (q (w 0x10462528410886f 0x10ca21fc4a5087d 0x1184222443388c2 0x118622c8198888b) (w 0x41c0c544838a0a 0x128e1c785508943 0x14aa252c1050315 0x161a257c1b70376)) (q (w 0x5041c344cf8b36 0xfa41f5818704ee 0x103e227840e870f 0x812227c09d0819) (w 0xc54305420583c2 0xa24147825c89bb 0x15e02b80c48513 0x1374062c5bb0649)))) (q (q (q (w 0x5e40cc4315862a 0x117a04ec09d09bf 0x9041294127824e 0x117e04a82c684a7) (w 0xd72182c3050445 0x113a270c33b071e 0x168406740a18142 0x33e25884a708b2)) (q (w 0x70a227c3cf098d 0xdfa0e1c40b08ba 0xd8221dc43b0996 0x74429c445d8042) (w 0x7c22e44e583a6 0x139e19d834488bb 0x95222ec33b08b9 0x19a41ee42a5854a))) (q (q (w 0x13be1eb83f089d3 0x14ae1648271061d 0x154e21f84cd06f9 0xaca2d6c28504b1) (w 0x119c0fb42ab8556 0x19cc0cc442b8856 0x922233c4510b42 0x185c1a2460b8432)) (q (w 0x19a61bc826507b6 0xc8a339c1ed0881 0x9c41184323850a 0x21435bc2c70592) (w 0xd041ed4005800a 0x3142c243418566 0x1ae61e78592818b 0xfd2264c4590991))))) (q (q (q (q (w 0x77418546bb8a0a 0x34404c430b87f2 0x3c6078820c8133 0x1af623184510331) (w 0x95a35fc3d107b5 0x119a360c26b0466 0x9ac153446783ce 0x5c128426b84b2)) (q (w 0x119c2f0401784b2 0x172415a446783ce 0xfba2f0c3250b93 0x622361c3250b76) (w 0xd12362c09503b2 0xaca109c21306f2 0x65a363c4bb0c06 0x66a0cbc1e5021e))) (q (q (w 0x10f420880a10222 0x5640fd40a18882 0x79620083cc82b3 0xc920fdc2df0799) (w 0x21c0c4443d81be 0x1b2e23e84fc8d93 0x1a561c783cf0d29 0x1b3627e8591098d)) (q (w 0x17ae1b783cf0bd5 0xfe01f808b0181 0xfd2045c38107cd 0x140c1f843e78a06) (w 0x163416946cf8c7e 0xf0416946d1894e 0x1b4636883248da7 0xf3c36ac62f09f9)))) (q (q (q (w 0x1b6601c80088daf 0x30230bc61707c5 0x1b42011c0bb0046 0x1b762c986db8782) (w 0x11be203846f043d 0x8542ffc5ff0afd 0xe3c31f83e68dbf 0x192a370c57f07cf)) (q (w 0xa141dc46e38376 0x18f419243b986da 0x10ee09a843a8c7b 0x1b9604f80a30825) (w 0xb5c373c5c306b9 0x13e627c83a88dd3 0xb12375c38f0d3a 0x1a6a376c2db044e))) (q (q (w 0xeb234dc58d0c12 0x12dc1f846ef850a 0x1bce24e82b68de3 0x1bd619d8365068d) (w 0x1bde18982ad0da1 0x60237cc0a505a9 0x100c19c46fb82e6 0x1bfe03480b08dfb)) (q (w 0x1c0618c81e70b35 0x17da381c3190879 0xfb40c045f787fa 0x24c11482ca87db) (w 0xb2e01682488127 0xfaa382c0470179 0x89c164470783ae 0x1186230849e8e13)))))) (q (q (q (q (q (w 0x2ea306c3fb0c19 0xb22385c2e901ee 0xb1a386c2c704e2 0x1af40fb452b8a56) (w 0x1c3e20183cc8d7b 0x134c1d4471185d2 0xc642ee44d3868a 0x1c5601b81228e27)) (q (w 0x96a38bc0890bf9 0xada38cc233053a 0x11c12c43ed87da 0x19560dc86548e37) (w 0x1c760b981e70331 0x50c1c4471f814a 0x1aee22c86ba8713 0x4722dec5bd07e9))) (q (q (w 0x89c1284721821a 0x1c9606f81f68e47 0x62a03fc07f0e11 0x1f40c54727811e) (w 0x11c05f4729820e 0xb0616083508e57 0x1792396c59d0335 0xb0c11945e582c6)) (q (w 0x7b42f842c38036 0x774296472f83d6 0x1cce1e786c28e63 0x1cd603380770825) (w 0x1cde14d829f04c5 0x1ce61e781bf07bd 0x1cee02382e10181 0xf8a111c2fd0445)))) (q (q (q (w 0xc1c0de817f026a 0xc64308473d8b22 0x170c16b473f83ce 0x164a2e1c23908da) (w 0x8d416b45938376 0x10ae21580b08e83 0x1aba3a1c3d109b5 0x25c25246af85c6)) (q (w 0x175e2eb82d2894b 0xd7a328c65105a5 0x11541f846b38d66 0xaea3a3c1e70e8b) (w 0xc6434e474980be 0xc641f7474b879e 0x71c2f6474d879e 0x1d4616e83cc8e9f))) (q (q (w 0xfaa346c2e70d19 0x7411747538606 0x8be0eb86aa803b 0xb0a25bc4b70d39) (w 0xb8403f42c384e2 0x22e1fc808a80ff 0x1b02270c36509c1 0x2623aac2570036)) (q (w 0x19da003c003000e 0x16141f781370342 0x164422d850307b6 0x1542c384970c7e) (w 0x19ca02ac2a9014e 0xf6c2c281370342 0x125c31f85910a06 0x2a4208857f0133))))) (q (q (q (q (w 0xbbc06580c288b7 0x132c1be8393087e 0x4dc0d081ed0816 0x10c41ed858507de) (w 0x126404c85910a06 0x116c2c384970c7e 0x85c10a82a900aa 0x16342bf40558422)) (q (w 0xf7c02a82b48133 0xaa404c84eb0912 0x17e202ac2a90bfe 0x1634396409985f6) (w 0x9c400e40c388a2 0xe04045834d069e 0x32e0528420803b 0x9c61e183c9097d))) (q (q (w 0xd7201bc0370011 0xbee19d82ef8472 0x76a04fc09f05a5 0x8e416a437d847a) (w 0x102e23782b28727 0x16442e386630565 0x101c21280788843 0x10c638a800880f3)) (q (w 0x1bd222dc08f0311 0x1294218446f8c2e 0x7f408d80c08863 0x10c402380048237) (w 0xb8c08d81070246 0x90c13541fd811e 0x54c295826f04c2 0x9c004812d000a)))) (q (q (q (w 0x30405e80f50402 0x41c08d81fd0232 0x71c0e981cf011e 0x1294171845b03a2) (w 0x14a2002c08f0316 0x186a013c50b01ba 0x161a06ec173036e 0x1e208cc3210b72)) (q (w 0x46e05280a70152 0x17c20acc0e102b1 0xd241a3826906e6 0xf5418d83ee839f) (w 0xc6c18e85f083fb 0x15c41fc856e8403 0x1494171856e84d3 0xfbe023812484d7))) (q (q (w 0xcec1c783650d65 0xe0c15083b28863 0x8413d81da8767 0xc84008821b00a6) (w 0xad415982d10b0e 0x140c2e38499095a 0xc6415484fd09fe 0xa1c11b82468043)) (q (w 0x7260e48664846f 0x18240cd83c706bd 0x1d1431d428788b2 0x116e087839903da) (w 0x472265c0410011 0xd12295c123002a 0x3c07f45718cde 0x11fa2dcc17f0302)))))))) (q (q (q (q (q (q (q (w 0x76a18bc3170626 0x2940cc42118422 0xc6402a45f982e6 0xf3c2cc4055879e) (w 0x185e1c785ea8bff 0x91a1e3c3c705dd 0x23c346461b8472 0x19be05280c28ccb)) (q (w 0x11f2339c0a505ad 0x4408d46b3855e 0x29423340118566 0xb5a233c31901ca) (w 0x90a38ac3190e02 0x5242f8472d8052 0x168420d857e8e8b 0x1d5e231841b8b1a))) (q (q (w 0x1a9230bc3650c2d 0xfd2352c23f0152 0x79c380859d0906 0x16e23acc319014a) (w 0x5cc0c0819900a6 0x191c32a84c70222 0x107c22c83cf036e 0x17fc27e85910a0a)) (q (w 0xd6c313465583ce 0xc6438087150b3a 0x189e05281e70eb2 0xbba3adc0fb0309) (w 0x1264261857f078a 0x1d7618c874d09fe 0xe3c1e786cd07e1 0xeac0f985988d9b)))) (q (q (q (w 0x16442688501098e 0xdbc2608609098a 0x2ea0f9c3cf071e 0xdc42f844c78112) (w 0x1674241437186e6 0x2942ee83738b36 0x196c32c448383ce 0x1676312869c8b33)) (q (w 0x13fc1e284c305dd 0x8e41c7869d0b3a 0x189618c867285df 0x8e4156831b05a1) (w 0xa8e15183368cb7 0xf72339c2af0819 0x1a721e9c3d3035e 0x78c220475f879e))) (q (q (w 0xaa421041e383d2 0x1a741df835e83d3 0x22439d4421871e 0x1a9608886a48e77) (w 0xf7a263c0ed098d 0x8fc16a47618376 0xaca372c6e50826 0x87c15947638436)) (q (w 0xdec1ee476588e6 0x1cc60e9873086f7 0xfc23b3c0f30a85 0x49c0e2476983ce) (w 0x7161ad83f4824f 0xc741e781e904b9 0x6e41bd476b8636 0x9ec13e83a886f7))))) (q (q (q (q (w 0x9f41ea825c84f7 0x14ba3b6c3f507e6 0xf6a3b7c5630606 0x29c26f47718786) (w 0x16de2db851689bf 0x1dce07680f70a65 0x19623bac0710a75 0x16cc1c947778b8e)) (q (w 0x1d9e3b385288ef3 0xf8a3bac7750a2d 0x4bc0fa477b836e 0x1102097c17f0b72) (w 0x1a320d5c1ab0366 0x38428440ef81de 0x2a411d82d48b73 0x181e30385288477))) (q (q (w 0x3ae29480eb0a15 0x4b2346c16d0245 0x14f20b4c16502d2 0x53c0e6477d81e6) (w 0xa841d983e9077a 0x39c32b414f8706 0xe0e20a85148543 0x151212ac03b04a9)) (q (w 0xc921d9c53f0cb2 0x18a220ac319015a 0x1a1a314c34f0352 0x1794092465786da) (w 0x8422f2c1070e9e 0x1bc2094211842e 0x18a40c7406380c6 0x18a60528516842f)))) (q (q (q (w 0x1d8a343c39507e1 0x181c05c474f8b8e 0x5fa05cc05f00ea 0xa741ce477f826a) (w 0x3be04380ee873b 0x14821d6c4ab0759 0x161a255c53300d6 0x105631f84ad082a)) (q (w 0x52409bc1370385 0x173c1ef83db0342 0x1c0a3c0c3cf0b0a 0x12fa2e4c2a90b92) (w 0x1d4a25fc3cf0376 0xbac395475387f6 0x177406687808e57 0x18fc2c8850307be))) (q (q (w 0x1a8c2c386d1092e 0x1e061e782a90632 0x492165c47b0595 0x364245478382ca) (w 0x171c3b1876c8f0b 0x19e403984a90826 0x1c0c18a83190042 0x37c15481e70b92)) (q (w 0xc64380858680e7 0xaa43bc86588edb 0x1e1e2e3859e8ef3 0x6a40c3478988a6) (w 0xd3a3c6c3df0f17 0x77434f478f8702 0x52c0e685ec8d3f 0x11c3c8c121024a)))))) (q (q (q (q (q (w 0x79c2154793820e 0x16641ef442b81b2 0xaa41e7878b0b33 0x1ddc260478b8a7e) (w 0x15223cac23909c2 0xd2c2a3478b8f16 0x152429f82e909b2 0x17721a5c78b01f6)) (q (w 0x1542a1478b8b46 0x104a1a5c34b0a7e 0x1e5e2c0825d0d4a 0x152201bc03d006d) (w 0xf4092434b8696 0x41c2a2403d8012 0x1e6e25085448f33 0x17c2a283cf0575))) (q (q (w 0xd2c3cc834b0f36 0x21c0ec818e8577 0xba409e83cc8f33 0x1e6c20c85768f37) (w 0xdc250805f0472 0xaec2b4857b0e52 0x8cc12d42bb8696 0x90c12f87188697)) (q (w 0x59436081230056 0x62c20281d9020a 0x3bc04386130d92 0xac08a4613808e) (w 0x4840c5814b0eaa 0x1c66175804707de 0x1b0412f82810695 0x83c19d86008697)))) (q (q (q (w 0xaa4199875584b6 0xec43aa479b85d6 0xbac154879b080a 0x12fc2ad47558406) (w 0x80c15487550a6a 0xccc107825a897f 0x172419d85770c02 0x12fc29c855f0af6)) (q (w 0x1c1405f820300be 0x90c01580290246 0x3ec08286c10696 0xf3409e86130e32) (w 0xac415d804705d6 0x1e542ba413d8552 0x10ea101c2a90ac6 0xd241a2823709c2))) (q (q (w 0x1d3c23d84c50556 0x125c24d85c7096a 0x85419d82390afe 0x17ea155c3190552) (w 0x37c0f383150042 0xaac29785550ace 0x151a010c2030632 0x182429f823909c2)) (q (w 0xba426c82b50912 0x1e0c0e642038552 0x841fc83cd016e 0x1a7c1ec818703a6) (w 0x860c5805f0406 0x156a05bc3fb0d2d 0x61c0e9867901be 0x14d405b85730472))))) (q (q (q (q (w 0xaa434f80210aca 0x12ec30186588043 0x854154833b0692 0x80e3638348839b) (w 0x14fc155c0fb0399 0x862a2813d0042 0xdc15dc1070f21 0x8609e80210e52)) (q (w 0x83c26886ef04b5 0x13841c786010c12 0x19e201bc5750676 0xfec15480370552) (w 0x19e42b9403787f2 0x55c02f80d5006e 0xa40918705017e 0xd2c11a82430056))) (q (q (w 0xfec07d81050d82 0xbac15d83cd0e32 0xac409e8021008e 0x138429240218552) (w 0x12242c686090df2 0xaa410a8239056e 0x156c0f385fe806f 0x4f61ff84030af2)) (q (w 0xad218ac3cf0d11 0x1e02199c1a9083a 0x19721a2c563014a 0x8e417d8247071a) (w 0x6a4274836d083b 0x8e437c443b842a 0x13d421d85270977 0x1634304847b0972)))) (q (q (q (w 0xadc244848f0c06 0xffc29f82a9042a 0x10ee0c5805f030e 0xdc2b4865f0665) (w 0x61c01082a90876 0x148a01bc18b00be 0xcce02f85650196 0x19f221dc4bb0a41)) (q (w 0x12242c6843b0472 0x10ee1548215056e 0xd1628e83450ad1 0x17c19980370876) (w 0xaac01bc0210316 0xd7c0c883f08667 0x12cc30485a109b6 0x10ee19d838f0dea))) (q (q (w 0x80a25dc2a9079e 0x18e031825d0436 0x15a42b3865f0975 0x12ee01b80fb0666) (w 0x18c24c84c30d49 0xfc418e831b09fe 0x9bc0f3838d0906 0x72c0e881690aaa)) (q (w 0x17c03581890a5e 0xcec2b483cf0552 0x136c24482b482d3 0xc6c12e86e502f2) (w 0xaa437c8587047a 0x87435083cf014a 0xcec0b486010436 0xffc155851d0ad2))))))) (q (q (q (q (q (q (w 0x3ec01082a90976 0xde2a280370202 0x8401b83330689 0x15ec02a857282d3) (w 0xde01b81690aca 0x62a0b4c3f90799 0x13341bf417980be 0x2c13383a30822)) (q (w 0xbec1248247014e 0x182423d823b0726 0x122424781350b1a 0x3ec0bc82b70de6) (w 0x8541ec82a9039a 0x4d601b82390676 0x5e6035860d0a5d 0x14d209ac1350a7d))) (q (q (w 0x736065806b0c1a 0x8e417783bf0dd1 0x5a42bc8319071e 0x2940e682ed0ae6) (w 0xdc09a85650a46 0x9ca01bc0210562 0x6e1a8834f0036 0x62a09ac1570239)) (q (w 0x736083801b8036 0x1c8201bc2b1006e 0xd7c139c15701f6 0x7cc0f385eb0876) (w 0xf3c1c7833b06de 0x148c29385250a36 0x8fc088819e8557 0x120c18e831b00c6)))) (q (q (q (w 0xaa42be855d03ce 0x10ea031c33b014a 0x13ba0cfc3cf06de 0xcce1eb81770d96) (w 0x16840cc83c307e1 0x73c25e84b308b2 0xccc267831d0636 0xd1605282a903ce)) (q (w 0x14e40ec81450b4e 0x3ec031838f033e 0x17c035818b0312 0x802031c33b0552) (w 0x185c15c810f02b6 0x79c15483cf03aa 0x133c0c381a90a92 0xe3c0f38333014a))) (q (q (w 0x177a0a2c2a90676 0xd14087819d0992 0x2940f3814501f6 0x199a0a2c38f0676) (w 0x157c1e7815b86de 0xaa40318547028a 0xfec2018049063e 0x1bc37240638922)) (q (w 0x1dac24c809d0b3e 0x13fc24184590b8e 0x4f40f3850509fa 0xaac031855b0af6) (w 0x124248840307f6 0x18e01b80210552 0x1b4204ec0210a2d 0x19406f80730152))))) (q (q (q (q (w 0x622032c3190552 0x19428a807383ba 0xa7412a406580be 0x98c1c1813d8482) (w 0xc2c04c81890466 0x14540ee858307f2 0x2943b68542828b 0x1ac2728188833f)) (q (w 0x1e042af86a300be 0x2940cf85430632 0x12aa0cfc09d00c6 0x1db2039c05f00e6) (w 0x1ce0398255814a 0x1be41e1835b07e1 0x16342d0819d0332 0xad4249848908b2))) (q (q (w 0xaae15480a503ce 0xc6415cc2a90bc1 0x1ce03982aa8617 0xfa407d805f0cad) (w 0x74c0c381890676 0xaae2b985a50ab2 0x17c03587310311 0xd1405286a2868b)) (q (w 0x67c03982ab0632 0x841548063013a 0xd3c112838880c7 0x61c04ec35100e7) (w 0x85a0cfc1070092 0x171c2c882b500be 0xf3c18c858509fa 0x149c29082a903ce)))) (q (q (q (w 0x61a10bc19f020e 0xec090811303b2 0x14cc04080910012 0x17c15480a50f0a) (w 0x89602285128123 0x24407280a50915 0x67c08382a9042e 0x1e32048c4a100be)) (q (w 0xad430183cf09ea 0x128402f81070a4e 0x14cc06b80ae842f 0x11400485110102) (w 0x1794016803b0082 0x17c1548559014a 0x17940718224815f 0x1e0418c855f0da2))) (q (q (w 0x85c05780a50552 0xaa40cf84a10122 0x24603180370042 0x1482057c3fb0921) (w 0x17c1c1851b0b92 0x41c0c384a103a6 0x14cc215855881af 0x17c04081a903a6)) (q (w 0x2405284a1030e 0x19142844081820e 0x85e06d80e30e62 0x29410b83190da1) (w 0x2bc06b808104aa 0xaec01d8041008a 0xaa401b80630122 0xaca010c53b0042)))))) (q (q (q (q (q (w 0xefc3494037893a 0xdbc15980370c06 0x19642d9823a8123 0x13d41ed42178552) (w 0xacc01b8603077e 0x1a6210dc3790436 0x126c31f84c50a06 0x8f418e839705a2)) (q (w 0xaae17484d8844b 0xcec20e836d006d 0x11ec2448609042a 0xb461548659091e) (w 0xa9201bc215006d 0x98407c8243008a 0x9dc00382c3061a 0xfa40c486ab01a2))) (q (q (w 0x17dc17681d3041a 0x1e0b4853d02d6 0x116426283c70331 0x3461c9849f0936) (w 0x66422985c70565 0x175207cc17303ce 0xaa407c42a581fa 0x96c140824281f3)) (q (w 0x8e4270424384ae 0xc7411e86e8861b 0x115c31f8392868b 0x79c0b982a90332) (w 0x11ac20f812e86bf 0x4bc27b864a825f 0x79c1af80a9014e 0x167a1afc173036e)))) (q (q (q (w 0x9d41bfc44d0c06 0x8432a85468707 0xe0e03883828787 0xf0e2a483ff0785) (w 0x1cd423b823704b9 0x166410b84ed07a2 0x8de154821b042a 0x13b40bf83430ef5)) (q (w 0x5cc0db83070b22 0x121c07382988687 0xc4c39a83250642 0xaa43cb86a50b02) (w 0x103214cc07700ce 0xad418b8067047e 0x16342e982d50b0e 0x1dec10e84eb09e2))) (q (q (w 0x86c2a3836f0122 0x26c2a282a90042 0x5fc19f83dc8123 0x5fe183859108fa) (w 0x48c02385990ac5 0x7d430e8157021a 0x79c0bf846508a6 0xaa42b98173079e)) (q (w 0x1e2c325417f836e 0x840db82d58632 0x5fe1e1802102fe 0x17c1d982eb0e09) (w 0x1dec27885d3056a 0x84154854706de 0x1bc42ef433f8a8a 0xf0e1e185428767))))) (q (q (q (q (w 0x5fc01086610a2d 0xf1e03a85c882ff 0x15221e8c2a90dbd 0xb405c417f82fe) (w 0x7c097850487d3 0x3743b681e70e26 0x6dc207806702e6 0xf0c010833d01bb)) (q (w 0xaca0bfc54902fe 0x171c28184dd0422 0x29c05484970c7e 0x79c38a867d044a) (w 0x14f21e1c2390552 0xfc2215c5430806 0x7a4281868b0e5e 0x18fc18e831b09d6))) (q (q (w 0xbbc11c869b092e 0xf3c154838f0726 0xd8c0ca83f08877 0xadc24486090b42) (w 0xc7418d80a70422 0xe3c17782390876 0x10aa232c3cf0552 0xb2c247442b82fe)) (q (w 0x84423282b30172 0xc7418d80a70152 0xaa417782390876 0xaa40ad40b9879e) (w 0x14f20adc3cf00e2 0x12542bf42cb82fe 0x10042a344658522 0x1d341d18666890f)))) (q (q (q (w 0x11021d1c2a9079e 0xa5439e80e9086e 0x4640f681eb092e 0x46626785870da2) (w 0xdd41b785c70815 0x102e19085950952 0x168425483a30641 0xaa415a84890b8e)) (q (w 0xc6415481188747 0x1cca08cc1730896 0xc6414a80e9071e 0x2a400084350816) (w 0x112c03380770232 0x1541e783190746 0x84154854702e6 0xb2c200842b02fe))) (q (q (w 0xefc37340e98a92 0x5fe17782390afe 0xe8a205c38f0632 0x1c42a383a38632) (w 0x10040748549086b 0x3a621580210596 0x6dc154859906bd 0x130414c42cb879e)) (q (w 0xd0c10d84970952 0xa660db840f0552 0xf6c190838d0771 0xee61e783190e9a) (w 0x14f2215c2ab0a2d 0x10de010842b0cc2 0xcec20e836d0de5 0x10de21b8548883b))))))))) (q (q (q (q (q (q (q (q (w 0x1492245c0e90d2d 0x122e24580210caa 0xfa637983e90ae1 0x3a424586970a35) (w 0x8221bc549086e 0x152421b853d0cc2 0x14fc27d8516886f 0x8416585628917)) (q (w 0x6dc11b840e8597 0x24419f42378042 0x8dc28e8299073e 0x24619e80210596) (w 0xf8c3cb874309d5 0x125c260806700ee 0xcec10d840f06de 0x14840b982990686))) (q (q (w 0xaa4048824509f6 0x24601081b701d2 0x148427d835f0ac5 0x86c06e80208437) (w 0x198401080e90122 0x1032048c4370042 0x80c053831701fa 0xcec3bc83d10426)) (q (w 0x123c25c8217042a 0x155206ec2a90cb2 0x3a428d84fb00aa 0x3f621b80910ab2) (w 0x1c405283190d45 0x2442ac80fd0407 0x2462a484370042 0x9ba07ec2d10ae9)))) (q (q (q (w 0xb431a421782aa 0x3dc38580bf00be 0x854154851705d2 0x3de3bc809b0472) (w 0x3f210dc21507d1 0x3dc290821b06de 0xaa411c87790136 0x3a41e640f78676)) (q (w 0x3a401080f70b5e 0x37401040f78122 0x13ec29f40dd81ee 0x3a406e848a81ef) (w 0x82c094821681bb 0x107207ec0f30392 0x123c23d84890c12 0x1c41548215056e))) (q (q (w 0xcec35886f28393 0x72403882a9042a 0x72601080dd01d2 0x6fc249841f04e9) (w 0x158c07e852f0c92 0x150a07ec16b0552 0x24407480fd0922 0x72401080dd067a)) (q (w 0x840ad856681fb 0x72607e81c901ba 0x724248815b0ae9 0x8406e80e901fa) (w 0x56e0b583b881fb 0x12242d0809101d2 0x180c27a85c70952 0x37403880fd056a))))) (q (q (q (q (w 0x3f421a80210552 0x148a06ec02101ba 0x150a07ec5730556 0x13ec2b241c98856) (w 0x86e02a848a842f 0x72210bc2170a45 0x2e20e4c0e90436 0x1c442ba843b0136)) (q (w 0x8404881c90a2e 0x86e2d783cc8173 0x1d9205cc0e90172 0x13f439a85c703d2) (w 0x1dc08c875f0152 0xc6402a85470746 0x7c401082a9079e 0x2e40e480dd0122))) (q (q (w 0x7843b382088173 0xe0c0cc81a9037e 0x3a40b980a50f12 0x8405c80710122) (w 0x78406a820881bb 0x16840ad84348233 0x13d42e384a90912 0xaa403882b50c06)) (q (w 0x3a401080b901ba 0xdf2048c5490122 0x2c12440b9847e 0x6cc23d80ff01bb) (w 0x175415b83ed091e 0x5740fc40e982e6 0x102422940ff81ce 0x874152415b8332)))) (q (q (q (w 0x72623085868367 0xa5407385c101fd 0x39403882b881ff 0xaa40f3815a83d3) (w 0x8fc21c415b82e6 0x4cc09341f98222 0xfec2a141278342 0x56a13ac091046f)) (q (w 0xc6413a4299814a 0x2441fc8546854b 0xae6205851c856f 0xa540ae83ad0541) (w 0x116438e853c8597 0x2441fe8587093e 0x102a168c021054a 0xc5e15b82750552))) (q (q (w 0xaa42fd840909f9 0xc5c29f433f83ce 0xadc07f80eb0e56 0xf1c168809b054a) (w 0x145c0f3802104ea 0x7a404883fd0a7a 0x3fe0108275054a 0x24407f83fd0a79)) (q (w 0x2ec174854281ff 0x145c03a805f0c0e 0xc6407c80bb8136 0x1c7207cc02100e2) (w 0x8ec054849f08b2 0x19c15480f90422 0x3e6010831b063a 0xce20f4c1690acd)))))) (q (q (q (q (q (w 0x13ec30385630ede 0xc6407c85af0a2e 0x1c407f80910622 0x72207cc02100ea) (w 0x1c40b981e70176 0x5fa05dc0f90042 0xf0c05d40f9871e 0x2ec07f80f68177)) (q (w 0x2ee01080710a2e 0x924123828d0065 0x104c23b842304ba 0x3a40d98409080e) (w 0x16bc0f440338422 0x29c167803281d3 0xc7418d815b0152 0x5fe05d80210552))) (q (q (w 0x11f41fb83590c8d 0x18fc1ea84590a06 0x1934019849f092e 0x2a40538239044a) (w 0x79c074817f0392 0xaa405584fb02e6 0x2ec07f80910042 0x2ec01082990a2e)) (q (w 0x191c0e2864c8067 0x1e1c229849709fa 0xcc0f383190176 0x5fc07c40338042) (w 0x8414c80330552 0x29410d40918176 0x8405d80ff02b6 0xc6419f40918122)))) (q (q (q (w 0xce05d80330122 0x102c29e822f0a8d 0x18cc24b87770a8a 0x14a415480ff0472) (w 0x24611c80210d0a 0x122a05dc03b0995 0x150a048c0ff0122 0x1a5c2ac40e98e22)) (q (w 0x3fc048851701d2 0x150c172853e8123 0x4642fc415b879a 0xe0c3c480c70352) (w 0x1c407f815b0472 0x32c2aa41198042 0x1c408c85590922 0x8407f80910406))) (q (q (w 0x46605481f88123 0xff404883670915 0x3dc1b485468367 0x145c1758545003a) (w 0xff404882b1079a 0x1c1c340f78366 0x14ec003c3fd03a6 0x2ac158831f0406)) (q (w 0x56a0d9c0f7067a 0x1a0adc3fd06ce 0x17dc1c385e9065e 0x6cc0ad400783a6) (w 0x74c2f6415b8122 0x82406a80c68367 0x66c0d481e106ae 0x1e241bf81810bf2))))) (q (q (q (q (w 0xff403880a502e6 0x153a048c09101ee 0x1e1fe83cd000e 0xac400381b30a75) (w 0x3dc0ad80910156 0x2461758168800f 0x1b02003c0070a79 0x168421040c7846a)) (q (w 0x52c1da40f78c12 0x364299414b82a6 0x6ce1fc86aa82b7 0x7ca0e2c6a70de9) (w 0x2bc0cf41c986ca 0x7a61b482ee833f 0xcca07cc36901f1 0xd940e241f383d6))) (q (q (w 0x7e60ee8642838b 0x8260ee80950311 0xbea108c3fb0ea1 0x774364421b86ce) (w 0x8be2e4852e844b 0x8d427f84990cf9 0x1c14c853a8477 0x18ec1ab86328493)) (q (w 0xcc3c38453092e 0x9d600381e70552 0x9d42d782370799 0x3ac39542378492) (w 0xb4c38182a10136 0x13fc2818499095a 0xc642a884a307ea 0x152c27185e702d2)))) (q (q (q (w 0x79c12482370a32 0x3ae00382a907b2 0x98a11bc3650041 0x2641198009027a) (w 0x2660ee81f90b06 0xac404c87850a65 0x1db4057814f0552 0x2661fc80a5000e)) (q (w 0x26604c81070f1d 0x8409ec3650ae5 0x1c3b6857502f6 0x104040414f814a) (w 0x2640a782bb0076 0x294003876d015e 0x18343c2852e8103 0x2943b680810ac6))) (q (q (w 0x512040c0070552 0x24615880910b92 0x149411285c90a6d 0xec06b40918122) (w 0x24404cc2bb0f26 0x148a048c007063e 0x17ea06bc17b046e 0x1c6408286c10476)) (q (w 0xac406b82eb008e 0xc7c04880990632 0x1474112822e8123 0x4f2048c0070122) (w 0x14842ba80210f26 0x5a41e683fb0ac6 0x79c04080910b5e 0x20600380eb02f6))))))) (q (q (q (q (q (q (w 0x24600383670065 0xac400e841901f9 0x191c1aa83f48133 0x127c31f84590a06) (w 0x15442ba83190cfa 0x79c12282390132 0xda41248091000e 0x26600380330102)) (q (w 0x6cc0d4837f0301 0x1464291852502e6 0x1a5c019836706d2 0x204124809907f6) (w 0x2442a24033800e 0x2661588245039a 0x1482019c0810066 0x1452040c51d015e))) (q (q (w 0x1db206bc0df01ca 0x1be035806f0236 0x3ae15482390b95 0x79c1cc86bb032d) (w 0x46e0d5812e81fb 0x181a097c7750065 0x1a3c00380750eda 0x17c02380bd0136)) (q (w 0x4f609782eb0066 0xc640f383e705a5 0x26c09e854d0aa2 0xbac02383f9017a) (w 0xcc02f82a909f6 0x127a09ec007025e 0xc6431980fd0236 0x4640f3857301fb)))) (q (q (q (w 0x3f42ba411b82e6 0x3f60b9811903ce 0x3f4370836902fd 0x1044048811b003a) (w 0xaa415882390232 0xcc03b80670156 0x14fc00381e702e6 0x2dc29d813d025e)) (q (w 0x19410b4067825e 0x77408384ab00de 0x5ec1fc81890316 0x19c003803300be) (w 0x149412a857480cb 0x15cc12a85228123 0x2dc1b28062816f 0x5ec03280910942))) (q (q (w 0x19c003803300be 0x12ac03782b880c7 0x62404881dd06d6 0x17c15481cd016e) (w 0x1c0b4817b0066 0xac4031824505da 0x1cb4360406380ce 0x2f438c81050696)) (q (w 0x19617580470f26 0x129c33c85a10c1d 0x894297870301be 0x79c18c80070552) (w 0xac403285630042 0x19c019805f02f6 0x3aa032c063000e 0xd9c010406f81be))))) (q (q (q (q (w 0xc6403785350123 0x1bc048857280df 0x9140e6817b044a 0x1c03180650562) (w 0x1a5c040400780ce 0x124418f803302f2 0x1e00383fb00ce 0x1e003809900cd)) (q (w 0x159a019c3190829 0x12c41924063808e 0x19e2c480b080cb 0x1d12037c1e303ed) (w 0x10bc032408184fa 0x14ac0a0810a80cb 0x5340964091823a 0x2de0a0811c8133))) (q (q (w 0x4b2075c0070a81 0x1df429640fd827e 0x46e052873e8233 0x1c7438084550c21) (w 0xb4a097c31903ce 0x109403d413d855a 0xbdc162407b880e 0x2c422486fa8283)) (q (w 0x53602f85fc828b 0x1c1a0a7c1d30a75 0xaf41a641798612 0x512045c3810116) (w 0xb841824145814a 0x65e15681da82ff 0x6ae16d829b0669 0x6ce16d829f0669)))) (q (q (q (w 0xf320e6c5c50bf1 0xf241c941db85c6 0x7de06f852883c7 0x3e60f483c101f1) (w 0x7a611382e10589 0x16a20fcc2e10e11 0x82a112c391047a 0x3c03d422f81aa)) (q (w 0x1ee047853a801f 0x96a002c0050a75 0x8ce11382e1008e 0x92c123800d0441) (w 0x88605286fe801b 0x8ee1e282cd06b9 0x98a0a5c14b0c29 0x50412b828102fe))) (q (q (w 0x89c17080470466 0xbe017860a8283 0x28e051823f05ad 0xd8a04fc2af013d) (w 0x5fe304869b032a 0x96a083c1070a75 0x3e42ae42478e6e 0x662124c3190aaa)) (q (w 0x92e1e4823b0992 0x29431387010da5 0x7ac1f942758632 0x3cc37e427d87ae) (w 0xa06073832681e7 0xa360f6810f0765 0x16a14cc1510d51 0xbd435a82f1034e)))))) (q (q (q (q (q (w 0xbd419c83eb0a82 0x8442a0405b800e 0x85610a84e6834f 0x186a0d3c007034d) (w 0x6b4100429f86d2 0x42411642a18372 0x8b618c80f88213 0x14ea0e6c1730399)) (q (w 0x12bc32542a58ce2 0x8c63868230856f 0x57a15cc40109f5 0x7ac277415f888a) (w 0xaf620184908577 0xb1200cc0430031 0xefc01b42cd85be 0x23416440378782))) (q (q (w 0xde01b83da811b 0x8c617182310d5d 0x16602c805d01a5 0x23202ec2db066d) (w 0xabc0cb408d8452 0x176180805c81a7 0x17320cbc085058d 0x8a60b980d900d2)) (q (w 0xf32157c301058d 0x98418742cf8662 0xc6435c425f84be 0xb4636d86c284c3) (w 0x88e11182270c55 0x85627883e10429 0xabe1748089055d 0x10c216dc1c909c1)))) (q (q (q (w 0x55409642e983ce 0x6941de83bb0286 0x5560b3810a8287 0xdbc0b3c36509cd) (w 0x13dc14384ea85df 0xde10a8036850f 0x29410ac3730b09 0x55409042f18632)) (q (w 0x19cc23f41558246 0xbd618c83970afe 0x2660d281390131 0xbd209cc0df0b25) (w 0xb5c10c82ad08ba 0x130c10983490afe 0x13f427f84b50932 0x1d7411c833b0632))) (q (q (w 0x86406e42f786ce 0x84c00f82ad05ea 0x11b42bf821b05ae 0xc6411c82f706ce) (w 0x11e424c84fd096a 0x7e19d84ff0986 0xaa42c381930901 0x126418c83cf0b56)) (q (w 0x1e206ec33b09fe 0x14c0be821d019a 0xad424082b307be 0xaa41928587047e) (w 0x16442e385ab06c2 0x13fc261849909fa 0x14e19d8503095a 0x14c2d582a90681))))) (q (q (q (q (w 0x171c18c83cf01ba 0x7e00f84fd0b22 0x147a021c0430d19 0x1d41384053800e) (w 0x1afc2f840758896 0x3360d0813680f3 0xaa405286410339 0x4de17e81b281bb)) (q (w 0x50a0bec2df0e45 0x6fc03a40998132 0x50e1cb834480eb 0x88a047c08f0461) (w 0x1ac33d419385be 0x11c17382588367 0x86e00385488433 0x4aa0acc1b902b1))) (q (q (w 0x126416941298252 0x1a7436184ff015a 0xb1a056c319071e 0x1b3c37c412b8106) (w 0xd8a0dcc35706aa 0x3420a3c1470292 0x4d2068c1e70496 0xdc40e783ab01f6)) (q (w 0x3840ae8636826b 0x24e18080928293 0x175a0e7c2f30dd9 0x3ec237421d86b6) (w 0xdbc0c4818b0352 0x87e344821e8447 0xa2203cc26500f1 0x120a118c36f0d7e)))) (q (q (q (w 0x1a040cc424b8632 0x1da2132c4510b1a 0x37422c83530a0a 0x29415481b9033a) (w 0xf0431741b983ce 0x3341ef42718952 0xa2602e82b6819b 0x99e190826707b5)) (q (w 0x47409280250229 0xad6336853a855b 0xf5c0bb81eb0345 0x63e160818e82ef) (w 0x9fc2f886870aa5 0x14fa0d1c58507e2 0x189213fc5470572 0x54407e42b786b6))) (q (q (w 0x26412786150c0a 0xf34105820d034a 0x14fc2a3840102d6 0x2940d9856a8133) (w 0x3540df826101aa 0x1504101876681fb 0xe741da40fd81fa 0xaf407e4151877a)) (q (w 0x181207ec40103f6 0xe001803b0216 0x614226842d0441 0x1c298410b80d2) (w 0x181407d810b030b 0x6a40eb83bb049e 0xc08a848d02a6 0x5ec06a8091070a)))))))) (q (q (q (q (q (q (q (w 0x10040fd83cd02d6 0x544127814a8007 0xa048c16b077a 0x3f42a480910702) (w 0x100429f83cd0132 0x982001c27f0a2e 0x1524048c30b0c72 0x79428f80530b5e)) (q (w 0x3f6200851d03f6 0x3540c4805f0cf5 0x7440d985328217 0x3f404880a50216) (w 0x15042a4804901aa 0x18f2048c40103f6 0x42e18c86d10782 0x81c052856b03c2))) (q (q (w 0x2440e9816b000e 0x3f420081fb0092 0xc29f80d50a76 0xe2a3827f0132) (w 0xe2a048c1750d65 0x193c16b409984ee 0x1c330854881fb 0x4f6189813c8297)) (q (w 0x54627585a10e95 0x151a0a9c5bb0e99 0x35435e41758556 0x1db4008859e834b) (w 0xb5427e81b70b8e 0xc52008c2a90e26 0x62429d41b382a2 0x93e175805283a7)))) (q (q (q (w 0x199a067c0cf0749 0x4ec025406b80d6 0x155a025c051009e 0x1d1c0cc404f800e) (w 0x1460f383c90782 0x155209dc1b50451 0x16fc37d41998006 0x8a603481bf07ba)) (q (w 0x9de0de877f07b9 0xae63af85a3089d 0x1b52160c6550a75 0xb04296875f037e) (w 0x15241e782bd0a76 0x13f42c883148583 0x1cb2169c55b0ebe 0x16c410c872b0696))) (q (q (w 0x67c1728047007e 0xb5618a8522807f 0xec28781970011 0x8d412c8017008a) (w 0x294028858705b2 0x11ac1c782d50292 0x126427e85910a0a 0xfc1e785db09fe)) (q (w 0xcac194832d05a6 0xc4416083cd033e 0x152429f82e5057a 0x13f42c886e2807f) (w 0xfc2ae85370bba 0x1524188853f057a 0x14ec077853e807f 0xf4c13d807880a3))))) (q (q (q (q (w 0x138414686eb02ce 0x130c25a838f06de 0x1a2c28084d709fe 0x1d7c27e8591079e) (w 0x3be15e853c80f3 0x185a03cc36500f1 0xdbc17486f504e6 0x1d7c27e84b503ce)) (q (w 0x9ce24185228293 0x67c13983110291 0x1954188853b00a2 0x151c01f854901de) (w 0x1c2b0403f8a7e 0xfec248803f0422 0xfe29f8049007e 0x95c142820f09a5))) (q (q (w 0x4d210cc0470432 0x52411d831b03e6 0xa342ef810d0676 0x12d40e48365044a) (w 0x1da428084d709fa 0x19920a4c3cf071e 0x195429d85b10662 0x5241728523042e)) (q (w 0x14fc1ec81930a7e 0x6ac1314193873e 0xfec17f805b026e 0xfc0c9805b8a92) (w 0x14a09bc53f05ca 0x148a029c3fb0d2e 0x195429d819f0292 0x14fc09b80530a92)))) (q (q (q (w 0xb6c11a82188327 0xe3c19d836f06ca 0x6ac3b085348357 0x14427e819f0b22) (w 0xe3c32a87690a76 0x15241e7853f05ca 0x14609b80530326 0x14602880ef0a7d)) (q (w 0x1440ba84d90a49 0xb12028c53f05ca 0x2140c5405385e6 0x5d630c86fa826f) (w 0x64e2a4866100a1 0xce405281a90349 0x4ec0c283030ea6 0x64c1fd81e702e6))) (q (q (w 0x14429f82e5007e 0x8a41b7855a8277 0x14fc09d80ee8327 0x156c11b855c8277) (w 0xf3c0dc8020834b 0x13640578549034a 0xaf409d853b033e 0x1504028853f05ca)) (q (w 0x13dc22c871e8043 0x98c14d8289015f 0x4ee29d82fd05e6 0x7341bb83750e5d) (w 0x6fc03482290636 0x4ec2ae852d0582 0xf6401f80510a76 0xc0429f82bd079e)))))) (q (q (q (q (q (w 0xbf4179826304f2 0x5c4091413b8042 0x4a409f804b022a 0xb240c48137049a) (w 0x4ec25285f50012 0xc041ec82e5057a 0xa0c29f82410536 0x8417e82f304c6)) (q (w 0x15740c9852c8097 0xb94167804a822b 0x2bc325404b8a7e 0xf3c08a80af836e) (w 0x36606c85b8826f 0x88c2ad413b8b6a 0x17cc0d4813b0aba 0xb0c00481370a76))) (q (q (w 0x5f400b80450076 0xa6c025825904a2 0xc0417e82f304c6 0x8402882e5057a) (w 0x79c2e640178a7e 0x17c0db80d902e6 0x14ec16386ed022a 0x11401d8009032e)) (q (w 0x91a020c3cf0082 0x362025c227039e 0x14d206cc0d50546 0x16d40dd85370292) (w 0x4d206cc2e501b2 0xf8426b810d0576 0x13c427982870b42 0xc6c146831509d6)))) (q (q (q (w 0xe3c19d8365063a 0x15742ad82d3014a 0xb94020804b01b2 0x14a020c2bd079e) (w 0xa1439b84d3041e 0xcec1b2811900ba 0x15742ad838f06de 0x14ec05780c905ca)) (q (w 0x2401d804b08be 0x5c02080930256 0x841728051057a 0xb9426c803f0a7e) (w 0xfc010805b0a7e 0xc8200bc53f05ca 0x3fc1d383a102a6 0xf3c18c815107b6))) (q (q (w 0x15042a18003079a 0x5c1e683fd0a92 0xff42a440178a7a 0x2b41d14021879a) (w 0x59a01fc3cf0552 0xa1425a825b041e 0xd943af86eb09fa 0xfba020c36f079e)) (q (w 0x1bd41d580fb02ae 0x13f428084b509ae 0x43426a404b86ca 0x11c1f7812102ae) (w 0x14e15482b280a3 0x1d7a02dc1d10a75 0xdd4006405d8c42 0x36c168400d86de))))) (q (q (q (q (w 0x672049c319014a 0x25429d40ad821e 0x21e043853a812b 0x2be3af85a30e71) (w 0x14ea06cc1010a75 0x62c29d40fb830e 0x4060e3853a81ff 0x14ea08ac18d0a75)) (q (w 0x21429d407d80fa 0x25e04b853a810b 0x14ea082c1050a75 0x77429d41198396) (w 0x4d62d8853a8257 0x14ea09bc1d90a75 0x1b1429d413b870e 0x54e2fa853a827f))) (q (q (w 0x14ea0abc7270a75 0x17dc29d41678d92 0x5f63cc853a82e3 0x14ea00dc01b0a75) (w 0x42429d41878412 0x23e047853a8213 0x5520c4c5f30a75 0x63c29d415582f6)) (q (w 0x62e22f853a82f7 0x3da0c6c1190229 0xf0409c40f78632 0x64e0a781d2831f) (w 0xde1b4836f006d 0x7e2095c12b02cd 0x94c13141678112 0x89c0e782fd0e6e)))) (q (q (q (w 0x1fc004803903d2 0x48a0cbc2e1011a 0xac15380bf009a 0x95c12f826d0052) (w 0x65c01c81410466 0xb84046807f0012 0xa6113816703d2 0x22026c6d904b5)) (q (w 0x2fe170808d00fe 0x13427d83b10245 0x95c015807f011a 0x89c01482e10072) (w 0x8743124029817e 0x163418c80a50cde 0x21407f402b8b42 0x1361cd83b68073))) (q (q (w 0x175a03fc0830e11 0x175a041c58d0b42 0x2162d0858d0632 0x20e18c838f0105) (w 0x1c9205fc2930501 0x4410d412383ce 0x19e05280668023 0x2941c780d101f1)) (q (w 0x50625b84e081a3 0xfc202ac0550435 0x1f407f416789f2 0x30400a800880fb) (w 0x142a040158046 0x9c2a140058e22 0xf3c0a883de8047 0x53c2a481a901d2))))))) (q (q (q (q (q (q (w 0xa64021402783a6 0x151c0b7820b03de 0x3d401381d30202 0x15240d482608087) (w 0x10c0118543029e 0x8e0e9805b0e22 0x8e0118027090d 0x1ec0f882eb002d)) (q (w 0x68a00bc2450046 0x80430485a1028e 0x6c4244831b06ea 0xda401b86670382) (w 0x178c2cf823901f2 0xf3c1d185330ac6 0x21c02f821b0552 0x1400b87110046))) (q (q (w 0x17c20c8542802f 0x8e438880050046 0x14a002c01704fe 0x171c2c88473043e) (w 0x8fc27e828f0e6a 0x8b42ce869d00ba 0x1dc18c83cf0552 0x9fa00bc0050746)) (q (w 0x86c074801700aa 0x15241fe81da802f 0x1502011c0170a82 0x16dc1024017802e) (w 0x45c18c85ff0352 0x144020804b03aa 0x4341c780230156 0x11c171808d02aa)))) (q (q (q (w 0x9e00280170052 0x1d3427e859107b5 0x8c1e780270ae6 0x5c15e8029071e) (w 0x14d4076873a804f 0x1d3427e85910e72 0xaf4013836f0ae6 0x5c01180050052)) (q (w 0x8b429f4027871e 0x8a013c027006f 0xc7439740418d22 0x16842ff875f03fa) (w 0x6402c4043871e 0x131c04480150182 0x6a40df87730a66 0x40c02184eb07be))) (q (q (w 0xf34201834f069a 0xdd41bb80270082 0x5c171800506da 0x8a00ac023079e) (w 0xc6407440198c5a 0x5400c85a10ebe 0x79200ac023079e 0x542a3801705c6)) (q (w 0x35c0ad8520802b 0x141c0728510802f 0x38407385208033 0x9e0eb80f08047) (w 0x93a020c0050a2d 0x8c00c404385be 0x8e1cc828c8033 0x156c2aa80290aad))))) (q (q (q (q (w 0x3840ac806e8053 0xed405b826e8097 0x60a028c38d021a 0x2e03680b30016) (w 0xd3a029c10702ad 0xf3202cc125075e 0x364092405d880a 0x4740898025025a)) (q (w 0x6340b2803d00bf 0x41c03e808702fa 0x1be0d38548807b 0x47a03bc0eb0a91) (w 0x7dc29e407d820e 0x60409381828113 0x2de1c78166811b 0x14f2046c41f0119))) (q (q (w 0x6d409140c1802a 0x8f418e814081af 0x11542ec40d9879e 0x80439783950bf2) (w 0x3860de81af063a 0x2c1ac80910141 0x5cc0cd827d04ee 0x2462e78591079e)) (q (w 0x104422b863f0145 0x111c13b84410142 0x1b4030802b09d6 0x7b418c83cf02e6) (w 0xbc2015c2f103d6 0x78c0c0406183c2 0x10a421383070b1a 0x19405a406d8166)))) (q (q (q (w 0xc8413884648143 0x11a405f40a38522 0x1d5c39240b381ce 0x63c2e540b58632) (w 0x8b429740bf81be 0xdc2a340e78a6e 0x1a40ba40e98a86 0x882075c3cf037e)) (q (w 0x20c213406580ca 0x6542fd40b18162 0x19fc2d0808301ee 0xff428d802906ca) (w 0x86c12285ab079a 0x79c0ef80d68053 0x172014c029071e 0xc640148527002a))) (q (q (w 0x19410d82450b56 0xa62a380e90632 0x157a02ec3fd0111 0xf32032c527002a) (w 0x37c2d5806500ba 0x3a4122802901b6 0x542ad40298436 0xc64057405d8a46)) (q (w 0x147c00a855680cb 0xa40328546815f 0x1bc014c5430a52 0x35e16e870e80cb) (w 0x147a032c0eb00c9 0x540b980d70896 0x196014806500de 0xe3c2d0817f0bfd)))))) (q (q (q (q (q (w 0x196032853c81d3 0x3ae2ae80150a49 0x194014865500dd 0x5e2014c5290a8e) (w 0x19611685490b4e 0x75c18483fd07d5 0x1562032c0650ad2 0xa403280ed8492)) (q (w 0x14f416f802080cb 0x151c10d854100ca 0xde01b85428043 0x394052814d0161) (w 0xb32032c54305be 0x1942a440b1844e 0x860148021006e 0x8b42d587170a2d))) (q (q (w 0x842a180290436 0x1bc2a380770a92 0x2c09e80b88043 0x27c0b980a50c4a) (w 0x198c238400b8632 0xf3c14f83a9001a 0xc6c1b48239071e 0x11d427580f9063a)) (q (w 0x3841ef400d89a2 0x3a4275800d0516 0xc6c1b48239079e 0x99c005400d81f2) (w 0x107c2c88499095a 0x13f427f8503085e 0xf3c18c874d0a0a 0x2e0108543071e)))) (q (q (q (w 0x95c121824105f1 0x89c03f80bb0162 0x2c2a3403785be 0x19606085168017) (w 0x155203fc3190a85 0x8b404fc51d002a 0x14fc0db80a28163 0x2c2a180210162)) (q (w 0x1e402e40a380fe 0x8405180370016 0x151203cc07f0052 0x1fc0db80370572) (w 0x8401480a300f2 0x342aa40378a8e 0xb74158802101e6 0x3601480370602))) (q (q (w 0xb7407c870f0aa9 0x360068311006e 0x35c00682af0a35 0x8432a8029006e) (w 0xaf432a853c801b 0x151c0108037001a 0xa603880ca801b 0x150201bc00b00c9)) (q (w 0x2c28b400d801a 0x1e620284fa8017 0x840f883d90016 0x2e2a380a3006e) (w 0x14fc03280290019 0x34077800a801b 0x2e2a380210caa 0x47a006c0a500d9))))) (q (q (q (w 0x127c086841f0eb6 0x150c18c86250ca6 0xb4018850b02da 0x3611c800b001a) (w 0xc407183190b15 0x282010c5090a66 0x143418c803101c6 0x5e42a440298ab2)) (q (w 0x29403480210052 0x9c29e40218472 0x840b685490a52 0x34010c0690016) (w 0xfe4200855e801b 0xa617681e4804f 0x2942c7402d8aae 0x81c06a802103c2))) (q (q (w 0x340d4816b041a 0x232006c00b004e 0x43c24f859b01b6 0x8432982d700ce) (w 0xc6411c8173014a 0x2c013800d0ab2 0x2c0558245005a 0x21415b80c2801b)) (q (w 0x155a010c3190b1a 0xb6001855503f6 0x2c013839f001a 0x784117400d80de) (w 0x1d9a013c1cd028a 0x6fc106820700c2 0x318352 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(1,12952928328),(2,12953264180),(3,2072661),(5,1966133),(6,558492537577709593),(7,25388807397082652290990086),(8,53332018733084),(10,1581209),(11,1008892088639037473),(12,1008889889078911009),(13,1031440876323504180),(14,1139543212245549256),(15,14131183310306911461400),(16,227055660900374),(17,67077189443631),(19,77378373691215242391134228),(20,8892339566406190768280),(21,563003283292233749),(22,1152983082895736896),(23,99135754586070623149301765),(24,77378373691250977056137241),(25,1932097572160348181),(28,117108995416116),(30,1085493414815014964),(31,563012082338537497),(32,12952436760),(33,139102785183768),(36,16175079625),(37,122113314260270412334309393),(38,8892393607403165581487),(39,139102449565760),(40,77380550699842283129135143),(41,125908376821812),(42,6510256201),(43,1270064574820999191),(44,1157557610754637960),(45,106115556941876),(46,125351036977176),(47,837766298721116212),(49,1080948032403275848),(50,524312),(53,37783433354946641343520793),(55,1843324),(57,76171182104311847399694500),(58,68725181423645),(59,1736828),(60,9298240000218975699097),(61,117108257234996),(62,1031421082832273460),(64,33551012250551835888664620),(65,227056735232022),(67,86321931657268),(68,105563586043937),(69,1139543212245590229),(71,8412674674293616967732),(72,567654464949233719615477110066278257860630),(73,60479649325081),(74,117108525670452),(75,117107988668468),(76,1135037413527888044),(78,9298240002967754743972),(79,109955995140120),(86,170428463439894),(87,116553870213144),(89,29319919442339125969518609),(90,3578997148810740203549),(91,4501514520123631337534),(95,4612122919272987500573),(98,563003286044000288),(99,68916741666347336533573703),(102,7707625171273715282887953038557212),(103,279808000149081970839575068694),(104,508963937396989977),(105,373841655125557252),(108,68727060865103),(110,382844455394525209),(115,1080973872201474076),(117,131948912050200),(118,1080987069294575680),(125,12617809972),(126,436900845599326230),(127,11007066164),(128,106115557187636),(130,11074052148),(131,15369281588),(132,125908376657972),(133,53330474958870),(138,103365100077108),(140,103916399468596),(141,1720563080653971481),(148,1135012671898640540),(149,139098758258740),(151,53330676457494),(154,990910679572750388),(155,103915527053364),(156,4612235510914549817373),(157,9445872508401712857140),(159,117109666586676),(160,549501283724935238),(161,57181181960214),(164,68727060865089),(165,46733606690841),(167,139101174472756),(169,117107988676660),(175,15089724909611687182352),(180,16980517080),(184,139102986444852),(187,229252201406490),(189,8449586183988720205876),(194,139102449270812),(195,139102516387892),(196,117110606028852),(197,990910679572783156),(201,139101174136884),(204,109958679560256),(217,68727060865121),(225,19345063877848428137775132),(226,4169459615997775708196),(228,1616860993286873153),(233,12617678900),(234,563012082606768166),(237,17181614233),(242,16175005889),(249,60479716868155),(251,85768417058849),(253,17181614281),(256,427883749934743596),(257,53332018634777),(264,16980386005),(265,107599010100150317097787465),(266,68725785477142),(269,1015893),(278,7584096329),(280,123324453689200277686329425),(285,1612349146718265427),(293,68725986828313),(298,53332018733081),(302,224306412503116),(303,1135030266232430748),(304,68725986787360),(306,227053849264150),(307,114860939934234693262360653),(308,1157541660789178452),(309,1080983215097413656),(314,6510092313),(336,4612113902177792532526),(338,11611045940),(341,16175079577),(342,11812585636),(346,106115557081140),(348,563012082607046716),(350,15101141185),(357,34156213156237184156049425),(365,563012082606850113),(372,508962289538834470),(375,1603350194404761668),(376,68725986803737),(380,121510330744989),(390,196820165501001),(401,1585381974309847072),(445,14020088513049668362285),(452,1135039063399170237),(485,1927607717301207090),(523,1585320401456832537),(525,227055459967038),(533,16175079448),(537,3350811),(542,1585320401457127453),(543,222657145061452),(551,1711436585461653564),(552,3383607),(556,3547447),(557,8187715631),(563,53330676416537),(573,3481929),(574,1878068121400131634),(576,1896082519909613618),(577,68725785501721),(588,3449175),(598,3514721),(602,3416421),(609,3449191),(623,20804255763),(624,196820165500998),(637,17181515929),(706,210015110283326),(707,188022797279254),(712,3416445),(715,37783433323428041827393568),(720,3383679),(723,141295566454848),(725,119302649348120),(726,972888033719287889),(730,68723839303712),(734,4058720597062372016160),(737,454915244310183958),(744,235303877951548),(748,210015110414398),(750,210015110283329),(759,8855126288044705611828),(765,210014304976958),(772,3383655),(779,563012082606784560),(783,1855518784765788192),(785,125908377215140),(786,188022998482969),(788,1245207),(792,169328817643556),(799,3514711),(807,188572754493472),(808,423383448305319958),(813,22951977033),(820,37783433336941040001228877),(821,17248952384),(826,864776896871931929),(827,499949041762123820),(831,226505905651744),(833,1855536379099062297),(842,4612194984565888761904),(849,51682750939156),(854,131955623321684),(859,8412688192242478907524),(864,68916741666347340694356100),(865,549499634189058080),(870,563012082606784572),(875,25703718972),(878,4612122919272316141590),(881,208915598417949),(884,4058752124459726454806),(885,4501514520123631452240),(891,53332421115926),(898,972888030699503764),(903,15101264065),(909,972891882211819673),(911,170428664815641),(918,13826056343),(919,405366852517617708),(928,188029843783702),(932,8449347458019869278293),(936,17181712597),(940,60479649619993),(942,563010433540956233),(945,1531279404348096589),(948,210014909087809),(952,208915598770227),(956,55531042054166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2693023,get4 s2693023 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2693023 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xc4013802b0a85 0x242015c00b02d6 0x109c22384590a06 0x8424f84970c7e) (w 0x8e422d80a50c4a 0xf3c01585590632 0x34005839f005a 0x1502006c00b0cd6)) (q (w 0x14f400581e505ba 0xc4013400d801a 0x2c0b580710436 0x1562013c00d0a7a) (w 0x9c1ff84010406 0x150a006c00b001a 0x18fc22c85050236 0x9e006871f08ae))) (q (q (w 0xae01387510a81 0x36015814b0019 0x2c00683ff004d 0x9e04583cc801b) (w 0x5cc0c0800f0c61 0x106c05380a9088e 0x2fc0db81e7025e 0x3e00682390632)) (q (w 0x4ba015c00d00c9 0x1522016c1db0c52 0x2c01683f9001e 0x145a007c5410056) (w 0x6dc36b402d801a 0x5a400540318bba 0xc401540378a92 0x342d58319006e)))) (q (q (q (w 0x10ac005400f801e 0x36007800d0a86 0x3410d80750021 0xb415585430056) (w 0x86c2b0400b8016 0x3e0058052801b 0x494012815301fd 0x2c083816b023a)) (q (w 0x44c01a807c804b 0x9a015c00b02ca 0x188c28e402787f2 0x150c0138525045a) (w 0x3c00581070422 0x41c311402d8a92 0xe3c04940318016 0xd62b385630a5e))) (q (q (w 0x36c11c864f0c49 0xf3201bc0e70632 0x15642d3814f02f6 0xdc2ba836901a2) (w 0x9c0c38031006a 0x1524108802d020e 0x9d42b140278016 0xd60058040805b)) (q (w 0x187a01cc00b0071 0xebc156404184ca 0x25411581290712 0xf3407f8351069e) (w 0x9c1ec810701f6 0xe241a740538016 0x9c1ec83510456 0x7fc080805e804f))))) (q (q (q (q (w 0x18600583cd01f6 0x40415a816300bd 0x141c015813680cf 0x2d4059826b0a2a) (w 0xac40f3822d0632 0x6a408480390012 0xc428e810702f6 0x2c16e8543001e)) (q (w 0x9a034c1f100a6 0x5c00c81370056 0x41c01c8009001e 0x10200cc00b0212) (w 0x2940f3802d0472 0x4640b2805e8057 0xaa016c00b026e 0x6403481a90062))) (q (q (w 0x14c083817b05ba 0x146a00cc00b03e2 0xae00c800f004a 0x3c018822d0a39) (w 0x3e00c802b01d6 0xb401086830a59 0x14c004817b0632 0x41c01280390212)) (q (w 0x2c00780a50032 0x240308052801f 0x2c08481070072 0x94013817a804b) (w 0x3e005800f020e 0xb7400480670ab1 0x9401c817b0212 0x64007800b020e)))) (q (q (q (w 0x6606d80fc801f 0x79c00880df0189 0x1502008c21b0632 0x16c07d4025801e) (w 0x452013c00b020e 0x9a2015c00b0e92 0x3c02183cd000e 0x86c2b7402d8a92)) (q (w 0x1524007802d003a 0x41c0238058805b 0x15bc018c4fb0016 0x146a01cc00f0a3e) (w 0x192018c0310022 0xc01840418022 0x1492018c039048a 0x914001803100f2))) (q (q (w 0xc601683d9063e 0xc6401e80bf0a61 0x3c05785610472 0x4404f40398016) (w 0xc401c803d80aa 0xb62a38517005a 0xc00782750aad 0xc6016821b048a)) (q (w 0xc4007801d0a91 0x3c1258556803b 0x6a401985d08063 0xc64052802b0d46) (w 0xce0058107079e 0x7b427580cd0ee1 0xc6417880210ca2 0x8600580a5079e)))))) (q (q (q (q (q (w 0x91400180330061 0xae0d4802a8063 0xc600e80310059 0x41c1e7802b0b69) (w 0xae005802501ca 0xc7c05580290a79 0xc400e802b001e 0x9200ec547005a)) (q (w 0x1e428b40298436 0x740f8839f063e 0x6a014c02907b2 0x2c00dc00f020e) (w 0x1e2014c0290057 0x2c002800f009e 0xa418f839f0036 0x1628b800b003a))) (q (q (w 0x6e00282550049 0x1ab401380930a61 0x3c2ab839f001e 0x9401f821a804b) (w 0x16002801d0036 0x74a00dc00b01fd 0x2c08a401d8016 0x9e0058094804b)) (q (w 0x53a014c00b012d 0x2c09a402d8016 0xce00585ee8063 0x4ea01cc00b0549) (w 0x2c09f40438016 0x14e00580fa809f 0x5c202cc00b0385 0x2c0c3405f8016)))) (q (q (q (w 0x19e005808e80c3 0x54a034c00b0311 0x2c0c5406d8016 0x1d6005808680e3) (w 0x16a03cc00b00f5 0x2c095405b8016 0x1f6005810680f7 0x41203fc00b0325)) (q (w 0xec12c400b8016 0x21604e80528077 0xaa002c0050a85 0x21e2a380050092) (w 0x1ca02dc05b0039 0xf341a8805307f6 0x1f4007856105ca 0x1c03e8084801f))) (q (q (w 0xe7c002800f0a7e 0x9140154005810e 0x2c00d4005800a 0x2c01240078052) (w 0x26034806d0012 0x1512007c02700b5 0x79c0624025800a 0x142ad857b01ca)) (q (w 0x741f280308053 0x106c33f402b89f6 0x76c0f385ab002e 0xc641fc853d02d2) (w 0x18c05e405380c2 0x42c253809b0836 0x9ac0f380df064a 0x157429280330a6e))))) (q (q (q (q (w 0xc642a4806100a6 0x9d42af40338436 0xcc13a853c80a7 0x129c21e81848067) (w 0x16ac28f841b00f6 0x15bc0b4827503ce 0xc6401985490aae 0xa7402640338436)) (q (w 0x1adc0b282f90132 0x9c02780710072 0x1cb2013c005000e 0xc4382871b04be) (w 0x1b8c28a403180f2 0xc40fb83228073 0x1644256803900ce 0xc642ee84fd0a06))) (q (q (w 0x141ec8027000e 0xb8c00f8522800f 0x1418c85dd000e 0x9c0448260800f) (w 0xb8c03c801d0352 0x1e1ec80070a36 0x1c292840503b5 0x1cba003c03307b2)) (q (w 0x24c08581c1072e 0x14b437b859704c2 0x2941e783190cea 0x76002824b0ab6) (w 0xf2a00fc2df004d 0xbc2c2819101a6 0x12d423d85030426 0x44424b849b0c7e)))) (q (q (q (w 0x8e42e181430c4a 0x7400f855506ce 0x92c2ad855d0676 0xf6418c8007014a) (w 0x1e0028033079e 0x2c04d87410d81 0x11c03a801b0e0a 0x4428f401b800a)) (q (w 0x460088530803f 0x15a00dc2eb0035 0x9740d681770866 0xdec1cb867705ae) (w 0xd9c3ae82390cb6 0x6c01e85610ada 0x12b4133801f0022 0x13fc28185910932))) (q (q (w 0xc642ee813909fa 0x155a008c005079e 0x82008c0110082 0x125c23e82150322) (w 0x7415485870192 0x92c01485570676 0xf3c1ec8319014a 0xcc00380110037)) (q (w 0x6840e08080800f 0x165c06286c301fa 0xc6406d86f70dba 0xafc03f4011879e) (w 0x760f2854900be 0x742be8061006d 0x7601a8003048a 0x1522010c0510dd1))))))) (q (q (q (q (q (w 0x74176856f02d2 0xc02a8245002a 0x8e400c401d800e 0x170a00cc0050a6a) (w 0x8e419d83670042 0x5ac0078019000a 0x661ec83190802 0x15e4008800f0a6d)) (q (w 0xc00c8005014a 0x15ba008c035014a 0x7400882ed03ca 0xc122801500aa) (w 0x33c3ac4003800e 0xc6407280a508ce 0xaa003c1e70006 0x148c2b2801180f2))) (q (q (w 0x148c171822d000a 0x4429f4019800a 0x16f402285ac803b 0x7428e80170a0e) (w 0x13fc26184e1046a 0xe3c2fd85ab0596 0xac418c822d06ca 0x5e0f3800300c2)) (q (w 0x146c07682e30021 0xe7c2a48019002e 0x24c29640118006 0x1c0298061071e) (w 0xf32008c0030022 0x5e11682b10b56 0x5c12581fb01d9 0xe7c00883d9080a)))) (q (q (q (w 0x31c27040118006 0x13fc09084c30016 0x17ec2d58047021a 0x79c003801f05d2) (w 0x342b685570632 0x44001821b045a 0xf42b04007800a 0x3600f851a8017)) (q (w 0x3427d822d0015 0xf6420280110036 0x1e001839f000e 0x152401683fd0085) (w 0x1c0018005073e 0xa1401d80088017 0x16ac28e81a9046a 0xae41b281410dd6))) (q (q (w 0xc6402e836f045a 0x2600283cf0562 0x129c20b800f0a69 0x5400483190106) (w 0x57a006c00503e2 0x13ac14a82310262 0x8c04186eb0d2a 0xc64007c2b906ca)) (q (w 0x294006836f079e 0x2c0f880150012 0x172004c0070006 0x3600281f10366) (w 0x46002803f0ad9 0xf3c18c80a5001d 0x2c006801106de 0xc00381f10012))))) (q (q (q (q (w 0xde41ed40038a86 0x6741ad85d8800f 0x2622885a104ca 0x7d4221804b02c1) (w 0xdec3b182a1087e 0x2423184eb0912 0x79c05280250046 0xc6c18e82a9079e)) (q (w 0xd4c06e400b8906 0x1164056400d86aa 0x1da40f985050402 0x13ac1bd8007001a) (w 0x79c052833b0012 0x120c1548025079e 0x10ac00140078016 0x1e00385408013))) (q (q (w 0x664005c7790a81 0x12401280a5000e 0x241ff83cd05ba 0x1e2a3800300de) (w 0x2004c2110005 0xbbc1a384850026 0x116425a829709be 0x141427e815d0cd2)) (q (w 0x79c3b48617016e 0xdbc1e78003063e 0xc3419d838f01b2 0x1c16d823f0392) (w 0xd940048549004a 0x92000c025000e 0x403b80070292 0x2603780028003)))) (q (q (w 0x644304823b0901 0xae40ea84eb09e2 0xe3c1e7844f0d9a 0x3619d800706ca) (w 0xb7438780010a79 0x4cc0e2400f8006 0x7cc03580590262 0x34154838f0046)) (q (w 0x155c1b783650676 0x1400383cf0ab6 0x94005853e800b 0x19400282bd014a) (w 0x400780090006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h20 h28 h44 h46 h58 h59 h64 h79 h92 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u124 := (R (R (R Z3978 u15 15) u60 60) u79 79)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u27 := (R (R (R Z3965 u15 15) u79 79) u91 91)
  have u43 := (R (R (R Z3971 u15 15) u79 79) u107 107)
  have u51 := (R (R (R Z3974 u15 15) u79 79) u115 115)
  have u63 := (R (R (R Z3980 u15 15) u79 79) u127 127)
  have good : Claims4 f s2693023 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1648,(R u124 Z3308 124),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z491,(R u101 Z1985 101),Z3668,Z491⟩,⟨(R u84 Z920 84),Z2368,Z3884,(R u84 Z920 84)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2790,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1737 u33 33),Z3341,(R u1 Z103 1)⟩,⟨(R u27 Z520 27),Z2049,Z3735,(R u27 Z520 27)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3931,(R (R (R u84 Z1039 84) u92 92) u116 116)⟩,⟨(R u21 Z1449 21),Z2860,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R u84 Z183 84),Z1798,Z3524,(R u84 Z183 84)⟩,⟨(R Z617 u92 92),Z2158,Z3786,(R Z617 u92 92)⟩,⟨(R u85 Z1109 85),Z2553,(R (R Z3970 u15 15) u79 79),(R u85 Z1109 85)⟩,⟨Z1520,(R u57 Z2924 57),Z1520,Z1520⟩⟩,⟨⟨Z462,(R u101 Z1895 101),Z3613,Z462⟩,⟨Z794,Z2264,Z3840,Z794⟩,⟨(R Z1205 u20 20),(R (R u51 Z2618 51) u59 59),Z4103,(R Z1205 u20 20)⟩,⟨Z1553,(R (R Z3183 u46 46) u58 58),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R Z1655 u92 92),Z3318,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z498,Z2019,Z3707,Z498⟩,⟨Z929,Z2374,Z3896,Z929⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R Z2803 u117 117),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z129 65),Z1753,Z3433,(R u65 Z129 65)⟩,⟨(R u43 (R u27 Z532 27) 43),(R u57 (R u43 Z2067 43) 57),Z3759,(R u43 (R u27 Z532 27) 43)⟩,⟨(R u85 Z1060 85),Z2464,(R (R Z3940 u15 15) u79 79),(R u85 Z1060 85)⟩,⟨Z1500,(R Z2880 u64 64),Z1500,Z1500⟩⟩,⟨⟨(R Z296 u69 69),(R Z1842 u44 44),Z3564,(R Z296 u69 69)⟩,⟨Z671,(R (R Z2167 u105 105) u122 122),Z3792,Z671⟩,⟨(R u21 Z1144 21),(R Z2565 u58 58),(R (R Z3979 u15 15) u79 79),(R u21 Z1144 21)⟩,⟨Z1529,(R u57 Z2928 57),Z1529,Z1529⟩⟩,⟨⟨Z471,(R u37 Z1911 37),Z3618,Z471⟩,⟨(R Z798 u15 15),(R u124 Z2268 124),Z3868,(R Z798 u15 15)⟩,⟨(R u84 Z1221 84),(R u51 Z2653 51),Z4112,(R u84 Z1221 84)⟩,⟨(R u63 Z1562 63),(R (R Z3206 u122 122) u125 125),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1723,Z3325,(R u1 Z44 1)⟩,⟨Z502,Z2028,Z3713,Z502⟩,⟨(R u51 (R u27 Z956 27) 51),Z2382,Z3909,(R u51 (R u27 Z956 27) 51)⟩,⟨(R u27 Z1352 27),(R u51 Z2812 51),(R u27 Z1352 27),(R u27 Z1352 27)⟩⟩,⟨⟨Z159,(R Z1761 u97 97),Z3447,Z159⟩,⟨(R (R Z588 u28 28) u44 44),Z2117,Z3764,(R (R Z588 u28 28) u44 44)⟩,⟨(R u21 Z1078 21),Z2477,Z3950,(R u21 Z1078 21)⟩,⟨Z1510,Z2905,Z1510,Z1510⟩⟩,⟨⟨Z404,(R Z1865 u116 116),Z3572,Z404⟩,⟨Z710,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3826,Z710⟩,⟨(R u85 Z1166 85),(R (R (R Z2591 u113 113) u116 116) u122 122),Z4046,(R u85 Z1166 85)⟩,⟨Z1538,(R u57 Z3111 57),Z1538,Z1538⟩⟩,⟨⟨Z475,(R u101 Z1936 101),Z3635,Z475⟩,⟨Z817,(R (R Z2325 u105 105) u125 125),Z3876,Z817⟩,⟨Z1232,Z2765,Z4122,Z1232⟩,⟨Z1606,(R (R u63 (R Z3233 u59 59) 63) u64 64),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1728,Z3333,(R u65 Z68 65)⟩,⟨Z507,Z2034,Z3719,Z507⟩,⟨(R u84 Z1018 84),(R u63 (R u43 Z2388 43) 63),Z3923,(R u84 Z1018 84)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R u63 (R u51 Z2824 51) 63),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩,⟨⟨Z176,(R u51 (R u43 Z1773 43) 51),Z3488,Z176⟩,⟨(R Z612 u92 92),(R (R Z2142 u46 46) u58 58),Z3780,(R Z612 u92 92)⟩,⟨(R u85 Z1104 85),Z2484,Z3959,(R u85 Z1104 85)⟩,⟨Z1515,Z2909,Z1515,Z1515⟩⟩,⟨⟨(R u65 Z434 65),(R Z1869 u116 116),Z3579,(R u65 Z434 65)⟩,⟨Z789,(R (R u43 Z2196 43) u59 59),Z3830,Z789⟩,⟨Z1196,(R u51 Z2607 51),Z4070,Z1196⟩,⟨Z1543,Z3158,Z1543,Z1543⟩⟩,⟨⟨Z480,Z1958,Z3654,Z480⟩,⟨(R Z825 u79 79),Z2362,Z3880,(R Z825 u79 79)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2770,Z4144,(R u57 (R u27 Z1251 27) 57)⟩,⟨(R (R Z1631 u28 28) u64 64),(R u124 Z3301 124),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1652,(R u124 Z3309 124),(R u65 Z19 65)⟩,⟨Z492,(R u101 Z1997 101),Z3670,Z492⟩,⟨(R u84 Z922 84),Z2371,Z3885,(R u84 Z922 84)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2793,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z116 65),Z1749,Z3351,(R u65 Z116 65)⟩,⟨(R u43 Z521 43),Z2055,Z3737,(R u43 Z521 43)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R (R Z2457 u44 44) u46 46),Z3932,(R (R (R u84 Z1040 84) u92 92) u116 116)⟩,⟨Z1470,Z2862,Z1470,Z1470⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z1817 u97 97) u107 107) u115 115),Z3550,(R u84 Z184 84)⟩,⟨(R (R Z639 u5 5) u15 15),Z2161,Z3787,(R (R Z639 u5 5) u15 15)⟩,⟨(R u85 Z1111 85),Z2560,(R (R Z3972 u15 15) u79 79),(R u85 Z1111 85)⟩,⟨Z1521,(R u57 Z2925 57),Z1521,Z1521⟩⟩,⟨⟨Z463,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3614,Z463⟩,⟨Z795,(R u124 Z2265 124),Z3854,Z795⟩,⟨(R u84 Z1213 84),(R (R u51 Z2619 51) u59 59),Z4105,(R u84 Z1213 84)⟩,⟨(R u63 Z1557 63),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1657 u92 92),Z3319,(R u1 Z38 1)⟩,⟨Z499,Z2023,Z3708,Z499⟩,⟨(R Z934 u81 81),Z2375,(R (R Z3897 u15 15) u79 79),(R Z934 u81 81)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2804 u117 117),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z130 65),Z1755,Z3434,(R u65 Z130 65)⟩,⟨Z565,(R u57 Z2070 57),Z3761,Z565⟩,⟨(R u85 Z1066 85),Z2469,Z3944,(R u85 Z1066 85)⟩,⟨Z1501,(R Z2881 u64 64),Z1501,Z1501⟩⟩,⟨⟨(R Z298 u69 69),(R Z1843 u44 44),Z3566,(R Z298 u69 69)⟩,⟨Z677,(R Z2169 u122 122),Z3810,Z677⟩,⟨(R u85 Z1156 85),(R Z2567 u58 58),Z4038,(R u85 Z1156 85)⟩,⟨Z1532,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1532,Z1532⟩⟩,⟨⟨Z472,(R u101 Z1932 101),Z3619,Z472⟩,⟨Z814,(R u124 Z2269 124),Z3873,Z814⟩,⟨(R u84 Z1226 84),Z2659,Z4115,(R u84 Z1226 84)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R (R Z3207 u122 122) u125 125),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1724,Z3327,(R u1 Z45 1)⟩,⟨Z503,Z2029,Z3715,Z503⟩,⟨(R u84 Z968 84),(R u43 Z2383 43),Z3916,(R u84 Z968 84)⟩,⟨(R u27 Z1355 27),(R u63 Z2814 63),(R u27 Z1355 27),(R u27 Z1355 27)⟩⟩,⟨⟨(R Z162 u20 20),(R Z1763 u97 97),Z3449,(R Z162 u20 20)⟩,⟨(R (R Z589 u28 28) u44 44),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3775,(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1081 21),Z2481,Z3952,(R u21 Z1081 21)⟩,⟨Z1511,(R Z2906 u116 116),Z1511,Z1511⟩⟩,⟨⟨(R u1 Z408 1),Z1866,Z3574,(R u1 Z408 1)⟩,⟨Z718,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3827,Z718⟩,⟨(R u85 Z1168 85),(R u51 Z2600 51),Z4048,(R u85 Z1168 85)⟩,⟨Z1539,(R u57 Z3112 57),Z1539,Z1539⟩⟩,⟨⟨Z477,(R u101 Z1937 101),Z3641,Z477⟩,⟨Z819,Z2356,Z3877,Z819⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2766,Z4133,(R u57 (R u27 Z1239 27) 57)⟩,⟨Z1608,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z1608,Z1608⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1729,Z3335,(R u65 Z70 65)⟩,⟨Z512,Z2042,Z3721,Z512⟩,⟨(R u84 Z1027 84),(R u63 (R u43 Z2394 43) 63),Z3925,(R u84 Z1027 84)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2842,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩,⟨⟨(R u84 Z177 84),(R u43 Z1774 43),Z3517,(R u84 Z177 84)⟩,⟨(R Z614 u92 92),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3782,(R Z614 u92 92)⟩,⟨(R u85 Z1105 85),(R u57 (R u51 Z2490 51) 57),(R (R Z3964 u15 15) u79 79),(R u85 Z1105 85)⟩,⟨Z1516,(R Z2910 u116 116),Z1516,Z1516⟩⟩,⟨⟨(R u65 Z437 65),(R Z1870 u116 116),Z3591,(R u65 Z437 65)⟩,⟨Z790,Z2260,Z3833,Z790⟩,⟨Z1197,(R u51 Z2613 51),Z4071,Z1197⟩,⟨Z1544,(R (R (R Z3179 u46 46) u58 58) u64 64),Z1544,Z1544⟩⟩,⟨⟨Z481,(R u37 Z1959 37),Z3656,Z481⟩,⟨Z883,Z2365,Z3881,Z883⟩,⟨Z1288,Z2771,Z4146,Z1288⟩,⟨(R (R Z1632 u28 28) u64 64),(R u124 Z3302 124),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1653 u92 92),(R Z3314 u127 127),(R u65 Z21 65)⟩,⟨Z495,Z2011,Z3690,Z495⟩,⟨(R u84 Z923 84),Z2372,Z3886,(R u84 Z923 84)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2794,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z117 65),Z1750,Z3412,(R u65 Z117 65)⟩,⟨(R u43 (R u27 Z522 27) 43),Z2056,Z3756,(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3936,(R (R (R u84 Z1041 84) u92 92) u116 116)⟩,⟨(R u85 Z1475 85),Z2869,(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R u84 Z186 84),Z1818,Z3551,(R u84 Z186 84)⟩,⟨(R (R Z640 u5 5) u15 15),(R (R Z2164 u105 105) u122 122),Z3789,(R (R Z640 u5 5) u15 15)⟩,⟨Z1129,(R Z2562 u58 58),(R (R Z3973 u15 15) u79 79),Z1129⟩,⟨Z1524,(R u57 Z2926 57),Z1524,Z1524⟩⟩,⟨⟨Z466,(R u37 Z1906 37),Z3615,Z466⟩,⟨Z796,(R u124 Z2266 124),Z3861,Z796⟩,⟨(R u84 Z1215 84),(R u51 Z2648 51),Z4106,(R u84 Z1215 84)⟩,⟨(R u27 Z1558 27),Z3200,(R u27 Z1558 27),(R u27 Z1558 27)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1658 u92 92),Z3321,(R u1 Z39 1)⟩,⟨Z500,Z2024,Z3710,Z500⟩,⟨Z936,Z2377,Z3903,Z936⟩,⟨(R (R Z1339 u89 89) u122 122),Z2806,(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z141,Z1758,Z3437,Z141⟩,⟨Z566,(R u57 (R u43 Z2076 43) 57),Z3762,Z566⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2471,Z3946,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1504,(R Z2884 u64 64),Z1504,Z1504⟩⟩,⟨⟨Z399,Z1848,Z3569,Z399⟩,⟨Z683,(R u43 Z2181 43),Z3816,Z683⟩,⟨(R u85 Z1157 85),(R (R (R Z2588 u113 113) u116 116) u122 122),Z4041,(R u85 Z1157 85)⟩,⟨Z1533,(R u124 (R (R (R Z3104 u92 92) u116 116) u122 122) 124),Z1533,Z1533⟩⟩,⟨⟨Z473,(R u101 Z1933 101),Z3620,Z473⟩,⟨Z815,(R Z2271 u107 107),Z3874,Z815⟩,⟨(R u84 Z1227 84),Z2753,Z4116,(R u84 Z1227 84)⟩,⟨(R u63 (R u27 Z1571 27) 63),(R Z3210 u122 122),(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1726,Z3328,(R u65 Z64 65)⟩,⟨Z504,Z2031,Z3716,Z504⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),(R u63 Z2385 63),Z3918,(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨(R u27 Z1358 27),(R u63 Z2815 63),(R u27 Z1358 27),(R u27 Z1358 27)⟩⟩,⟨⟨(R u84 Z173 84),Z1765,Z3470,(R u84 Z173 84)⟩,⟨(R (R Z590 u28 28) u44 44),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3776,(R (R Z590 u28 28) u44 44)⟩,⟨(R u21 Z1083 21),Z2482,Z3953,(R u21 Z1083 21)⟩,⟨Z1512,(R Z2907 u116 116),Z1512,Z1512⟩⟩,⟨⟨(R u1 Z411 1),(R Z1867 u116 116),Z3575,(R u1 Z411 1)⟩,⟨Z777,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3828,Z777⟩,⟨(R u85 Z1170 85),(R u51 Z2601 51),Z4067,(R u85 Z1170 85)⟩,⟨Z1540,(R u63 (R u57 Z3117 57) 63),Z1540,Z1540⟩⟩,⟨⟨Z478,(R u101 Z1938 101),Z3652,Z478⟩,⟨Z820,Z2358,Z3878,Z820⟩,⟨(R u57 Z1245 57),Z2767,Z4137,(R u57 Z1245 57)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1732,Z3337,(R u65 Z71 65)⟩,⟨(R u27 Z515 27),Z2043,Z3722,(R u27 Z515 27)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u63 (R u43 Z2399 43) 63),Z3928,(R (R (R u84 Z1037 84) u92 92) u116 116)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R Z2858 u115 115) u117 117) u127 127),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩,⟨⟨(R u84 Z181 84),(R u51 (R u43 Z1782 43) 51),Z3521,(R u84 Z181 84)⟩,⟨(R Z615 u92 92),Z2154,Z3783,(R Z615 u92 92)⟩,⟨(R u85 Z1106 85),Z2541,(R (R Z3966 u15 15) u79 79),(R u85 Z1106 85)⟩,⟨Z1518,(R Z2911 u116 116),Z1518,Z1518⟩⟩,⟨⟨(R u65 Z443 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3598,(R u65 Z443 65)⟩,⟨Z792,(R u124 Z2261 124),Z3835,Z792⟩,⟨Z1202,(R (R u51 Z2615 51) u59 59),Z4075,Z1202⟩,⟨Z1545,(R (R Z3180 u58 58) u64 64),Z1545,Z1545⟩⟩,⟨⟨Z488,(R u37 Z1970 37),Z3661,Z488⟩,⟨Z903,Z2366,Z3882,Z903⟩,⟨Z1294,(R Z2776 u53 53),Z4163,Z1294⟩,⟨Z1646,(R u124 Z3303 124),Z1646,Z1646⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1654 u92 92),Z3317,(R u65 Z25 65)⟩,⟨Z497,Z2016,Z3696,Z497⟩,⟨(R u84 Z924 84),Z2373,Z3895,(R u84 Z924 84)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2802 u117 117),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z128 65),Z1752,Z3432,(R u65 Z128 65)⟩,⟨(R u43 (R u27 Z528 27) 43),Z2061,Z3758,(R u43 (R u27 Z528 27) 43)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2460 u44 44) u64 64),Z3938,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u85 Z1481 85),Z2871,(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R u84 Z187 84),(R Z1839 u44 44),Z3563,(R u84 Z187 84)⟩,⟨(R (R Z665 u69 69) u79 79),(R (R Z2166 u105 105) u122 122),Z3791,(R (R Z665 u69 69) u79 79)⟩,⟨(R u21 Z1140 21),(R Z2563 u58 58),(R (R Z3977 u15 15) u79 79),(R u21 Z1140 21)⟩,⟨Z1527,(R u57 Z2927 57),Z1527,Z1527⟩⟩,⟨⟨Z469,(R u37 Z1908 37),Z3616,Z469⟩,⟨Z797,Z2267,Z3866,Z797⟩,⟨(R u84 Z1219 84),(R u51 Z2650 51),Z4110,(R u84 Z1219 84)⟩,⟨(R u63 (R u27 Z1560 27) 63),(R (R Z3205 u122 122) u125 125),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1712,Z3322,(R u1 Z43 1)⟩,⟨Z501,Z2025,Z3712,Z501⟩,⟨(R u51 (R u27 Z954 27) 51),Z2379,Z3907,(R u51 (R u27 Z954 27) 51)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u63 (R u51 Z2811 51) 63),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨Z156,(R Z1760 u97 97),Z3439,Z156⟩,⟨(R Z587 u44 44),(R u57 (R u43 Z2080 43) 57),Z3763,(R Z587 u44 44)⟩,⟨(R u21 Z1077 21),Z2474,Z3949,(R u21 Z1077 21)⟩,⟨Z1507,Z2900,Z1507,Z1507⟩⟩,⟨⟨Z401,Z1862,Z3570,Z401⟩,⟨Z698,(R u43 Z2188 43),Z3823,Z698⟩,⟨(R u85 Z1159 85),(R (R (R Z2589 u113 113) u116 116) u122 122),Z4042,(R u85 Z1159 85)⟩,⟨Z1537,(R u63 (R u57 Z3106 57) 63),Z1537,Z1537⟩⟩,⟨⟨Z474,(R u101 Z1934 101),Z3632,Z474⟩,⟨Z816,(R Z2299 u46 46),Z3875,Z816⟩,⟨Z1228,Z2764,Z4120,Z1228⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1727,Z3331,(R u65 Z65 65)⟩,⟨Z505,Z2033,Z3718,Z505⟩,⟨(R u84 Z1016 84),(R u43 Z2387 43),(R (R Z3919 u15 15) u79 79),(R u84 Z1016 84)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R u63 (R u51 Z2823 51) 63),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R u84 Z175 84),(R u43 Z1770 43),Z3473,(R u84 Z175 84)⟩,⟨Z606,(R (R Z2141 u44 44) u58 58),Z3778,Z606⟩,⟨(R u21 Z1085 21),Z2483,Z3957,(R u21 Z1085 21)⟩,⟨Z1513,(R Z2908 u116 116),Z1513,Z1513⟩⟩,⟨⟨(R u1 Z417 1),(R Z1868 u116 116),Z3578,(R u1 Z417 1)⟩,⟨Z788,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3829,Z788⟩,⟨Z1182,(R u51 Z2604 51),Z4068,Z1182⟩,⟨Z1542,(R u63 (R u57 Z3118 57) 63),Z1542,Z1542⟩⟩,⟨⟨Z479,(R u101 Z1939 101),Z3653,Z479⟩,⟨Z822,Z2361,Z3879,Z822⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2768,Z4139,(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R Z1629 u28 28) u64 64),(R u63 (R Z3237 u59 59) 63),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1735 u33 33),Z3339,(R u1 Z102 1)⟩,⟨(R u43 Z516 43),Z2048,Z3724,(R u43 Z516 43)⟩,⟨(R (R u84 Z1038 84) u116 116),Z2435,Z3929,(R (R u84 Z1038 84) u116 116)⟩,⟨(R (R u27 Z1367 27) u59 59),Z2859,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩⟩,⟨⟨Z182,(R u51 (R u43 Z1785 43) 51),Z3522,Z182⟩,⟨(R Z616 u92 92),Z2156,Z3784,(R Z616 u92 92)⟩,⟨(R u85 Z1107 85),Z2548,(R (R Z3969 u15 15) u79 79),(R u85 Z1107 85)⟩,⟨Z1519,(R u57 Z2923 57),Z1519,Z1519⟩⟩,⟨⟨Z459,(R u101 Z1889 101),Z3602,Z459⟩,⟨Z793,(R u124 Z2263 124),Z3837,Z793⟩,⟨(R Z1203 u20 20),(R (R u51 Z2616 51) u59 59),Z4077,(R Z1203 u20 20)⟩,⟨Z1550,(R (R (R Z3181 u46 46) u58 58) u64 64),Z1550,Z1550⟩⟩,⟨⟨Z489,(R u37 Z1972 37),Z3665,Z489⟩,⟨(R (R Z906 u17 17) u20 20),Z2367,Z3883,(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2777 u53 53),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z1647,(R u124 Z3307 124),Z1647,Z1647⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
