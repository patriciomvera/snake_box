import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s2727957 : Store4 := (node (node (node (node (node (lf 57349) (lf 26940786663433) (lf 1712333) (lf 17114816731)) (node (lf 24740957921293) (lf 1369121227842879504) (lf 139103322218715) (lf 3178789)) (node (lf 10268893331) (lf 1531963) (lf 1044961022799544484) (lf 3309933)) (node (lf 14966595735) (lf 14430036103) (lf 16040911023) (lf 138553498501216))) (node (node (lf 10000375941) (lf 8560118009301034123400) (lf 14832787605) (lf 2089087)) (node (lf 6493974569610265067656) (lf 12550840499) (lf 69825498701903) (lf 3309873)) (node (lf 7896026202252887867526) (lf 68723570810925) (lf 8781695141208057757862) (lf 125353990062096)) (node (lf 15100813465) (lf 1695949) (lf 1153052362330144944) (lf 15100813465))) (node (node (lf 11208302727) (lf 7315365933) (lf 999917328870719638) (lf 141304358969569)) (node (lf 29139004465171) (lf 846777897163456660) (lf 14967038159) (lf 3350935)) (node (lf 828750302635278472) (lf 1564735) (lf 136904835915945) (lf 126454307012636)) (node (lf 99517145063557) (lf 15906611405) (lf 2056419) (lf 99517145063557))) (node (node (lf 92918464454791) (lf 3154436111) (lf 14967087323) (lf 3178761)) (node (lf 12147957909) (lf 9076653868811560468630) (lf 1153045214564941984) (lf 3211601)) (node (lf 51131384602653) (lf 15369609413) (lf 15906676941) (lf 138550679928886)) (node (lf 56628540137479) (lf 14966972615) (lf 16577650871) (lf 56628540137479)))) (node (node (node (lf 1204359) (lf 468400752277372936) (lf 1712273) (lf 68726792364093)) (node (lf 86321394720901) (lf 97318390276241) (lf 15101305037) (lf 3227943)) (node (lf 12282175639) (lf 4228341811) (lf 61029942616135) (lf 3244399)) (node (lf 999903581619568790) (lf 14027382921) (lf 140203773452495) (lf 139653278580836))) (node (node (lf 13221798021) (lf 483375) (lf 14094467220) (lf 69827176415294)) (node (lf 7674638256168252833928) (lf 1482805) (lf 123710025195735) (lf 3277107)) (node (lf 18143619751945) (lf 11658900734477227950124) (lf 1908841) (lf 100065759117336)) (node (lf 29140078370853) (lf 5436448837) (lf 1153051262549885104) (lf 29140078370853))) (node (node (lf 11208417415) (lf 11879686285) (lf 66526963769431) (lf 17249050849)) (node (lf 29139004465157) (lf 34638307581975) (lf 1843297) (lf 3342661)) (node (lf 1270064576834273307) (lf 1432213954964701230) (lf 16712016101) (lf 1376296)) (node (lf 125906229436549) (lf 5436465223) (lf 1859763) (lf 125906229436549))) (node (node (lf 11342520455) (lf 4058562945784431820814) (lf 14698569883) (lf 3211535)) (node (lf 12147925125) (lf 101717107875993) (lf 6913040483) (lf 3162451)) (node (lf 3394471143134332141580) (lf 15369543813) (lf 15906480301) (lf 1867876)) (node (lf 127005338443943) (lf 16040714383) (lf 140754200477880) (lf 127005338443943)))) (node (node (node (lf 4630585349) (lf 101716168335497) (lf 1522266157846519826) (lf 68726725247036)) (node (lf 918828892453707908) (lf 1466419) (lf 14832738461) (lf 3195179)) (node (lf 118209782161559) (lf 12685107355) (lf 495453140528414790) (lf 3252619)) (node (lf 18143888220177) (lf 1044949476048404616) (lf 17248936145) (lf 139654620758136))) (node (node (lf 2617319431) (lf 1532079) (lf 52232641470535) (lf 9445881521099733975230)) (node (lf 10134659219) (lf 29140413874196) (lf 15101321431) (lf 3277117)) (node (lf 396334361072549896) (lf 139100906021045) (lf 66527500738601) (lf 126454038577176)) (node (lf 55528088969221) (lf 7315497029) (lf 811091) (lf 55528088969221))) (node (node (lf 13745036271623) (lf 15906218149) (lf 1794139) (lf 3187075)) (node (lf 99516071190675) (lf 34088551759894) (lf 436900847076180000) (lf 3342663)) (node (lf 14698127515) (lf 12819292335) (lf 1908905) (lf 1474612)) (node (lf 1026919682631049348) (lf 7449731143) (lf 16712130791) (lf 1026919682631049348))) (node (node (lf 10268778629) (lf 12819226791) (lf 53332555816989) (lf 3277077)) (node (lf 47830433718291) (lf 136901614280873) (lf 59930162520133) (lf 3277149)) (node (lf 121506572181645) (lf 56630687948871) (lf 1957999) (lf 2080894)) (node (lf 100617059360903) (lf 53331750395921) (lf 8523849851) (lf 100617059360903)))) (node (node (node (lf 9463472261) (lf 6789194545579406164104) (lf 14698602707) (lf 1153060609606910140)) (node (lf 13892722831) (lf 3959873587) (lf 53332690034775) (lf 3326251)) (node (lf 12282159239) (lf 33539064504349) (lf 128108608413863) (lf 85771570872336)) (node (lf 10805813401) (lf 647245) (lf 17248919729) (lf 10805813401))) (node (node (lf 4764917767) (lf 4094042157) (lf 396364601467912214) (lf 141304359002361)) (node (lf 7748434236364146507923) (lf 846777897163571364) (lf 140202699612375) (lf 3244351)) (node (lf 6789122479188201341064) (lf 139100905971869) (lf 16712016103) (lf 1277980)) (node (lf 10773348923201055662084) (lf 14832771277) (lf 2056439) (lf 10773348923201055662084))) (node (node (lf 22541129293829) (lf 3288719399) (lf 6241869851) (lf 3260675)) (node (lf 12147925139) (lf 9076653869361651925158) (lf 141302345474257) (lf 3260747)) (node (lf 1286173) (lf 1144019321196298414) (lf 68726792429613) (lf 123157516910646)) (node (lf 30239321546759) (lf 4058707078566841466894) (lf 17114783959) (lf 30239321546759))) (node (node (lf 11342585993) (lf 16040452239) (lf 68725987057693) (lf 3195163)) (node (lf 47832446984211) (lf 1116994424628740264) (lf 468429893160960036) (lf 3178861)) (node (lf 8117414155484147122316) (lf 14430101703) (lf 1648378493358686254) (lf 136353804124246)) (node (lf 1035927981531652230) (lf 14027448465) (lf 8523833403) (lf 1035927981531652230))))) (node (node (node (node (lf 155655) (lf 26940786647049) (lf 14027432081) (lf 17114816699)) (node (lf 9887797121270329483268) (lf 97318524493969) (lf 123709890977949) (lf 3227941)) (node (lf 100615582834835) (lf 4228358203) (lf 1062975421309026468) (lf 3342701)) (node (lf 14966841505) (lf 15503777927) (lf 17114718415) (lf 139653010145376))) (node (node (lf 11074117765) (lf 8560118009301034107016) (lf 14832672917) (lf 69826438225983)) (node (lf 7674566190327676371080) (lf 12148170899) (lf 69825364451415) (lf 3326257)) (node (lf 1253401) (lf 68723570810909) (lf 9076843046387410583718) (lf 136349106503696)) (node (lf 15100813457) (lf 1794253) (lf 1071986469257216176) (lf 15100813457))) (node (node (lf 13355786375) (lf 3984766962290204639244) (lf 1108007568553951382) (lf 17249067233)) (node (lf 15944596496389) (lf 1499191) (lf 17114587351) (lf 3195205)) (node (lf 828750302635262088) (lf 69823216705591) (lf 15638257833) (lf 136349911810076)) (node (lf 125906229469349) (lf 14832738445) (lf 2056403) (lf 125906229469349))) (node (node (lf 9731907719) (lf 7449468967) (lf 16846135515) (lf 3211529)) (node (lf 99516339626117) (lf 101717107974313) (lf 9445746397716005126304) (lf 3244369)) (node (lf 51129237020685) (lf 13758931077) (lf 15906676909) (lf 139650191573046)) (node (lf 10846928735012546469894) (lf 16040714439) (lf 2039929) (lf 10846928735012546469894)))) (node (node (node (lf 9798992004) (lf 468400752277356552) (lf 1728595) (lf 68727664902236)) (node (lf 95118293082253) (lf 11879686313) (lf 16980386013) (lf 3309863)) (node (lf 14429659287) (lf 4228341787) (lf 61029808365639) (lf 3285391)) (node (lf 999903581619536014) (lf 14027366537) (lf 140203773452463) (lf 138553901154406))) (node (node (lf 7231862348606289805445) (lf 163831125229612) (lf 120960373522580) (lf 69826371108926)) (node (lf 1543675923) (lf 33538661720085) (lf 140202833862875) (lf 3178813)) (node (lf 3246771085906328846344) (lf 11658900734477227884572) (lf 66527500755045) (lf 1245208)) (node (lf 55528357437477) (lf 6241787981) (lf 1007715) (lf 55528357437477))) (node (node (lf 13355901063) (lf 15906250925) (lf 53332287348761) (lf 17249018081)) (node (lf 10182728842672787832836) (lf 34088551858214) (lf 53332690051153) (lf 3211591)) (node (lf 1270064576834265106) (lf 12819325111) (lf 15638241449) (lf 117659019165736)) (node (lf 810742502202318980) (lf 6376005711) (lf 1728691) (lf 810742502202318980))) (node (node (lf 92918464454789) (lf 11879702695) (lf 9224371956933029675162) (lf 3178773)) (node (lf 6641530511650192507012) (lf 136901614297257) (lf 15504023779) (lf 3277139)) (node (lf 121508719730843) (lf 15369609413) (lf 139104127590605) (lf 1884262)) (node (lf 100616656707719) (lf 8781650092566125265038) (lf 136905708339384) (lf 100616656707719)))) (node (node (node (lf 2483200005) (lf 97318121808009) (lf 1761491) (lf 141304224653501)) (node (lf 1216014783430647814) (lf 3691421747) (lf 16980353181) (lf 3244331)) (node (lf 12282159251) (lf 12819325083) (lf 495453140528414758) (lf 3187075)) (node (lf 53328528777241) (lf 127556637982856) (lf 17248936113) (lf 53328528777241))) (node (node (lf 4764803079) (lf 12483674284) (lf 52232641372183) (lf 9445881521099197104318)) (node (lf 10403094675) (lf 32988905898004) (lf 140202833862863) (lf 3309885)) (node (lf 396334361072533512) (lf 139100906021021) (lf 15638257893) (lf 136349643374616)) (node (lf 55528894341157) (lf 7315628109) (lf 811059) (lf 55528894341157))) (node (node (lf 22541129293831) (lf 12684992653) (lf 6376104027) (lf 3195139)) (node (lf 10268876947) (lf 101717107859607) (lf 436900846807679008) (lf 3162443)) (node (lf 120407060603027) (lf 140200551833775) (lf 16712016041) (lf 139650057355316)) (node (lf 1368103) (lf 5302181903) (lf 16712130775) (lf 1368103))) (node (node (lf 11342520453) (lf 11745419407) (lf 68725718605853) (lf 3211543)) (node (lf 30238247673863) (lf 136901614280857) (lf 59930162520101) (lf 3211615)) (node (lf 121508719730829) (lf 56630687883271) (lf 69826438291535) (lf 123159664394326)) (node (lf 127005875364007) (lf 1513254010252525584) (lf 8389615707) (lf 127005875364007)))) (node (node (node (lf 10000343173) (lf 8560118009301034123428) (lf 14430134419) (lf 1153060609606779068)) (node (lf 13892706439) (lf 3691405331) (lf 69825498701915) (lf 3178801)) (node (lf 14429642887) (lf 68723570860085) (lf 127008828350631) (lf 1179664)) (node (lf 10805813393) (lf 745549) (lf 15906513073) (lf 10805813393))) (node (node (lf 4765048839) (lf 7315267629) (lf 423386749323493398) (lf 17249067261)) (node (lf 1220629) (lf 846777897163571348) (lf 14967070935) (lf 3277119)) (node (lf 720660063086346376) (lf 139100905906333) (lf 1908967) (lf 117658213859356)) (node (lf 99517413531813) (lf 15906513101) (lf 2023651) (lf 99517413531813))) (node (node (lf 22541666164741) (lf 4228259887) (lf 6376087635) (lf 3293443)) (node (lf 86321931657349) (lf 9076653869361651925142) (lf 141302345474209) (lf 3293515)) (node (lf 33537319477275) (lf 1613893) (lf 1639370194458083372) (lf 125356540198966)) (node (lf 56628540153895) (lf 14027448519) (lf 17114783927) (lf 56628540153895))) (node (node (lf 11342651529) (lf 1450033) (lf 68725718491165) (lf 3244315)) (node (lf 47832446984199) (lf 1116994424628740248) (lf 486445941139210276) (lf 3195245)) (node (lf 8117414157133615890572) (lf 15503843527) (lf 1648386740299874350) (lf 138552827412566)) (node (lf 1384489) (lf 15101206735) (lf 17114833147) (lf 1384489))))) (node (node (node (node (lf 141838207991812) (lf 468400752277372964) (lf 1843409) (lf 2072701)) (node (lf 9887797121271134814221) (lf 11879702697) (lf 16980353243) (lf 3309861)) (node (lf 118207768879251) (lf 4094124083) (lf 1062977070777794724) (lf 3162479)) (node (lf 855771900466610318) (lf 127008023044231) (lf 17114718383) (lf 126459138850916))) (node (node (lf 11074183301) (lf 385069) (lf 14765670596) (lf 69827176546398)) (node (lf 7674638256168252850316) (lf 12550856883) (lf 69825364418639) (lf 3195187)) (node (lf 18143619768341) (lf 68723570745373) (lf 9076870068535266164902) (lf 138548129792016)) (node (lf 1008894837687255184) (lf 1794255) (lf 1153052362329948336) (lf 1008894837687255184))) (node (node (lf 11208351879) (lf 11879686309) (lf 1108003719927611542) (lf 17249050873)) (node (lf 29139004497941) (lf 34638307680279) (lf 17114587343) (lf 3227973)) (node (lf 1270046982634954770) (lf 69823216672815) (lf 1908965) (lf 138548935098396)) (node (lf 125905424130181) (lf 8707854109071898083468) (lf 2056371) (lf 125905424130181))) (node (node (lf 92919001325703) (lf 4228243471) (lf 14832853147) (lf 3178765)) (node (lf 10537312389) (lf 101717107974297) (lf 1153045214564843680) (lf 3260753)) (node (lf 51131384569877) (lf 1876165) (lf 16980484301) (lf 1753174)) (node (lf 10847144907794660253702) (lf 13893165199) (lf 140754200477928) (lf 10847144907794660253702)))) (node (node (node (lf 1409359877) (lf 92919941079177) (lf 6107619411) (lf 68727664902204)) (node (lf 112710479126669) (lf 11879686289) (lf 15101304989) (lf 3326247)) (node (lf 100615582834823) (lf 4501284810151336230938) (lf 56631493189671) (lf 3309935)) (node (lf 999903581216882830) (lf 127557309087940) (lf 1144045712428351662) (lf 139653412798566))) (node (node (lf 1105927) (lf 1433773) (lf 14765555860) (lf 9445881521099734106334)) (node (lf 5570207763) (lf 32988906012708) (lf 15101321435) (lf 3195197)) (node (lf 396334361072549908) (lf 11658900734476825231388) (lf 57731273498665) (lf 117657945423896)) (node (lf 29139809902597) (lf 7315529805) (lf 1007699) (lf 29139809902597))) (node (node (lf 13356032135) (lf 12684992677) (lf 66526426882073) (lf 1157564759124410592)) (node (lf 10182836931262867980292) (lf 34088551858198) (lf 53332690051105) (lf 3227975)) (node (lf 10537361555) (lf 140200551866551) (lf 2040041) (lf 123156577386536)) (node (lf 1026919682631073957) (lf 7449747535) (lf 1126035161941164210) (lf 1026919682631073957))) (node (node (lf 9731907717) (lf 12819243183) (lf 1810525) (lf 3195157)) (node (lf 1237015) (lf 136901614297241) (lf 15436906723) (lf 3342675)) (node (lf 103914654638229) (lf 15369543813) (lf 139104127590573) (lf 2031736)) (node (lf 127005875314855) (lf 1712209) (lf 140754200363192) (lf 127005875314855)))) (node (node (node (lf 4630683653) (lf 101716168319113) (lf 1794259) (lf 139104127525053)) (node (lf 9731956871) (lf 3959857203) (lf 9298167940976811278492) (lf 3260715)) (node (lf 14429642899) (lf 9224227824150620029082) (lf 468430992672604198) (lf 3219847)) (node (lf 53328528777233) (lf 127557309087880) (lf 16040730801) (lf 53328528777233))) (node (node (lf 1543626759) (lf 1417261) (lf 423386749323591750) (lf 9445881518900173848766)) (node (lf 12013707411) (lf 103916265447573) (lf 15101321423) (lf 3326269)) (node (lf 88520954929301) (lf 103915996946589) (lf 136904835916005) (lf 138548666662936)) (node (lf 55528894275589) (lf 6241755149) (lf 679987) (lf 55528894275589))) (node (node (lf 22541666164743) (lf 15906349229) (lf 6241869907) (lf 3227907)) (node (lf 99516339626131) (lf 105015642742935) (lf 436899747296051232) (lf 3195211)) (node (lf 14698373275) (lf 17114325175) (lf 1941613) (lf 1490998)) (node (lf 30239724216359) (lf 7449862223) (lf 16712130743) (lf 30239724216359))) (node (node (lf 92919001391241) (lf 16040452263) (lf 68725987057741) (lf 3277079)) (node (lf 47830433718279) (lf 136901614182553) (lf 486445941139456068) (lf 3293535)) (node (lf 6936696433977169445004) (lf 1468220762757849094) (lf 69826438291503) (lf 125358687682646)) (node (lf 127005875298439) (lf 15101206735) (lf 8389615675) (lf 127005875298439)))) (node (node (node (lf 11074084997) (lf 8560081976655523119240) (lf 14698569875) (lf 1139548160517701820)) (node (lf 927837190414786694) (lf 11289668611578937106450) (lf 53332690001999) (lf 3211569)) (node (lf 14429905047) (lf 68723570860061) (lf 9076870068535266394310) (lf 117657408552976)) (node (lf 15100813469) (lf 745551) (lf 17248690353) (lf 15100813469))) (node (node (lf 9597689991) (lf 4094009381) (lf 135804653068487) (lf 141304359002337)) (node (lf 15944596496403) (lf 828761849185206420) (lf 17114587355) (lf 3309887)) (node (lf 828750302635278484) (lf 851282596235411612) (lf 15638257833) (lf 123155772080156)) (node (lf 95119098552453) (lf 14832738501) (lf 2023635) (lf 95119098552453))) (node (node (lf 22541666230281) (lf 7449485359) (lf 6376087579) (lf 3326211)) (node (lf 10537345173) (lf 9076626847213796245654) (lf 1153045214564942032) (lf 3342667)) (node (lf 33537319477269) (lf 178125984538628) (lf 1639378441399271468) (lf 126456051843126)) (node (lf 56627600613383) (lf 14966989007) (lf 16577781975) (lf 56627600613383))) (node (node (lf 6198790635083801870468) (lf 26941189333009) (lf 12839492372788972978204) (lf 3277083)) (node (lf 10256632912558071889926) (lf 1116994424628641944) (lf 1062977070778040516) (lf 3244397)) (node (lf 10805797007) (lf 13893165191) (lf 17114718439) (lf 125359358771296)) (node (lf 26940786663461) (lf 14027448465) (lf 16980599003) (lf 26940786663461))))) (node (node (node (node (lf 1106053) (lf 468396903785332744) (lf 15101206673) (lf 68727732019293)) (node (lf 9887797121271134789636) (lf 11879702673) (lf 14832853149) (lf 3211559)) (node (lf 10268893319) (lf 8254890043) (lf 1892455) (lf 3211631)) (node (lf 999887088542466190) (lf 1035945575865442438) (lf 16040714415) (lf 138553766936676))) (node (node (lf 13221666949) (lf 483373) (lf 14765670548) (lf 69827176546366)) (node (lf 7674638256168252850312) (lf 12282388627) (lf 12913288357382577635406) (lf 3227955)) (node (lf 18143619768329) (lf 11658617006051033448476) (lf 9076870067985174806694) (lf 85772107743256)) (node (lf 1351717) (lf 14631420108) (lf 1153052362061512880) (lf 1351717))) (node (node (lf 13355835527) (lf 12685025453) (lf 1108007568553853078) (lf 141304224751841)) (node (lf 29138736029701) (lf 30239992635415) (lf 9371954918371161194702) (lf 3260741)) (node (lf 1270064574820999186) (lf 1432179320012849198) (lf 15638241449) (lf 139648446742556)) (node (lf 125906229502117) (lf 1695823) (lf 1859795) (lf 125906229502117))) (node (node (lf 10268778631) (lf 7449600047) (lf 14967070875) (lf 3195149)) (node (lf 12147990677) (lf 136901614297269) (lf 1153045214430625952) (lf 3293521)) (node (lf 3394345040695296950284) (lf 1613957) (lf 16980484269) (lf 1835104)) (node (lf 100617059377319) (lf 16040845519) (lf 1153058410315186360) (lf 100617059377319)))) (node (node (node (lf 2483101701) (lf 101716705222823) (lf 5839151123) (lf 68727664771132)) (node (lf 918828892453732493) (lf 11879653521) (lf 16980353229) (lf 3162411)) (node (lf 118207768879239) (lf 12819341499) (lf 61029808136231) (lf 3342703)) (node (lf 1318945) (lf 114362498449544) (lf 16040960209) (lf 138555109113976))) (node (node (lf 1543577607) (lf 1532077) (lf 1761367) (lf 9445881521099734106302)) (node (lf 3025491222364862709779) (lf 32988906012692) (lf 123710025162959) (lf 3244349)) (node (lf 396330512580509704) (lf 103916399665309) (lf 66527500754985) (lf 123155503644696)) (node (lf 55528894308389) (lf 6241755205) (lf 1007667) (lf 55528894308389))) (node (node (lf 1122313) (lf 11611185293) (lf 66526963769369) (lf 3162371)) (node (lf 86321931657363) (lf 30239925518358) (lf 436900847076180048) (lf 3293511)) (node (lf 12550643867) (lf 17114325179) (lf 16712016041) (lf 136350717116456)) (node (lf 1026915284316102788) (lf 6375989319) (lf 17114800375) (lf 1026915284316102788))) (node (node (lf 92919001325701) (lf 16040468655) (lf 68725987057755) (lf 3227925)) (node (lf 30238247673875) (lf 101716973658265) (lf 1876069) (lf 3195229)) (node (lf 103914386137229) (lf 1630279) (lf 1135037413527748780) (lf 2064508)) (node (lf 127004935774343) (lf 53331750412305) (lf 2056315) (lf 127004935774343)))) (node (node (node (lf 2508919334607006007301) (lf 101716705222793) (lf 1728659) (lf 1153060609606910172)) (node (lf 11745239183) (lf 3557187603) (lf 1826911) (lf 3309867)) (node (lf 118209782145171) (lf 1548349) (lf 495453140528185382) (lf 83572547584016)) (node (lf 53328528744465) (lf 127557309071496) (lf 17248919761) (lf 53328528744465))) (node (node (lf 2617434119) (lf 3288703013) (lf 423386749323591702) (lf 9408965512754617893054)) (node (lf 10403111059) (lf 101716973625493) (lf 17114603743) (lf 3211583)) (node (lf 101715631349909) (lf 139100905971885) (lf 15638257893) (lf 100066027552796)) (node (lf 10773132750418941878276) (lf 14027432133) (lf 67076786634802) (lf 10773132750418941878276))) (node (node (lf 13745036271621) (lf 1433647) (lf 8255152219) (lf 3252619)) (node (lf 10537312403) (lf 7010591510958326464662) (lf 141302345490653) (lf 3244363)) (node (lf 981886983818403986) (lf 17114325167) (lf 68726792429645) (lf 117659958689846)) (node (lf 56628003282983) (lf 7449731087) (lf 17114783975) (lf 56628003282983))) (node (node (lf 10268844169) (lf 16040583343) (lf 53332555702301) (lf 3326231)) (node (lf 47832447000599) (lf 833265998702641304) (lf 486445941139456036) (lf 3318163)) (node (lf 8117414157133615939732) (lf 1468229558850871302) (lf 61029808201775) (lf 126458199326806)) (node (lf 819750800968704134) (lf 1712335) (lf 8523833435) (lf 819750800968704134)))) (node (node (node (lf 13221568645) (lf 8560118005452542083208) (lf 14832787653) (lf 1153060608667254972)) (node (lf 2951623176328392572936) (lf 12282405043) (lf 69825498701911) (lf 3244337)) (node (lf 118209782145159) (lf 33538661785629) (lf 9076870068535266394278) (lf 123154966773776)) (node (lf 10805780625) (lf 181425459019852) (lf 1153052362330144976) (lf 10805780625))) (node (node (lf 10134560903) (lf 7315234853) (lf 1108007568553951430) (lf 17249067257)) (node (lf 29138736029715) (lf 846776247694688404) (lf 140202699579599) (lf 3326271)) (node (lf 828746454143238280) (lf 1135011022429847708) (lf 16712016103) (lf 125354795368476)) (node (lf 125905692598437) (lf 15906480325) (lf 2023603) (lf 125905692598437))) (node (node (lf 9740061023700435124228) (lf 4228243495) (lf 4501428942933745877018) (lf 3350935)) (node (lf 10268876933) (lf 9076653869361651826838) (lf 1013431976714698912) (lf 3178833)) (node (lf 51129505521685) (lf 1679557) (lf 16980484325) (lf 136351656640566)) (node (lf 56628540203047) (lf 16040730831) (lf 16577781943) (lf 56628540203047))) (node (node (lf 15944059559941) (lf 26941055115281) (lf 15101305051) (lf 3293467)) (node (lf 10256777044238822162438) (lf 1116994424494424216) (lf 1062977070778040484) (lf 3260781)) (node (lf 14966595739) (lf 15503909063) (lf 16040911055) (lf 136354475212896)) (node (lf 22542605918217) (lf 15101206733) (lf 16980598971) (lf 22542605918217))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e4e1b8849d0869 0xb5e16b85bf05bd 0x18a216fc29f05b5 0x16b431447958be2) (w 0x19c038800a8f2f 0x176425f843e8f33 0x1e7623a84d08f37 0x8ac1a281d50595)) (q (w 0x195c34086930372 0x1432786550ca2 0x27613c809c8d03 0x9e62df85c90a3d) (w 0xe9a3cfc5af0599 0x10da3d0c4b5095a 0x35c00547a38b6a 0x109421380270f4b))) (q (q (w 0x1ea62e184268f4f 0xa4c16647ab8c2e 0x1ebe2fd86168f5b 0x42c3d8c5d90885) (w 0x1ed62f8860e8f67 0x110622085bd088d 0x10a2223c4af06f2 0x1ee607487b786ce)) (q (w 0xa940ab47bb8b86 0xbd43a44157854e 0x1d223dfc76d0f7b 0x13a428847c185de) (w 0x1f1607084268f87 0x1b523e3c54d0bd9 0x1c2c37f47c98e2a 0x101426e46ff8de2)))) (q (q (q (w 0x1f362fd861a8f97 0x14fc3e7c5d10bd5 0x1f4e22484d28fa3 0x17923eac3570465) (w 0x130c3d847d78c72 0x1f6e1aa82d68fb3 0xb6a3eec5530bd9 0x13f23efc5db06aa)) (q (w 0xba43aa47e18a96 0x1f9639587e38e92 0x1f9e3b887df0ea9 0x1caa3f4c37f0889) (w 0x16b431247bf8f7e 0x1caa3f6c4350fd7 0xd7c21247ef8f82 0x1fce2fd86188fe3))) (q (q (w 0x1f723fac3810881 0x1c5433c47f785e2 0x1fe60cc87388cf3 0xaea07ec67301f9) (w 0x98416546738b7e 0xd7c216426184ca 0x1fee20284e684cb 0x17aa3fec2930561)) (q (w 0x187a3ffc5530baa 0x1f043a848018abe 0x1a5c37b86da8f83 0xaea401c22b073e) (w 0x2a402c0d90546 0xf5c3f6480781b2 0xe0400543d387a6 0x8ac32f869887af))))) (q (q (q (q (w 0x1fb620984268d33 0x186a404c5b309f1 0x17fc119480b8672 0x1ece26187b2901b) (w 0x203e2438491074d 0x20461c983b70729 0x8ca33bc65f0ced 0xe042224813848a)) (q (w 0x124406b842c902b 0x17ec405481786be 0x79c16b48198926 0x20761a682329037) (w 0x18a240fc5550c3d 0x1a5c11548218bee 0x68425b84e48d2f 0x20961df859e9047))) (q (q (w 0x54e20e815308d5 0x10ea413c5e105b9 0xc8c30748298892 0x203c3d3482b88f2) (w 0x20b607488068f4f 0xafa417c293055d 0xee419f8397003a 0x2c1af842d091e)) (q (w 0x172c20a8417074e 0x20ce23185cc9063 0xd7c00583a70546 0x20c4214842706ce) (w 0x3942164831905a 0xe9c005849106be 0x20d63d38415082e 0xe9c41bc49104c9)))) (q (q (q (w 0x1dc09d4839882a 0xfb402783969077 0x20fe236860e907b 0x131a420c0db0285) (w 0x62c0c283e108ce 0x21161b285009087 0xd7c423c401072d 0x212e14982ca9093)) (q (w 0x20c43d380e71071 0x1e9e0fb822d0462 0x183a418c3230559 0xb9c3d348398b5e) (w 0xaba3d3c5eb05e2 0xd04165484d8b6a 0xe7c3e48706909f 0x17ec31648518af2))) (q (q (w 0x2156388865490a7 0x8ca42bc0050d26 0x1b5a42cc331066e 0x21561cf800510aa) (w 0x62c0c6819b02ad 0xa4c156418d85b6 0x21762d584f690b7 0x13f242fc49f0869)) (q (w 0xcec119456b8ad6 0xc4c1ac43338666 0x1972189c18b030e 0xa8c05c43598cbe) (w 0x199438986d28cbb 0x8ca32fc087073e 0xaf415d834b049a 0x812430c29f05be)))))) (q (q (q (q (q (w 0xa941194863835e 0xf6c2b483a690cb 0x167a2b4c5a70b42 0x167c2b785a70496) (w 0x9ac10781f690cf 0x21a63018232841f 0x21ae24f80f70875 0x1464436c5d10bc9)) (q (w 0x195c32a800490df 0x169c1dd856e8cab 0x17409846578b42 0x21ce1d8860a90e3) (w 0x21960f9886505b5 0x189a43ac29f0571 0x215c11548778682 0x1a4e349822a90af))) (q (q (w 0xe7a43cc5ab09e9 0xcbc11946d78dae 0xcd639c832f866a 0x180425e815108d5) (w 0x21f612682ba90f7 0x1ce243fc56d09fd 0x16bc31448818326 0x194432780049107)) (q (w 0x19460c984d08c9f 0x10ea442c0f70871 0x125c268488781da 0x222e07981309113) (w 0xb3a446c5fb0c5d 0xdec3d3488f8526 0x146c28c804d0ba2 0x1e9e322886e8a37)))) (q (q (q (w 0x21be21c85b5059d 0x17aa448c36d0a01 0x31c099489385ce 0x225e0a68176912b) (w 0xaba41ac04d1069 0x3b43ec48999072 0x226e31f87708fb3 0x29244ec5f11055)) (q (w 0xdec41a489f851a 0x18fc3b8889d0e72 0x10b23d3c7a70ede 0xa9c2e6483586da) (w 0x53405c48a1882e 0x18da452c0d71147 0x7b43a448a7869e 0x1d42455c7551153))) (q (q (w 0x1e9c2f2451b8a36 0x146628d85190ba2 0x17aa28dc2f30ea1 0x1d405347a785da) (w 0x22b632285e480eb 0x1bca457c4130885 0x1f26253839f0f92 0x50a453c603114d)) (q (w 0x16b421a48b180f6 0x22d617985ea9167 0x1d245bc24d067d 0xb9c2f34075851e) (w 0x179e25884de85cf 0x13da45cc35b0859 0x144245dc2b10b66 0x29a45ec4390b62))))) (q (q (q (q (w 0x13ac29148bf812e 0x1112460c5d10a6a 0x230e2f081170836 0xae2361c7150d85) (w 0x8be11782a1039e 0x23162b985751005 0x139a463c5b10a29 0x1c442044e787fe)) (q (w 0x15c41b785269083 0x232e236842c9193 0xaf415d830f116d 0x23360f982d8916f) (w 0xc52463c8c70871 0xd6c27c48cf829e 0x234e0a7817691a3 0x204a46ac55f0c31))) (q (q (w 0x10c291481384da 0x2366070842891af 0x1246dc5c90571 0x12a4220435986b2) (w 0x237e04a80a691bb 0xb6240ec3531039 0x17ec1a9862f04ea 0x9c416e48e18bb6)) (q (w 0x144a16fc29f05be 0xe0c1ca48e389d2 0x21f643e82bc91cb 0x2182473c4e90a29) (w 0x2641f542df85be 0xa7c470885890c3 0x23a61b281ce91c3 0x23ae202853b0729)))) (q (q (q (w 0x11602080450141 0x109a476c0e10579 0x17c431348ef8916 0x23ce1c188ea91e3) (w 0x18d4318858510d1 0xa7c08487de91eb 0x229c3ea88f491ef 0x140a47cc5d70afa)) (q (w 0x18c247dc6170b82 0x23f64348233069e 0x18ce31985b90c69 0x8e011824f039d) (w 0x179204ec3e90139 0x175417343e98ba6 0x18d62e985ea85cf 0x1f1a47bc2e511ed))) (q (q (w 0xbac3ff48ff8c96 0x21962ef88648fff 0x121e9c4a507a5 0x194c002465b8cb6) (w 0x1632c80048ca7 0x8aa32cc68f0455 0x1a54115468f8d22 0x1a46353829c8457)) (q (w 0xa7234ac6a90539 0x1b4c1cf429d8d4a 0x1a9e36a839e8d4b 0xe7a354c6d9073d) (w 0x1b741cf46d38db6 0x1b563758410873f 0x104236cc6ed0821 0x1c4c38244118dd2))))))) (q (q (q (q (q (q (w 0x196638986588db7 0x1042352c7130d49 0x1c5433344118e26 0x19b638a866c8ccf) (w 0x1bba356c7150d59 0x1c5437d46dd8e2a 0x194e38a86528dd3 0xa72347c7150d1d)) (q (w 0x1c54353429d8e2a 0x19be388866e8d4f 0x1a22341c7110d05 0x1c4436246898e22) (w 0x1b3638886cc8d8b 0x1b1a348c7110d21 0x1c2c37246c78e16 0x1638580048dcb))) (q (q (w 0x1aa2115c70b0455 0x1bdc33f46a98e16 0x1b3e37b86ce8cff 0x1bd2373c6f70dcd) (w 0x1bdc32d46eb8dee 0x1b4e37b86d28cb7 0x1a3235fc6c10d7d 0x1b0435a468d8d82)) (q (w 0x1a8e36086a28d6b 0x22ea360c86505ad 0x6bc27d46ed835e 0x6bc40482ac8ddf) (w 0x12ce25983a68deb 0x2a37bc06711e5 0x10b420b86fb86ce 0xe5a382c48b084e)))) (q (q (q (w 0x1014385c54506ca 0x21f400e81ce8e23 0x95430d4713857a 0x21f419f82ba8e2b) (w 0xe5219fc5c50c06 0x2a301c4050aa2 0x70415e4809821a 0x2a45dc29f10cb)) (q (w 0xae2480c7c5082e 0x8bc1508903804a 0x2416011817a845f 0x241e27b85ab0c15) (w 0x187c30d824b1019 0x20362fd86308497 0x8be150822f0575 0x8c105804f0151))) (q (q (w 0x1952484c1fb034e 0x126c410490b81de 0x243606181329043 0x233a487c1db11c5) (w 0x3bc42a49118542 0x106c08a80b89227 0x35606a814d0546 0x53607f80050ce9)) (q (w 0x3bc48ac29b0599 0x246624d84d0922f 0x186a48dc5b50599 0x264052491d8bfe) (w 0x24860028670923f 0x2a48cc4711231 0xa8c22189238236 0x9140e749258b7e))))) (q (q (q (q (w 0x125c49282bf1212 0x10a4236836709a2 0x249620981fb084e 0xd72403c381100d) (w 0x249e27a84f70362 0x1ce20b3c0bd02cd 0x109a494c71b0336 0x3a4005492b81ce)) (q (w 0x3bc05e812c925b 0x24c60ed8514925f 0xde43cd493389d2 0x24d624787f08f37) (w 0x130449bc4bb074d 0x178408e84431273 0xb2a49dc413126a 0x764167493d8b5e))) (q (q (w 0x22403680a8927f 0x237e03188de9283 0x28604a808b0141 0xb3c485c0f31215) (w 0xa6c066812e9287 0x81c0d88943058a 0x46c3fa49458cde 0x196435583268feb)) (q (w 0xb2a4a4c307128f 0x80c0fe8693128a 0x16bc2d585f509ee 0xd2411586ba9297) (w 0x182a4a7c303129b 0x1ce24a4c6111292 0x1f224a8c4131256 0x254e3da860f0be6)))) (q (q (q (w 0x1f2434b83030c4d 0x46c40a49558da6 0x255e14c85b6902b 0xe9c4acc4c10881) (w 0xd9c005811b0702 0x109c21484870922 0x17d4307411b8826 0x18da4aec31d12b7)) (q (w 0x454491495f8bb2 0x96c12e86269247 0x96c12e862a92c3 0x250446f800a84bb) (w 0xbf246fc0d50812 0x258e16082bf053e 0x1540988037040d 0x1d1446f872492cb))) (q (q (w 0x237e0c78193032e 0xa042ae86e90d39 0x25a611d83ad12cf 0x25ae35286f90ab9) (w 0x1c024b6c05b040d 0x124c4a8496f8da6 0x237e46f81931102 0x25824b8c23b12d5)) (q (w 0x24f612d8259127a 0x13a44b9c5790c49 0x196434d49758b56 0x5427d49778502) (w 0x237e13d88de92f3 0x25ee1f986a50dbd 0x10fa4bec3430595 0x15724bfc5dd06fe)))))) (q (q (q (q (q (w 0xde41d349818476 0x109c22084851307 0x25f24c2c413126a 0xd64364497d8532) (w 0x262600a898786ba 0x26124c5c5e1115d 0x4cc09880bb01da 0xeb427d8203130b)) (q (w 0x26124c6c97b0752 0x113c24d898d00ba 0x214a4c2c3cb092e 0x17742be898d8c76) (w 0x20324c7c75d0ec6 0x474457499186aa 0x249c274898f0bc2 0x1b8436186e91302))) (q (q (w 0x264e1e5849707e6 0x4c42f080ed115d 0x13ec2748203131e 0x264c1d483ad09ea) (w 0xb3a4c7c497089e 0x4ca4c9c1310402 0x16c27d8995802a 0x3bc07986530362)) (q (w 0x260449385b31326 0xfcc37086c30dd2 0x194c37984a68dd3 0x6c44c980ef01e6) (w 0xeb427a84fb0b66 0x263c374839b0752 0x22ba374c3cb089e 0x1dc407686f38bb2)))) (q (q (q (w 0x2614374805d0262 0x237c268849709aa 0x19dc1cf46e9889e 0x1a4a33bc96501fe) (w 0x1daa348c3090d22 0x214c2b8857d121e 0x237e3b8863b0bb2 0xe7a374c6e90edd)) (q (w 0x8e42ab82810d46 0x126c250860b12c2 0x2a4c2c5f10f6a 0x62c2048941012a) (w 0x1d5408e835501aa 0x63c440871b0ee2 0x964168498f832e 0x5c32a499784b6))) (q (q (w 0x13cc093812501e6 0x16dc166808509e2 0x1a7434f83050cce 0x253c1408977122e) (w 0x6c410340178476 0x1ac409380f3000a 0x964193891705a2 0x116c00b822904b6)) (q (w 0x155c3e489530be6 0x96c16540858476 0x16bc4a581fd09e3 0x184430589070472) (w 0x253c48b84109297 0x1a6c2fa860f002e 0x155c11d828112ee 0xc9c32a86ae802f))))) (q (q (q (q (w 0x16bc103860f0362 0xb44165812701e6 0x8a412d8259122e 0x2141ce80170d5f) (w 0x26144c7894b0476 0x9ec1548193032e 0x332042c497089e 0x3fc0008803063a)) (q (w 0x1a94354866b0cea 0x17409981310156 0x13541e582a9130a 0x1ed411c89610936) (w 0x113c2f8860b0aae 0x15e427485b68003 0x200c4aa829901ff 0x1aa436a86d30e1a))) (q (q (w 0x17409981310156 0x8e42ab8001130a 0x1ed424d860b12c2 0x113c26a83cb0be2) (w 0x156411c86108003 0x182c2ab83f28ceb 0x25dc35085f50dce 0x13541e586750502)) (q (w 0xa742db494b889e 0x2ac27983f30dc2 0xaa40998131040e 0x20c0b38326853b) (w 0x1b8433386ad0ca6 0x20e02d805507e6 0x3cc32a86e307e5 0x81c14e80ef0362)))) (q (q (q (w 0x117430580830262 0x1f244a985f308b6 0x113c26a83cb0552 0xea443c860a82cf) (w 0x9640b3429d8aae 0xa7433a894b0452 0x59e227808509aa 0x332279c4f30b6d)) (q (w 0x177445746679242 0x1b8e379878d0d5b 0x13a42db845b0f91 0x17d430783050dc6) (w 0x13ca182c0ed092e 0x195407989650d2a 0x254c30583270186 0x1aac25385f308b6))) (q (q (w 0x196411586930dd6 0x2ac15483050d2e 0x17413e81330262 0xf2c000829d02ce) (w 0x1ba433a808509aa 0xc0c4bb4001889e 0x2163da879504ba 0x263c0b3c4c30ee1)) (q (w 0x116e0d38962860b 0x1b9c1f9839d002d 0x19d414089490d42 0x5c33a86ae802f) (w 0xc1414e81970326 0x13442678197010a 0xaa437486750002 0x1452000c27b089e)))))))) (q (q (q (q (q (q (q (w 0x3cc4c940178072 0x25dc34e82990ca6 0x237c3b740858502 0x129e27484f6860b) (w 0x19d61e783d50a21 0xd6234ac05b1329 0x6c409981310156 0xdc00b46a18406)) (q (w 0x17642618630802f 0x1dc43aa85fb06aa 0x20643b846ab8ede 0x13da357c76f1102) (w 0x265c10185b312d2 0xd72371c1311326 0xeb44c043a98752 0x1bae27484f48dd3))) (q (q (w 0x25b2379c1b112f1 0x1be4381864f0d42 0x1dbc42c82be8df3 0x1b0c1d447c9853e) (w 0x4cc05d87c89033 0xe741cd83f291bf 0x16141a9888c8737 0x1f263e4876f0ee2)) (q (w 0x19b435384770199 0x95c05582810d3a 0x6c446f81310266 0xaa40d382370406) (w 0xebc1d984fa84af 0x1bc405e847c8cdb 0x237e36b86a90caa 0x15e411383470c4d)))) (q (q (q (w 0x1a8c38689610502 0xe7c36985ab0d76 0x25c425384f70d52 0x133422782570cda) (w 0x197a12bc4a108a6 0xd404f83b502c6 0xd605581b1029a 0x2ac01a866d0ced)) (q (w 0x17413f81310266 0x132c22984a104ae 0x104201ac44f099a 0x11f2056c455015a) (w 0x13a42bc8399073a 0x1b6c09780ad0b6e 0x1140458232829b 0x258c071800b03e2))) (q (q (w 0x1dbc38d833901aa 0xc240a680ed05c2 0x1b7431486250682 0x1a7434d83010bf2) (w 0x8dc101828112ee 0x9ec0fd8123034e 0x11612e829f0bc2 0xb82071c23b12cd)) (q (w 0x53614f85e1023a 0x1a7418580af0ca5 0xd720f8c28112ee 0xd1c35b82578d86) (w 0x4a409381f1044e 0x74c103805b00aa 0x16c43148341029a 0x13dc27d85b30b56))))) (q (q (q (q (w 0x2204022866d01c6 0x9740c78193032e 0x1a441e680fe808b 0x1b6c05686290c4a) (w 0x4cc34d85f90156 0x80c14089770262 0x2b612e82a9046e 0xf342bc88190e0d)) (q (w 0x13ec2d586950c4a 0x25a405684a709ee 0x2b622784d304ba 0x4cc07fc0bb0fd9) (w 0xd402280ad00ba 0x113c000846d0eaa 0x3cc0778652806b 0xa04098869d008b))) (q (q (w 0x2b611b82030362 0x16cc34a89131325 0x19b44b884f709f6 0x58c043412992ca) (w 0x1994049809f076a 0x3bc329864f0cd2 0x2b4098813301e6 0x4a411b82030362)) (q (w 0x133426584530942 0x80c4a282d0810f 0x8dc140869f03fa 0x6c4140869d008a) (w 0x95c3834045846e 0x1b1c1ae40938af2 0x24c1ce847d0de2 0xb3c100812f0de6)))) (q (q (q (w 0x49c16482068127 0x16ac31486250126 0x129c27b84fb0b66 0x65c022866d01c6) (w 0x116227893d0326 0x189438483cd0af1 0x3bc2d586950caa 0x129c27b84fb12ca)) (q (w 0x24f44b480ad0dc6 0x1ba44ba89268127 0x1a8437c86c90e1e 0x208204fc3ab03fa) (w 0x27c10381290592 0xfbc09880f301de 0x114269809300ba 0xaa401a893d010e))) (q (q (w 0x1c0a01ac44f0002 0x332022c9810d32 0x17e4314408788e2 0x27e31d87708127) (w 0xd435780ad8ede 0x186c15a88e0819b 0x1f243b787710bf6 0x38e05687550bc2)) (q (w 0x21c1cf84770ccd 0x3cc1ac80050ce2 0x113c098813301de 0x38e23680e2810f) (w 0x69c07181670609 0x3fe07f812c81c7 0x13e2093c0ad0d55 0x4b42d9829b1312)))))) (q (q (q (q (q (w 0x53633689651326 0x1c0c18686b50659 0x115c11d8981008a 0x4a437980c308b2) (w 0x964099866d010e 0x53410382c70592 0x262427d4045889e 0x259432a86fd1302)) (q (w 0x4cc0a680ef0cda 0x260437f847c810f 0xe7404386f30186 0x19b41548133008a) (w 0x89c0424045889e 0x16cc165825b0692 0x1be435d898109ee 0x16c02e8201000a))) (q (q (w 0x19b40a680ef008a 0x334071812712ca 0xd60008035089e 0x1892022c4e9002d) (w 0x12842698085879a 0x156411c860c810f 0x38e209892a819b 0x1832093c60709e5)) (q (w 0xa4005412990f2 0x156442e80cc829b 0xd423c8950819b 0x109a000c00108da) (w 0xd622287b9100e 0x222a0b1c0ed0826 0x43b4416780aa 0x7c600982068003)))) (q (q (q (w 0x1cfc07380d50235 0x15f431b411b8326 0x80626188ae83fb 0x80e0d8805b0415) (w 0x1d1a12bc1ff059d 0x178401a40e381c6 0x1fb201ac7550826 0xd408f8117125a)) (q (w 0xc9a01ac46d0eaa 0x6ac09381290606 0x1436a82050d62 0x3bc16282c9130e) (w 0x1e52002c20302ce 0x1f6422080e3092e 0x4b41c080ed000a 0x109c05d80d90016))) (q (q (w 0x11b415484130f72 0x113c23a846f08f2 0x3b425d8440800b 0x2c0968381074e) (w 0x24d421380bb01b2 0x1b5c1e384130f72 0x113c0b3876f0caa 0x25442388477125e)) (q (w 0x113c01a8203000a 0x116a002c46d0002 0xd6099820b0176 0x11b4071c19312a1) (w 0x24144b14005800a 0x9761a086288253 0x134407684970881 0x2c1c0844f025a))))) (q (q (q (q (w 0x1ee421380bb01b2 0x48c01a42c58826 0x14162403583f6 0xa342d240e381c6) (w 0xb1e2508628858b 0x66c07383171249 0x438d873912a6 0x13441e5829d07da)) (q (w 0xc16227800509aa 0x1a9c192845d0105 0xaa4182895d12a6 0xa7402e83f30dc2) (w 0x1426a84d10796 0xc5c01a4083889e 0xa7426883cb12a6 0x4041844f09aa))) (q (q (w 0x248c2204035800a 0x12141d387b906f2 0x125c3b78413091e 0x14071844f09a2) (w 0x1e6c1d34035806a 0x10a41de84948107 0xcdc2b387f2860b 0x121c24880828613)) (q (w 0x20e44087710826 0x258c1a588131211 0x2641fe83170316 0x1dbc1d387b50982) (w 0x124c07384870922 0xb120c5c11d03f6 0x48c0c542c58ae2 0x65c38d8881031e)))) (q (q (q (w 0xc2e14382328317 0x8bc4b18909048a 0xe9c3da83fd062e 0x39c24384910ede) (w 0x62c17e81fb0926 0x40fd81230106 0x22040c780e3000a 0x601a81970e36)) (q (w 0x21da002c3fd0149 0x58c07f40358ae2 0x38e31d87cc8107 0x20a000c0010ed1) (w 0x1c042ad4083889e 0x1c3c2bc40ff8da6 0x1e142ee808282c7 0x20e00085310a5e))) (q (q (w 0x11b42098889087d 0xdfc2ee844f0106 0x4298852f0f0a 0x600085310236) (w 0x20e2c081f30a3d 0x1d9208dc63b0611 0x172c21340018002 0x8be2e086368317)) (q (w 0x17841c0811f0889 0x6000876c8613 0x13e2193c5ff0c39 0xd7c214432d89d2) (w 0xe76209897e8733 0xe9a1dac5710c49 0x11661fb84118802 0x186222dc5ff0c31))))))) (q (q (q (q (q (q (w 0x117611988590ace 0x132e31685c10a39 0xfa2279c35711e9 0xfc426a46078c7e) (w 0x197e23c84d08c33 0x5d615f802302e9 0x10fa332c4130f71 0x260a334c3790982)) (q (w 0x22bc222846706be 0x36408a80b90852 0xe5205cc4130546 0x1994005446780c6) (w 0x104c40a85d30172 0x9d40fb40b98ba6 0xe5213ac5230a3a 0xe32338c0630812))) (q (q (w 0x200fc395003e 0x36421440018172 0x174c2a685ea8173 0x1a4648182ba8cef) (w 0x189234ac54d0bc9 0x160c433469b8be2 0x159424787ae8d3b 0xa1c04b80a48d3f)) (q (w 0x16141ab862e8d43 0x1aae1a888cc8d4f 0x1abe073832f0575 0x1ad62e7863f0bc9) (w 0xafa000c0010ec9 0x19d426946c38846 0x1b1e0f082ce8ceb 0x1a5c349865b1216)))) (q (q (q (w 0xf341e485108db7 0x2a33ac6750dbb 0x29c05480950112 0x184035800a8dc7) (w 0x1ba60f382d880d7 0x6da37cc4b9087d 0x6404841b7847e 0x24200cc0a5014e)) (q (w 0x92401083c302e2 0xe1a010c0a3014e 0x41c005409187c2 0x192430b40a38202) (w 0xf0e2af861682e3 0x235a37ec317107d 0x7444846ff8082 0x1c1e31f85ec8e07))) (q (q (w 0x17aa3e4c0670015 0x41c0a047cd8a92 0x201e1b388e88fb3 0x2a240cc87d039d) (w 0x146428f483f8116 0x13ac27f485d8a3a 0x21e627584fc90ef 0xf62444c4130889)) (q (w 0xdfc1c643d387a6 0x222e1b2842487b3 0x13922d4c4050b51 0x13ac2e648cd880a) (w 0x23861b3842491af 0x4b2474c19309a9 0x18ca47ac193018a 0xc8c41745858b0a))))) (q (q (q (q (w 0x3941b3842c9207 0x7f62eb81fc920b 0x1624484c37b0a39 0x15f431649138bae) (w 0xc1c4ab49218bae 0x1ece20987b2860f 0x4ec09e807b05f1 0x208e3218822924b)) (q (w 0x10a2493c0710285 0x9440e5492d86ca 0x1fa62ee87e8925f 0x18ca4a2c37f0725) (w 0x1872319c583098a 0xc8c15749498926 0x17ec353494b818a 0x254e2e9844292a3))) (q (q (w 0x1ad241dc19f1075 0x127c31449558a9a 0x259e29f886c92cb 0x109a4b4c2931295) (w 0x14fc4084305860a 0x192c2f6496d86fe 0x19042e785e492e3 0x25d60d184e48c83)) (q (w 0x25e621f804b0885 0x22b24bfc5d30826 0x10641d348ad8ba6 0x2044222844107ba) (w 0x10402485d3072a 0x12422248118a46 0x1ad629c86b49303 0x23ba4c2c19d09c1)))) (q (q (q (w 0x16e42de861b056a 0xad624585e50bda 0x24d2477c5cf0d29 0xfdc1cb49878826) (w 0x11a42328426931f 0x264e26087f488d3 0x25224cac3830725 0x12c43fa49978aaa)) (q (w 0x2666209888a8963 0x266e07083650859 0x1fa24cec417084d 0x157c22d499f8826) (w 0x2686076813a88b7 0x137a4d1c4171259 0x12dc4ba49a5896a 0x269e2a085ea92eb))) (q (q (w 0x9d220dc41b0fd1 0x14fc1bf85d31022 0x26a603d87129023 0x236201808d0151) (w 0x21e2201c63b12a1 0xd941c6487986ca 0xde41fb854512a3 0x264010883a9357)) (q (w 0x1e6e209879a8043 0x110a4d6c34105c1 0x12ec22149af8832 0x37c09f49b18832) (w 0x26d62e384fc9367 0x171c280892f09f9 0x26de2028396925f 0x5024dcc0d31345)))))) (q (q (q (q (q (w 0x9924ddc10d00ce 0x192440042658912 0x157c31d8616937b 0x98c2bd49bf8bf6) (w 0x17a631c85e88af7 0x1e9a4e0c07b072d 0x34415e47a78baa 0x26a409f40d18386)) (q (w 0x176c1aa82e09353 0x271617182ba9387 0x1efa4e3c06d071d 0x1a724e4c75501ee) (w 0x1a7632183a107f6 0x24424e5c7a3059d 0x8cc434832f069e 0x21a61468287065f))) (q (q (w 0xae60e182a10571 0xccc2c082850b41 0xa1411049118c3e 0x177c16c49cd83d2) (w 0xecc229839e939f 0x15f42eb85248767 0xd0c1a2880288a7 0xa601481ca93a3)) (q (w 0x78a4e9c3390e71 0x2756288851504c6 0xc9a1fcc3f910c1 0x1972193c2330666) (w 0xb32430c41701b2 0x8ca4ebc0f70f46 0x186c30b8255061e 0x176420c86f884ab)))) (q (q (q (w 0x2766190860e8df3 0x18423f8c4890fe1 0x276e19082ad047e 0x3ec167803b0871) (w 0x277e1e4837693bb 0x86a432c0e910c9 0xd4416b49e184da 0xb8c14f886493c7)) (q (w 0x1aae2ef86aa90cb 0x10da4f2c4131259 0x17409947eb8fd6 0xad632482b493cf) (w 0x27a62be85d71119 0x23b236ac6a90da9 0x18924f5c5eb0b7e 0x4ca4f6c5f1093e))) (q (q (w 0xbac2f549ef8322 0xc5c40f49f18baa 0x22e605d88b8903f 0x1342141c283117d) (w 0xeac23e49f3893e 0xf242d6885e93eb 0xa9446749f7810e 0x20a446487ea919f)) (q (w 0xb5c16c80ed0b92 0x27e624f85df0892 0x1fea20dc1050835 0x104c4a949fb891a) (w 0x27a631d89e892a7 0x22ea2f4c5cf0bd1 0x14ac47348bb85c6 0x21762e8885c91cf))))) (q (q (q (q (w 0x3424e6c53d1399 0xbcc4f540d185de 0xcfe2fd833e93d7 0x243a4fec52b094d) (w 0x14b4196490f8a5a 0x33611b80cc93ff 0x244211bc19b0dc5 0x16ec29246e38a7a)) (q (w 0xa8c06845218a42 0xa761d5829c81a3 0x149629785310f09 0x1e163a780690015) (w 0x202a488c1af0ff9 0x202e24980e70f52 0xc0c055801710ad 0x81415882ad04b6))) (q (q (w 0x76c149884b059e 0x81411c82ac84b7 0x96e0ed829304b6 0xa4c12d800d0561) (w 0x76c296825b840e 0xd72500c1af09d2 0xac2501c6d70d8a 0x1541034a05836a)) (q (w 0x100c47e4a0783ba 0x127c3b885cf0236 0x76c1674403892e 0x1b9e37387009413) (w 0x272a1dfc3bf0c3d 0x17942e8876b03b6 0x1d9c22584030e92 0xfa43b280f7056a)))) (q (q (q (w 0x153417387550e56 0xad632287f70c8a 0x153415a82f30bd9 0x3c421c42b58c8a) (w 0x176c4c842e7881e 0x100e07b812e85e7 0x26462fd85db0b99 0x282e2b383370c3d)) (q (w 0x4cc09880ab1311 0x283e0788436941b 0xb3a508c82d084d 0x272a509c0f90536) (w 0x20644764a1581ee 0x112421b481981c2 0x13d411f855c91db 0x271250bc5b109f2))) (q (q (w 0x10c22049c5853e 0xd9c4e34a19807e 0x17dc2518624938f 0x1e7e3cf86269437) (w 0xbca368c6d106ed 0x171c215463d8c7a 0x134c1d584d0943b 0x196c34581e48757)) (q (w 0x1d6c295875c8d17 0x1bc635486f08ebb 0x15044f849f593ea 0xb740f3823293e3) (w 0x287e2dc85c50bfe 0x288612882450b45 0x288e02f864f0cc1 0x6e60dc865b0d09))))))))) (q (q (q (q (q (q (q (q (w 0x78e349868903c5 0x212a342c44910bd 0x5ea512c1df068a 0xefa0bfc17902fe) (w 0x6bc15843bd877a 0x88400e821a877f 0x262e088898a944f 0xab415780130371)) (q (w 0x3f632980fc8373 0x8c611682310679 0x1b5a514c2e310e9 0x10b2515c49d0932) (w 0xb32516c36701be 0x1e52517c29301ee 0x34c09e4a31893e 0x50405881429467))) (q (q (w 0x249e06f8926946b 0x50a51bc0bf1311 0xdbc2904a3981be 0x1b461ac86d09477) (w 0x221a51ec5f10c15 0x149c443c2e106de 0x16d44424a3f8bbe 0xa427e4a41859e)) (q (w 0x103c2db402989fe 0x291607c84369487 0x291e08280d3027d 0x2a524c48d09bd) (w 0x10ea013c0270166 0xb9440c4a4b893e 0x220c1654819853e 0x3dc48d88848597)))) (q (q (q (w 0x2346468842a9237 0x293611e824109ed 0x231e1b980fb118d 0x18324c0c04d1301) (w 0x11bc4624a4f8be2 0x294e0d782ac94a3 0x1b6a52ac1a70565 0x1b6252bc0c7017e)) (q (w 0x6dc27a4a5986b2 0x2fc42a41b789f2 0x297614a82ac94b7 0x128625085730c49) (w 0x22922f3c48d0bcd 0x229620b82a70226 0x297e0ee837311cd 0x1a62530c01309f1))) (q (q (w 0x76432a4a6384c6 0x3d41ac4a658d26 0xc6c3064a6781e2 0x11e43284a698bea) (w 0xcc0188a408ca3 0x1a3c3434a6b81ee 0x39441a4a6d83ca 0x29be0e982d0906b)) (q (w 0x144a09cc7130271 0x11d430c47138b56 0x29c624c839e8c33 0x231a539c0fb0ca9) (w 0x99c28948c783c2 0x13a412d4a7584be 0x11c0c3425b835e 0xcc01d8208808f))))) (q (q (q (q (w 0x12dc31e420986ee 0xd641b984388c7b 0xf4434d4a7794ce 0xf9404a838694f3) (w 0x27a253dc391014e 0x18f43b84a7d86aa 0x81a31ec7670eaa 0x18c11b4a7f8076)) (q (w 0xa7c4e14a818016 0x1dc24e1c7550ee2 0x1ac2541c75505e6 0x8e4115c32b0456) (w 0x1ac614c86968657 0xb6a542c1f50a45 0x2a1e2dc85ef04ba 0x82a0f8c00d03e1))) (q (q (w 0x114a544c00d0026 0x9f43494a8b8a76 0x2a3e2fb839e951b 0x1bb415982410ab9) (w 0x6a4340455d835e 0x18a2340c1af0526 0x2a32548c5f90606 0x15142824a8d84fe)) (q (w 0xc6c52e4a938abe 0x2a562d7860a94bb 0x200418b8a5511f5 0xcc53f48fb8abe) (w 0xdc017820694ab 0x1d9a01bca550872 0xbcc3aa4a558c92 0x29fe07c80ae85e7)))) (q (q (q (w 0x13f254bc1db0a2d 0x3e448a4a998a66 0xdde0ed8376922b 0x3f254cc4eb1531) (w 0x17d44ab4a9b8156 0x255e08c82d68beb 0xe3254ec33901c5 0x158c2824a9f8a86)) (q (w 0x23f20dfc547037e 0xd5c2c245638d4e 0xaec550c8590b0b 0x17ec08d85630b7e) (w 0x2a8e00b89d48ac7 0x1412552c0890055 0x158a553c5470abe 0x15442d445638c76))) (q (q (w 0x18ec55080e29553 0x1ba640e86e881c7 0x8ca028c0510261 0x8ca550c2850516) (w 0x5ec0bb808b029e 0x70c514414f8666 0xd441a5823282ef 0x12f426283a68697)) (q (w 0x2ab6126861e9557 0x2abe20285510b4d 0x14f42be828b0b41 0x234e46982329563) (w 0x97c0f24ab38666 0x2a48aca13122a 0x44c0054ab58162 0xd4416b8ab78232)))))) (q (q (q (q (q (w 0x22ec4e2885903ce 0x255e0f589569177 0x79c05983150465 0x287c4ab82d70016) (w 0x28a434881bb0696 0x206a18ac8bb053e 0xc5419b88590696 0x8842a381d0862b)) (q (w 0x464005481b8432 0x4240d0813c9177 0x251e120894692af 0x160428f4a1f84ce) (w 0x2ae607b812c9453 0x8ca030c0610141 0x21fc11940a18ada 0x9ac42c82b911b6))) (q (q (w 0x25c215cc21f0446 0x195451548db8a9e 0xae60e182b89577 0x269a55ec6450bd9) (w 0x6ec11949a78ba2 0xa8615d82c10542 0x10ea030c28900c1 0x12c023428986e2)) (q (w 0x12e27988fc808f 0xae403780650015 0x1412068c0d10a8e 0x12ca15cc56106c2) (w 0xf6c1c342c18956 0x1482259c393072e 0x16ec28044f38ae2 0x1456018851491fb)))) (q (q (q (w 0x253a0fcc26b03f1 0x28bc4a7c2cf04be 0x2b061a882e0957f 0x261246dc2f511b5) (w 0xbd43ee4985896e 0xdcc1b888549587 0x2b162e4852690ab 0x2232279c36f09e5)) (q (w 0xd5e2eb858b06ae 0x22522c5c05714cd 0x28a4119488d80ae 0xd2c17085c9054a) (w 0x8f41154a298bbe 0x29ea563c3030457 0xccc30d4a7b80f2 0x1a060d686809593))) (q (q (w 0x1bba565c27b0415 0x2032566c61f0aaa 0x18be2fd862f07ce 0x279a406c19710e1) (w 0x207c3764871832e 0x15fc290481f8566 0xa0e03c8282959f 0x140215ac2b50ea1)) (q (w 0x27ba0e4c3690392 0x15fc1d3436980ba 0xef446a85a10bfa 0xa427e824d048a) (w 0x1dac2af84eb09fe 0x7ec298852f0ed2 0xdec56743bd8a52 0x14062b38ab089ff))))) (q (q (q (q (w 0x8ca2b5c3610ad5 0x20c30f8ab18ace 0x2b3e30d85c10bfe 0x1682568c34f0465) (w 0x22fa2d0c567048e 0x15fc48448bf850e 0x233e46782329213 0x129a569c3f7074d)) (q (w 0x74c27944a78a5a 0x1f561a787d495ab 0x137243bc53310ed 0x1b0256bc3f5096a) (w 0x17fc0504ad98696 0x15b41a588ce8143 0x1a0415648cf8c3a 0x2b7602a813095b7))) (q (q (w 0xccc30d80a10c3d 0x2b7e187833c8143 0x21fa560c1f31581 0xab22b6c56d155a) (w 0x177c56041a98352 0xae62a282b890ff 0x262227fc53b09fd 0x6742f34aad875e)) (q (w 0x20e2ef80828bcf 0x100a484c53b1211 0x112c4354403889a 0xa6e14d8a7e90d7) (w 0x2a1a068c2ef01a1 0xc48a4a7f8b8a 0x124c0c582ba8007 0xa6a0c5c33901ce)))) (q (q (q (w 0x66c030429b881e 0xce619988ce80c3 0x1206256848109b9 0x186c30f85ff1561) (w 0x19c1ca461f8666 0x6b60d682b0919f 0x4e248ac571121d 0x4e6172829f0212)) (q (w 0x259a141c4090505 0x173c3eb4a878c8a 0xa8642c82a08b9f 0x1f5e08d881d13d1) (w 0x217c1658ad50c55 0xfd44d242cb893e 0x21dc126802887eb 0xe0c005402989d6))) (q (q (w 0x27a4280881c90ef 0x14ac3c645018c76 0xd0431549a58f12 0x14842e4857105c2) (w 0x10dc1b780ed0a46 0x217e24f85df10be 0xa82284c5090869 0x8ca150c07b139a)) (q (w 0xb6248ec859123a 0x185448e81e713c2 0x70c28288fd0c26 0x5dc19b82e3053e) (w 0x18561af83a68c27 0xac240fc1af103d 0x3c409649cd852e 0x228e20b88a293c3))))))) (q (q (q (q (q (q (w 0x10d2558c0f50259 0x1b3c36989df08aa 0x157c01489bc88ab 0x172c35540298a66) (w 0x125c24f8a828a67 0x2244012842c8d57 0x2a1c3b6436d86da 0x2a0e24f8a7e937b)) (q (w 0x1c562fd87150f5d 0x1aae22486ab09a1 0x2b6427585370ad9 0x4b4076881f0ed2) (w 0x178c3a882ff077a 0x26f422486ab08da 0x1dc22b6c7550e92 0x7cc1ab835113f2))) (q (q (w 0x124c40f87690142 0x1d4417f83bd1102 0x15b43aa87490bc6 0x55c0c440a1937a) (w 0x1344076849705b6 0x2641d34157825a 0x55c0d2818d0313 0x4b407685df0992)) (q (w 0x1dc20abc4d1092e 0x127c0ab818d86aa 0x13442478493090a 0x11242f182ff08da) (w 0x17142b3894882af 0x177c36082db0676 0x1f9a1a8c5e305fe 0x18722b6c5c51506)))) (q (q (q (w 0x1aae56c83330ace 0xc5c360c2af0ea1 0xa442e285670c3a 0x259216dc5df05b6) (w 0xc5c36080ad0b5e 0xd042b685670c3a 0x18140ab8ad905b6 0x112409680ed0142)) (q (w 0x2864de85e305fe 0x2b20abca830d55 0x16b434242db893e 0x134c2b6c3c9010e) (w 0x28605087548d57 0x8b41aa81570ee1 0x124c17f8ad906a2 0x14cc21543518bc6))) (q (q (w 0x3940bd83670666 0x464089800b0112 0x220438d849306a2 0x65c0c785e305fe) (w 0x2863aa80a1137a 0x1caa07ec03701f9 0x14c437640a18142 0x207c01487688227)) (q (w 0x29543b383bd0916 0xa63a889bd0142 0x22604480e502f5 0x2112014c0290e91) (w 0x1db2050c4eb0a6e 0x9440e8435193e2 0xa20e8c21b144e 0x123c1d3435186a2))))) (q (q (q (q (w 0x8ca299c485077b 0x1504436426d84da 0xa41a8875f0c8a 0x1fec0c087ca86a3) (w 0x124c44084d08303 0x1dc4567849f08da 0x14042ef844d0ece 0x1dc4426885e8a83)) (q (w 0xc5c22687510ece 0x15060f685010a82 0x123c1d3818d0c5d 0x22420c6c621090a) (w 0x221a0e2c4eb038a 0xd042b8852104f2 0x217c2d687970c4a 0x27c13cc5df093e))) (q (q (w 0x15043b3844d03da 0x14822a0c02906a2 0xdbc10e84e30b2a 0x1e8c21c804f092e) (w 0x1682271c5b5025e 0x177c51482e1006a 0x4b40c784e2806b 0x16bc0d3803501da)) (q (w 0xc5c15782b30522 0x7b42ef8649159e 0x113424584c90c7a 0x150401483510ea2) (w 0xd42a18028806b 0x10342fb845e8053 0xc7c34b40358946 0x170c0b843518632)))) (q (q (q (w 0x1d520b8c565126a 0x19e40a440298052 0xa6014872a8293 0x138e0f6853d04f1) (w 0x273a2a0c295055d 0x15c41a085270b92 0x10ec3f5879706de 0x246a293c5df086e)) (q (w 0x3dc3cf85711476 0x159607b8a6f089a 0x29b22cac40f0d15 0x97c535823d0606) (w 0x28bc1678403105e 0x113407b82930ffa 0x17de56a87ea8b43 0x1682317c86b1396))) (q (q (w 0x3dc14987fd04ae 0xa428384030ea2 0x95e06b88968053 0x272c21b83450b29) (w 0x1faa2cac0f713ae 0x3dc31744f389e6 0xa43b6462f893e 0xb2a014c72b150e)) (q (w 0x20a2165c49f0f2e 0x18f607d82cf0076 0x1cda324c4931591 0x7a60f681e90c3e) (w 0x1f2a360c19d0e71 0x1ebe24b879f8916 0x20c3f3c5c7084d 0x1cf4249853d0c3e)))))) (q (q (q (q (q (w 0x2ec3d780838eb2 0x28fa3d7c029018a 0x17042e285ef076a 0x10ea12ec5ef04ba) (w 0x159c51480ed09e6 0x1d0c226825d0c2e 0x6743fd43b58e6e 0x7a41da84f38916)) (q (w 0xa4062848b0a7a 0xa406280bb0106 0xdac1d340838f5e 0x60c0fa82d686d7) (w 0x1f2c3fd87050302 0x187a0c0c48b0e6e 0x13cc0c0418383e6 0xa405d80c505fe))) (q (q (w 0x9e2041c0830ece 0xa140e8418183da 0x1b8c30f81e90abe 0x14f439b82fb0926) (w 0xa4062853d0302 0x2b620e8c0830896 0x149c30d80ed0676 0x127c225818304ba)) (q (w 0xbfc39c84930eaa 0x20c01480c503a2 0x138c3aa408394aa 0x3b40ab41838896) (w 0x2acc1248a8082af 0x10240bd82570112 0xccc249871b1252 0x7440ab880c83a3)))) (q (q (q (w 0x1ce43a484930896 0x2ec29d827903e6 0x60c3aa844b018a 0xa4041818305fe) (w 0x55e07a8adc8107 0x1fac1e8840d12f5 0x1134414880d086e 0x20c3a84183893e)) (q (w 0xb4382876683a3 0x7ec29e868b0c5e 0x295427941e98a0e 0xf4410441f38ece) (w 0x18bc41487eb0a52 0x1a5c11c81f3093e 0x194c32d82ad0d96 0x7a43a481d90d02))) (q (q (w 0xb3c1a283430e72 0x3dc283844d145e 0x31c05f876d0526 0xa43a880bb018a) (w 0xec21d41d183a2 0x76607b89cb0b2a 0x19220e8ca8703a1 0x1dc20f4c5fb06ae)) (q (w 0x1dc20f9c1d114fa 0x7a439b420983a2 0x18ec4f48341145e 0x7cc01480c50412) (w 0x12f426283bc8053 0x27a449086a704aa 0x1d4c2eb85fb0c76 0x10da0f4c02903a2))))) (q (q (q (q (w 0x82625181f3881a 0x8e6327866b0195 0x1caa124c40f1489 0x24241d3425d83d2) (w 0x2a6c20784368667 0x754425433b8472 0x232421a4357868a 0x2a1dac7970c56)) (q (w 0xf7c1d343bd81be 0x3ec49f43b7876e 0x138e18b86f487bf 0x6bc37a88b90565) (w 0x58e34c816289e7 0xd4406080c90cb5 0x185e1498a528b2b 0x24b2040c0810485))) (q (q (w 0x157c1b28545136a 0x18ae0648a048487 0x193e15982971311 0x19ae24284150849) (w 0x2822353c1090fb5 0x55419e46cb8526 0x121423587150c36 0x18cc31883a70b7a)) (q (w 0x1a7c55585850c92 0xfdc2d241558bf6 0x159c2c187f3048e 0xd3c2428233074e) (w 0x2aac2c2815504aa 0x55634f85fb0552 0x10a42de85cb05b1 0x172e0c98ab88acf)))) (q (q (q (w 0x2342324c0f70d95 0x167a371c40b0b62 0x3dc40647058a8a 0x71c36185028e2b) (w 0xe9c1a78632838f 0x9644bb434f88ba 0x11761ad86ee84b3 0xd5c3fe83df0b29)) (q (w 0x2ec47d45038526 0x12ac49046c38856 0x20613f80808957 0x1c2213fc4c50b09) (w 0x2c407546ef8d12 0xffe1ff84dc8e13 0x247226ec0f70261 0x76c12d47539416))) (q (q (w 0x1ebe1a1869684b7 0x9fe319827f15a1 0x92411c832b1511 0x127c1ab85031522) (w 0x62195c29307be 0x1352281c22d050e 0x67c09c447788ee 0x30c533413981c2)) (q (w 0x4ec20b87c88fb7 0x15c1ac47f3884e 0x2784558839f12f6 0xeac48c80c50266) (w 0x2b32426c49f09a6 0xeac268898908da 0x5560aa877090bf 0x2ac42f898909c5)))))))) (q (q (q (q (q (q (q (w 0x2ec37188ed006e 0xeac268846d103e 0x1d42271c1af0a62 0x2aac071485f82aa) (w 0x16141a7486d8d3e 0x17ec43684851556 0x217c3b8834f8d3e 0x48c0e8876a8b0b)) (q (w 0x96c4888a530656 0xaa429886050526 0x28b43f9432b835e 0x3b4092872b0fe7) (w 0x207c05d86e311da 0x1b8e0c781af0a62 0x1c6c08480770041 0xe9c1f681950e56))) (q (q (w 0x123c26787391102 0x1b8c2368493090a 0x138c0c7832b0eaa 0x3dc0c14021893e) (w 0x28b405187f28657 0x6c427486d089c7 0x1a1427d84f507de 0x102c1ad85550e36)) (q (w 0x10b43d5883b005a 0x38405189010f8a 0xcac236872b145a 0x9241d584d309a2) (w 0x271a195c531093e 0x3b4051882906de 0xfbe07084091076 0x22040ca872b0e36)))) (q (q (q (w 0x1d4440587390656 0xcae3a48021093e 0x21c2040c1ab0101 0x25ec1cf84f58fb6) (w 0x28b440c44fb8cea 0x1dac27484fa8ceb 0x1cac0c180ed10fe 0x246423687530cea)) (q (w 0x14c41d584d309a2 0xcac3aa829f093e 0x843a8880b0e72 0x4e438d44fb8e92) (w 0x13ec44081950e56 0x1d443aa880b0e72 0x16143a480210656 0x138a010c7670ed2))) (q (q (w 0x124c27141398332 0x11243b3432b81ba 0xd0c56d40218042 0x13ee14983df0492) (w 0xf0c2e183650d85 0x16941fe836a8d87 0x1c6c07082870856 0xa1e44081950e56)) (q (w 0xa1c26983ed0e09 0x1d44405875313a6 0x17f431285710d86 0xf0c40085c30bde) (w 0x11242c2849f0abe 0xf7c0498680850f 0xa4c12484fb055a 0x29412980188127))))) (q (q (q (q (w 0x2b7c18881848033 0x42400c828d067a 0xaa418b80930eaa 0x8cc16286248033) (w 0x6446a845b0bde 0x1cac38d80990a06 0x1ce41d38881032a 0x124c224849f0abe)) (q (w 0x660c7848f090a 0x17042e281c70465 0x140c42c88d508b6 0xe9c0ca871b0132) (w 0xfb400c87510e72 0x123c26884cf031e 0xa1c2368493090a 0x161424f84490abe))) (q (q (w 0x663b380210e92 0x3f2010c0e10859 0xa4c14b87a30192 0x6bc52982b30b6a) (w 0x1da43a887391102 0x49400a80fc814b 0xacc2da82970f46 0x24c37a81af14a6)) (q (w 0xfb448f871a8127 0x1344267818f032a 0x1c9c0ca871681fb 0x71e4e98750830b) (w 0xe9a129c2490471 0x1dc1cb4287890a 0xb160278aca80ef 0x2a72188c88d0735)))) (q (q (q (w 0x3241d4433d8926 0x27fa1cdc55d0dea 0x1a141ac89df0362 0xd6c205802d0492) (w 0x843e289010eaa 0x28b41cd87510cea 0x134423687490a62 0x1b143698701073e)) (q (w 0x134c2b686d70d9a 0x2b424f83ab1232 0x132400c87690c0a 0x16ac4b940218892) (w 0x6ac1208a4d13fa 0x5942ae8329044a 0x1c0438680211522 0x134c2b686d30d66))) (q (q (w 0x127c48c83ab09a2 0x1d242988605015a 0x112426480190ed2 0x127c1f780a48043) (w 0x1d242988605015a 0x1c6c0ac84490ed2 0x132400c8021032a 0xeb4042896a805b)) (q (w 0xc7c1df81130b5e 0x2141f78750810b 0x5740ad84cf006a 0x65438d802d02c2) (w 0x1814056849f0042 0x132400c87690e92 0x6643f940218892 0x3b439c80dd0926)))))) (q (q (q (q (q (w 0x15b44fa840d086e 0x127c1d584d109a6 0x842248605015a 0x1ce2016c4c90032) (w 0x1bc423e40858656 0x44e0c78084814b 0x25ea010c021005a 0x15b41cf818309ea)) (q (w 0x64c48c83ab09a6 0xaca016c49f0892 0x5960d786f5155a 0xe9c2aa835f0789) (w 0x21c41f586670de6 0x5e40bf892902fa 0x39c4b1802302f6 0x1cac3b481c70ea2))) (q (q (w 0x27f2011c7390926 0x1dac18b8a7f132e 0x6bc041816505fe 0x3c43aa80230552) (w 0xdbc01c80ed01ee 0x286c34284370ae2 0x15b40528451081a 0xeac26884d307da)) (q (w 0x1ce4298849f0bc6 0x1da4010872b005a 0x1d2430280ad0892 0x4a2011c4c90032) (w 0x124c0e3875101ce 0x29fc4a440838e72 0x2c3aa85550232 0x95c044825b13fa)))) (q (q (q (w 0x74417f83170ed6 0x20c15481af0126 0x8c0c781970e36 0x1cac01687390926) (w 0x1da424f85310042 0x11242f18605015a 0x863a484c90032 0x8e0b0815f0565)) (q (w 0x6bc529864f0de9 0x22602d8a668107 0x1aaa049c05b1219 0x24bc21241298892) (w 0xd942a28165945a 0x11b4010899b0042 0x1814056849f09a2 0x5e622484c90032))) (q (q (w 0x168c1c881a70589 0xdbc1b285451526 0x103450d84350ae2 0x5e4395802d13ea) (w 0x4a426884d307da 0x18142af80ad093e 0x1d2401084c90032 0x99c2bc402d8892)) (q (w 0x16b43cb81798c4a 0xb416d83aa82f7 0x132400c84490c0a 0x157c43c876a805b) (w 0x1d2401685290a5e 0x3f41d3402d8042 0x24d40118245049e 0x171c3a881cb0e72))))) (q (q (q (q (w 0x69c01280e101ba 0x90c2af866b09fa 0x127c1b285451526 0x132400c8605015a) (w 0x66224802d0042 0xce430e816f0d41 0x102427e85c1143a 0xd943aa855f0a8a)) (q (w 0x19243b540238926 0xbf40c5825d0ea2 0x220438d80230586 0x643a4872b032e) (w 0xb40c780210bc6 0x5840af882e8033 0x27c2c24021899e 0x10344b78a168047))) (q (q (w 0xe541ad836f086a 0x1da403d8551072e 0x4a426983ab07da 0x112401180190c0a) (w 0x34c24287f28047 0xd7c00583a70146 0xe5c04c809506ce 0x65438d840900ea)) (q (w 0x1ec2a8832b0e72 0x8e00c8023031e 0xef2016c11b0ea1 0x1ec45889bb146a) (w 0x63c0fd87e30eaa 0x151c1b289c080eb 0x6426983ed013f 0x46e01180fd8892)))) (q (q (q (w 0x27c1f680210ea1 0x8c224801901a2 0x44c07e40218236 0x46a010c0230042) (w 0x8600c802100ea 0x552011c0f914e5 0x1d624f8605015a 0x2b624b863b05e5)) (q (w 0x196a068c63b02a9 0x20bc0ad83510536 0x8424f80d081fb 0x46e2e3856a8227) (w 0x1f043a880e10ac5 0x125c00c81fb0226 0x8424f87710042 0x34631080d08043))) (q (q (w 0x44e06380bf06b1 0x10ec1e4847111bd 0x55626984d10756 0x55451583f108ed) (w 0x1954329866300be 0x1d420aac00d017a 0x5540b0c739067a 0x1814096813114d6)) (q (w 0x5820aac0f703f6 0x34439581550326 0x55601080190892 0x1dc20b0c0210e55) (w 0x31c2d0416f893e 0xec1e8850f0da2 0x5f43f5877082fb 0x10ec124801903f6))))))) (q (q (q (q (q (q (w 0x7920bec0f70892 0xf44287817b0dde 0x640fd87710fd6 0x112421d803b086e) (w 0x275c4e5825f01ee 0x11240b080f702aa 0xe420aac15502de 0x21620b7c54b06ca)) (q (w 0xa7c17183370dd2 0xd94553417f8bb6 0xb8c0c541838386 0x71e06887508317) (w 0x1aec32986e50621 0x16dc14a83470d6e 0x99c28580f501e2 0x208450d88ed086a))) (q (q (w 0x21344fa840d08ae 0x13441d587710252 0x71c302844909a6 0x71e3a8815502c2) (w 0x71c010825d0ed5 0x1dc40aa80ac8043 0x2642010c021093e 0x5dc30d842109da)) (q (w 0xb8c14f817f0576 0x2b62fd863b0eaa 0x640aa80210a0e 0x71e0aa875482ef) (w 0x74617180ed0629 0x215402780c30255 0x103c2a8843b0442 0x79c061c44911da)))) (q (q (q (w 0xb8c19888591542 0x166430e412b83a2 0xa14550824b0bfe 0x36400581eb0186) (w 0x24640e8812b138a 0xb8c0b087710e72 0x64010818b10ca 0x1124268846d0756)) (q (w 0x1dc2061c177038e 0x64061849f015a 0x30e283802102aa 0x1dc2056c7d70159) (w 0x7443b581ed0a4e 0x30c0aa8449015a 0x2b6010801905c6 0x22ac0dd881d139d))) (q (q (w 0x7ec0bf88750ed6 0x71a095c29f05c6 0x4ac3b840ad815a 0x640e380ad093e) (w 0x86061802102aa 0xc9a056c18f0505 0x1ac11b80610b2e 0x187c07280d70016)) (q (w 0x124c14780ad029e 0x63c00c87390e36 0x58401081970326 0x100433583a68043) (w 0x1da404f836507ee 0x8429580190e56 0x1ae12e873080c3 0x26e41b288770725))))) (q (q (q (q (w 0x1a12056c1c500f6 0x1c341ca817b06de 0xeac1f6845500f6 0x4a431e84d309a2) (w 0xa4c0688771093e 0x18403587510eaa 0x8429480190892 0x11240be89ca80c3)) (q (w 0x1d5403a80d101ee 0xd3a030c0610ea2 0x60c3b4406b8c76 0x184010852b0032) (w 0x30e07082a080eb 0x7ec3f7876b0e56 0x4ae03a80610032 0x14a40a7c4490c5d))) (q (q (w 0x1d543b587710042 0x1d4030806b0256 0x1d617780c280c3 0x30e3b5852b0ed1) (w 0x19ac569412b8042 0x1cac1b2809f126a 0x14a41b284fd0b8e 0x64095855f0042)) (q (w 0xa3c2048a7a82ab 0x5540cb83650e36 0x14a400c842f0256 0x556030818f0042) (w 0x1a2c05d89a11395 0xd14042862b01fa 0x127c165863d0492 0x1da406882930ee2)))) (q (q (q (w 0x112412e807b0ea2 0x84294801903f6 0x5542838061031e 0x1d603a872a80c3) (w 0x97429480ad00c1 0x55400c802100ea 0x53c3aa40618eaa 0x48c0f4806b0ee2)) (q (w 0x84294815500c2 0xe9c08d893480c3 0x27c335839307b6 0x64095836500f6) (w 0x26fa035c0210a52 0x286a03ac63b031a 0x292042c40d0a12 0x4a426883ab109a))) (q (q (w 0xce204fc49f0892 0x220438d84930506 0x21404f818f032e 0x1cac03a8771093e) (w 0x16ec2e0876b0ea2 0x157c1b2861309fa 0x1124302806b0256 0x18401085290032)) (q (w 0x105c06c842680d7 0x11240c0877080eb 0x1ac28080210a52 0x5c200cc01900c2) (w 0x105443d40218916 0xe5c021838c80c3 0x21608c82e080d7 0xe9a04fc0190ecd)))))) (q (q (q (q (q (w 0x84202848115ae 0x27c00c8a550916 0x862268ab88033 0x27e07a83730875) (w 0x145a052c40f141d 0xe5a056c8bd0592 0x7d404240d1842a 0x3f60558238810b)) (q (w 0x46e1df859514a5 0x4a62fc83430c51 0x4ae1bf85430a45 0x26ca0a7c63f0d29) (w 0x14fc28e415580e2 0x10042c68a2082c3 0x29920b8c22d0742 0x11fc26f417783aa))) (q (q (w 0x1c443c3417b895a 0x16c421a417d8f02 0x250a0bfc6dd0796 0xa4c05f80c702ee) (w 0x60e0ef88e28303 0x1820c5c0190ec9 0x152c2824061890e 0x34096418d86ca)) (q (w 0x18641cf400d8262 0x102414680a8838b 0x13ac29a851c8153 0xc840d441c78ba2) (w 0x7460ca865e8353 0xe7a0f2c2530675 0x43a541e988de 0x896325896683db)))) (q (q (q (w 0x6ac253823b0409 0x8de1e788028357 0x4aa11cc48909cd 0x14fc13a412b8bba) (w 0x92e05d88ca8477 0x10a211dc5d10475 0x12344c240df81be 0x20e4529424f8c86)) (q (w 0x31419182b284a7 0x24b41b2892e84af 0x97622c839684b7 0x1fc213ac44b0b95) (w 0x29c426842838826 0x2e620b80b88537 0x2fc063831b02ed 0xb3c3fe885b0352))) (q (q (w 0x155c4c441a98526 0xb164a782cc8543 0x109a06fc36701bd 0xdbc3e142c9890e) (w 0x153445642cb8ae2 0x9405a800a85b7 0xe841d2849485c3 0xbce2a4895085df)) (q (w 0x13841fd847f074d 0xc4611c87a109ca 0x1a5206dc0db0275 0x1e843e543158c8a) (w 0x122c2f285bd126a 0xc9e00380ea862f 0xca63f8891510cd 0xdac195c5611531))))) (q (q (q (q (w 0xce622784d48663 0x2b4a19dc38b0859 0x65c26a433d8772 0x5e00b86c6869f) (w 0xd464cc89ab0a65 0x26321b5c40712e9 0x261c49c438b8bb2 0x160c25f838a8723)) (q (w 0x5e60bc86288717 0xc0c3058a1f0d35 0xe6e2f887950f6a 0x5be034837d02dd) (w 0xea64bf8ab512a5 0x189a1d5c1930735 0xeac26843bd94ea 0x2a441a343ab889e))) (q (q (w 0x17c4314869b04ce 0xeaa1e1c6d30d7a 0x2419343c588f2 0x1094013846a864f) (w 0xfbe31d869e804f 0x18c412a827710a5 0x5fa12ac63b0bf6 0x27dc269417f8792)) (q (w 0x91c1364277893e 0x3c3fe4247861e 0x1cea136c895018e 0xd72187c72d018a) (w 0x16c4551435d8022 0x20ca1f8c43b086a 0xe1454243fd883a 0x177c04243858bbe)))) (q (q (q (w 0x10942438326810b 0xe9a203c4150852 0x204a205c47f0912 0x6840bd441d854a) (w 0xc0e181894682f7 0x1086019803110dd 0x1952215c0c513dd 0x24e049843582ae)) (q (w 0x1146473857b0f85 0x11563ca82670d35 0x5821ffc48907fd 0x112c38a41618ba2) (w 0x6ae29681aa88af 0x18ba22dc0bf1399 0x14ac3c344718896 0xd8419544778f16))) (q (q (w 0x190c30084aa8657 0x1206412886688fb 0xd2247c3fb07d5 0x128c0bc4493828a) (w 0x129e547870f073e 0xc84527823f10b5 0x81627882048957 0x231413383cd02c5)) (q (w 0x12fe3ca869b099e 0x269a270c0d71339 0xf3c53c44e785e2 0x5740af87b489e3) (w 0xf341e5869a82bb 0x15bc116858c82bf 0x85c4338aa907ce 0x10144b3860305e6)))))))))) (q (q (q (q (w 0x153c2f285bd0fe2 0x36e03880da85e7 0x5460a8848308d5 0xf3620a847f1115) (w 0x2a2235c50f0fd5 0x12f431840a98116 0x14ec1c344838c02 0xbe017842089eb)) (q (w 0x108642d85950ff9 0x13ee20a847f0f89 0x1baa280c29f104d 0x22409945038a56) (w 0x10144114089825a 0x15645268a4e8a13 0x1ed40ad839a8a17 0x1124237803509a2))) (q (q (w 0x127c22a4035893e 0xe6e531870e82b7 0x119a28bc6430f95 0x14fc1ec44678706) (w 0xa36146830a87b3 0xc2e2e38703125d 0x17c451e83030c1d 0x22e045889e8607)) (q (w 0x80229ac47911d1 0x182a100c5db023a 0x150e23a84cf075a 0x202102c1d50409) (w 0x21ca040c559149a 0x7c433343af875e 0x5600a8a0283e3 0x7922a3c1db11cd)))) (q (q (q (w 0xcc41d341e58c7a 0xcfe19f87508663 0xe9a2a4c8e10015 0x20dc213855d882a) (w 0x105430a456381ce 0x1f622b5c427085a 0x143c435456d80ce 0x15e607287b68a1f)) (q (w 0x242a0a8c4ad02a1 0x24f413444ad84da 0xd14130857503be 0x12e40a983d684c3) (w 0xc6c41741538c02 0x215435e80c70692 0x10341b885430da6 0x10dc05288290b5a))) (q (w 0x3dc16781df145e 0x6bc0d442698526 0x15ee278843a8353 0x11b4304845d0859) (w 0x8bb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(1,10847144930335655264275),(2,7637744768020833747084),(6,396334361072549893),(10,405366852517666837),(11,3837386691972967055367),(12,16979533911),(15,127557309087877),(16,4464503909244010176532),(17,1787976884513071108),(19,75566055071195379098886278),(20,76473081297118850762317849),(22,140204712501300),(23,396364599655473159),(26,38388007003771791018221620),(27,31435318328795581733175303),(34,468430992873545735),(35,999908529421893767),(37,1153061708849987756),(40,3246771085906328821767),(48,17114554525),(53,127557309071495),(58,14765432979),(59,1044949475913834641),(64,309516445619338729477898477585),(65,31435797894589808457883654),(66,1040435979809603719),(67,4686022487208985485344),(68,123615912074388515712081940),(69,7674624745370176069774),(70,7563957791726800871560),(72,1035950524204638342),(73,982950990770541594116064747538),(78,131401304367238),(79,3800452665933490757639),(80,15504023716),(81,10268893316),(82,423386749323124755),(84,779210707002597512),(86,272378244514519284621179871287),(92,13154820243),(97,126459139006569),(102,563007134804353069),(104,8560226106688281059493),(106,118209647976595),(109,720662262310944901),(111,14094114949),(113,1148557008100360373),(126,1033125767164584837124),(127,4021840617514677665836),(137,1842001386330562566),(141,30527332525346472761466886),(147,37782953708079925550268453),(148,69825297080375),(149,1040455773166313638),(156,120956816400532),(164,1769964135472398363),(166,108312969494662),(167,17114800374),(168,1126023616599310493),(169,77077138554231571340304516),(170,101165338640517),(171,3247018792682598375431),(173,572025878663061551),(174,572025874367619093),(175,69827377635407),(176,1121527164602958022),(177,4095636594410358423596),(178,70126147137333933349601433),(179,3246874677494522519559),(183,1031438677770051719),(184,9371990951015598104741),(186,4624854909797813294788254985568404),(187,17531453724441157293981700),(188,13503588686185123004494),(189,123709756670105),(190,1134981881210372192),(191,3837386686477556654159),(192,982941922646356913473246666773),(193,4058752127208975163439),(194,5756068777312087449624),(196,119860458823823),(197,16980295801),(198,129757741392036),(212,37782658352987170354176022),(213,463926289976598566),(214,238718270792957957),(219,722988418740655753939327975428),(220,247606143699950350403966746630),(223,125907236135081),(226,1010196854567806984129257668625),(227,1121527164602982598),(228,1044961022799421573),(232,4612122919274195165201),(236,2576118587844780141161545656901636),(241,17531416839961858464342022),(242,164712784385947514907569459098674322907140),(244,15053106167432971141196),(246,68916667739741308687400985),(248,257507245719818253582884552710),(249,423388398658183190),(252,1035927981732978822),(254,1148555359436914878),(256,17114521783),(257,3837377657284981891077),(258,3837170492802037260324),(260,572007186361409558),(263,833265998501306502),(274,16711999713),(277,4575067281746162917404),(279,9408947493957323702462),(280,103915929854108),(283,28715308972093318854197292),(284,140752589529248),(285,75264155684695099590377606),(289,16980418708),(291,12819341489),(292,423386749323370515),(293,13154099221),(295,17114603677),(297,4612140932571314167849),(298,1148557009710989532),(299,562979092895604761),(300,261235719375478800),(301,8560320673483221794948),(302,127557980160136),(304,572013781216280623),(306,15101173908),(308,171523084570013731905919343670389222318105),(310,3246874684091592286213),(314,3579060193705750372372),(315,4685909892270431789088),(316,574474000446755190729370959959),(319,140754602811564),(321,15101255885),(323,139103053660364),(324,3800452665933491200022),(326,12483698833),(333,1010188391902593233238929014816),(334,563007134804615245),(336,37782953708066727316832262),(346,16980582452),(348,15369609380),(352,140202833862860),(354,4648854256392002174998),(355,572024229395554366),(356,120410617389204),(357,1076469719328677989),(363,855785096552431766),(365,16980582615),(367,9076626847213997441172),(368,98417364869254),(371,396364600662237203),(375,1135030266232430748),(377,5192925808246298729413015441449129),(385,38388006873148707509223452),(386,9298167939327006572692),(387,441397847553171511),(388,118211594346631),(389,70126147096801536703266953),(391,7895909108658213396501),(392,17181712544),(393,76774980719648480066453646),(394,16980582646),(395,1153060609539768545),(403,810733705035423879),(404,348491019114991808151419662332848987627561),(405,15504023757),(406,468430992873914404),(407,1148517422460141725),(408,127008962724046),(409,1108012517094539468),(410,103915996954652),(412,4464548965584470278169),(413,120960306020489),(414,14832845009),(415,9408969982263881269300),(421,12819292332),(423,3579082729849251635217),(424,16980418775),(427,571987392802971689),(428,224851335888900),(430,178125984538633),(436,3246811620502199762961),(437,140754602958993),(438,1044961022799741061),(443,98530332310453589293457414),(450,8560329705974398378119),(453,140204712845519),(456,16980369623),(460,14094540948),(461,1652882090032988199),(462,15503966423),(463,224306412503116),(468,1121518367435563140),(469,314474553374898513670874497049),(471,68727664648261),(473,1837528577726980174),(474,4990044759106894469245882782638142),(475,131406270963909),(478,38387896273771601955930159),(479,454892702778335252),(481,314474552378742799696000426038),(482,314474553374898513668189954073),(486,15369773275),(489,314470018906910242585411444806),(491,118210855846020),(492,1121523315238371524),(495,391843407506776071),(500,140754200363223),(503,17114833101),(504,5963285946135070703064830202789928),(506,123709823770784),(508,1071978770998018193),(510,9076816019291618295955),(511,140752589668557),(513,4464503909243540373512),(515,986396082614501511),(517,15101305038),(520,14631444686),(525,127008022667411),(526,860288146155643045),(528,2029380564179484909574),(533,3246865663697728184328),(538,982950990770541594115796254724),(544,122060220711062),(547,123709488226454),(552,906210194384796718875747663942),(553,1148545463832068262),(554,69827377741871),(555,3579060193706555678737),(556,1786065),(557,29139474259987),(558,366468034397713200557186261033),(563,1044962121102794887),(564,14698111124),(565,314467903286725916983751401494),(568,70126220505421030774726681),(571,9298194966416557285481),(574,140203236532443),(576,77380550686333686760734917),(577,1153061708849963198),(583,8781663611061588770958),(585,698236568946338024480699547666),(592,572024229798355023),(595,15053115177380602298444),(597,572025875844210733),(598,119989134471436037181874199),(600,15101255815),(601,8560325195776425787526),(607,21104029974474776713881929517030129708),(613,633902378211985201893505482950),(622,3247018800379179769864),(624,14765236371),(625,120957017727124),(627,136904701288617),(632,69827377619015),(633,8117035822322813411369),(634,1049456374747553926),(637,123709756448921),(639,15503843494),(640,7932928714644005372054),(641,544994935452770372),(644,17114603673),(645,4686036001857030864941),(647,314470321470447071964445335577),(650,3837386691973973352455),(651,140202833854684),(652,1121523314164293729),(653,136901614051380),(656,1071984270166769830),(658,1035953266741813289),(659,4685692235692474026283569867579414),(665,16980353230),(666,4612122915975123410969),(672,32989308690452),(673,4612235510914550005837),(675,4464575992129365925929),(676,120960373112966),(686,14161658060),(689,120960104964253),(690,574473998380517170498087870489),(691,7231979461990696665236),(692,77380034150470326601253037),(693,14765637780),(694,101165808427143),(700,14094147717),(701,38388006882169653008392214),(709,15089828479207433445385),(714,2250741493063529701382),(720,299612320325443395514253123604),(724,1153051262550024368),(743,140204713124072),(755,123709488234653),(756,140204713124024),(762,563003834994483255),(763,4706090994732200541057700115832854),(769,123708347064456),(771,140204444549335),(779,454896551404675113),(780,4612122915974922108945),(789,454892702778236933),(793,140754602811582),(794,136904768676024),(798,36573585135079029607907335),(800,140204444549345),(804,3800421122591875735577),(808,4612122919274195165209),(810,218254266122244),(811,77380550686333686760472748),(812,213858904293420),(813,222652312633348),(814,7748447747163028619411),(815,4612122919274195189789),(818,14429888645),(820,135254360342735),(821,16980336836),(822,468429892825489444),(823,3252501),(824,127556637565063),(825,1112492474403037332),(827,16711868600),(828,3219739),(831,3318043),(833,3252517),(836,3252519),(837,30829305680793252013326340),(838,3350823),(839,216057927548972),(840,846777897163571333),(841,217707194990636),(842,17181909238),(843,222105241501740),(844,224854020571180),(845,69827377872990),(846,9408974512256620175567),(849,3350833),(850,213861052039244),(851,1148519072331514009),(852,220458121805900),(854,127008492937366),(855,828761849185288349),(856,1819484489450373164),(858,17114800359),(863,3350847),(864,15100813340),(869,463901001746030614),(870,3252551),(871,3318087),(873,222657145061452),(874,3320801288470640820242),(875,217709342736460),(876,1837518131762454546),(877,2089231806845254059076751080964100),(878,468430992672694351),(883,2990417),(885,486445941273698372),(886,3984965149811403989012),(891,127008693756039),(892,140202431144134),(893,13221642374),(894,121508719468666),(895,9076843046387410083975),(899,140204444549304),(900,6641530511650326749316),(901,15369633928),(904,15369773192),(905,554003234286264358),(942,8486529194685113376822),(962,9150242661430939549736),(969,3800466176732373336143),(970,69827377741886),(972,10268852361),(973,17114521807),(974,4612122919274195558432),(975,140754468741342),(976,15101321420),(978,86321663099012),(979,136904768413849),(980,16846127252),(982,34088551882774),(983,14905541203348301398060),(984,1148539965200285846),(985,17114521753),(986,69827377725500),(987,14094073989),(988,14094344325),(989,16845807749),(990,136901614051368),(991,101712878960664),(992,101715093651496),(993,495453140528439366),(995,17181909176),(996,84122438541444),(997,140752589668572),(998,136905708314808),(999,136904768807096),(1000,16711999672),(1001,4464548966684452061216),(1002,17114325164),(1006,140754199969961),(1007,1148519072331612310),(1008,1062975421309026473),(1010,101708449775640),(1011,15235514516),(1012,127008023134358),(1013,4685968442364189663254),(1014,14765711508),(1015,101716972601368),(1016,15101214925),(1018,14899929223),(1019,140754199945385),(1020,10805780508),(1021,140752589652128),(1022,30240126828564),(1023,16711606441),(1026,103366442524819),(1027,108313439436965),(1028,824242854582960260),(1030,3579064689608527888401),(1031,14832746653),(1032,9187519004480523124904),(1034,135254360342663),(1035,13758603411),(1037,455616342612931225477283119236),(1038,140200551833772),(1040,69825498669118),(1044,4464548966684451979286),(1045,563017030140600349),(1046,12147925126),(1047,32989040254996),(1048,562979093835186205),(1050,125908846616709),(1051,13758603412),(1052,68725651243059),(1053,84122707067025),(1054,127556502822921),(1055,62870636653085369849487496),(1056,828750302903738501),(1057,628941247698974383220416757902),(1058,127558718603428),(1059,127557107744904),(1060,15570935944),(1061,34088551882790),(1063,105007051849766),(1064,4095636601008770613294),(1066,31133160660864922755940356),(1067,2140029502323630850052),(1068,139100905971886),(1069,32989040255012),(1070,9187550532977523703905),(1072,99516138307731),(1073,3837377660034230853670),(1075,77380550686333686760734924),(1076,1148517422661345425),(1077,4685909891719534927897),(1080,3579064689608527872017),(1082,846777897297813668),(1083,127006948868228),(1086,828761849185280148),(1088,85768416796697),(1089,69825297104947),(1090,3247018815225137127449),(1092,135254360244374),(1093,15369732306),(1095,30240126844950),(1097,1121531562716225717),(1098,3246865665346995552261),(1100,563000534983155732),(1101,17249017982),(1102,572025878662783005),(1104,1126035161940942995),(1105,801727055402270867),(1106,12282208403),(1107,1148553160883421371),(1108,127005875298344),(1109,127004800630824),(1110,139104932921559),(1111,135254830145686),(1113,553994437119369286),(1114,1121531562716209305),(1115,76169374120719644240347284),(1117,100615448576132),(1119,936844940499099784),(1120,1121523316177813670),(1121,118210789040275),(1122,38387490413869084560539692),(1123,3837386686477556441095),(1126,140752589668512),(1127,1044949476048052359),(1129,66497856838297223301406868),(1131,9224480049372071608498),(1132,115461875736729),(1133,136904298537113),(1134,1013430327111630998),(1136,14765670533),(1138,1044962121102721159),(1139,544992186539229222),(1140,3579082729849251667993),(1141,127008694124680),(1143,17181958393),(1144,69827377872958),(1145,127008693616775),(1146,3579064696205866115094),(1147,140200014946457),(1148,1153061707843354796),(1150,1112516666678870180),(1151,16711950520),(1153,562980193548083220),(1154,14765236357),(1155,4612172464368527310884),(1156,135255434215631),(1157,1787959290313760772),(1159,495452590638030889),(1161,1148545463832297679),(1163,34088551653395),(1164,4685909893919765954589),(1165,3247018808627530489881),(1169,14429642884),(1170,74960116241685743234367636),(1171,101165808427141),(1172,10804756496),(1173,120960373399709),(1174,15369650324),(1175,70126147096801536703266948),(1176,3837386691973973729321),(1177,3837386693623241170985),(1178,16980263117),(1179,122609976590540),(1180,14967038156),(1181,16980304055),(1184,7674638256169058181253),(1186,1044962121572974728),(1189,562979093835128857),(1190,567488191557648428),(1193,136904097587350),(1194,2089209),(1195,1013411083510292628),(1196,118211393142934),(1197,68725651243067),(1198,68725651234845),(1199,9408965508355497582782),(1200,69827176046639),(1203,17181909223),(1204,562980193548083225),(1206,1121523315238346888),(1208,136904768757944),(1211,261235719509737488),(1212,1108007568553951367),(1213,405368501919383568),(1214,69822948237350),(1216,1108003719927357575),(1217,119861197504711),(1219,16980304077),(1221,122060220588185),(1223,127557241962632),(1225,14430101639),(1226,1044962120297414791),(1229,125908846813337),(1231,15503909014),(1233,15369142419),(1234,9371981942711529709673),(1236,68915560935102387431063700),(1238,9076622340864584368191),(1239,1108007568822427798),(1240,135254628819094),(1243,127558449922184),(1244,15369183379),(1249,815242802086527030),(1251,114362498031749),(1252,6826115028381251993623),(1253,3468384250457051414550),(1255,8523251547150365376678),(1256,38386715538020300621275180),(1258,727940178971584252433408524294),(1260,563017029805056045),(1261,563000534513369133),(1262,3247018815224130453511),(1265,828762948495523990),(1266,15369691284),(1267,3246811622151467204625),(1269,1121523862712123545),(1270,572025879535558743),(1273,4685909894469522219040),(1277,140752589160605),(1278,544994935452770340),(1280,463926290647785513),(1282,454892702778163205),(1283,3837386660635610390535),(1286,26599172247387013847777286),(1288,120960373399686),(1289,47832447107091),(1290,3468384250457051414553),(1292,122060220211335),(1296,1071984268623061157),(1297,1475820599486753849348),(1298,572013781216305199),(1301,1783478785128718412),(1302,14765203589),(1303,391847256133115929),(1304,572025878663061566),(1305,828750302635278483),(1306,828750302635253896),(1307,2804215876716876439558),(1308,828750302635163781),(1310,69827377856604),(1312,26599578080272880341557270),(1313,549493036447842323),(1315,968375085223272584),(1316,1013431975908999325),(1317,4685909892270431715350),(1319,69827377856572),(1320,2576175538225075449395465706487852),(1323,2089231806845364757556692634509333),(1324,3320801288466613714948),(1325,222852783928994738480156295172),(1326,68723436593188),(1327,4464575992130506661895),(1328,3837377684774584492037),(1331,1842020078028251140),(1332,68726724976693),(1333,3247018800378709876743),(1334,30829748429675369062522886),(1338,468430992672546863),(1339,1012666085222314956790849224708),(1347,16980582631),(1349,140203236311206),(1350,1783457341564592145),(1353,139103590449316),(1354,68726725247027),(1355,4058752127206894788649),(1359,1040445876421034153),(1362,59243416400319521383055493),(1365,17114587340),(1367,1153052361591488681),(1371,12282159236),(1373,29319956398883712532529156),(1374,139104932921528),(1375,2555799030065094259274660068925462),(1377,140754199847065),(1378,9076870067983295602854),(1379,4575076290594685100060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727957,get4 s2727957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e21bec37d0719 0x160e4a5832308f2 0x15ba2c2c2971485 0xc8c52743c18782) (w 0x1696116856e8b33 0x293c11fc23f0565 0x1b9c2ad45ab8642 0x12fa1d6c3ad07e6)) (q (w 0xc9418e80350a86 0x11e42f884490f6a 0x12fe00d800a806b 0x1dca2adc0190eed) (w 0xec451b45b78032 0x170602e842a8763 0xd1a2e2c47514a1 0x296a2e5c68f0d6e))) (q (q (w 0xb4c22245ef818e 0x17ee112876685a7 0x241c37680bb08b9 0xbb4395445d835e) (w 0x13cc236825285db 0x17fe000875089e7 0x168a309c5c70fd1 0x169610781f70b4a)) (q (w 0x17ec2e8851905a5 0xd8c1ec42d38eaa 0x24241d385910016 0x171c20c885d070a) (w 0x259c2fd85390ba2 0xd8e3aa837f1186 0x16443e782d30a41 0xd8c184800b003e)))) (q (q (q (w 0x1d5429c837f1186 0x2424407401f92ce 0xb4e2bc89050b8e 0x229400581f504f1) (w 0x14e4328873905a6 0x1d9424f844b0eaa 0x19143b785fb003e 0x1f4200fc5d112ce)) (q (w 0x7e3aa801f05da 0x7c13cc89b12cd 0xb4e2c88394803f 0xb0c460823b0082) (w 0x2a7a020c4eb003e 0x1482176c35f0772 0xafa107c20f0b26 0xbda15fc2a301b2))) (q (q (w 0xd8e516842d01d2 0x32a0f9c49903e5 0xedc1ca40038006 0xe161c985210197) (w 0x1f440fd85e30f7d 0x8141ef811a876f 0x20da08dc1af0526 0x20c439c83d981ba)) (q (w 0x1da43b78293035e 0x1f441988a870a36 0x1d241d183a1003e 0x15c44f64331876e) (w 0x1dbc3b285fb10ba 0x14e435a8771150e 0x13fc46785a48743 0xe9c2bf83f706f6))))) (q (q (q (q (w 0x1ce406e8427090e 0x13ac3b481af1062 0xb0c3e883a10b8e 0x2a1c3b783310e92) (w 0x14e445a87510526 0xe8600f83b70ba2 0xdfc2e38939087d 0xcc416185d11022)) (q (w 0xcc600f83b70742 0x1caa1d0c10b12b1 0x105416443318662 0xe8e37f88e48593) (w 0x7c16186131021 0x14fc02081c6876f 0xe0c37f83928083 0x69404e8312838f))) (q (q (w 0x7c09182c300da 0x21742c0800b0662 0x7c16181210a7e 0x12443b383310246) (w 0x131c2088397074e 0x71c11d837b0c7e 0x10542098417083e 0x139c00f82c30b8e)) (q (w 0x2762e8853f12ce 0x9e2090c82d0851 0x3b4198844b1496 0x1d9c19884e703da) (w 0x2c1d3846510c2 0xe0c090835f06ca 0x1ee41b7837b06fe 0x4541db4121813a)))) (q (q (q (w 0x139c19880010e96 0x9e20d2c0b906ca 0x5d444041ed93e6 0x27cc3b84175831e) (w 0xa8c4b381750c7e 0x139c05c836501b2 0x2de05b83310896 0x5d6198844b03d9)) (q (w 0x1c6c04b8005074d 0x65c19a82c902e6 0x5d40c781931102 0x259c19880b7041e) (w 0x11b42e8853f0bd6 0x2405c835f01b2 0x201a002c01f0586 0x5ac0fb82bf045a))) (q (q (w 0x18e42c483050a42 0x11a41d384710ee2 0x1d9c0d280050cba 0x2405c80d906be) (w 0x139c198801f0586 0x48404e853f12ce 0x7c2388278800b 0x251204bc53f0662)) (q (w 0xfc23085210196 0x2c1db839d1302 0xcc402080010e96 0x17443dc896709ce) (w 0x48404e80970a7e 0x1d9c3a88225000a 0x1241c24005844a 0xd9c1b14041807e)))))) (q (q (q (q (q (w 0x28413a80008093 0x15ac39c80bb056e 0x7c3a483f70ac6 0x14fc2f584e70662) (w 0x115c3b240018ba2 0xfc1db87490e36 0x7c0008467072a 0x1d9c29f84e70662)) (q (w 0x17ac02480750016 0xb0c27385d10a7e 0x1d40248877003e 0x14fc2f58225000a) (w 0x139c00f82c30ba2 0x11c43b240018ea2 0x1dc4198801f0ece 0x112c09640058d6a))) (q (q (w 0x1263b2888101ee 0x25e29f837f0009 0x584291821105a5 0x7c16182f7012e) (w 0x415483310246 0x14fc2e885eb12ce 0xe5410882f6812f 0xb0c1f383dd0a42)) (q (w 0x7c00082a90246 0x10fc29f85eb0662 0x10fc49b85d106fe 0x2762e385d106fe) (w 0x25c04e853f0009 0x12441bf8048800b 0xe6421280bb05da 0x27617b85ea812f)))) (q (q (q (w 0x2de095821112d9 0xe6405d80d70091 0x7c039800b082e 0x2dc1af81c70662) (w 0x174429f80050fa2 0x1429f835f108e 0x7c1af80968093 0x1242e380050662)) (q (w 0x174404e40058ece 0xcc4091801f0586 0x1429f80010552 0x242c3d64001844a) (w 0x7e0e98452800b 0x1a4a024c3230c19 0x154c32040978302 0x2de1788750813b))) (q (q (w 0x85c55784b50b19 0xc9c11880910c06 0x109c30d87fb02da 0x17942dc85bd0916) (w 0x153c46d8001115a 0x32e32587f711fe 0x9bc116856f0b51 0x120410b89b681af)) (q (w 0x1632090c4050b4e 0x1a4388812101ae 0x16f404883e10fe2 0x32c2f283e905e6) (w 0x153c04e800111fe 0x236c395409d8c96 0x1d544b487388197 0x1f2c3fb848d0ea2))))) (q (q (q (q (w 0x2743ff80cb0c96 0x1dbc323879e8197 0xae204ec09d0196 0x32e200836101a2) (w 0x17f42428027084d 0x11e023838681a3 0x19540dc85570dad 0x17cc06080c913ba)) (q (w 0x183c41786110b5a 0x326149832313b6 0x22ca06bc49d099d 0xc8c064860f0792) (w 0x4ae34887508243 0x1d420b0c3790741 0x27441e1416b8fde 0x7d4562416d8f2a))) (q (q (w 0x2162ef8383010a 0x5920b9c1150881 0x39c3a8416586ca 0x12e261804a81cf) (w 0xe9a0bac4791131 0x1d420c0c6330906 0x52433141a58546 0x6e6087899e8293)) (q (w 0x71e10e82b70441 0x1d420f6c8810259 0xaf43a841bb8376 0x83e15d875083eb) (w 0x3aa070c0e10ea1 0x3643a840eb8552 0x3a6074875081b3 0x1d42108c2b70ea1)))) (q (q (q (w 0xb8c3a841c18382 0x8761728750842f 0x1d42112c29f0ea1 0x1eec3a841c38386) (w 0x8c615482fe845b 0xbea11dc2a905ed 0xaa417c426f8552 0x72e15481ca84eb)) (q (w 0x1d420e6c2a90399 0x21d43a84279866e 0xa8e16f8750853f 0x1d4215bc3350ea1) (w 0x23643a842bb91ee 0xafe43e8750857b 0x1d42169c8b70ea1 0x3543a842df90b2))) (q (q (w 0xb8e3dc875081ab 0x1d42172c6af0ea1 0x266c3a842ed905a 0xbce4d4875085e3) (w 0x1d4217bc2a9125d 0x21a43a842f98cca 0xbfe508875085f7 0x1d42189c9eb0ea1)) (q (w 0x38c3a843319386 0xcd6154881a81c7 0x1d42197c32f0ea1 0x7243a843378ce6) (w 0xa615480288393 0x24921b1c2a90e11 0x1d43a843858552 0x2e605c875080eb))))))) (q (q (q (q (q (q (w 0x101a1d0c8050ea1 0xaa419343b78552 0xf0e27d8750864f 0xc2a1e4c5010ea1) (w 0x224c3a8430b8552 0x96e154825a87bb 0x5921efc92b0ea1 0x71c3a841658552)) (q (w 0xaa6485812e838f 0x6b20aec15d0261 0x112406441ad818e 0x48426740c988f2) (w 0x112423c80c9093a 0x48648287a48193 0xe9a1f3c4b70a2d 0x23841b18447004e))) (q (q (w 0x9e14184130b72 0xe0422388dd074d 0x12a401389ae880f 0x1d40588447074e) (w 0x1522004c2830012 0x2600484b10826 0x34c005810f080d 0x179a013c283145a)) (q (w 0x109c0138009080a 0xc8c44c40098826 0xe9c08a8446804f 0x43e004848908fe) (w 0x108c1c78a19097d 0xa0c3db800a8507 0x2425883790826 0xe9c2578405021e)))) (q (q (q (w 0x26004847f0912 0x43e4e585f70875 0x176430084b90c59 0xde600c876e8507) (w 0x13f21c7c1950c31 0xd861b085610a8a 0x10a401282510395 0x16ec2de88fd09fa)) (q (w 0x152c0e18504880f 0x9762a2825c8823 0x106613182671095 0xcb220fc1a51145) (w 0x14ac27b87fd0762 0x10143b943b189d2 0x24b2211c72d089e 0x16bc306444781ba))) (q (q (w 0x26e43cc870a88a7 0x11a61dc849488cf 0x119a0b2c54502c9 0x5d2238c415067a) (w 0x11c40b241758646 0xeec1ed83a682cb 0xd942a587e10726 0x26e43cc84150b8e)) (q (w 0xbc20b2c16508ce 0x10542338165067a 0x1cec0ba877a82cb 0x14dc4ca42f18ee6) (w 0x1d0c0ba878e867b 0x1f241cb43bb8efe 0x37c4dc800a87b7 0x167419a446782ca))))) (q (q (q (q (w 0x6fe0df8ac305ea 0x101c2f58137008d 0xcf449682bd037e 0xee41d3846508c2) (w 0x26e406f83db07ee 0x1341c081651116 0xd942a280670726 0x4dc05d83ba826f)) (q (w 0xaf423383a7090a 0x222c1dc892d088e 0x15141ed83f7080a 0xd944dc816501be) (w 0x135422482f0826f 0x11e0c78046837f 0x9c39e41bf837e 0x12141c081bf02fa))) (q (q (w 0xcf41c9846108ca 0x111c2778067074e 0xfb4236892d0176 0xfdc202888b0772) (w 0x26e406f854507b6 0xd940b282bd026e 0x26e40b280df0016 0x1dec2c1872c81bf)) (q (w 0xc8c30841378e76 0x1c9c1a7871882cb 0x1c94215873482fb 0x11240be8165037f) (w 0x11340994165826e 0x1cf438f872f0322 0x1e420b2c1650ee6 0x216c4f9875f0bb6)))) (q (q (q (w 0x1de422581930646 0x1ccc3c7877f0e86 0x69c10a87dd02ca 0x21142e685550b2e) (w 0x13c2a280df0fc2 0xd94204840507da 0x1c8c24f81d082cb 0x1a543c8878f0e86)) (q (w 0x10242c785970c5a 0x1d7c191885a83a3 0x1f3416e878f0e86 0x6340d38215041a) (w 0x1ed43b8418d83a2 0x1ccc393832312aa 0x37c0c6844b0e6a 0xc8c3da8782831b))) (q (q (w 0x1dfc3c0873d12aa 0x6362028765031a 0x1c7c397844d0855 0x13520e8c7730e7a) (w 0x112406f8583030a 0x112402780df037e 0x74409b844902fa 0x11040b285bb031a)) (q (w 0x3ac03e8363016a 0x118c49680bb0036 0xe9c20a8461090a 0xee4202840907ee) (w 0xe4c1c6804f07da 0x11b42a280df06ca 0x1d840ba873680fb 0xb8446b85df0ffa)))))) (q (q (q (q (q (w 0x1054231892d0176 0x28419581a7092a 0x10bc00c82ef070e 0x4ca05ac4c900fa) (w 0x4de22784d5107a 0x4da0b2c0bb02e9 0xd4439a81378326 0x279405d873902ca)) (q (w 0x11b42a280df06ca 0x1cec09b872c82cb 0xd9405a8165061e 0x2d6236854501be) (w 0x95a09bc48b0b6d 0xe1c0508165834e 0x1e0439e872f05de 0x2d409b807d01be))) (q (q (w 0x5d626d81868143 0xf841f283e30b4e 0x72c05983a70426 0x7412880eb06c6) (w 0x16f447e84fd125a 0x151406f83650b76 0x1c4424483cd080a 0x1cec013877a82fb)) (q (w 0xcca013c0df061e 0x63c099418d89d6 0x13c202817509ca 0x268c05980b10176) (w 0x11b4013844d0016 0x6341c383e50122 0x122405a813702fa 0x1f40508711079a)))) (q (q (q (w 0x6c185892c804f 0x1caa048c36500e6 0x2843888091004e 0x122013c54501be) (w 0x1e0c27e85f10aaa 0xd9445787b10b76 0x72a024c0090826 0x59415c40a18426)) (q (w 0x124059c461092a 0x27942a2809106c6 0x1cbc39e83510f02 0x2d4013800901be) (w 0x27940588048826f 0xa0c2cc87828093 0x14142aa858f0b2e 0x1184024800b004a))) (q (q (w 0x1cf409b839708d2 0x279400483510f02 0x15141b280b5004e 0x1d0c44e8790804f) (w 0xa0c024c78f0efe 0x14142c7859707d2 0x6c012825d072e 0x244f2854506ca)) (q (w 0xea43d880488037 0x279406f801b06c6 0x2ca00dc4130012 0x72a024c00906a2) (w 0x25542f581710196 0x1d0a058c2b90a8a 0x2c4399878f0092 0x11a415c8397003a))))) (q (q (q (q (w 0x6c230843d092a 0xd94004837f06a2 0x9c03e854501be 0x37c12b87328037) (w 0x9c3c781a70e86 0x288405085a2803b 0x116401283e30966 0x90c2af85330052)) (q (w 0x15141b2801d0cd6 0x1de406f873300fa 0x226200ec01b004e 0x1e3c19180c508da) (w 0x1ccc3a1801d1526 0x7601380df06ca 0x27432584070d29 0x167a012c54506ca))) (q (q (w 0x94177855f0c8a 0x12cc1c3838907c6 0x1f400d801d0002 0x125200dc54506ca) (w 0x171c03483610e22 0xedc496824304b6 0xd9400d8007064e 0x3aa003c54501be)) (q (w 0x10b42e3841706da 0x37c1b28007084a 0x263c1d340078a8a 0xbdc005836100d2) (w 0x20d427085c7082a 0x1c2a28365084a 0x2c1fb816e8037 0xd9420b83a705ee)))) (q (q (q (w 0xfdc1be401d8a8a 0x1e944964025874e 0x12442438025003a 0xd942a280070036) (w 0x74048825c803b 0xd94003801b090e 0x72400540078a8a 0x24b416485c7004a)) (q (w 0x2e42a280e7106e 0x2a00dc365000e 0x761b280070172 0x96012840100d5) (w 0x9e0e485c705c5 0x9c1b280250039 0x135200ec545000e 0x1cbc0c280298892))) (q (q (w 0x11c19c40498e5a 0x1c7c1b4874c808f 0x11e023807d8e7a 0x11c048c44d0845) (w 0x23a2023c3ed0092 0x1d0c399877f0896 0x37c02380df0eca 0x2ec1e683a50036)) (q (w 0xfb4232846d125a 0x25e4275806b0812 0x1514013800b0b76 0x1c21284610172) (w 0x11e00e841506ca 0x17ac2cb82110a09 0x166c0e340a18bca 0x10c02680470822)))))))) (q (q (q (q (q (q (q (w 0x2c03585bb0142 0x105449680b9004e 0xd942a28007003a 0x11e0c781868087) (w 0x12402380910265 0x112c438404787da 0x1e14399877f0e46 0xfc01e80470eca)) (q (w 0x2840218393009e 0x6c06f85bb12f2 0x11b449680bb079a 0x1054212846508c2) (w 0x74005806b0812 0x151400380b9004e 0x112c099403d86ca 0xe4a021c73300ba))) (q (q (w 0x10a023c3811432 0x1c8c3a787790326 0x10e3a187330efe 0xa43a589e70e39) (w 0x124048807d1102 0x165c3e380470086 0x211427e81c30422 0x1ac1f68409007a)) (q (w 0x109405d846d08c2 0xf3420a800b125a 0x2e400d8027003a 0x151406f8365000e) (w 0x21ac23581d8800f 0x31c24f80f7142a 0x762dd822e8037 0x161c2d14027898a)))) (q (q (q (w 0x24c05e80888053 0x10e24f87ea807b 0xd5432183ff0301 0xd2023c4b70bb6) (w 0x3dc1a34035893e 0x129c20686bf086e 0x175434a404990a2 0x1ae2ea83dc809b)) (q (w 0x276a01dc03b03c5 0x12941e9407d8b5e 0x1eba044c15f0ae6 0x1d22048c3450956) (w 0x88c3a44093813a 0xbec41f832e813b 0x1943a440a1917e 0x2c610f874880cb))) (q (q (w 0x2902059c41b0015 0x147428f836f03a6 0xdbc00f40b581ee 0x741a0891b05a2) (w 0x175c2be80f7016a 0x261c0688982803f 0x58a05ac3810826 0x4c07e40b987aa)) (q (w 0xdec2bf83f88197 0x155c1d7850281a3 0x80c052865481d7 0x4de00c875681fb) (w 0x57e515803d073d 0x26b2026c64b0099 0x15443a441638bc2 0x12e2ec804a82cb))))) (q (q (q (q (w 0x23d20b7c5750305 0x160c1e24171889e 0x5f6295845082eb 0x7b2044c3710111) (w 0x11742794181889e 0x6163de85ec8307 0x1d220c3c54f0e91 0x6f43a4418d8516)) (q (w 0x6ee0dd8748837b 0x1d220dfc53d0e91 0xa3c3a441c385d6 0x7261428748838f) (w 0x1d2203cc0790e91 0x1bc3a4407b80f6 0x1a6034874880df 0x1d220e0c1c10e91))) (q (q (w 0x85c3a441cb85d2 0x7660f3874883a3 0x1d220f1c1ef0e91 0x7ac3a4407380e6) (w 0x2de05b874883cf 0x1d220f5c21b0e91 0x8843a441ed8432 0x7de0fd81f683df)) (q (w 0x7320e7c1fb039d 0x7ec17e41cd83f6 0x8360fd82308407 0x9d2108c1fb0475) (w 0x1ec1c941fb83f6 0x8562ba83bc8427 0x2a10bc0df0ed1 0x144a10cc75503ce)))) (q (q (q (w 0x25c210dc41903be 0x13da10fc7bd030e 0xac415985b30c12 0x81c06682588443) (w 0x16d401b40cd8416 0x172a01bc2ad0106 0xf4402440838b56 0x27b443585430252)) (q (w 0x17c424f8a3102b6 0x4bc00782b08447 0xb6c3b2422f818e 0x43b542318ede) (w 0x6340e482328477 0x90e0b283948467 0x1434447425180f6 0x9662d880f7110a))) (q (q (w 0x96e51a88090281 0xb741a085c90769 0x22a429380ed05ae 0x3943d2425d8bbe) (w 0xcc01c812e84eb 0xe640789048067 0xe437c848702a5 0x1841d341538f36)) (q (w 0x16cc427895e8507 0x76c54b89310ae2 0xe0c0f18520850b 0x109c37e820e83c7) (w 0x96e51c825a841f 0x61632281870309 0x70c145c1870bd5 0x961db80248387)))))) (q (q (q (q (q (w 0x70a147c21d0545 0x7e405841c38baa 0x10740f741f9813a 0x272159c2d705ba) (w 0x6bc01b418d831a 0xae62988862806f 0x10da15ec31b0a81 0x2c216dc439079e)) (q (w 0x61c38342b38566 0xba601c800a85c3 0x8da04ac0950132 0x189c3e1869b14ea) (w 0x2662f884e9118a 0x8de2ac81b309ed 0xbae225849f013d 0x218c103805312ed))) (q (q (w 0xc6421080c102ee 0x6bc1df8205063e 0x14e149862b0c2e 0x3060b2857d03c5) (w 0x11da0bbc1bb03d5 0x1c3c441e3800e 0xa9e153821883d7 0x239c3e1839b02f9)) (q (w 0x1cc44b4874082fb 0xb0446642f18f16 0x1bc00542398472 0x6ec14f406580ca) (w 0x79c08f83c880df 0x9e4037411f83a2 0x12b4096406f83a2 0x6360dd818c84f3)))) (q (q (q (w 0x7b2008c0110659 0x4ca0f6c2d5048e 0x192123c12d0b16 0x132a080c1430202) (w 0x8cc2b441438bae 0x12dc45388f90286 0x11f40df857d0bae 0x8cc0bb41438c86)) (q (w 0x22a44e7834d103a 0x5de0df822503a2 0x11042e1836f0509 0x1b2c07685d90886) (w 0x7fe0ff87fc850b 0xb4416782991299 0x183c120860a8533 0xb0618d895a8483))) (q (q (w 0xf5a154c2a90d25 0x1ec0aa8445148e 0xb5620981cb0222 0xfbc1c5828704a9) (w 0x160c39b42558bb2 0x5c439a42878eb2 0x113c3b341718e8a 0xf5c40b898285eb)) (q (w 0x54e3cd803902a6 0x12c3ea85910c6d 0x7e422c81bd0c02 0xf5c1b38073072e) (w 0x10fc3d9811504de 0x178c0b288af12f2 0x1ca2025c4130bb2 0xe740254115850e))))) (q (q (q (q (w 0x6941fe83048097 0xf5c176815305fe 0xbe44bc843f09da 0x104c2ec81bd800e) (w 0x12e1ce804b04aa 0x3fe11380ff14d1 0x12a0b8c1710f01 0xbc2025c0090402)) (q (w 0xa143c541f9850a 0x7e408a42018ec2 0x1ecc02582550402 0x1c21f852502a6) (w 0x12c20985d9073a 0x1ce42c1872a8097 0x10fc076815302e2 0x1764025898b115e))) (q (q (w 0x12e3b382550826 0x104c2ec839d0379 0x12e004804b04aa 0x45620980e10731) (w 0x54e0b2807b1091 0xd8a025c4c30095 0x1cc1dc833b0242 0x267c1c9838d0082)) (q (w 0x20ba020c35f06fe 0x29a090c7fd0456 0x2360cd808d0312 0x29e14881631105) (w 0x58e1578ac70561 0x1a4a06dc0db0015 0x242c0b8c31b0642 0xc2433482e88313)))) (q (q (q (w 0x6f620985e1114a 0xe5a0fcc9b1074d 0x34c032420189b2 0x8ae2f082d4844f) (w 0x50409e80cf00c9 0x9564c9800a819f 0x24e2137ca070cb5 0x248c0058953102e)) (q (w 0x205433487390072 0x8c42e98413113a 0xe63b68771085e 0xe4118c0090ecd) (w 0xe63b6854d0c0e 0x172a142c54d0f4d 0xa1e251879508aa 0xa4607b8293157d))) (q (q (w 0x14216ac5850db5 0x127c32f4051832e 0xbb602e84dc85d3 0x9940ce87a11491) (w 0x1f9c28f419d880a 0x5942ed857d1152 0x3743cc813a85e3 0x4ee0cc8109114a)) (q (w 0x271c17784f500ed 0x1de2048a2d06ce 0x6844ab822704b5 0x40c03242ef8396) (w 0xab42ca82b080cb 0x846108818685ef 0xbf639a80df0f0d 0x8462f482110b9d))))))) (q (q (q (q (q (q (w 0x33e0cc8101019d 0x215217fc46f0581 0x3dc435822f03e6 0x127c22580a50526) (w 0x1cc034800a8613 0x1ce092843a80d3 0x11d426680a510a9 0xaac308430b8896)) (q (w 0xe43b2430f920e 0xc9e322876e863f 0x112c021850f1395 0x27243b88043893e) (w 0x70c3e382110eaa 0x43b3876f0ed6 0x1db4193831f0246 0x84418b876e8423))) (q (q (w 0x8463b68187064e 0x1f1c3aa89c90085 0x43b3876b0386 0x1dc218bc76d063e) (w 0xc5e3b6831711de 0xc9e3aa80f70085 0x1d9c3b587710386 0x1db400083170c7e)) (q (w 0x1b044fd41c3863e 0x17543aa89690e72 0x8440e1864b0bca 0x1d9a0e1c76d030e) (w 0x19243aa42118896 0xc7c3b680010ed6 0x8ec3b643178386 0x4c407a8a0c8657)))) (q (q (q (w 0xd6c01284b3009e 0x401c879d09f2 0x14b40d7854d0246 0x1c3b484e90386) (w 0x84418a876f0656 0x1a543258767093e 0xc7c3b683170baa 0x271c338800a804b)) (q (w 0x394552431f8812 0x464005836700da 0xd2c0e6831f1086 0x229420480950116) (w 0x940c781970e36 0x6bc3b382570e72 0x1a543b4876f0c96 0xe42a68007062a))) (q (q (w 0x188418b85d50386 0x53c3b840258eda 0x943b683170baa 0xe606e80ce804b) (w 0x1caa045c2a50519 0x280410b4095804a 0x33e3b680950476 0x39639582850ea9)) (q (w 0x1ef401c889d0e71 0x87c3b381850ede 0xe63b8876d012a 0x943b680cf01c9) (w 0x963b689550072 0x6e012801b0b41 0x1eb40a3890b0cf5 0x4a41a1830d0936))))) (q (q (q (q (w 0x31442d80130bf2 0xe614982af017e 0xb0204ac55b0f15 0x12067c2bd0496) (w 0xb044ed8693129a 0xaf415440058526 0x144401d851281cb 0x51e0ec82d88077)) (q (w 0x23c20a7c453055d 0x2e62e587950172 0x6163ab804b0ec5 0x70e3c6804b0eed) (w 0x293a093c6d5024d 0x2e20e6c3210ab2 0x1d9210fc5ab057a 0x1e0a11dc7710096))) (q (q (w 0xc1a125c7730096 0xa1648b882114b2 0x295a146c31b0071 0x49c07f42a58526) (w 0x297453482c108de 0x4dc3b040ff852a 0x4de0c5876e824f 0x53e190823f029d)) (q (w 0x8f6417823d0ff9 0xae4131825f11e1 0x8fe2f8802512c2 0x98e14a8319055d) (w 0xa563c4804b0ee9 0x1d9c154c0090ec9 0x1dac1c8839c860f 0xe9a186c7650ede)))) (q (q (q (w 0xe7426084bb0082 0x941bc830c8083 0x244c2c48026861b 0x203c13a82f0804f) (w 0x30645484ff0182 0x100a13ac04b0ee1 0x9407b888f03fe 0x3bc136885683ff)) (q (w 0x64c131823d01e6 0x9422780c511ea 0x4840b1828481e7 0x3ce0798293105e) (w 0x3cc15282ab0071 0x5c1d881b3036a 0xa4c130852b09d2 0x9411d8769004a))) (q (q (w 0x24ec3aa4039800e 0x643b2830d0072 0x8c40c54039804a 0x15cc1ba40f3804a) (w 0x1a5c367803b13aa 0x239a090c68f0d0e 0xc6019812f0062 0xce3b7803901e5)) (q (w 0x15d40eb87130c49 0x6fc02087648073 0x20a079c76b0083 0x1cc13b4083857a) (w 0x1ce24f844f09e2 0x1cc42882ff0091 0x27b43ca85430106 0x3cc00d849f02b6)))))) (q (q (q (q (q (w 0x9422780330be2 0x1d1c025873a8037 0x6c02081c28093 0x13340024041804a) (w 0x1a2c535863d0262 0x31c05f888f04be 0xa4c2d08a2f01ee 0x1dc2039c025089e)) (q (w 0x1cc39c87550182 0x6c020876b0b06 0x9c141401b8066 0x5c02f80e4804f) (w 0x98429584e9140a 0x10601284ab0526 0x104039c0070ed1 0x1a4c3308279032e))) (q (q (w 0xa4c13082a50cb2 0x94227828d0956 0x281410d86da8083 0x12c0f5852b09d2) (w 0xaf416280ef0eca 0x104149882f047a 0x11bc36c40c1804a 0xa9400281130bea)) (q (w 0x13a411b821b002e 0x12c4f281eb134a 0x2ec06380bf0eca 0x10414985070182) (w 0x1140184017804a 0x1d6c27482150242 0xc6283844f0eba 0xc4020c1bd0ec9)))) (q (q (q (w 0x16ac15e80070e72 0x17c400b80250b06 0xc3a018c0330036 0x1714410839f0aae) (w 0x85401d85cb0d32 0x141c3ae875b09d2 0xee2f880250942 0xec160847501fd)) (q (w 0x1ce4020875b039a 0x160c01880bf000e 0x6c2f884a1002e 0x5e012823b0066) (w 0xe7c0b8846f0f69 0x20c06381130caa 0x2943ca85430612 0xbac250815b093e))) (q (q (w 0xc6012844f0be2 0x133423a85ef0041 0x7cc1348005093a 0x77c0f08293045e) (w 0x9422780f7111e 0x11d40f440058062 0x117c05281448077 0x10624c840d0be6)) (q (w 0x7cc266830b1051 0x5fc2694045889e 0x16cc4ea4083893a 0x3c26982b10866) (w 0x91c53386df07e6 0x11bc01d86a50d1a 0x4b407a813308ea 0x306012844f0106))))) (q (q (q (q (w 0x3c1d68a950561 0x714511400f80ae 0x10cc0be800f14ce 0x30426884d50932) (w 0x4cc15e80310106 0x113c09680f101ea 0x14ac039400f804a 0x94002800f00af)) (q (w 0x1cc0da8220801f 0x1a3a060c03b06b2 0x16c434385110aee 0x3041b8879307e2) (w 0x14266809f014a 0x113c0a7800f057a 0x6d40084005804a 0xa5c0a480ae8023))) (q (q (w 0x4bc0088a2300be 0x113c24c84330862 0x1b82008c373004a 0x25ec1f980410cf2) (w 0x5f400884cf053a 0x53c15e80310b06 0x35a008c025089e 0x13a400880418dba)) (q (w 0x3c0cb800500e6 0x15c012844f029e 0x299c0284005804a 0x31c012844f0226) (w 0x3c01d829a801f 0x3e012844f0c32 0x299c2d885150261 0xec42a811314ee)))) (q (q (q (w 0x2fc063847508de 0x46012844f0106 0x12644bd829d00e5 0x3c00884d109aa) (w 0x14012844f0106 0x2152007c02500ae 0x1cc0be830f0aae 0x9416080bf018e)) (q (w 0xee03e89d88023 0x14ac27480410021 0x7cc022803b00e6 0x14063800f024a) (w 0xcc012844f0062 0xe9a002c01b002e 0xfd43d4855d02a2 0xc1a007c48d04ca))) (q (q (w 0x91c1d94011800a 0xc8c38d87b5149e 0x137c0c786c10346 0x1dac45584ff0816) (w 0x125c2528767080a 0x1684226821f08aa 0x50c3b84017804a 0x5e00b87670ed6)) (q (w 0x1d9c360800f0e71 0x5c007c0bb018a 0x5e00880050066 0x12ac1a1822f05a9) (w 0x28bc07b8259144a 0x17c4012844d0526 0x30c04c87688037 0x1baa018c507000e))))))))) (q (q (q (q (q (q (q (q (w 0x30c3b483af0aae 0xaf414380070062 0x17c42838025029e 0x1ce200dc00f0036) (w 0x1dc201dc771049e 0x2264236876707ce 0xec3b340418646 0x5c007801b0082)) (q (w 0x1600280330022 0x1c28b869d0815 0x1cf2007c4b702ca 0x1df40de81af04ae) (w 0x15432a40118eb2 0x116c066817100b6 0x6bc298823f09e6 0x1d9400888710ed2))) (q (q (w 0x9417a82bd000e 0x1a5c13780b8802f 0x14c411f81cd14ba 0x6e0128775035e) (w 0x14943ad811d133d 0x29742e540418a62 0x125c0d7823f0f2a 0x4740de88af0e7e)) (q (w 0xb1c36940458bc2 0x172c34b85571042 0x6bc11f818314ba 0x15e0e6876880a3) (w 0x17c402280510eb5 0x4402b80250082 0x31406380070036 0x185a008c017017e)))) (q (q (q (w 0xa4c0d681a90312 0x1c1ab8769002f 0xcc15480050022 0xa1c2ab80988023) (w 0x7340c18a5d0172 0x940d78531047e 0xd0c04b401b80e6 0x28bc0ff83570956)) (q (w 0x4400280330036 0xa4c10280168023 0x14c43b281bd030a 0x1240038295035e) (w 0xaa412580250b06 0x440028033004a 0x6bc12b803a802f 0x1cfc2e087208037))) (q (q (w 0x1e24321824f06d6 0x94226801b000e 0x4400b80050066 0x94c33680368037) (w 0xde0128531035e 0x1c6c02784090119 0x225421a403b819a 0xec02e8197151a)) (q (w 0x297422d853104f6 0x106012844d035e 0xb6438d808b0075 0xae410581d300ba) (w 0x83403083550082 0x1ce429885e30ece 0xc8414887550bb6 0x29740088771006e))))) (q (q (q (q (w 0x6c01981af04ae 0x140128017089a 0x1639580070ed2 0x13044c981730015) (w 0x121429983671306 0x4620987ed0852 0x1a44db88f30df5 0x5ec1d3401782ca)) (q (w 0x1014475815306f6 0x6e3b3800500f6 0xce51683670401 0x1409e82270281) (w 0x3744818738806f 0x1daa01dc0050176 0xd9c059401b8036 0x6fc1bf81b90426))) (q (q (w 0xab406582ae8083 0x1d92022c0050246 0xa020c0050082 0x112001c66f0d12) (w 0x792022c29301f6 0xab400980050246 0x942248293055e 0xd2423a82c08093)) (q (w 0x223c12f80491456 0xc35c80450f5a 0x48c15682af0026 0x940648293000a) (w 0x3b41c240038036 0xec16281990027 0xa4c16185e30e72 0xc8400d80c9000a)))) (q (q (q (w 0x643b780250006 0xe28380250082 0x4d440e814d0acd 0xacc1228103021a) (w 0x175c0f780b104b6 0x1f943b888ab0eaa 0xc0df807b0246 0x4c4e54003800a)) (q (w 0x12ac39c8a6d0332 0x1dbc01d80c902b6 0xb0c00c80050bc6 0x112409482930c7a) (w 0xc012801b093e 0x9743aa40138a0e 0xc24f80250892 0x4c3f285070036))) (q (q (w 0xe02080050246 0x4e085816103f1 0x253200dc0030ed5 0x28c3d68367019e) (w 0x178c0cc838501da 0xec00280250586 0x1ce4274821b046e 0x1406f80c3042e)) (q (w 0x6c00180c9004a 0x14243b84041804a 0x1dbc0208767000a 0x1063b280250032) (w 0x1412d8065006d 0x1f7c0aa82a6806f 0x48c3f281090d4e 0x1402087710eaa)))))) (q (q (q (q (q (w 0x5b433f84928083 0x4a404884a10b8a 0x6c25582490092 0x9431489ed0892) (w 0x150c3aa849f0be2 0x17c4224849f1056 0x594019401b804a 0xec1c283110146)) (q (w 0x1403d85e30342 0x10400d8767004a 0xde4012401b8eaa 0x197c3fc401b8036) (w 0x63c0128449093e 0xce00281cb006e 0xcc022c2ef0ecd 0xce002801b0082))) (q (q (w 0x54c12882cb10cd 0x1f4c32683ed02ca 0x18842f184c9093e 0xc0f180950082) (w 0x63c09182fd01be 0x9400c8033006e 0x114002801b0396 0xe3b2801b000a)) (q (w 0x6e08581990709 0xce01282750005 0xec44e801b0e71 0xc00280250bc6) (w 0x110200dc7550066 0x42c49a8939016a 0xc20980050067 0xc118801b0ede)))) (q (q (q (w 0x1dbc20980328037 0x178c1c280048067 0x1201bc199004a 0xe001801b0456) (w 0x143aa8053042d 0x1406e87390006 0x942f181fb027e 0x1408580050006)) (q (w 0x41406980368037 0x22740194037800a 0x2c00280370e72 0x1400d807100ce) (w 0x1d9c012842f0476 0x29c17b87388037 0xe40e981dd037a 0x85c3b581af11ce))) (q (q (w 0x125c0128003133e 0x1784444836f1316 0x8ec002801b0222 0x6e0048025085e) (w 0x13ac2ee83610025 0x14c429787690ed6 0xc00280250036 0x464c380108037)) (q (w 0xce00d81370049 0x1d9201bc0a30709 0x210401b401b8036 0x942f181fb000a) (w 0xec00281990006 0x46c10b40378066 0x1400d80370e72 0x1200dc7550006))))) (q (q (q (q (w 0x6e39c801b0276 0xcc19184f3042d 0x6e00280030036 0x940028531042d) (w 0xa3a001c01b0006 0xc20f40058222 0xb340ea86b08037 0x10c111402585a2)) (q (w 0xb6c1bb403381ee 0x19542078a1305ce 0x100a01bc0f70d9a 0xe622680f702ba) (w 0x28f201dc44d0065 0xc0f8404188f6 0x9611a80248087 0xc2f080e10009))) (q (q (w 0x257412085ca800b 0x10e0e98042808b 0xf7c06a8255101d 0x282024c0030826) (w 0x2a028c0030336 0x169a029c06300da 0x9cc135848f09ae 0x1bdc1bd84ff03ee)) (q (w 0x15e1d3857f07f6 0x39a02fc00303e9 0xc06c40618006 0x19600180e880c7) (w 0x892033c0030349 0xc116406d8006 0x1f6001816a80e3 0xa8a041c003053d)))) (q (q (q (w 0xc15b408b8006 0x24600182ba811b 0xb4a04ac003057d 0xc16f40978006) (w 0x286001833e813f 0xb8a016c0030059 0xc2ff40a78006 0x2c600182e4815f)) (q (w 0xbca059c0030255 0xc17c40b58006 0x2ee00182fa8173 0xad205fc0030625) (w 0xc19840c18006 0x31e00180e2818b 0x1d2064c003066d 0xc1d040758006))) (q (q (w 0x33600181b68197 0xc0a067c0030755 0xc03540d38006 0xd6001803480d7) (w 0xf0a06ac00307bd 0xc10e40d78006 0x376001851a81b3 0x2da06fc00301c1)) (q (w 0xc3e040b78006 0x38e00181c081c3 0x6ea072c00303a1 0xc03740e78006) (w 0x3a6001818c80df 0x47a077c003041d 0xc08a40f18006 0xe001817681e7))))))) (q (q (q (q (q (q (w 0x249c0518a330015 0x8ec3b640fb8ada 0x40e0d080fa81ff 0x2a034c06903dd) (w 0x2d2082c0b90fea 0x3cc08580130b7e 0x122009c00701be 0xd9c01540498172)) (q (w 0x67c051808f01c6 0x3ec09f80e90332 0x37c03d816502a6 0xdbc2a3876a8057) (w 0x24e422080e10d5a 0x1cac079810b0026 0x1da43aa876d0eca 0x24e40824013800e))) (q (q (w 0x46008898700c6 0x167a03dc0490e71 0x2744478857102ca 0x28f41f685550aae) (w 0x11e448c85350482 0x1dbc2f8808700f6 0x18843b480110c9a 0x46003876d05ea)) (q (w 0x2bc00880491101 0x1c00987550eca 0x2cc00540118ece 0x19400540138196) (w 0x38c02f404980c6 0x364015406580ca 0x79c04f801280f7 0x1bc1a582d703b2)))) (q (q (q (w 0x22a009c0e500da 0x1940058063022e 0x178403680e501e2 0x21e057872a80df) (w 0x1d9c3b2800500de 0x3ba002c0070022 0xc7434c401180c6 0x2dc31a4063864a)) (q (w 0x1be3b28005030e 0x19dc00380dd010d 0x1d943b3800500de 0x1f4015872a800b) (w 0x1db401d837880df 0x1d5201dc00500de 0x1be01d872b00f6 0x1ee07281d913c5))) (q (q (w 0x1b40328ab70025 0xde43c7875f01ca 0x195a009c0050076 0x18405880950392) (w 0x1a6c0b287390ae2 0x1b4302849f02ea 0x1d54002800701ca 0x1814326806f0076)) (q (w 0x4e3b686210026 0x1dbc05b81871579 0xfdc014403b8026 0x2540e4880f0782) (w 0x1c03080b101aa 0x1cac06f80ee8053 0x2dc2f585bd0b7e 0xec00981870be2))))) (q (q (q (q (w 0x2204174873880df 0x16f42df8028810f 0x21c0c380b70516 0x4c002806f0422) (w 0x1db2009c03b0c0a 0x14014c76f0032 0x1cac06f81388077 0x99c069846d0e72)) (q (w 0xd424f869b0f2a 0xd601d80050eda 0xd642748a0d14c1 0xe7c428805d10e2) (w 0x55c269827712f6 0x234a02ec49f014a 0x14c45f80a9011a 0x63c0cb871b0812))) (q (q (w 0x1c39c876900ba 0x99c3aa8061114a 0x1ce4236846f08ea 0x33c3ca869b0066) (w 0x1da43b6853102ea 0x4c24f80350422 0xce003803b000a 0x17aa01ac095039d)) (q (w 0x73a01dc0dd0192 0xec2de824d014e 0x37c06e85eb017e 0xc9a01dc54d000e) (w 0x43b5854d00d6 0x4c002803b0e56 0x49c3af40058066 0x1600287668027)))) (q (q (q (w 0x3dc0b3800d006d 0xee00480048067 0x67202ec1010279 0x22ec03d406b80c2) (w 0x1b403280b1114a 0xee01d876480df 0x1db203dc06b0009 0x37c02e40878182)) (q (w 0x1f439580050342 0x142c0568a6c80bb 0x16d42d88623059e 0x221421d83450686) (w 0x3dc039844d1236 0x1014121408b8076 0x13c017808b06de 0xbe03d87390072))) (q (q (w 0x113400287550052 0x13e02e80e50076 0x28f4120855713a1 0x43c03a84a508da) (w 0x5c2b285f10412 0x1d54061802901ee 0x14072804f0a52 0x1cc02e803b089a)) (q (w 0xbc002404f800e 0x1a2017c03b089a 0x8cc23680750432 0x1b4032830112ba) (w 0xc2034c1650eaa 0x142c01d8069050e 0x17c403984e901d6 0xbc3aa806f0e72)))))) (q (q (q (q (q (w 0x25c08c80488063 0x22ac2ef89cf05ba 0x1b403780310ed6 0xbe302802f0eaa) (w 0x5c03384170021 0x17c4002802f0186 0xec0278029000e 0xea008c76d00ba)) (q (w 0xd7419640178052 0x1b2432d81b1040e 0x284c4be86990d2e 0x5bc07581db0a16) (w 0x1cc29884e914be 0x138a017c5f10076 0x1dac132853b00ae 0xc606f80d70342))) (q (q (w 0x1caa020c5570081 0x143aa802f0062 0x262017c0170022 0x40a018c4e90a16) (w 0x14017872b01b2 0x140358738805f 0x1b5c252857a809f 0x10402a805b006e)) (q (w 0x3dc104804f0072 0xde01d844d00e6 0x11cc3ca84550089 0xdc3aa40398946) (w 0xa0424b80fc806f 0x11b40c7819109be 0x8a44ae86a3007a 0x14018839f0dae)))) (q (q (q (w 0x11340448a5f0082 0x14c401d84e90a16 0x2574143403180e6 0x13a4285803108e6) (w 0xc601d80730a62 0x1c6c26f80d10815 0x5e40c78191092e 0x1b4c36b870d007a)) (q (w 0x14202803b073e 0x15c4042403d8ed6 0x1e5434d80490682 0xf1c252840b0ad6) (w 0xe401e4045800a 0x104018876b008a 0x1403584050e72 0xec22685f100e6))) (q (q (w 0x5c01780370586 0x17a008c76d0022 0x4200bc007006a 0x1d52017c0050126) (w 0x16f4043876b0652 0x1cc202854d0d2a 0xbc32585e30002 0x13400380050022)) (q (w 0x31a000c0050022 0x9fc29983a7097a 0x161f7863b005a 0x109c182806707f9) (w 0xa22008c0490016 0x284450402d893a 0xd4c0a3400b8016 0xbe2ed80e500da))))) (q (q (q (q (w 0x2e2ed80490015 0x207407381ed0105 0x79c16e82d9007e 0x1b403280b10016) (w 0x2e01785db01ca 0x10ec0e9836f1515 0x3dc00f8497142a 0x43b8401f837e)) (q (w 0x5434180cc805f 0xb4010800d0dae 0x3dc22481970c32 0xa7455d401589d2) (w 0x14d4328800d017a 0x14439c88810302 0x5438d80790812 0x1dac06181f3118e))) (q (q (w 0x112403e80f7003e 0xa82006c0070ed2 0x6044fe832d1426 0x7bc02881a703a6) (w 0x1e40e38409013a 0x7cc46380150e36 0x3dc00f876b0186 0x594006802b0e56)) (q (w 0xbc3aa87690052 0x12c3b280070892 0x1d9a006c76d005e 0x1d9400c800d001e) (w 0x363b6802f0096 0x3400184ed0015 0x1dc2001c007005e 0x400180b705c2)))) (q (q (q (w 0xbc002876e8007 0x2e00080fe800b 0x76c1688a750531 0x36a006c0030002) (w 0x26c00680ed0036 0xe9c0cc8aab07d6 0xfdc1ec80610592 0x18416483d9074e)) (q (w 0x15c40ed81ab09d2 0x14b4499836f121e 0x9a007c0730006 0xdec46781f704e2) (w 0xfdc3b5853b09fe 0x18416483d9074e 0x5a007c00f0006 0x1444a0805300ce))) (q (q (w 0x3e007872a802b 0x3200bc10700ed 0x13a449980810866 0x9f4031400d8006) (w 0x16403f820b02d2 0x3e4011814b0362 0x943ea40198006 0x4200dc0030682)) (q (w 0x742e180710746 0x14ec00c801b03fa 0x343b585d70afa 0x1aa41cf86d30cfa) (w 0x125c24c849d07da 0xe3c26884d51456 0x11242988605032a 0xc39c847912ba)))))))) (q (q (q (q (w 0x20ec00b80a2801b 0x10bc302800d0e36 0x1d9c039876d01be 0x3c395800b005e) (w 0x25543aa802f000a 0x160178091005e 0x2e204805300a1 0xbc28480050e55)) (q (w 0xa7451540058e56 0x102400a400d8a6a 0x80c38d89290176 0x1840ac85e30246) (w 0xc05784570006 0x32007c755000e 0x1ce401986510a62 0x178c44080290ed2))) (q (q (w 0xbd40038003015e 0x36002802f001e 0xa741e5849902bd 0x64c008c5350ca2) (w 0x1d6c00987370a62 0x178c057800f001a 0xbc025800505ea 0x363b380070006)) (q (w 0xbc007c9550ed9 0x10c062400d801a 0x203405580ed01ea 0x2294005871b10e2) (w 0x400182c302b2 0x220400887388003 0xa43b485310002 0x2bc00685e3005e)))) (q (w 0x1c001800505ea 0x6017800f0ece 0x68c3aa82ed0e35 0x190c11c818f089a) (w 0x1d944aa876d0006 0x4004802f000a 0x802f008e 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h36 h42 h56 h58 h59 h64 h79 h96 h100 h106 h108 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u130 := (R Z3330 u207 207)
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
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727957 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z995,(R u120 (R u100 Z2049 100) 120),(R u121 Z3143 121)⟩,⟨Z261,(R (R Z1206 u32 32) u56 56),Z2358,Z3488⟩,⟨(R u79 Z539 79),Z1447,(R Z2591 u122 122),Z3816⟩,⟨(R u79 Z757 79),(R u100 Z1800 100),(R u120 Z2839 120),Z4139⟩⟩,⟨⟨(R u65 Z66 65),Z1040,(R u106 Z2150 106),Z3211⟩,⟨Z400,(R u121 Z1268 121),Z2390,Z3550⟩,⟨Z562,Z1518,Z2643,Z3910⟩,⟨(R u79 Z810 79),(R u101 Z1889 101),(R u120 Z2907 120),(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1085 21),(R Z2218 u108 108),Z3296⟩,⟨Z465,(R Z1340 u122 122),(R u79 Z2426 79),Z3613⟩,⟨(R Z616 u108 108),Z1553,Z2682,Z3954⟩,⟨Z923,(R u101 Z1939 101),(R u121 Z2939 121),Z923⟩⟩,⟨⟨Z173,(R u21 Z1141 21),(R u101 Z2304 101),Z3351⟩,⟨(R u106 Z501 106),Z1393,(R Z2484 u108 108),Z3690⟩,⟨Z687,(R u100 Z1750 100),(R u120 Z2791 120),Z4063⟩,⟨Z956,(R u101 Z1995 101),(R u121 Z3041 121),Z956⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1014 u28 28) u148 148),(R u120 (R u100 Z2056 100) 120),Z3178⟩,⟨Z284,Z1220,(R u106 Z2366 106),Z3501⟩,⟨(R u79 Z544 79),(R u21 Z1458 21),Z2600,Z3821⟩,⟨(R u79 Z773 79),(R u100 Z1851 100),Z2849,Z4147⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1050 21),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z405,Z1288,Z2409,Z3559⟩,⟨Z576,(R Z1522 u32 32),Z2647,Z3924⟩,⟨Z894,(R u37 Z1906 37),(R u120 Z2911 120),Z894⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1105 85),Z2229,(R u120 Z3304 120)⟩,⟨Z476,Z1358,Z2435,Z3641⟩,⟨(R (R Z642 u5 5) u15 15),(R (R Z1577 u15 15) u32 32),(R u100 Z2687 100),(R (R Z4019 u32 32) u96 96)⟩,⟨Z929,(R u37 Z1959 37),(R u121 Z2943 121),Z929⟩⟩,⟨⟨(R u100 Z177 100),(R Z1154 u151 151),(R u101 Z2320 101),Z3384⟩,⟨(R u106 Z505 106),Z1428,(R u57 Z2490 57),Z3697⟩,⟨(R Z695 u142 142),(R u100 Z1754 100),(R u120 Z2795 120),(R (R Z4071 u32 32) u96 96)⟩,⟨Z969,(R u101 Z2000 101),(R (R Z3101 u108 108) u122 122),Z969⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1023,(R (R Z2086 u33 33) u42 42),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z298 u69 69),Z1235,(R u106 Z2373 106),Z3519⟩,⟨Z548,(R u85 Z1481 85),(R (R Z2615 u59 59) u179 179),Z3854⟩,⟨Z788,(R u100 Z1867 100),(R u120 Z2893 120),Z4166⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1066 85),Z2181,Z3260⟩,⟨(R u65 Z434 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2415 79),Z3602⟩,⟨(R (R Z590 u28 28) u140 140),Z1533,Z2662,Z3933⟩,⟨Z899,(R u37 Z1911 37),(R u57 Z2926 57),Z899⟩⟩,⟨⟨Z146,(R u85 Z1109 85),Z2276,Z3318⟩,⟨Z488,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2458 u64 64) u176 176),Z3651⟩,⟨(R u79 Z648 79),(R u79 Z1596 79),(R u120 (R u100 Z2692 100) 120),(R (R Z4035 u32 32) u96 96)⟩,⟨(R Z934 u81 81),(R u37 Z1970 37),(R u121 Z3027 121),(R Z934 u81 81)⟩⟩,⟨⟨(R u100 Z182 100),(R u85 Z1166 85),Z2333,Z3417⟩,⟨Z516,Z1435,Z2547,Z3746⟩,⟨Z715,Z1782,Z2806,(R (R Z4078 u32 32) u96 96)⟩,⟨Z979,Z2026,(R u57 Z3106 57),Z979⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1036,(R u121 Z2102 121),(R Z3206 u122 122)⟩,⟨(R u79 Z335 79),(R u57 Z1248 57),Z2383,Z3525⟩,⟨(R u79 Z555 79),Z1506,Z2630,Z3896⟩,⟨(R u79 Z804 79),(R u37 Z1873 37),(R u120 Z2900 120),(R u79 Z804 79)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1078 21),(R (R Z2194 u59 59) u171 171),Z3291⟩,⟨Z455,(R Z1336 u122 122),Z2420,Z3609⟩,⟨Z612,Z1545,(R u120 Z2678 120),(R (R Z3946 u32 32) u96 96)⟩,⟨(R Z906 u17 17),(R u101 Z1933 101),(R u121 Z2935 121),(R Z906 u17 17)⟩⟩,⟨⟨Z153,(R u21 Z1130 21),(R u37 Z2285 37),Z3323⟩,⟨(R u106 Z495 106),Z1389,Z2475,Z3666⟩,⟨Z671,(R Z1601 u96 96),Z2771,Z4056⟩,⟨Z944,(R Z1983 u167 167),(R u121 Z3037 121),Z944⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1171 85),Z2345,Z3443⟩,⟨Z528,(R Z1442 u96 96),(R (R Z2565 u58 58) u178 178),Z3810⟩,⟨Z722,(R u100 Z1796 100),(R (R Z2829 u53 53) u56 56),Z4130⟩,⟨(R Z988 u81 81),(R u100 Z2044 100),(R u57 Z3118 57),(R Z988 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1001,(R u120 Z2053 120),(R u121 Z3144 121)⟩,⟨(R Z270 u5 5),Z1214,Z2359,Z3491⟩,⟨Z541,(R u21 Z1449 21),(R Z2592 u122 122),Z3817⟩,⟨(R u79 Z760 79),(R u100 Z1801 100),(R u120 Z2840 120),Z4140⟩⟩,⟨⟨(R u65 Z67 65),Z1041,(R u106 Z2161 106),Z3231⟩,⟨Z401,(R u121 Z1271 121),Z2394,Z3551⟩,⟨Z565,Z1519,Z2644,Z3915⟩,⟨(R u79 Z812 79),(R u101 Z1891 101),(R u120 Z2908 120),(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1102 u150 150),(R Z2219 u108 108),(R u120 Z3298 120)⟩,⟨Z470,Z1341,(R u79 Z2427 79),Z3633⟩,⟨(R Z617 u108 108),Z1566,(R u100 Z2683 100),Z3958⟩,⟨Z924,(R u101 Z1940 101),(R u121 Z2940 121),Z924⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1142 21),(R u101 Z2310 101),Z3352⟩,⟨Z502,Z1422,Z2485,Z3691⟩,⟨Z689,(R u100 Z1751 100),(R u120 Z2792 120),Z4064⟩,⟨(R Z957 u17 17),(R u101 Z1996 101),Z3052,(R Z957 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1015 u28 28) u148 148),Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z287,(R u120 Z1221 120),(R u106 Z2367 106),Z3505⟩,⟨(R u79 Z545 79),(R u21 Z1461 21),Z2606,Z3823⟩,⟨(R u79 Z775 79),(R u100 Z1857 100),Z2850,Z4152⟩⟩,⟨⟨Z87,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u106 Z2168 106) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),Z1305,Z2411,Z3598⟩,⟨(R Z587 u140 140),(R Z1524 u32 32),Z2649,(R (R Z3925 u32 32) u96 96)⟩,⟨Z896,(R u37 Z1907 37),(R u57 Z2923 57),Z896⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1106 85),Z2230,(R u120 Z3307 120)⟩,⟨(R Z481 u42 42),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2437,Z3644⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1591 79),(R u100 Z2689 100),Z4024⟩,⟨(R Z930 u81 81),(R u37 Z1960 37),(R u121 Z2944 121),(R Z930 u81 81)⟩⟩,⟨⟨Z179,(R u85 Z1156 85),Z2325,Z3412⟩,⟨Z506,Z1429,(R u121 Z2516 121),Z3703⟩,⟨Z707,(R u106 Z1755 106),Z2796,(R (R Z4072 u32 32) u96 96)⟩,⟨Z970,Z2009,(R (R Z3102 u108 108) u122 122),Z970⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1027,(R u121 (R u106 Z2093 106) 121),Z3199⟩,⟨(R (R Z326 u5 5) u15 15),(R u57 Z1239 57),(R u106 Z2374 106),Z3521⟩,⟨(R u79 Z550 79),(R u85 Z1487 85),(R (R Z2616 u59 59) u179 179),Z3866⟩,⟨Z790,(R (R u100 Z1868 100) u108 108),(R u120 Z2894 120),Z790⟩⟩,⟨⟨(R u1 Z92 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2188,Z3261⟩,⟨(R u65 Z437 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2416,Z3603⟩,⟨(R (R Z591 u28 28) u140 140),Z1536,(R u120 Z2674 120),Z3937⟩,⟨Z901,(R u37 Z1913 37),(R u57 Z2927 57),Z901⟩⟩,⟨⟨Z147,(R u85 Z1110 85),(R u37 Z2278 37),Z3319⟩,⟨(R u106 Z489 106),Z1375,(R (R Z2460 u64 64) u176 176),Z3661⟩,⟨Z651,Z1597,(R u100 Z2693 100),Z4049⟩,⟨Z936,(R u37 Z1971 37),(R u121 Z3028 121),Z936⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1167 85),Z2339,Z3424⟩,⟨Z520,Z1436,Z2548,Z3752⟩,⟨Z717,Z1785,Z2823,Z4124⟩,⟨Z980,(R (R Z2034 u36 36) u56 56),(R u57 Z3111 57),Z980⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1037,(R u121 Z2106 121),(R Z3207 u122 122)⟩,⟨(R u79 Z344 79),(R u57 Z1251 57),Z2385,Z3545⟩,⟨(R u79 Z556 79),Z1507,Z2636,(R (R Z3903 u32 32) u96 96)⟩,⟨(R u79 Z805 79),(R u37 Z1875 37),(R u120 Z2901 120),(R u79 Z805 79)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1080 21),(R (R Z2195 u59 59) u171 171),(R u120 Z3292 120)⟩,⟨Z459,(R Z1337 u122 122),(R u79 Z2421 79),Z3610⟩,⟨(R Z613 u108 108),Z1546,(R u120 (R u100 Z2679 100) 120),Z3951⟩,⟨Z920,(R u101 Z1934 101),(R u121 Z2936 121),Z920⟩⟩,⟨⟨Z155,(R u21 Z1131 21),(R u37 Z2287 37),Z3325⟩,⟨Z496,Z1390,Z2477,Z3668⟩,⟨Z674,Z1712,(R (R Z2776 u53 53) u56 56),Z4057⟩,⟨Z945,(R u101 Z1985 101),(R u121 Z3038 121),Z945⟩⟩,⟨⟨(R u100 Z187 100),Z1182,Z2349,Z3445⟩,⟨Z532,(R Z1443 u96 96),(R (R Z2567 u58 58) u178 178),Z3811⟩,⟨Z723,(R u100 Z1797 100),(R (R Z2830 u53 53) u56 56),Z4131⟩,⟨Z989,(R u120 Z2045 120),(R u121 Z3132 121),Z989⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1011 u28 28) u148 148),(R u120 (R u100 Z2054 100) 120),Z3158⟩,⟨(R Z271 u5 5),(R u120 Z1215 120),(R u106 Z2361 106),Z3495⟩,⟨Z542,(R u21 Z1452 21),(R Z2593 u122 122),Z3818⟩,⟨(R u79 Z771 79),Z1811,(R u120 Z2841 120),Z4141⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1044 21),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z403,(R u121 Z1274 121),Z2399,Z3555⟩,⟨Z566,Z1520,Z2645,Z3916⟩,⟨(R Z829 u96 96),(R u101 Z1895 101),(R u120 Z2909 120),(R Z829 u96 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1103 85),(R Z2220 u108 108),(R u120 Z3301 120)⟩,⟨Z471,Z1353,(R u79 Z2428 79),Z3635⟩,⟨(R (R Z639 u5 5) u15 15),Z1571,(R u120 (R u100 Z2685 100) 120),Z3959⟩,⟨Z925,Z1957,(R u121 Z2941 121),Z925⟩⟩,⟨⟨Z175,(R u21 Z1143 21),(R u101 Z2311 101),Z3372⟩,⟨(R u106 Z503 106),Z1423,(R Z2486 u108 108),Z3692⟩,⟨Z690,(R u106 (R u100 Z1752 100) 106),(R u120 Z2793 120),(R (R Z4069 u32 32) u96 96)⟩,⟨(R Z959 u17 17),(R u101 Z1997 101),(R (R Z3099 u108 108) u122 122),(R Z959 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1018,(R u57 Z2076 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z288,(R u120 Z1224 120),(R u106 Z2368 106),Z3506⟩,⟨Z546,(R Z1470 u157 157),Z2610,Z3824⟩,⟨(R u79 Z776 79),(R (R u100 Z1865 100) u108 108),(R Z2858 u117 117),Z4153⟩⟩,⟨⟨Z88,(R u85 Z1060 85),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3258⟩,⟨(R u1 Z415 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2412 79),Z3599⟩,⟨(R (R Z588 u28 28) u140 140),(R Z1526 u32 32),Z2651,Z3930⟩,⟨Z897,(R u37 Z1908 37),(R u57 Z2924 57),Z897⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1107 85),Z2233,(R Z3313 u96 96)⟩,⟨(R Z484 u42 42),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2439,Z3645⟩,⟨(R u79 Z645 79),Z1592,(R u120 (R u100 Z2690 100) 120),Z4025⟩,⟨(R Z931 u81 81),(R u37 Z1961 37),(R (R u121 Z2945 121) u122 122),(R Z931 u81 81)⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1157 85),Z2329,Z3413⟩,⟨Z512,Z1430,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3706⟩,⟨Z709,(R u106 Z1758 106),Z2797,(R (R Z4076 u32 32) u96 96)⟩,⟨Z971,Z2011,(R (R Z3104 u108 108) u122 122),Z971⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1029,(R u121 (R u106 Z2096 106) 121),Z3204⟩,⟨(R u79 Z331 79),(R u57 Z1242 57),Z2379,Z3522⟩,⟨(R u79 Z551 79),Z1496,(R (R Z2618 u59 59) u179 179),Z3868⟩,⟨Z792,(R (R u100 Z1869 100) u108 108),(R u120 Z2895 120),Z792⟩⟩,⟨⟨(R u1 Z99 1),Z1076,(R (R Z2191 u59 59) u171 171),Z3262⟩,⟨(R u65 Z440 65),Z1326,(R u79 Z2417 79),Z3604⟩,⟨Z592,Z1543,Z2675,Z3938⟩,⟨Z903,(R u37 Z1914 37),(R u57 Z2928 57),Z903⟩⟩,⟨⟨Z149,(R u85 Z1111 85),(R u37 Z2281 37),Z3321⟩,⟨Z491,Z1384,(R (R Z2461 u64 64) u176 176),Z3663⟩,⟨(R u79 Z660 79),(R u79 Z1598 79),Z2753,(R (R Z4050 u32 32) u96 96)⟩,⟨Z941,(R u37 Z1972 37),(R u121 Z3029 121),Z941⟩⟩,⟨⟨Z184,(R u85 Z1168 85),Z2343,Z3427⟩,⟨Z521,Z1440,(R (R Z2562 u58 58) u178 178),Z3755⟩,⟨Z718,(R (R Z1787 u33 33) u36 36),Z2824,Z4125⟩,⟨Z982,(R u100 Z2042 100),(R u57 Z3112 57),Z982⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1038,(R u121 Z2109 121),(R Z3209 u122 122)⟩,⟨(R Z349 u69 69),(R Z1256 u17 17),Z2387,Z3546⟩,⟨(R u79 Z557 79),Z1510,Z2641,Z3908⟩,⟨(R u79 Z807 79),(R u37 Z1879 37),(R u120 Z2905 120),(R u79 Z807 79)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1081 21),Z2213,Z3293⟩,⟨Z460,(R Z1338 u122 122),(R u79 Z2424 79),Z3611⟩,⟨(R Z614 u108 108),(R Z1547 u96 96),(R u120 Z2680 120),Z3952⟩,⟨Z921,(R u101 Z1936 101),(R u121 Z2937 121),Z921⟩⟩,⟨⟨Z158,(R u21 Z1133 21),(R u37 Z2291 37),Z3327⟩,⟨(R u106 Z498 106),Z1391,(R Z2482 u108 108),Z3670⟩,⟨Z683,(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R Z2777 u53 53) u56 56),Z4058⟩,⟨Z946,(R u101 Z1986 101),(R u121 Z3039 121),Z946⟩⟩,⟨⟨Z188,Z1188,(R Z2354 u42 42),Z3446⟩,⟨(R Z533 u15 15),(R Z1445 u96 96),(R Z2588 u122 122),Z3813⟩,⟨(R u79 Z752 79),(R u100 Z1798 100),(R u120 Z2837 120),Z4133⟩,⟨Z990,(R u120 Z2047 120),(R u121 Z3137 121),Z990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1013 u28 28) u148 148),(R u100 Z2055 100),Z3166⟩,⟨(R Z272 u5 5),(R u120 Z1218 120),(R u106 Z2362 106),Z3500⟩,⟨(R u79 Z543 79),(R u21 Z1456 21),Z2594,Z3820⟩,⟨(R u79 Z772 79),(R Z1817 u97 97),(R u120 Z2842 120),Z4146⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1046 21),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z404,(R u121 Z1277 121),(R Z2408 u15 15),Z3557⟩,⟨Z570,(R Z1521 u32 32),Z2646,Z3918⟩,⟨Z883,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z2910 120),Z883⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1104 85),(R Z2221 u108 108),Z3302⟩,⟨Z473,Z1355,Z2429,Z3637⟩,⟨(R (R Z640 u5 5) u15 15),(R (R Z1574 u15 15) u32 32),(R u120 Z2686 120),Z3960⟩,⟨Z927,Z1958,(R u121 Z2942 121),Z927⟩⟩,⟨⟨(R u100 Z176 100),(R u21 Z1144 21),(R u101 Z2317 101),Z3373⟩,⟨(R u106 Z504 106),Z1424,(R Z2487 u108 108),Z3694⟩,⟨(R Z693 u142 142),(R u106 (R u100 Z1753 100) 106),(R u120 Z2794 120),(R (R Z4070 u32 32) u96 96)⟩,⟨Z967,(R u101 Z1998 101),(R Z3100 u122 122),Z967⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1020,(R u57 Z2080 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z297 u69 69),(R u120 Z1227 120),(R u106 Z2372 106),Z3517⟩,⟨Z547,(R u85 Z1475 85),Z2613,Z3825⟩,⟨Z777,(R (R u100 Z1866 100) u108 108),(R u120 Z2888 120),Z4165⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1062 85),Z2170,Z3259⟩,⟨(R Z429 u137 137),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2413,Z3601⟩,⟨(R (R Z589 u28 28) u140 140),Z1532,Z2656,Z3931⟩,⟨Z898,(R u37 Z1910 37),(R u57 Z2925 57),Z898⟩⟩,⟨⟨Z141,(R u85 Z1108 85),Z2242,Z3317⟩,⟨Z486,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2456 u64 64) u176 176),Z3649⟩,⟨(R u79 Z647 79),(R u79 Z1595 79),(R u120 Z2691 120),Z4031⟩,⟨(R Z932 u81 81),(R u37 Z1969 37),(R u121 Z3026 121),(R Z932 u81 81)⟩⟩,⟨⟨Z181,(R u85 Z1159 85),Z2332,Z3415⟩,⟨Z515,Z1434,Z2541,Z3743⟩,⟨Z714,Z1765,(R Z2804 u117 117),(R (R Z4077 u32 32) u96 96)⟩,⟨Z972,Z2020,Z3105,Z972⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1032,(R u121 (R u106 Z2100 106) 121),(R Z3205 u122 122)⟩,⟨(R u79 Z334 79),(R u57 Z1245 57),Z2382,Z3524⟩,⟨Z554,Z1500,(R (R Z2619 u59 59) u179 179),Z3895⟩,⟨Z795,(R (R u100 Z1870 100) u108 108),(R u120 Z2899 120),Z795⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1077 21),(R (R Z2193 u59 59) u171 171),Z3263⟩,⟨(R u65 Z443 65),Z1328,(R u79 Z2418 79),Z3608⟩,⟨Z603,Z1544,(R u100 Z2676 100),Z3945⟩,⟨(R Z904 u17 17),(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z904 u17 17)⟩⟩,⟨⟨Z152,Z1129,(R u37 Z2284 37),Z3322⟩,⟨(R u106 Z492 106),Z1388,Z2464,Z3665⟩,⟨(R Z669 u69 69),(R u79 Z1599 79),Z2770,Z4055⟩,⟨Z943,(R u37 Z1974 37),(R u121 Z3036 121),Z943⟩⟩,⟨⟨(R u100 Z185 100),(R u85 Z1170 85),Z2344,Z3430⟩,⟨Z522,(R Z1441 u96 96),(R (R Z2563 u58 58) u178 178),Z3756⟩,⟨Z720,(R (R Z1788 u33 33) u36 36),Z2825,Z4126⟩,⟨(R Z983 u81 81),(R u120 (R u100 Z2043 100) 120),(R u57 Z3117 57),(R Z983 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1039,(R u106 Z2148 106),(R Z3210 u122 122)⟩,⟨(R Z375 u136 136),(R u121 Z1265 121),Z2388,Z3547⟩,⟨Z558,Z1517,Z2642,Z3909⟩,⟨(R u79 Z808 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2906 120),(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1083 21),(R Z2217 u108 108),(R u120 Z3295 120)⟩,⟨Z462,(R Z1339 u122 122),Z2425,Z3612⟩,⟨(R Z615 u108 108),(R Z1550 u96 96),(R u100 Z2681 100),Z3953⟩,⟨Z922,(R u101 Z1937 101),(R u121 Z2938 121),Z922⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1140 21),(R Z2299 u173 173),Z3328⟩,⟨(R u106 Z500 106),Z1392,(R Z2483 u108 108),Z3689⟩,⟨Z684,(R u106 (R u100 Z1749 100) 106),(R u120 Z2790 120),Z4062⟩,⟨Z954,(R u101 Z1987 101),(R u121 Z3040 121),Z954⟩⟩,⟨⟨Z258,Z1194,(R u106 Z2356 106),Z3447⟩,⟨(R Z538 u15 15),(R Z1446 u96 96),(R Z2589 u122 122),Z3814⟩,⟨(R u79 Z754 79),(R u100 Z1799 100),(R u120 Z2838 120),Z4138⟩,⟨Z992,(R u100 Z2048 100),(R u121 Z3138 121),Z992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
