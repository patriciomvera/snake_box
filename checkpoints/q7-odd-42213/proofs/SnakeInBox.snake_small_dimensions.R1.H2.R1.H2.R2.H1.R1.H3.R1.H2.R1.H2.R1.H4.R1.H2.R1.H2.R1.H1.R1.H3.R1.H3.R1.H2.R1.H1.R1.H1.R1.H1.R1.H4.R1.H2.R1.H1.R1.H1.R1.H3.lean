import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2611247 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362001475) (lf 57349) (lf 57349)) (lf 56628003282983) (lf 132506252353737) (lf 17181917422)) (node (lf 110512261111941) (lf 132503030833297) (lf 14832853203) (lf 3350935)) (node (lf 29139004465157) (lf 1630403) (lf 123709622460577) (lf 3391869)) (node (lf 85835946946058649289785356) (lf 12175328519692063703106) (lf 139104396091597) (lf 14227767326))) (node (node (node (lf 4630683653) (lf 126457259802696) (lf 4630683653) (lf 4630683653)) (lf 92919941079177) (lf 8043744303020015894674) (lf 3449251)) (node (lf 95117487743109) (lf 103916265447589) (lf 68725987057693) (lf 3539273)) (node (lf 117110136316053) (lf 14295801989) (lf 1892455) (lf 117657408552976)) (node (lf 1318945) (lf 7315628109) (lf 1974385) (lf 15033172003))) (node (node (node (lf 1543626759) (lf 14362173526) (lf 1543626759) (lf 1543626759)) (lf 4094009381) (lf 121510330671253) (lf 3277079)) (node (lf 13825597574) (lf 1548349) (lf 139103322218653) (lf 3211615)) (node (lf 10330320810210796666888) (lf 127007486173319) (lf 66527500754985) (lf 116558433779736)) (node (lf 53330676293661) (lf 7449862223) (lf 2056371) (lf 15771959336))) (node (node (node (lf 22541666230281) (lf 16107044971) (lf 22541666230281) (lf 22541666230281)) (lf 11142328842871013425166) (lf 119311441764505) (lf 3326245)) (node (lf 1812127763) (lf 139100905971885) (lf 52232909938719) (lf 3309935)) (node (lf 972865490711117960) (lf 128107132035271) (lf 1080992019110232232) (lf 109961632350236)) (node (lf 29140078370853) (lf 53331750363153) (lf 208915598770236) (lf 138550545711156)))) (node (node (node (node (lf 1204357) (lf 15435874371) (lf 1204357) (lf 1204357)) (lf 15503532199) (lf 8855446076609906966728) (lf 141304224686305)) (node (lf 110512261243017) (lf 1482931) (lf 1126020867820241050) (lf 3473729)) (node (lf 83418980840616371454885892) (lf 46734412161093) (lf 1153045214430691488) (lf 3383707)) (node (lf 121506840682645) (lf 1925325) (lf 16980484269) (lf 876574))) (node (node (node (lf 11074084997) (lf 13422755912) (lf 11074084997) (lf 11074084997)) (lf 6789194545579406164104) (lf 1531274456545656852) (lf 3211529)) (node (lf 112710479093893) (lf 846777897163571348) (lf 105181121517887267174711324) (lf 3260747)) (node (lf 117110136283269) (lf 56630151028807) (lf 128108608413863) (lf 131951059927056)) (node (lf 53328528793629) (lf 15906513101) (lf 13577312604388730732592) (lf 983075))) (node (node (node (lf 13355786375) (lf 138552827412566) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 990909030104334484) (lf 3424537)) (node (lf 82209907429036952849072136) (lf 68723570860085) (lf 139103053652125) (lf 3440993)) (node (lf 1261025489527685128) (lf 8486466157489704943750) (lf 62129453998121) (lf 10201423896)) (node (lf 53330676293649) (lf 16040714439) (lf 137454121795762) (lf 12080119860))) (node (node (node (lf 79791760605864921497911300) (lf 16912449643) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416622097) (lf 123709622493385) (lf 3506473)) (node (lf 945853788618653843) (lf 138551150149804) (lf 1843297) (lf 3482023)) (node (lf 7969822190145161560200) (lf 128106595147913) (lf 1941739) (lf 126454307012636)) (node (lf 99517413531813) (lf 123709085573321) (lf 1711436585126035516) (lf 14227767360)))) (node (node (node (node (lf 1597587) (lf 16107044931) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 8855446076609906933904) (lf 3227907)) (node (lf 7379454317793767399558) (lf 33538661720085) (lf 53332555816989) (lf 3178821)) (node (lf 99516339626131) (lf 117111747322053) (lf 15906660517) (lf 9663963152)) (node (lf 8117414157133615939724) (lf 1053962173398220994) (lf 62129856897103) (lf 16912449566))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 8560118009301034123400) (lf 121510599237843) (lf 3326223)) (node (lf 17043571204103) (lf 1515699) (lf 139103053766869) (lf 3293521)) (node (lf 7822230220957683957892) (lf 98531217821735768159698950) (lf 1044962122311188646) (lf 10200793112)) (node (lf 35736342749201) (lf 13758931085) (lf 9445818464107210014928) (lf 11274838056))) (node (node (node (lf 891803995215036551) (lf 131956428636256) (lf 891803995215036551) (lf 891803995215036551)) (lf 15906218149) (lf 1540282755446259734) (lf 3391773)) (node (lf 7674566190327676371080) (lf 68723839311925) (lf 9298167940976811278492) (lf 3539297)) (node (lf 119307817394325) (lf 12101424440460528091144) (lf 15638257833) (lf 138548666662936)) (node (lf 123705863905425) (lf 53331750412361) (lf 205616728293462) (lf 116560312827956))) (node (node (node (lf 92919001325703) (lf 16912449656) (lf 92919001325703) (lf 92919001325703)) (lf 35737416605713) (lf 1008925627905638600) (lf 3309867)) (node (lf 29139004465171) (lf 175926223011872) (lf 12986944728738600452128) (lf 3408249)) (node (lf 120407060603027) (lf 7969930299079227113608) (lf 1941613) (lf 10469965852)) (node (lf 12148088997) (lf 123709085573265) (lf 1153060609606910172) (lf 876608)))) (node (node (node (node (lf 2483101701) (lf 16913031292) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929636) (lf 14295916691) (lf 3318163)) (node (lf 42333143932933) (lf 1387141674136010772) (lf 68725987057749) (lf 3408201)) (node (lf 99516339658901) (lf 117111478853765) (lf 129757943185572) (lf 9664225296)) (node (lf 86441664234464075638292494) (lf 7315529805) (lf 132507192058063) (lf 1597475))) (node (node (node (lf 7231862348606289805445) (lf 14228062292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925293) (lf 117112149942421) (lf 3277077)) (node (lf 43433863667727) (lf 12416622745) (lf 139103322218709) (lf 3539285)) (node (lf 47830836387863) (lf 127008023060679) (lf 66528037642343) (lf 10201071640)) (node (lf 35736342732825) (lf 8707854109071898083468) (lf 9445818464106941382832) (lf 117659019165736))) (node (node (node (lf 40133852209159) (lf 15772467302) (lf 40133852209159) (lf 40133852209159)) (lf 8707709976289488437388) (lf 14497276102) (lf 3178789)) (node (lf 7674638256168252833928) (lf 33538661785629) (lf 53332690034719) (lf 3342701)) (node (lf 119307817394313) (lf 114912455614661) (lf 16175145161) (lf 98966515908636)) (node (lf 123156108083344) (lf 53331750395977) (lf 2056411) (lf 12080472116))) (node (node (lf 92918464454789) (lf 62125695639569) (lf 1794139) (lf 3424565)) (node (lf 46731190542357) (lf 1597507) (lf 141302345474265) (lf 3506553)) (node (lf 33537050976269) (lf 8560262142083443753096) (lf 13429788191944845393964) (lf 524318)) (node (lf 11611185285) (lf 114912724066449) (lf 1153060608667254972) (lf 16912449600))))) (node (node (node (node (node (lf 155653) (lf 14362894422) (lf 155653) (lf 155653)) (lf 56627600613383) (lf 123709085524113) (lf 17249050865)) (node (lf 92919001391241) (lf 97318323159184) (lf 16846135515) (lf 3375425)) (node (lf 46732801187861) (lf 1728707) (lf 141302345441441) (lf 3416479)) (node (lf 85837127663781805736280084) (lf 1695949) (lf 139104396091565) (lf 14362001438))) (node (node (node (lf 4630814725) (lf 13422649416) (lf 4630814725) (lf 4630814725)) (lf 128104447402121) (lf 1744981) (lf 3547567)) (node (lf 95118293082253) (lf 103916265447573) (lf 68725718556749) (lf 3162443)) (node (lf 99516339626117) (lf 7822338331541218279556) (lf 61029808136231) (lf 123154966773776)) (node (lf 18144022470681) (lf 7315496973) (lf 13577312605488510992464) (lf 15435874339))) (node (node (node (lf 2617434119) (lf 15772336214) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 990910679573217476) (lf 3293463)) (node (lf 1187857) (lf 35738222026805) (lf 139103053717709) (lf 3318163)) (node (lf 10330320810210796666888) (lf 127008023044231) (lf 57731273269289) (lf 117657945423896)) (node (lf 35736342700049) (lf 14027448519) (lf 1859795) (lf 131952670539816))) (node (node (node (lf 40133852274697) (lf 16108052592) (lf 40133852274697) (lf 40133852274697)) (lf 1450033) (lf 123709622509769) (lf 3326247)) (node (lf 12013707411) (lf 139100905971869) (lf 52232641437727) (lf 3342703)) (node (lf 972878685320454292) (lf 114912455614601) (lf 1925227) (lf 116558702215196)) (node (lf 29139809902597) (lf 62127843385361) (lf 208915598639164) (lf 548928)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 127004935774343) (lf 8265082710607389065360) (lf 141304157569248)) (node (lf 6198790635083801870468) (lf 12148170899) (lf 1810525) (lf 3506497)) (node (lf 86321931657363) (lf 46734143692805) (lf 1153045214430625952) (lf 83572547584016)) (node (lf 121506572181645) (lf 1695939) (lf 15906480301) (lf 1925150))) (node (node (node (lf 13221568645) (lf 138551887888456) (lf 13221568645) (lf 13221568645)) (lf 8560118009301034123428) (lf 186923151433748) (lf 3293449)) (node (lf 112711552966797) (lf 828761849185206420) (lf 123709890978005) (lf 3293515)) (node (lf 6641530511650192507012) (lf 56630687899719) (lf 131407143526599) (lf 9664659472)) (node (lf 18144022437905) (lf 14027432077) (lf 132507192107217) (lf 16912449571))) (node (node (node (lf 11208351879) (lf 126458870415456) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 990910679573102740) (lf 3473689)) (node (lf 82209907429036952849055752) (lf 68723570860061) (lf 9298167940976811344076) (lf 3473761)) (node (lf 1261025489527668744) (lf 1646665) (lf 66527500509225) (lf 15771828248)) (node (lf 88521223381137) (lf 13893165199) (lf 991335) (lf 12080144436))) (node (node (node (lf 84122371432583) (lf 16913358972) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446959) (lf 123709622493337) (lf 3522857)) (node (lf 1220629) (lf 138551150084252) (lf 53332690051153) (lf 3539313)) (node (lf 17044376608787) (lf 128107132035209) (lf 1958123) (lf 10469859356)) (node (lf 95119098552453) (lf 132505178595529) (lf 139105067180253) (lf 14362001472)))) (node (node (node (node (lf 106662426886276) (lf 983107) (lf 106662426886276) (lf 106662426886276)) (lf 26940786647049) (lf 8855446076609772716176) (lf 3252619)) (node (lf 7379454317793767399556) (lf 169328817643556) (lf 68725718605909) (lf 3293509)) (node (lf 117108525670547) (lf 13758963909) (lf 15637979301) (lf 92368640737296)) (node (lf 8117414155484147122316) (lf 1679437) (lf 62129856897071) (lf 11274616867))) (node (node (node (lf 11074183301) (lf 14227955796) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034107016) (lf 119311307530389) (lf 3457297)) (node (lf 25840603766799) (lf 1515687) (lf 121510733455517) (lf 3391829)) (node (lf 17044108140563) (lf 118211393167559) (lf 1071984270166769830) (lf 10200834072)) (node (lf 53328528793617) (lf 15906611405) (lf 9445818464107210014896) (lf 13087604776))) (node (node (node (lf 1122313) (lf 15033368672) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 118761685926086) (lf 3440925)) (node (lf 7674638247921714299016) (lf 35738221912093) (lf 9298154428528259072156) (lf 3178861)) (node (lf 119307280490633) (lf 12101532526851584983048) (lf 132506789404873) (lf 10469228572)) (node (lf 88521156264080) (lf 62127843434569) (lf 25233924200) (lf 117659824472116))) (node (node (lf 110511187370119) (lf 62126769446957) (lf 977398781112287384) (lf 3326251)) (node (lf 46732801122323) (lf 1441187618913386528) (lf 1585320401457250336) (lf 3424633)) (node (lf 14631010459) (lf 8560226109437932765320) (lf 68727060930637) (lf 138548935098396)) (node (lf 11342749829) (lf 132505178595473) (lf 1153060609606910140) (lf 1925184)))) (node (node (node (node (lf 4630585349) (lf 116561655005256) (lf 4630585349) (lf 4630585349)) (lf 10920940888539839889416) (lf 14698602707) (lf 3326211)) (node (lf 9887797121270329483268) (lf 1387141674136010772) (lf 53332555767837) (lf 3424585)) (node (lf 117108525703317) (lf 13490495621) (lf 127558517031076) (lf 13087408144)) (node (lf 10551960966121102983190) (lf 5436448781) (lf 16175194319) (lf 13422362659))) (node (node (node (lf 1105927) (lf 138552693194836) (lf 1105927) (lf 1105927)) (lf 1917100) (lf 121510599237829) (lf 3293461)) (node (lf 9961593105863934074886) (lf 12416524441) (lf 123709890928797) (lf 3359063)) (node (lf 47830433718279) (lf 118210990497927) (lf 62129454243913) (lf 10201096216)) (node (lf 53328528777241) (lf 1695823) (lf 9445818463007429755056) (lf 123156577386536))) (node (node (node (lf 40134925950983) (lf 131956831289446) (lf 40134925950983) (lf 40134925950983)) (lf 3288719399) (lf 14430126278) (lf 3195173)) (node (lf 1204243) (lf 68723570810925) (lf 53332690001999) (lf 3162479)) (node (lf 119309428072601) (lf 119310502125765) (lf 16175145129) (lf 10469507100)) (node (lf 303139) (lf 62127843418185) (lf 2072701) (lf 15772057652))) (node (node (lf 110510650499205) (lf 62126769446929) (lf 6376104027) (lf 3473717)) (node (lf 29138736029701) (lf 565315) (lf 141302345474257) (lf 3539321)) (node (lf 51129237020685) (lf 876621) (lf 16980517101) (lf 548894)) (node (lf 12148056197) (lf 132506252353741) (lf 2105595) (lf 13422362691))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033172035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10847144907794593103878) (lf 132505178546321) (lf 17249050849)) (node (lf 110511187435657) (lf 131953275011240) (lf 14832853147) (lf 3408193)) (node (lf 46732801122309) (lf 1859779) (lf 1153045214430691536) (lf 3441021)) (node (lf 85837127663781805736230924) (lf 1679555) (lf 132507057627309) (lf 15033171998))) (node (node (node (lf 9463472261) (lf 15772221512) (lf 9463472261) (lf 9463472261)) (lf 97318121808009) (lf 51132995510293) (lf 3383707)) (node (lf 112710479126669) (lf 101716973625493) (lf 68725718556701) (lf 3195211)) (node (lf 117108525670533) (lf 1630279) (lf 131407277777095) (lf 126453501706256)) (node (lf 18144022470673) (lf 14027432133) (lf 13577312605488510992432) (lf 1925155))) (node (node (node (lf 9597689991) (lf 131955757547606) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 990910679573217428) (lf 3375385)) (node (lf 44531361882121) (lf 35738222026781) (lf 121510330736797) (lf 3375457)) (node (lf 1261025489527685140) (lf 7896134315035445444742) (lf 66528037642313) (lf 123155503644696)) (node (lf 53328528744465) (lf 16040730831) (lf 1859763) (lf 11275272232))) (node (node (node (lf 40134926016521) (lf 983147) (lf 40134926016521) (lf 40134926016521)) (lf 35737416622121) (lf 123709622509721) (lf 3424553)) (node (lf 14161191059) (lf 139100905906333) (lf 12913153249393756520526) (lf 3441009)) (node (lf 972878684850651272) (lf 128107668906183) (lf 893035) (lf 117658213859356)) (node (lf 10773096719422698307588) (lf 62128917192721) (lf 1711436585126035516) (lf 1597504)))) (node (node (node (node (lf 1204359) (lf 1925187) (lf 1204359) (lf 1204359)) (lf 15503515783) (lf 8855378520966094717072) (lf 3162371)) (node (lf 7379382255801213173892) (lf 1466515) (lf 53332555817045) (lf 3522881)) (node (lf 99516071190675) (lf 11953832472922519257092) (lf 1153045214162190496) (lf 85771570872336)) (node (lf 6936696433977169445004) (lf 1794255) (lf 9298240007368015970476) (lf 16107044894))) (node (node (node (lf 10000375941) (lf 117661971955796) (lf 10000375941) (lf 10000375941)) (lf 8560081976655523119240) (lf 186922681532436) (lf 3178765)) (node (lf 918828891648401540) (lf 846776247694688404) (lf 139103322218715) (lf 3342667)) (node (lf 7822122132367603810436) (lf 47833655336967) (lf 1071984270166999238) (lf 138548129792016)) (node (lf 35736342749209) (lf 14832738501) (lf 141303419347153) (lf 98967321215016))) (node (node (node (lf 13355835527) (lf 15033262176) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 1761367) (lf 3490073)) (node (lf 114909770817679) (lf 35738221977645) (lf 8265136760400524181660) (lf 3490145)) (node (lf 88520954912905) (lf 57729796874309) (lf 16175145191) (lf 131951596797976)) (node (lf 123705863938201) (lf 16040714383) (lf 991319) (lf 13087703092))) (node (node (node (lf 92918464454791) (lf 16107110512) (lf 92918464454791) (lf 92918464454791)) (lf 35737416605737) (lf 119311307448473) (lf 3162411)) (node (lf 29138736029715) (lf 35738221944865) (lf 1585320401457348688) (lf 3252619)) (node (lf 32437673631771) (lf 128107668906121) (lf 1925347) (lf 15771861020)) (node (lf 11611218085) (lf 114912858284177) (lf 141304224653501) (lf 15033172032)))) (node (node (node (node (lf 1089541) (lf 1597560) (lf 1089541) (lf 1089541)) (lf 57727649128485) (lf 14430150867) (lf 3260675)) (node (lf 24740957921293) (lf 169328817643540) (lf 68725718605853) (lf 3342661)) (node (lf 117110136283283) (lf 112713432342661) (lf 15906414757) (lf 98965710602256)) (node (lf 8117414157133615890572) (lf 5436448837) (lf 13503516619794991923246) (lf 12080021539))) (node (node (node (lf 13221666949) (lf 15772319828) (lf 13221666949) (lf 13221666949)) (lf 876591) (lf 121510330785989) (lf 3522833)) (node (lf 43432789811215) (lf 12349489318) (lf 139103053766813) (lf 3424597)) (node (lf 47830433718291) (lf 127007486189767) (lf 1071983720075411622) (lf 92369177608216)) (node (lf 53330676293663) (lf 14832738445) (lf 8892402629997261095088) (lf 109962437656616))) (node (node (node (lf 22541129293831) (lf 138553498501216) (lf 22541129293831) (lf 22541129293831)) (lf 15906349229) (lf 14497276114) (lf 3522845)) (node (lf 7674638256168252850316) (lf 68723839311917) (lf 9298167940976408625308) (lf 3244397)) (node (lf 119309428007061) (lf 12101532530700077023240) (lf 132506789404841) (lf 10469269532)) (node (lf 123156108116120) (lf 62128917192783) (lf 2072827) (lf 123157382692916))) (node (node (lf 110512261111943) (lf 35737416572945) (lf 1008925627905540248) (lf 3359023)) (node (lf 15944596496389) (lf 175926222913568) (lf 1585320401323032608) (lf 3449251)) (node (lf 14631002258) (lf 8560262138234951729288) (lf 68727060930605) (lf 11274616862)) (node (lf 99517413499013) (lf 123709085556937) (lf 1153060609606779068) (lf 16107044928)))) (node (node (node (node (lf 2483134469) (lf 117661166649416) (lf 2483134469) (lf 2483134469)) (lf 10920940892388331929608) (lf 14430134419) (lf 3350935)) (node (lf 9887797121271134789636) (lf 101716973740197) (lf 68725987057741) (lf 3457353)) (node (lf 99516071190661) (lf 14295867589) (lf 129757540286628) (lf 109960827043856)) (node (lf 10551960966121102983182) (lf 6241755205) (lf 16040911055) (lf 14227767331))) (node (node (node (lf 1543577607) (lf 123159664394326) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 121510599237781) (lf 3326229)) (node (lf 113809185431687) (lf 101716973658265) (lf 139103322218701) (lf 3277149)) (node (lf 10256777031044682629126) (lf 127007083520135) (lf 62129454243881) (lf 13087473688)) (node (lf 35736342732817) (lf 6376005711) (lf 2056419) (lf 126455112319016))) (node (node (node (lf 22541666164741) (lf 15436021862) (lf 22541666164741) (lf 22541666164741)) (lf 3288719375) (lf 123709622509781) (lf 3227941)) (node (lf 1543675923) (lf 68723570810909) (lf 53332690001951) (lf 3211631)) (node (lf 119309428007049) (lf 110514274869385) (lf 15638012073) (lf 10469531676)) (node (lf 319523) (lf 62128917192781) (lf 68726792364093) (lf 131953475846196))) (node (node (lf 92919001325701) (lf 97318390276241) (lf 6241869851) (lf 3506485)) (node (lf 46730922074117) (lf 581699) (lf 123709890896033) (lf 3187075)) (node (lf 51131384569877) (lf 745551) (lf 16175177933) (lf 1597470)) (node (lf 810742502202318980) (lf 123709085556881) (lf 2105583) (lf 14227767363))))) (node (node (node (node (node (lf 1106053) (lf 15033983072) (lf 1106053) (lf 1106053)) (lf 11342766215) (lf 132506252353681) (lf 17248952545)) (node (lf 110512261177481) (lf 131953274978448) (lf 16846119067) (lf 3440961)) (node (lf 83418980732527781374738436) (lf 1613893) (lf 1013430876934635680) (lf 3539325)) (node (lf 103914654638229) (lf 1794253) (lf 16980484301) (lf 15435874334))) (node (node (node (lf 10000343173) (lf 131954818023496) (lf 10000343173) (lf 10000343173)) (lf 101716168319113) (lf 186923151433796) (lf 3178761)) (node (lf 112711552868493) (lf 846777897163571364) (lf 105181121531399715726917660) (lf 3244363)) (node (lf 117110136348821) (lf 47834058006599) (lf 131407277777063) (lf 15771762704)) (node (lf 35736342749213) (lf 14832771277) (lf 13577312605488242360368) (lf 16107044899))) (node (node (node (lf 11208302727) (lf 14362280022) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 972894631594852500) (lf 3408153)) (node (lf 82208726765350394861289480) (lf 68723839311931) (lf 139103053717661) (lf 3408225)) (node (lf 1261021641035644936) (lf 8486430125394151096454) (lf 66528037642281) (lf 126454038577176)) (node (lf 53330676293657) (lf 14027448463) (lf 1728691) (lf 138549740404776))) (node (node (node (lf 40134926082057) (lf 1925240) (lf 40134926082057) (lf 40134926082057)) (lf 62125695688745) (lf 119311441666201) (lf 3457321)) (node (lf 12013756563) (lf 103915929829532) (lf 12913148743045081579550) (lf 3457393)) (node (lf 972878685320454280) (lf 119310502125705) (lf 909419) (lf 123155772080156)) (node (lf 10773132750418740527108) (lf 101553901283135817486237712) (lf 1711436585126035516) (lf 13422362688)))) (node (node (node (node (lf 1597575) (lf 1925315) (lf 1597575) (lf 1597575)) (lf 126455112851590) (lf 8855446076609906966672) (lf 3187075)) (node (lf 7379454317793297612932) (lf 1482805) (lf 68725987057755) (lf 3547567)) (node (lf 117108257235091) (lf 11953868503918561476612) (lf 1892579) (lf 9663922192)) (node (lf 8117288054694580748428) (lf 1794243) (lf 1957999) (lf 983070))) (node (node (node (lf 11074117765) (lf 123159530176596) (lf 11074117765) (lf 11074117765)) (lf 8560118005452542083208) (lf 1531274456545656852) (lf 3293455)) (node (lf 918828892453707908) (lf 846777897163456660) (lf 123709890977949) (lf 3178833)) (node (lf 7822230218758660702340) (lf 56629748359175) (lf 1071984270166999206) (lf 85772107743256)) (node (lf 53328528793625) (lf 15906480325) (lf 141303419117745) (lf 11274813480))) (node (node (node (lf 13356032135) (lf 15772418144) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 52232641372183) (lf 3522841)) (node (lf 6493974569610265067656) (lf 35738221977629) (lf 9298167940976811344028) (lf 3514795)) (node (lf 101715631349909) (lf 12101532530700077023300) (lf 15638257865) (lf 10201530392)) (node (lf 123705863938193) (lf 1712209) (lf 843863) (lf 109963242962996))) (node (node (node (lf 110510650499207) (lf 138554572243056) (lf 110510650499207) (lf 110510650499207)) (lf 62125695672361) (lf 123709622395033) (lf 3244331)) (node (lf 46730922074131) (lf 175926223011888) (lf 1585320401457348640) (lf 3309943)) (node (lf 50029859676187) (lf 8560262142083443769540) (lf 2056427) (lf 131951865233436)) (node (lf 99517145063557) (lf 132506252353743) (lf 139104127525053) (lf 15435874368)))) (node (node (node (node (lf 1409359877) (lf 16912449603) (lf 1409359877) (lf 1409359877)) (lf 57727649128457) (lf 14698586323) (lf 3293443)) (node (lf 42333143965709) (lf 169328347742228) (lf 53332555767885) (lf 3342663)) (node (lf 86321931657349) (lf 14295834821) (lf 129757943185604) (lf 9664200720)) (node (lf 52228882915351) (lf 6241787981) (lf 16175194343) (lf 524323))) (node (node (node (lf 13221798021) (lf 131955623329876) (lf 13221798021) (lf 13221798021)) (lf 10994736881380318609442) (lf 121510330785941) (lf 3178773)) (node (lf 25840603750407) (lf 12416622761) (lf 123709890928845) (lf 3490133)) (node (lf 17044108140551) (lf 113812943986823) (lf 1908841) (lf 98966247473176)) (node (lf 18143888220177) (lf 15906480269) (lf 9445818464107209818288) (lf 116559507521576))) (node (node (node (lf 22541666164743) (lf 15435915366) (lf 22541666164743) (lf 22541666164743)) (lf 15906218125) (lf 118761685926086) (lf 3522847)) (node (lf 7674638256168252850312) (lf 68723839311901) (lf 53332690034775) (lf 3309933)) (node (lf 101715631349897) (lf 12101532530700077006856) (lf 128108608430249) (lf 92369446043676)) (node (lf 123156108116112) (lf 62127843434513) (lf 16980599003) (lf 126455917625396))) (node (node (lf 84122371432581) (lf 62126769446953) (lf 1008925627771322520) (lf 3391797)) (node (lf 29139004497941) (lf 1441187618913386528) (lf 123709890961617) (lf 3473785)) (node (lf 1286173) (lf 8560262142083443769480) (lf 13429734148749316948012) (lf 12080021534)) (node (lf 12148121765) (lf 132505178579145) (lf 1139548160517701820) (lf 983104)))) (node (node (node (node (lf 2483200005) (lf 123158724870216) (lf 2483200005) (lf 2483200005)) (lf 10920940892388331913224) (lf 14698569875) (lf 3416479)) (node (lf 86321394720901) (lf 99517816152213) (lf 53332555702301) (lf 3490121)) (node (lf 117108257235077) (lf 13758931077) (lf 129757942939812) (lf 116557896908816)) (node (lf 10551960966121102950414) (lf 7315497029) (lf 1080995317913796814) (lf 14362001443))) (node (node (node (lf 4764803079) (lf 126458199326806) (lf 4764803079) (lf 4764803079)) (lf 3288703013) (lf 119311307415701) (lf 3211543)) (node (lf 13825605775) (lf 101716906541208) (lf 123709890863261) (lf 3293533)) (node (lf 1253401) (lf 127008023109831) (lf 66527500755017) (lf 109961363914776)) (node (lf 53328528777233) (lf 7449731143) (lf 2056403) (lf 11275165736))) (node (node (node (lf 40133852209157) (lf 138553901154406) (lf 40133852209157) (lf 40133852209157)) (lf 7449468967) (lf 119311441764553) (lf 3309861)) (node (lf 1812111379) (lf 103915996946589) (lf 53332689936415) (lf 3285391)) (node (lf 828750302635262088) (lf 119311039013063) (lf 132506789159081) (lf 13087506460)) (node (lf 1351717) (lf 62128917192777) (lf 208915598770268) (lf 12080578612))) (node (node (lf 110511187370117) (lf 132503030833321) (lf 6376087579) (lf 3522869)) (node (lf 46732801155093) (lf 1614019) (lf 141302345441489) (lf 3219847)) (node (lf 51131384569869) (lf 876635) (lf 16175177901) (lf 13422362654)) (node (lf 1368103) (lf 132505178579089) (lf 2056431) (lf 14228676692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb3c2fb84c70ee1 0x1bd436448738582 0xb7c15748758c92 0x6320fac12303ea) (w 0x114243bc24d049e 0x52432286250d76 0x2b243cc4dd0c4b 0x1374228487b8762)) (q (w 0x21fe07f829490fb 0x1c02440c7090d75 0x221636388838e06 0x64a443c4ef0bbe) (w 0x14ba444c3b1075a 0x16fc300488b8b8a 0x223e2bd85f0911b 0x17c20c7c175031d))) (q (q (w 0x89c15448918baa 0xccc22c4893855a 0x225e18c8446912b 0x4e443e48998252) (w 0x1f742bd87e090fb 0x20a423688389137 0x11bc414489d8e9e 0x22863a7889f90a6)) (q (w 0x194a328c7030ca1 0x1a12329c6790dea 0x1bfc35248a38e06 0x229e2ea85f4914b) (w 0x19e2362c7090d89 0x119c41e46798dea 0x11bc40e48a9903e 0x142454c8a908ca)))) (q (q (q (w 0x1c0c35948ab8676 0x145a457c6c7115b 0xaec3d748b18aba 0x1b1435d48b38e72) (w 0x1b1610485308d77 0xce429848b58672 0x1cfc45a8734916f 0x1b3245cc7470e86)) (q (w 0x22f634588bb8d9e 0x228c33b48bf89e6 0x1cd42ab88b89183 0x115a45cc7470e7e) (w 0x1bd435a48c38672 0x231e1888442918b 0x1162464c5d50be5 0x181445348cb8676))) (q (q (w 0x1d640908762919b 0xc46188844a919f 0x234624585710bed 0x190a469c57b0bf1) (w 0x1b0c35546198c32 0x190e11b83810ce2 0x4a46ac2070569 0x187433948d78676)) (q (w 0xb8c2fa4673846e 0x46408d87d091b3 0x131c22248cf919e 0x237614482a891b7) (w 0x237e15c82bb0f59 0x19da470c2450475 0x205400948e38e06 0x239615d87be902b))))) (q (q (q (q (w 0x239e26485810bf1 0x1adc474c6cf0cf9 0x23b6216829711d7 0x23be4148467108d) (w 0xaa2478c8af09e9 0x1acc21648f385c6 0x1b3c35b48f58c3e 0x235e18088d691ef)) (q (w 0x1a1c47cc6f50de5 0x23f645686f091f7 0xad247fc1cd02c1 0x12f428249018b8e) (w 0x19c633882369207 0x2362482c4b91199 0x5c424448d98982 0x1df40094907883e))) (q (q (w 0x23ce14488f28efb 0xa5433cc6790e09 0xb74485c5e31213 0x1c12486c0f70942) (w 0x19e42f1490f8dea 0x178a489c29b1223 0x131418849158942 0x246618b8446922f)) (q (w 0x58248dc8c10529 0x122c2f1491d810a 0xe941d48516923f 0x248e45187009243) (w 0x19e4149492585e2 0x5a608b8168924f 0x24a633286f50d0d 0x146a495c91b05ed)))) (q (q (q (w 0x2444149492d862e 0x24c616e84a1125f 0x2422499c0291259 0x24d622285e301d6) (w 0x1b7249bc1b50e61 0xd3a36ec381114a 0x1bd434d4939860e 0xd5449ec6c91277)) (q (w 0x25062ea8600927f 0x18424a1c0650e15 0x2516002866f0dda 0x251e2b883070a2d) (w 0x1a8c3078691061d 0x9442c649498702 0x8ca4a5c5170a36 0x25362c6824b04a2))) (q (q (w 0x19924a7c2e10475 0x254637286658dea 0x17824a9c48b0891 0x1c042f149558ae2) (w 0x22142f147018c3e 0xa4a4acc4f512af 0xa24155495b85a2 0x257e457842692bb)) (q (w 0x14624b0c5870a2d 0x7dc15349638b0e 0x259e172823a92cb 0x3a230dc61d0c35) (w 0x17642e4461d8516 0x187c359842692d3 0x183c348830c92d7 0x25be0ef851a92db)))))) (q (q (q (q (q (w 0x10aa4b8c5d70b91 0x146a4b9c49b0206 0x77c14b4975860e 0x221644284f492ef) (w 0x25e627788bd05e1 0x177a457c8af09dd 0x10ac35a86210e0a 0x249649285e292f7)) (q (w 0xa544bec8c105e1 0x26061ef84f492ff 0x16cc1e185850721 0x13ba4c1c3010b72) (w 0x92c2d8498592ae 0x248c2f049878b72 0x21e24c4c2d105ee 0x1b3c34f48798272))) (q (q (w 0x193a4c5c6690d3f 0x26360a5864f8c46 0x1c124c7c0f90eb1 0x244443f4991918a) (w 0x1844002491185a2 0xb4448546118c26 0x264e0ef851e8c27 0x109a4cac5710bbd)) (q (w 0x177a310c6210d6a 0x3ac21446b5873e 0x266614482a6932f 0xd52335c6230cd5) (w 0x19c4cdc3df0a92 0x267e07f8296933b 0x8da311c6230cfd 0x7dc4cc467f928a)))) (q (q (q (w 0x26860ef8974928b 0x268e3d789110f59 0x269630f86b30855 0xf7c1a749a78d8e) (w 0x19be33782369353 0x8ea353c6a70701 0x248c2f449ab85be 0x1b9e37486e6935b)) (q (w 0x1c0c32349af8d96 0x93415447038cee 0x1a76374869c9363 0x3fc4c749b38c96) (w 0x26d60518258931f 0x6524dbc9b30295 0x16242fb409f813e 0x19c03187129373))) (q (q (w 0x19c4db899a9377 0x26de43a84f49337 0x10b24dec5890a31 0x6ec3ad49bf860e) (w 0x22b432349c1838e 0x271624b84269387 0x183e307860d0009 0x199a4e3c49b0855)) (q (w 0x272632586678dd2 0x1836002896d0c19 0x1a124b6c56f0475 0x273617b89cb8e02) (w 0x273e21589c30289 0x267a4e8c9c30855 0x6bc43c49d383b6 0x192637a864890f3))))) (q (q (q (q (w 0x275e0a289d58d0e 0x1ace17b88a30d65 0xd42451c41508a9 0xc8428d4351860e) (w 0x276e4ea814893b3 0x52a4eec41f12d1 0x28c06a49df81f6 0x187c33b829493c3)) (q (w 0x19de47482948c3f 0x278e0a288e98c9a 0x13ca4f2c4310b91 0x5224f3c4510d76) (w 0x1c0432349b39366 0x27ae190844a93d3 0x110a4f6c31706f1 0xa342e449ef862e))) (q (q (w 0x8243d749f18832 0x26364c686d093e7 0x10224fac67d0529 0x72c06780d7014a) (w 0x27e645e84f493ef 0x242a478c8f112e5 0xd524fdc2dd0206 0x6d44c249fd80a6)) (q (w 0x10aa500c2d113ff 0x25f41494a0381d6 0xb740d4898492fb 0x15d416d85e0940b) (w 0x19de33b86b6940f 0x1b0235bc4dd1401 0x139e2738381114a 0xbda452c27b05e5)))) (q (q (q (w 0x1b3636686cf0d16 0x9d417b4a0189ea 0x282e16e875a9413 0xaaa506c24d05d5) (w 0x24242f04a0f83f6 0x28462c585169213 0xbda509c3c30a0d 0x6e417b4a1593ae)) (q (w 0x12944fd4a1785ae 0x26464c885e29433 0x28762528a1b8856 0x152410e89c90295) (w 0x19c10e4a1f80ce 0x10aa511c5491443 0x289e07c8a25894a 0xd52514c5c50a39))) (q (q (w 0x5bc3214a2b87c6 0x143c2984a2d82da 0x48c1758998945f 0x106c22942eb8066) (w 0x28ce20e84569463 0x28d603380610e39 0xad250ec0f91439 0x93c0ca4a37809e)) (q (w 0x1bd637a86e49473 0x83a51dc20f1201 0x28f622b82b5146e 0x60a14cc2dd0531) (w 0xc9429a4a3f82de 0x59c01381629483 0x2916245844a9487 0x28361558a0d0551))))))) (q (q (q (q (q (q (w 0x1a6e2d486f50d35 0x228a379c90f0de5 0x150441046f588ba 0x15ec2f9490f8a96) (w 0x29262328166948f 0x111a525c0490a61 0x17141534a4d8242 0x29461838356949f)) (q (w 0x28b230dc61b0009 0x6940c18185012a 0x143c2a68530812b 0x294e125851c945b) (w 0x210a52ac06506ad 0x83415a4a578b9a 0x296e2e6884894b3 0x297620085590b75))) (q (q (w 0xaaa52fc33d06ed 0x9d439449b19362 0x1a3c346472984ee 0x33a530c2f30d1b) (w 0x1112531c0470096 0x40c5124a658972 0x29a6287852c94cf 0x195a535c2790fe9)) (q (w 0x23ec17a46578d1e 0x217c16b876894db 0x152c2a3882694df 0x29ce2de851c94e3) (w 0x30243dc03110f5 0xc041a44a758096 0x167e2b5859e8693 0xd121a3c301068d)))) (q (q (q (w 0xc0c21043458602 0xc8e17f83228843 0x163253bc4631129 0x15942bc458d8ad2) (w 0x15de2b285768af3 0xc3a102c1dd0409 0xbec186430f85f6 0xcc617e8330861b)) (q (w 0x7922cac5670b29 0x76c0f341e583b6 0x29e623188ca83cf 0x25324c1c2391305) (w 0x1284502494d8ad2 0x185e30b8004940b 0x8da002c6150009 0x19d413042378cda))) (q (q (w 0x1856351838084c3 0xe02336c6a50701 0x1aac1c046758d52 0xe0635683808d47) (w 0x9822e8c6ef0ba1 0x1ba431942618e12 0x1936367864c8c67 0x18d232ac68f0ca9)) (q (w 0x1bf436d46358d1e 0x8de37e82368d1f 0x196a30ac6fd0c29 0x1bfc336465b8dfe) (w 0x1976376865c8cdb 0x19d2002c6df0009 0x1b0c31546758dbe 0x18be361862e8c57))))) (q (q (q (q (w 0x1a4a31dc6c30c75 0x1b0c35846938d86 0x1aa636186be8d4b 0x1a8a30bc6c30c2d) (w 0x1a0431846a38d86 0x198634086608c63 0x18f2331c6810cc5 0x203c009463d8d02)) (q (w 0xe2e1c580128d03 0x4a181c3030025 0x1e6400942ff85fe 0xbe617c80128d57) (w 0x4a180c3010025 0xe140094305860a 0xe3e1c78012870b 0x4a356c7b30025))) (q (q (w 0x1f9400946b18ffe 0x1b0e40c80128d7f 0x4a367c8030025 0x1cf400946db9016) (w 0x1ba640380128dbf 0x4a376c7cd0025 0x1d7c00946ef8e36 0x4600883908027)) (q (w 0xe42005c00b0721 0xb443b9400f801e 0x15644f64391859e 0x4440a46fd8802) (w 0x1bfe433800b001e 0x1564200831b06f1 0x40c167892a8e13 0x15f41fd85b08e37)))) (q (q (q (w 0x1d7e47d82f08e7b 0x1e66200855f06ed 0x138627184e10d45 0x1d62271c1ef0555) (w 0x14123d9c2d105ae 0x238411747cd87de 0x8242aa87e58462 0x165c2aa888a8fff)) (q (w 0x201e104852e9007 0x202e2ad850f0b2e 0xf9410f89510b51 0xad2407c27900c2) (w 0x71c4c0481994c6 0xa9e01982a69257 0x10a24a8c3df06ad 0x126c07c814b1386))) (q (q (w 0x804101867e9387 0xf541ee83808403 0x27b607a814a8cff 0x234627a88d10b51) (w 0xbda531c4d909dd 0x159c2d24a7b84ee 0x76c10c4a7d8aca 0x3e42154a7f83ba)) (q (w 0x143204a818936 0x1b5c2bc4641827a 0x199c37b45798d46 0x12342134a838ba6) (w 0x2a1e2468a62950b 0x2a2607781330289 0xab24d3c9a709dd 0x1431c4a8b83be)))))) (q (q (q (q (q (w 0x18e619b8370800b 0x231a546c33308a5 0x4a422248c78986 0x3c00886be951f) (w 0x122c2154a918016 0x2a561ee84f49527 0x2a5e02b81370291 0x254a54cc0670291)) (q (w 0x126427a495381d6 0x15942f088689537 0x2a7e0758444953b 0x2a86093845f0889) (w 0x109a165c2cb0bc5 0x3ac0a54aa385f6 0x2a9e14482ac954b 0x1abe1f386150d5d))) (q (q (w 0x2aa620a845f08a9 0x86a555c6031281 0x178a556c1dd03b6 0x140844aaf858e) (w 0x17407e814a800b 0x2ace32786fa9563 0x86a55ac5970b71 0x180c3fa4ab780ce)) (q (w 0x9740cf4ab98ff2 0x97655985d2833f 0x154c559c3390a59 0x10542244abb8b2e) (w 0x2afe16082f0957b 0x2a82560c06706a9 0x3740024aa1882a 0x2b1601b82fe9587)))) (q (q (q (w 0xbc2563c0670295 0x117c4614ac9858e 0x4a43614acb882a 0x52c4e4821e959b) (w 0x2b4634f86f8959f 0x174a569c5970a65 0x2b5e17b8ad591f6 0x2502548c7f31521)) (q (w 0x160c4644ad98b36 0x180c4534adb85c2 0x2b7e008830095bb 0x5221ccc3990bbd) (w 0x9b43384ae190ea 0x180c56d4ae384ca 0x2c00786ce95cb 0xd5a573c8430022))) (q (q (w 0x2b2249ec4f3127a 0x14b2574caaf1246 0xce42cb845b0b86 0x24a410e4aeb8aa6) (w 0xcec22b492985ea 0x2bbe20a845295db 0x2b6c11d4af18676 0x105422d4adb8c06)) (q (w 0x24fe49f84f495e7 0xc1c3278aa51579 0x24f6279893d0da2 0x2a96324868705e1) (w 0x1bfa57ac9d50295 0xd5a57bc4c9096a 0x87a57cc64b0d3a 0xfdc37f4afb8cce))))) (q (q (q (q (w 0x2ac43084afd87d6 0x249254bca971512 0x13ba57fc4a105ae 0x27240a44b01917a) (w 0x2c0e1e184089393 0x1802582c49909dd 0x116a583c56b0ade 0x21d42794b09864a)) (q (w 0x115a586c14b1617 0x4a40094b0f8686 0xcec56f4013824e 0x4541804adf8666) (w 0x2c4e20a88989623 0xbda58ac31506f1 0x26b616a8575135a 0x4a58bc33908b1))) (q (q (w 0xac1b74013822a 0x9d45354b1986ee 0x2c6e08a844694d7 0x2502153c2a70551) (w 0x10741814b1d8b3e 0x16042618890963f 0x2c8e07c87649643 0x1b5a592c26905e9)) (q (w 0xd3c3fd4b278d26 0x13ca594c2fd05f6 0xb442f04b2b89be 0x13541c384ce965b) (w 0x135645d86f8899f 0x35406b8025015d 0x2cbe1f4850c804b 0xb41da818b015d)))) (q (q (q (w 0xb606880d70492 0x112a06bc6090be1 0x119422a418b8972 0x2cc62b8851e8493) (w 0x16ea525c0471495 0x13542794b338afa 0x2cde2c485f2966b 0x1b1c59cc8ad14cd)) (q (w 0x269a59dc49909de 0x240422b4b3d8936 0x2d061f285a8967f 0x11525a1c0730605) (w 0x26bc27a4b45883a 0x14fc3de4b478b4e 0x22142f44b498f6a 0x2d2e2a287c2910b))) (q (q (w 0x2d3608581170d59 0x2d3e0da84dd09e5 0x283a5a8c50f0a31 0x4443564b538252) (w 0x2d5e18b844a96ab 0x283a5acc4150885 0x11a44f74b5b8246 0x2d762348b5693df)) (q (w 0x25125afc4010b75 0x48c5aa4b6185be 0x2d8e200850c96ab 0x11ec2154b6588c6) (w 0x2da628785c896cf 0x2dae22180350889 0x5a24e1c1bb1385 0x6ec27a416980fa)))))))) (q (q (q (q (q (q (q (w 0x2a8e24c8aa296db 0x2dbe20084630a09 0x112a5b8c5cd1001 0x26a25b9c1250632) (w 0x2dd617d82fd0a8a 0x2ca25bbc3170ff5 0xf3c20187fb0a8a 0x2de6203850a9653)) (q (w 0x16745bdc3350a59 0x2dfe2cb860096fb 0x10545c0c46108a9 0x2e16054818e9707) (w 0x223a5c3cad106a5 0x2c17c4b898baa 0xc6c1b84b8b8022 0x2e3e0818294971b))) (q (q (w 0xbec17e854b06a5 0x2e4e12881fc9723 0x14d25cac08902c9 0x2b442e94b978b3a) (w 0x2e462a58b9115a3 0x131c2fb4b9980ce 0xa5432981829737 0x11141d684468ca7)) (q (w 0x2e7e0da84ee973b 0x112a5d0c27505e9 0x188c14b4ba3896e 0xbec17e89a8974b) (w 0x2e9e168887e9353 0x14625d4c8e70645 0x3fc2164bab8af6 0x167c3004bad85f6)))) (q (q (q (w 0x2ebe07582948b3f 0x2dd65ba854515a1 0x231a5d8c2cf0529 0x236a5d9c41508be) (w 0x2ed620a84610236 0x63a5dbc3eb06f1 0xcf41ba4bb9814a 0x2ef62df85f49777)) (q (w 0xbc25dfc5bf08a9 0xfd42834bc18372 0x2d5e0908b569787 0x2e2a5e2c4190889) (w 0x1c225c5c80d001e 0x95c2c64bc780fe 0x2f2e20c89189793 0x10b25e6c50f0a35))) (q (q (w 0xdba33bc2fb0cee 0xf8c2d34bcf862e 0x9542c64bd184f6 0x2f5620d845497a7) (w 0x169a5ebc93b0d0d 0x10744614bd984ee 0x1fc03982f917b7 0xffc05280d897bb)) (q (w 0x2f861f585b897bf 0x2f8e2dd83c50b65 0xccc1f58559179d 0x2f960e082f0979f) (w 0x2f9e038807d05f1 0x2d625abc46d16ad 0x172c4044b59862e 0x2fae1ba833917d3))))) (q (q (q (q (w 0x230c5f44bed9026 0x2fb403982f9083a 0x1fc5f54bed9026 0x2fa25f5c81317da) (w 0x2fb64098459067e 0x1ec410482bb0fc9 0x203429f854b1012 0x2fb45ea8b8a8fcb)) (q (w 0x2fbe2e1851697db 0x6840e887291311 0x5843e587b1102e 0x1f8c2b885870afa) (w 0x145c01981fb03e6 0xd0c20e82f90a36 0x143c5f6845908aa 0x1ca640985cb1012))) (q (q (w 0x2dd4408857d0a2d 0x20242878729100a 0x1fec4098bed0b96 0x2e443d8472997d6) (w 0x2b441a94b918576 0xad2568c2fb05fa 0x8245f38bed851a 0x14fc2a588090f62)) (q (w 0x1ca40298ad117e3 0x2fce4098beb0ff6 0x2fca5fac5971119 0x1fec39480531722) (w 0x145a394c81317d6 0x2e4e2e1851b1726 0x204a5f5c40106f1 0x1ca45f9c8010b9a)))) (q (q (q (w 0x2fde104822e8e53 0x14fc3d8880903e6 0x43c5e54bf98a96 0x2ff6039816697f7) (w 0x115422c85291201 0x2fa25ffc5cb1012 0x2ffc3944c018a9a 0x2ffe4098b711026)) (q (w 0x14c07588ff1009 0x2b4433b8b750eba 0x153c40887fb1432 0xb442e588090a9a) (w 0x74428646778a6e 0x1a7c38c86051652 0x2dd437c8065100a 0x20443fd85d315a2))) (q (q (w 0x172c404854d0a9e 0x15c42d44c038a6e 0x1c6416083e50bee 0x30160d081cb15ae) (w 0x1ec433b8c03102d 0x204c15c87cb0576 0x228c3fe46778fc6 0x2dc45ff87290cee)) (q (w 0x203411d46779026 0x174c47e8aa28e53 0x94428b48fd902e 0x300e5ba881097ff) (w 0x1ca45ff851f0afe 0xacc2974bff8a1e 0x172c5ff8808980f 0x119440284670ff6)))))) (q (q (q (q (q (w 0x204c33b85cd1002 0x2ffc2a68c0297ff 0x119423388050ff6 0x17342e588011012) (w 0x57a33bc6771026 0x2fc43f24bff81d6 0x10b40e88bfe8fcb 0x234a5f8c8ad0e32)) (q (w 0x180c2f84bff8c12 0x2044604c5d50af6 0x26a655189a9102e 0x2242605c4b90885) (w 0xad2606c4b90c0a 0x26c411d4c0f8412 0x3046144880d0242 0x304e0238049167d))) (q (q (w 0xbda60ac5451025 0x1ecc2e9827b11f6 0x30440e881cd0e32 0x201402981670342) (w 0x1fec60a8b7515a2 0x23ee4098677062e 0x23ec608c46116e1 0x110428348fb9026)) (q (w 0x1a7c0e88b2902c2 0x201437c871908d6 0x2dd42e9805300ca 0xaec40987b11722) (w 0xc5c3fd8c1511f6 0x2fca220c7e30cee 0x233c46e471988c2 0x108c16882d70f96)))) (q (q (q (w 0x300440948cf8582 0x1f2a220c4411022 0x5940758121052a 0x2b4437d80530c46) (w 0x19dc18b87fb0ba6 0xc5c3fd87e50e32 0x110446788130cee 0x14dc3f244418fc6)) (q (w 0x1f961688bae8e33 0x1bec31182b90f96 0xaec3d8854b0ba6 0x1f8c33b83170ff6) (w 0xbc2467c4411026 0x1bec34682d10342 0x233c0b048dd8ba6 0x152c5c888dd00a6))) (q (q (w 0xc5c3fd82bb0f62 0xae43e588130cee 0x204c60884410fc6 0x233e12a823a8883) (w 0x12e430288cd1122 0x23762208817101a 0x6d417882c11371 0x1a34406823b0ef6)) (q (w 0x174c46e88050df6 0x110622088170baa 0x110421a845516e1 0x204c3f18c110cee) (w 0x204c38c8b76886b 0x2dda220c4350cee 0xaec40987b10a96 0x10d633b84350882))))) (q (q (q (q (w 0x110640681ed0475 0x204c3fd85971805 0x205c24585f68ef7 0x1bc44568aa3084e) (w 0x2e2c2a385d90ba6 0x165c2ce824d1022 0x10d43fe82fb0e52 0x1dec18988130a2a)) (q (w 0xce45b8477b8cee 0x16d440848dd9026 0x1fec1918b75074a 0x14b4394824511ba) (w 0x143c40984350ef6 0x1bc23bdc6770a2a 0x174c029806517e2 0x204c17d871915a2))) (q (q (w 0x2dc247dc4350ffa 0x14c410682f91466 0x23ec3fd88dd08de 0x1dec40289b99026) (w 0x143c4dc477b8a1e 0x2b462338bda9373 0x83417c85cd1002 0x204c28788dd0a62)) (q (w 0x1c644b188fc91bb 0x1ff446e87fb0646 0x1dec33b850f086a 0x1c6640989b9100a) (w 0x11041468be7045d 0x1c643d88209056a 0x2dd447d88048883 0xc6c47d87fa8e33)))) (q (q (q (w 0xac01b8bf70f62 0x205a3bdc6770882 0x22b43948aa3137a 0x1dec40285d30de2) (w 0x2fe428784350ffa 0xdc409831b0ff6 0x110633b84410056 0xaaa394c5cb1025)) (q (w 0x59a3bdc1f1021a 0x23ee23788dd8112 0x1106409844117d1 0x1104409855117d1) (w 0x1fec38c881091fb 0x1ca4404854f0a9a 0x204c22088fd0f62 0x106c1d28b8a8883))) (q (q (w 0x116422a8a130a0e 0x122c5b8867708ca 0x40c3ae81cd084e 0xbec37888ad085a) (w 0x20142e984350ffa 0x110415c87cb1026 0x119c5ee81608e33 0x17342e588011012)) (q (w 0x30244088277180a 0x1f8c2ea89a90ff6 0x1be434f82bb0f62 0x10b407586f70dce) (w 0x1d7417d84270916 0x205c15c87cb12e6 0x174c37888ad1546 0x1ff438c84411026))))))) (q (q (q (q (q (q (w 0x93c0fe4435886a 0x28cc10682f88e33 0x151c4088339145a 0x1fec18d85411012) (w 0xaec3d884350a96 0xbe633b84411026 0x107e20f817101d1 0xbe640982f916e1)) (q (w 0x1fec17c846716e1 0x204c3d884350a96 0x257217cc4410576 0x1cea21ac2b703e2) (w 0x146a220c2f91732 0x155c517443f887e 0xb4417846778672 0x1d7603d83708e53))) (q (q (w 0x3c00580110d61 0xd0c58f46b1906a 0x22ba3fec45908aa 0x22be24d89730352) (w 0x93447ec03703f9 0x26e628c89a98a2e 0x1c3a594c50f0d89 0x24da5b8c1c9036a)) (q (w 0x41430d4937838e 0x12644b54b7781e6 0x2e462a285d29717 0x2c00780110dbd) (w 0x45430e4b998e96 0xfd4007461d8832 0x151442d4bdb87d2 0x233c2f84bdd8a7e)))) (q (q (q (w 0x131c41b48cf8bea 0x2f9e07b80ff0ede 0x8b25f4c11d1361 0x1e603c81eb04fa) (w 0x14720f5c46508b1 0x15445944bf18b16 0x256e0ed895a9653 0x2fce25082d71309)) (q (w 0x5125fcc32508a1 0x22b45124aa5954a 0x147a601c6471803 0x77455b4c05860e) (w 0x4a42714ab783b6 0x30462e587a289c7 0x2a0c55b4c15841a 0x2ade22f8b129507))) (q (q (w 0x1ea2589c5cd0f51 0x4743554c178ba6 0x8246084c19821a 0xadc14482b51837) (w 0x69c1784c1d8f52 0x308620085b4983f 0x1e7a611c25d0289 0x1e8c28785cd1576)) (q (w 0x1e9c2a5879b0a82 0x1ea460e87930a8e 0x1ea460a8c18984b 0x305615c8289056a) (w 0x1e5c17882c10551 0xa2460a815f0342 0x19ac10d80530d1a 0x7743d485d30df6))))) (q (q (q (q (w 0x30743c98c2503b6 0x2bac60841dd8572 0x1ea43cb82770f4e 0x2c4c3cf8c1d0f26) (w 0x7743998a830f36 0x174c37d866b14fe 0x309460e87930f52 0x186030814a83bb)) (q (w 0x29fe2a3827714fd 0x1aaa60ac5c70555 0x1aae005800f0022 0x246260cc1f71379) (w 0x17da60ec41508be 0x122c2b88c258582 0x72427a85a915ae 0x116a613c27b07ca))) (q (q (w 0x2aca295c5c90a56 0xebc1914c298a1e 0x30b624c842a9857 0x2462617c3e109e9) (w 0xf241a24c3188da 0x256c3ca4c338a5e 0x12cc355495b83ba 0x1122355c7a5098a)) (q (w 0x30cc3624c35862e 0x2f862cd8be08d8b 0x2ca261bc95b0f2d 0x18244474c39864a) (w 0x30f624b8a949877 0xb043aa84c10be9 0x76c14b82930206 0x17d261fc1dd0f2a)))) (q (q (q (w 0x2ef45324c41898e 0x1e5a532c46b0972 0x299408d8755059e 0x29960ee87950582) (w 0x178a5dec8eb0855 0x143c45a4c438e0e 0x2c4c58b879e988b 0x30463d48c11188f)) (q (w 0x305a624cb910f51 0x312e3d485450df6 0x29943ce8bbf187d 0x76c1498b130f3e) (w 0x27f2532c1dd0f2a 0x68422c8161064a 0x17542fa848b09ea 0x312437c869f1176))) (q (q (w 0xb0453287a107be 0x188c14b829301d6 0x2c4c3cf81db1896 0x1ea42a281dd0f2a) (w 0x27f63d38c110f36 0x1e8c532c5d516fd 0x27f45dfc7a90b96 0x23242c4823a93fb)) (q (w 0x1bec31182930582 0x1e945df87a71892 0x1e6c0ee879503b6 0x2c4c3cf89fd08ce) (w 0x2efe01b832293fb 0x274c1608c410f39 0x7743ca81db0526 0x17d64b385f49823)))))) (q (q (q (q (q (w 0x30fe2ea87a5098e 0x10ac24587a50be9 0x1e740ee879501fe 0x304433e88f7187e) (w 0x17d64fe87330baa 0x16062c083fb0b75 0x1a143cb82cf1781 0x1d5407b829711c6)) (q (w 0x1e544fe87330bea 0x230a2fac1db03ba 0x23dc4b947a588ce 0x76c08182970cfa) (w 0x14324fec1dd0f2a 0x305a5e0c1d1080e 0x1eaa608c8e30de2 0x152c3cd45f58bea))) (q (q (w 0x1e8c4058aeb0f26 0x2c4c3cf85d30b96 0x256c47186f10f52 0x152c541495b8bea) (w 0x256e4ad87969507 0x151c3cd8c450f25 0x1bc42e98c490a6e 0x1e9c589879f11c6)) (q (w 0x1ea42e587a312b6 0x24e22fac5f5186e 0x1e6c55e83df0a8a 0xc9419f83390d56) (w 0x1ea4589879f1652 0x24e63118c368d57 0x15143d1880b0f4d 0x256e3d485d30b96)))) (q (q (q (w 0x305e61b86030f55 0x1ea42a287a70bea 0x1bec3118c16986f 0x1ea4541879312b6) (w 0x1aac3d14c178bea 0x1e7437c869f0b96 0x3dc3aa80eb13a6 0x256c37d8623052e)) (q (w 0x76c3d48a830f26 0x1e9c3d081dd0f2a 0x274c3ce845d182e 0x1e4c4ad86fb0c46) (w 0x1ea4589879f1506 0x57a355c1dd0f2a 0x1c440e580830576 0x29fc2ea8793184e))) (q (q (w 0x1b9c14b80eb0f2e 0x1d5433586231176 0x27f437d86f90dee 0x76c3d385451892) (w 0x1ccc0ee87950f52 0x1e742fa86030f42 0x1aac399846508c2 0x1eaa355cb130f3e)) (q (w 0x1ea42e986fb1272 0x238c378895a9273 0x24e42a58c370f26 0x1e4a355c6ab0f52) (w 0x31143d3879714fe 0x126429b87ab0c06 0x1bc43d1842b0ba6 0x238c2e5866711ee))))) (q (q (q (q (w 0x3fc4e9867b0cfa 0x117c39987a10f3a 0x1aac3cd846708c6 0x1e543d48b130f3e) (w 0x24022fac5f503ba 0x19ee3d482bb1836 0x256c29b88b50f35 0x238c3d186f10ba6)) (q (w 0x19ec39989d30b96 0x1e542e184150f3a 0x1ea4589879f03ba 0x17d4589879f08aa) (w 0x1e6c57587a68cf7 0x2c4c3cf854b0a8e 0x172c3d1867b0f26 0x1e7660886ab8f52))) (q (q (w 0x172c3d185f5188d 0xb3c3aa479f8f52 0x1c440b087970396 0x1e6c54180650e66) (w 0x19ac55680530f3e 0xa5c07585d30df6 0x76c355879d0526 0x1ea433d87930bea)) (q (w 0x1cea0edc1dd0f2a 0xedc5e441dd85f2 0x17d65d681dc85f3 0x2fea33dc45f16b1) (w 0x11a437e46ab88da 0x1c4630387cc8dfb 0x2f3a399c46f178d 0xaf43bd473b88be)))) (q (q (q (w 0x1dee2a88c448eab 0x232a3c9c1b11649 0x15942bc479588ce 0x1e5e0e08afe8af3) (w 0x26b23cdc45f15e1 0x1c049479d84e6 0xe0c20840918122 0xa2c3aa40938826)) (q (w 0xe6625183988823 0x21e3e280870e55 0x104e3e280751029 0x1d5624684970701) (w 0x1cfa3cfc90f1691 0x86a3d0ca351286 0x18323d1c20300ae 0x18144a0460d83b6))) (q (q (w 0x1ea63038b788f4f 0xa6a3d5c2810b75 0x122c160842b11d6 0x2efa3e6c5f10be6) (w 0x173c42e48b5875a 0x17224a1c5cd1273 0x11945e0495b8baa 0x1c4103822e935b)) (q (w 0x34003813093a7 0x28d60948b1093fb 0x28d4224835b0889 0x2a0e20d845a94ff) (w 0x18341c08493084d 0x109a556c1db0c36 0x220c45684a30d6a 0x2bfe12f859495e3))))))))) (q (q (q (q (q (q (q (q (w 0x1142588c23f03cd 0x6fc3a944518d76 0x6cc38646bb8e1e 0x10aa0d4c6bb0352) (w 0x12fc28546bb8bba 0x169a592c3fb1627 0x178a12dc25b04be 0x13c22c4b4985aa)) (q (w 0x2de6024845896b3 0x1d725d6c3391461 0xfc4005475d8632 0x16242f84bc787fa) (w 0x2f3e2e184489793 0x2fee09c81ad0291 0x3046279839709dd 0x80204ac1db0129))) (q (q (w 0x76c307420183b6 0x186e0ed861a8c1f 0x185a308c1db0c21 0x76c338461783b6) (w 0x19ce0ed86728ce3 0x8da337c1db0cdd 0x76c320423783b6 0x190e0ed86428c83)) (q (w 0x2a5a571c1db15c5 0x76c0024a9783b6 0x2b0e0ed8ac2800b 0x16ea0edc1db16ed) (w 0x190a5bbc263079e 0x172c3de4c1787a2 0x309e08986ac9837 0x30de3a78461108d)))) (q (q (q (w 0x30fe08581171029 0x67233ac6750d79 0x30a2020c19b0082 0x9c4321419b8a9e) (w 0x222c15a42718d5e 0x222e07f897e8d7b 0x143c10485510a5d 0x94412285b49853)) (q (w 0x1a430786269883 0x31161ef85a68c4f 0x2e62623c61b0701 0x174a5ccc4c9096a) (w 0x15ec2dd4c4991f2 0x17e42eb84cc9897 0x17042f844cd8be6 0x6ac0db8752989b))) (q (q (w 0x95c12a8194836f 0x2d645bc88aa989f 0x1ff41a384589157 0x314e0fc851e98a3) (w 0x14c262ac2b71331 0x247262bc20b0686 0x135c3534c5988ce 0xae45074c5b89b6)) (q (w 0x162c6294c5d823a 0xc7c15a823b0a52 0x2e3e1678b8e98a7 0x2e7a623c309188d) (w 0x11b42254c5f8932 0x138e15b84e298c3 0x1bea520c1ff1481 0x2acc52b4ba5974a))))) (q (q (q (q (w 0x15b42b5880698c7 0x31962a6852e900f 0x319e297804f0a59 0xaa42e480e50d01) (w 0x31a62b6856f054e 0x2162635c5cb10cd 0x15d43214c6d8b96 0x15bc20a85c898df)) (q (w 0x3012638c2890ada 0x19c5284c7383be 0x21ac5cd876c94a3 0x31de631882498eb) (w 0x23f628c88fd0a2d 0x31e6086811d0d01 0x16c263dc10f02c9 0x15a42b584070c0e))) (q (q (w 0x16c611c8283050a 0xbd463ec1b50f15 0x152c2e986fb0d1a 0x318c3f98263104a) (w 0x219c3e0856d0ad6 0x219a2d8c5b1109e 0x42c1804c638b9a 0x31fe0e58161022e)) (q (w 0x142a536ca6d0ba5 0x15342d84c818976 0x219a2d8c239050a 0x10545b54c838ba6) (w 0x240422a4c858972 0x16c42b58c28990f 0xb4463a45b198da 0x15a42b782c1059e)))) (q (q (q (w 0x16c62d8886698eb 0xdda460c8c105dd 0x12644884c89810a 0x32262338c889917) (w 0x177a646c1c705e9 0x19c10f4c8f8926 0x1b8e33986e29923 0x190a649c04f068d)) (q (w 0xa4417b4c958b26 0x326607f861e992f 0xbda580cb0105ed 0x6b43c54c9b95ea) (w 0x327e0268346993b 0xa52650c03303f9 0x15544034ca38582 0xf3c1928ac0994b))) (q (q (w 0x15a42b585b50a5a 0x219c2a585b10ada 0x174c37c869f0a9a 0x216465287c10a96) (w 0x1d2c433886318d6 0x329e11b86d2994b 0xbda654c61715c5 0x2aec52b4cab95c6)) (q (w 0x219c2b68c6b10b2 0x31ae6528863104a 0xf641ab839d09e9 0x21ac3018862994b) (w 0x32be0338356995b 0x1fca658c4030a0d 0x9dc1774cb3838e 0x32de3028b06996b)))))) (q (q (q (q (q (w 0x1a343f98c9d05e9 0x151c3a585d30df6 0x32e64338c6b0f82 0x1f0465c82770fe5) (w 0x122c6124cb998d6 0x4d409d861a984b 0x14e440388589977 0x31ac4338cbd8a6e)) (q (w 0x32dc4274cbf9972 0x23546344cc190d6 0x1f6c661c2b70512 0x1a3417882c105a2) (w 0x1e2c0d685d30df6 0x330465c874b0fe6 0x2162662ccbf10ce 0x15ac29b85391566))) (q (q (w 0xbc2559c8670ada 0x15bc0e384ef184a 0x21ac3a58cc50ad2 0x1be445d86fb0d1a) (w 0x32fc43385d30fe6 0x309652b88668adf 0x1ca2663ccb31609 0x1f6c3f98cc9838e)) (q (w 0x3094663883518e2 0x22ec37d868d0ade 0x33143a585d30df2 0x2acc52b456f90ce) (w 0x31a252bc545104a 0x32fc2b74ab38582 0xb8c540876c8adf 0x2a063a58cb91986)))) (q (q (q (w 0x190a612c49709e9 0x31a616682c304d6 0x1e2c17882f509be 0x2a043ed80ff16ce) (w 0x1a342b7880d0ac6 0x30f437888ad0df6 0x174c37c88bb038e 0x1fcc63588670e96)) (q (w 0x210a2b1c86b1982 0x158c41a8c6318e2 0x1fcc63a82f08adf 0x219c2e986fb0d1a) (w 0x15bc3ed874b1966 0x295c6608563106a 0x1d2a2b1cc6b10ce 0xbc22b7c7f3193a))) (q (q (w 0x174c37d868d1566 0x32e415b828911aa 0x15be3f9856f10ce 0xbc2406cad510cd) (w 0x1fcc168880d193a 0x158c3a5856f0fb6 0x15be30586008ac7 0x31ac65c8cbd0ac5)) (q (w 0x2de4340456390ce 0x1d2e2b181671486 0x1a02406c12513d5 0x158c038807d0822) (w 0x181c20385b68823 0x9dc13a88630e4e 0x23562d885690ad6 0x1d2c63c81cd1419))))) (q (q (q (q (w 0xae41448b45146e 0x32dc2b1846508b2 0x27ae56a82ee8e97 0x2356168886711aa) (w 0x171c15d8c0f18d9 0x23543e0886708aa 0x158c232874b0fb6 0x210c65b886b0fe6)) (q (w 0x20923a5c84f18c6 0x152c46ac8631842 0x16c42b4856b0a8e 0x1d2c29b884f10ce) (w 0x14e429f88d4941b 0x219c2d885690ad6 0x213e3a58537109e 0x216450688070f81))) (q (q (w 0x1d2e3a58537109e 0xbd416882771959 0x235663e874a909f 0x21aa506c75f0ba5) (w 0x47c0b24a5791e6 0x1d2c63e8a0c9503 0x119c5ca4ab390ce 0x81c4bb822896cf)) (q (w 0x158c03885b10576 0x3ac08b810b0d02 0x119c46e46818ac6 0x2d640a8881891bb) (w 0x47408c8c79015e 0x210c2d883890472 0x158c15c828918c6 0xb0413a87270552)))) (q (q (q (w 0xad446a8a0d05ea 0x1f042b182890572 0x219c2e986fb0d1a 0x2832057c7f30fb6) (w 0x1a340da8b07109e 0x219c3a585d30df6 0x20660e48ba082a3 0x1fcc05781510f15)) (q (w 0x2e0c41a40af8f82 0x13d424c8a5682a3 0x6840e5872707c2 0x209445d841102be) (w 0x320c08c8b670df2 0x318c4218563057a 0x13d2208c74b015e 0x6540e483e10916))) (q (q (w 0x1f404180ad0e4e 0x158c1c4823902be 0x9ec43140ad8e96 0x126443582f50c06) (w 0x1c9c1f08b0709ea 0x1d2c2b181a10396 0x2b41608ab28473 0x1a045b388250472)) (q (w 0x318c42185630576 0x1bec311868d015e 0x219c2e986f91176 0x2b63f984110fb6) (w 0xf7c431855b0b69 0xf3c5018b67104a 0x1be445688bb09ea 0x15ac15e8c830de2))))))) (q (q (q (q (q (q (w 0x210c2b185b10ad2 0x1fcc0e080af18c6 0x1d2c056876d0936 0x8e63118b8e815f) (w 0x2bc3ed85d30df6 0x219c3f980ad0eda 0x318c421856302a2 0x152c63b8858815b)) (q (w 0x15b42b587c10a82 0x2be43380ad0a6e 0x2b429b880718d9 0x1842056c0af10ce) (w 0xef42d340af820a 0x168c43041518782 0x104613d85a88713 0x8ea1bfc37f094d))) (q (q (w 0x10041b744a7815a 0xae447945638aa6 0xae415a45698232 0x15b616385e08ad7) (w 0x14c22d8c27714f9 0x7c10f4681841a 0xae43a84727802e 0x1db6144856a8e97)) (q (w 0x1e2e0f082cd0535 0x29a23e0c5890a39 0xdfa3edc54d0b2e 0x124c353437b86f6) (w 0x156428f437f8946 0xb2414947f38af6 0xe043318204900f 0x1472102c3270656)))) (q (q (q (w 0x93411d46638bde 0x2b42ea8a470fe6 0x20962378b628477 0x147438cc02f0e31) (w 0x78416c829a906b 0x143c2cb8c6485b3 0xc34349865e9087 0x1a4e16088d0861b)) (q (w 0x2182427c5bd0a2d 0x153428b48599086 0x1f5c42187dc90c7 0x216642c885690cf) (w 0x16a2435c58903f9 0x143c43148d184ee 0x1f5c44d87dd10c7 0x235605689669137))) (q (q (w 0x252a479c0ad1355 0x2b4470494b815a 0x253e056894e91c3 0x2a3ffc0ad0ffd) (w 0x2b4007400b815a 0x460568010801f 0x2b7a4b3c0ad15b5 0x2b44674977815a)) (q (w 0x26ae0568bda919f 0x314a52bc0ad178d 0x6fc27a40ad815a 0x79e12181e69567) (w 0x1b0a56dc00b0dd9 0x3c56d4adf8022 0x15fc28c4adb8022 0x15fc28f4b0783da))))) (q (q (q (q (w 0x1ab25acc55b03da 0x17a25b1c00b0022 0x15445e645e985a2 0x2c0078ade96cf) (w 0xb0c166867095bf 0x2f1e16b8756972b 0x1e6623780890f31 0x1f7211dc6030475)) (q (w 0x1cda5e6c74d01fe 0x263e4c7872f0206 0x3152453c8d5114d 0xb045064bdb83e2) (w 0x314e0f88b669843 0x5922b5c2070ad5 0x229a62ac08908de 0xc2c2164c638c0a))) (q (q (w 0x42c08b86e898cb 0x31ae13f84a68dd3 0x32c2636c1cd0eb5 0xf243004c7188de) (w 0x160c4484c758692 0xea41b948918c06 0x44409186de98ef 0xa242b546df8e5e)) (q (w 0x31e62c78bd08ad7 0x15542cb827f0b65 0x320e2608c6298fb 0x169a5b1c00f16c5) (w 0xa246074c9d8b26 0x32ce1858352995b 0x186a623c30b188d 0x8ba077c0ef01fa)))) (q (q (q (w 0xd3a65bc20b0aa2 0x30cc2984397872e 0x1dc407c874e9867 0x147c17c80389973) (w 0x26be4d785a6997b 0x1e3a65fc247094d 0xf7c5a74cc189ba 0x1f7c65689429987)) (q (w 0x7b44de4cc58b9a 0x331415b87de998f 0x12bc37f4cc58b9a 0xfc41fe86fe9997) (w 0x30be0e48c2e999b 0x273a667c6051191 0x1d3c3b88cb90372 0x334e3b8849b19a3))) (q (q (w 0x253c52789bd094d 0x33560f8855d137b 0xaba65bca4b196d 0x1baa66bc11911e6) (w 0x7c44de4cd98d1a 0x146401a8c2a937b 0x15cc6374c2b8a36 0x12bc25f801098df)) (q (w 0x336666c82f499b7 0x52266ec2df0559 0x1a741aa4af995f2 0x33862ad89bc99bf) (w 0x332a671c59d0f4d 0xc4c28f4ccb897e 0xaf46704ce58afa 0x12b425e8ada857b)))))) (q (q (q (q (q (w 0x2240e6816699c3 0x227e41484e9113e 0xdd41bc83c30691 0x2cc61838b3099cf) (w 0xf8c1aa8a610d41 0x20c39581b104f6 0x17f46144a6180a6 0x6b44f14ce99286)) (q (w 0x250a675c78f0272 0x13745cf4ced8ffe 0x33be3818144973f 0x2e3a678ca370601) (w 0x15445fb48eb91d6 0x33d62e687f699e7 0x13d2653cca70aed 0x24e267bc1c507ca))) (q (q (w 0xaec6764cf399e6 0x16ec1fd832299db 0xad4111857f16b2 0x1f40388815051a) (w 0x129c211827f19da 0x88e1a585cd0576 0x33b60f682bb19e5 0xa341958c0f10b9)) (q (w 0x1f4038881514c2 0x129c66282d119da 0x1734436878f0576 0x214c3fb88710446) (w 0xd22111cce90b9a 0x157c3cc87ff17c2 0x1e6604482bb04fe 0x1a343cc88a510d9)))) (q (q (q (w 0x744533872b0d72 0x31543b889fd0342 0x88c414889f11f6 0x113421182bb094e) (w 0x21c41688ce9051e 0x1fdc3a78853198a 0x15fc2db42238b9a 0x126435b47998b36)) (q (w 0x21c43fb82230f1e 0x33aa111ccc50b9a 0x88c07f887105a2 0x88e66285cd0fee) (w 0x51235bcaf505e1 0x4e44f1489f835a 0x29864718b8e914b 0xbd2533c3e50b4d))) (q (q (w 0x2f860e48af584f6 0xf94245895f169d 0x91c39585f70f1e 0x147c119830704fa) (w 0x1754253858903da 0xa5c16681e499d7 0x22045fc4ced852a 0x5144a186451652)) (q (w 0x1e3a5fcc0ff038e 0x12f437f4cf38272 0x16746144cf9895a 0x12b425e86ff1286) (w 0x175425385890be2 0x65267dc5cd10a6 0x33a467d4cfd8582 0x2ef45c74cfb8446))))) (q (q (q (q (w 0x13043b88103177b 0x17346604cff8916 0x16242534d0199f6 0x341646a88c91a07) (w 0x1e3c68288af0ee1 0x17346748223198a 0x2f8a111cd0119f6 0x2f8e2ad857b18d6)) (q (w 0x161c189884f0be1 0x4e426e8bf88be3 0x2fe61f08354909f 0x295244fc139113d) (w 0x1b9c6224ce987c2 0x34060e2806099f7 0x129a623c2fb188d 0x9340fe4d058b06))) (q (q (w 0x145c435851a9a0f 0x3426039881490d7 0x342e18d81fb0a35 0x1eb2686ca710f69) (w 0x16ea687c7dd0a8e 0x15ec46984cd074e 0x61404b8094899b 0x25e2c388c8812b)) (q (w 0x31f2381c7030535 0xc4c4b04c7d8b06 0x160c12385b292c3 0x34462cb84a70b67) (w 0x2dea684c07f1a11 0x17545234b7b8b32 0x34444a14d138c06 0x23262ac857b1192)))) (q (q (q (w 0x34465c48ad919f1 0x345647e82450a31 0x232630188c91051 0x133268bc4c11199) (w 0x345412680371752 0x143c47e85170a32 0x108c4a1857b0a9a 0x133630188c90696)) (q (w 0x2e22464c54d16a1 0x1f7c266860919fe 0x95c0c644cd99ea 0x2ea634282ee9713) (w 0x161c1d689930f99 0x15c0a445f18be2 0x71c0338b0c8f9b 0x266e0e3899a9327))) (q (q (w 0xb9a68cc1350401 0xb9e2ea88cd1792 0x326a5e4c57111a1 0x147264dc0670372) (w 0x9ac5ca4d1b849a 0x25464c58950972b 0x17da393c0170e4e 0x704359498b9a06)) (q (w 0x262a68ec973059e 0x122c4c5c5d511aa 0x13740da89a71a3f 0x9dc68e87710f1e) (w 0x1f7c3e284cd10da 0x164464a4d1d99ea 0x12b445382e6992b 0x153c2f88b7d0dfe)))))))) (q (q (q (q (q (q (q (w 0x18142ea88290a1e 0x250c3ef8d1d10a6 0x2df457b898a85cf 0x40c3b8850f0a9e) (w 0x22fc17b45f18fbe 0xa4a45fc1c9114f 0x17c44a141e183c2 0x27a173c2e71052)) (q (w 0x230414d409f822e 0x23060da878e8be3 0x233a690c48b134e 0x34963028d238baa) (w 0x1f7c68e885319fe 0x16c10e4cff99ea 0x1b4434682f49a3b 0xf7c0da8b4f1a4f))) (q (q (w 0x1e3c68b885304ee 0xb04081877110da 0x1f7c17387c519ea 0x2052694c4cd19fe) (w 0x1b345a74d2b80d6 0x1e3c42983df036a 0x1f1446a82771a2e 0x40c3b88cf510da)) (q (w 0x1f7c1738cff1a52 0x118c5d642e7899a 0x138e14484e2899b 0x3212366c28918b9) (w 0xadc6564b4f88ba 0x31762ac8ce4975b 0x2b624e9c2bb13a5 0x181c4d64ad98c0a)))) (q (q (q (w 0x16063048580935b 0x31ea455c4671155 0x151c2d84c7b88c2 0x31c60e88c708b63) (w 0x18325bdc55316f5 0x176c44d42fb85f6 0x226e2b28c6e8c1b 0x812637c5671929)) (q (w 0x52a102c2fd065a 0x214a17ec1c300c6 0x273c245884f1a4a 0x33fc3c78139035a) (w 0x213e3ef874f19ea 0x30243018be315ed 0x14dc0448cea939f 0x1dc25f1ccf50446))) (q (q (w 0x22bc4d38c859a3e 0x1f7c42984dd036a 0x3442457ccf50f1e 0x31d41bb49a78c0a) (w 0x7b469284fd17ee 0x129c64188fb13fa 0x14dc044846f18aa 0x13f615d86050baa)) (q (w 0x143c47dccc7094d 0x315629d885d17ef 0x269c43684fd1052 0x88c45784fd8a6e) (w 0x108c2268cff109e 0x22be56387c4909f 0x269e1fa83e90015 0xae4253894f12c9))))) (q (q (q (q (w 0x1e3c09c874f12cb 0x262a63ac84f0512 0x137467a8cd31a42 0x15a459e8770992b) (w 0x33d426e81b5192a 0x15a663a878f109e 0x3344245894f1199 0x18142ea88d919ea)) (q (w 0x7dc25348cd909e 0xa244b288cc967b 0x31d42b48853109e 0x213e0dc81448ad3) (w 0x26f2371c6e30b29 0x2cbc67c48cd8a6e 0x214c30288290a12 0x25464a8821e92cb))) (q (q (w 0xb8c597cb3d154d 0xb9c2b480eb1972 0x32564fc8be098eb 0x129a656c1c907ca) (w 0xae4668c2891362 0x339603b816099a7 0x33ae39a80f90ead 0xae4144894f0551)) (q (w 0xb9c63a856901d6 0x1d1c07c876885cf 0x1d3c15d82e698eb 0x33fe2b487df01fe) (w 0x3fc3a780890ffd 0x1f7c41482e70ad2 0x214a3ffc94319fe 0x15a407f874f17c6)))) (q (q (q (w 0x1ffc3ef886d05ce 0x19ca3ffc82919fe 0xb9a139c27304d6 0x14dc3ff89bd056e) (w 0x1dc23ffc2e70446 0xb9c2b48103139e 0xaf44e78cb8937b 0xb9c2b489bd0fbe)) (q (w 0xaf462a886c857b 0xb9c11185370ffe 0x3fc27e874e857b 0x15a41738223057a) (w 0xaf63ef844d0846 0xaf446682e7056e 0x3432111c2e70446 0x17ca15eca711696))) (q (q (w 0x165c25385830b66 0xc8a173c5d50c06 0x21821acc359074a 0x88a27ec7bf0a8e) (w 0x26a446442238b9a 0xcf418045698a1e 0x180c63e84a68b67 0x31ac4c184a68fff)) (q (w 0x26a6008877c919b 0x3c008800b0609 0x1f7429c87d6937b 0x209c29c8820939f) (w 0x4d467782969697 0xb3c68b877097c7 0x9442534c558582 0x153c18b892d0a2e)))))) (q (q (q (q (q (w 0x31ae11188390a1e 0x81263ec54d05cd 0x32944c9825b08f6 0x266c1ef8a1f1256) (w 0x31f443682770a92 0x193c34e86e70da2 0x20a4033814b0c96 0x81643281c718d6)) (q (w 0x11a443580330315 0x143c2a78317125a 0x15ec2b48bfe8317 0x315417b425b8a9a) (w 0x9dc457864d0d16 0x22be1f885068ad3 0x15a44c9c1ad0f1d 0x62c414825b10da))) (q (q (w 0x20e410288530972 0x130c5b1418b8446 0x62c3e242058962 0x13ca0c5c74f0fbe) (w 0x106446d425b935e 0x21d40a245698226 0x19c1ef8b0c91b7 0x62e0c587f6935f)) (q (w 0x2764586c0330895 0x19c4c64bff8642 0x97612e814a931b 0x19fa62ac0670a96) (w 0xb0c5714c6b8c36 0xbc45ca82f4994b 0x12b425e86b0972b 0x143c2a7892c99df)))) (q (q (q (w 0x161c18e851c99ff 0x62e2e6818a9a1b 0x22043c78c3910f9 0x71c67981450c8a) (w 0x1bfa0c5c18b0fee 0x1e3a322c4b10986 0x19f432687f7113e 0x62e0c5885290fb)) (q (w 0x1b12440c64f13bd 0x241441c46c58412 0x191c4718ca30446 0x1f7c3fb878f113e) (w 0xf8c66f864a913f 0x62a482c2fd00c6 0x92c116418b913e 0x143c0f989d8913f))) (q (q (w 0x318e25c8c629873 0x62a651c605119d 0x17343a7418b8b9a 0x20520c5c18b19bf) (w 0x8fc17b4d118226 0x87a11fc2cd0536 0x4417f4d1784ea 0x3486190831d001e)) (q (w 0x1892694c1c71419 0x1b42196c059065a 0x2cd231ac0cb0c6a 0x1f3259acb9107be) (w 0x4ec19647cd8276 0x34b625c8b5c865b 0x1a2c64bcc97043d 0x524325864d0cce))))) (q (q (q (q (w 0x17343b84d2f84ee 0x34ce48380109a63 0x302269ac5cd1071 0x23544734d37898e) (w 0x34c607b8d3091cf 0x34be03385491a5d 0x262a69cc68d1919 0x34d40c58d31098e)) (q (w 0x19ac64b418b8446 0x113c279498b8d1a 0x262c35086d1133a 0xf7c0e382771a5e) (w 0x522227c54900ce 0x12e46924b0b9616 0x2e4426a892a992f 0x34c62618ada9a5f))) (q (q (w 0x1f7a69ac5c312c1 0x34c269dc18b0b9a 0x18dc0834d318962 0x1c9a083c1dd0c1e) (w 0x337a31bc5490042 0x9dc45347279a76 0x9ec38948a787be 0xf140074cdf84ee)) (q (w 0x2fbc48c4d3b874a 0x2fbe2bd83170ab2 0x34f625884170885 0x18e39580631051) (w 0x52a69fc4170b91 0xb3c07b87038e06 0x26ce4d983549a83 0x328628e8ca10891)))) (q (q (q (w 0x20a46a1c06717f5 0x231e23688c69a8b 0x129a5a5cbdd1695 0xf441c04bdd930e) (w 0xf443514d4787b2 0x352e24f84f49a93 0x19468b4d4d87b2 0x35412980249a2f)) (q (w 0xa161238284804b 0x353e18b846d0885 0x354613b854715ad 0x352a6a9c33706e9) (w 0x19d42544d4b87ba 0x32ee02e8cba8ceb 0x277a4f6c05d13d9 0x16c44304d5580ba))) (q (q (w 0xb4c13682f68b63 0x355e2a7837885a7 0x147428f850f0ac1 0x87c183857103be) (w 0x9e40328a550b52 0xfb45b14a558696 0x170c28e4d5987f2 0x318618b8c609ab7)) (q (w 0x13cc27784910cfd 0x2242ae83789abb 0xe226afc31708da 0x2b5a1c4c5650ace) (w 0x6c1874d6196ee 0x174a6b1c355069e 0xb3c50644d589aa 0x3ec076861a9acb))))))) (q (q (q (q (q (q (w 0x157418b83729acf 0x35ae2ae892c9ad3 0x1aac18b85b306e9 0x16ce61c846d0112) (w 0xb0427a8b7705ed 0x15ec6048a470916 0x1bec34686030baa 0x1d325bbc6f91176)) (q (w 0x231a6b6c7470a72 0xf0c1a4800f1a6a 0x2246af8d3d06ea 0x1dba463c31708da) (w 0x1f9a69ac7690a72 0xc0a6b7c7ef0a7e 0x3dc5d84d718016 0x1f5c29f87ce9ae7))) (q (q (w 0x1d1c29f873e9aeb 0x1fd429c87ee9aef 0x328668d8ca09af3 0x2e4a68dc1ad05e9) (w 0x1241b74d7b823e 0xb3c60f4d7d86f2 0x35fe3c28767183f 0x36061f583f70015)) (q (w 0xd4a6b2c1b91ac9 0x73c6584d838042 0x36160dc8c549963 0x14722f6c5ed1371) (w 0x25f24dcc1fb0642 0x266a6c3c2cf0382 0x724386444f889e 0x1a2c17a470d8382)))) (q (q (q (w 0x362e13b864d1b13 0xe9c27b84850995 0x363606c8195031a 0x208a6c7c46308a5) (w 0x13f42a28d918ef6 0x25143ec44fd90c2 0x2ddc1598869165a 0x129c2b2854d1086)) (q (w 0x1e240da82f10582 0x215c4a2c6fb0d1a 0x36425bbc7f10ba6 0x16c41c487bf07be) (w 0x1bdc3738b7710c2 0x1fc442b88410ba6 0x1efc2a5882296ef 0x13f42cb880b0336))) (q (q (w 0x174c3798b7689fb 0x21641598b608de7 0x2cb416b87d90ed6 0x1e9c4348a9d094e) (w 0x215c2b285a10b2e 0x7c415b822a90b3 0x2cb447d8868953b 0x143c2a88a9d0fb2)) (q (w 0x142a54ec2090aca 0x98c54e4b77839e 0x21842d88a7d0f7e 0x1bdc44186e710b2) (w 0x1bcc42685d30de2 0x174427e88570fe2 0x16c22e8c8571082 0x1bdc44186e710b2))))) (q (q (q (q (w 0x213442cc5d30de2 0x16c2379c7f10de6 0x1bdc44186e7128a 0x216442685d30de2) (w 0x215c5d687f10f7e 0xce42ab85308b63 0xf7c641884c90b3 0x2cb41c4876b10d2)) (q (w 0x1a3444186e7183e 0x2e4437d86f10dee 0x1dae2b2880310c2 0xb44456837b0855) (w 0x359450680ff0de2 0x213437a88330ba6 0x21841ef838886f7 0x1b9c43487ff0713))) (q (q (w 0x174c69486f705a2 0x23943a481ad06f6 0x8243f8876b181e 0x208a1bdc7890f7e) (w 0x1efc104837b0cee 0x13f42d887d90de6 0x174435488571082 0x13f624c897a86f7)) (q (w 0x2a021bdc37b10c9 0x172c1bd45b180fe 0x9d456b437b90ca 0x23e45c845d18392) (w 0x16662cc8a688cef 0x13c2379c0ff0289 0x9dc4e6476b89be 0x1ffe2b88b2c8f13)))) (q (q (q (w 0x1a9c1bf8495020d 0x110a083c1dd0c22 0x311224ac44b1af6 0xe7c2bb48338a92) (w 0x239614482b490d3 0x179e14a86790bcd 0x233a33cc6051639 0x1faa2ebc4ad0bae)) (q (w 0x173441648cf8b9a 0x1a7c5848354928b 0x4dc30d497b8df2 0x33a4e6c3810266) (w 0x172c41f4a7d8182 0x70c0d6870e9503 0x1de40d587168e1f 0x23a40a5470f8e1e))) (q (q (w 0x2b5e22e8454953b 0xc0a58ec4631519 0x2c744658b451632 0x2c7623183e90666) (w 0x1ac657382230d61 0x114a5d6c9451071 0x2b82607c3010606 0x157428f4ae180ce)) (q (w 0x227c2c64d65862e 0x8b412584a6913f 0x154410580490a2a 0x14560f684a68417) (w 0x15441058d7b8a32 0x10ec244420b8a1e 0x20541a280e70ffa 0x105c2ec85c90416)))))) (q (q (q (q (q (w 0x154461c850f1a42 0xcfc29640e7862e 0x172c3f7420b8b3a 0x12262ea85f68877) (w 0x364638a80850f9d 0x364e3ed804f1085 0x365669084b70885 0x2e720f0c2db03c1)) (q (w 0x9ac35742db8b8e 0xa34074426984d2 0xf8c52a4d97883a 0x1374250897894ab) (w 0xb441774d99834e 0x367663785a29b37 0xa526cfc02b1299 0x17343e94da185a2))) (q (q (w 0x36964468d8e9b47 0xe5a6d3c57b1191 0x6d45064397873a 0x36ae16b8a0c9b53) (w 0x2f0a6d6c5870a39 0x3cc0574bc3897e 0x36be1e18346815f 0x31126d8c4df09d9)) (q (w 0x15cc2ef4cd999b2 0x36d62e688149b67 0x1b6a4aac9550a39 0x9dc56746db8b96) (w 0x12ec2254acf838e 0xec41d280d89b6f 0x31243824db98646 0x70c17b4c498bc6)))) (q (q (q (w 0x70c0304dbb84f6 0x70e24985e280c3 0x124e181830108b5 0x36ca6dec0ff1845) (w 0x11742214db38946 0x370624c84ec9b7f 0x313c28e824d1471 0x294e1228a529473)) (q (w 0x2b9a6dbc46b1b6d 0xe2c1c284931b6a 0x23342964db5871e 0x165c2aa85bd0bb2) (w 0x42466c60716fe 0x143c19f85c9090e 0x146c2a68bd29b87 0xc840fd89b9154e))) (q (q (w 0x9dc57d4dc58a1e 0x351443680670c96 0x14dc2a7854d1052 0x34fe2ec8d3e95f7) (w 0x1bfc1a280070646 0x342c4ee83009b8f 0xebc37f8dc7067a 0xafc144851b0a32)) (q (w 0x227a4eec13f0a1e 0x314c28c83af06ba 0x3fc4f1435d8a1e 0x210c1ae87df05a2) (w 0x33fc41c822310e2 0xd763fb81ad0272 0x3fc41c80e70a35 0xd041168263142a))))) (q (q (q (q (w 0x1b1410482d10092 0x143c3ef872710e2 0x1fdc0d68139027e 0xd72073c2b7108e) (w 0x39e42380e70412 0x301a1aec54910d9 0x143c07389dd0792 0x2bfc0f385a481cf)) (q (w 0xd4c32f86e10046 0x1a7437384e11442 0xf6c31283d30cce 0x19c4d9864b04ee) (w 0x35144368afb051e 0x15343e282bf1052 0x39c29b85510a9e 0x204c43287f7035a))) (q (q (w 0x211c09c813f0a42 0x18142eb40e7864a 0x7f4014837283cf 0x252c28b82510752) (w 0x1f7c07f883889c3 0x47c22346258e9e 0x1b1607f88a48cbf 0x1b862f2892314f5)) (q (w 0x282244fc2d70372 0x6c417b48a58392 0x272410f492384ea 0x277624e84f49393) (w 0x19c5854c0787b2 0x166619f85989617 0x2c32629c1b91a81 0xc5c5c94b0d806e)))) (q (q (q (w 0x3641e380ce9a83 0x371e4ab89809a8b 0x25f26a0cd411231 0x27e44524dc985a2) (w 0x9dc6cd49f987c2 0x136c1e889e69b97 0x373e25b894a9b9b 0x25ea6e8c3c908b1)) (q (w 0x12cc0054dd380ce 0xcfc2294dd5898a 0xa6607b82989baf 0x2c6a6ecc48502e9) (w 0x152c6484b1b8832 0x13bc1de83e69bb7 0xba40ca43e789ea 0xf6c08385e29bbb))) (q (q (w 0xe5418743db87a6 0xb5c0de82f6872b 0x378607686169bbf 0x111232fc3190cbd) (w 0x46c6db4de38966 0x8e611c86d09b6f 0x379601980e30601 0x1c03f8d570691)) (q (w 0x379e0ff89009aaf 0xba26f4c1b11741 0xff40ca83b90b16 0x2ad2174c4bf014a) (w 0x2b8c17a4ab58c0e 0xf641e88deb8d46 0x1b4455784f5150e 0x193432788830d16)))))))))) (q (q (q (q (q (q (w 0x15da6f6c4990c8e 0xf641ef85df1692 0x2d2644186d50932 0x2d24693cd2709e9) (w 0x12644418aaf15c6 0x13d45438d469693 0x185c30d8b490d8e 0x2a245588a99026e)) (q (w 0x12640e38ded152e 0x13d435a895e9693 0x134235ac4990732 0x2a4afc383071a) (w 0x34f44bbc9770666 0x351e5d9831708a6 0x14dc6878bf7139d 0x2e8e18e8ba297ef))) (q (q (w 0x2e161c384bf1709 0x18326f6c11702c1 0x1c095460d860e 0x37c61ef8bd89bdf) (w 0x2b6a55fcabf0be5 0x227a6f9c3ef07f6 0x6ac57c4df5894a 0x95425341ab87c6)) (q (w 0xebc6cf4df78b76 0x367e0f985190a36 0x13b26fcc34315dd 0x26024abc49912ae) (w 0x9bc2d4498d931a 0xfdc5994dfb8a92 0x2a5c3534b338ab2 0x37fe2e587d69bfb)))) (q (q (q (w 0x1d643d989cb1bbd 0x36566ca8ada9c03 0x3484701c57d10c5 0x1eb461c87fc9c0b) (w 0x14dc3e78d750a96 0x236e46d84f49c0f 0x381e7038acb1bfd 0x1f74583cb07094d)) (q (w 0x152c3d685370a1e 0x117c6ba87cf0a8a 0x2f546ca4e079c0e 0x1ff26cac4151bae) (w 0x31543d64e098012 0x1cdc5b387cf0376 0x47c0198acb0eb2 0x2dac22384b301d6))) (q (q (w 0x38246fc86ed0642 0x37e66ca87d5082a 0x3152704cb0f0dd9 0x382408787370376) (w 0x153c01987ad0f9e 0x1d6428b851d0aa2 0x110c07584c50766 0x37e456d8d21173a)) (q (w 0x36543ea850f082a 0x26725cec4151bae 0x2e4437c869f1612 0x118439b84150f5a) (w 0x11743ea845f0f9e 0x27c24cec7dd173a 0x7b428d8d210bb2 0x82c2a8850f094e))))) (q (q (q (q (w 0x30e437685510a1e 0x26742a8850f18ae 0x26742a68b06933b 0x26841a94b078a1e) (w 0x1be4335869f0436 0xc9403385d30df6 0x2aec3ed81ff0f9e 0x1684287852110ce)) (q (w 0x267458387ad0a9a 0x2e0c39b499d9c0e 0xf3406049a1933a 0x2e7602c8610960f) (w 0x10044e74c3980be 0x15143ee49cf9aea 0x11946d14d958f9e 0x11641b18dae9baf))) (q (q (w 0x37e600680090ffa 0x133c26581711b2d 0x1f4c6fc815308c2 0x1ac37687df0b9a) (w 0x13d20a9c3a700ee 0x6d43bb417189aa 0x122c1e781710f92 0x118422944d58faa)) (q (w 0x119c22c4df9882a 0x35aa704c1c50e6e 0x122c0b84e0b83e6 0x1f545fb87151c12) (w 0xf3c1f483eb07da 0x1e9a5fbc3c31b46 0x29a46ba4e0d878a 0xf0c5fb84d50a6e)))) (q (q (q (w 0x109a26ac3c51c1a 0x1b1c2e588ad0c1a 0x16843e481c109ea 0x2f5422d835f0812) (w 0x12046d1848b079e 0xe9c56d84b50eb2 0x33843ea8d310fa2 0xd7c23b44d589aa)) (q (w 0x17343e98bd508b6 0x13541d384cb0902 0x152c40587ac86bf 0x1f4c3d287cf0812) (w 0x18362e585cd0fae 0xd7a3d2c46708a9 0x132c1c684810c1a 0xd121afc4d5074e))) (q (q (w 0x2b6a306c7db1b26 0x1f723ebc3e9099a 0x152c2a287ad119a 0x273c6d187d70f9e) (w 0x368a1afc3a706be 0x368a1afc35f1c0e 0x120422d49cf9596 0x1f5c26a84cb0672)) (q (w 0xe9c4e785cd0fa6 0xe344ce84ca8faf 0x1f5c26a83a70812 0x2b6c1e18458933b) (w 0x267427b84550836 0x26766d18737074e 0x12042e684550fa5 0x13de27b83a715b6)))))) (q (q (q (q (w 0xf0c2e681eb0fa5 0x1f4a27bc99d09ee 0xe3426585cd1bf2 0x1f5c27b8b030812) (w 0x102626a899d074e 0x13ec6f9848316fd 0xd0c53e44f78812 0x16bc2538a830146)) (q (w 0x11dc0a981cb16fe 0x133c204840b08aa 0x132c2408483071a 0x54e26a83a709ee) (w 0xce438a8e0902e1 0x122c1e78153080a 0x13dc3ea840906be 0x6ec5c0873682a7))) (q (q (w 0x120620a84b30eb2 0x1c5439b81c502e1 0xf3c1e183f31bf2 0x13dc3ea835f0916) (w 0x5c20e2c40902a6 0x54c0e28adb0902 0xd7c1d3848b079e 0x54e6d184f70faa)) (q (w 0x37fa0e2c88d08a5 0x263c50d415382a6 0xf141e181c486bf 0x12062bf88628813) (w 0x132e67b88bd1b75 0x368a0a9c1530fbd 0xdc226ac7d11342 0x5c41e783e51b22)))) (w 0x109c4c7830708ce 0x5dc0e089910856 0x17343e984a505ae 0x4f78696))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,207993875794555023565875363844),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,959366236432547868),(18,515044718533180521813973803150),(22,66800826099900788803485832),(32,10551960966121102983175),(48,10330469437794794242065),(49,900799098364567561),(60,8560068465856640852101),(67,905298849701363728),(72,900812294652559497),(73,1080987069898621072),(74,3166850113202627106908418604445470220431294481),(75,140754468577468),(79,66497856775238581711151237),(86,8523319109391180251269),(87,14647097636781151133702),(107,9335178533710866424028),(115,571992983023832467099714052121),(119,15089819494548301324294),(131,20771337599837721755763337266649415684),(168,13577312602189103489072),(169,121510062096436),(180,65288783422205409042309253),(184,4464580493531446640672),(197,76473081297118850762317849),(199,66498963579883003948712076),(205,130857387614409),(207,86441664311034065799340054),(212,85771571437601),(213,2292169798806215221789559170932744),(219,85764121763857),(225,1711436583985127484),(226,1153052360987828422),(237,15089819494550180372486),(238,548888),(240,1387177408263987241),(242,1315075283132653572),(243,16980386011),(245,123709488152729),(250,828761848849604741),(256,2150190453584585897409895756611588),(258,9335047913926496157736),(261,1044962122311327951),(273,16979255381),(283,1751958533056086060),(284,1589817402068475933),(285,139104395796676),(287,96725429056282854917668884),(292,123709488251033),(301,279807698175895012607363776544),(302,4464580457792821952520),(304,15237506027234533883918),(308,17614096561584327188257083269163917359),(312,1248986025796747394734326425294449235749904430),(313,15089945617330784911409),(322,131954080358568),(332,11363757328497979400217),(339,846777897163571333),(350,1080973873006977129),(357,1711436584052023325),(361,11806208965891655467037),(364,11363433064927097757716),(365,972894631259168916),(371,139104396050663),(372,5111724355102579557620955672117393),(373,9297987774998396444805),(380,138554573168781),(381,2804229396311381688324),(382,10330505479785952739345),(383,108311694327940),(384,109411205955716),(385,116008275722372),(386,124804368744580),(390,1319596477093814276),(391,1459212463857246212),(392,8117540287063462060180),(401,954875284611965060),(406,3468379739159299039239),(408,12027736550504854511622),(418,963883583378350214),(419,1035941177416278150),(420,1035945575865442438),(424,12101951365465422479368),(428,954878033323925636),(430,1080929888313614377),(431,54407417951425179253645372),(445,876630),(447,119688268305299409180672066),(448,15053020595190753755202),(450,112709740839044),(452,13577884560991651110985),(453,113809252466820),(455,120406322233476),(456,1134992872366907445),(458,1459212464192790532),(459,12101532537847171063878),(460,1711436583582441549),(493,4237311747681774442571793415095076003717890052),(499,7140240110045289796707033200984080),(516,1153040266292764879),(520,111225344855152482161532945),(521,7416248718502241697832),(527,986386185466314899),(528,981902380739747986),(538,12148088980),(541,15436030016),(543,8560307183028324827285),(544,66525352976425),(551,2292152471877090238220027570757657),(552,1589822351347335190),(576,132506654900397),(580,139104060407996),(585,118207298977924),(586,574470677118448066485179187353),(595,172),(613,34155733486830477711187985),(614,1040455223679312073),(615,1135030266232471708),(618,1040430478089945140),(624,41875550220002216351079281962383638693),(625,117110136447109),(627,262472003637517751443241058334),(635,2241494425997094514964111777054701583314878493),(638,563009333559468052),(650,1384613),(661,9224448524173740490930),(689,72846304040972138493558980),(692,1139529467276009619),(693,99517144965255),(694,1711436585125814331),(695,1135044561158914272),(699,1639371844329504812),(700,37480722203628425615786028),(704,9335137996365679403184),(710,1135039063399170220),(714,1648378493358686254),(716,1085495069049020623),(719,1153058959668330702),(728,7969952817076424089733),(729,8560329698826633158809),(744,36573843402994766131306513),(747,140754468741339),(755,4612172457768705761300),(756,14020088505352482988085),(758,77682819007700592556933288),(760,2398346974700163596308),(762,186922681524277),(774,1085494518152282312),(775,1751936540138848260),(776,1787965337157812228),(777,563000535318700052),(778,14352044320389790793794),(779,1823994134176776196),(780,3318039),(781,1842008532686258180),(782,117110136324243),(783,229252201357332),(784,231453372358724),(785,3547445),(786,954862087250575381),(787,178283314408939000453610389508),(789,3318025),(791,3318031),(792,3350799),(793,3481873),(794,106690655276233193636855816),(795,34155733401252737667211269),(796,65289669037080275546341511),(797,3318037),(798,3350805),(800,25994340227052891329839108),(801,262470492037476332793191841836),(802,1139532216055480440),(804,3449113),(806,3514649),(807,3547417),(808,3416349),(809,27807507699133690547486740),(810,3547421),(811,3547423),(813,3219749),(814,3252517),(815,7969952822025367265413),(816,3350821),(817,9335070436322008604836),(818,3449129),(819,3481897),(821,3547433),(822,14499618272979467206722),(823,1783483730447679532),(824,1819512527466643500),(825,1842030525603495980),(826,2515281262251981731506388558430236),(827,231455318745161),(828,1139542662556950734),(829,120960709206217),(831,123314603042287727034376258),(832,1044962122311188615),(838,3547457),(839,3187055),(841,500954135271504588416002260820073466167328),(845,12138466566639385706544),(846,3481929),(847,3514697),(849,14942340130748496445506),(850,3318097),(851,14610298737421724516418),(852,3318109),(853,117111478493331),(854,756685010740740136),(855,2271892346101135253292025345753104),(856,9335034403677772824780),(857,1535763211088166944),(858,14020088499304699371552),(859,2398346963153747869704),(861,12544348980005004877844),(862,1071984270166655142),(863,80273342496832),(865,1134987379439861884),(866,26297272793355832021737497),(870,12147957893),(871,963850593599782998),(877,1035908187637710969),(878,13540387581146570522690),(879,6678405983748827086872),(880,309519165960660268824102510624),(881,33551602663459632861003820),(883,3481969),(884,8264848494286016135264),(886,810728206269186100),(887,657604719426961424),(889,10330559516384881221654),(890,15101255893),(894,1085491219550249096),(895,119860593524856),(896,229256563753020),(897,18135842811238431282331656),(900,8892344072204908036229),(902,702640713217089569),(903,9663946777),(904,1085491220020134095),(908,98967322140813),(909,3136239255646682480669),(915,1139537711398584407),(916,1441220604597805088),(921,1085491218744549509),(925,1085485721992159433),(926,9445818464106941522125),(933,1135008823070654488),(938,123314344747336099095494722),(942,65289853509024612403519621),(943,207262304403488),(949,106389051208812818512216095),(950,12148064409),(957,127008023060649),(958,80273342496798),(964,37783101241484723941089312),(965,11363487112520941248532),(969,1441187618040832017),(970,118210990121095),(971,68725986828317),(972,9445818447612588982445),(973,118211795820679),(974,4612194975767178092576),(975,1035937876733272169),(976,900803498021822473),(977,89464348038143194538647559),(978,118211594494105),(979,16980492513),(980,1085491220019675281),(981,77380144848956864553394321),(985,810733703222796349),(992,1139534963693428900),(998,10330568516987066195975),(1005,16175128774),(1010,1387190607235522613),(1017,1139543210366369956),(1022,127008090284164),(1023,1711498158917820469),(1025,1085494515803168934),(1027,1387177408666705956),(1029,16175128745),(1030,990910679572783237),(1031,279807093712985176152765308945),(1034,80273342496888),(1036,1441205211434917905),(1042,9445818456958035034265),(1049,111225344864155832655675433),(1050,8707881124070914588813),(1057,16175128742),(1063,10330469431197724491796),(1068,8523413693780588830886),(1073,132506990731460),(1075,810739199908823092),(1076,1639371844329447468),(1077,76473118397796776538341508),(1081,626473226449950868908974514229),(1082,2892057),(1083,6383316631413488566420),(1084,3579060201952221798408),(1085,108313439240333),(1086,1391678261393825812),(1087,1387155418501259289),(1088,15975119076206586167301),(1089,3416445),(1090,37782916796576829731733536),(1091,4612172460519766851616),(1092,7564052382712138514580),(1093,3136239259495308722201),(1095,1153060609606951132),(1096,139104395952301),(1097,6936791021115222950025),(1098,118761685901513),(1099,7969952822025367224453),(1100,7969952822025367494789),(1101,309519165997544756919495245870),(1102,977347095474798616),(1103,309519165960660268822827343897),(1104,977347096280104984),(1105,14497276117),(1106,11806353092076122742801),(1107,279803768797938281253037219872),(1108,977365238222078024),(1109,968384431072067719),(1110,3416405),(1111,8302025743848468381841),(1112,1062973770363863209),(1113,101709120864280),(1114,995412079304810661),(1115,8560329705974398525606),(1116,68309917077839401898541080),(1117,3514721),(1119,29319919473864323226796049),(1120,65977207758881),(1121,1040450275608510665),(1122,3449173),(1123,626467786062406228929219469465),(1124,132506990731428),(1125,118761685852295),(1126,132506655137961),(1127,14362288192),(1128,111225344855152482161532969),(1129,1153060609002799292),(1130,16980091037),(1131,968384434159108228),(1132,9445872513899069612189),(1133,29319845686869884097708052),(1134,7933005276386621128857),(1135,101715093651496),(1136,1450149),(1137,3416373),(1138,12349513894),(1139,1153060609002676381),(1140,154485410668564),(1141,1535774206540029981),(1142,382843355278901268),(1143,977365239832690760),(1144,29319845709414272392757277),(1145,12685058205),(1146,229253879201812),(1147,3514709),(1148,3449209),(1149,139103792021673),(1150,8707908162161353261224),(1151,8302007697010741903496),(1152,14161477798),(1153,9445872500154570506445),(1154,279805883643345844957060694033),(1155,1126020867819806867),(1156,563009331076177940),(1157,563000534983155732),(1158,563003283292266521),(1159,1035937873579024425),(1160,4612100396326712680473),(1161,4612100382582011887636),(1162,1711436584387575837),(1163,7969952819276588228756),(1164,972894631594893460),(1165,176475643224084),(1166,7969898751338826858641),(1167,208922041360444),(1168,127558517137613),(1169,11806208974137992667153),(1170,563000535318757408),(1171,209460992057380),(1172,31434469602905265436622856),(1173,106389641527147772022104089),(1174,1044959372659728548),(1175,563000534983155748),(1176,563003283292323869),(1177,8560307180828496044165),(1178,544758907139085310978716827701),(1179,83569393803297),(1180,15436021847),(1181,3449161),(1182,299484210213223333887750577621363996172296),(1183,257520848017045989606123896840),(1184,17181941998),(1185,1884247),(1186,117661972242516),(1187,127558516318277),(1188,262470492258846274375257702404),(1189,9298240004618700030148),(1190,623994324093810174514053849224),(1191,16980091061),(1192,2292169806059954773563903186337800),(1193,959382182504931349),(1194,14020543417298191360060),(1195,4612122919273994256444),(1196,4612122918174146920480),(1197,139103389237426),(1198,101167217803412),(1199,1135030266232430748),(1200,1139538264241840329),(1201,1139538264241840292),(1202,9335025366785529217096),(1203,16980517045),(1204,124259512500402),(1205,229254349103172),(1206,2056364),(1207,127558517030949),(1208,1139534965237235890),(1209,1531277205324603421),(1210,127558516768837),(1211,981902929958609095),(1212,3579091739246523285536),(1213,113949191544443596545007624),(1214,292766964684980256),(1215,292766964684947476),(1216,12987016787981905764384),(1217,633898146676441616215547707565),(1218,4612122919274463854624),(1219,9445818464106941382829),(1220,4612172442924828983328),(1221,8782540869556344792471200375939080),(1222,279803768724151291762180300820),(1223,810733705034899477),(1224,187475121897532),(1225,65975060013081),(1226,208923115102300),(1227,1531305793096949828),(1228,103366442524836),(1229,279803768023161519357078741012),(1231,1387155418031357977),(1232,8523364153083766448180),(1233,54407860551667615931891737),(1234,229254349103124),(1235,1013429776953188485),(1236,8043708269819782529054),(1237,1013429776953188487),(1238,1085491219684073617),(1239,279803768797938268057018507284),(1240,828761849185280148),(1241,257515709381291294091886379016),(1242,71333560125763489279221905),(1243,1265564827779727392),(1244,1062973771169046661),(1245,756683907134595081),(1246,124809201172684),(1247,186930197864468),(1248,85768416796697),(1249,3579051193653321211912),(1250,1531277205324800068),(1251,1531277205324406804),(1252,257506036793989633953746829320),(1253,176480005619772),(1254,2150158270771006118226982751887364),(1256,154487558414356),(1257,1044928033289609351),(1258,2629913),(1259,1445673074249875476),(1260,1044959372659425413),(1261,1445673074249875464),(1262,12987070831176628936736),(1263,10330415389651463372805),(1264,62870636653085369849487502),(1265,2213847997219260776468),(1266,9224389971881160777906),(1267,29319919505397767626555414),(1268,154489773064252),(1269,544992733879042096),(1270,10330361346456203501573),(1271,1013430876733325513),(1272,137454121820307),(1273,127004800712744),(1274,235299515310100),(1275,39881383643390443131807643919503704200),(1276,240188175608732311526922518545),(1277,563000536660877341),(1278,954862087519248519),(1279,37782510954696408232853535),(1280,29319845686888028388589600),(1281,186926976696405),(1282,4612122919271846371357),(1283,1711436585461260333),(1284,11806208974137992675345),(1285,702630265642000437),(1286,544992733879042080),(1287,828761849185075333),(1288,1044959372122816685),(1289,8302025743848468701344),(1290,19647258394216945212899348),(1291,11806479192864883712025),(1292,68725181423645),(1293,563000536660934676),(1294,562996686692261913),(1295,279796513545776008663348224020),(1296,89464347903039054343880729),(1297,89464679944432381115809817),(1298,1531292598487195668),(1299,1531292598487195673),(1300,129755526881444),(1301,99136086640974748803276808),(1302,132506654916774),(1303,127558852591782),(1304,120411020517574),(1305,118761685827731),(1306,959376134184804486),(1307,109413756452999),(1308,68312426258419626032734356),(1309,1035943925121351814),(1310,69521204589670401026965672),(1311,703177750965524787600768081940),(1312,1071983720074371111),(1313,972878685320454277),(1314,972894630654935133),(1315,1153060609606951100),(1316,8302003208254991310984),(1317,1044962122310688903),(1318,7969952822025031950489),(1319,1022420481855627428),(1320,99139185693982980500168729),(1321,124257968726189),(1322,61151141169389172906211152665887711249),(1323,1013429776952729733),(1324,127005942497415),(1325,138552827412601),(1326,9445818463006959935664),(1327,70126220906302428157116551),(1328,1878047778220187677),(1329,12986944727639021322271),(1330,140754468872423),(1331,111225344864159682556985361),(1333,131944684003345),(1334,544992733878943776),(1335,9298194926832661831741),(1336,1080973869852729385),(1337,138004548583588),(1338,13825794191),(1339,123709488226505),(1340,123709488177287),(1341,11806425149670160670752),(1343,66498779337646440900370566),(1344,126458199482454),(1345,14698602694),(1346,1531277205727518788),(1347,12986944727088862855199),(1348,10330559504839942021139),(1349,846776247694557221),(1350,972895731106570441),(1351,8117540287063797440645),(1352,119860593524800),(1353,186931808477204),(1354,12987016787981905797152),(1355,983009019136208714960300400665),(1356,10330505466592283009046),(1357,12987070831176964505632),(1358,2213847997219260760072),(1359,990910679573217301),(1360,8117535783463566090397),(1361,1531292599292960835),(1362,2398346963153747886100),(1363,103366241058964),(1364,14430150857),(1365,16980517102),(1366,462804790350056340991316879557594156417028),(1367,1711436584052072507),(1368,10330559509787811454981),(1369,12986944727638283100177),(1370,8892375605650248040624),(1371,968391031363379333),(1372,141295566585920),(1373,1085494518957662409),(1374,990910129817288852),(1375,96723511441684233783353376),(1376,99135754491495030974652441),(1377,207993875794555024665588318212),(1378,108312969494662),(1379,10330505466592283009044),(1380,1441220604597854240),(1381,127008023158985),(1382,76170185763930494244798588),(1383,2292169806059659504054935750869000),(1384,1040449724912705683),(1385,1085495069048881318),(1386,21542936680),(1387,123709488275666),(1388,139104395993295),(1389,981897982156111924),(1390,139104395952316),(1391,1135026966690889852),(1392,13023730101353877544982),(1393,14905446628855839596585),(1394,139104395632813),(1395,981902380337037398),(1396,563000535318749216),(1397,132506655056073),(1398,972895731106521223),(1399,118761685950662),(1400,229256563695693),(1401,14430150854),(1402,1441214007527866385),(1403,1139532215585316984),(1404,257515709381282286892631638024),(1405,4726373402219973669130931831824409),(1406,1085487370991116408),(1407,1648378493358686247),(1408,29319919527907518755242016),(1410,12987070831177568526368),(1411,16040190086),(1412,14430126151),(1413,240188780329932554224498057238),(1414,990910679572848773),(1415,1040450275608510599),(1416,1315079681783144452),(1417,9445746390018416705693),(1418,70125667467949770584162437),(1419,127008090284233),(1420,8560262142083443769477),(1421,972894630655205523),(1422,1044958823038181577),(1423,118211661054084),(1424,1153060609002741965),(1425,7895909072374262341653),(1426,9445818456958303469725),(1427,2990405),(1428,15503769769),(1429,12986944721041146249247),(1430,1711436585125814325),(1431,12617949332),(1432,127554355568709),(1433,1153054009516957872),(1434,4464621025928227135520),(1435,1153060609606516909),(1436,1878069769794920477),(1437,37782510954692559136620573),(1438,1482917),(1439,972895730301075622),(1440,111225344855152483302244369),(1441,7785431306752970793092),(1442,14497276051),(1443,279807698175895011507852148768),(1444,20771337609743357579739415999789916185),(1445,1080990367828877417),(1446,6198813158030546354216),(1447,1139534415213011077),(1448,129757943226532),(1449,959367887847833733),(1450,6678478045741919027240),(1451,990909029500231833),(1452,132504305901737),(1453,828761849185149061),(1454,1013430876733251732),(1455,77380144848956865694474416),(1456,101167217877149),(1457,981897982156013608),(1458,9445818456958974894240),(1459,127006747730084),(1460,137454457340082),(1461,990910679573217413),(1462,12986944727638283100185),(1463,9445818456959310553289),(1464,79171347292193),(1465,8117540287063193264261),(1466,544997683828957251),(1467,9445746396615687774353),(1468,118761685328007),(1469,1085494518957596873),(1470,1044962122311262409),(1471,140754267545831),(1473,14430150809),(1474,68009641239055373968752773),(1475,13909313446075121041416),(1476,71635791567149200395419796),(1477,1878069770600489028),(1478,7969930299079226622085),(1479,1387155418836803613),(1480,206716307120201),(1481,8560239617486827618436),(1482,122113314206249757130006560),(1483,1040455772629680294),(1484,9335047910074916995096),(1485,9335178530960543547549),(1486,119988581118638027693957124),(1487,12986944727638753157151),(1488,1441187617638187025),(1489,1013428677710028948),(1490,207261498900500),(1491,11363757346092111798297),(1492,228702781145136),(1493,1139543212446990500),(1494,14363033684),(1495,169334790389813),(1496,1387144422915022868),(1497,1139528917520589001),(1498,1139528917520195737),(1499,72846340893922941463986312),(1500,544759511306622050728527675537),(1501,70126220906298579530875015),(1502,3394583751268568899604),(1503,954875284611965093),(1504,9445818456959041609873),(1505,8302007723402242293917),(1506,990910679572709523),(1507,6198808639032118452264),(1508,111229919670200760267186217),(1509,972894630990479507),(1510,8855247886883912065045),(1511,1022438075987951764),(1512,111225344864159680946511889),(1513,1135039063399170237),(1514,14698610903),(1515,2695489),(1516,111225344864159681416273961),(1517,12617949353),(1518,1153054011731804368),(1519,72845344589573134576918664),(1520,1441214009675620369),(1521,26296092093637178211598355),(1522,1441205211435073565),(1523,76473413523137769741950997),(1524,6789217068525815013509),(1525,72846340934460285912645768),(1526,12349390995),(1527,9335137987568781041812),(1528,1017926228882333860),(1529,4612122919272651685917),(1530,140753663484115),(1532,99135754568056224639754248),(1533,10330568530181138620424),(1534,7969898764533436194951),(1535,8560307184677793996933),(1536,1878069769794723860),(1537,1265580220472336404),(1538,129757942677573),(1539,12987070831176427577376),(1540,16980517084),(1541,9335065929974743187652),(1542,139104060448981),(1543,972895726811005060),(1544,1585320401457225760),(1545,972895729361166471),(1546,950360688592978068),(1547,17614238560735380151456110419145769004),(1548,1139538264241643693),(1549,126455112474664),(1550,118211795820692),(1551,1441187618443485213),(1552,851246857006358560),(1553,4464580457792821968916),(1554,12986944723789992796192),(1555,64381498707634834069553192),(1556,15973802153),(1557,8560307180278673342613),(1558,1531292599292960788),(1559,12986944727637813633041),(1560,959382182840967316),(1561,70126220951341722898841734),(1562,990909030104375444),(1563,977398225181523992),(1564,14647043593583743614985),(1565,1139548160853287132),(1566,12987016787981436035104),(1567,707149264137011320),(1568,8892402627796626940069),(1569,237502900961340),(1570,111225344864159682557190192),(1571,262470492295739760873408970758),(1572,563016480854868028),(1573,9445872508951737270448),(1574,1153060608667254963),(1575,8744747577974843482260),(1576,7969961827025531486340),(1577,2398315440155648008200),(1578,4464440851152645595156),(1579,8560329705974398263431),(1580,7933005263191407755409),(1581,119687567288493311217205314),(1582,132504910110884),(1583,106390084249006641368277023),(1584,990909029500002452),(1585,139103322153117),(1586,1531270607449260037),(1587,1071984270166999175),(1588,18777495598732707710884520403325591601),(1589,2292174757820739162940198124306436),(1590,1013398437112578076),(1591,279808000370424893023302664236),(1592,1013430875927552145),(1593,129757941899301),(1594,8486204919017993052181),(1595,71637415024765417651994760),(1596,111229993457177054635630609),(1597,7933059319581075726472),(1598,16980517095),(1599,65289336770480575704268934),(1600,9445746392767397101725),(1601,16980385949),(1602,139096274739228),(1603,118761685713062),(1604,70125630574459423940616337),(1605,4612122914324849532953),(1606,1441205211434975257),(1607,1711436585126027349),(1608,89464347903039054343864345),(1609,1035941177416278183),(1610,34155733486838724383997969),(1611,16980386005),(1612,1878047777884643353),(1613,180758892994059742028555821076),(1614,111225344837137533896097839),(1615,1035941177416278159),(1616,4787208281858330549579497157853352),(1617,139104999973084),(1618,122105418783588687511167017),(1619,33853944816841031409844268),(1620,2150098845719447346883892655210500),(1621,1000352269719158943043914375200),(1622,508960090381361169),(1623,99135754491495030840434713),(1624,8302025743848065704081),(1625,99135754514013029111234565),(1626,1441214007528095785),(1627,70126220951325228144033927),(1628,702645112807268373),(1629,123615875086324775648419849),(1630,623994323909180582197724250245),(1631,1548465),(1632,65977208004695),(1633,106389641527145023243034655),(1634,11342110772),(1635,1139538264241578153),(1636,11806479210458210803737),(1637,1013431426018943096),(1638,1013429776952729720),(1639,139104060448956),(1640,12349513876),(1641,12147957908),(1642,1139521218992840873),(1643,828761848245624985),(1644,279807698175895001061485051936),(1645,1013431426018943123),(1646,6678523090535292575892),(1647,756683909819277361),(1649,139103724904655),(1650,7969714099905478402181),(1651,574473699433001609407595872390),(1652,99135754568056224505733137),(1653,6198808653876867432469),(1654,93098061301628608352256004),(1655,9335065932723455115348),(1656,896317492863058052),(1657,65976536342551),(1658,712768),(1659,12987016787981905371153),(1660,1139534415615606904),(1661,128452537793668148296753200),(1662,8117288054694178029629),(1663,127007888842916),(1664,10330613552982870097937),(1665,2072813),(1666,16980517101),(1667,851279296895164548),(1668,905307647540011128),(1669,1044959371854258309),(1670,1139534964834541732),(1671,8855247895680609230900),(1672,7859020122464376094840),(1673,16980517052),(1674,8707908162161353302184),(1675,89464347903048400192700433),(1676,144296839149656700434263349706304727998468),(1677,1441187618107940889),(1678,89464347903039054343880711),(1679,16979828829),(1680,119861063303365),(1681,17181941980),(1682,16980386012),(1683,3579082725450198679584),(1684,4464580493529634537497),(1685,5645361291824506896504),(1686,1139534415078695060),(1687,36574175444402937182822425),(1689,9224362942036186472595),(1690,8855473069064907989020),(1691,139104395894941),(1692,1950111969327841305),(1693,1076480171736342663),(1694,1139531116745236676),(1695,124259512524978),(1696,574469468081893935421320233092),(1697,84628017435291377369079833),(1698,7637744768020833730696),(1699,9335025397028341039305),(1700,1002763471934451529142858489922),(1701,12987016787980898795549),(1702,12986944719391476154397),(1703,990909030104375449),(1704,4464621008333759127584),(1705,70125667463443971597992071),(1706,10330415394599735599109),(1707,4381530375597318538182288185958533),(1708,8043721778971679006760),(1709,129756533653668),(1710,8276094662233603991441753449431069),(1711,959381083329470617),(1712,42540184510209608690311620194592063520),(1713,812186592599899358982828531782),(1714,1062966623538061476),(1715,15089733919008555704326),(1716,7859249834636969582728),(1717,1017930627264356516),(1718,8855473066865884733464),(1719,1035937873579024448),(1720,8043730788922128744582),(1721,1387144422915022873),(1723,8486403077402872586264),(1724,1080990362527146048),(1725,129757943185577),(1726,8560262142083443753095),(1727,11806925099258993975349),(1728,1085487370991116421),(1729,99135754459968181027012613),(1730,36572699560733811843211284),(1731,436884901539905565),(1732,235299850813472),(1733,1265573622060490784),(1734,343040685466027991641699281211697637982344),(1735,1013428127752855750),(1737,16175128711),(1738,8855337974270226407476),(1739,118207835963539),(1740,37782510923156367098503197),(1741,1441220604597805104),(1742,500914421643819640010504582637496452988972),(1743,76171182117836389304574085),(1744,1387177409069359124),(1745,117659824758836),(1746,9445804946160092782790),(1747,139104396042404),(1748,4464580493529634537503),(1749,4612231011161266716701),(1750,1139534964297597092),(1751,1035942826683719814),(1752,12986944727638283509791),(1753,1711436585461522509),(1754,9798992004),(1755,1013427027301343385),(1756,524947030216791854562606645380),(1757,11806425149670160539665),(1758,36573843348944971653914646),(1759,8302025743299115630788),(1760,12987070831177568526416),(1761,571993285661201328016884719763),(1762,76170849990862574783201413),(1763,37783101264017566357487648),(1764,562985691106279456),(1765,11806479219254303825961),(1766,29319661214948090383171606),(1767,623994323909315723726549590212),(1768,131406136795343),(1769,933471777132081942896702726169),(1770,995412629462950021),(1771,8302012213254752772148),(1772,14832328850),(1773,89464975092337560468619289),(1774,623988277361513036796581281932),(1775,11806479192864883712017),(1776,122406174444903459155132420),(1777,8080646798916378140820),(1778,896314743211597958),(1779,14161477671),(1780,1441187617638178833),(1781,53171269989667405922270528087878082592),(1782,7969714102104837128325),(1783,6641530511650192507015),(1784,911158025127196119508502192169),(1785,8892344073304956895284),(1786,309519165960628743625435750425),(1787,9445818460806795731120),(1789,111225344855139287552073769),(1790,381133865048022566926482073413704879431705),(1791,126455917781044),(1792,445705566861802254832222208017),(1793,132506654974148),(1794,8892371094902989766861),(1797,1017930627264356485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611247,get4 s2611247 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611247 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264421581eb131d 0x1f4c25282d702ee 0xce427b44fb8b9a 0x13de2e687d31bfe) (w 0xce427b81eb0fa9 0xd7c2e687d31bfe 0x13de0bb82d7094a 0x380438a81d119c9)) (q (w 0x2b6c05688df04ee 0x11545ea8c510b8e 0x3ac1a1833f1bae 0x5dc1af8991144a) (w 0xb5c25284f709f6 0x2b66ff85cd0fa6 0x1f541ef81c112b1 0x129427b87cf015a))) (q (q (w 0xb5c2f140ad85ae 0x13de2e3845a86bf 0x2d0a27dc97708b1 0x166c55545af80fe) (w 0x223618489c48faf 0xcc22ccc54d0b31 0xcc61a78357007e 0x22f6287855118ad)) (q (w 0x264620c81131869 0x267603a83371ad1 0x37ba47fc11b11fd 0x2e7435349c5801a) (w 0xd541ca8352939f 0x167e2ec859e94d3 0xee253ec3211579 0x180c5904b038126)))) (q (q (q (w 0x2d0e0e785069643 0x11125c0c3d11655 0x45c5c24b9d986e 0x25725c2c1cd0012) (w 0xae4253810d03ee 0x143c2a88cc697ef 0xc41d8832298af 0x331e2a585d28063)) (q (w 0xe5241ac8350771 0x8c1218869164e 0x2c9e0e08bf28487 0x152c5f9c1ad1419) (w 0x4cc09b861099c3 0x10ac1ce82fa9a63 0xcf43404d69885a 0x1fa416b87629aeb))) (q (q (w 0x1f146fa886c9b23 0x20e43b887f70e9e 0x2df42ec80109bdf 0x4540728c2b0b92) (w 0x14641d78255055a 0x143c25381f70a36 0x17fc2e440e58512 0x146412a82ac9beb)) (q (w 0x38062538df983ee 0x1d9441e87a11385 0x270e3dc8743105a 0x7ec6858c2b1c01) (w 0x14bc296820d0602 0x380607282890a1e 0x30662878c19094d 0x7ec5628d750645))))) (q (q (q (q (w 0xe1c2c6894b0a32 0x143c4b685c90842 0x165c60c80e50512 0x35d417f4c199c02) (w 0x37e428d80351856 0x394144850f03ee 0xbfa60ccc191857 0x7ec17fc51b13b2)) (q (w 0x14bc296820d0602 0x380660c80e50a1e 0xbfe17f81fb1b69 0x7dc6fc84390a35) (w 0x143c2ff84a70b92 0x10e67008c190512 0x39628780e505fd 0x19c2a58b87198d))) (q (q (w 0x1a061a18680970f 0x1a040728c2b094d 0x129a072c50f0872 0x10744ad44398b16) (w 0x25c620d89709833 0x7ec005831f1b59 0x30ac60c84929857 0xd0c144850f12e2)) (q (w 0x7dc66e4c19867e 0xa240888cdd894e 0x37e647982ac9b5b 0x36b418081fb0246) (w 0x21c26d6c3430512 0xc7c28e4def9bde 0x2e1c3f34e0183f6 0x1a3417a87390f5e)))) (q (q (q (w 0x326a703c5d30df6 0x20a43fb877105ae 0x381c438874f0f8a 0x96428582630342) (w 0x365c23b80eb0546 0x2fb425381730ffa 0xc1c0188359075a 0x17ec25381f70a3a)) (q (w 0x3804249841d0b92 0x14dc144850f0872 0x14a419285510a9e 0x36b41c3834301ca) (w 0x2f4c28e42a39832 0x32e413b8c9a9833 0x1f1441487f70ee2 0x276c53d4c9b8e9e))) (q (q (w 0x2c20d896893b7 0x10744b480109b2f 0x365c18049698512 0xa2428782a312d2) (w 0x124a151c33f0686 0xa8c36682b917da 0xa8e07285290686 0x14a44724969975a)) (q (w 0x6e412e4bad81ca 0x1fac40e876500ce 0x365e2e687b90e86 0x365c42382231bdd) (w 0xd428e85711b5b 0x37be0fd80eb0246 0x17346cb8b230e85 0xb8c60c4b239936)))))) (q (q (q (q (q (w 0x19ac64842a18542 0x1ee43a1881d0df6 0x1e3a60cc5cd0ba6 0x1d3c3e287f715f6) (w 0x306257dc551108e 0x17343dc87eb04ee 0x15442a7853715f6 0x44415082ac9833)) (q (w 0xab40758dac8543 0x15c41508b230582 0xd141c183230a3a 0x4b2004c009001a) (w 0x2c8c16082ad1bde 0x1d3c073878e8543 0x394294876d01cf 0x2c8e0d68782868b))) (q (q (w 0x1fac40e806704ba 0xd142e687b90e86 0x1db41518bad01d6 0x14dc2a785510a52) (w 0x2e1c40e434581ca 0x365e3dc8743108e 0x2415083451bf1 0x15442a785370a1e)) (q (w 0x2eb4151854d0eda 0xa24072852912d2 0x240ef8c188013 0xa8c07285290eda) (w 0xa862e6886c8013 0x15341518009108a 0x1534150400981ca 0x3942a6884501ca)))) (q (q (q (w 0xbbc5eb83528543 0x1d3c3e2882900ce 0x6e46d542a393d6 0x1f143e387350eae) (w 0x147418382a304ee 0x253c25381f704aa 0x14dc28782c111e6 0x1db419285510a9e)) (q (w 0xa8e15080e50a52 0x2bea1a2c5cd0f89 0x394294876d03be 0x27ae6c5814a92d3) (w 0x3ac09387710372 0x20a40338969055a 0xa8c2e6874f0f8a 0x242a8854f0512))) (q (q (w 0xa8407285290eda 0x1a3c57f85a48547 0xe5428e86910ae2 0x2b040ef802307a6) (w 0x1a7c3738a231922 0x1bec37c86f70cd6 0x365c13b83070ba6 0x1ee43a18847103a)) (q (w 0x14dc28785210546 0x108c19285510a9e 0x394294876d0012 0x233c3fb42a18542) (w 0x2a150c2a10547 0x29f44dc84830766 0x11242628172872b 0x18746e18487063a))))) (q (q (q (q (w 0x28d42e483950602 0xa841a1833f082a 0x26144850f0012 0xa860fb82e10559) (w 0x7dc15682df02e5 0xa2430e8487094e 0xe5628789f1022a 0x17da243c5cd0e85)) (q (w 0x17343dc461d8986 0x25a60d38a7a8d1f 0x2fc2560c5cd1039 0xc742538afb83ee) (w 0x6b43a94aff8a1e 0x167469f800e975b 0x2bfc004820d0a6a 0x37125f8c50f0512))) (q (q (w 0x36d409489b91a06 0xe542878aff17e2 0x26e612a851c872b 0xbac0fd8035054e) (w 0xa242878a591b6a 0xbae52c8db4854f 0xa9e14482a7141e 0x7dc0d68c210559)) (q (w 0x1fd414484a70f1a 0x1d34072854d0a6e 0x283e072854d0572 0x3ac0a581ad0f19) (w 0xae43a68067141e 0x331c37d864f054e 0x209c2a887c30fea 0xa9e072854d0a9e)))) (q (q (q (w 0xa9c507c41d08b5 0x3942a685cd108a 0xae417542a78012 0xbba175c2890d9a) (w 0x9dc14482ad0582 0x2e4437d868d167a 0xa2466e4aff854e 0x1bec3468a170ec2)) (q (w 0x9dc175873f0ba6 0x283c07285370a9e 0x153c57f881d1056 0x3942e682a70012) (w 0x2fc60048a0e95ff 0x23cc3ab8ceb1449 0xab2610c0e50aa2 0x1f1c1448c21167a))) (q (q (w 0x15443dc8bf105d6 0x1bc445680e50b9a 0x153c57f87b51722 0x2bfe0728551054e) (w 0x32443b181df1bf1 0x1bec346866b142e 0x334415c87411722 0x1edc40d883b04ee)) (q (w 0x153c29b828915fe 0x3942a882a7072a 0x31540d6878095ff 0x1e425f8c81b0e82) (w 0x163c2d282ef0d76 0x31540ff81ad0a6a 0x19ac34682771446 0x1b9c37888ad0df6))))))) (q (q (q (q (q (q (w 0xbba511c5d30dee 0x14d42c785a50d76 0x289436f820d0d77 0x9dc0758a230ea2) (w 0x1bc445686fb0d1a 0x1b7e2e986f70dce 0x1cfc17a81ad0efd 0x174c37d868d0dbe)) (q (w 0x1b7e13b80eb17e2 0x2bea511c10d05d5 0x129c2ce8b63137e 0x2d5410685351506) (w 0x1bc44568a250eae 0x1f1c2e68b910f72 0x143c36f87b70f6a 0xe54004854f0a6e))) (q (q (w 0x3ac0728551054e 0x1d6a36fcaff1446 0xe543f488f3144e 0x2e4437888ad165e) (w 0xa9c072854f0fce 0x2c4a4dfc6df0ff2 0x2a443ad87ed07fa 0x16742fe81a3035e)) (q (w 0x68429a87791506 0x4440918db49447 0x48c512875a8247 0x3ac62a8a23041a) (w 0x1b9c52a8717137e 0x1bdc33588ad0d3e 0x2e4437d86f10df2 0x1ebc004854d0a1e)))) (q (q (q (w 0x153c3f387f90aa2 0xe543f485cd0fd6 0xa9c36f80e50a6e 0xbae5fb82ea937f) (w 0x1b7e36f89bf0e72 0xab416088f31935 0x20e42a78289167a 0xbac2a6886d072a)) (q (w 0x26fe07286df0aa2 0x1a2c51081ff0d75 0x193445686670dce 0x21b413b86470c96) (w 0x264c0a546bb81d6 0x19c4df80eb0d76 0x1fdc43882eb0e9e 0x1b7c41c87c51052))) (q (q (w 0x15342a785370a1e 0xe5400480e50aa2 0x1b7e03389ea8d77 0x15443e280eb1326) (w 0x1fdc2a6886d1052 0x3942a782eb0e9e 0x26fc15084a6937f 0x1d0a4dfc6bb0512)) (q (w 0x2a2a4f5c7410446 0x1d9413b8ddb05c6 0x88c07c8845103a 0x88c3dc42e381d6) (w 0x2fec3c04a238f6e 0x289640d882d00ce 0x211440e8b230dbd 0x27ac512822305c6))))) (q (q (q (q (w 0x1bec335864f0512 0xb8e51188cf0ba6 0xe544df82eb141e 0x153c2a685510012) (w 0x1b7e35d80e50a6e 0x17da3e0c1f70f81 0xa824f5c5f309f2 0x23642538c2b025a)) (q (w 0x116423b8ce30c0a 0xb8c4b886df0baa 0xe5435d89bf05d6 0x153c2a685510012) (w 0x143c14480e50a6e 0xeb468386628013 0x17542fe8d230be6 0x341c30e40e58b0e))) (q (q (w 0x14d41a184211a1a 0x256c2538c5701ca 0x175410680090a1e 0x1874238412d8b0e) (w 0xeb465142e393d6 0x341c686851d08e2 0x143c2538c5705c6 0xcf42c385d50012)) (q (w 0x39429a42e38686 0x2428782e31652 0x142072c00f041a 0xee41fe8091017e) (w 0x2bcc23a4091896e 0x834298854f0122 0x24287851d0e32 0x372443840919652)))) (q (q (q (w 0x1fe205fc7df0fee 0xb8e14983911416 0x1f743d687b314f5 0x188c17187e10f92) (w 0xbae2e986fb0d1a 0x1e1205fc1a1017e 0x1fb41cac7230362 0xac40af806b0352)) (q (w 0x2d1a331c0bf05d6 0x214c13b83df0382 0x20a443687f70ee2 0x13146fa86630f8a) (w 0x3c245843d0862 0x14d42c785310a6e 0x214a331c46b041a 0x1f7c3fb87711b0e))) (q (q (w 0x1f745ec87ac8d77 0x1bdc31186e705c6 0x2812171c5d30df6 0x1fac3f6875b09ba) (w 0x1b7e3e487f90ef2 0xe446cc42e385c6 0x1dc442388530f1e 0xb8c3ef87f710e2)) (q (w 0x1440ba80cd0322 0xee41e7809300d6 0x244230846b0cc6 0x14740ef8d070e32) (w 0x2ca400780091a42 0x163c298854f0a6e 0x394106850f0a6a 0x3cc1ed40919b6a)))))) (q (q (q (q (q (w 0xa4c5ec801f01fe 0x238c44186e7052a 0x366c16886850d12 0xec3fb80cd84ee) (w 0x219429a858f0a6e 0x153c4148b290f8a 0x21c4436850f0a62 0x20e4004820d0fbe)) (q (w 0xafc480845a85c7 0x3343f5466388e6 0x21143dc881d1092 0xec480845b0fa6) (w 0x3361bd820d0b1e 0x1d9439084bf1771 0x21243f58b3917a2 0x7ac6eb88a9108a))) (q (q (w 0x1b9c37885cd09d2 0x31223d9c5d30dee 0x2ee43b348d985a2 0x236424584990e46) (w 0x2ce437b86e717a2 0xbea46cc5d30de2 0x2e2c215802101e6 0x22b42e688a90932)) (q (w 0x22a624c870085f7 0xb4417d88d910a2 0x174c37883930076 0x20ac6f8885485f7) (w 0x1f521c9c86f0f8e 0x1f743e787ad1be2 0x1bdc373839305f6 0x341c28e42fb8ba6)))) (q (q (q (w 0x1c5c0528d8d1b72 0x20cc3ad826314d6 0x1f9c3fc87ed1672 0xbec3e487af0fea) (w 0x1bc437b86e70f66 0x56c0ae81550ba6 0x163c29b85cd019a 0x14c42a786630a6a)) (q (w 0x36d41068b290a1e 0x7ac4a240cd8012 0x1bdc3738c45105e 0x20dc3f482771722) (w 0x198c06687b71036 0x3c004809105c6 0x153c29b8b2901ca 0x143c29a858f0a62))) (q (q (w 0x3c21c8db5041a 0x348428b40919b6a 0x55628a8b66819b 0x2ac0c885010771) (w 0x5d42c589c51942 0xafc48084a70892 0x11cc69084b702aa 0xd0c19e80090a1e)) (q (w 0x6aa171c20d001e 0x1e0438f87a10272 0x1edc40d88370e82 0x1cdc48287148357) (w 0x23b43e487dd0f9e 0x1dba0d5c1ab131e 0xb8c04842fb9432 0xcf41a184751b6a))))) (q (q (q (q (w 0x1f52171cdb50122 0x1bec386868d1afe 0x1aec2e982eb0dbe 0x2fe23580bf019e) (w 0x2fc26289f71605 0x9142c585170a6e 0x143c0ef871903fa 0xd0c072800f0012)) (q (w 0x2440268049067a 0xb8c2358d211b6a 0x2fc21c851c817f 0x36d4007850f1a42) (w 0x1f141ae8828817f 0x28643b84245857a 0x20e43ef835d90e2 0x21246e587ea8727))) (q (q (w 0x1a342e688450f72 0x375c3ef44498df6 0x194174872a88eb 0xf6c1a78355060e) (w 0xa540f180eb01e6 0x238c441893b0526 0xb4443286850d0e 0x25fa174c8710fee)) (q (w 0x1fdc3c7872b0362 0x112622485d287b7 0x366c3b881cd05d1 0x21c43fb82771432) (w 0x20e43e2882910da 0x91423a813f0892 0xec05f800908e2 0xd0c19280e5001e)))) (q (q (q (w 0x36d404882e3067a 0x129c0f689d28123 0xb8c04880bf8aa2 0x368c3ef40919b6a) (w 0xbac1ae883881cb 0x91407281a1039a 0x5840c8813085c7 0x143c28b83ad05c6)) (q (w 0x36d419e80490686 0x2438c8d0703be 0x2fc6838ccf02ea 0x3362171c0091b6a) (w 0x214c3c78277036a 0x1f14414886d0fee 0x163c12280e50892 0xd0c19e820d0a5e))) (q (q (w 0x33417180bf0012 0x3c048858b0a1e 0xeb42fb42e39b6a 0x341c17185d510d6) (w 0x162c05f80090a1e 0x162c28c8db5001e 0x129c2878db5001e 0x20e4111884685c7)) (q (w 0x61c143825885d3 0x59c0b281310396 0x255a0c3cdb50092 0xb4442983df09ba) (w 0x1fdc423878f0a0a 0x20e4414886d10e2 0x256c2e484490bf6 0x108407281870562)))))))) (q (q (q (q (q (q (q (w 0xc741d283ad0762 0xd0c004850f0a26 0x36d419e80bf048a 0x19439541878b16) (w 0xee41e783fd06aa 0x330c42942eb897e 0x2ac49d88bb05d6 0x366c3b886870d16)) (q (w 0x211c3c782771432 0x20a443688710fee 0x39422488390f8a 0x291438040ab848a) (w 0x366c2f8868501d6 0x1fdc13b82eb85a2 0x1f7c3e2886d10e2 0x9dc1758a5a86bb))) (q (q (w 0x69c47f876e8773 0xb446d48a0d10a2 0xee61dc886f0f1a 0x33c1d3814f0895) (w 0x337c175414f81a6 0x233c1dc87c30f8e 0x1c641ae814f1b46 0x2ac28e8a5303be)) (q (w 0x24287812d19e2 0x1340248343064a 0x36d419e80bf048a 0x34c0eb412d8b16) (w 0x46c25b83a7029f 0x24c41a42eb8886 0x4c40e581cd0312 0x59c0b2871905d6)))) (q (q (q (w 0x171c158851d14a6 0x129c2c58187025a 0x2428780bf05c6 0x12419e8091001e) (w 0x2112049cdb5009a 0x147439381df1832 0x129c2c580ab0a2e 0xd0c19280090a1e)) (q (w 0x113c41b40ab867a 0x1fa43a087d1105e 0x1eb205fc7b71036 0x6ac3ee87cf0a92) (w 0x270c05f898f11da 0x2fe18381751112 0x2fa096c009057d 0x77c68380d30a0a))) (q (q (w 0x14bc28c8d150bfa 0xebc1d2812f0a1e 0x270a05fc3b1075a 0x18040c7860b0e4e) (w 0x18941ed413183b2 0x39430281878892 0x31340c34189848a 0x96416081310312)) (q (w 0x91407285c1050e 0x222422483928263 0x4c406982850bee 0x39405f85250a26) (w 0x17042538175048a 0xeb41d8812d146e 0x2ac18383a5075e 0xc94048800f041a))))) (q (q (q (q (w 0x134024833d0686 0x24c004812f1b6a 0xec41d588348157 0x271205fc3b5076e) (w 0x171c16d8443098a 0x39415f8cf081cb 0x3c00480ab1a42 0x2460498db50122)) (q (w 0x143c0aa83af1af5 0x36d400780910aa2 0x8341a08b968123 0x110c25989c48127) (w 0xe2a055c417088e 0x1ee2072c10f023e 0x9d46ef412d868a 0x4c623685b0825f))) (q (q (w 0xde20aac3170901 0x1f34308418787ee 0x22d46d3418993da 0x1eba0d5c57b10c6) (w 0x7663f687f5119a 0x1ea2106c40716ed 0x25b45bf4285839e 0x13cc2478c16850f)) (q (w 0x1bfa158cc1109de 0x33ba16dc4ab096e 0x72c04f42e38972 0xbae2ae85b2813f) (w 0x25921a0ccbf1bed 0xbac463435d9142 0xc9e1938dcc85d7 0x9a21c9c0ed17c5)))) (q (q (q (w 0x7244fc4235846a 0x2560d2809484d3 0xc4211ac23504e1 0x30406842718226) (w 0x20ac29f885e81a3 0xeae29c885e874b 0xebe3c385390f19 0xec616884250e01)) (q (w 0x1c646ee824d0329 0xbe46278ddc876b 0xee643d8ddc876f 0x2d7a1d5c3ab10dd) (w 0xc4c70143db8afe 0x2c18087da8843 0x2dfa224c011001e 0x107a227c6070bb2))) (q (q (w 0xfec224441f851a 0x165c227898707de 0x8ca224c6070a6e 0xc8c015822d0566) (w 0x2d640f685bb07f6 0x11243cf827f0afe 0x1da2015c6070a6e 0x21ba159c7610a7e)) (q (w 0x36d2224c82b0a8a 0x243d644718016 0x12062e6887088eb 0x3092280c47b0bc5) (w 0x153c45b451387b2 0x44c5e245158a1e 0x162e0de8ba08a6b 0x7cc1908bcf0a35)))))) (q (q (q (q (q (w 0x16ce46a8b9a8b63 0x17c60e38ae11255 0x14322fec4090a19 0x2b7a312c509074e) (w 0x1fc6f6466387f6 0x1b7e2e185188d77 0x27ba386cbc312ed 0x2c5a38bc4170956)) (q (w 0x6c6b4471988ce 0x9d449447a1885a 0x33fc18b84e08f53 0x6bc61144e18a1e) (w 0xc4c63b85168f67 0x186c62d8d5c90f7 0x217a002c0050c22 0x1b0c52c88898b96))) (q (q (w 0x129c6688be9021a 0x43467846c38512 0x1b0a450c289023a 0x2ff2361c13f0e96) (w 0x11945a2474b88ce 0x1b0e3618870916b 0x22de0a28cbb0295 0xa1a33fc67f13b9)) (q (w 0x165c2278df3130e 0xc1c5c342878c0e 0x233609c89da918f 0x129a46cc1c71535) (w 0x3ac67e48ed8502 0x24161d4851e91ff 0x31fa494c4df0c85 0x11644abc33b010a)))) (q (q (q (w 0x6260c48c5a92b7 0x24ce2e189331725 0x70416b84a11401 0x13742288b9e92cb) (w 0x1eae2bf87aa88a3 0x1b641c08577191d 0x26fe19f81ea8db3 0x367c0f68cb70dd9)) (q (w 0xa34401855118ae 0x82415a84a70b8a 0x1f7c3bd8da29007 0x336c47f825c8ef7) (w 0x11dc0298a0d039e 0x1bb4628822d035a 0x1e413e80a30eee 0x2b43ac84a703da))) (q (q (w 0x1f442ce88bd0aa2 0x1b9c5e887151342 0x237c39b8b910dee 0x200c3e487df0422) (w 0x8244338c290b1e 0x1e63bd87cf0a42 0x154403c88fb0fc1 0x210c6ca40798a1e)) (q (w 0x1e46d140ad8fbe 0x1f7c3bd8209015a 0x2b62508b6c80f3 0x323c2d183d30c29) (w 0x1c5623b84588ddb 0x1f7a143c54d050d 0x24a462f44d589aa 0x6d45438ac90d6a))))) (q (q (q (q (w 0x17e40a985b68ef7 0x1dec3f086030b06 0x99416087dd0b2e 0xbd4178826304ee) (w 0x1be434688831176 0x1f2c3ec86fb0de2 0x1f4a0a9c1b5047a 0x17343e78d0f15d6)) (q (w 0x1eb40a98cc70ba6 0x129c3e4877709aa 0x343a0a9c7df00f2 0x331c2e987cf15d6) (w 0x1f7c2e687d30f5a 0xa1c3ea44d580f2 0x2e1456d428782a6 0x11944df87fd17aa))) (q (q (w 0x6b40d387370eb2 0x1f243bb85cd0fa6 0x54e0a987d50fbe 0xbd413b82870fb9) (w 0x1eb426a86fb0d1a 0x1e60a980790f92 0x52c0a4813701dd 0x2a241c086a71872)) (q (w 0x54e1e884f281df 0x3ba143c46712b5 0x3be54385131702 0x37fa26ac11719c9) (w 0x114203cc7df00f2 0xb5c1784451864a 0x2ec06f81988e6f 0x3be0d780ee81bf)))) (q (q (q (w 0x13820ccc5751bf5 0x70439b44e18a9e 0x1cde02f83568aeb 0x327a2cfc38d0b3d) (w 0x32fc2db43cb8796 0x12f4573859b07de 0x30ec2bd8a47095a 0x13c1ba47598baa)) (q (w 0x1dee08a8acc8eef 0x1eb60d784dd1615 0x10fe527843f055d 0x240a3e4c49b1075) (w 0x381454847cb8c12 0x1f4600480788f9f 0x23c23e9cb0f1b69 0x120442447d58932))) (q (q (w 0x4940898db48fb3 0x1f7e09288968fbb 0x1f862ec890711ad 0x36d2401c5cd1089) (w 0x1aee35d816100e6 0xdba188c4b70621 0x172c42d4867866e 0x23ee4568c2c912f)) (q (w 0x28f247fc45f15dd 0x36d41468ad1083a 0x119c3a588dd1486 0x13c02383708e97) (w 0x240e2e68a8091bb 0x2e922b1c3350ac5 0x15c4639492981fe 0x26862e6876492b7))))))) (q (q (q (q (q (q (w 0x28cc4e1cbd512ed 0x11a418849d388c6 0x276e2e6883e8623 0xe024eec5cb1041) (w 0x1b0c3a849eb89b2 0x1264250876293ef 0x27e62e6883c8ec7 0x2e22500c0270715)) (q (w 0x95643b851904aa 0x24ba43bc2c310fd 0xec44b5487f85a2 0x21bc6458836925f) (w 0xc7c005496b8e9a 0x275e4eb8c8c863f 0x28165b985351b69 0x1a82505c4c10bf1))) (q (q (w 0x1940e48ce91316 0x23360d688cc944b 0xbdc13682650561 0xac626e81b51592) (w 0x227a3d6c1390f59 0x37640c64a278942 0x12fc257800a831b 0x20ac393881c947b)) (q (w 0xa2c08a82ac948b 0x13540358302948f 0x9ec45f44d582c2 0xb44497890a917f) (w 0x124c358490b8932 0x12e4005800f0022 0x105c6f14493897a 0x24be5258a5e8d63)))) (q (q (q (w 0x2956279847b0ce9 0x2c6252fc4c70ec9 0xb5c50e49a7934e 0xfa44d58d7094d7) (w 0x292c1ba4a8b87ea 0x2f1c3e34acd867a 0x4a45868c1495b7 0x2b6c3d74a8f951e)) (q (w 0x11c6007847095b7 0x2b8625f8cdb095e 0x2d0a238c01108e1 0x16744a04aef87fa) (w 0x2bfe0078d7095f7 0x2c0e25a84c908e1 0x11c2585c2c312fd 0x11c2261c4b10986))) (q (q (w 0x3b461c43f587ea 0x21d467b4b0d8292 0x37443d348759a02 0x7342694b0f8cf2) (w 0xe341c185050a1a 0x2c8e25d85349627 0x27bc1bc84191515 0x2fe2597c3170e2e)) (q (w 0x25024ddc7131376 0x16da229c4530792 0x117c1384941932a 0x46c6184271898a) (w 0x28cc13889c2932b 0x117c5768b730d5a 0x2a345b149c3882a 0x105422f84c50966))))) (q (q (q (q (w 0x1e40048c1a967b 0x17c07d81468013 0x1d5c67589c6828f 0x2d0e2cc879e938f) (w 0x278406780491b5d 0x37a5a3c3cb0146 0x30e46988145033e 0x1f1a06fc05f00b2)) (q (w 0x11e42478b631642 0xe5c2758d62833f 0x2d5621186f90d3e 0x52c0a480211a61) (w 0x1a445aa80df06a6 0x18543538c8d0c62 0x193c34681c70702 0x1a7c1cb86fb0cae))) (q (q (w 0x2cd43e140df8df2 0x2e0406f847b033e 0x22ec0e387bf0f62 0x1be434f89bb0186) (w 0x1dd419287af0ba6 0x1ab206fc33f0f8a 0x3bc3ba419f94fa 0x1efc3d880df0f6e)) (q (w 0x1be445d86fb0c9e 0x1f1434787c50ba6 0x18c60928c2681bf 0x1f1c17882d108e9) (w 0x34bc3e185971556 0x174c37d868d01be 0x306c3d781c70f8a 0x11b418b849481bf)))) (q (q (q (w 0x23fe19988fe892b 0x1f2a093c12700f1 0x30e44ef47cb87f6 0x54e26d81529377) (w 0x1e226dc2d111d1 0x15cc44241198232 0x135422a43dd87ba 0xa2c03c4885968a)) (q (w 0x23a624789848517 0x8c24efc5cb1061 0x308a53ec22d054a 0x1a341784aab9382) (w 0x6125aac2d70372 0x6162528c430caa 0x1e216fc2df00f1 0xaac03c41e983d2))) (q (q (w 0x7d60fa80788557 0x1e2154c2a900f1 0xab403c41218242 0xabe1578078855b) (w 0x1e2095c28f0255 0x43403c41118222 0x45608a8078821b 0x1e208ec11d00f1)) (q (w 0xa9403c41298252 0x7be0f78078854b 0x1e2449c89300f1 0xae403c42b7856e) (w 0xa2614480788573 0x1e214ec29d00f1 0x7c403c429f853e 0x7de0fb807883e3)))))) (q (q (q (q (q (w 0xafa0fdc1fb00f1 0xa3c0fe42bf851e 0xb86170807883fb 0x268a4ccc99900f1) (w 0x23cc03c49a3851e 0x2936526807891e7 0x1e24d8c9b100f1 0x293c03c494f929e)) (q (w 0x259e4b38078949f 0x1e2572cae500f1 0x226403c4aa7954e 0x4e00980789133) (w 0x1e2550caa100f1 0x2d8403c4b5796ae 0x2d6e5ad807896b3 0x1e25afc28f1725))) (q (q (w 0x10d403c4ab7956e 0x25764ae8078886b 0x1e253fca7f00f1 0xa3c4fe4a35946a) (w 0x138e271807893fb 0x1e2366c6cd00f1 0xa3c4c7476d8eda 0x2d861478bcc931f)) (q (w 0x1e25b3cbdb00f1 0xa3c47e4b6d99ae 0x21ae147886a91fb 0x1e25bbccd300f1) (w 0xa3c0c54b899a16 0x2e4e66a80788317 0x1c9a2f6c28f0bd9 0xa3c6ee4727851e)))) (q (q (q (w 0x2e6e1478d06972f 0x1e22b5c56b00f1 0xa9c03c4b1b9636 0xed614783b4854f) (w 0x1e25cfccd100f1 0xa3c05f42ff85fe 0xee614783b8817f 0x1e241ac28f1069)) (q (w 0xa3c05542a18542 0x48e09180788157 0x1e24e2c28f1389 0x1f0403c4b5396a6) (w 0xede14783b68f83 0x1e2472c8e500f1 0xa3c27046c38d86 0x24ce147893289c3))) (q (q (w 0x1e2450c8a100f1 0x10fc03c49f793ee 0x291e5238078887f 0x35023bdc77b00f1) (w 0xa3c5224ba1851e 0x2a3e5478078948b 0x1e2147c28f0929 0x6c216407994fa)) (q (w 0x12562b889088037 0x187a484c46517a9 0xd5253ec6f1020a 0x11c2520c21d1482) (w 0x2ee62598ba5898a 0xcfc10585c308b5 0x3c00589a8978b 0x2f1e53b86789353))))) (q (q (q (q (w 0x1e9c2ce8cf91a49 0x21c469682e9178e 0x1bc3ae8814978f 0xb5c0dc87888ebb) (w 0x252c2ae87c50fee 0x12ec2e1886d0ee2 0xc5c5ae89190916 0x11a45e385db0e9e)) (q (w 0x246c53d43118622 0xfd61f483f48f13 0x216419c85c31b1d 0x5ce242817290b3) (w 0x2d941fa84cd0b3d 0xbe46ad44858a1a 0x7ec0948039088e 0x20a217ccb1b102a))) (q (q (w 0x2dcc6884447958e 0x2d962578284958f 0x170c08f8b9b0a39 0xc0208fc4430896) (w 0x2a2c1b789c5004e 0xc5c5978b5d0832 0x42597c71713de 0x19ec25b84ab14ee)) (q (w 0xdc45bc8a008023 0x25dc20a83171232 0x12ac231847107ea 0x46008867b096e) (w 0x12ae25684bd12ed 0x20ec42a86f51091 0x120611184809403 0x1bb253bcc57094d)))) (q (q (q (w 0xa5421586590bba 0x3fc503858f03ca 0x2bc43e88c29133e 0x1fc43f18a770ff2) (w 0x220c45686fb0c46 0x174c37b86e70de2 0x84427481d90a8a 0x5a232cc7f70fce)) (q (w 0x22cc23287fd18da 0x5a63ad82110e72 0x5a407f8c650cb1 0x28642e986f1115a) (w 0x7642a287f90fa2 0x27cc42c87e709d2 0x5a653b87f70422 0x5a60b486f50fd1))) (q (q (w 0x1fdc2a287cf0fe9 0xce4231845883b3 0x129a376c7e70cb3 0xc7e548831f1422) (w 0x1fdc4cf88c712dd 0x1bd43f486ed11c6 0x331a3e7c50f0fa2 0x1bb43fb87cf0de2)) (q (w 0x107418f83028f9f 0x1f3c192845b1506 0x26e218fc50f0d02 0x1d6c0c78191006a) (w 0x5d40d180a109f2 0x1de438786010342 0x1afc2938c5503f2 0x10744808a59094e))))))))) (q (q (q (q (q (q (q (q (w 0x116c54185bf0b8e 0x143c37687f708b2 0xafc37a87e901fe 0xd6108813f0fa2) (w 0x1c3c1838a5313c1 0x2e1c28184ff0eb6 0x1fe43008a1918aa 0x1e9c2e084a70182)) (q (w 0x14a429282b5190e 0xd41928343067e 0x3fc28787f70dda 0x1f4415f86f50fd2) (w 0xc7a01ac211027e 0x1eba01ac035178a 0x139201ac03502d2 0x1dc2050c66d0d82))) (q (q (w 0x286424041699342 0xc7e3e889388347 0xc4c2be85590a2d 0xb3c52f884889cb) (w 0xe842bb44f985a2 0x140e16885e3165a 0x14962ae81f10a3d 0x149e2ac8d8106f1)) (q (w 0xb443b28a0b1091 0xe2294c2c1059e 0xe60fc851d04ae 0x129a0fcc4f90fd5) (w 0xc042e182578072 0xc5c1b8833701ca 0x39623686ab0b5e 0x3941a488dd0ed9)))) (q (q (q (w 0xdc41bc854f082a 0x1aac2d7846d062e 0x7f4529814e89f3 0x12dc1d981610a3a) (w 0x1346ab8437098a 0xde42a784150692 0x16bc236831706e2 0x39457f84f9017e)) (q (w 0x357c2e186ab082e 0x13421c8834809b 0x357c0728aff09f2 0x1aac20b85c3062e) (w 0x2fe0e08788809b 0x15c428e81df1261 0x1dc416e84a10bce 0xc5c075887110a6))) (q (q (w 0x105c0268a8b0b86 0xe9c26840e58d56 0x2fe16e80be829f 0x2a2c0a780e518c1) (w 0x3963558417009a 0x7b457e83a90b19 0x170c18b8d6b1162 0x229227cc04d082e)) (q (w 0x13844a145779396 0x245c57f8afd0786 0x13423680e50236 0x105442386ab082e) (w 0xf0c00540e589f2 0xf0c27089028017 0x10541d38aff07d6 0x3943558417009a))))) (q (q (q (q (w 0x13e61338c9c89c3 0x240a2e0c2dd0c3d 0x1054270828f0a9e 0xf0c57f40e581ca) (w 0x157445883750752 0x105c2e1846d062e 0xa3e02686ab0b5e 0xdd45af89610015)) (q (w 0x47c30e400b8b86 0x16fc57f84c30752 0x47c2fb44e1882e 0x8640ff8050823f) (w 0x21cc45286870cca 0xc0c43682790fee 0x214c39582570b7e 0x77c20a89030f8a))) (q (q (w 0x47c21b85c30a3a 0x20643fb40518b7e 0x9e42d486eb0d1a 0x1f14429886d0e56) (w 0xfb402885711206 0x153c1b084e1078e 0x39400585370ab2 0x16bc20a846d062e)) (q (w 0x105c0268a8b079e 0x129a005c28f0d56 0xfac1e2856f0f82 0x2c5ab83a715fe) (w 0x170c20b804d1516 0x2e35583170b7e 0x12dc4d5863908e1 0x1cc6a783170e2e)))) (q (q (q (w 0x2c32f86ab1b6a 0xfb431c404d88da 0x3962a78bba80a3 0x240c08fc46d1195) (w 0x36d412bc07301ca 0x2c236865f0d56 0x182c2cf428f862e 0xbac6af814f06c3)) (q (w 0x47c03980e50aba 0x197c3558db5009a 0x2c4ca8d4f08da 0xd84238414f862e) (w 0x1cc07283c30986 0x197c3558db5009a 0x353c1d3831708da 0x2fc3fb42eb8016))) (q (q (w 0x21b442984c310e2 0x1fda05fc7c50ee2 0x1b9c27c8095059e 0x13c436886cb0caa) (w 0x1e3c0df886509ba 0x2fc1dd83ed0e56 0x21b442e87710f8a 0xbac1ba853710a6)) (q (w 0x293409f81dd079e 0x394245891901d6 0x47c147884700e6 0x197c3558db5009a) (w 0x2c4ca8d4f08da 0x2aca04ac14f062e 0xcdc05f411f87ca 0xa3c0a7809506e2)))))) (q (q (q (q (q (w 0x1aac6da8073009a 0x197c4ca8317149a 0x353c236891901d6 0x1cc18040958016) (w 0x205205fc37906de 0x11b4005865f0d56 0x6fe4a18846829f 0x1cc07283750676)) (q (w 0xc5c2368559029e 0xc5c2368257012a 0x1344044886a829f 0xc041c7830506ea) (w 0x2fc1d38401029e 0x353c32f80950ab2 0x11b40058a4d132a 0x332005c3170d56))) (q (q (w 0x25626889bd0af6 0x1d94424890d0e85 0x16ac2d68600817f 0x89c11082b4829f) (w 0x22c071814f1aca 0x120c48c80270256 0x10141f58095082e 0xdd41b783a70802)) (q (w 0x38e2ac800b062e 0x120c48c8de516d1 0x1084268814f882e 0x89e4af834919fe) (w 0x1d1a12bc5cb0ed1 0x2c486828f8b96 0x2ecc69e809485d7 0xd8639d8559062e)))) (q (q (q (w 0xce412b82eb1112 0x218c48142eb89d2 0x173417580bf0af6 0x2fe071800b062e) (w 0x38a175c4b913f1 0x89e05f82eb044e 0xc5c57385631205 0x89c25b85cd0e2e)) (q (w 0x9c4998918844f 0x7f2175c3170102 0x172c42543c3844a 0x89c0088339078f) (w 0x1dc205fc0e3017e 0x1d3c4388853121a 0x441b080110016 0x10841a44227817e))) (q (q (w 0x15c42f443618706 0x89431185b50e0e 0x31043fb81fd0532 0xd241b182eb0792) (w 0x122c2ac831719ce 0x2c3a7822701c6 0x2fc43881df0ee2 0xb6c0a78094844b)) (q (w 0xd842ac8225066a 0x53e11380bf01c6 0x339c62083c30b69 0x62c57e80330792) (w 0x34f45f7857b0c8a 0x38c2ac8317029e 0x2fc423800b0e9e 0x98c4c44033844e))))) (q (q (q (q (w 0x6e430385b90ae2 0xd8c4af83c90fee 0x147c673834910e2 0x1dc40198cff0fe6) (w 0x156400583170e9e 0xce11380bf01c6 0x1d427286fd09a1 0x24645f78ba10b86)) (q (w 0xcc00389c50156 0xce2ac800b062e 0x170c20c8bff0255 0xc5c01984430896) (w 0x3a019c5590016 0xc0c2728075176e 0x14d42e1841716be 0x156418b8443101a))) (q (q (w 0xfac4ce40ab8066 0x106457f8b5f0606 0x219a05fc559062e 0x2052007c00f07d6) (w 0x22c11085330db6 0x24b428b84050b56 0xc04182837506de 0x2c05f89190226)) (q (w 0x2ac26284b3001e 0x22e18b85590066 0x12cc04582eb0a4d 0x156418b80330156) (w 0x3c5c4838a8067 0x246435885c315fe 0x2c6c2ac8127122e 0x252045c3170066)))) (q (q (q (w 0xc0c1b784430802 0x156418083850716 0x22c18b80331636 0x3c1fb8d7c812b) (w 0x2e242e18898801f 0xc5c00780948157 0x3e2ac80330156 0x25628f82a519e1)) (q (w 0x156405585c51232 0x105c18b80331636 0x16ac30040e3801e 0xe3c6be848301c6) (w 0x110c58d85590156 0x3c20b83170066 0x38c2d6809481c7 0xe3c2e28d7d1232))) (q (q (w 0xcc58d85590156 0x2560078417062e 0x38e0db81a90e45 0x1cac07189b71a01) (w 0x240c209874f10a6 0x143c22a809506ea 0x3ac38b808b0016 0x105c221848b1232)) (q (w 0xe3c6be8405079e 0xcc58d80ab001e 0x1722045c3170ab2 0x120c045892d053e) (w 0x3c20b89190886 0x3e2ac83170066 0xce20c841715fd 0x22e2bf81f70a3d))))))) (q (q (q (q (q (q (w 0x2fa04ac3170475 0x55448140ab882e 0x2fe007845f094e 0x2052071c7d11205) (w 0x4ae21a84e3022a 0x250a0a7ccff1285 0x117c0aac8470fa2 0x33220d4c00f017e)) (q (w 0x1a1417841b78d1a 0xb440e389248443 0x122c04a88710fee 0x214c211834b113a) (w 0x6a400780bf08d2 0x8966608846812b 0x30d45e784e50065 0x278a113c095062e))) (q (q (w 0x28ea11dc0eb19e6 0x2ac0038e0b057e 0x2f3c11384e516f6 0x2c18b823b186a) (w 0x71c04a845f108e 0xb442348853113a 0x2fc21187f70352 0x21c2007c34b001e)) (q (w 0x2fc00780ab9812 0x173c423400f812a 0x1d3c4c987f6812b 0x2f2a0d4c00b017f) (w 0xafc15a42278226 0x1e3a11dc075008e 0x1fdc168874f119a 0xa6426580868533)))) (q (q (q (w 0x122c263887105a2 0xa663a787f700a6 0x2f3c092823b1029 0x211c42982991322) (w 0x2c18b845f08d2 0xa662e2800f10da 0x131c43882d10f11 0x1f7c22180eb0826)) (q (w 0x170c14c82271232 0x6a4007886d062e 0x15dc39542998fee 0x15741b487c50eba) (w 0x21c44a582d106d6 0x12ec26284c710a6 0x1fdc00783170916 0x8ea14fc2270532))) (q (q (w 0xa7c2218a050b8e 0x252a11dc00b062e 0x104c4c884c5098e 0xa412881fd0422) (w 0x8ec1b6892d0a2e 0x8ee00783170532 0xc5c2928bd31125 0x2f4c5534299801e)) (q (w 0x33cc4e4429f8a22 0x14f414f851f03be 0x217414c87c504ee 0x131c4a582998a1e) (w 0xc5c4c8828b098a 0x2c3a7800f10da 0x211c3fb80530352 0xdb411d8127183a))))) (q (q (q (q (w 0x252c2e28298853f 0x21b418b84c5098e 0x6a4005874f001e 0x307442387f700a6) (w 0xa661b6823b024e 0x1cac42e853d101d 0x77c2b884130a62 0x145c5c4806f008e)) (q (w 0xa645e782ff125a 0xdb41b38853053e 0x1d3c436831708d2 0x3c11d81270016) (w 0x1d74656872a8533 0x214c4a5836b06d2 0x122c25d84c70b86 0x89c2258919122e))) (q (q (w 0x1fdc11d81270532 0x89e007886d062e 0x21c411dc18b1285 0x6a40a586470b82) (w 0x89c3b880f700a6 0x16a214cc00b0e9e 0x1d4095429f8af2 0x5ec67b412b8f8a)) (q (w 0x18cc45d80610196 0x1a1c344868b0c92 0x33da030c3e504ee 0xf940be81790c6a) (w 0x5fc31980ca82f3 0x5e40a588750c96 0x9dc1f280611b76 0x166a5800480c3)))) (q (q (q (w 0x3d4334813b1176 0x14f4567821f1392 0x291c0ef87d110ba 0x1d3c43288130846) (w 0x3d606d87f704ee 0x27b40a587cd0009 0x1a1c34586491176 0x36c07a82c114f6)) (q (w 0x1cac03d806f102a 0x108c3fb812b00c2 0x14c0d488651026 0x2c3a782270ee2) (w 0x1614c800f10da 0x21c2030c17b0195 0x2aa442340db921a 0x33cc0a04005800a))) (q (q (w 0x1fdc2c586870c92 0x104c6da806f0e56 0x2c3a780eb004e 0x89c3b880530352) (w 0x144298011108e 0x214c007800b0622 0x6a454e406f800a 0x2c3a780f700a6)) (q (w 0x1064605887105ba 0x1bc58d82270ee2 0x144298469062e 0x2adc08a8db4800b) (w 0xcdc17c406f983a 0xfd41b884b905b6 0x1418b800f0e2e 0x171c67840f588d2)))))) (q (q (q (q (q (w 0x2c6c1b889ef151e 0x11a438b83f501ea 0x33c207ac005062e 0x4ae00680070512) (w 0x2f3c20c836505fd 0x4ac51a8a7f0896 0x253c4a5412b862e 0x3c002831710f6)) (q (w 0x5062a789428277 0x170c21982a90276 0x4ac33d88470b8e 0x5e60a088468277) (w 0xb1468c417b8cf6 0xb4c53d81450432 0x1bac346864f0cd6 0x15c456785a900ba))) (q (q (w 0x253c21f848903be 0x9dc29e896510e2 0x1fdc43688651026 0x49c3b880eb10a6) (w 0x2e4c1d4894c82fb 0x5fe00783170a4a 0x1f140be87d110b9 0x5ec1b983cf02fe)) (q (w 0x3c18b813b186a 0x140d4800b0e9e 0x4ac33d884701ea 0x4ec0a083748277) (w 0xc5c33d88470256 0x3944a1412b800a 0x10c45a98815108e 0xc5c2e38419082a)))) (q (q (q (w 0x2c02072c12b000a 0xa2415482c11982 0x9dc095848b0352 0x214c007886d0fee) (w 0x19240c4413b81ea 0x28543438573026a 0xb5c50b8a271602 0x1cac02884c310e2)) (q (w 0x10f443a8771102a 0x3ac0938129022a 0x219440983170276 0x3d442980050352) (w 0x2c3a7812b0916 0x3c43687f704ee 0x117c576806e80a3 0x394028884700df))) (q (q (w 0x2e4c1d9894c80a3 0x1443e2855d0a4a 0x1400783170256 0x10f43bb881480a3) (w 0xab452380790252 0xecc2c68bd30496 0x3966a9881480f3 0xab45238129087a)) (q (w 0x1e407ac5ef0c8a 0x7c42928d6b0b8a 0x1400783170aba 0x1dc444f87f680f3) (w 0x21c45e982ad024e 0x3c436831701ea 0x122c002800b0e9e 0xecc2b880790f8a))))) (q (q (q (q (w 0x279458d80e480f3 0x14442c686450bd6 0xc5c03c81fb03ee 0x1e61d98005001e) (w 0x3962e2829d1259 0xa9442e8c1d0129 0x1e428b851f0a1e 0x504028831701ca)) (q (w 0x39620a806e80f3 0x53a03cc079108e 0x19ec4238051054a 0x19ec0df405180f2) (w 0xf1401940f580f2 0xcf4633837310f6 0x106418b854f05fe 0x14461a8bcf01ea))) (q (q (w 0x14603c8005062e 0x441fa817906f1 0xc5c42984690e2e 0x36c3a74079800a) (w 0x36e03c80510016 0x15744a5850f1285 0x1f3207ac00f062e 0x3ec076861113d2)) (q (w 0x27d432688b68253 0x135c62d83810252 0x204c43283dd0776 0x211c07a87c5130a) (w 0x1dc45dc84c511fe 0x6a4005874f01b6 0x21c403c800f10da 0x1fda06dc48b00a2)))) (q (q (q (w 0x14443880db05a2 0x21c4660888681b7 0x279c02b8c6a81eb 0x1e3c09c84dd10f2) (w 0x4942d887c50726 0x1dc44c88db5002a 0xcf407a84a1091e 0x77c43d8571064a)) (q (w 0x153c67f894b0a2e 0x219440983170a1e 0x3c43680050352 0x19ec423805110e2) (w 0x2c3a7807901b6 0x36c33d88471286 0x60400e829a800b 0x191200ac65111c6))) (q (q (w 0x1e6002867b11fe 0x1403c823b108d 0x1e6005874f00a2 0x1e7c5a18e0516c5) (w 0x3d637a868e81b7 0xab201fc03f0c35 0x6d4178412583ee 0x1ebc16880f50f76)) (q (w 0x36c15e41298d0a 0x4a6094877481b7 0x1ef40ef857116a1 0x172c29b8293165a) (w 0x238c3d782d10ba6 0x2e0c3dc41298252 0x2aa43dc412b8b9a 0x332439a41358b9a)))))))) (q (q (q (q (q (q (w 0x4a437d868d0256 0x4a607a87bb0f5e 0x116c3e8879f01bd 0x105407a87bb0f6a) (w 0x4ee2e687b90e6a 0x36e2e680db0f71 0x4ee09581290275 0x1ee409d8b3d1541)) (q (w 0x2452094c1290b9a 0x1eec094875715b6 0x1eba094c5db01ea 0x4ee07a87bb0f2e) (w 0xce46ea8a330d59 0x105422f89c315da 0x241c318819e8283 0x36c6c984b30bb2))) (q (q (w 0x14dc5e28141057a 0x1d5c2e587bd0ba6 0x4a438288f90276 0x81206dc5cd0f72) (w 0x2bca094cc090fae 0x1ee409482bd01be 0x1ed406d87c70b9a 0x1cd206dc0f50f76)) (q (w 0x1f1409a80db0256 0x3d61fa850481b7 0x1f12094c2c30529 0x12941af412b8b96) (w 0x4ee07f82fc826b 0x2e9a0a0c2d11931 0x2e440a7c6fb0c46 0x1ebc06d87b702f3)))) (q (q (q (w 0x34943e387c508ea 0x5ee3da87350f86 0x11620bec12b0f7a 0x5f43dd847701be) (w 0x1f143da82450d1e 0x302406fc73501b6 0x1264488847482fb 0x1ebc0bfc0db0f6e)) (q (w 0x181c39e8b628303 0x16642a68597089e 0x6263e285cd0f72 0x5f43e381810f76) (w 0x4ac3de873501be 0x1b1c62f877481bf 0x1f1c3dd82a71216 0x168460481890f5e))) (q (q (w 0x1edc09587bd0f8a 0xf7c6e0417d81b6 0x1d5c5778b628303 0x1edc3e88a1917aa) (w 0x74423288af01b6 0x22ec0c087bb033f 0x1ed43e18b910df2 0x5f434780df0f6e)) (q (w 0x36c09587bd0f8a 0x337c6cd87d081bf 0x2e4437d868d01be 0x1ef43e2817d0f86) (w 0x37e3d787b50256 0x37c0d4cd250f8d 0x7ee0da877481bf 0x1ebc06f87bb166a))))) (q (q (q (q (w 0x1f140be87b50f86 0x1ab418989d281bf 0xfd44d3892f06de 0x153c28784cd08c6) (w 0x2414207417d8672 0x35641e28d810052 0xa618d8b1906ea 0x1ab45668d3b125d)) (q (w 0x153c2878a330052 0xa60be83390336 0x66e4b0820b16c5 0x119c39a817f0f8e) (w 0x1eec3d7850f0052 0x37c2a7812d02fa 0xce4541812b0f7a 0x4ac3de80df025a))) (q (q (w 0x4b619c8a8281bf 0x4b42a7850f0335 0x66e4d1847482ff 0x1cd40bf87c70932) (w 0x1eec096802908ce 0x4b606d87b702fa 0x23142bf8c05084d 0x178c1da8705094e)) (q (w 0x174c38982bd0396 0x1bc43ab80eb185e 0xb4430987350d8e 0x1f44645890b1432) (w 0x1f1c24c87c50f6a 0x4b43d780db0f6e 0x16242f6848882ff 0x143c69184a70fa2)))) (q (q (q (w 0xf4c2d1417f82fe 0x323c6d980a10782 0x220c3738d030f8e 0x9145c886f10dee) (w 0x37c3d887bf0f86 0x1f1409687b5089a 0x15c40bf80db0f6e 0x2860bf87bb0312)) (q (w 0x2e4407f88f50de1 0x119462087350f86 0xd643e88b4511fa 0x14641838037158a) (w 0x4b43da80a10a2e 0x1eec06d87b70f8a 0x143c633852d02fe 0xedc1da8518806f))) (q (q (w 0x11940e687fd022e 0x1eec287859702f6 0x1d5c2ed803702fe 0x36c3db812d1432) (w 0x11d40bf87bb0352 0x28c452b8506806f 0x5ec23281d10ffa 0x28601b854d025a)) (q (w 0x7441a18b4d02c5 0x4b40bd80a108ca 0xbd2050c0370a9a 0x6d46d4851318d2) (w 0x1bec34684d909be 0x1dd42e986f91176 0x36c3db87b10f7e 0x1ebc3e187c501be)))))) (q (q (q (q (q (w 0x28406fc7bb0fa2 0x153429b812d0f6a 0x2e3c3db40a1806e 0x67c3e3417b81b6) (w 0x1d5c05082bf1a4a 0x1bec31187af02f6 0x1f1401b85370ba6 0x7ec27a40a18fa2)) (q (w 0x153405080de82ff 0x4b43da80370a6e 0x2f545c28afe8143 0x22d412489bf0ffa) (w 0x1cd45f087bb08ca 0x1d5c05087130276 0x1f0c3d787d102f6 0x188c327868d0a9a))) (q (q (w 0xdc29b85d30df6 0x36c3db812d0f6a 0xf641a740378f8a 0x40c4d240a18612) (w 0x36c4e387b681bf 0x4ae09587bc825b 0xde3e2868f006e 0x286a09dcb551885)) (q (w 0x36c3db875705ae 0x5ee3d780370916 0x5ec0758b7719d5 0x36c3db87571432) (w 0x17f4232873482f7 0x1e7c50681a10372 0x17343dc860519c6 0xdc25e84ad16c6)))) (q (q (q (w 0x1d5c3e2817b0f8e 0x181468185f28313 0x1ebc0c482c10baa 0x4aa0bdc17b0f8e) (w 0x2d8c1a287b9137e 0xdc0bd84bf095e 0x1f1c0cd87348257 0x36c3db848b0982)) (q (w 0x7dc2534189806e 0x1f140c48c1a8337 0x25d2095c17b0256 0x174c21381df0a6e) (w 0x188c47c88c50526 0x1ef438387050a1e 0x1edc16885cb0bc6 0xdc24587c501b6))) (q (q (w 0x5ee3e280090f5e 0x2f920c4c0090f89 0x40c16789a50d0a 0x67e3d780db0f6e) (w 0xf7c3d7848b02fd 0x23e45c887c482ff 0x1f5c3e1817f0d92 0x1d5c25a84c916c6)) (q (w 0xdc2458189033e 0x1f1c3da812b0f76 0x2bc215412b82f6 0x2f540148c1a82f7) (w 0x133c511812b08ce 0x4b2014c0db006e 0x36c3db875711d6 0xa627480290012))))) (q (w 0x119c3e389a30e69 0x153c1058b171606 0x172c00487bd0a1e 0xdc24580db0f6e) (w 0x98256 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,138552760934520),(4,968366289398472744),(5,14295834777),(7,16174981321),(8,123709488275657),(9,959348643239198748),(10,1032460128606800371649442119685),(13,1531270603892400133),(18,515044718533180521813973803150),(20,6198808636835242713128),(21,72846082621487660850421865),(22,66800826099900788803485832),(24,116561655931021),(25,117112150016204),(26,1040455223409639449),(28,8338811121961370976389),(31,15089756444153048276996),(32,10551960966121102983175),(38,123709353959577),(40,117111478222900),(48,5517045693220848859899575601864712),(49,900799098364567561),(55,968391031967522868),(60,14295834744),(67,905298849701363728),(69,1085495066699866164),(72,72544072554537786115506308),(73,127008761307271),(74,14362280039),(75,140754468577468),(79,8117414155484079988869),(80,99135754568062822179741766),(85,132505916113016),(86,12987070831176628543513),(87,14647097636781151133702),(95,10201530401),(102,8707908162163903733966),(104,62871743399174749788635270),(107,9335178533710866424028),(111,1878051627853062173),(113,14362288180),(114,118211795820596),(115,69823362185526424206770296),(119,7140101458947501073167453675315225),(122,9445746396616359346377),(131,20771337599837721755763337266649415684),(134,84122639949876),(136,86321663205428),(138,117107988783156),(140,86321931657268),(142,84122639835188),(143,12987016787981905403921),(144,117108257234996),(145,86321663098932),(146,846774598091571252),(147,117108525670452),(148,1387144423317872660),(149,13423149096),(151,11806479192864413949969),(152,959377233897791621),(154,1711436583582310429),(157,4612100385331260661785),(160,15385147554160794050585),(163,10330505473188882989061),(167,13909408028264029921305),(168,13577312602189103489072),(169,12986944724889437282336),(170,14362279988),(180,14362574876),(184,4464580493531446640672),(185,14832337051),(188,309521583996735418020537999385),(189,119998431797099967476572166),(190,8523409190180961452072),(192,106390084321065885277790281),(194,37782068079683264107937804),(195,72846340893921841952358536),(197,9335092916379678318617),(198,66800088230142238669291660),(199,66498963579883003948712076),(204,111225787599515054718165033),(205,1351732),(209,47834460495901),(213,9335137995815655211208),(219,15975443371116569468953),(223,15436791928),(225,1711436583985127484),(226,1153052360987828422),(236,69823509822540949578391616),(237,15089819494550180372486),(238,548888),(240,1387177408263987241),(242,1315075283132653572),(243,16980386011),(244,95119098552372),(245,123709488152729),(247,92919806599220),(248,11342749748),(250,828757449729155124),(251,11611185204),(252,8154424768003639320629),(254,774711505958502453),(256,2150190453584585897409895756611588),(261,1044962122311327951),(262,9445818456959310078097),(272,228702781145120),(273,16979255381),(274,117655798030431),(282,152464114477142015958780081212701322723377),(283,1751958533056086060),(284,1589817402068475933),(287,96725429056282854917668884),(289,4132561611055247695909),(292,123709488251033),(298,70126036245180515852959892),(299,126454307168284),(301,279807698175895012607363776544),(302,4464580457792821952520),(304,15237506027234533883918),(308,29319845655362830996938769),(312,7933059331129169125523),(313,15089945617330784911409),(322,1085491220019650705),(323,968384431340593297),(324,1466420),(325,12013690932),(327,126454038732824),(335,500916249433725888358710319855722331242540),(336,1139508573870653492),(337,1753152),(340,846777896961998900),(341,828760198978109492),(342,846774597487591476),(343,846777896022474804),(344,3925366737142386083887481578132847604015636511),(345,8486403079601895841820),(347,12416524340),(348,12416393268),(351,101716101103669),(357,1711436584052023325),(364,11363433064927097757716),(367,103915459944500),(368,139100905906228),(369,1139534415615606868),(371,139104396050663),(372,139102583947384),(381,8855139785649448198197),(385,116008275722372),(390,1319596477093814276),(391,1459212463857246212),(399,8053776436),(401,954875284611965060),(403,3579060206902842753046),(406,3468379739159299039239),(408,6653437518339196800118881595760708),(416,1153054011328954557),(418,11275001896),(419,1035941177416278150),(424,12101951365465422479368),(430,9334773143214553104408),(445,876630),(447,119688268305299409180672066),(448,15053020595190753755202),(452,13577884560991651110985),(456,1134992872366907445),(458,1008885487811174433),(459,12101532537847171063878),(460,1711436583582441549),(466,9298194951023394496617),(469,9298240003512342618217),(471,1080990362527146014),(472,126035128763687424691183637),(475,623994324093756107127457480757),(476,5111711973283449530799767854121013),(483,126458870571104),(485,126457260597391),(493,77380144830938617283477677),(499,7140240110045289796707033200984080),(506,123709689569481),(516,1153040266292764879),(520,111225344855152482161532945),(527,120407060545683),(540,1941709),(541,15436030016),(544,66525352976425),(547,84632186611108023470596116),(548,9298239987019668201577),(551,132506655138011),(552,60147638608557099930869782),(553,9445872495206701088975),(568,14631420108),(576,8322211925),(578,9445746394417134641312),(579,117657945710616),(580,139104060407996),(585,1139534415615705294),(586,1067421835190509588),(595,172),(597,9335065932723656401095),(618,534853873711934203296513933457),(621,1265580219130355732),(627,262472003637517751443241058334),(635,14430027955),(636,111225344837137533896089641),(637,981903480452645065),(638,563009333559468052),(640,1711436584253612092),(641,114861382656086962585641004),(649,12986944723789791436832),(650,127008023060646),(660,633896635039470614642577350709),(661,9224448524173740490930),(692,1139529467276009619),(693,92919001309236),(694,1711436585125814331),(698,1441220606745387037),(700,37480722203628425615786028),(704,9335137996365679403184),(714,1648378493358686254),(727,950370032562618505),(729,1139548160517644445),(736,1878069767647240212),(744,36573843402994766131306513),(747,140754468741339),(756,14020088505352482988085),(760,279803768724151304956923813910),(762,186922681524277),(774,1085494518152282312),(775,1751936540138848260),(776,1787965337157812228),(777,563000535318700052),(778,14352044320389790793794),(779,1823994134176776196),(780,3318039),(781,1842008532686258180),(783,229252201357332),(784,231453372358724),(785,3547445),(786,1153045214162165920),(787,178283314408939000453610389508),(789,3318025),(791,3318031),(793,3481873),(795,34155733401252737667211269),(797,3318037),(798,3350805),(800,25994340227052891329839108),(801,262470492037476332793191841836),(802,1139532216055480440),(804,3449113),(806,3514649),(807,3547417),(809,27807507699133690547486740),(810,3547421),(811,3547423),(812,127008694264009),(813,3219749),(814,3252517),(816,3350821),(817,76171218979794942963597436),(818,3449129),(819,3481897),(821,3547433),(823,1783483730447679532),(824,1819512527466643500),(825,1842030525603495980),(826,2515281262251981731506388558430236),(827,231455318745161),(828,1139542662556950734),(831,67797767502730360792979213779187810336),(832,1044962122311327879),(838,3547457),(839,117659019452456),(841,500954135271504588416002260820073466167328),(845,12138466566639385706544),(846,3481929),(847,3514697),(849,14942340130748496445506),(850,3318097),(851,14610298737421724516418),(852,3318109),(855,2271892346101135253292025345753104),(856,986407079945412756),(857,1535763211088166944),(858,14020088499304699371552),(859,2398346963153747869704),(861,65289410570969868984811666),(862,1071984270166655142),(865,138548733771828),(866,26297272793355832021737497),(870,10268745780),(871,963850593599782998),(876,67798335410198960808242130852264820780),(878,13540387581146570522690),(879,129757943062692),(880,309519165960660268824102510624),(881,33551602663459632861003820),(883,3481969),(884,8264848494286016135264),(887,657604719426961424),(889,10330559516384881221654),(890,15101255893),(895,119860593524856),(896,229256563753020),(897,18135842811238431282331656),(900,8892344072204908036229),(902,557138912105551945271312908445),(904,1085491220020134095),(906,8265109735503419719832),(908,127008023060633),(909,3136239255646682480669),(915,1139537709519003701),(916,1441220604597805088),(921,1085491218744549509),(923,99135754491495030840303621),(926,9445818464106941522125),(933,968384433152589977),(938,123314344747336099095494722),(940,9445872508951267557462),(943,207262304403488),(945,954848891298914397),(949,106389051208812818512216095),(950,11141324852),(957,9298118361792853803060),(958,80273342496798),(964,34154552751087973879250964),(965,11363487112520941248532),(969,1441187618040832017),(970,118210990121095),(971,68725986828317),(972,9445818447612588982445),(973,118211795820679),(974,4612194975767178092576),(976,102761830938006179968786438),(977,89464348038143194538647559),(978,118211594494105),(979,16980492513),(980,31434469571378418374811656),(981,9445818460806795600017),(982,29319661219451688064376857),(985,36573843402976072084668436),(996,9298113844446847803421),(997,1139543211977146573),(1000,1892404),(1001,8523368657784918917252),(1002,37782510914157413711216669),(1003,16980517071),(1004,16913186940),(1005,16175128774),(1006,117108525670534),(1008,66499000721093323551645828),(1010,1387190607235522613),(1022,127008090284164),(1023,1711498158917820469),(1025,131955757621360),(1027,1387177408666705956),(1029,16175128745),(1034,80273342496888),(1042,9445818456958035034265),(1049,111225344864155832655675433),(1057,16175128742),(1063,10330469431197724491796),(1073,132506990731460),(1076,1639371844329447468),(1081,626473226449950868908974514229),(1083,11363577191111498047513),(1086,1391678261393825812),(1087,563000535318700068),(1088,15975119076206586167301),(1089,3416445),(1090,65289927079803932852256913),(1092,138553901154425),(1093,3136239259495308722201),(1094,1531277205324800073),(1095,1153060609606951132),(1096,139104395952301),(1098,118761685901513),(1099,131956831363184),(1101,309519165997544756919495245870),(1104,896317491185360948),(1105,14497276117),(1107,279803768797938281253037219872),(1108,1878069770600489020),(1109,968384431072067719),(1110,3416405),(1114,123709487784083),(1116,68309917077839401898541080),(1117,3514721),(1118,127008022798471),(1119,34155733495845923638968337),(1120,65977207758881),(1121,1040450275608510665),(1123,7268562140733347536921),(1124,132506990731428),(1125,118761685852295),(1126,279800745413419528413704822792),(1127,14362288192),(1128,111225344855152482161532969),(1129,1153060609002799292),(1130,16980091037),(1131,968384434159108228),(1132,106390084249001693230407705),(1133,29319845686869884097708052),(1135,101715093651496),(1136,1450149),(1137,3416373),(1138,12349390900),(1139,1153060609002676381),(1140,4612122919274396745760),(1142,16174686353),(1143,977365239832690760),(1144,29319845709414272392757277),(1145,12684861492),(1147,3514709),(1149,1878069770600488980),(1151,118211795869897),(1153,15436791929),(1155,1126020867819806867),(1156,123709756727449),(1157,15385147560759206092853),(1158,563003283292266521),(1159,1035937873579024425),(1160,4612100396326712680473),(1161,4612100382582011887636),(1163,7969952819276588228756),(1165,176475643224084),(1166,7969898751338826858641),(1167,208922041360444),(1168,127558517137613),(1169,11806208974137992667153),(1170,563000535318757408),(1171,209460992057380),(1172,1697903792319922201),(1173,106389641527147772022104089),(1178,544758907139085310978716827701),(1179,83569393803297),(1180,15436021847),(1181,3449161),(1182,299484210213223333887750577621363996172296),(1183,257520848017045989606123896840),(1184,940911810001746959790855135324),(1185,1884247),(1186,117661972242516),(1187,127558516318277),(1188,262470492258846274375257702404),(1191,16980090932),(1192,2292169806059954773563903186337800),(1193,959382182504931349),(1194,14020543417298191360060),(1195,65289927264474607587106961),(1196,4612122918174146920480),(1197,127550664253477),(1198,101166076821556),(1200,1139538264241840329),(1201,1139538264241840292),(1202,4612122911576070422557),(1203,16980516916),(1204,96718234826097956214792221),(1205,623994323171112632275012427829),(1206,2056364),(1208,1139534965237276850),(1209,1531277205324603421),(1211,981902929958609095),(1212,3579091739246523285536),(1213,113949191544443596545007624),(1214,292766964684980256),(1215,292766964684947476),(1216,12987016787981905764384),(1217,633898146676441616215547707565),(1218,4612122919274463854624),(1219,9445818464106941382829),(1221,8782540869556344792471200375939080),(1222,279803768724151291762180300820),(1223,702645110458195989),(1224,990909029500035219),(1227,1531305793096949828),(1228,103366442385460),(1229,279803768023161519357078741012),(1231,1387155418031357977),(1232,117658214146076),(1234,229254349103124),(1236,119860593524766),(1238,1085491219684073617),(1239,279803768797938268057018507284),(1240,828760199582089268),(1241,257515709381291294091886379016),(1242,71333560125763489279221905),(1245,8052809881137044388154088483864581),(1247,1040455223410811033),(1248,85768416796697),(1253,176480005619772),(1254,2150158270771006118226982751887364),(1255,17614096554156082378927485722017472516),(1256,154487558414356),(1258,2629913),(1259,29318849418574715706064916),(1260,1044959372659425413),(1261,126458199482470),(1262,126457259958344),(1263,126458065264724),(1264,62870636653085369849487502),(1265,2213847997219260776468),(1269,1010191112170186327141122588703),(1270,10330361346456203501573),(1272,137454121820307),(1275,138546787024920),(1276,123159664599136),(1277,563000536660877341),(1278,954848892909838389),(1279,37782510954696408232853535),(1280,1134975282261442644),(1281,186926976696405),(1284,11806208974137992675345),(1286,544992733879042080),(1287,14430027923),(1289,8302025743848468701344),(1292,68725181423645),(1294,562996686692261913),(1295,279796513545776008663348224020),(1296,89464347903039054343880729),(1298,17281931519695260432695030251784413201),(1300,129755526881444),(1301,99136086640974748803276808),(1302,132506654916774),(1303,127558852591782),(1304,120411020517574),(1305,118761685827731),(1306,959376132037197876),(1307,109413756452999),(1308,68312426258419626032734356),(1310,1013431426018943109),(1311,703177750965524787600768081940),(1312,446499651663900788226638423720145010892808),(1313,972878685320454277),(1314,69823362190011879207272501),(1316,8302003208254991310984),(1317,1044962122310688903),(1319,1022420481855488052),(1320,99139185693982980500168729),(1322,3925099952609621026552091478920976908415139868),(1325,138552827412601),(1326,9445818463006959935664),(1328,1878047778220187677),(1329,12986944727639021322271),(1330,140754468872423),(1331,111225344864159682556985361),(1332,812186592599899355134134648836),(1333,562996687027806233),(1334,544992733878943776),(1335,9298194926832661831741),(1336,1080973869852729385),(1337,138004548583588),(1338,13825794191),(1340,123709488177287),(1341,11806425149670160670752),(1342,1697903792789823493),(1344,126458199482454),(1345,14698602694),(1346,1531277205727518788),(1347,12986944727088862855199),(1348,10330559504839942021139),(1350,972895731106570441),(1353,186931808477204),(1354,12987016787981905797152),(1355,983009019136208714960300400665),(1356,10330505466592283009046),(1357,12987070831176964505632),(1359,990910679573217301),(1361,1531292599292960835),(1362,2398346963153747886100),(1364,14430150857),(1365,47152571545464064763412500),(1366,462804790350056340991316879557594156417028),(1367,1711436584052072507),(1368,10330559509787811454981),(1370,8892375605650248040624),(1372,141295566585920),(1373,1085494518957662409),(1374,990910129817288852),(1375,96723511441684233783353376),(1376,117661166936136),(1377,207993875794555024665588318212),(1378,108312969494662),(1379,544758907139044796178082349176),(1380,1441220604597854240),(1381,127008023158985),(1384,1040449724912705683),(1385,1085495069048881318),(1386,21542936680),(1387,123709488275666),(1388,139104395993295),(1390,139104395952316),(1391,1135026966690889852),(1392,123709890871453),(1393,14905446628855839596585),(1394,139104395567156),(1396,563000535318749216),(1397,132506655056073),(1398,972895731106521223),(1400,229256563695693),(1401,14430150854),(1402,1441214007527866385),(1403,1139532215585316984),(1404,257515709381282286892631638024),(1405,140754468790479),(1409,139103053660317),(1410,12987070831177568526368),(1411,16040190086),(1412,14430126151),(1413,292766414929133588),(1414,8052809881137044388154088483897365),(1415,9335133491666540495063),(1416,1315079681783144452),(1417,633901470742758149637361229977),(1418,70125667467949770584162437),(1419,127008090284233),(1422,1044958823038181577),(1423,118211661054084),(1424,139104395894989),(1425,1013428677709635731),(1426,9445818456958303469725),(1427,563003286044024861),(1428,15503769769),(1429,12986944721041146249247),(1430,1711436585125814325),(1431,4706076167563755991101146058129461),(1432,127554355568709),(1433,1153054009516957872),(1434,4464621025928227135520),(1435,1153060609606516909),(1436,1878069769794920477),(1437,37782510954692559136620573),(1439,972895730301075622),(1440,111225344855152483302244369),(1442,14497276051),(1443,569512871704852527901645709457),(1444,20771337609743357579739415999789916185),(1445,1080990367828877417),(1447,1139534415213011077),(1449,959367887646138420),(1450,1950127362490474521),(1452,101166680875060),(1453,828760198508224564),(1456,8855121764102300934165),(1458,1085491219952541841),(1459,12617850932),(1461,990910679573217413),(1462,828752501926993972),(1463,9445818456959310553289),(1464,79171347292193),(1465,8117540287063193264261),(1466,544997683828957251),(1467,10268868660),(1470,1044962122311262409),(1471,140754267545831),(1472,12986944720490987782175),(1473,14430150809),(1474,1013422626637553797),(1475,4464440867097980248089),(1476,1044959371853865012),(1477,1878069770600489028),(1478,7969930299079226622085),(1479,1387155418836803613),(1480,206716307120201),(1482,122113314206249757130006560),(1483,623988277066311086771828523061),(1484,9335047910074916995096),(1486,66498779337617298539855896),(1487,12349243444),(1489,1013428677710028948),(1490,995415378712182941),(1492,228702781145136),(1493,1139543212446990500),(1494,702597278212522009),(1495,169334790389813),(1496,1387144422915022868),(1498,1139528917520195737),(1500,121510330744989),(1502,3394583751268568899604),(1503,954875284611965093),(1504,9445818456959041609873),(1505,8302007723402242293917),(1506,127558852731087),(1508,111229919670200760267186217),(1511,1022438075987951764),(1514,14698610903),(1515,2695489),(1516,111225344864159681416273961),(1518,1153054011731804368),(1519,72845344589573134576918664),(1520,1441214009675620369),(1522,1441205211435073565),(1523,76473413523137769741950997),(1525,72846340934460285912645768),(1526,12349390995),(1529,4464580475937112711193),(1530,140753663484115),(1533,10330568530181138620424),(1536,1878069769794723860),(1537,1265580220472336404),(1539,12987070831176427577376),(1540,16980517084),(1542,139104060448981),(1543,972895726811005060),(1545,972895729361166471),(1549,126455112474664),(1551,1441187618443485213),(1553,4464580457792821968916),(1556,15973802153),(1558,1531292599292960788),(1559,12986944727637813633041),(1561,70126220951341722898841734),(1563,977398225181523992),(1564,14647043593583743614985),(1566,12987016787981436035104),(1567,707149264137011320),(1569,237502900961340),(1570,111225344864159682557190192),(1571,262470492295739760873408970758),(1573,9445872508951737270448),(1577,2398315440155648008200),(1578,4464440851152645595156),(1580,7933005263191407755409),(1582,132504910110884),(1585,139103322153117),(1591,279808000370424893023302664236),(1592,1013430875927552145),(1594,8486204919017993052181),(1596,111229993457177054635630609),(1597,7933059319581075726472),(1598,16980517095),(1600,9445746392767397101725),(1601,16980385949),(1602,139096274739228),(1603,118761685713062),(1604,70125630574459423940616337),(1605,4612122914324849532953),(1606,1441205211434975257),(1609,1035941177416278183),(1610,34155733486838724383997969),(1611,16980386005),(1618,122105418783588687511167017),(1619,33853944816841031409844268),(1620,2150098845719447346883892655210500),(1621,1000352269719158943043914375200),(1623,99135754491495030840434713),(1624,8302025743848065704081),(1625,99135754514013029111234565),(1626,1441214007528095785),(1628,702645112807268373),(1630,623994323909180582197724250245),(1631,1548465),(1632,65977208004695),(1634,11342110772),(1635,206716306792489),(1636,11806479210458210803737),(1637,1013431426018943096),(1638,1013429776952729720),(1648,36572699560744258009030681),(1654,93098061301628608352256004),(1656,896317492863058052),(1658,712768),(1661,128452537793668148296753200),(1665,2072813),(1666,16980517101),(1668,905307647540011128),(1673,16980517052),(1675,89464347903048400192700433),(1677,1441187618107940889),(1678,89464347903039054343880711),(1679,16979828829),(1681,17181941980),(1682,16980386012),(1683,3579082725450198679584),(1684,4464580493529634537497),(1685,5645361291824506896504),(1687,36574175444402937182822425),(1688,14647012049144898576388),(1689,9224362942036186472595),(1690,8855473069064907989020),(1691,139104395894941),(1692,1950111969327841305),(1697,84628017435291377369079833),(1698,7637744768020833730696),(1699,9335025397028341039305),(1700,1002763471934451529142858489922),(1702,12986944719391476154397),(1704,4464621008333759127584),(1706,10330415394599735599109),(1712,42540184510209608690311620194592063520),(1715,15089733919008555704326),(1718,8855473066865884733464),(1719,1035937873579024448),(1721,1387144422915022873),(1722,1044962122311213191),(1723,8486403077402872586264),(1724,1080990362527146048),(1728,1085487370991116421),(1729,99135754459968181027012613),(1730,36572699560733811843211284),(1732,235299850813472),(1736,954848891298807869),(1737,16175128711),(1741,1441220604597805104),(1742,500914421643819640010504582637496452988972),(1744,1387177409069359124),(1746,9445804946160092782790),(1747,139104396042404),(1748,4464580493529634537503),(1749,4612231011161266716701),(1751,1035942826683719814),(1752,12986944727638283509791),(1753,1711436585461522509),(1754,9798992004),(1755,1013427027301343385),(1757,11806425149670160539665),(1758,36573843348944971653914646),(1759,8302025743299115630788),(1763,37783101264017566357487648),(1765,11806479219254303825961),(1767,623994323909315723726549590212),(1768,131406136795343),(1769,933471777132081942896702726169),(1770,995412629462950021),(1776,122406174444903459155132420),(1779,14161477671),(1780,1441187617638178833),(1781,53171269989667405922270528087878082592),(1790,381133865048022566926482073413704879431705),(1794,8892371094902989766861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611247 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa201bc9970559 0x1ebc3e2868f0012 0x1ee40be8c1a8013 0x4ac00487bb068a) (w 0x166c0e240098f8a 0x23542fc402992ee 0x3d206dc4c10c0a 0x3d6231860503ce)) (q (w 0x3472095c4ad0925 0x1c9c49c412d8a96 0x20a447788ca82fb 0xe1c206417f889a) (w 0x1c3422c4189871a 0x28644f0872e833f 0xc940298355079e 0x7b445e822d160e))) (q (q (w 0x8242a88c291652 0x372c13180091172 0x1a3434f870b1b36 0x1bec37c81a10362) (w 0x17343a185d3141a 0xb4428785210e62 0x1bd43a241a98fa2 0x1f4416882f1126e)) (q (w 0x6a43a08ad50e72 0x6a62438739094e 0x220e2c4631961 0x81616081fb96ce) (w 0x22e20d4c1a9051d 0x35b42a2850f0b9a 0x16840d485470a72 0x2aec2a5873e8353)))) (q (q (q (w 0x143c40587430012 0x6a43a6828f0b9a 0x8ee2458940844f 0x1ea2122c7d1051d) (w 0x7fc104800900ca 0x2ad214cc1b11086 0x23b4203829d8a9a 0x36a43a282990e16)) (q (w 0x17343a18aeb0e7e 0x89c147824505a2 0x1ce439881a90e9a 0xd3c00b803e8353) (w 0x1f243b9401786ae 0x2cc4596403f8ec6 0x188c47b8707085a 0xb4407f82950cfa))) (q (q (w 0x7c60f88008844f 0x52c2918cfb0c95 0x14f4033899b143e 0x1a2122c1c704ee) (w 0x1042001c13d0006 0x18243ac429987c6 0xa9e6c08370854b 0xaaa119c2330011)) (q (w 0x256215ec10d0516 0x1c400442c587c2 0x8be117800880e3 0xb4e29d854510b9) (w 0xae414488f30551 0x6d449b87530232 0x172c3a742a98382 0x29243b242db8e8e))))) (q (q (q (q (w 0xbae15c8767198a 0x1e146628a490f05 0x7a45b682eb034e 0x129c04182b90342) (w 0x57a175c2db0552 0xae40d0811d00fa 0x1bbc0d8877c85f3 0xbf40868b7685fb)) (q (w 0xb6c175856b05f2 0x1e0c2e6878e85d7 0x1db4107804f03d6 0xb6c15481a70f0a) (w 0x7ac0b442f985d6 0x13c0af81190ece 0xbe43b6820f008e 0xaa416d82b905d6))) (q (q (w 0x172c3c7404f8342 0x13e02781ad0f0e 0x1caa0b4c9f910a5 0x1cc216dc7210b9a) (w 0x1cba175c1b9034e 0x1d12175c2eb175a 0xbe649b8785035a 0xbf60e081b50ea5)) (q (w 0xe5217fc7d1009d 0x6b43a7430196e2 0x6e43a743058f1e 0x1f4442543098ee2) (w 0xcd62e587868623 0x17da19bc4410ff5 0x181c282433d94e6 0xd2628088e8868b)))) (q (q (q (w 0x62a1abc55f0011 0x119c44a418b827e 0xd7e1c18e0486b3 0x22821b0c4630909) (w 0x159c37143638572 0xd9e2b28ca686cb 0x255a1b4c53d09f1 0x1814532436b88ce)) (q (w 0xdbe168861e86db 0x135200ac1010029 0xf9445f41018396 0xdce0e389d686e3) (w 0x6a1bac54912a1 0x11a4597401b81fa 0xde613a8a2481fb 0x2213ec27d0011))) (q (q (w 0x7a4004427f84fe 0xe162ad800883d3 0x221c5c5510011 0x1554004438f8aba) (w 0xe562ab80088727 0x22041c0830011 0x1f400440898112 0x1b6036800880fb)) (q (w 0x2203ac0750011 0xaec00441ef83de 0xade15b80088577 0x22104c2090011) (w 0x7cc00441ed83da 0x206040800883e7 0x22103c2070011 0x8a4004422b8456)))))) (q (q (q (q (q (w 0x8c611880088453 0x83a004c22d0011 0x8440fe420f8422 0x8b6108828283fb) (w 0x23a141c2110ac1 0x84415f408f8422 0xafe2478a628423 0x249c2f043a98d4e)) (q (w 0x254c14d43b385a2 0x77c4aa43b58e02 0xa5a1dac883076a 0x210c1d243c18032) (w 0x1f45f68db48787 0xf0c22443c98576 0x1f6428a88888787 0x22411743c38786))) (q (q (w 0x196c67643dd8576 0x22b400d8cb287d7 0xfb637c869f0de2 0xf0a207c2071b69) (w 0xbdc2e982170412 0x193434286f10296 0x2ec442f867d11c6 0x3dc16781b90b96)) (q (w 0x116c1ad84548373 0x1dc465c8a3e842f 0xf0e13f84a686b7 0x1bfa1bac27706e9) (w 0x104e19284119506 0x24ec353834f0776 0x234402d86e5015e 0x15ec43683df06ea)))) (q (q (q (w 0x2940fe833d0ae2 0x27c0ca80310146 0x7741bc872b0396 0x22b45428865027e) (w 0x125c2458a610ee2 0x2f22018c0eb1072 0x214c436848907be 0x20a447784fa813f)) (q (w 0x2961c68383089a 0x2cfa057c4990bd1 0x30fc19d81fd840e 0xaec044846702ca) (w 0xdd61ea876a867b 0xde60f9831b1979 0xdde044835706ed 0x348a210c60311cd))) (q (q (w 0xc7428f44279526 0x10546df44318afa 0x12dc18e8ac10867 0xd7c481443588d2) (w 0x12dc18e8433070e 0x10cc21a85451006 0x21c221ac4b7063a 0x77c0f881d90766)) (q (w 0x146c2a485710b0e 0xd7c287886d0a2e 0xc7429b83870706 0x76623484351052) (w 0x1fdc168887d0535 0x35c43880eb0e9e 0x7c406685bd179e 0x21b4218857d03be))))) (q (q (q (q (w 0x76442e82d30a86 0x14dc21a88471052 0xc7421983870706 0x35e234846b096e) (w 0x76639580631455 0x12dc18e8433037d 0x7660ec88288767 0x1cac0ec8bd71b75)) (q (w 0xe2c21c80cc83b3 0xecc1c3850f0706 0xed46f38a208863 0x1a1434388e30cca) (w 0x62c43882d114f6 0x9dc3a7850f0422 0x211c06b84310fa2 0x11ac25b831d0866))) (q (q (w 0xd7c43684691052 0x35206bc3870766 0x1fda022c0d9008a 0x2fe23580bf01ae) (w 0x59a06ac10b1b69 0x304c06a40d78106 0x129a06ac16702c6 0x62e4b1816383da)) (q (w 0x2dca108c0ed052d 0x12cc3f042979baa 0xc7647f82971462 0x36d4568820f17d9) (w 0x59403f808900e6 0x11141db86de80ff 0x3c6078810686bf 0x2762004c2630011)))) (q (q (q (w 0x41e1c5850f03e6 0xe1e40f800f10a1 0x214c20a88c3078d 0x7f646b81fc8767) (w 0x61e1898559030d 0x8c21e4c2090791 0x9fc119443191c2 0x10d60f8895c8867)) (q (w 0x8ba21bc08302bd 0x81c03a822f8862 0x8ae65f822a80eb 0x207a21cc2d10d89) (w 0x14fc1c3443d801e 0x25a1c3c84b0a72 0x29944254097929e 0x10ea21fc8550b96))) (q (q (w 0x1c52220c5d516fe 0x2a0a221c34715e6 0x106e20d87a5068e 0x36d2225c00f0749) (w 0x1c403e8159168a 0x16bc5c68db482b3 0x302220ec41d1156 0x2efa234c7d70256)) (q (w 0xf0c28b8bab0b02 0xe142bd888f0b7a 0xd8e1b18b768787 0x2bec23ac12b1a45) (w 0x114c204841c8907 0x118c3d3812b079a 0x198a1e6c0f50956 0x119448483450e22))))))) (q (q (q (q (q (q (w 0x15fc13f85ba868b 0x10762538409870a 0x2c4a06fc0df0ee5 0x1e546da445387de) (w 0x106c26944858e66 0xcec46b8beb062a 0x118c1ab83770112 0xcee0e688b50802)) (q (w 0x3692249c8b50909 0x12bc56f89770b36 0x10d2256cb6f097e 0x153439e44b7856e) (w 0x165c4c3896c897b 0x9e013808c8987 0x16da046c3ef0f31 0x2322262c3fb0b0a))) (q (q (w 0x15641ed44c98afe 0x17dc46a875a87b7 0x2e52265c48b0936 0x2a1c5c084cd8d46) (w 0x1462267c1b50a26 0x36d2268c58903da 0x8ca038c07100fa 0x33a03ec24b04a2)) (q (w 0x8c41278d4514ea 0x8c6041827d0466 0x1be434688bb099d 0x1e1c41885d30df6) (w 0x212c3f7885b1042 0x4fc0ee8b4b0b96 0x92e481844d06f6 0x2e7a128c1e91331)))) (q (q (q (w 0x474207410d821a 0x237c0868b9f0eda 0x8a2125c24b081f 0x2e52036c20700da) (w 0x3bc3c342298c2e 0x202441088310e8e 0x1be432788bb0b96 0x133e5a585d30df6)) (q (w 0x1ce43bc81af1b79 0xc941cb44d38fd2 0xdec26783c689ab 0x20b2125c24b089a) (w 0x133e400881d01de 0x240a1c4c3891045 0x81c472424b8496 0xb8412844d7856e))) (q (q (w 0x1d7a128c4a7056e 0x3bc3c842e185a2 0x138640b882b13ee 0x5a139c2730701) (w 0x17ca271c0f3084a 0x129c2c18a0d0582 0x344a272c6030baa 0xe1411844f991aa)) (q (w 0x190c3c9872d0396 0x1e441618a871702 0x4fc0ee8773141a 0x1bec3118b8f0d1a) (w 0x174c37c88bb0a26 0x8c615d84a7047a 0x20aa170c2e10ba5 0xdec27282e10462))))) (q (q (q (q (w 0x8143af42318b9a 0x92c2e9823109cb 0x224425a89a88463 0x1f5c25382fd0842) (w 0x197436a42fd836a 0x242c3c841e583ca 0xaa425ac5d30de2 0x92c11881b505fa)) (q (w 0x13d41e7841c8463 0x122c46a82b30472 0x180c4b38c091a26 0x1c141a686208473) (w 0x172c2f189591042 0x8e41d2849905a2 0x10dc3924239881e 0x126430985cb01d6))) (q (q (w 0x6840e482fd074a 0x8c415d840f0472 0x35840b842318496 0x15ec689848b0582) (w 0x8e630183851812 0x10843a980ef0e5d 0x1be445d86fb0c9e 0xaa421087608553)) (q (w 0x17d43eb8bd508e2 0xdec2e986f1115a 0x133c3c142a98b9a 0x17341bd82a90e86) (w 0x1be445d86fb0c9e 0x71c11c42a98ba6 0x2e3c15442398e86 0x1bec31184770496)))) (q (q (q (w 0x11c2154c2310ba6 0x180c3eb8bd5012e 0x92c1548239012f 0x8e611885cd08ee) (w 0x8c417c82e11111 0x13942e942398472 0xc1c5c542a985fe 0x8e611c82a88567)) (q (w 0x1f5c23883a70681 0x14dc3018c091a26 0xbf6645828e8553 0x2072154cbd50551) (w 0x1204154883f0a7e 0x2492154c2fd074a 0x126417f81fb0582 0x11dc1548097074a))) (q (q (w 0x92c11882391206 0xf446d8409793be 0x13f44ad84288463 0x1bc445680ff1252) (w 0x25c21d42398932 0x2154301843e812f 0x25e04b83c68497 0x2832154c465161d)) (q (w 0x59c0d081cd0722 0x22d403884650576 0x276c5a582a900e3 0xaa604b85cb0fde) (w 0x142a0b3c2bb02cd 0x19e43d384c1078a 0x162455f43418c0a 0x18142ea84a705d6)))))) (q (q (q (q (q (w 0x1d440dc877285d7 0x217c64182ea8373 0x1bec34680970b96 0xbae5a582a90ba6) (w 0x1d1a1a6cc830ed1 0x1bc417585cb0282 0x10ec5a582a90ba6 0x119458786c28283)) (q (w 0x181463a84268553 0x22b42e5885f1906 0x2d2c15485d30de2 0xaa60a080971206) (w 0x48a175c141081d 0x95c091c4b709ae 0xbac102828f143a 0x5064ef82a90282))) (q (q (w 0x1cba102c7cb08e1 0x160c39880db183e 0x1e1a06dc4a70ea2 0x217c6418769183e) (w 0x174c37d868d0b96 0xbae56c812a8553 0xf0a154c2a9012d 0x50430383a505d6)) (q (w 0x1f62154c2a9012e 0x4ac2fc42a5854a 0x129c30387d70b06 0x73431284708257) (w 0x181c232890908a6 0x171c51b8346874b 0xaec12481eb08a6 0x794281424988ca)))) (q (q (q (w 0x29f407f829b03cb 0x220c37d862305a2 0x9240d485d30de2 0x181c2d084a7047a) (w 0x25c15485db0282 0xae01584a68493 0x240c0a080970492 0x5044b388888493)) (q (w 0x4446da429b8492 0xb0453782af03ea 0x129c0f485cb141a 0x92426b82b705fe) (w 0x25c015829b0bb6 0xb445f9402b8282 0x10ec01589de812f 0x1bec32780ee8057))) (q (q (w 0x3672077c6f91176 0x506247849d0bba 0x42c08b81fd1b69 0x95c23382bb00fe) (w 0x1bec311802b171e 0x36d20fac43b0ba6 0xc4c18d89771466 0x1f423381ed0a3e)) (q (w 0xaec03a84a717aa 0x119c04481f50a6e 0x2ae422040758056 0x2f5423841f58ff2) (w 0x2caa0fec46706b2 0x30f4266824987aa 0x22b42fa86fb0d1a 0x1be445d8a870de2))))) (q (q (q (q (w 0x189c3c9867084af 0x8fc09b801b0c2e 0x21dc3798a8904ba 0x1a3412b874d16c2) (w 0x17d437d86230c9e 0xcd42e986f1115a 0x299a14dc37b05f2 0xd2c14d42a984f6)) (q (w 0x6c698429b889a 0x92461e825d0d4e 0x134c3bc81af150e 0x22b42fa86f91176) (w 0x1ce407f85d30de2 0xac14d87f50627 0xf1c03a844d06f6 0x1f5c5cc88d28537))) (q (q (w 0xd1e3a888d50c06 0x34c431387930cdd 0x30221acca89026e 0x1e4421583c38916) (w 0x97411f801b06b2 0xd1c07f88770de6 0x193c346844d06f6 0x17d417086fb0c46)) (q (w 0xf162e986f1115a 0x21dc210c01b06b1 0x2aac3a9825d047e 0xbe41e2898f0e5e) (w 0x193c346844d06f6 0x1bec3118b8f0bea 0xf162e986f1115a 0xf12186c30d19d9)))) (q (q (q (w 0x16840fa43c58696 0x174c1e287390472 0xac14d83c706ae 0x8c18641f580ea) (w 0x8e215842d092e 0x1bcc0a5801906b1 0x8c35c868d0c9e 0x20244cf82950482)) (q (w 0x21dc07f81c70a72 0x4dc3d04019912e 0x23dc379814b1512 0x71c00c867d0c9a) (w 0x666b683af01fe 0x8fc43b85f50841 0x13e43b4402381fe 0x8fe5c7823990be))) (q (q (w 0x25cc11c42418b96 0x90433e88f70b96 0xdec00c828f1916 0x7d41e3843b089a) (w 0x6603a802b0696 0xde203ac6050799 0x1d40384117822e 0x36d408b8d3480e3)) (q (w 0x1d41d587951432 0x1d629b88b50112 0xddc19984ab0675 0x10043038b6f0a1a) (w 0x64231807100ea 0x263c21540718056 0x1d607a84c10916 0xe3c04087e506f1)))))))) (q (q (q (q (q (q (q (w 0x1d444658b451b6a 0x3d40a7888881eb 0x1d437d862308c6 0x1d62e986f1115a) (w 0x28646078a3d0e5d 0x1d444658b45163a 0x12b40dc40f588c6 0xd5c2e980f5029e)) (q (w 0x1d43038b6f05d6 0x147c168849480eb 0x19e418d81f30756 0x232c5a28b1d1b6a) (w 0x35b407f853708c6 0x100420e40f58056 0x1d407a81178c0e 0x10ec015801900e2))) (q (q (w 0x6d412b401993be 0xb4468987d880e3 0x2240b340758582 0x240a07ac46f039a) (w 0x280c15740198032 0x1d7c25382c103d2 0xadc37888ad0932 0x94442f85d305fe)) (q (w 0x59e00c85cb1096 0x10ea0f4c1e90865 0xd8c0f5416782ce 0x7ec65f823283e7) (w 0x7bc04082b7071e 0x118c26b8b451b6a 0xc1c2e2803683df 0xaa01bc51f0a32)))) (q (q (q (w 0x59e00c816703de 0x12fc257802908e1 0xa63038b6f08c6 0x103a0b3c1671205) (w 0x29bc09d41f58032 0x34d424d82510756 0x212c0fa8d6d0246 0x642d085391af2)) (q (w 0x103c147413b82ce 0x6409141678032 0x8e63468be483eb 0x1da453784991886) (w 0x7d444485cb1096 0x6409d889712ce 0x1abc062814883eb 0x2a6c26f81970736))) (q (q (w 0x5bc47d86c7160a 0x310c32786550306 0x270416080eb030a 0x7ec21a87790eb6) (w 0x1fe424c82b70246 0x7d43f187f10fda 0x4ec0b3889712ce 0x31600c802b0696)) (q (w 0x314015801903dd 0x145a00cc9df1206 0xa44215402b871e 0x48e4468578818b) (w 0x82415d83c9045d 0x4ee1c5850f0d02 0x2e443a680710e61 0x4ec39f874d02cf))))) (q (q (q (q (w 0x5be00c844d06f6 0x640b7813b0e89 0x5bc09d873882df 0x77c004416f8032) (w 0x4f40348211188a 0x14c1bd80710552 0x6c37b86e7007a 0x1bec31186f1115a)) (q (w 0x240c5896a8013 0x11c41f586290c7e 0x188c4568bd50036 0x97461186fb0de2) (w 0x3fc09f844d0ba6 0xe2c297858f178a 0x71c00c850f0412 0x1a626884a68013))) (q (q (w 0x62e1c5813d8a1e 0x62c64584490011 0x5e442a40098032 0x62c004881f10a2) (w 0x2609f84770032 0x1fb45c880ef0ef1 0x243f187e70fea 0x26226837b02de)) (q (w 0x1cfc3a6874902cd 0x30cc525822f0576 0x5a4104850f0716 0x2e44077878282cf) (w 0x29144008841108a 0x27e409f8c8b0902 0x6400488cf02ce 0x3be30284828013)))) (q (q (q (w 0x62c09d81a90ea1 0x97402c822882cf 0x151407f81ad1512 0x2e4437d864f0d1a) (w 0x53c1f688170f22 0x89a0b7cb910a8a 0xc940b7886f02c6 0x5be104838b145e)) (q (w 0x1c1c21689471659 0xa5433e862311ee 0x3fc0b7882b05a2 0x143c1c5818b02ce) (w 0x59e2e6837b0032 0x5be23282bb190d 0x59c0bcc0350e71 0x64104800902de))) (q (q (w 0x79c0a787d882cf 0x24411782bb0e86 0x167400680071496 0xe2c517852f1866) (w 0x2e4400c82090a1e 0xa8c2e6881d108a 0x1452004c00902ce 0x3600c80090412)) (q (w 0x22415d843107b9 0x121a048c209072a 0x640048091001a 0x322c03487d8829f) (w 0xe5428785cd107a 0x53c00680190012 0x22006c00d119e 0x11d2034c0190122)))))) (q (q (q (q (q (w 0x15c4015414f8c0a 0x1c1c2168b2d060e 0xa5433e862311ee 0x2df40a787d905a2) (w 0x641ca86590a1e 0x1964034874301fe 0x342e680190012 0x2400686590546)) (q (w 0x6ac60440098032 0xae1048842801b 0x1af2004c0090032 0x165c1c982090576) (w 0x82c1fd847080d3 0x181c5bf85bd0986 0x1f4400c4167889e 0x620f3c0090357))) (q (q (w 0x79c41d81ef8316 0x8462a28da883eb 0x1e0410885151035 0x79c41b80190412) (w 0x1fa441781f505a2 0xac0f3894503ce 0x12411741f58032 0x143c1c58a2f1866)) (q (w 0x2440b780498412 0x6410481f50576 0x5be2a280968123 0x196401a881b0f02) (w 0x1d0400c883703ea 0x79c0f7883b0122 0x251201ac1e7128a 0x7d401a839302ce)))) (q (q (q (w 0x660d581e70032 0xd65368ca51419 0x2a1c2898b810d46 0x1c40da88270123) (w 0x174c37c88bb066e 0x4b6101812c80e3 0x6d42a382570ba5 0xdec00c88970357)) (q (w 0xbd20f3c3350446 0x79c1e341ef85f2 0x21bc2a082e083cf 0x7d60da81ab10b6) (w 0xdec0fa85470969 0xdec0fa878d089a 0x79c00c8903089a 0x10aa0f3c43b078e))) (q (q (w 0xb3c1a641f581e6 0x1fbc6e58cb510be 0x174c37d868d10b6 0x172c42d81e70a8e) (w 0x15c429441e78032 0x1e9c2c785a5196a 0x87a101c60504ee 0x5ec321805b04ce)) (q (w 0x17d411884d90d4e 0x86412f836482f7 0x2a0a0a8c83302a2 0x1ba408581750686) (w 0x129c05181950322 0x13b406281508217 0x23442b884890916 0x19ac0f3852107be))))) (q (q (q (q (w 0x22ec37888ad0df6 0x174c37b86e70df2 0xb0400c82770a8e 0x5463c282c3059a) (w 0x13b411884d90245 0x15c41ef85f50996 0x16a4253823d0247 0x6463f683df0baa)) (q (w 0x165426c888d0db9 0x132c2d184ed0462 0x17d42908d030246 0x9bc3f683df0baa) (w 0x22b40f3819104ce 0x1b9c37c88bb0de2 0x642a385d30dee 0x48e3f3844d06f6))) (q (q (w 0xcfc0758a0f0319 0x28c2458b030856 0xbd40d083010216 0x1d9c65a82c1094e) (w 0x1bc4456868d0356 0x2e3c13b844d06f6 0x151c2e986fb0c46 0x1dfa085c1e70032)) (q (w 0x1a340858cb502a2 0x642a385d30df6 0x1de2085c1e70e32 0x79c38c810b0246) (w 0x1fe40d587908217 0xdec00c810b10aa 0xa440bd410b889a 0x6642f18c2d0592)))) (q (q (q (w 0x19ac6d9818107be 0x1bc444188ad0df6 0x1bdc37386f91176 0x1fb424c85470ba6) (w 0x1c646e587e70ef2 0x151c2e986fb0d1a 0x11340f3837b0216 0x6ac189410b8032)) (q (w 0xdec08580190a8e 0x32343984123889a 0x9dc2e986fb0d1a 0x48c00c810b0a8e) (w 0x7ba091c1230ef2 0x1a343f6815184ee 0x642a385d30df6 0x1c2085c10b0246))) (q (q (w 0x6438c87f514e2 0x42c428886103ce 0xd2038c10b0f1a 0x4cc09b805d0c2e) (w 0xd60d78c2304ba 0x17623884f712e1 0x14dc5e2850f12c2 0x209c3fa8339006a)) (q (w 0x218440881af18aa 0x1c45b0874d0f1a 0x21440f3801910de 0x25ac3fa40358216) (w 0x214401a85db00e2 0xe444b440358216 0x1fe42388b850ee6 0x1c623289bf17aa))))))) (q (q (q (q (q (q (w 0xce434386771055 0x372a038c1eb00e2 0x151c2e986fb0d1a 0x48e00c80710217) (w 0x11c450c8b850eb5 0x119409189bf17aa 0x1d4a038c01900e2 0x2f542388b851432)) (q (w 0x1c43c88465137e 0x79c07784650ffa 0x3bc0f34071806a 0x9dc68d4123806a) (w 0x151c2e986fb0d1a 0x6409187510ff2 0x42c00c417b80e2 0x79a0bdc17b0303))) (q (q (w 0x5ec038803502f2 0x5ec091879082f7 0x48c0c081788247 0x1c6038803503ce) (w 0x2f542388b8505f5 0x11943fe886f137e 0x6432c8a708247 0x1c4077812282f3)) (q (w 0x1fd2091c1e7006a 0x1bec3118b611b42 0x21bc0bc81230ba6 0x79c01a807101de) (w 0x143c2a78960806b 0x21040d5878280e3 0x642e6883d0fd6 0x9dc64640ef806a)))) (q (q (q (w 0x1a3437382028247 0x151c2e986fb0dee 0x642e687eb0b9a 0x5e408587d882f3) (w 0x642e680ef0fd6 0xd601a8803006a 0x9dc077c2ff05e9 0x174c37d868d0217)) (q (w 0x10ec01a80190a8e 0x9245438dfc82f3 0xd43e8417b987a 0x474181417982f2) (w 0x115403f8b451196 0x34203fc4670572 0x220c09a408f811e 0xb7c09240d18d0a))) (q (q (w 0x67a092c4a7023b 0x3e46c2413597aa 0x225a07cc7730ff2 0xd601a87d102f2) (w 0xf4c1aa83bf17b1 0x6d43c0417980ce 0x9dc2a38a6d0303 0x20bc01a8019106e)) (q (w 0x34e437d418d806a 0x19fc35341918ba6 0x15c07686110c36 0x193c6aa81491846) (w 0x22ec15f82490df6 0x15e2a385d30df2 0x15a0ccc49d1529 0x355412482bf139a))))) (q (q (q (q (w 0x22ec0cc86fb0c9e 0x6bc2a385d30df2 0xd40c687e880af 0x1e9c6e8814e831b) (w 0x53c6e5883a829f 0x20dc23281f30fd2 0x9dc68d8780833f 0x6340cf87410fd2)) (q (w 0x1a3401a8019106e 0x20dc2a385d30df6 0xd44a280350032 0x3be6e580ee806b) (w 0x2a1c2898b810d45 0x1fe42208034831b 0x67e01a85a11572 0xc420d0caeb103d))) (q (q (w 0x22a437841ab8a82 0x7be57587e683cf 0xd9a101c7d10875 0x21a42f2421f873e) (w 0x88e24c88831716 0x178c2f084a306cd 0x207c5758168844f 0x90616882fe845f)) (q (w 0xbbc1608d130069 0x1e442e986fb0d1a 0x1bec34682f5036a 0x67c01a824b0ba6) (w 0xbd412082ee84af 0x9062e986fb0d1a 0x79c0ff80c50431 0x126401a843b1086)))) (q (q (q (w 0x1bc445686fb0cd6 0x311a062c0190ba6 0x31410141e780b6 0x31612b82410fda) (w 0x6b439689ad01b5 0xb0409587911bd2 0x81206dc2f505de 0x4ae3038ad90bae)) (q (w 0x31401a8ad501b5 0xbfc53640db8032 0xd42e682a501b6 0x59a06dc241018a) (w 0xd421d82058a9a 0x81406d843a8433 0x173401a80db0fd6 0xb445d440c5818a))) (q (q (w 0x9063e880db9216 0x217a06dc0db047d 0x36c4b3808b0566 0x6d417a868511c6) (w 0x14dc01a884b0f0e 0x22e00c80c50a82 0x36e575800d1055 0x8fe00c854b006a)) (q (w 0x129c04581a10482 0x64062854b006a 0x242c6d387d88117 0x1734149883d03be) (w 0x1d4177868511c6 0x22c48187d1006a 0xd40f787ee80eb 0x233c00c854b0a82)))))) (q (q (q (q (q (w 0x1d606280750117 0x36d40e9807b0e11 0xd844658b45090a 0x276c487802908c6) (w 0xd430380190a82 0x2f7203dc075018a 0x59c227881d07ea 0x152c29b807b0b2e)) (q (w 0x173401a86070032 0x322203ac075018a 0x2abc10f407b86d6 0x220c24c80af1716) (w 0x9b413285a1078e 0x242057c5d30de2 0x17d437c88bb036a 0x2462e986f1115a))) (q (q (w 0x3163a984f90f21 0x1564202807b068d 0x1dcc396882b152e 0xb041618d130cde) (w 0x3140da8091141a 0x17d4057824b171e 0x9d42e6837b006a 0x193c03a826d04ca)) (q (w 0x1bc445686fb0c46 0xda057c0190ba6 0x9642ac80a3007e 0x7dc160872d09c2) (w 0x129c506857f15ca 0x98c01a824b009e 0x1d413a85cd06f6 0x1bc445686fb0c9e)))) (q (q (q (w 0x642e986f91176 0xf4436c4037815e 0xbb435a84f507ce 0x19cc35286d30446) (w 0x12645578671046e 0xfe44188ad1546 0x3165648a970cdd 0x7dc3b382c11369)) (q (w 0x129c6d58a0d0afe 0xdc01f8723009e 0x1bc437c88bb015e 0x9d4132826d0ba6) (w 0x98c01a85a10032 0x10ec2e6837b00ea 0x312a01bc5cd1502 0x1ec3b4403f8c06))) (q (q (w 0x177a03dca1905fa 0x220c5788aaf06ce 0x1d1c0628786815f 0x215c342864700fe) (w 0x6413682651012 0x2ba03fc04f00ea 0x1ec03f40af8932 0xfc42f80af1206)) (q (w 0x9941368725080a 0x243c045884b04ea 0x6401b85370a82 0x1d413180350b42) (w 0x1f440488790806f 0xd406d8aeb001a 0x642e6837b006e 0x1ee17387d8807f))))) (q (q (q (q (w 0xdc01a854d007e 0xfe01a819f0496 0x9b42e980af0de1 0x13640f3407f84ca) (w 0xf3c2768355069e 0x15fc3bc85b50462 0x22ec0fa84a703de 0x1bc437c88ad0d3e)) (q (w 0x12642cb82630ba6 0xfc03f87eb06f6 0x17342d0801900ea 0xdc3ed83250a9a) (w 0x1fe01b87d1006a 0x84c02d88071951 0xdbc07983b106a6 0x68419282d114fa))) (q (q (w 0x213440287db0fa2 0x1bec31186f10fda 0xfc03a86f90d3e 0x20f401b80350ba6) (w 0xfe00c85cd00fe 0x14dc01a823f00f5 0x1fe01f803700f7 0xdc3e8849910fd)) (q (w 0x6403a803f042a 0x8bc01f808b00fe 0x6401b803f0a96 0xa140dc4037806a) (w 0xfe604872d068a 0x122c1758ae101bd 0x181c131808d007e 0x129c03a801904ea)))) (q (q (q (w 0x47201fc037006a 0x20ac07c8c5501d6 0x15fc20385bb0ab2 0x13c144872d13ee) (w 0xdc303826312ce 0x1d400c8275006a 0x174c01f86f080ff 0xd410284a700fe)) (q (w 0x173401a82a5006e 0x11a442f403f806e 0x67c01f854100f6 0xfe01b80350032) (w 0x28c0228a3d011d 0x26b420381cf041a 0x1c74046876100f7 0x181c03a82630032))) (q (q (w 0x1da203fc037006a 0x2342e5872500f6 0x9d401a860704c6 0x286400c803700ea) (w 0x98c25383db007e 0xdc01a860700ea 0x28c62a870a80f7 0xb7c08e825901d6)) (q (w 0xb2c16b82268117 0x1cfa047c72f094a 0x9d401f807f14d6 0x1da203fc0750032) (w 0x172c537808f143a 0x15fc52e807f0116 0x176c30385a10336 0x7cc253826d04ca))))))))) (q (q (q (q (q (q (q (q (w 0x1bc44418289009e 0xfc00c82750ba6 0xd403a8263006e 0x81401b403f80f6) (w 0x129a01fc03f006a 0x152c0b3882107b6 0x6401f85370a82 0xdc303807504c6)) (q (w 0xa74481803f806a 0xfc16d840704c6 0xdc03a801904ea 0x8643f5403f806a) (w 0xde01b803f0b9a 0xb8441d403f93be 0xdc01a803f18fa 0x1f4401b882f0302))) (q (q (w 0x234238404f807e 0x181c0e78b65164a 0x32fc2fc40758502 0x129c1718471098a) (w 0x165c3038ad91a0a 0x1ffc2db407b889e 0x1fe2cb84a70502 0x1fa045c4bd08e1)) (q (w 0xb44491871f080e 0x220c37d868d0c0e 0x1e0400c85d30de2 0x13c01f807b1076) (w 0xa1203fc037006a 0x364413184070476 0x37a450682f50e3e 0x220c37d868d0c0e)))) (q (q (q (w 0x165c00c85d30de2 0xfc03d883b0f02 0x1fc17f8035009e 0x2bac4a2403f806e) (w 0x20c42a5881b006a 0xdc00c803f0a82 0x181c227808a8033 0x301c4e6403f8b2e)) (q (w 0x1bec3278a991702 0x1be445d81af057e 0x6bc37d80671102 0xdc00c87e8809f) (w 0x116c26a86a68033 0xc9457940379a62 0x117c20a8d4680f7 0x19d4584839680ff))) (q (q (w 0xdec20a842302ee 0x2ec4397408b889a 0x2e0c0ee80eb0116 0xc1c584834e8117) (w 0x188c20a808b157a 0x174c37c869f0df6 0x5c42458b3508f6 0x22e5c1874d07be)) (q (w 0x176c04582490e61 0x645c1874d0e7e 0x9442e986f91176 0x645c182f91696) (w 0xb1c37381408117 0x5c410886f705aa 0x1cc43a88b9107be 0x1d343a3873f05f2))))) (q (q (q (q (w 0x2d2c00c8b830116 0x2e0c00c408b83ba 0x2340458744811b 0x2e546f081448117) (w 0x16402f808d806e 0x26041ef847b12f6 0x6420a8b75166a 0x1a7c37d864f0d1a)) (q (w 0x1be445d81c70492 0x11341bd89dd0ba6 0x225c19a8b4b04a2 0x924046408f8116) (w 0x193c346844d06f6 0x11ec5ba869f0df6 0x1be445d8981166a 0xf7c4bd805f00b2))) (q (q (w 0xcd4046c5d3038e 0x2464ee8019082a 0x26c40098b550ef5 0xa2415b84d7094e) (w 0x174c37d80190122 0x49c4d884a68027 0x1dbc04b8289056e 0x4c437878d0aea)) (q (w 0x1bec3468019011e 0x4e0458b4b0ba6 0x308c045c1330451 0x23e2e986fb0d1a) (w 0x308c0a5813700be 0x2462e986fb0c9e 0x4e21d8013078d 0x235a04bcaa90031)))) (q (q (q (w 0x224098845718f6 0x2be22f84150576 0x11c2009c0970025 0x2c843eb8c090962) (w 0x31616b875e812f 0x360a06dcc9308b5 0x52412e8ac300f6 0x1bec32780190846)) (q (w 0x4a06fc6f90d3e 0x273a009c0190dea 0x9240a4819901da 0x22ec0d787b3057e) (w 0x1bec32781470df2 0x17c01b40f98ba6 0x3e415f898112f6 0x1a7c00c8415035e))) (q (q (w 0xf7c2e986f91176 0x3160e080c4806f 0x3e623885870199 0x2e0c009818b0ea1) (w 0x84439841318032 0x1d1439c874d05a2 0x2b2c39f81310283 0x4c600c8b830026)) (q (w 0x1e420a3c18b0025 0x21543fc882b011a 0x4c5658415028e 0x21ba046c1310032) (w 0x1bea046c08d028e 0x51e09885d3036e 0x1de40d78249006d 0x2b2c0a387e30fce)))))) (q (q (q (q (q (w 0x22ec226837b0026 0x6409885d30df2 0x51e66487f4806f 0x174c37d868d006e) (w 0x5bc3c240378262 0xdc428881f0fda 0x6409880131596 0x22ec52a8170806f)) (q (w 0x232098c5d30df2 0xde00c86f5006e 0x36d42ff828d0a55 0x41c28786810a5e) (w 0x105410480370a6e 0x239201bc0190026 0x4c01b8209056e 0xde00780188027))) (q (q (w 0x6400980971111 0x2e0c17c82e0811b 0xac21d808d0032 0x220c0f2408d8026) (w 0x25fc11e8685003e 0x71c2538cc912fa 0xdc6bb8d6f05a2 0x25c2d0844b070e)) (q (w 0x23400c8b830026 0x116a009c0130056 0x135c20a8b9f146a 0x64009801f856e) (w 0x29b2009c0190dea 0x2e0c39c827705f2 0x374a046c0130032 0x231c55e416787be)))) (q (q (q (w 0x31540758be700f6 0x209c3a687f5038e 0x4c00c8b8310de 0x60613b819082e3) (w 0x105404681670fce 0x4c53880190ba6 0x1fc444408d82e2 0x31520b8c0191596)) (q (w 0xbe40c5c0671316 0x174c37d87ed04ee 0x234428881f0e8a 0x2e0c009817114e2) (w 0x50439f408d8032 0x15c0b3877e8283 0x11341bd84150282 0xcdc53885d3011a))) (q (q (w 0x15e00980191706 0x1d320a0c50f0769 0x1bec3468057028e 0x2e0c0098a710ba6) (w 0x64554808d0032 0x2af20a3c3c700af 0xcfc1a187dd1772 0x5020b8c41508b6)) (q (w 0xc1c0b8876705ba 0x105422d8325170e 0x645c18745011a 0x174c37d86230de2) (w 0x207c00988510a8e 0xeca046c14700ae 0x6402b808d08be 0xf444a48b8680af))))) (q (q (q (q (w 0x374c03d8c070692 0x108c16881c71aaa 0x193c2a58019082a 0x22ec37888830df6) (w 0x2360098cc70df2 0x338469882c30cdd 0x62c132826d0f22 0x1fe40e38a991aaa)) (q (w 0x1d4419b844d06f6 0x331c37d864f0a96 0x645c180131056 0x50600c8057012e) (w 0x13e046804f0ef1 0x645c181a90281 0x11341bd8cc7009e 0x13e0098141066e))) (q (q (w 0x2b142ec84b3120d 0x15fc43188c9019a 0x2f142878d93094e 0x277469480190a6e) (w 0x1f9c48682d10ec2 0x2e0c02b804f0e7e 0x15c00781410032 0x33843c2404f8032)) (q (w 0x1fb41688b830e8a 0x25c02788550026 0x13c21e801900ae 0x1a4a027c01900ae) (w 0x1bdc6a888bb0dce 0xf7c13b82ff0df2 0x1d3439c85d5198e 0x225a02bc54b13ee)))) (q (q (q (w 0x15c3e88cc702ce 0x152c00c8b83082a 0x2c443d140578026 0x1a543078661025a) (w 0x2e1c010830f0d22 0x19ac0a4807b01ba 0x374c37d83d90c9e 0xbfc663885f18aa)) (q (w 0x205c3fc80670fa2 0x152c02b809713ee 0x4c00c84150846 0x15e3e889dc8043) (w 0x1054037804f0042 0x1a52010c04f0032 0x453481090c7a 0x2a6406f80dd00f6))) (q (q (w 0x37aa037c0c518aa 0x1a3415f8ac91702 0x1be445d8c070df6 0x2e0c0d4408d998e) (w 0x1ba066c0210032 0x152c00c842305fe 0x1a7c37d864f00ce 0x80c0098cc70df2)) (q (w 0x3940668013066e 0x15c02780190042 0x86027801901ca 0x259c3f6810b10a1) (w 0x6ac2e986fb0d1a 0x2b8c121856c80af 0x288410d863b04ee 0x40218109170e))))))) (q (q (q (q (q (q (w 0x52406f80dd00f6 0x1fb417f8c551ba6 0x201442684150846 0x220c37d866b0c9e) (w 0x19c0d585d30de2 0x2e0c3a2805710aa 0x84009804f0032 0x1784121821a8003)) (q (w 0x1ec3208b870086 0x27b453d8ce101ba 0xb5c62a8dd30292 0x201420a842305fe) (w 0x1bec335864f0d1a 0x6ac2e986f11106 0x1d1402b885500ce 0x4c02780191706))) (q (q (w 0x1fb40008021089a 0x39440f40018042 0x6402780210002 0x437a80188003) (w 0x4e15d874e8003 0x8624c8d1f10e1 0x22b4324801b0295 0xdcc34286871a62)) (q (w 0x1a8c3538273172a 0x6e07f81c71616 0x10e16985370279 0x1cac03183e11279) (w 0x1a345ca404f9052 0x1aa43c782490da2 0x5dc2ed86750952 0x21b40e3881310ca)))) (q (q (q (w 0x20e45da874f0786 0x1ec1cb40578042 0xbc4681887280df 0x175403786a10d1a) (w 0x71c02b807f1052 0x8441c8bb50e9e 0x20e403f88290086 0x10e1e1886d0042)) (q (w 0x674317826b0175 0x1e3c5ca82f50082 0x1b4432b868d10ca 0x21b441483df09e6) (w 0x71c03f804f0186 0x10641c8bb50e9e 0xb4c287820b01f1 0x11ec23e80410a6e))) (q (q (w 0x20a4021837d08f2 0x8441c848b00fe 0x35ca010c3c310da 0x1a3460f40418c46) (w 0x10e0e084f30da2 0x65c5f280150d09 0x137c3538aa51a62 0xb3c40988650086)) (q (w 0x1e3c07b83df0382 0x20a43b8844d186e 0x1154604886d00fe 0x1f4a00ac839082a) (w 0x52021c415021e 0x1dc424d849f0922 0x2e7200ac0210916 0x86226874f0236))))) (q (q (q (q (w 0x13e41c84150ee2 0x34c202bcb0d1549 0x1a9c02b81331376 0x1a2c32488bb1702) (w 0x71c1688cc90d0e 0x204c432878f00af 0x13c414848f093a 0x5443884990942)) (q (w 0x245c37f404f8916 0x1e6c546831d158e 0x15a037c41508be 0x13a03dc81310ca) (w 0x126441c848b00de 0x5443884a10ee2 0x1ec20a8020802b 0x143c788391052))) (q (q (w 0x123c2ed88390ee2 0x122c24c84a1093a 0x864c586d0800b 0xf7c03389af09e6) (w 0x21b4414854904ee 0x13e0e38c0900fe 0xe741d0869b195d 0x137c2a482770cea)) (q (w 0x13c43684eb09b2 0x219400a848b1812 0x108c00288711026 0x1e3c42e8acb1052) (w 0x2af43508a5080f7 0x9dc12280eb1316 0x3024027886d09d6 0x1443881c70916)))) (q (q (q (w 0x20a400a854300ce 0x21b2027c07900f6 0x19346d3868b14f6 0x19c381814b03be) (w 0x3dc16781c71052 0x3024436407b9596 0x1e4414824500ff 0x13c07b807b10ba)) (q (w 0x1443880150916 0x1c4105805c809f 0x17619c850f0a9e 0x14438849b1909) (w 0x15e2027c04f1072 0xb642d48bd90b22 0x1a1434488e30dce 0xb3c13b83df14f6))) (q (q (w 0x204c03f85430382 0x2ed43b880791052 0x127c248885d10e2 0x2dac3b880eb0086) (w 0x10545da8c37173a 0x54245844d1072 0x13c3a7800510e2 0xa4401886c68087)) (q (w 0x108c45384f30582 0x109441483df0a92 0x54027874f0086 0x262a018c00510e2) (w 0x138c0ed86a100b6 0x6d401884df0eaa 0x9dc40988650f1e 0xf7c00a85490086)))))) (q (q (q (q (q (w 0x27a018c86d1052 0x13cc16086cb0dce 0xf7c2a484e9114e 0x1e2c14f407190da) (w 0x1a1434488e30dce 0x137c17a807b84ee 0x204c24581b500e2 0x152413b8497091a)) (q (w 0x1e3c438886d07be 0x1400a88290062 0x17442e40318086 0x17600288710062) (w 0x1fe002848b0155 0x72c62c405d80ba 0xb0c637825a813f 0x2ae1f28371059a))) (q (q (w 0x11c425383150071 0x2d142e185af1b6a 0x2f543d2817f014a 0xc407584670696) (w 0x2e5201cc04f0e9e 0x2ac26f86a300f6 0x2194143872b07ca 0x9dc0da853d1026)) (q (w 0x1dc424b848d000a 0x21b402e80430936 0x13c3a78031002a 0x1603f878f0072) (w 0x11c200ac3d50035 0x20e200dc3f107fa 0x1442980318dea 0xbd44ea84468073)))) (q (q (q (w 0x1464188528087 0x3fc1b78220809f 0x13c43882d10e9e 0x142201cc039060a) (w 0x242437f404f8c12 0x73428383ef07f6 0x214c01c805d88ca 0x35203dc48b000a)) (q (w 0x333203fc13f0026 0x11940e685071212 0x2e143fe82828157 0x284c2e1840d1242) (w 0x141c0f58455026a 0x1ec0558465039a 0x122c00288530072 0x4c521807e80f7))) (q (q (w 0x73403d8013827e 0x14429803908ca 0x1ee5c788388073 0x349443884a50061) (w 0x1dc400288530916 0x74406b40058072 0xe645d817a8063 0x1cda03fc41f12ed)) (q (w 0x1a7452040bb8616 0x2e0c41c40c38cce 0x1600287f6819b 0x2e9206acdc71051) (w 0x117c03788ff063a 0xe3419982a680df 0x20614b80810632 0x1e3a06bc2cf17c9))))) (q (q (q (q (w 0x52c01e805f0116 0x1a3432781c711b6 0x21b41ef892b0da2 0x204c42987f71052) (w 0x1e3a045c00510ca 0x8a402c8149026e 0x71c04580fb01da 0x24ac368868d0c9e)) (q (w 0x214c3fb882910da 0x16600288651026 0x30f427a8a870029 0x8c0a54015838e) (w 0x193c31188ad0de6 0x5436886c70d1a 0x1e441c80ff0f1e 0x1443680590696))) (q (q (w 0x1fdc0e3881310ca 0x3022011c8530e9e 0x194a02cc7d70c8a 0x21c2045c64101c2) (w 0x191c2e08097812e 0x14226808a81bb 0x8c44f5408b9026 0x1b4206fc4ef1a9a)) (q (w 0x4cc30d80df0472 0x52c01e805f0116 0x219400280dd109e 0x3dc16781c71026) (w 0x71c445405f8fee 0x1dc402f8839059e 0x8c429874f0fee 0x1a2c394405f9052)))) (q (q (q (w 0x2bdc604408b8c9a 0x15a06fc8710fae 0x3860e38c07057e 0x384072c1b70da1) (w 0x219427c88710f1e 0x20a442987f71026 0x42664580de81f3 0x3e402f410b9072)) (q (w 0x20e202fc74f0046 0x1fdc002800f177a 0x9c403f40f981ee 0x2bb46da84570226) (w 0x1dc420a845f0102 0x1dc43fb810b01f2 0x1d3c011805f01f2 0x2634414402390a6))) (q (q (w 0x24ac2a4802080bf 0x71c414805f00ce 0x21b43fb807904ee 0x143a788530046) (w 0x1b4434681508043 0x8441c878f002a 0x2194002886d0fee 0x8c429874f1026)) (q (w 0x19c06e814a802b 0x6ec00a80231052 0x1e43a780f710a6 0x34dc43840218ee2) (w 0x20a4033814b0116 0x1d3c3fb8079038e 0x8400a802310a6 0x1fe5648caa80bf)))))))) (q (q (q (q (q (q (w 0x1b4409b868d0c2e 0x22c16880e11532 0x20a43c78d3710e2 0x1bc0e3881310ca) (w 0x17c07d80ed0fee 0x8c429874f0042 0x27442234021802a 0x1407c81bb01fe)) (q (w 0x20e442980150046 0x1fda011c74f0042 0x20e401187710212 0x214c3a780150042) (w 0x8650c8838802b 0x1d3c07b830912fd 0x8e3fb8771059e 0x17e0118c830029))) (q (q (w 0x24d2037c9111071 0x10543fb82d1000a 0x1bc00a84bb08ba 0x14011805f10e2) (w 0x115200ac74f0fee 0x2ce4110405f8b86 0x228a037c871059e 0x206226813f186e)) (q (w 0x52045ca1910e1 0x21c401080818102 0x3764fd88388043 0x23c4066c0cd0029) (w 0x20a41ef81c1000a 0x1fdc3b8886d10a6 0x3de09d801481c3 0x3e603e81ed0a3d)))) (q (q (q (w 0x30405383f901a5 0x75c13e80a50dfe 0x5944fe84a717aa 0x22415d874b015e) (w 0x5407084670696 0x238c03c807a814f 0x29c13b82f70d0a 0x1dc416781c110da)) (q (w 0x1ee07088530fee 0x1e3c0a781a700dd 0x1fdc23286f51072 0x1be00a807b0ee2) (w 0x8cc1d380830815 0xe14604840903da 0x129c3eb860304fe 0x11fc30a407b8576))) (q (q (w 0x195404d81830c5a 0xf641e883e1003a 0x6144898b3b1886 0x8f403d88710faa) (w 0xb3c4098865094e 0x20a441c81030382 0x1bc3fb88530102 0x7600280150ee2)) (q (w 0x3641e583a70821 0x1ee0ad815d019e 0x11c41d6805f0a39 0x30242bd87d717aa) (w 0x28dc1918a2880bf 0x1bfc20d8a83000e 0x170c06d82b4800f 0x1c1d6851d0b8a))))) (q (q (q (q (w 0x2824395805f00f6 0x129c1238253049a 0x1f5c2bd8c091a26 0x1a1400a806f0382) (w 0x214c002801d134a 0x20e408187f7059e 0x20e404587710102 0x1ba003c7710102)) (q (w 0x3200ec4650256 0x84003806f00b2 0x8637a80078ee2 0x22c00a801d000d) (w 0x1e3b880211072 0x2d141fb8b151029 0xd5c23388cb03fa 0x54003806f0112))) (q (q (w 0x214126822c803b 0x61c62e8d131666 0x1e5c43840218c06 0x2945ea86ff0042) (w 0x1bc3b887f7003a 0x5400384670696 0x124c00a401d90a6 0x1e003801d00de)) (q (w 0x1436388ad1405 0x20c0af84611072 0xf7c64a401d802a 0x1c0e5801c8043) (w 0x14010401d802a 0x74395885310da 0x5400284f50576 0x6d4414886d07be)))) (q (q (q (w 0x763fb88530f1e 0x22b40ac8a0302c9 0x13d436382bb0026 0x1e3c0da801d019a) (w 0xf7c0038015000a 0x214c3fb882910da 0x1e3c0da8d26803b 0xf7c3fb801d04ee)) (q (w 0x20a4429800510da 0x1b1c4c589a4803b 0x9d40e48c2f0da2 0xb12010c54300ca) (w 0x1bfa02cc2d1036a 0x28c5ef8a831a8a 0x1cac04181cb168e 0x37c253827f00b2))) (q (q (w 0x20a400380050f1e 0x1fa02cc0150fee 0xb440da87010d0a 0x24fc1a48d4880bf) (w 0x16c441893b0142 0x185c36386c9065e 0x3cc082805f031a 0x6d406f82d10c26)) (q (w 0x20e402c85430f1e 0x2194409800508c2 0x20a442e8007002a 0x72c442405b8fee) (w 0x184c01080eb0e56 0x16c02c80cd01be 0x14414801d0fee 0x214c42e8007002a)))))) (q (q (q (w 0x1c19e80148043 0x13c426c889a80b3 0xf945a0837506d2 0x16e29e81b304f2) (w 0x5d405482e50325 0x11645a288d7094e 0x5fc61f846717aa 0x2bdc2338bd50dfe)) (q (w 0x1c438834b014a 0x16a037c0150042 0x1b9c45d872b155e 0x1a24345809f1106) (w 0x1e2417b80eb0d0a 0x1e3c0da806f05a2 0x21b402c87f704ee 0x21740038813000a))) (w 0x16e00a802110a6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761401),(1,46196027622608639522112334557918339078),(2,118205553811509),(3,118207969951797),(4,954829647160713256),(5,14295834777),(6,1139543212379766984),(7,16174981321),(8,123709488275657),(9,65289927079803932852027432),(10,118207701516341),(11,8296317647994327530687072294838290),(12,1736825),(13,123709689569425),(14,8855446079908038508597),(15,118211794599976),(16,8486511198433847476277),(17,85772108496949),(18,515044718533180521813973803150),(19,7379382258550462029958),(20,1085491219684466845),(21,16175128616),(22,66800826099900788803485832),(24,8302007711854148853800),(25,117112150016204),(26,16107864185),(27,16174882937),(28,583971066908357633179257087531747725533209),(31,132506655137998),(32,1950094376336334873),(33,495212285887033473741382426644),(34,7674638256168252833927),(36,1040449175090036776),(38,123709353959577),(39,9335137992517053251744),(40,117111478222900),(43,170158797699029965600570773317827042730009),(44,968384428856746024),(45,8855473106454611689525),(46,72846082657524703133114488),(47,8194402996925209498848290486427679),(48,5517045693220848859899575601864712),(49,900799098364567561),(52,132506654548008),(54,6789194542829217570856),(56,42041703689732729520732134253693050912),(58,1085491216865534097),(60,14295834744),(62,8744801627218558124072),(64,118211795157045),(67,905298849701363728),(68,110511187370024),(70,20771641868173959839391464044267569183),(71,11053866268715675176345957795883066567569577132036),(72,1349348909755331459756506900521918566605463572),(73,127008761307271),(74,14362280039),(75,132505446350968),(82,968387729606770760),(85,68010194889075565096214648),(86,12987070831176628543513),(93,99135754514016877603397637),(95,1013429227465842808),(97,70620065061555931141512658512138018824),(98,1697925785505505309),(104,1445724205567451165),(106,495213799073742604902032965664),(107,1441205211435016221),(110,7821982503183143313437),(113,14362288180),(114,13023964319323041210393),(115,69823362185526424206770296),(119,11806479219254303785001),(120,170158797617870616624283206076763727773700),(122,1013420427614298152),(123,1040449719476068392),(124,8560172056894877270056),(126,574472188423296540108492308533),(128,65289779492338344934916241),(131,127007888285736),(134,101165338615860),(136,86321663205428),(138,117107988783156),(139,132506252288040),(140,86321931657268),(142,801735851965055028),(143,12987016787981905403921),(144,117108257234996),(145,11806425167262682259481),(146,97867072176180),(147,117108525670452),(148,1387144423317872660),(151,11806479192864413949969),(152,1382810916588868923926203911319784345466830876),(154,8302007728899800432797),(157,127008022667304),(169,12986944724889437282336),(170,14362279988),(177,1351720),(180,15034138720),(183,309521583996681370426157555737),(185,14832337051),(188,7464738856965577608178035170025497),(190,1139494276662222901),(192,36574175475930882816417817),(194,37782068079683264107937804),(195,1085486271211053192),(196,1080984321119551632),(198,8215247431306696700396243467370527),(199,66498963579883003948712076),(205,1351732),(209,47834460495901),(223,15436791928),(225,1711436583985127484),(226,8302025743298309890193),(236,4056838483733592295321003320901657),(238,548888),(240,1387177408263987241),(244,72846340749789057327202344),(245,123709488152729),(246,11611185192),(248,11073388584),(249,123709487783988),(251,11611185204),(252,8154424768003639320629),(253,12616892456),(256,2150190453584585897409895756611588),(259,11208286248),(260,15503515688),(263,126455045472297),(267,118211594494149),(274,117655798030431),(277,8560140531697016143912),(281,8560118009300698333224),(282,152464114477142015958780081212701322723377),(290,279805582297348167637781389332),(292,12987016787981033013279),(293,1085490663821090912),(298,70126036245180515852959892),(302,4464580457792821952520),(304,15237506027234533883918),(308,29319845655362830996938769),(313,2292174755704676234238833057022001),(319,132503030833192),(321,1080992019110232105),(322,1085491220019650705),(324,1466420),(325,12013690932),(332,111225344855152481691770897),(336,1139508573870653492),(341,828760198978109492),(342,846774597487591476),(344,3925366737142386083887481578132847604015636511),(347,12415565864),(348,12416393268),(349,12416393256),(350,828752501658509364),(361,126451421356105),(371,139104396050663),(372,139102583947384),(383,4362502177),(385,116008275722372),(386,83570937307169),(399,8053776436),(403,3579060206902842753046),(406,3468379739159299039239),(408,6653437518339196800118881595760708),(416,9335133491666540036253),(424,12101951365465422479368),(429,47190758282632726260626112717646987295),(430,9334773143214553104408),(431,343044507402243305601595135023434739908661),(432,1153045214095024288),(435,4132561606655657492524),(436,13577312601638340780073),(438,139104396042465),(445,876630),(447,119688268305299409180672066),(448,15053020595190753755202),(450,16175145000),(452,13577884612119143186529),(453,15638257704),(455,15638011944),(457,132506789404712),(458,128108608430120),(460,1711436583582441549),(466,76171218979793293897080985),(468,65803925509050871031312208170699718687),(475,623994324093756107127457480757),(476,5111711973283449530799767854121013),(480,1387137823630499845),(485,126457260597391),(499,7140240110045289796707033200984080),(506,123709689569481),(516,1153054009718054952),(521,968387183273508935),(538,101165002293288),(540,309511307094160942554939645977),(545,69521499737573382430064774),(547,84632186611108023470596116),(551,132506655138011),(552,60147638608557099930869782),(568,14631420108),(576,8322211925),(579,117657945710616),(595,172),(609,9445863501752482717904),(612,132506654711972),(619,9060122664),(621,1265580219130355732),(627,262472003637517751443241058334),(636,16980517021),(641,114861382656086962585641004),(692,1139529467276009619),(729,1139548160517644445),(744,36573843402994766131306513),(760,279803768724151304956923813910),(774,1085494518152282312),(776,1787965337157812228),(778,14352044320389790793794),(779,1823994134176776196),(780,3318039),(783,229252201357332),(785,3547445),(789,3318025),(793,3481873),(795,34155733401252737667211269),(801,262470492037476332793191841836),(804,3449113),(806,3514649),(807,3547417),(810,3547421),(818,3449129),(821,3547433),(823,1783483730447679532),(824,1819512527466643500),(838,3547457),(846,3481929),(847,3514697),(849,14942340130748496445506),(850,3318097),(851,14610298737421724516418),(856,986407079945412756),(857,1535763211088166944),(859,2398346963153747869704),(861,65289410570969868984811666),(870,10268745780),(871,963850593599782998),(880,309519165960660268824102510624),(883,3481969),(890,15101255893),(895,119860593524856),(904,1085491220020134095),(909,3136239255646682480669),(915,1139537709519003701),(950,11141324852),(964,34154552751087973879250964),(974,4612194975767178092576),(981,9445818460806795600017),(982,29319661219451688064376857),(1000,1892404),(1001,8523368657784918917252),(1006,117108525670534),(1022,127008090284164),(1025,131955757621360),(1034,80273342496888),(1042,9445818456958035034265),(1073,132506990731460),(1089,3416445),(1107,279803768797938281253037219872),(1110,3416405),(1114,123709487784083),(1117,3514721),(1120,65977207758881),(1126,279800745413419528413704822792),(1128,111225344855152482161532969),(1132,106390084249001693230407705),(1137,3416373),(1140,4612122919274396745760),(1145,12684861492),(1149,1878069770600488980),(1153,15436791929),(1155,1126020867819806867),(1156,123709756727449),(1157,15385147560759206092853),(1158,563003283292266521),(1165,176475643224084),(1166,7969898751338826858641),(1167,208922041360444),(1169,11806208974137992667153),(1181,3449161),(1183,257520848017045989606123896840),(1185,1884247),(1188,262470492258846274375257702404),(1191,16980090932),(1202,4612122911576070422557),(1203,16980516916),(1212,3579091739246523285536),(1217,633898146676441616215547707565),(1218,4612122919274463854624),(1224,990909029500035219),(1228,103366442385460),(1232,117658214146076),(1241,257515709381291294091886379016),(1247,1040455223410811033),(1253,176480005619772),(1261,126458199482470),(1264,62870636653085369849487502),(1265,2213847997219260776468),(1272,137454121820307),(1276,123159664599136),(1279,37782510954696408232853535),(1280,1134975282261442644),(1284,11806208974137992675345),(1296,89464347903039054343880729),(1302,132506654916774),(1303,127558852591782),(1308,68312426258419626032734356),(1314,69823362190011879207272501),(1319,1022420481855488052),(1325,138552827412601),(1340,123709488177287),(1341,11806425149670160670752),(1345,14698602694),(1348,10330559504839942021139),(1355,983009019136208714960300400665),(1359,990910679573217301),(1366,462804790350056340991316879557594156417028),(1367,1711436584052072507),(1368,10330559509787811454981),(1376,117661166936136),(1377,207993875794555024665588318212),(1380,1441220604597854240),(1381,127008023158985),(1385,1085495069048881318),(1387,123709488275666),(1390,139104395952316),(1392,123709890871453),(1393,14905446628855839596585),(1396,563000535318749216),(1402,1441214007527866385),(1404,257515709381282286892631638024),(1410,12987070831177568526368),(1419,127008090284233),(1423,118211661054084),(1425,1013428677709635731),(1427,563003286044024861),(1435,1153060609606516909),(1444,20771337609743357579739415999789916185),(1447,1139534415213011077),(1449,959367887646138420),(1452,101166680875060),(1453,828760198508224564),(1466,544997683828957251),(1467,10268868660),(1470,1044962122311262409),(1471,140754267545831),(1474,1013422626637553797),(1475,4464440867097980248089),(1476,1044959371853865012),(1480,206716307120201),(1483,623988277066311086771828523061),(1489,1013428677710028948),(1495,169334790389813),(1500,121510330744989),(1504,9445818456959041609873),(1505,8302007723402242293917),(1514,14698610903),(1516,111225344864159681416273961),(1520,1441214009675620369),(1525,72846340934460285912645768),(1530,140753663484115),(1533,10330568530181138620424),(1536,1878069769794723860),(1537,1265580220472336404),(1542,139104060448981),(1564,14647043593583743614985),(1567,707149264137011320),(1569,237502900961340),(1577,2398315440155648008200),(1585,139103322153117),(1592,1013430875927552145),(1596,111229993457177054635630609),(1600,9445746392767397101725),(1605,4612122914324849532953),(1606,1441205211434975257),(1611,16980386005),(1624,8302025743848065704081),(1626,1441214007528095785),(1628,702645112807268373),(1631,1548465),(1632,65977208004695),(1635,206716306792489),(1637,1013431426018943096),(1638,1013429776952729720),(1648,36572699560744258009030681),(1656,896317492863058052),(1658,712768),(1668,905307647540011128),(1675,89464347903048400192700433),(1677,1441187618107940889),(1684,4464580493529634537497),(1685,5645361291824506896504),(1687,36574175444402937182822425),(1688,14647012049144898576388),(1689,9224362942036186472595),(1691,139104395894941),(1697,84628017435291377369079833),(1698,7637744768020833730696),(1704,4464621008333759127584),(1715,15089733919008555704326),(1721,1387144422915022873),(1722,1044962122311213191),(1732,235299850813472),(1747,139104396042404),(1751,1035942826683719814),(1754,9798992004),(1755,1013427027301343385),(1765,11806479219254303825961),(1767,623994323909315723726549590212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611247 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x21439589cb1245 0x542338005030e 0x2f5437f406f85a2 0x21c43c7806f014a) (w 0x16c3fb805909f2 0x54010834b08ce 0x11940094021800e 0x1c00a8021039a)) (q (w 0x13e260804e8027 0x95402cc0eb0c3d 0x129c6e581750d0a 0x21c416884550b86) (w 0xa0c48488b50682 0x840e6846510da 0x1fdc0098015000e 0x13c25d83a48027))) (q (q (w 0x734232801300ba 0x4e00a80070042 0x4c0e684650269 0x4e00a80070042) (w 0x1b1c0c6402181ee 0x34438805f1216 0x6d441488651026 0x4c00280811072)) (q (w 0x1e3c00e802110a6 0xcfc66540058fee 0x624283400d83d6 0x26fc66586ff0156) (w 0x119400987fd170a 0x540038005039a 0x74006805c803b 0x4c0038015000a)))) (q (q (q (w 0x119c58b8012800b 0x2e5a002c005002a 0xc8428e8a39005e 0x1e3ee8db5076e) (w 0x252006c0bf1745 0x6ec06a4013800a 0x359c4f140158942 0x7619683270702)) (q (w 0x211c66080e509e5 0x71c43683df000a 0x211c39388711052 0x1e43a787f7000a) (w 0x1c9c4388c8b1072 0x1fdc002884710ba 0x136c0a240218e9e 0x860098020805f))) (q (q (w 0x860108c9710a5 0x3400380930dfd 0x2332003c4bb0a1e 0x58c073400d80ce) (w 0x824024838b145e 0x21b4423878f001a 0x21c416880050e9e 0x20a442e87f70042)) (q (w 0xba006c01300f2 0x4e00288470272 0x12043c783050871 0x211c3fb800d1072) (w 0x6fa006c74f000a 0x3c41c4021800a 0x12742288ad2805f 0x1374474801d0412))))) (q (q (q (q (w 0x21c4168878f0272 0x204c01087270726 0x20a4006884710ca 0x1fdc42981c7000a) (w 0x5f4438401d8e9e 0x15a027c005108e 0x13743d688e907b2 0x7402782d10f1e)) (q (w 0x21944098853038e 0x1441487f7108e 0x4c3c7401d8e9e 0x15e64084728027) (w 0x7b428f83cf06a1 0xcac1c284090afe 0x113c4c18ad280b7 0x21741c982090b2e))) (q (q (w 0x1a74253827f00b6 0x181c4148bfb0c96 0x1442387f70e9e 0x143202dc01d001a) (w 0x18c20381cf00ae 0x8c3c7860700b6 0x743a7800d000a 0x77c264885c8047)) (q (w 0x129c0338c530b9e 0x1d3c00688290046 0x15e00288470fee 0x1fdc18280130e9d) (w 0x28243954013809e 0x3fc41c84bb050a 0x1a2c02b87710026 0x1e3c1828d430c9a)))) (q (q (q (w 0x20a400688470046 0xb4400e874f000a 0xba00ec7f7009e 0x743a7801301fe) (w 0x1dc181400d801a 0x1dc695401380d6 0x254024885c803b 0x8e00680050576)) (q (w 0x2c9a017c0691285 0x21b441c809709ba 0x137401188a70346 0x1fdc0e082cf0f1e) (w 0x13e00288471052 0x131c66088c100e1 0x14423882905d2 0x1fdc011804f0ee2))) (q (q (w 0x20a466088a680af 0x15c43882d11182 0x211c3fb886d0046 0x340178057800a) (w 0xd9a02dc005108e 0xbdc0f085e104ca 0x1a3431188831592 0x17616886d10d8e)) (q (w 0x220c36b81e10a05 0x54c34286a311c6 0x261424e805d0562 0x1e3c16884dd11d2) (w 0x204c69b887100b6 0x211c41487f710ca 0x16840278771000a 0xbc006404f80ae)))))) (q (q (q (q (q (w 0xb4424c8978805f 0x13c41c8cc10902 0x230400288470fee 0x892027c0790fee) (w 0x12644ff4057800a 0x20e43c7848105a2 0x211c3fb8057009e 0x12e4284404f800a)) (q (w 0x16e026883880af 0x13c429804d0045 0x1acc217405d801a 0xe3c07c405f860e) (w 0xc4395827b00be 0x1294081886d094e 0x1e3c0d3848105ba 0x1dc415d846f0112))) (q (q (w 0x13c429802301ea 0x1fdc0028847001a 0x211c017805d1072 0x3c42f14023800a) (w 0xe8c6068871052a 0x2c405a81e30ae2 0x32468b82990196 0x4fc432806507c6)) (q (w 0x238c13b8549001a 0x1a1c33286851106 0x29ec34486e70c66 0x8c0278853034e) (w 0x181402b402f859e 0x105c54f82948063 0x1a1447185070036 0x74416781a714f6)))) (q (q (q (w 0x1dc43c7802f0e56 0x1fdc436846b1052 0x8c0278853001a 0xc4438891f1072) (w 0x220c017872b03a2 0x1e3c0d38a7b0d0a 0x20a40118771059e 0x343fb846b10da)) (q (w 0xbe41c804f10a6 0xee40c7824f06bd 0x1ac400381010506 0x46c0188b23088a) (w 0xbc0e684bb1b6e 0x214c006883908d6 0x30a003c023009e 0x248c34486e718f2))) (q (q (w 0x9dc2a4806507c6 0xc6666850a805f 0x15e4f080450181 0xa3410e81ff0569) (w 0x35140c7805302ba 0x17ec0184053871a 0x28c02b40318bb2 0x2f642c7860080af)) (q (w 0xc402b83cf09fe 0x2ebc0ca8cbf00a6 0x1a2447186650dce 0x32d405186850d0e) (w 0x9dc0e68549094e 0x84287802f0e56 0x1fdc24082d10f1e 0x1c00681a30ee2))))) (q (q (q (q (w 0x20a44368005108e 0xc6011804f10a6 0x14e24589cb1969 0x1fdc168886d0062) (w 0x211c00384810046 0x246c65a4031800a 0x241c00e816101d6 0x734283801b0bb2)) (q (w 0x143c017872b0062 0x1204168878f0042 0x340d187710fee 0x21b40028847000e) (w 0x8c02788531052 0x12043fb82d100a6 0x14423886d000e 0x153426140078046))) (q (q (w 0x181c00dc3ef16fe 0x13c42980070042 0x1c0278853007e 0x46c35d40078042) (w 0x1443882e90ad2 0x214c006800708de 0x1c6c02d4005809e 0x9e43c781a510a6)) (q (w 0x13c003802310da 0x1dc439587f7001a 0x122c02680dc803b 0xd74438877118e2) (w 0xd2c429801d03a2 0x3409f804f000e 0x248c02c8684803b 0x1fdc002872b05a2)))) (q (q (q (w 0x740e6878f0046 0x584006804f10a6 0xfa42ec8d331a12 0x7345e1850707ea) (w 0x214c006846f003a 0x31a010c007009e 0x1844059809d00aa 0x185435386430c5a)) (q (w 0xeec07981050ae6 0x1e24370879d155e 0x9e40bb848b15c2 0x70c34486330362) (w 0xb4449186851106 0x204c395878f0042 0x1fdc026883910ca 0x740e6800510da))) (q (q (w 0x3402788530046 0x2f40164005800e 0x11bc5708161187e 0x32c40428403039a) (w 0x1c237801d000a 0x160278853001a 0x20e45f5810300bd 0x1dc4167800f0ab2)) (q (w 0x100430385050916 0x34003846f000a 0x9d40d2804f10a6 0x1dc43c780230fee) (w 0x3a45fa820e803b 0x55c0a6828d056a 0x5cc00e80731a12 0x181c200846f0a0a))))))) (q (q (q (q (q (q (w 0x3400380050046 0x181c412804f10a6 0x214c0068007000a 0x2f04395401d809e) (w 0x34003846f003a 0x13c42980050c0e 0x740e68824803b 0x214c00380050c0e)) (q (w 0x11c2002c00d009e 0x5c34b400787fe 0x3b4098839d0662 0x35cc3c180910492) (w 0x17343f581c71a5e 0xf7c5ba84230002 0x22ec34f86fb0c46 0x1bdc37383890df2))) (q (q (w 0xd42a2834b1722 0x1734002400d800a 0x1e0c0b787ea802f 0x173400ec0050002) (w 0x44018005001a 0x27e400285cb000a 0x424380050002 0x325c424400d800a)) (q (w 0x3400e80050002 0x142e68005006a 0x2d3c2b487d2801b 0x1200ec45d082a) (w 0x1440180218002 0x4243400d801a 0x1d0a006c00d000a 0xb600280238002)))) (q (q (q (w 0x20fa017c3d304e5 0xb9c42440318002 0x1401883930042 0x108c00c403f801a) (w 0x13e0008848809b 0xfe00285cd007d 0x2e1c0ff83251459 0x218c0ef83070436)) (q (w 0x19c2a5857b1b4e 0x3466386fb0cd6 0x1401f804f0062 0x43c1403f802e) (w 0x15600087ea80a7 0x441e4057800a 0x14015803080b3 0x338402980048057))) (q (q (w 0x3402b82d10056 0x142e6803f000a 0xae1258004801b 0x3201fc0011001) (w 0x1401180050b96 0x1832006c0050b9a 0x97200dc6070036 0x1bec3278145007a)) (q (w 0x97400180238ba6 0x174c37d864f028a 0x206c00e881e8007 0x1e043c18acb0ec2) (w 0x325c41e401d9402 0x1a345f08002807b 0x186431585d30df6 0x23a02dc1c70ce2))))) (q (q (q (q (w 0x8c02d805d8782 0x188c09481c704ba 0x16e00285d30df6 0x1bec3468af50005) (w 0x19c430c862b0ba6 0x4a412e802300ba 0x142e986fb0c46 0x1bec020801c8007)) (q (w 0x7600281ad0ba6 0xc00e84230011 0xe002803100b6 0x2608389911b69) (w 0x7633886170076 0x20f400e82c31a51 0x20743b284c718c6 0x3ec07680350002))) (q (q (w 0xc402780410006 0x142e986fb0b42 0x9ac68d80528007 0x1bec34680570006) (w 0xe002800d0ba6 0x2b7200ec0011089 0x6469482c103f2 0xaa011c0050042)) (q (w 0x13c00e802306da 0xc00280570062 0xfc002400386f6 0x143c6ba80088047) (w 0x35d44f88db48013 0x175429b850f020e 0x20fc40e88490032 0x1401180030042)))) (q (q (q (w 0xe00285cd001a 0x143c0048b7d1771 0x8f42534009872a 0x154c17340038006) (w 0x142a381808047 0x1fac0118845007a 0xc00287270032 0x1401089db148a)) (q (w 0x153c07e4003801a 0x840018a5a8047 0xe00285cb000a 0x1d92015c0011039) (w 0x2400c403b8002 0xec006802b0062 0x17340028003121a 0xc600285cb000a))) (q (q (w 0x373a01ec0110f05 0xe542878023062e 0xc402c80030bb6 0x5c002800d0056) (w 0x164008800f1206 0x14006802b0062 0x1400c8177002e 0x440048902801f)) (q (w 0x3c01d8019000a 0xc400b802b00b2 0x62004c005001a 0x14006802b007a) (w 0x1401b801c801f 0x34008c0050056 0xb440d68a7a802f 0x174c37d868d00aa)))))) (q (q (q (q (q (w 0xc00b8547001e 0x3542007c0050012 0x15400282d1038e 0x3c02c80050022) (w 0x240018005001a 0x173401680050b9a 0xaec0244003800a 0xc00580030276)) (q (w 0x1448180050032 0x34dc06b87648013 0x4004400d8fd6 0x1a340064009800a) (w 0x1442285d30df6 0x840b4882d1092 0x23442b885b2801b 0x1b9c005881d07be))) (q (q (w 0x1fac2e985d50dee 0x5a400280091092 0x20b44d080030042 0x3e00680050042) (w 0x3c0e082cf1aa1 0x240b4800d0fd6 0x20b464b8021000a 0x1402680211092)) (q (w 0x142e88008801b 0x2072007c00d05a2 0xc09f81dd011a 0x8442080050012) (w 0x11b448e4011836a 0x1e0a00bc1cb0236 0x3c39080170022 0xc010800d0eca)))) (q (q (q (w 0x5a43f580050032 0x1c44019400f8042 0x12ec08d8ba3088a 0x952008c00308d6) (w 0xee404981750506 0x170c01986cf0202 0x442228b230d62 0x11ac0058ba30642)) (q (w 0x2408d8db70976 0x1d940e6800d0bb6 0x640108003001e 0x3142e9400f800a) (w 0x46007800d000a 0x84002801b1205 0xc00881690016 0x178a00bc021108a))) (q (q (w 0x220c319829500c2 0x194342868911c6 0xb7409781bd07c6 0x2413b800d001e) (w 0x58420c80128037 0x178c075848b088a 0x1a144718883052a 0x1e0a009c00305ee)) (q (w 0x1c840e88013034e 0x9dc005881d0036 0x440b4846b002e 0xb7401080090006) (w 0x843f5800d001e 0x142e680050032 0xc0058ac0801b 0x14006854b0042))))) (q (q (q (q (w 0xe00280190012 0x4845bb4005863e 0xc00f40098006 0x400180e28017) (w 0x214a006c8710003 0x243a7400f95ae 0x259c00640098002 0xa8425340118006)) (q (w 0x217412280eb0512 0x1f4400180511052 0x1fdc006801110da 0xc004800b0002) (w 0x3620a8001001e 0x552007c0030fa1 0x360018001001a 0xaaa008ca4f0a31))) (q (q (w 0x4e001828b022a 0xc10382b70455 0x160028846802f 0x21b40ec8cbf00d9) (w 0x5c29b83850fee 0x211c16088150656 0x2c0fd801316a6 0x14441481f1056e)) (q (w 0x43e8885d0512 0x492005c0030012 0x4e0018289024e 0xfcc1ff8413127d) (w 0xa041298045079e 0x1cac17f8067094e 0x9200bc00304d2 0x110c1e58daf0706)))) (q (q (q (w 0x5c253828108b6 0x10543e8885d0a86 0xb5c25082690e56 0x2c414800d0ee2) (w 0x4c0ea805110a6 0x2409f80010dea 0xb5c35b40178006 0xa2400b82ac8037)) (q (w 0x4c3b8801b01d6 0x24005806705fe 0x3400080511052 0x4436819b0006) (w 0x4e00088470006 0x5e00181371585 0x127424783291291 0x5c2f889b315f2))) (q (q (w 0xf7c31b89650f1e 0xbfc0098277048a 0x204c432800d0846 0x20a4005854300ce) (w 0x1bd442987d110ba 0x40288009108e 0x250c00087f70006 0x42004c0030fa2)) (q (w 0x7c4119824700fa 0x300c223400b8006 0x171c10b851a801b 0xc1c781f10b8a) (w 0x2e2458f85c88023 0x193401c40138006 0x1a2c0914017835e 0x6441c401b802e)))))))) (q (q (q (q (q (q (w 0x7e0018288803b 0x2662010c00303ed 0xc47940238006 0xae001894e804b) (w 0x2d6a016c00316b1 0xc36640318006 0xde001876c8067 0x44201cc00316ed)) (q (w 0xc15c403b8006 0xfe0018118807b 0xada020c00305fd 0xc15e40458006) (w 0x13600181fa8093 0x432027c0030869 0xc0f440518006 0x15e00184d680a7))) (q (q (w 0x47202cc00312cd 0xc0f9405b8006 0x16fc2e180128007 0x118c53c84550022) (w 0x643a74011871e 0x15602a87f68027 0x21c202ec03510a5 0x17e000804d0056)) (q (w 0x58c01980491b69 0x240094049808a 0x72009c0570092 0x30e411a401d8012) (w 0x5b40b582f30292 0x11fc35384e7032e 0x2c140c183bd0736 0x191c3638655015a)))) (q (q (q (w 0x23ec0c28c430d0a 0x204c42987710932 0x10402780eb0582 0x402f801d0026) (w 0x114012844d06f6 0x101c0134025809a 0x129c2048053022e 0x9443683850c0e)) (q (w 0x4fc022804f00ae 0x12012c0010026 0x9601280058002 0x7c018803b1b69) (w 0x1fda013c045009e 0x6601280090032 0x47c043800b094d 0x23ec00a86c7071e))) (q (q (w 0x442987710936 0x134160805f0026 0x64022804f01d6 0x2e00e8057004e) (w 0x34c405d8099005d 0x9ac3378c390286 0x104253823d05e6 0x5ac008882905a6)) (q (w 0x19540c1835b02da 0x310c34286470d32 0x12943c781851802 0x4c00088130ee2) (w 0x9c005801d00be 0x113402b837b0092 0x3ac02682c1001e 0x10400c8045009e))))) (q (q (q (q (w 0xd43fb400b800a 0x2c00c85a10012 0xac01080228017 0x21b402c88708023) (w 0x4425340138002 0x5c6c44011807a 0x74226837b0082 0x4c005881304ee)) (q (w 0x443880110e9e 0x1684004805d0f1e 0x2cda008c0010026 0x4430284a70056) (w 0x4600088710baa 0x1e06983f3000d 0x9d417988fb0d09 0x32fc12980070e56))) (q (q (w 0x11c3b8802305ae 0xfc0108a830096 0x33c401b8db501d6 0xf40288039094e) (w 0x104005801f0066 0x440008853003a 0x23641cc83e6800f 0x191c32788830da2)) (q (w 0x2b8c33786a5152e 0x9d413682650932 0x1e3c24c8ae91692 0x11341bd80410016) (w 0x44098011003a 0x1e3c54b83a88027 0x236427783bd0732 0x1a2c44186491176)))) (q (q (q (w 0x4c64686850d0e 0x10400580070e9e 0x21b4409844d06f6 0x4400088530932) (w 0x1eac0e94007803a 0xa42ac840106c2 0x4e25386070006 0x1d465c800d0ee1)) (q (w 0x4402082750e56 0x1d3c00e886d094e 0x2c00080070006 0x3ac02d8cb8801b) (w 0x340214015803e 0x543a7800b0082 0x40038003094e 0x21b40038013003a))) (q (q (w 0x34417940078002 0x129c016877105ae 0x1e3c00d874f007a 0xdec020800900ba) (w 0x1684409801d089a 0x4003801104ee 0xf5c39540098016 0x164441485a7038a)) (q (w 0x12941bf877102f2 0x14f413b88130916 0x1a2437386871276 0x2dc1cc8aac801b) (w 0x9841b48a210172 0x2abc33782010b26 0x2a5c544800d0f3a 0x11341bd80411562)))))) (q (q (w 0x217429e8813003a 0x4001874f001e 0x1a1444188ad0d06 0x1b9c34386490cca) (w 0x4400480ef0d12 0x1e3c005800704ee 0x33d4000c0050002 0xc00080548007)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  intro h28 h44 h59 h64 h75 h81 h91 h95 h111 h114 h122 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611247 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4083,(R u1 Z3 1),(R u1 Z3 1)⟩,Z943,Z2054,(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨Z183,Z1224,(R u101 Z2307 101),Z3613⟩,⟨Z476,(R u101 (R u65 Z1698 65) 101),Z2479,Z3874⟩,⟨Z692,(R u37 (R Z1888 u5 5) 37),Z2793,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4107,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1018,Z2112,Z3333⟩,⟨Z285,Z1325,Z2345,Z3660⟩,⟨Z501,(R u114 Z1758 114),Z2594,Z3908⟩,⟨Z777,(R u37 Z1913 37),Z2859,Z3999⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4127,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1081 21),Z2161,Z3427⟩,⟨(R (R (R Z352 u69 69) u79 79) u87 87),Z1500,Z2371,Z3752⟩,⟨(R Z586 u28 28),Z1810,Z2656,Z3929⟩,⟨Z793,(R u37 Z1972 37),(R u121 Z2941 121),Z4029⟩⟩,⟨⟨⟨Z158,Z4154,Z158,Z158⟩,(R Z1154 u31 31),Z2253,Z3496⟩,⟨(R u1 Z417 1),Z1544,Z2395,Z3824⟩,⟨(R Z613 u75 75),Z1850,(R Z2698 u124 124),Z3949⟩,⟨Z894,Z2029,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4089,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z971 91),Z2058,Z3304⟩,⟨Z187,(R u121 (R u91 Z1265 91) 121),(R Z2325 u111 111),Z3617⟩,⟨Z484,Z1723,(R Z2484 u111 111),Z3881⟩,⟨Z710,(R u101 Z1892 101),(R u114 Z2797 114),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4111 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1036,(R (R Z2139 u41 41) u44 44),Z3352⟩,⟨Z291,(R Z1337 u122 122),Z2354,Z3666⟩,⟨Z505,Z1771,Z2630,Z3914⟩,⟨Z781,(R u101 Z1934 101),(R Z2885 u64 64),(R Z4011 u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4131,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),(R Z2168 u122 122),Z3434⟩,⟨Z378,Z1507,Z2375,Z3760⟩,⟨(R (R Z590 u28 28) u44 44),Z1817,Z2666,Z3934⟩,⟨Z797,(R u101 Z1996 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4035 u96 96)⟩⟩,⟨⟨⟨Z164,Z4158,Z164,Z164⟩,Z1190,Z2260,Z3514⟩,⟨(R Z455 u75 75),(R (R Z1548 u93 93) u96 96),Z2435,Z3830⟩,⟨Z617,Z1854,(R u101 (R u85 Z2736 85) 101),Z3954⟩,⟨Z920,Z2042,(R (R Z3184 u58 58) u64 64),(R Z4068 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4095,(R u65 Z32 65),(R u65 Z32 65)⟩,Z989,Z2062,Z3321⟩,⟨Z192,Z1305,Z2333,Z3632⟩,⟨Z491,Z1749,(R u114 Z2574 114),Z3898⟩,⟨Z721,(R u101 (R Z1904 u69 69) 101),Z2812,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4117,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1040,Z2144,Z3390⟩,⟨Z305,(R u95 (R u91 Z1368 91) 95),Z2361,Z3694⟩,⟨Z510,Z1791,(R Z2644 u123 123),(R Z3919 u79 79)⟩,⟨Z785,(R u101 Z1938 101),Z2906,Z4020⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4137,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1109 85),(R (R Z2192 u41 41) u44 44),Z3452⟩,⟨Z401,Z1513,Z2379,Z3764⟩,⟨Z604,(R Z1840 u44 44),(R u114 Z2677 114),Z3938⟩,⟨Z821,Z2016,(R (R u59 (R Z3024 u27 27) 59) u63 63),Z4039⟩⟩,⟨⟨⟨Z175,(R Z4165 u124 124),Z175,Z175⟩,Z1196,(R Z2270 u124 124),Z3524⟩,⟨Z465,(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z2459 u64 64),Z3859⟩,⟨Z651,Z1866,Z2753,(R Z3958 u124 124)⟩,⟨(R u114 Z924 114),Z2046,(R Z3205 u122 122),(R Z4073 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4100,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1011 u28 28),(R u121 Z2100 121),Z3326⟩,⟨Z265,(R (R Z1313 u25 25) u58 58),Z2341,Z3653⟩,⟨Z497,Z1753,(R (R u114 Z2589 114) u122 122),Z3904⟩,⟨Z746,(R u37 Z1908 37),Z2838,Z3990⟩⟩,⟨⟨⟨Z87,(R Z4121 u124 124),Z87,Z87⟩,(R u85 Z1064 85),Z2152,Z3417⟩,⟨Z320,(R u91 Z1423 91),Z2367,Z3715⟩,⟨Z519,Z1799,Z2652,(R Z3925 u96 96)⟩,⟨Z789,Z1957,Z2910,Z4024⟩⟩,⟨⟨⟨Z150,Z4149,Z150,Z150⟩,Z1128,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3488⟩,⟨Z405,Z1517,Z2386,Z3817⟩,⟨Z609,Z1845,(R u114 Z2685 114),Z3944⟩,⟨(R (R Z828 u79 79) u96 96),Z2022,(R u127 (R u121 Z3143 121) 127),Z4044⟩⟩,⟨⟨Z179,Z1201,Z2276,Z3566⟩,⟨Z472,Z1659,Z2473,Z3863⟩,⟨Z688,Z1870,(R Z2778 u50 50),(R (R Z3966 u79 79) u96 96)⟩,⟨(R u114 Z928 114),Z2050,(R Z3210 u122 122),(R Z4077 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4084,(R u1 Z5 1),(R u1 Z5 1)⟩,Z946,Z2055,(R u127 Z3292 127)⟩,⟨Z184,(R (R Z1229 u87 87) u96 96),(R u101 Z2310 101),Z3614⟩,⟨Z478,(R u101 (R u65 Z1703 65) 101),Z2480,Z3875⟩,⟨Z694,(R u101 Z1889 101),Z2794,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4108,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1025,Z2117,Z3339⟩,⟨Z287,Z1326,Z2346,Z3661⟩,⟨Z502,Z1760,Z2613,Z3909⟩,⟨Z778,(R u37 Z1915 37),(R Z2880 u64 64),Z4003⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4128,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),(R Z2164 u122 122),Z3428⟩,⟨Z353,Z1501,Z2372,Z3756⟩,⟨(R Z587 u44 44),Z1811,Z2657,Z3930⟩,⟨Z794,(R u101 Z1985 101),(R u121 Z2942 121),Z4030⟩⟩,⟨⟨⟨Z159,Z4155,Z159,Z159⟩,Z1182,Z2254,Z3506⟩,⟨(R u65 Z440 65),Z1545,Z2400,Z3825⟩,⟨(R Z614 u75 75),Z1851,Z2700,Z3950⟩,⟨Z897,Z2030,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4090,(R u65 Z23 65),(R u65 Z23 65)⟩,Z972,Z2059,(R (R Z3316 u96 96) u124 124)⟩,⟨Z188,(R u121 Z1271 121),Z2329,Z3618⟩,⟨Z486,Z1727,(R Z2485 u111 111),Z3895⟩,⟨Z715,(R u101 Z1894 101),(R u114 Z2798 114),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4112,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1037,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3357⟩,⟨Z293,(R Z1338 u122 122),Z2356,Z3668⟩,⟨Z506,Z1773,Z2632,(R Z3915 u124 124)⟩,⟨Z782,(R u101 Z1935 101),Z2888,Z4013⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R Z2169 u122 122),Z3436⟩,⟨Z379,Z1510,Z2376,Z3761⟩,⟨(R (R Z591 u28 28) u44 44),Z1818,Z2667,Z3935⟩,⟨Z814,(R u101 Z1997 101),(R u59 (R u57 Z3001 57) 59),Z4036⟩⟩,⟨⟨⟨Z172,Z4159,Z172,Z172⟩,Z1191,Z2262,Z3515⟩,⟨Z459,(R (R Z1550 u93 93) u96 96),Z2437,Z3832⟩,⟨Z619,Z1863,(R u101 (R u85 Z2742 85) 101),Z3955⟩,⟨Z921,Z2043,Z3192,(R Z4069 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4097 u124 124),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1001,Z2063,Z3322⟩,⟨Z193,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2335,Z3639⟩,⟨Z492,(R u114 Z1750 114),(R u114 Z2583 114),Z3900⟩,⟨Z722,Z1905,Z2813,Z3981⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4118,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1041,Z2147,Z3395⟩,⟨Z308,(R u95 (R u91 Z1372 91) 95),Z2362,Z3708⟩,⟨Z513,Z1796,(R Z2645 u123 123),Z3920⟩,⟨Z786,(R u101 Z1939 101),Z2907,Z4021⟩⟩,⟨⟨⟨Z141,(R Z4138 u124 124),Z141,Z141⟩,(R u85 Z1110 85),(R (R Z2217 u111 111) u123 123),Z3454⟩,⟨Z402,Z1514,Z2380,Z3810⟩,⟨Z606,(R Z1842 u44 44),Z2679,(R Z3940 u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),Z2017,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4040⟩⟩,⟨⟨Z176,Z1197,(R Z2273 u124 124),Z3525⟩,⟨Z469,(R (R Z1630 u31 31) u64 64),(R (R Z2460 u44 44) u64 64),Z3860⟩,⟨(R (R (R Z668 u69 69) u79 79) u93 93),Z1867,Z2767,Z3959⟩,⟨(R u114 Z925 114),Z2047,(R Z3206 u122 122),(R Z4074 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4103,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1013 u28 28),(R u121 Z2102 121),Z3327⟩,⟨(R Z270 u5 5),(R (R Z1314 u28 28) u58 58),Z2342,Z3654⟩,⟨Z498,(R u114 Z1754 114),(R (R u114 Z2591 114) u122 122),Z3905⟩,⟨(R Z747 u31 31),(R u37 Z1909 37),(R u127 Z2840 127),Z3993⟩⟩,⟨⟨⟨Z88,Z4122,Z88,Z88⟩,(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u87 87) u93 93),Z2154,Z3418⟩,⟨(R Z323 u5 5),(R u91 Z1428 91),Z2368,Z3716⟩,⟨Z521,Z1800,Z2653,Z3926⟩,⟨Z790,Z1958,Z2911,Z4025⟩⟩,⟨⟨⟨Z151,Z4150,Z151,Z151⟩,(R u21 Z1130 21),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3489⟩,⟨Z406,Z1518,Z2387,Z3818⟩,⟨Z610,Z1846,(R u114 Z2686 114),(R Z3946 u96 96)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2023,Z3158,Z4045⟩⟩,⟨⟨Z180,Z1202,(R u37 Z2278 37),Z3568⟩,⟨Z473,(R u37 (R u1 Z1666 1) 37),Z2475,Z3864⟩,⟨Z689,(R u37 Z1876 37),(R u114 Z2790 114),(R Z3967 u79 79)⟩,⟨(R u114 Z929 114),Z2051,(R u127 (R u95 Z3241 95) 127),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4085,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z962 u27 27),Z2056,(R u127 Z3293 127)⟩,⟨Z185,(R (R Z1230 u87 87) u96 96),(R u101 Z2311 101),Z3615⟩,⟨Z479,(R u101 (R u65 Z1704 65) 101),(R Z2482 u111 111),Z3876⟩,⟨Z697,(R u101 Z1890 101),Z2795,(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4109,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1027,Z2135,Z3341⟩,⟨Z288,Z1328,Z2348,Z3663⟩,⟨Z503,Z1765,Z2626,Z3911⟩,⟨Z779,(R u101 Z1932 101),(R Z2881 u64 64),Z4006⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4129,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),(R Z2166 u122 122),Z3432⟩,⟨Z366,Z1503,Z2373,Z3758⟩,⟨(R (R Z588 u28 28) u44 44),Z1813,Z2664,Z3931⟩,⟨Z795,(R u101 Z1987 101),(R u121 Z2943 121),(R Z4031 u124 124)⟩⟩,⟨⟨⟨Z160,(R Z4156 u124 124),Z160,Z160⟩,Z1187,Z2256,Z3510⟩,⟨(R u65 Z441 65),Z1546,(R Z2403 u63 63),Z3828⟩,⟨(R Z615 u75 75),Z1852,(R u37 (R u21 Z2710 21) 37),Z3951⟩,⟨(R Z906 u50 50),Z2031,(R (R Z3182 u61 61) u64 64),(R Z4066 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4092,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z982 91),Z2060,Z3317⟩,⟨Z189,(R u121 (R u91 Z1277 91) 121),Z2330,Z3619⟩,⟨Z488,(R Z1735 u50 50),(R Z2486 u111 111),Z3896⟩,⟨Z718,(R u101 Z1895 101),Z2803,(R Z3977 u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4114,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1038,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3372⟩,⟨(R Z296 u69 69),(R Z1339 u122 122),Z2358,Z3670⟩,⟨Z507,Z1774,(R Z2641 u123 123),Z3916⟩,⟨Z783,(R u101 Z1936 101),Z2899,Z4017⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),Z2170,Z3437⟩,⟨Z388,Z1511,Z2377,Z3762⟩,⟨Z602,Z1830,(R u114 Z2674 114),Z3936⟩,⟨Z816,(R u101 Z2000 101),(R u59 (R u57 Z3002 57) 59),Z4037⟩⟩,⟨⟨⟨Z173,(R Z4162 u124 124),Z173,Z173⟩,Z1193,Z2264,Z3517⟩,⟨Z462,Z1620,(R (R Z2456 u44 44) u64 64),Z3854⟩,⟨Z621,Z1864,(R u101 (R u85 Z2745 85) 101),Z3956⟩,⟨(R u114 Z922 114),Z2044,Z3199,(R Z4070 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4098 u124 124),Z35,Z35⟩,Z1002,(R u121 Z2093 121),Z3323⟩,⟨Z261,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2339,Z3641⟩,⟨Z495,Z1751,(R u114 Z2586 114),Z3901⟩,⟨Z723,(R u37 Z1906 37),(R Z2832 u63 63),Z3983⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1052 21),Z2148,Z3399⟩,⟨Z309,(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2365,Z3710⟩,⟨Z516,Z1797,(R Z2646 u123 123),Z3922⟩,⟨Z787,(R u101 Z1940 101),Z2908,Z4022⟩⟩,⟨⟨⟨Z147,Z4139,Z147,Z147⟩,(R u85 Z1111 85),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3458⟩,⟨Z403,Z1515,Z2381,Z3813⟩,⟨Z607,(R Z1843 u44 44),Z2680,Z3941⟩,⟨(R (R Z826 u79 79) u96 96),Z2019,(R u127 (R u121 Z3132 121) 127),Z4041⟩⟩,⟨⟨Z177,Z1199,(R Z2274 u124 124),Z3536⟩,⟨Z470,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z2461 u44 44) u64 64),Z3861⟩,⟨(R (R (R Z670 u69 69) u79 79) u93 93),Z1868,Z2768,(R Z3963 u79 79)⟩,⟨Z926,Z2048,(R Z3207 u122 122),(R Z4075 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4104,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1014 u28 28),(R u121 Z2106 121),Z3328⟩,⟨(R Z272 u5 5),Z1316,Z2343,Z3656⟩,⟨Z499,(R u114 Z1755 114),(R (R u114 Z2592 114) u122 122),Z3906⟩,⟨(R Z748 u31 31),(R u37 Z1910 37),(R u127 Z2849 127),Z3995⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4124,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,Z2156,Z3420⟩,⟨Z333,Z1434,Z2369,Z3746⟩,⟨(R Z538 u27 27),Z1801,Z2654,Z3927⟩,⟨Z791,(R u37 Z1960 37),(R u121 Z2939 121),Z4027⟩⟩,⟨⟨⟨Z155,(R Z4151 u124 124),Z155,Z155⟩,(R u21 Z1132 21),Z2250,Z3491⟩,⟨(R u1 Z408 1),Z1519,Z2389,Z3820⟩,⟨Z611,Z1848,(R u114 Z2689 114),Z3947⟩,⟨(R u21 (R u1 Z842 1) 21),Z2025,Z3178,Z4046⟩⟩,⟨⟨Z181,Z1220,(R u37 Z2285 37),Z3569⟩,⟨Z474,(R u37 (R u1 Z1672 1) 37),Z2476,Z3866⟩,⟨Z690,(R u37 Z1879 37),(R u114 Z2791 114),(R Z3968 u79 79)⟩,⟨(R Z930 u81 81),Z2052,(R u127 (R u95 Z3246 95) 127),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4086,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z970 91),Z2057,(R u127 Z3298 127)⟩,⟨Z186,(R (R Z1233 u87 87) u96 96),(R u101 Z2322 101),Z3616⟩,⟨Z481,Z1712,(R Z2483 u111 111),Z3879⟩,⟨Z709,(R u101 Z1891 101),(R u114 Z2796 114),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4110,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1029,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3351⟩,⟨Z289,(R Z1336 u122 122),Z2353,Z3665⟩,⟨Z504,Z1770,Z2627,Z3913⟩,⟨Z780,(R u101 Z1933 101),(R Z2884 u64 64),Z4009⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4130 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R Z2167 u122 122),Z3433⟩,⟨Z374,Z1504,Z2374,Z3759⟩,⟨(R (R Z589 u28 28) u44 44),Z1814,Z2665,Z3933⟩,⟨Z796,(R u101 Z1988 101),(R u121 Z2944 121),Z4032⟩⟩,⟨⟨⟨Z161,(R Z4157 u124 124),Z161,Z161⟩,Z1189,Z2258,Z3512⟩,⟨(R u65 Z449 65),(R (R Z1547 u93 93) u96 96),(R Z2408 u63 63),Z3829⟩,⟨(R Z616 u75 75),Z1853,(R u37 (R u21 Z2716 21) 37),Z3952⟩,⟨(R Z908 u50 50),Z2034,(R (R Z3183 u58 58) u61 61),(R Z4067 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z985 u81 81) u87 87),Z2061,Z3318⟩,⟨Z191,Z1288,Z2332,Z3620⟩,⟨Z489,(R Z1737 u50 50),(R u121 (R u114 Z2516 114) 121),(R Z3897 u79 79)⟩,⟨Z719,(R u101 Z1898 101),Z2806,(R (R Z3978 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4115,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1039,(R (R Z2142 u41 41) u58 58),Z3388⟩,⟨(R Z298 u69 69),(R Z1340 u122 122),Z2359,Z3689⟩,⟨Z509,Z1775,(R Z2642 u123 123),Z3918⟩,⟨Z784,(R u101 Z1937 101),Z2905,(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4136,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),Z2188,Z3439⟩,⟨Z400,Z1512,Z2378,Z3763⟩,⟨Z603,(R Z1839 u44 44),(R u114 Z2676 114),(R Z3937 u124 124)⟩,⟨Z818,Z2011,(R u59 (R u57 Z3013 57) 59),Z4038⟩⟩,⟨⟨⟨Z174,Z4163,Z174,Z174⟩,Z1195,Z2267,Z3521⟩,⟨Z463,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2458 u44 44) u64 64),Z3856⟩,⟨Z622,Z1865,(R u101 (R u85 Z2746 85) 101),Z3957⟩,⟨Z923,Z2045,Z3204,(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4099,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1008,(R u121 Z2096 121),Z3325⟩,⟨Z262,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2340,Z3651⟩,⟨Z496,(R u114 Z1752 114),(R (R u114 Z2588 114) u122 122),(R Z3903 u96 96)⟩,⟨Z737,(R u37 Z1907 37),(R u127 Z2837 127),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4120,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2150,Z3412⟩,⟨Z317,(R u91 Z1422 91),Z2366,Z3713⟩,⟨Z517,Z1798,Z2647,Z3923⟩,⟨Z788,(R u101 Z1941 101),Z2909,Z4023⟩⟩,⟨⟨⟨Z149,Z4148,Z149,Z149⟩,(R u85 Z1112 85),(R (R Z2220 u75 75) u123 123),Z3467⟩,⟨Z404,Z1516,Z2383,Z3816⟩,⟨Z608,(R Z1844 u44 44),Z2683,Z3943⟩,⟨(R (R Z827 u79 79) u96 96),Z2021,(R u121 Z3137 121),Z4043⟩⟩,⟨⟨Z178,Z1200,(R Z2275 u124 124),Z3564⟩,⟨Z471,(R (R Z1632 u28 28) u64 64),Z2472,Z3862⟩,⟨Z671,Z1869,(R Z2776 u50 50),(R Z3964 u79 79)⟩,⟨(R u114 Z927 114),Z2049,(R Z3209 u122 122),(R (R Z4076 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4105,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1015 u28 28),(R u121 Z2109 121),Z3331⟩,⟨Z284,Z1322,Z2344,Z3658⟩,⟨Z500,(R u114 Z1757 114),(R (R u114 Z2593 114) u122 122),Z3907⟩,⟨(R Z749 u31 31),(R u37 Z1911 37),(R Z2855 u87 87),Z3997⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4126,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1077 21),Z2158,Z3424⟩,⟨(R (R (R Z350 u69 69) u79 79) u87 87),(R (R Z1446 u96 96) u124 124),Z2370,Z3747⟩,⟨Z565,Z1808,Z2655,Z3928⟩,⟨Z792,(R u37 Z1970 37),(R u121 Z2940 121),Z4028⟩⟩,⟨⟨⟨Z156,Z4152,Z156,Z156⟩,(R u21 Z1142 21),Z2251,Z3495⟩,⟨(R u1 Z411 1),Z1543,Z2391,Z3823⟩,⟨(R Z612 u75 75),Z1849,Z2692,Z3948⟩,⟨Z883,Z2028,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4047 u124 124)⟩⟩,⟨⟨Z182,Z1221,(R u37 Z2291 37),Z3570⟩,⟨Z475,(R u101 (R u65 Z1692 65) 101),Z2478,Z3868⟩,⟨Z691,(R u37 Z1885 37),(R u114 Z2792 114),(R Z3969 u79 79)⟩,⟨Z936,Z2053,(R u127 (R u95 Z3252 95) 127),Z4082⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
