import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2740890 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131952670539816) (lf 57349) (lf 57349)) (lf 128105521160357) (lf 6376005711) (lf 1720444884026638398)) (node (node (lf 95117487743109) (lf 16107044950) (lf 95117487743109) (lf 95117487743109)) (lf 62125695639569) (lf 16980353181) (lf 3211559)) (node (lf 30238247673863) (lf 1126004372998078618) (lf 66528037642341) (lf 3539297)) (node (lf 105563922088092) (lf 1630403) (lf 1974385) (lf 786456))) (node (node (node (lf 2483134469) (lf 138550545711156) (lf 2483134469) (lf 2483134469)) (lf 1925307) (lf 62128917192781) (lf 141304291786944)) (node (node (lf 783713206245908614) (lf 15301804132) (lf 783713206245908614) (lf 783713206245908614)) (lf 132503030800529) (lf 69825364418591) (lf 3326257)) (node (lf 153933305774088) (lf 69823350956091) (lf 893035) (lf 3252619)) (node (lf 125906229469349) (lf 13893165191) (lf 141303419347177) (lf 10469687324))) (node (node (node (lf 2617368583) (lf 13087801408) (lf 2617368583) (lf 2617368583)) (lf 15906218125) (lf 14832787605) (lf 3383707)) (node (node (lf 7674638256168252833928) (lf 17047576702) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101716973625493) (lf 130307497681061) (lf 3408193)) (node (lf 1286173) (lf 106115691372703) (lf 139104396091597) (lf 3506559)) (node (lf 88858040197222780681601030) (lf 647245) (lf 1728691) (lf 125354929586206))) (node (node (node (lf 13745036271623) (lf 15302418532) (lf 13745036271623) (lf 13745036271623)) (lf 16040452263) (lf 14967087323) (lf 3473689)) (node (lf 29138736029701) (lf 855785096552431766) (lf 13208364209916567142438) (lf 3178833)) (node (lf 10551960982613777399830) (lf 175926223028284) (lf 110621361578709332567638062) (lf 9664552976)) (node (lf 1035927981128999046) (lf 7315529805) (lf 2072701) (lf 1925155)))) (node (node (node (node (lf 1106053) (lf 100067638165556) (lf 1106053) (lf 1106053)) (lf 8560118009301034123428) (lf 7449862223) (lf 140204578824383)) (node (node (lf 918828891648401540) (lf 15301640288) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318524493969) (lf 53332690034775) (lf 3375401)) (node (lf 47832447049751) (lf 33539064504349) (lf 132506789404901) (lf 3539303)) (node (lf 319523) (lf 1679557) (lf 62129722499121) (lf 1925144))) (node (node (node (lf 10000343173) (lf 13087719478) (lf 10000343173) (lf 10000343173)) (lf 4094042157) (lf 12396716465226540220432) (lf 3195139)) (node (node (lf 10035389090457605750796) (lf 15772467302) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 8855301943827497320592) (lf 122610177917086) (lf 3522869)) (node (lf 10404369013426501148690) (lf 35738356146207) (lf 1925347) (lf 3473785)) (node (lf 125906229436549) (lf 1630405) (lf 141303419314353) (lf 10469859356))) (node (node (node (lf 9597689991) (lf 126456722931776) (lf 9597689991) (lf 9597689991)) (lf 4228259887) (lf 1613973) (lf 3326217)) (node (node (lf 1234000593027235859) (lf 16912449656) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 99517749035156) (lf 1062977070778040484) (lf 3522881)) (node (lf 51131384569869) (lf 140200686117023) (lf 139104127393965) (lf 86871082516496)) (node (lf 96218610196615) (lf 1695949) (lf 991285) (lf 131951999451166))) (node (node (node (lf 22541666230281) (lf 16107724912) (lf 22541666230281) (lf 22541666230281)) (lf 8781505959783715618958) (lf 1810525) (lf 3326235)) (node (lf 99516339626117) (lf 106115288719529) (lf 1071984270166999238) (lf 3473751)) (node (lf 122606352326811) (lf 141300197744801) (lf 132507192058031) (lf 138548129792016)) (node (lf 57727649128487) (lf 14832771277) (lf 139105067180253) (lf 17046683683)))) (node (node (node (node (lf 1597575) (lf 12080300084) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 16040714439) (lf 1153061708313116862)) (node (node (lf 9961593105864873598982) (lf 16107044960) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 106114751766697) (lf 69825498701911) (lf 3522857)) (node (lf 86871553228934) (lf 68723839311917) (lf 132506789404841) (lf 3285391)) (node (lf 29139809902597) (lf 15369543813) (lf 13577312605488510795824) (lf 17046683672))) (node (node (node (lf 11074183301) (lf 126456051843126) (lf 11074183301) (lf 11074183301)) (lf 4094009357) (lf 16174948557) (lf 3293443)) (node (node (lf 97317584773263) (lf 139653412798566) (lf 97317584773263) (lf 97317584773263)) (lf 12550856883) (lf 1585320401457348688) (lf 3506487)) (node (lf 102814874558611) (lf 69823216705567) (lf 62129722662989) (lf 3219847)) (node (lf 1026919682631049348) (lf 15637995657) (lf 9445818464107209818288) (lf 139648446742556))) (node (node (node (lf 10134610055) (lf 12885884992) (lf 10134610055) (lf 10134610055)) (lf 4228243471) (lf 188022797295686) (lf 3293455)) (node (lf 10403111059) (lf 170428463505430) (lf 1892455) (lf 3293511)) (node (lf 10478164998020038557708) (lf 105015642808479) (lf 69826572574823) (lf 100065222246416)) (node (lf 127004935774343) (lf 1695939) (lf 25233924200) (lf 11274616867))) (node (node (node (lf 11342520455) (lf 16913031292) (lf 11342520455) (lf 11342520455)) (lf 35737416622097) (lf 53332555702301) (lf 3359007)) (node (lf 810733704834072708) (lf 105565532897448) (lf 1071983720075411622) (lf 3277149)) (node (lf 8191210140627843104910) (lf 1153027620231119024) (lf 140203773452495) (lf 286744)) (node (lf 10920940892388331929636) (lf 15906480325) (lf 140754468946140) (lf 11274838056)))) (node (node (node (node (lf 872488965) (lf 12080472116) (lf 872488965) (lf 872488965)) (lf 1532077) (lf 16040714383) (lf 141304358904001)) (node (node (lf 113810124972175) (lf 126459138850916) (lf 113810124972175) (lf 113810124972175)) (lf 132504104607917) (lf 69825498701855) (lf 3260715)) (node (lf 13745439023113) (lf 95509714816837451367415836) (lf 15638241449) (lf 3441009)) (node (lf 88255274414894044026257412) (lf 56630687948871) (lf 132507192107217) (lf 100066027552796))) (node (node (node (lf 1006706695) (lf 12214796342) (lf 1006706695) (lf 1006706695)) (lf 11879686285) (lf 1728659) (lf 3482023)) (node (node (lf 7674566190327676371080) (lf 1925240) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33538661720085) (lf 15504023779) (lf 3277119)) (node (lf 120409073901723) (lf 106115691405495) (lf 110016824868412175078228012) (lf 3539325)) (node (lf 56628540153895) (lf 1908945) (lf 2056403) (lf 105563719991326))) (node (node (node (lf 13355901063) (lf 1597526) (lf 13355901063) (lf 13355901063)) (lf 12819243183) (lf 1540282755446259734) (lf 3277077)) (node (lf 15944596496403) (lf 101717107859607) (lf 61029808136231) (lf 3244363)) (node (lf 990879889489084556) (lf 9371810785588751483038) (lf 69826572574767) (lf 9664380944)) (node (lf 127005875298439) (lf 1925339) (lf 17114816731) (lf 704547))) (node (node (node (lf 756683911430455428) (lf 15301640278) (lf 756683911430455428) (lf 756683911430455428)) (lf 35737416605713) (lf 14832853149) (lf 3227941)) (node (lf 47830433718291) (lf 4094124059) (lf 57731273498665) (lf 3440993)) (node (lf 106113677910173) (lf 1597507) (lf 9372026984762366017710) (lf 12885426200)) (node (lf 101716168335525) (lf 15906480269) (lf 69826438225983) (lf 125355600674856))))) (node (node (node (node (node (lf 155653) (lf 11275272232) (lf 155653) (lf 155653)) (lf 101716705222793) (lf 7449747535) (lf 141304358887647)) (node (node (lf 95118293082253) (lf 983126) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446929) (lf 139103053652125) (lf 3227943)) (node (lf 47830433718279) (lf 35738222026805) (lf 62129454227497) (lf 3359079)) (node (lf 105563922088080) (lf 1728707) (lf 62129856946257) (lf 15301640216))) (node (node (node (lf 2483200005) (lf 139650057355316) (lf 2483200005) (lf 2483200005)) (lf 128655344124076) (lf 53331750395921) (lf 141304157569216)) (node (node (lf 927837191354310790) (lf 138553766936676) (lf 927837191354310790) (lf 927837191354310790)) (lf 132504104607889) (lf 140202699612319) (lf 3375413)) (node (lf 1269787) (lf 35738356211759) (lf 909419) (lf 3375481)) (node (lf 125905424130181) (lf 15503777927) (lf 141303419347153) (lf 10469769244))) (node (node (node (lf 2617434119) (lf 12885606464) (lf 2617434119) (lf 2617434119)) (lf 1062946280693858444) (lf 14161584277) (lf 3178761)) (node (node (lf 1204243) (lf 16107110512) (lf 1204243) (lf 1204243)) (lf 101167217918116) (lf 130307766132901) (lf 3440961)) (node (lf 33537050976269) (lf 140200686117047) (lf 139104396091565) (lf 3539327)) (node (lf 88859811084653856798556166) (lf 745549) (lf 137454121795762) (lf 126454441230366))) (node (node (node (lf 22541666164743) (lf 15435874371) (lf 22541666164743) (lf 22541666164743)) (lf 12819226767) (lf 16846135515) (lf 3490073)) (node (lf 10182836931262867980292) (lf 855784546461073558) (lf 1612349146650951718) (lf 3211601)) (node (lf 10551960982613777367054) (lf 175926223028272) (lf 110621361574202983892762670) (lf 15771762704)) (node (lf 1035927981531652230) (lf 7315628109) (lf 1711436585126035516) (lf 16107044899)))) (node (node (node (node (lf 1204357) (lf 105565196386356) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 14966989007) (lf 1153061709118554334)) (node (node (lf 918828892453732493) (lf 15435874400) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030849705) (lf 69825498701915) (lf 3424553)) (node (lf 47832446984199) (lf 35738221977645) (lf 15638257893) (lf 3309933)) (node (lf 1351717) (lf 15369609413) (lf 62129454063665) (lf 16107044888))) (node (node (node (lf 11074084997) (lf 12214517814) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 16174948559) (lf 3227907)) (node (node (lf 10035389090457605750792) (lf 131956831289446) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12282405043) (lf 139652943790238) (lf 3359031)) (node (lf 87421711769747) (lf 69823350956079) (lf 2056427) (lf 3506553)) (node (lf 810742502202318980) (lf 13356277897) (lf 9445818464107210014928) (lf 131951865233436))) (node (node (node (lf 10134560903) (lf 12885778496) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 14832672917) (lf 3178765)) (node (node (lf 10134659219) (lf 17046683768) (lf 10134659219) (lf 10134659219)) (lf 101167217803412) (lf 1044961022799544484) (lf 3547567)) (node (lf 10478020865789331144716) (lf 105015911309471) (lf 8855504637150434525356) (lf 9663963152)) (node (lf 127005338443943) (lf 1679555) (lf 1024101) (lf 10604183582))) (node (node (node (lf 9739988966106397196292) (lf 983107) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1450033) (lf 68725987057755) (lf 3391773)) (node (lf 10537312389) (lf 106115288703145) (lf 1071984270166999206) (lf 3490135)) (node (lf 122606352326807) (lf 141300197695665) (lf 140203907735759) (lf 139647641436176)) (node (lf 57727112241161) (lf 15906513101) (lf 141304224653533) (lf 98967321215016)))) (node (node (node (node (lf 1597587) (lf 12080382004) (lf 1597587) (lf 1597587)) (lf 385069) (lf 13893165199) (lf 1148555359906676926)) (node (node (lf 87420906365063) (lf 983136) (lf 87420906365063) (lf 87420906365063)) (lf 97318390276241) (lf 53332690001951) (lf 3162411)) (node (lf 100066162565266) (lf 68723839311901) (lf 15638257833) (lf 3309935)) (node (lf 55528894308389) (lf 15369609413) (lf 13577312605488242360368) (lf 86871887822876))) (node (node (node (lf 13221798021) (lf 12214689846) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 14027432081) (lf 3326211)) (node (node (lf 97316510998665) (lf 16107044971) (lf 97316510998665) (lf 97316510998665)) (lf 12282388627) (lf 193520556818524) (lf 3522871)) (node (lf 120409073885339) (lf 69823216672815) (lf 62129722662957) (lf 3375485)) (node (lf 1368103) (lf 1712325) (lf 9445818464106941382832) (lf 92369580261406))) (node (node (node (lf 11208351879) (lf 138551351017536) (lf 11208351879) (lf 11208351879)) (lf 7449600047) (lf 188022797295638) (lf 3457297)) (node (lf 14161207443) (lf 170427993604118) (lf 61029942616135) (lf 3342663)) (node (lf 88521223397525) (lf 140200551833775) (lf 62129856897103) (lf 105562780467216)) (node (lf 100617059360903) (lf 1794255) (lf 17114833147) (lf 12080021539))) (node (node (node (lf 9731907717) (lf 17046683715) (lf 9731907717) (lf 9731907717)) (lf 62126769446959) (lf 68725987057693) (lf 3490079)) (node (lf 1237015) (lf 105565532881064) (lf 1908841) (lf 3318163)) (node (lf 8191210140627843072142) (lf 1153027620231119008) (lf 140203773452463) (lf 11274616856)) (node (lf 10920940888539839889416) (lf 13758931085) (lf 139105000063196) (lf 13087604776)))) (node (node (node (node (lf 1409359877) (lf 15772057652) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 8781650092566125265038) (lf 141304224686273)) (node (node (lf 113811198713999) (lf 15301697636) (lf 113811198713999) (lf 113811198713999)) (lf 132503030833297) (lf 69825364451415) (lf 3309867)) (node (lf 153933305790484) (lf 1564735) (lf 16175145129) (lf 3457393)) (node (lf 99517413531813) (lf 56630687883271) (lf 132507192107185) (lf 105563585773596))) (node (node (node (lf 1543577607) (lf 138550679928886) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 1810643) (lf 3514795)) (node (node (lf 7674638247921714299016) (lf 16912449643) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136010772) (lf 1053968771944571074) (lf 3326271)) (node (lf 981871590655615122) (lf 106115691405471) (lf 139104396091621) (lf 3359103)) (node (lf 56627600613383) (lf 1712265) (lf 2056371) (lf 10603749406))) (node (node (node (lf 13356032135) (lf 786499) (lf 13356032135) (lf 13356032135)) (lf 16040468655) (lf 1794139) (lf 3375385)) (node (lf 29138736029715) (lf 855785096552530086) (lf 1612349146718330950) (lf 3260747)) (node (lf 990878240020267148) (lf 9371806279240076607646) (lf 69826438291535) (lf 9664462864)) (node (lf 819750800968704134) (lf 1053962173398220994) (lf 17114816699) (lf 786467))) (node (node (node (lf 1155085) (lf 15435874390) (lf 1155085) (lf 1155085)) (lf 62126769446957) (lf 139103053766813) (lf 3309861)) (node (lf 17044108140551) (lf 4228341787) (lf 66528037642343) (lf 3473761)) (node (lf 106113677910161) (lf 565315) (lf 8855513644349823500462) (lf 548888)) (node (lf 128104984289447) (lf 8707854109071898083468) (lf 210015244632158) (lf 126455112319016))))) (node (node (node (node (node (lf 155655) (lf 138549740404776) (lf 155655) (lf 155655)) (lf 128105521225897) (lf 6375989319) (lf 141304358887615)) (node (node (lf 112710479126669) (lf 16912449622) (lf 112710479126669) (lf 112710479126669)) (lf 91882494582086001678942224) (lf 1135028616763637916) (lf 3309863)) (node (lf 47832447000599) (lf 35738222026781) (lf 66527500738601) (lf 3424615)) (node (lf 105563922071696) (lf 1859779) (lf 62129856913489) (lf 15435874328))) (node (node (node (lf 78582687194285503361908741) (lf 105565330604086) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1417261) (lf 62128917192721) (lf 3162371)) (node (node (lf 1187857) (lf 139653278580836) (lf 1187857) (lf 1187857)) (lf 7084346957107568115856) (lf 140202699514015) (lf 3391797)) (node (lf 50029859676187) (lf 35738356211743) (lf 1941739) (lf 3424633)) (node (lf 99517413499013) (lf 127007486173319) (lf 141303419347121) (lf 125354795368476))) (node (node (node (lf 4764917767) (lf 12885688384) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 1810629) (lf 3211529)) (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 101167217918100) (lf 130307497435301) (lf 3473729)) (node (lf 51129237020685) (lf 106115691307167) (lf 139104127590605) (lf 9663873040)) (node (lf 88859811120685952352403462) (lf 745551) (lf 1024121) (lf 10604077086))) (node (node (node (lf 13745036271621) (lf 1925187) (lf 13745036271621) (lf 13745036271621)) (lf 16040583343) (lf 14832853147) (lf 3522841)) (node (lf 10537312403) (lf 106115288719541) (lf 131407277777063) (lf 3359063)) (node (lf 88521357615255) (lf 175926223011888) (lf 140203907735783) (lf 131951059927056)) (node (lf 1384489) (lf 6241755149) (lf 141304224768237) (lf 983075)))) (node (node (node (node (lf 1597573) (lf 12080144436) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 16040730831) (lf 1153061709118554302)) (node (node (lf 918828892453707908) (lf 876640) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783057) (lf 53332690034719) (lf 3457321)) (node (lf 100615985488019) (lf 35738221977629) (lf 128108608659625) (lf 3342701)) (node (lf 29140078370853) (lf 1876165) (lf 13577312605488510992464) (lf 983064))) (node (node (node (lf 11074117765) (lf 12214599734) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 14027448465) (lf 3252619)) (node (node (lf 10035389090457605734408) (lf 15436021862) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12550840499) (lf 139652943691934) (lf 3424567)) (node (lf 102815008792731) (lf 69823350956063) (lf 1941613) (lf 3539321)) (node (lf 1026915284316102788) (lf 1908935) (lf 9445818464107210014896) (lf 10469965852))) (node (node (node (lf 11208302727) (lf 15772155968) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 120960373522580) (lf 3244301)) (node (node (lf 10403094675) (lf 139654889193596) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 1062975421309026468) (lf 3195205)) (node (lf 10478164998020038606868) (lf 140200551866551) (lf 9298240007368015970476) (lf 92368640737296)) (node (lf 100616656707719) (lf 1794253) (lf 1024053) (lf 138549069316126))) (node (node (node (lf 9740061023700435124228) (lf 1597560) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416622121) (lf 53332555816989) (lf 3490077)) (node (lf 12147990677) (lf 105565532897460) (lf 1044962122311188646) (lf 3539287)) (node (lf 7010483411371519295630) (lf 141300197695649) (lf 140203907735727) (lf 10469212184)) (node (lf 57727649128457) (lf 14027432077) (lf 1153060609606910172) (lf 100066832859176)))) (node (node (node (node (lf 106662426886276) (lf 125356405981236) (lf 106662426886276) (lf 106662426886276)) (lf 10994736881380318609442) (lf 16040845519) (lf 141304359002353)) (node (node (lf 113809185431687) (lf 16912449632) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833321) (lf 69825498701903) (lf 3195179)) (node (lf 100065692762246) (lf 33538661785629) (lf 16175145189) (lf 3342703)) (node (lf 55528088969221) (lf 15369543813) (lf 13577312604388730732592) (lf 92369446043676))) (node (node (node (lf 7231862348606289805445) (lf 15772074038) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315234829) (lf 16174948497) (lf 3350935)) (node (node (lf 97317584773257) (lf 16108052592) (lf 97317584773257) (lf 97317584773257)) (lf 837769598330101906) (lf 193520556818512) (lf 3277117)) (node (lf 102815008776339) (lf 69823216672799) (lf 68727060930637) (lf 3391869)) (node (lf 56628003282983) (lf 1908933) (lf 9445818463007429755056) (lf 98966650126366))) (node (node (node (lf 13355835527) (lf 139650862661696) (lf 13355835527) (lf 13355835527)) (lf 7449468943) (lf 188022327394326) (lf 3522833)) (node (lf 7748434236364146507923) (lf 1396149973036613654) (lf 61029942616103) (lf 3162443)) (node (lf 720662262378037388) (lf 140200551833759) (lf 62129856897071) (lf 9664225296)) (node (lf 127005875364007) (lf 1925327) (lf 16980599003) (lf 12214255651))) (node (node (node (lf 11342520453) (lf 17047249022) (lf 11342520453) (lf 11342520453)) (lf 35737416605737) (lf 12839492372788972978204) (lf 3522847)) (node (lf 17044108140563) (lf 1531963) (lf 62129454243941) (lf 3375457)) (node (lf 8191210140077751713934) (lf 1153027620231053472) (lf 131407143362735) (lf 12080021528)) (node (lf 10920940892388331929608) (lf 15906611405) (lf 140754468831452) (lf 11274993704)))) (node (node (node (node (lf 2483101701) (lf 131953475846196) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 1712209) (lf 141304291885296)) (node (node (lf 113810124955783) (lf 15772450916) (lf 113810124955783) (lf 113810124955783)) (lf 106114751733905) (lf 52232909938719) (lf 3326251)) (node (lf 1261021641035644936) (lf 35738356244535) (lf 1080992019110461608) (lf 3482023)) (node (lf 125905692598437) (lf 12027736546106338197510) (lf 141303419363537) (lf 10469531676))) (node (node (node (lf 2617319431) (lf 139650191573046) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 1728709) (lf 3522821)) (node (node (lf 7674638256168252850316) (lf 16913358972) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101716973740197) (lf 1876069) (lf 3350935)) (node (lf 981886983818403986) (lf 140200686117051) (lf 132507057823949) (lf 3383707)) (node (lf 56628540203047) (lf 1908873) (lf 1859795) (lf 10603905054))) (node (node (node (lf 7305658333200028598407) (lf 1597536) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819226791) (lf 6376104027) (lf 3408153)) (node (lf 15944596496389) (lf 855785096552530070) (lf 1612349146718330918) (lf 3293515)) (node (lf 990879889489035404) (lf 1581121) (lf 69826438291503) (lf 125353990062096)) (node (lf 1035927981531660455) (lf 1679437) (lf 16846119099) (lf 15301640227))) (node (node (node (lf 9887797121270329483268) (lf 876630) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416572945) (lf 16980353229) (lf 3326245)) (node (lf 30238650343447) (lf 12550824091) (lf 62129454243881) (lf 3490145)) (node (lf 106113677893777) (lf 581699) (lf 9372026984762365821102) (lf 1597464)) (node (lf 101716705222821) (lf 1695823) (lf 210015244632126) (lf 11275165736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139649252048936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 7449731143) (lf 141304358756543)) (node (node (lf 112710479093893) (lf 17046683734) (lf 112710479093893) (lf 112710479093893)) (lf 106114751783081) (lf 1826911) (lf 3326247)) (node (lf 47832446984211) (lf 68723839311931) (lf 66528037642281) (lf 3457383)) (node (lf 303139) (lf 1459221259950268482) (lf 62129856716849) (lf 876568))) (node (node (node (lf 9463472261) (lf 12214362166) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 12396644407632502292496) (lf 3187075)) (node (node (lf 44533509398537) (lf 15435915366) (lf 44533509398537) (lf 44533509398537)) (lf 8855301943827497320616) (lf 139652943790286) (lf 3506485)) (node (lf 10404369013426501156891) (lf 69823350956087) (lf 1958123) (lf 3449251)) (node (lf 125906229502117) (lf 1035941177349128326) (lf 132507057660081) (lf 126454307012636))) (node (node (node (lf 4765048839) (lf 125357211287616) (lf 4765048839) (lf 4765048839)) (lf 3288719399) (lf 1810581) (lf 3227913)) (node (node (lf 1812111379) (lf 139654083887216) (lf 1812111379) (lf 1812111379)) (lf 828761849185206420) (lf 1062977070778040516) (lf 3506497)) (node (lf 51131384569877) (lf 140200686117039) (lf 139104127590573) (lf 85771570872336)) (node (lf 100617059377319) (lf 12175328519692063703106) (lf 991333) (lf 15771877406))) (node (node (node (lf 22541666164741) (lf 16107044931) (lf 22541666164741) (lf 22541666164741)) (lf 16040452239) (lf 9224371956933029675162) (lf 3293467)) (node (lf 12147925139) (lf 101717107974313) (lf 131407143297191) (lf 3424599)) (node (lf 105014166282395) (lf 141300197744817) (lf 132507192058063) (lf 9664659472)) (node (lf 26940786663433) (lf 7315496973) (lf 141304224768221) (lf 16912449571)))) (node (node (node (node (lf 1204359) (lf 13087703092) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 14966972615) (lf 1153061709118423230)) (node (node (lf 1171471) (lf 1925216) (lf 1171471) (lf 1171471)) (lf 132504104607919) (lf 53332690001999) (lf 3506473)) (node (lf 100615985488007) (lf 35738221912093) (lf 16175145191) (lf 3244399)) (node (lf 55528357437477) (lf 1613957) (lf 13577312605488510992432) (lf 16912449560))) (node (node (node (lf 13221601413) (lf 125356540198966) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 132505178595473) (lf 3260675)) (node (node (lf 88520417992845) (lf 138553901154406) (lf 88520417992845) (lf 88520417992845)) (lf 12148170899) (lf 53332690051153) (lf 3473719)) (node (lf 120407194837147) (lf 69823216705591) (lf 68727060930661) (lf 3187075)) (node (lf 1026919682362613892) (lf 1630345) (lf 8892402629997261095088) (lf 138548935098396))) (node (node (node (lf 13355786375) (lf 131954281152576) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 52232641372183) (lf 3326221)) (node (lf 14161191059) (lf 170428463505446) (lf 1062977070777794724) (lf 3227975)) (node (lf 10478164998020038606860) (lf 140200551866527) (lf 1957999) (lf 98965710602256)) (node (lf 127005875314855) (lf 1925325) (lf 827445) (lf 139648580960286))) (node (node (node (lf 9731907719) (lf 16912449603) (lf 9731907719) (lf 9731907719)) (lf 62125695688745) (lf 68725987057741) (lf 3522845)) (node (lf 12147925125) (lf 101717040857256) (lf 1071984270166769830) (lf 3178845)) (node (lf 8191210140627843104918) (lf 869299194036617376) (lf 132507191861423) (lf 10603446296)) (node (lf 10920688686960707141640) (lf 14832738501) (lf 140754468946156) (lf 105564391079976)))) (node (node (node (node (lf 1089541) (lf 126455917625396) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 14966972559) (lf 141304359002305)) (node (node (lf 96217938927759) (lf 17046683744) (lf 96217938927759) (lf 96217938927759)) (lf 106114751766673) (lf 53332689936415) (lf 3244331)) (node (lf 100066162565254) (lf 95509714830349899919622172) (lf 132506789388457) (lf 3375473)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 141303419363565) (lf 98966515908636))) (node (node (node (lf 1105927) (lf 131953610063926) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 1794259) (lf 3449251)) (node (node (lf 6493974569610265067656) (lf 983147) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 193520556802128) (lf 3211583)) (node (lf 120407194820755) (lf 96114251522628260181950494) (lf 62129722466349) (lf 3416479)) (node (lf 30239321546759) (lf 1613961) (lf 2056419) (lf 100066161770526))) (node (node (node (lf 11208417415) (lf 704579) (lf 11208417415) (lf 11208417415)) (lf 11879702695) (lf 1540282755446259734) (lf 3391763)) (node (lf 1220629) (lf 101717107957927) (lf 57731273252903) (lf 3195211)) (node (lf 990879889489084564) (lf 140200551768223) (lf 69826572574799) (lf 13087408144)) (node (lf 127005338427527) (lf 1794243) (lf 16980598971) (lf 12885426211))) (node (node (node (lf 11342585993) (lf 786518) (lf 11342585993) (lf 11342585993)) (lf 62125695672361) (lf 16980353243) (lf 3178789)) (node (lf 30238247673875) (lf 4228358203) (lf 66527500755045) (lf 3408225)) (node (lf 88521357631633) (lf 1153027619828400288) (lf 140203773255855) (lf 12214255640)) (node (lf 10920940892388331913224) (lf 14832738445) (lf 2089087) (lf 11275075624)))) (node (node (node (node (lf 1409392645) (lf 12080578612) (lf 1409392645) (lf 1409392645)) (lf 1925295) (lf 62128917192783) (lf 141304291885248)) (node (node (lf 113811198828687) (lf 131956697071716) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607913) (lf 69825364418639) (lf 3178801)) (node (lf 153933305790472) (lf 35738356244511) (lf 1925227) (lf 3539313)) (node (lf 99517145063557) (lf 15503843527) (lf 141303419363505) (lf 13087506460))) (node (node (node (lf 4764803079) (lf 12885450816) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 1728661) (lf 3547567)) (node (node (lf 7674638256168252850312) (lf 17046683755) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 99517816152213) (lf 128108474425509) (lf 3375425)) (node (lf 981886983952621714) (lf 106115691372719) (lf 132507057823917) (lf 3441023)) (node (lf 56628540137479) (lf 1044949476048404616) (lf 1859763) (lf 10603986974))) (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 6241869851) (lf 3424537)) (node (lf 29139004497941) (lf 828762948696850582) (lf 1612345848116068390) (lf 3342667)) (node (lf 1302559) (lf 35738356260913) (lf 110620845065368920025317422) (lf 126453501706256)) (node (lf 1035923583082487942) (lf 6241787981) (lf 9372081034554964132026) (lf 15435874339))) (node (node (node (lf 86321394720901) (lf 1925206) (lf 86321394720901) (lf 86321394720901)) (lf 62126769446953) (lf 14832738461) (lf 3162407)) (node (lf 47830836387863) (lf 16845856923) (lf 66527500754985) (lf 3514795)) (node (lf 88521290514576) (lf 1614019) (lf 9372022478413690945710) (lf 704536)) (node (lf 101716168319113) (lf 5436465223) (lf 210015244501054) (lf 15771959336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x233e1cc848f08a1 0x234641884fb106d 0xc342f984810f59 0x235639386f891a7) (w 0xaac16e48d78cbe 0x3a40cf82ca91b3 0x237619a85fe91b7 0xcf619e83470445)) (q (w 0x196c32086e508ad 0x238624988df823e 0x115a471c3f30111 0x1cf437248e58926) (w 0x18e438384de91cf 0x1cf435546398dd2 0xb44475c65b11d3 0x2372477c11b11db))) (q (q (w 0x1cdc39a48f18932 0x23d62df84ea91e7 0x196a47bc5510bf9 0x23ee22988f991ce) (w 0x1b9c31b873f0bfd 0x23f608482d08c6f 0x1cea47fc5d30bd9 0x7fc16249018e7a)) (q (w 0x18dc22941ff8592 0xacc158813c9207 0x239607f88e4920b 0x2074410853b1029) (w 0xcec1a28222920f 0xe340d084ce9213 0x19ae39b866a9217 0x185c2f8490d8dee)))) (q (q (q (w 0x1cdc360490f8ba6 0x244e2e985f09223 0x1cec48ac73d0de9 0x164a48cc4b5122f) (w 0xd24307491b89f6 0x232c30b8850923b 0x1c74374491f9192 0xd5417049218e0e)) (q (w 0x24961aa82dc9247 0x249e1c6853b098d 0x114448ac9150dc9 0x24ae0e784ec9253) (w 0x1b1c37ec6ff0df9 0x2092497c4b5125b 0x1d02498c855124a 0xbac3bc49338c76))) (q (q (w 0x174c2f749358ee6 0x68444e8222926f 0xc9c2ff49398336 0x24f639e86be9277) (w 0xdda49fc2910445 0x14b42f94941853e 0x14ec2fa494388d2 0x18ee31d866c928b)) (q (w 0xf1c34d86f30db9 0x15b4111466d842a 0xabc16249478a4e 0x39c00a494981ce) (w 0x253614f83709297 0x1a724a7c19b0595 0xb8234ec2150c6a 0xdc24a8c341039a))))) (q (q (q (q (w 0x88a4a9c19b067a 0xc6c1b149558bae 0x256639b86a492af 0x1e0a436c86d0029) (w 0xb824adc78b0a02 0xaac162495d838e 0xd361a6822292bf 0xd8c39dc93d0e75)) (q (w 0xb242e0844c927b 0x1c924b0c1a1071a 0x258e36187258e4e 0x52a381c73d0e05) (w 0x259615d86a70c76 0x83a34dc69b0429 0x8424b3c51303a2 0x16d24b4c2910336))) (q (q (w 0x5ca4b5c543052a 0x1b94229496d86aa 0x25c637a896f8c82 0x83a4b9c491096a) (w 0xb4a4bac51b053e 0x252a355c6410d56 0xc9c167494b81de 0x1cd6488873492ef)) (q (w 0x244634587270d85 0x1b9a4bcc38d0995 0x25ee39f86e78e4e 0xcb41b1497d88a2) (w 0x1904372845092ff 0x1cfc39386ac8c83 0x1b962ff82cf0d5b 0x18aa4c0c1090edd)))) (q (q (q (w 0x260e00386970e42 0x131c265823f0a99 0x8ec11f8210930b 0x112416549878a9a) (w 0x1c9c34549898996 0x11324c6c7191317 0x5dc482498f88d2 0x264616e817302ea)) (q (w 0xb1a4c9c6fd0969 0x124422849958556 0x26662a284c6932f 0x17fa4cdc32706c5) (w 0x18d4319499d922e 0x18d615780d48c67 0x1baa4cfc2b10b85 0x268e35889a18dfe))) (q (q (w 0x88a4d2c31b0bfd 0x24b41b049a78562 0x24a425949a98966 0x26ae48a84b29253) (w 0xb4a4d6c5db0445 0x3fc47049a39346 0x1d540bb879c91c3 0x199631f8664935f)) (q (w 0x12da4d8c4250969 0x18ac00349b3883a 0x95c1b8462b8c5a 0x4b40b7462d84ba) (w 0x26de034811e936b 0x46a4dcc69d0e29 0x269c16e49bb81e6 0xaac16149bd83aa)))))) (q (q (q (q (q (w 0x1a2e46a868a937f 0x1aca348c63f0d21 0x72c11146b38c7e 0x1aa631f86a891ab) (w 0x8524c1c9830429 0xc6c30946978d2e 0x1b6636c83c69383 0x1bec38dc71d0e35)) (q (w 0x271625b85951387 0x119a4e3c5bb0591 0x176425189c9825e 0x1a9439b865c9397) (w 0x165431f871e8d4b 0x235c25b463f8d92 0x273e2a384c8939b 0x1a475c8eb023d))) (q (q (w 0x1a32312c6270c4a 0x1a3633086278e3a 0x1bae37589330bf5 0x115a499c9a308a9) (w 0x14ac4d649d181e6 0x274e2518612935b 0x47a4eac0690eb1 0x5ec1b749d78202)) (q (w 0x197e393865e93b3 0x277608d89db8d86 0xc9416a49df86c6 0x12444d5899693c3) (w 0x27962e9860c93c7 0x26e24f3c0ff0f6d 0x17fc129855f0642 0x1afc1b249b98bf6)))) (q (q (q (w 0x27ae2c384b493d3 0x132a4f6c6f50965 0xd5430949ef872a 0x27ce070812093e3) (w 0x2f24fac12b02ad 0x245425a49f78106 0x3cc0b949f988ae 0x124440349fb823e)) (q (w 0xacc2e149fd8fea 0x4ac06a49ff8872 0x10e415980d581ca 0x280e1a786129403) (w 0x281641281cf0fdd 0xd8c503c92d096d 0x282e09781569413 0xbf617f82fd0b85))) (q (q (w 0xd9217fc5db1405 0x1a43ad4a0384fa 0x283e296858e941b 0xd92508c98d03e9) (w 0xc4c1b249dd93ba 0x128419685fe9427 0x97e12f80a2942b 0x17bc2dd82370585)) (q (w 0x25c05f4a178476 0x286e2a885fa9433 0xd6250ec7270e7d 0x4421acc2170432) (w 0x88a50fc00b0012 0x1cc43664a218ae6 0xab40d682c28d9b 0x16c16f4a238432))))) (q (q (q (q (w 0x10442be4a2580b2 0x28a611e815c944f 0x28ae2ad855d0cd9 0x13aa4a5c3811295) (w 0x1c9c38c4a2d8972 0x1c9e26e87050b1e 0x1c1246ec4a111b9 0x1c743834705943a)) (q (w 0x28761cb84f08e0f 0xdcc1bb82971211 0x6cc1cb84ec945f 0x28ce0ea82da9463) (w 0x28d622988e70e45 0xb6a51bc12d0601 0x153c2744a398686 0x28f629d85ee9477))) (q (q (w 0xb0a51fc04f09d9 0x290e2648a418b7e 0x232522c5bf058d 0x18cc0034a4787f2) (w 0x292611d84cc8c67 0x292e2838505113d 0x1daa526c1d905bd 0x5ca527c8c70502)) (q (w 0x24c05f4a51812e 0xd361a9834c94a7 0xb6a52ac1a9058d 0xd4c3068a5784c2) (w 0x97416f43538ba6 0x180252cc2ab11b2 0x2964111473b8e76 0x15442c74a598bae)))) (q (q (q (w 0x29762a7861294b7 0x297e13f827d0ec9 0x2362364c6cb0d91 0xb40ae4a61869a) (w 0x28544bd845294c7 0x9f43b34a658942 0x29a611f85f494cf 0x106a535c34311b1)) (q (w 0x26b43064a6d8132 0x45c007811294df 0x14f41c584c68227 0x29c625c84e8822f) (w 0x19d2539c34105c1 0x258c1b146758d96 0x183c2b689ac94eb 0xcb449e4a778c22))) (q (q (w 0xa641bb493d942a 0x17b42db84cc94f3 0x88c1a7860e94f7 0x8f40d64a7d935a) (w 0xbc4714a7f805a 0x97e029825e805f 0x15fa2efc52b0bbd 0xe041d3457f8a4e)) (q (w 0x15ee293857a874f 0x12ea2bcc5270af1 0x149c2be44bb870a 0x152e292854a8afb) (w 0x29aa2a6c5250a99 0x149c51348e385ca 0x14e62908538944f 0x7120e0c1890381))))))) (q (q (q (q (q (q (w 0x6240e141c58312 0xdee1bd83868387 0x15821c3c37d0739 0x148c2b1439d8a46) (w 0x157e291855e8ac3 0x6620cbc187032d 0x43c4a84199830e 0x254603889668ac7)) (q (w 0x27824b3c2eb12d1 0x14944c349698212 0x27860bd8a2e930f 0x1a515c5231455) (w 0x18a400346318c62 0x1e31780068c53 0x322012c63d0049 0x1a4c10a40c98cae))) (q (q (w 0x18f634a82148c5f 0xf1a10ac6990429 0x1b5c1e346578daa 0x1a5636d83c68d27) (w 0xf1a34cc6dd078d 0x1cf433843c78dbe 0x32639b80c88ce3 0x198a329c71d0ca5)) (q (w 0x1bfc33946638dfe 0x19be365866e8ce7 0x9232ac6cb0ca9 0x1cbc33f40258d96) (w 0x18be397862e8cff 0x18a232bc72f0cad 0x1cc431e46298e62 0x1a4e39886928c7b)))) (q (q (q (w 0x19e2323c7210c8d 0x1c8434146798e42 0x1b2e39086ce8d07 0x852003c711000d) (w 0x1c4434a42158e22 0x194637986508d2b 0x1b42333c6f30ccd 0x1bcc31846cf8de6)) (q (w 0x1a6637986988c63 0x19f235dc6bd0d75 0x1af4334467d8d7a 0x1a1e35e86868cd3) (w 0x193a324c6bd0c91 0x1af4350464f8d7a 0xf461e880148d43 0x521c1c3830029))) (q (q (w 0xde400a437f86fe 0xe061c0801486f3 0x521c2c3850029 0xf5c00a43cb8796) (w 0x1af63f9801487af 0x52368c8610029 0x21c400a46d59082 0x1b6e43a80148daf)) (q (w 0x5236ec8690029 0x20a400a46df90b2 0x1bfe3be80148de7 0x52388c85d0029) (w 0x1d5c00a471d901e 0x563cf80148e43 0xf6a009c01307b5 0x441ed400d801a))))) (q (q (q (q (w 0xf6e17485628023 0x254a2b1c9bd05c1 0x4c436472f85d6 0x1cc645c800d0022) (w 0xb4239bc32511f9 0x1d5e3a1873d8d66 0x1df6084833511ba 0x254410682370361)) (q (w 0xb123cfc1d10a26 0xabc16347f38b76 0xd3416e480f8342 0x21064b183609053) (w 0x205242cc19f058d 0x231a42ec81d0a02 0x20da430c8a50a02 0x22aa434c82f0a02))) (q (q (w 0x228a438c4f70a02 0x23762e288758b8e 0x23f62e385c91029 0x7dc4a9c98d0b29) (w 0x26f61408069084a 0x17f2517c4810be9 0x29ae2db84f10a9e 0xab4540c0310585)) (q (w 0x29fc0ae4a239446 0xfd411f854a9507 0x17c411d8954950b 0x6ec4c149558bea) (w 0x174c3074983836a 0x14b42a7858e950f 0xc411f81ac9513 0x17c42dd82c3058a)))) (q (q (q (w 0x288c1624a8b8bea 0xa341114a23855a 0x3dc3154a8d852e 0x2a460dc84dc951f) (w 0x122c2ff4a938aa2 0x107c21083c6952b 0x2a6606e8120952f 0x250e25b89430b29)) (q (w 0xd9254dc2ad146d 0x148c2c74a9d84fe 0x61c0f84a9f8a42 0x1bc4364aa18312) (w 0x1d9a552c0731547 0x1d72553c8b9151a 0x14e2554c7c102f6 0x12ca385c6990e16))) (q (q (w 0x3dc1684aab922e 0x141c28188a0955b 0x2ac624584b2955f 0x1eda559c1c503e1) (w 0x1f3a55ac83d0692 0x2ad655a83410686 0x152a55bc2e5137d 0x2aee2f78ab987ea)) (q (w 0x17c255ec05f03ed 0x85435a4abf8bae 0xd2454343198632 0x1e00386589583) (w 0x229232cc46d1561 0x171c4174ab18b8e 0x2b160bb879a9587 0x1d4a563c5c7108d)))))) (q (q (q (q (q (w 0x154426e4ac5958a 0x39c07783789593 0x2b362e3885e9597 0x17c2567c5c710f1) (w 0x11dc3984ad187ea 0x174c49b85f107ea 0x2b5606c863095a7 0x1b5256bc55109b5)) (q (w 0x2b6600680110026 0x230400680110db5 0x1fc03980c095b7 0x2b7e30b8a8695bb) (w 0xdd2529c06f14a5 0xb941b74ae18692 0x2b9621680c095c7 0x2b9e03f8073001a))) (q (q (w 0x2b8a574c2e505b9 0xcc42ff4ae38682 0x2a3e0808a8e8663 0x2b024c7c0d7131d) (w 0x5e43a44aeb8c2e 0x243c558474982fa 0x2bbe07e82d095db 0x12da578c9010bfd)) (q (w 0x294c43645898b12 0x172c4504af395ba 0x924125860095eb 0x2bde30b89368493) (w 0xb2c16482ab05e1 0x2bee0bc8ae095f3 0x1b82570c61915c1 0x2bfe2148afd8cae)))) (q (q (q (w 0xb12580c8b310ce 0x2a1a581c2ab05ca 0x1a841e34b0586aa 0x2b860bd8ae08d43) (w 0x137a003c00701c5 0x102426d40e3808a 0x10c0714405880a 0x1026332872c81c7)) (q (w 0xf0e1e283c30851 0x20da1e2c34306e1 0x2c1e41d88250c36 0x18ac37880d908e9) (w 0x20fa584c6d90d2a 0x2c2e43788670c36 0x17c2586c5431211 0x17ea587c2c90b76))) (q (q (w 0xc842ff4b118a46 0x212c48788be9627 0x185c4274b159176 0x186c4634b178c2a) (w 0x233258ccb1710aa 0x2c6446288530c32 0x102620485d09633 0x2c6e31387290ba1)) (q (w 0x125425a84030bf5 0x2ba61558ae8963b 0xdfa062c0c5000d 0xc7c1b04b1f8066) (w 0x39c3684b21860e 0x275e03189d69647 0x3400980110da1 0x184c2b28622964b))))) (q (q (q (q (w 0x15943094b278c1e 0x65403381f69653 0x2cae07786d6832b 0x7d2596c4090235) (w 0x7da597c6610c4e 0x2be2598c1210d1a 0x258c2e84a839506 0x213456c496386ca)) (q (w 0x2cce24a85fe95b3 0x88a59ac543126d 0x18544894b379446 0x2cee0d982e29673) (w 0x16d259ec8d7023d 0x1a6a586c375161a 0x2be259fc26d04ea 0x7542754b4181da))) (q (q (w 0x185459a4b438ad2 0x3400886de968b 0xdc25a3c87f0026 0x1afa5a4c2e50682) (w 0x5dc5794b4b95e2 0x1ae635c833695e7 0xd825a6c5b70c25 0x19b25a7c3051696)) (q (w 0x276c0904b519626 0x2d56480860096a7 0x17ca39dc73b06c5 0x2b3c4414b578bae) (w 0x2d6647482d0959f 0x2d6e30c833d14ed 0xa64147833d14dd 0xd243084a6f8c32)))) (q (q (q (w 0x2d7e0768b0296bb 0x23225b0c47d0e61 0x23ac16a4b638b96 0x10d40bd8b0c91d7) (w 0x17ea586c61b0546 0x166c2f74b658a9e 0x10ac218873096cf 0x1ab635688f096d3)) (q (w 0x17fa478c5d70bdd 0x15a42774aab9556 0x2d4e5a9836296d7 0x2db611185430bdd) (w 0xb425b7c011163d 0x16dc2754b71864e 0x2dd6359870896e7 0x122e24a848b0db1))) (q (q (w 0x2b6e460801315b5 0x12ca5aacb550de9 0x1a3408f4b77925a 0x12ca5bcc1f50d1b) (w 0x10443094b7b88d2 0x2dfe21184b696fb 0x88a5c0c4730965 0xcf214cc299051e)) (q (w 0x235c25a4b83966a 0x26f25c3c121170b 0x3bc00a4b898316 0x4436e4b8b81da) (w 0x1afa5c6c8b50026 0x39c5c54b8f96b2 0x2d661938b589717 0x13b4274826103b5)))))))) (q (q (q (q (q (q (q (w 0x12ee29484ba9723 0xc9c5ac86bf06c5 0x2d2e5a583629727 0x15ea540ca810589) (w 0x118c2ef4b9584ca 0x245e48b85fa8bbf 0x2e662a88b978966 0x23fa5cdc08502b9)) (q (w 0x28ca5cec54108fa 0x3b41624a3386a2 0x1264196873a973f 0x112e22582c89743) (w 0xb425d1c0fd0f79 0x12d25d2c0fd064a 0xc940b14405880a 0x6f4167416381fa))) (q (q (w 0x6fc1694ba78646 0x1a5c3188a8f1753 0xffc26d4bab8d36 0x10162028bad8806) (w 0x12d213cc27906c9 0x153c26e4497892e 0x2ec637e872a975f 0x11325d9c38d0359)) (q (w 0x9c0464bb5898a 0xb82013c0bd017e 0x2ee60d98bb781e6 0x17b25ddc40f074d) (w 0x15945374bbd8a76 0x28fe0268a3e977f 0x20025e0c9710965 0x2bda5e1c7f90a02)))) (q (q (q (w 0x166e4f283710b36 0x16c13084e703bd 0x2f1630b89e489cf 0x27125e3c4250b29) (w 0x18025e4c283084a 0x2f2e19684990aa2 0x29e653c833d06e5 0x132a5d9c38f1765)) (q (w 0x10741df4bcd948a 0x2f4621b844c979f 0x183a5e9c5c90fd5 0x124c25a4bd5890e) (w 0x2f6625c84c697af 0x1af252bc26514ad 0x1af25edc10d021e 0x15ea5eec0ef01ce))) (q (q (w 0x2a1c1a984e5082a 0x28e41a18bc50b36 0x2f7e02b81de8b37 0x1af25f0c481121d) (w 0xb7416d80cb00ae 0x248649084da97c7 0xdba5f2c6790db1 0x11525f3c17b151a)) (q (w 0x95c0ef4be991ce 0x25ee4bd8a1a97d7 0x2fb623584891781 0x25025f7c10508a9) (w 0x12e42e1494185d6 0xb141578b1e97e3 0x37c08d4b1f8596 0x2c7e58f844c97e7))))) (q (q (q (q (w 0x2fd624883270c6d 0x2f025fbc56d0c21 0x17244064bf98926 0x215c5f7877a97f7) (w 0xdf439188e717fb 0x171c1c6885e97ff 0xdf45fe4c01889a 0x300e2e9861297fb)) (q (w 0x171c16481a910bd 0x13a2602c5c9101a 0x30262b88c07873e 0x15943054c0b8972) (w 0x265c2488636981b 0x341bc4c0f86fa 0x12943084c118026 0x12042f94c138ad6))) (q (q (w 0x1c8c4738bee982b 0x30662a38936982f 0x25e260dc679032d 0x307e0d08c1d8972) (w 0x46a610c38d099d 0x308e5f788f991f2 0x1162612c8f908a9 0xdf461148f991f2)) (q (w 0x2e3c1b04c23820a 0x30a613e8362984f 0x2bba22cc10508b1 0x19cc3584aef866a) (w 0x2e9419281610ce7 0x2e543074c2b81fa 0xe342634b958c16 0x30be1be8bee985b)))) (q (q (q (w 0x24ea618c105023d 0x124450d4c338922 0x30de0d087f0986b 0x16d261cc7230ba1) (w 0x446084c3b853e 0x23c629d88f09823 0x1532608c8651821 0x12e42654c3d8482)) (q (w 0x102c2068610987f 0x56604281589883 0x1802621c27f0b25 0x2140604c459232) (w 0x312621585b2988f 0x21aa5fecbfd104d 0x239c5fe4c4b8b8a 0x3136279890a97fb))) (q (q (w 0x218c5ecc38d17b1 0x14ec62687f109fe 0x171c279886f10be 0x2ff439185d10b8a) (w 0x2fee4358bfb10d6 0x13ec1df839f10c5 0x174402f841d09e6 0x1bd4391811f096e)) (q (w 0x41437688e70cca 0x11f46088857185e 0x312c437846908ee 0x209c5fd8867071a) (w 0x132a5fec86b10b6 0x17442798507186e 0x203460085bd17fe 0x2fec433838d0b92)))))) (q (q (q (q (q (w 0x2fee5fe886b104e 0x2fec06b8c2310ad 0x209e4358acd104e 0x258a566c56f0b59) (w 0x209c3bd4bfb861a 0x103c208860a904f 0x2ffe24984b297fb 0xd92600c30d06c1)) (q (w 0xb7a608c27f0d92 0x124c2284c23839e 0x1a0c0e24c2f86fa 0x312e11e81aa986f) (w 0x219c3f8853b1215 0x313627984fb09fe 0x216a627c35505c5 0x1eec62788730922))) (q (q (w 0x137c07980ff0366 0x239c381845508a2 0x217c62685d10e46 0xdf42e285c710de) (w 0x203415588570ef6 0x216a626c8270b92 0x215c171831b181e 0x209c2e4880d0556)) (q (w 0x12e44934c0f81e6 0x171442f886710de 0x174427985050a0e 0x216c4cb88e70e46) (w 0xdf460781cf0fe2 0x31344318857104e 0x30144ff8378981f 0x21bc42f85d30972)))) (q (q (q (w 0x209c15585c50b8e 0x21cc62781d91596 0x203415580f3181e 0x313443188270b92) (w 0x141c493886686f3 0x6844df4acb89e6 0x2b2c3f88c0585ce 0x171c437885f0972)) (q (w 0x239c39185d10b8a 0x215c1be837908aa 0x313443185c9101a 0xb9c1624379904e) (w 0x12e456587f1181f 0x17142e3886f10be 0x1c8c08d85d101ae 0x115437688e70cca))) (q (q (w 0x218c1bc87bb01fe 0x172440682ab189a 0x1dec413837d10ae 0xb9c0d0899486f3) (w 0x26561a78a9a8ef7 0xb0a54dc25b0af9 0x24fa565c1a1055a 0xa2c107493f850e)) (q (w 0x11741e34c4d8396 0x93c0e04c5187c6 0x24aa629c4db09be 0x10b45364c558972) (w 0x2d5e5ab822294db 0x3400880130dfd 0x39c31a46ff8f12 0xd344f24c578872))))) (q (q (q (q (w 0x316e08282d098b3 0x345c64c5d91d2 0x143462a4b8d916a 0x99c20c857a98ab) (w 0x31861ff838698bf 0x2d4a631c49108a5 0x1f7a5a9c06904fa 0x145428587e31592)) (q (w 0x1c8c38184f30312 0x216607788589593 0x1f72632c5c50fc9 0x6841614c678b8e) (w 0x1f9415585c70fba 0x28f459b4c6985ce 0x1f8430a8353166a 0x166a59bc5d30556))) (q (q (w 0x2a8413f87d70c2e 0x1f8c2e8872d0d22 0x1f9c27982ab166e 0x1f9463487d118ca) (w 0x31645d787de8b37 0x1f8c30a850f166a 0x1a443818aa104fe 0x1f5c2e8872d0e46)) (q (w 0x1f840c4859b05ca 0x1f4463287e709e6 0x319a2cdc7e518d2 0x166c3f485d11592) (w 0x29922cdc4f30fca 0x3440884a6581fe 0xaac42c4ac9839a 0x754516485985ce)))) (q (q (q (w 0x1c3e365870e945b 0xefc2e3838d0fb9 0xe5c3f1874b086a 0x137c13f827d00be) (w 0x1a443818aa103e6 0x61c0c4872d0e46 0x249c3f34b358fca 0x12e42cd89278b8a)) (q (w 0x13fc3ef85050fba 0x31a43e885070fc6 0x14ec3ee4b378fca 0x2c0c06b811a975f) (w 0x1744396866501e6 0x319e3b88b370fca 0x1fa422984910fb5 0x1f7c21a85af0aca))) (q (q (w 0x1f5c13f8b350fc6 0x239c2cd80f318ce 0x1d2c550826b0e46 0x1a440f9877100d2) (w 0x61c0c485d10e5a 0x1f9463487d1166e 0x1f6c24885fa98d7 0x1fa42a787231202)) (q (w 0x1d2c21a85af0aca 0x61c0c481f300d2 0x2a8413f87e304d6 0x2cd43ef872d0d22) (w 0x2cdc3b885d10fae 0x166c63487d10fca 0x17fc18d88d8830f 0x1f942e887231202))))))) (q (q (q (q (q (q (w 0x238c3f482e5166e 0x238c3f487db0922 0x61e63581870b37 0x1f9a2cdcc670b35) (w 0x1d2e2e285c7175e 0x166c3eb827f0fc6 0x1cb43488aa1030e 0x1f4459b87e50ba2)) (q (w 0x4820c3c7d918d2 0x1c1c26e459b80d2 0x23a461c46af8d5e 0x1f7c60f87dc9543) (w 0x72c1044b358fa2 0x6845658223127e 0x13ec3e887df05d6 0x14ec2a387e30a0e))) (q (q (w 0x273a3f0c4f30fc2 0x2a841694b37834e 0x2ebe27981891543 0x2ebc60fc1050fb1) (w 0x1f943b881870faa 0x319e23485f0975f 0x17c1df841d096e 0x1f741cb838d023e)) (q (w 0x2ebc3ed85c717de 0x1ac437e89a10cc6 0x1dc43ec810505a6 0x6240c387d50fca) (w 0x318c3f44baf8ba6 0xb4c35889a1175e 0x6243b887d9020a 0x1f660c387d50fb6)))) (q (q (q (w 0x1f6e3ee84b9124d 0x13cc27f85050fbe 0x141c3f149278ba2 0x2792493c5d1124e) (w 0x107425a4baf8aca 0x1f4448587dc98d3 0x249c27984f70e96 0x171c3ed474b8ba2)) (q (w 0x2cd23edc5d109e6 0x242e28384fb0a02 0x249e14184251285 0x290e0d085191485) (w 0x1acc1698c1f0ee1 0x1f540c485d10e5a 0x1f7a3b8c7e5030e 0x1f94310874b0fb6))) (q (q (w 0x25dc47487230fb2 0x61c3ea835d0312 0x1f8452141878fd2 0x14043e887dd05d6) (w 0x186c3f187e50a0e 0x242c3f241898fb2 0x1f5c0c386150fc6 0x1f643b884f30312)) (q (w 0x153c2438610830f 0x1d2e2438a1a8313 0x2b2a3b8c1cb16d5 0x31943f347d185d6) (w 0xe342264187830e 0x1f5e2b58c488fab 0x1a223ecc3a309d9 0x17243f246898d56))))) (q (q (q (q (w 0x1f7615882da8fb7 0x152a3efc29d041d 0x1f8e1fc87e18482 0x1f960368649152d) (w 0x318a3f3c5b90899 0x242e08287e997ea 0xd82521c2891431 0xf7c23a4b35865a)) (q (w 0x307e24884b296d7 0x1f4a624c2b1146d 0x286a0c3c1870fb6 0xfe461e47058e0a) (w 0x1f6e30b8c188fa7 0x137a5d7c615175d 0x13dc26e4c3d89ee 0x2b861518ae098cb))) (q (q (w 0x3142626c5111899 0x14443b84c518a42 0x2a4e27e8a928ee3 0x1cba56bc4f515ad) (w 0x243cf472f8c2e 0x1c2e290870a8f3f 0x2e0a53cc61914f1 0xf4c2564b838c32)) (q (w 0x13e454844ab8956 0x1e7e038879e895b 0x2a4627f85051131 0x31ae40180770ecd) (w 0x31b6401807110d9 0x2b52637c19b156d 0x2ed256ac18701ba 0x17c42fa8b0f0b72)))) (q (q (q (w 0x31c60768481176b 0x15bc5b7c01316dd 0x8040fe83b30b66 0xcc1f881ad0a96) (w 0x8fc22682c50446 0x16e42dd85d70baa 0x17c458785f50a56 0x5720fec48101da)) (q (w 0x31ce2fa82018fc6 0x31d60dd806303e5 0x31de2a1829b0b69 0x17d263cc1b905a5) (w 0x3e422a4c7b87e2 0x31fe17b82ce98fb 0x170a592c89d1649 0x3e42294c818ba6))) (q (q (w 0x2dd65ba82d29907 0x252c642c3a90899 0x322608382d2990f 0x662645c24f0ac1) (w 0xfdc0454c8d844e 0x232201ac445006a 0x171445c408b91ba 0x12642498886888b)) (q (w 0x1ef424887ce991f 0x15cc2774c8f991e 0x1d1c23987689923 0x32562b986129927) (w 0x21e43e081091781 0x22e264bc5c7105e 0x326e44e8c998b8e 0x222248ac91508ad)))))) (q (q (q (q (q (w 0x12842294c9d8b8e 0x2252650c109193f 0x17144424ca38b8a 0x13c42938a20994b) (w 0x3400987209443 0xb82390c7630022 0x1c2a653c34105d2 0x32a62c685930456)) (q (w 0x303a48cc9191435 0x126c2fd4c0f8556 0x327e07f8c9e9957 0x127607f849d08a5) (w 0x1132656c6d3070d 0x3fc08f4caf8b7a 0x12d41ef84b29963 0x26e60c389b89967))) (q (q (w 0x260a515c1871455 0x61c3124983830e 0x18a60c386288c4b 0x18aa319c1870c65) (w 0x61c318462b830e 0x1a6e0c3869a8c63 0x1a5a34ec1870d39 0x61c3174697830e)) (q (w 0x18f60c3863c8c5f 0x2d4210ac1870429 0x61c3364b51830e 0x2cfe0c38b3e8cdb) (w 0x2c2218cc1870631 0x61c0034b09830e 0x3160c380c4800f 0x2eaa547c187151d)))) (q (q (q (w 0x1a140e14187830e 0x13dc4184bab8c62 0x1a543784cb5905e 0x21ea378cb6b0d2b) (w 0x13aa60ec879183a 0x32de25c81cf0a1a 0x8f42d784190175 0x71c1114cb98a86)) (q (w 0x32ee2dd85d705be 0x32f611f82370b5d 0x32fe03686250c85 0x1c42660c6310cf5) (w 0x223c009800d0022 0x331631983c69987 0xd841b2831d167d 0x118420a86fe998f))) (q (q (w 0xfd430b8bc5150e 0x1bfa664caf7121e 0x1c942e846ff88ee 0x124c64b47198e32) (w 0x1e2419e87db08d2 0xd243b78343121e 0x1dfc3c687811992 0x56c0b4815c9993)) (q (w 0xfbe1f78c7a82d3 0x31ee107802b0411 0x26fa665c24102b9 0x122436c4ccd85ce) (w 0x92c2af4ccf891e 0x20a40e389a699a3 0xd3430949a785c2 0x3356077844c99a7))))) (q (q (q (q (w 0x335e2db85bf0601 0x1ffa66cc1b31439 0x17ba66dc8b5053e 0x17fa66ec5250a56) (w 0x14242754cdf991e 0x338e2e288bc99c3 0x22e41b38ce599ba 0x13ac02d84e899cf)) (q (w 0x1b64365838699d3 0x33ae2e4881a8d97 0x336e27d84ff19b5 0x33b629485251859) (w 0x338a677cce51171 0x22e46778cf18c36 0x6e416d883499e7 0xe342664cf58366))) (q (q (w 0x14a429281f10316 0x33de3ff88b509fa 0x86c0d582ab19e9 0x33d63ff81b9106a) (w 0x127c1f08afd084d 0x114c2c98cab0922 0x219428f855114b6 0x33d40d48cea95fb)) (q (w 0x14941c684cd1172 0x339c1358cf70a52 0x339e1b5889d19e6 0x189c39485d11171) (w 0x33cc45a84fd19ce 0x7d2673ccef0ffe 0xe5c5e74cf38372 0xb6c5ef82dc979f)))) (q (q (q (w 0x2ba45ef82da99eb 0x32646734ae98556 0x22f430b8cdc97bf 0x337628c8cec9933) (w 0x111445e861719c9 0x1c6448d4ce79172 0x9ac66d8cc3084a 0xf641ea829d0e42)) (q (w 0x339c4608551079e 0x22e45ef829f116a 0x2f7e08286aa8e33 0x314266dc06903e9) (w 0x18cc6564c518c66 0xb8c1cb89d0995b 0xaac67549d189e2 0x33ae2e38b2499cf))) (q (q (w 0x22e438c88a90a16 0x1c661e783d507b2 0x1c64675cced19d5 0xf3c1ea83d91172) (w 0xf541e78cea8e33 0x14ac2f643cf87b2 0x41c2294ceb8a4a 0x171c263889c99db)) (q (w 0x22e429485250752 0x184c1aa87c699ef 0x149c29584870926 0x5d40bb813c99f3) (w 0x149c274413d82e6 0x4145c94cfb8a52 0x12445fa84569727 0x33de67b8cfa97eb))))))))) (q (q (q (q (q (q (q (q (w 0x227267dca750ba1 0x142464d4cfd8b8e 0x87c10d82a719ee 0x143464d4cf78e32) (w 0x24e42644cff99ee 0x1494110821f113a 0x17242e3881b0a52 0x14a667f88b919ee)) (q (w 0x1d8c15088f71169 0x206e48085291152 0x2404473826b15f9 0x227629488a909f6) (w 0x1cb435981b912ed 0x25de188866c9273 0x1a5a57ec0f318c5 0xf3c45c455d8aba))) (q (q (w 0x4f618d813c99ef 0x1c64426826b12ad 0xe6c085845499ff 0x2eb65d68afe9a03) (w 0x12d42598cb308d6 0x14a445488650a3e 0x1cb43648cfe9a07 0x14ac3064d058ba2)) (q (w 0x33dc2798d050a4e 0x146464d4d059172 0x86c68285a9054e 0x326e67b8719043e) (w 0x33ea682c51519f9 0x13cc13582db0636 0x1c6442688b919ee 0xa9c2d48ce499f7)))) (q (q (q (w 0x33ec10f821b040a 0x16a638c88b919ee 0x1c8a672c98303e1 0x29415385d11036) (w 0x13cc10d821f0552 0x230445c871919ee 0x20d4193881b9936 0x213464d88c10b52)) (q (w 0x145c67e4cfb8e32 0x342645c8cf71a0f 0x24e42e84cfb99f6 0x16a441a8cfb0ffe) (w 0x14a44548cf709e6 0x230438c884d1172 0x339c41a45a99936 0x13cc3ff85d11272))) (q (q (w 0x22e429488a919ee 0x326c4608719109a 0x33dc68385a98b52 0x2edc41a49399172) (w 0x29418d8327113a 0x24e445a82a91036 0x174439187290e36 0x22e4279821f0436)) (q (w 0x326c4608719109a 0x33dc2d4820510fe 0x1f1c09e8b4a840b 0x223c253849112fe) (w 0xf641ea82210bee 0x213410d82a504d6 0x14c02b800f0e32 0x87c102887f03be))))) (q (q (q (q (w 0x13fc2e8872d0d92 0x4f629488a90ffe 0x183430a8d031179 0x149c2958cf919fe) (w 0x1c0c39686c90b02 0x174439586fd0e46 0xa9c09e88c1111e 0x22a43ff84ff03ba)) (q (w 0x86c38c82a5014a 0x87c294820510fe 0x4f40fd83ce827b 0x1554336413d840a) (w 0x7ee15c836483bb 0x180209ec13d1171 0x124408283270eae 0x2fd426c86e4840b))) (q (q (w 0x41419382050922 0x87e5bb83648437 0x17ca110c4911731 0x19b2152c4b308d2) (w 0x286a154c5330a62 0xc40d542b992fa 0xf66248845887ab 0x213222cc2e515d1)) (q (w 0x33bc45c88b519e2 0x63c13a81f68a53 0xacc08680d4831f 0xe6c61e40d58872) (w 0x34142d741bb8376 0x22d42928527027a 0xf9458445319172 0x7d40908041003e)))) (q (q (q (w 0x9f403480ab015a 0x12d43b1845d092a 0x14c420e8435096e 0x199434886550dfa) (w 0x147c2e8872d0e56 0x185446087ff10ca 0x111445e888f0a52 0x7e3c488b9116a)) (q (w 0x22e400f84f3079d 0x12dc2348cea803f 0x223c2e8872b0dfa 0x16b42d884f3083a) (w 0x4f42928527003e 0x111445e88b9116a 0x7c68488b4803f 0x10619085fc803f))) (q (q (w 0x109a09ec3ff08a1 0x19c31843cf80d2 0x160c2fd44278242 0x1176248887e888b) (w 0x1bf4292852b0549 0xa9628385d10e56 0x117445e88b9003e 0x22e42e287ff111e)) (q (w 0x147e0828c7888bb 0x22e444782a50ffd 0xa9645c8ce3003e 0x12cc25a846b152d) (w 0x117464c88c088d7 0x3e408186328a4b 0x21342e285248a53 0x2702298c3630a4b)))))) (q (q (q (q (q (w 0x117446085270a56 0x1b2429882a5090e 0x1ffc28385d10e5a 0x1492152c01f1172) (w 0x7c3ff82a504fe 0xe5c228401f9172 0x117617388d8854b 0x33f2292ca970969)) (q (w 0x7e45c801f19ba 0x1a5a293ca350ba1 0xf4169452b8c8e 0xc8434d4531820a) (w 0xeac26745338656 0x240450d43ab8762 0x17442c1c7230763 0x191e201866c8b53))) (q (q (w 0x18aa38cc46f16fd 0x94c26e47638216 0x21042e84789849a 0x1ffe11985948f8f) (w 0x47603181030239 0x14ca40dcb3b03e1 0xe6c22a4835861e 0x17ea420c5290c66)) (q (w 0x1142426c451080e 0xd545d7486598c2 0x223e03481f690ff 0x313a44ec04703e5) (w 0x1f3446688a98556 0x2b8c3df48b59076 0x1f341728a729173 0x32340fa48bd9076)))) (q (q (q (w 0x2c0c41748c183e6 0x24e6096816c91b3 0x17f62fe84d905a9 0x25f63da89251045) (w 0x1ad24bfc30d0575 0x7c218bc317042a 0x9fc54f46b58332 0x1e3c6648790946b)) (q (w 0x296600f8a5894e7 0xdca54fc1d909d9 0x269416e4ae9934a 0x6c01181f69677) (w 0x63418582ba8047 0x176049805c96ef 0x29c2049c2f70bfd 0x3162538c5090aca))) (q (q (w 0x7c1a64b7f803e 0x9dc1378696869b 0x14ec28a84ce9733 0xc7c1948696976f) (w 0x2461288090863f 0x94644b890f1129 0x28f25fac2fb029d 0xfc44e4c3d8ba6)) (q (w 0x10c01d81f2913b 0x211201dc89d08aa 0xb462540438c36 0x2b7a625c4cd113b) (w 0x185c4224c598686 0x1ee2646c89718f3 0x174c30b882513e2 0x63418a82ba9933))))) (q (q (q (q (w 0x12e42b28ce0831b 0x33261a1860e9937 0x20b44228ab71025 0x202c2e98cc899bb) (w 0x131a664c8231012 0x185c6644ce18b6e 0x131a664c8231016 0x41c1684ce38a12)) (q (w 0x33ae2a381aa99cf 0x338a677c14706c1 0x241c40e8ce38972 0xcf2678c815102e) (w 0x7c111433d803e 0x242600f89088447 0x158a397c01f0e5d 0x7c4c24563803e))) (q (q (w 0x278600f89e0930b 0x298253ec01f14f9 0x7c4144a61803e 0x3600f800c9053) (w 0x2a324aac01f12a9 0x7c0084a8d803e 0x4e00f80128023 0x29ba586c01f1619)) (q (w 0x7c5b64a6f803e 0x2b9e00f8ae696db 0xa625adc01f16b5 0x7c53c4299803e) (w 0x2e0e00f8b8294f3 0x2f9a5dfc01f177d 0x7c49f4be7803e 0x2d5e00f8b56927f)))) (q (q (q (w 0x334a5b7c01f16dd 0x7c46a4cd3803e 0x269e00f89a691ab 0x208a00fc01f1975) (w 0x2bae3da880b15d6 0x1dda559c22d1565 0x3438e4cbb85ca 0x33e608782e099ef)) (q (w 0x165267dc1b503e1 0xc8c34d4cfd84fe 0x946128884499ff 0x17cc1fc8ccb0a95) (w 0x1bca681c15d1672 0x1b5a682c00d0026 0x174c6814d078026 0x5ec0bc87469a07))) (q (q (w 0x145c5e64747958a 0x4467b4ac58342 0x14fc2674cf78026 0xdba684c517033a) (w 0x24fa685c909127e 0xb2c162872f055a 0x25365c1894c8e5f 0x343600680130d79)) (q (w 0x24fa4a6c6171299 0xdce1bb83730672 0x88a687c35717ed 0x5945644d1186ae) (w 0x88c158830105b6 0x38c62949a7934e 0x2b2628c8bcc81c7 0x341a5e6c50d187d))))))) (q (q (q (q (q (q (w 0x1a6a61fc00d0022 0x1b42629c3030616 0x133a683c10f021a 0x1842689c5170a76) (w 0x185461e4d1586ae 0x20c042854a9a2f 0x325268cc15d0be6 0x146c1074c9586ae)) (q (w 0x6845e642a18542 0xa2c14a82229a37 0x347e28d820b1a3b 0x88a690c0ff17e5) (w 0x5740ab8083025a 0xd441a582229a47 0x29ce53987788697 0xdc41438291134d))) (q (q (w 0x2ff41d349a78686 0x279420a84a897fb 0x4400a4d25950e 0x2b2200ac00d0026) (w 0xfac1df4ac98342 0xace159871c9a4f 0x15846458323059d 0x159414a85ac8ac3)) (q (w 0x4468642958a22 0x34160088d049a1b 0x164a19cc3390445 0xaac6114d298aaa) (w 0x339c12681c29847 0x4b46854d2b9912 0x222696c1571a17 0x5541b783f7053a)))) (q (q (q (w 0x342e68589091a5a 0x33e2696cb031059 0xc041114d2f839a 0xb8436a81c7019a) (w 0x66c1a5801f1a5e 0x303c1558ccd1502 0x146449f8210803f 0xce2698c1a10fa2)) (q (w 0x43c3884339867e 0x66c1a5433f821a 0xd444ae4d33999a 0x31545138cb69a6b) (w 0xd2c4da82229a6f 0x34e62ac858e936b 0x2ef428b853b19c1 0x73c26e88a69a77))) (q (q (w 0x21b269ec5230366 0x164a69fc10f021a 0x124c3e549c39386 0x350e08186309a83) (w 0xd326a2c48714b9 0x6744e74d478336 0xa8603b82a0833b 0x236e46d894f1a15)) (q (w 0x26524a7c56909d5 0x2dca4cac223135a 0x72c2898c950ae6 0x18e631c8bee96e7) (w 0x342e14581c9041d 0x1cc26a4c1050235 0x2fc3b34d4b8946 0x353e026886c9a9b))))) (q (q (q (q (w 0x354629d85170991 0x88a6a9c5470445 0x95c5658a41139e 0x1c7a106c20d0422) (w 0x68410649cf8d92 0x31341d78770841b 0xab40cd82228ee3 0x27e2565c2c50596)) (q (w 0x27e6247841f0732 0x6f62aa81bd09b9 0x203e564880f06fd 0xd8a564c6651961) (w 0x15dc3094c4d84e6 0x272c39884a51963 0x24842284d558b82 0x127e1cc849f0ab6))) (q (q (w 0x133a2adc3cb0a95 0x3542490c53d0716 0x12946a54d518972 0x355e1a78d1c9a97) (w 0xf1a69cc2731a71 0x317c3094d598a52 0xe442674d5b82e6 0xd926aec5190346)) (q (w 0xe02496c4b7125a 0x6cc1694a25944a 0x43408786d69abf 0x358e21284b69ac3) (w 0xd9e49f83670fb9 0xb8a3eec62b063d 0xe5c1df4d6586a2 0x1a0c6674d6780be)))) (q (q (q (w 0xe6466240e381c6 0x16fc2784cc58736 0x35ae21285929ad3 0x88a6b6c28306c5) (w 0x35b26b7c2930512 0x224a6b8c425125e 0x35ce2f0891f0922 0x153c4568cb71071)) (q (w 0x35d66558a1b1276 0x2e6a6bbc283178d 0xc7467f4b9b8906 0xac44a7822299ff) (w 0x253e1a582e30b7e 0x121c2488b051195 0xdc26bcc4930f96 0xa7c2a18d7b8672))) (q (q (w 0x174c4d34d7d85d2 0x46a4d3c2e906e6 0x268c2294d7f81fe 0x360613581f69347) (w 0x13a40d983971265 0x1f6c19e493389d6 0x183420a8a869b07 0x2aec4aa4d858ba6)) (q (w 0x2a3414682970bae 0x235c2cd4abb86ea 0xefa6c4c9b11b0f 0x306453e4d8b885a) (w 0x2c2260cca8706ae 0x159c2774d8d883e 0x36462a1833c9b1f 0x290a6c9ca370445)))))) (q (q (q (q (q (w 0x150c4844d9580ee 0x24da6cbc5ef06e2 0x16ca6c8cbaf1b22 0x1cc45b482990ace) (w 0xe2c2f785d50bae 0x142c25c853b098e 0xfd423087309b33 0x2a1c6c28937121e)) (q (w 0x1f6e3ed833d1b37 0x33ae2638ceb0995 0x36761c881a90995 0x12c46cfc5850bf5) (w 0x239c4d086f50e82 0x2dbc21585b49b43 0x131c2ea82990716 0x292c5e14da38992))) (q (q (w 0x23c42db8da29497 0x231a5e1c53b147a 0x34926d1c8070a0e 0x360c4878a8708c2) (w 0x369e2b984ea9b4b 0x36a63b985070f15 0x36ae40e85070fd5 0x35426d6c0d71605)) (q (w 0x23541044d518342 0x1f440d0819d127e 0x141c4554daf8972 0x68c5e64db18ff6) (w 0x2f0c3c143918722 0x2f0c3e04bcd8f16 0x36d607f87ca9b67 0x31bc6dbc33905b5)))) (q (q (q (w 0x36e617582ab039e 0x364e17181d51b25 0x36ee398842d15e5 0x574097812b010a) (w 0x14545e1412f82ae 0x1abe35782d282af 0x22225e1cc6f0671 0xce45f14dbd82ae)) (q (w 0x2c0c1558d9d166e 0x36c43f684b905ca 0xaea6dfc4f30ff2 0x13ec6df46a58d4a) (w 0x13ec44c4dbf9002 0x23c414c4dc1913e 0x363e1cf8d8e9b87 0x369a14ac5430529))) (q (q (w 0x266246ac22311aa 0xa2c2d749998716 0x364e1a58d929b4f 0x17d46e2c5430445) (w 0x17c42db85d71686 0x37261a782229b8f 0x16b26e5c567180d 0x3124111425784ae)) (q (w 0x12d46c387209893 0x1c8620e842b086a 0x2c1212bc26104ad 0x11ec2f94d879a96) (w 0xd3c688447b8baa 0x175c5a182229a23 0x10b405c4dcd8b6e 0x15ee2bd89e49b9f))))) (q (q (q (q (w 0x2cc24f2c34b0ac5 0x18c46294dd180d2 0x354e2eb8d529ba7 0x17cc2a3834b1891) (w 0x375634c85329893 0x47a292c69d0a49 0x354c2fa4dd780c6 0x36142bd4d538be2)) (q (w 0x260e07c89828af7 0x314a6b2c1d51ac9 0x317432d4dd984e6 0x37762b98a2c9bb7) (w 0x1cc415881330601 0x151c2a28223069a 0x4ce2e98ddd0be6 0xc941948c37063d))) (q (q (w 0x7762a981dc986f 0x120c219808507f5 0xd92241c5450716 0xb9c6114553925e) (w 0x248628a8920925f 0x28d2611c50f1b1d 0xbac3974a358a0e 0x2536175894c8e5f)) (q (w 0x296a6c7c50f1b95 0x13fc6794dcb89f6 0x33c62f08cf099e7 0x34c2656c37d1959) (w 0xba41b94d3185d6 0x1b2e1be86ca86e7 0xd9a46dc2eb11b5 0x1484154436786d6)))) (q (q (q (w 0x33161be8cc48553 0x36ba6bec61b1af9 0x148c0ee4daf8a1a 0xd6223803483bb) (w 0x2cea14dc29b1971 0x1469545238b76 0x269e30b89a6800b 0x3552200c4010279)) (q (w 0x5dc0974b3b8b76 0x26e658889b8825f 0xedc1da8d0b0a95 0x6b4156822307e2) (w 0x131458f8009047e 0x16ec2f985c1089a 0x3b41658481058a 0x7f663881fc87e3))) (q (q (w 0x36ba262c17911b5 0x10bc14d48db85d6 0x2c7e07f8bf88537 0x2db259dc3571675) (w 0x175c6e24b6d869e 0x88a5fcc5f10bea 0x31242db85d7033a 0x32e61d083be98e3)) (q (w 0x1842685c5bb05c5 0x34ae2b587d71aae 0x355616984d708a9 0x163a670cce10be5) (w 0x29444da4d578466 0x1c3c2af49b58696 0x361c568893694a3 0x15c45364ad18ba6)))))))) (q (q (q (q (q (q (q (w 0x4e41804d87894a 0x12e460481329b5f 0x371627e81f08267 0x1726efc19b137d) (w 0x1aac32d4de18746 0x47c02f83be9bc7 0x26546a58d149bcb 0x10945038d6c9a2b)) (q (w 0x12941ab8cb0940f 0x318466789289963 0x379e31586330da6 0x1cea6e7c0991b9d) (w 0x317435f45598ab2 0x47a6f5c3631bd3 0x23a432f8ded8a62 0x36526f7c6bf0d86))) (q (q (w 0x9cc34e4d95886a 0x13dc3fd4df184f6 0x222a548ca910ff2 0x20026f9c7f709fe) (w 0x22426fac4fb09fe 0x2eba6fbc7f70a0e 0x22c26fccb45069a 0x1eca6fdc80709fe)) (q (w 0xb726fec7c90a0e 0xa541a64dff8b7e 0x119a14ac615175e 0x13dc4584e018272) (w 0x13dc40b4e03914a 0xc6c3004e05902a 0x13bc2df854f05c6 0x114c1cb80f309da)))) (q (q (q (w 0x12444738901132e 0x382608786da9c0f 0x382e3c184f70f09 0xe1255fcabf0445) (w 0x38360088013001a 0x17c2438c8711b81 0xac446a4dc18b6e 0xd3416d85bf1c1f)) (q (w 0x99469b4e11839e 0x207427d88169a6f 0x385636783869c27 0x228270bc3890e61) (w 0x386e40f8e198b9e 0x38766bf80ff11f5 0x12d432c83ff15fd 0x173c4114e1f9966))) (q (q (w 0x23ec08d4e21914a 0x264e54b899291f7 0x156629985590d35 0x2192711c0f911f5) (w 0x40c22948658d9e 0x227a713c8651c4b 0x43438e4e298b9e 0x17542f84e2b821e)) (q (w 0x1d0c3548b769c5b 0x1cec31885fb0a66 0x18c13f84911c46 0x32ac2924e2f80ce) (w 0x2564480870116ee 0xcac32e865b0cca 0x38bc39d81210642 0x1cc2292c27f0922))))) (q (q (q (q (w 0x175c4cfc99f086e 0x28b42748223073e 0x131c4bc823f1332 0x38be28584b9071a) (w 0x3774604899f0445 0x153c29288cb0ba6 0x8fc29d88c31c5e 0x26641c68979098e)) (q (w 0x21ac45b84b90a16 0x149670d88931072 0x267e23b847d1a19 0x1e3440f85251005) (w 0x270e4e184b48a4b 0x2baa70dc3431b09 0x38c624384910926 0x12d4719c8d70235))) (q (q (w 0x38de24980ff1c6b 0x16ca71cc491170d 0x366470c4e3b8ad2 0x289a6ccc81f1186) (w 0x10741df80b904ce 0xac0168917096a 0x38bc4bc8ceb0a9e 0x232c25c850b071a)) (q (w 0x11a43f385f084cf 0xc448b87cb17fe 0x99c675854f02f6 0x142c1c68e2f12f2) (w 0x1f6c4658d890ece 0x200c40f8e190972 0x36642c08d790f1a 0x245e2eb8aa68fb7)))) (q (q (q (w 0x131c11f8a1f0ac5 0xdb40bd836919d6 0x99c285838d12f2 0x185c40f8e190972) (w 0x200c6b98d890ece 0x20e43ed861b1186 0x99e3c6852510a2 0x34fc43681d91bc1)) (q (w 0x4ba292c0eb01ca 0x4be3b38d19122e 0x3ac0728aa30a49 0x4be2408767025e) (w 0x25e4675803114c5 0x12e4240850b071a 0xdd414689548a4b 0x245e2968a7a8fb7))) (q (q (w 0x371a133c2671125 0x12442914a7b8a1e 0x3cc63b89e49547 0x19942cd811b0e9e) (w 0x124460f87210e02 0x11dc234887f1046 0x172440e850f08fa 0x35fc46b8bfe8e43)) (q (w 0x2a9c39087b4954f 0x2072390c5c908d2 0x1c8639085c914f6 0x23f2204c4090241) (w 0x16ec2f78aa78a8e 0xc6c079856305ba 0x1b2433283630236 0x141c13f85d10e5a)))))) (q (q (q (q (q (w 0x172440447218e42 0xbcc5e987211b13 0x202a390c26706ba 0xe346784d998b92) (w 0x33c62e385c911fa 0x21cc6f34de189a2 0x12442108c59117e 0x12dc03380f9090e)) (q (w 0x474090811b0966 0x1cb439586650dfa 0x36646f085070ba2 0x243c4114e2f89a2) (w 0x18cc54b4e3d8b92 0x107c65689969c7f 0x38f4720c491096a 0x48408d806701f2))) (q (q (w 0x199447386fd023a 0x174439687230e56 0x37862688de10a0e 0x366271ec4931c39) (w 0x1c8471784691bc2 0x36241338bd304ce 0x17243cb472184ce 0x38be2e487b49bc3)) (q (w 0x121c16e890502dd 0x1bf408d84b301e6 0x390e396872b0cca 0x39162e8850719e1) (w 0x184c0d784e519d5 0x90c56d800d16de 0x264405780b10132 0x390c6ff82e1030a)))) (q (q (q (w 0x1cb4332811b01e6 0x1cac37e84b3090e 0x21546008822815f 0x158a058c31b06aa) (w 0x12446f080b1015e 0x12cc23e848108ee 0xbcc23485e70bd6 0x3cc39586fd0d92)) (q (w 0x391439686650236 0xc0c59f40af89a2 0x21cc1b083630c62 0x2a8c498897d117e) (w 0x2c61aa831b0b76 0x27940d7c5430be5 0xc0e714881c8487 0xb742dd8aa70be5))) (q (q (w 0x2c40d7862089cb 0x2bc4f284e506aa 0x24043648e3d0e42 0x484033811d0e46) (w 0x199408d80f301f2 0xbcc2688e450e5a 0x99c71e8e2f04ce 0x379a057c26717a6)) (q (w 0x22fc4398b190842 0x2c625984b70922 0x38820d7c5250605 0x1bf40d78e410a4a) (w 0x391439188e70e56 0x172441141af89a2 0x6ba272ce410607 0x2c741e341af8e92))))) (q (q (q (q (w 0x2c6423684710c66 0x13943d588671166 0x19c07c80b1035e 0x166c08e81210236) (w 0x199447389010dfa 0x391439687230e56 0xd7471e84d10bc2 0x2bc5e986170c36)) (q (w 0x99c6c482670e42 0x2c61be8996815f 0x114a08ec5c91039 0x17243ba41af9c62) (w 0x2be13380af09cb 0xd8a390c615112d 0x24c629983611bb2 0x2bc40985c904cd))) (q (q (w 0x99e7228bd2815f 0x25f603f80eb02b9 0x264625c850b12f1 0x204a205c40b017d) (w 0x8fc0d84aa78b92 0x232a0d8c20918f6 0x117c54b4b6f98c6 0x85610a86b897a7)) (q (w 0x2b4422886eb1195 0x32dc3e583970a9e 0x35e44508e1d18aa 0x2b462488bc08d73) (w 0x18825b0c47716c1 0xd2c4a782e31c1e 0x73c07980ff0f96 0x31540ce8397184a)))) (q (q (q (w 0x1ae445084b90a1a 0x207c44980af0b9e 0x359451345cf9072 0x37042dd84eb1256) (w 0x386235cc1cf0be2 0x128470e4c018a1a 0x24fc2898c7a8943 0x329c16d8d3f0562)) (q (w 0x30960e782e90682 0x31ee14f8d7d0b69 0x10943b38c6b0fbd 0x25cc20e8c7b1186) (w 0xba40f289a71196 0x31aa3efc893039e 0x230c4b9820f084a 0x1f7c30d891f06ce))) (q (q (w 0xba41ae81e50bc2 0x3fc6008893039e 0xd9e40f8c250f96 0x173e05785cf1072) (w 0x1f7e23b847d0029 0x12043d18c1f0f61 0x381c37a4c0188d2 0x31ee2e38814984b)) (q (w 0x10744b58dcd177a 0x309460f84b508d2 0x172440988230922 0x23e24b5c295039e) (w 0x1ae449580f3072e 0x309460f84691b82 0x1ed40e788230922 0x128c67b46b99c7a))))))) (q (q (q (q (q (q (w 0x17c41fa8ca7894a 0x35e62e98937160a 0x1ae671e87b50d72 0x17442c58e0713d1) (w 0x27a66128491096a 0x389c6bec27b0a65 0x1b24473836506c2 0x12d44f4872d0e46)) (q (w 0x27a62688491184a 0x204a6ecc54518f5 0x1ae64b585c90d72 0x25ae268858119e1) (w 0x33c611f823b0415 0x378625c81a313dd 0x4342e3871d102a 0x67447e4de7821e))) (q (q (w 0x313c2df82b111aa 0x204c71e87b51bce 0x73c4b586210b92 0x1ae605785cf0d72) (w 0x23561c283811255 0x1a6a69bcd37196d 0xd926f3c305061e 0x1a6a6bec3611afa)) (q (w 0x318a707c309062a 0x143447e4e1d91ce 0x14362e780af0d72 0xe5c2a786eb132d) (w 0x208c47e8c55196e 0xd742e488131c62 0xb6c02c82b28d73 0x6746f0833905c2)))) (q (q (q (w 0xba40e784b918aa 0x14344d386b88567 0x314a057c5cf015e 0x14364988d7d0426) (w 0x219428646b98c62 0x2bc6c449318922 0x287422840af8b9e 0x13922e7c6010a9e)) (q (w 0x2be057878d015e 0x287662e865b0235 0xb4c22a84b91461 0x196c47488e711fa) (w 0x2bc0828d490a26 0x1cb4332811a98ab 0x134462a8267020a 0x5642a54c55815e))) (q (q (w 0xa241118b57025a 0x3944fa41598526 0x32de6a480ae93eb 0xd926c4c10512dd) (w 0x89e18582bb044e 0x2fba6f0c3dd0a95 0x1a5c34181c3008e 0x79426888b7044e)) (q (w 0x1b1c473865d12b2 0x316c191831d0cc6 0x32dc32d88e905a6 0x32de0578c55020a) (w 0x2142710c4911b11 0x17fa65bcc55196e 0x196a714c6b30e86 0x224c6a48e2f9c42))))) (q (q (q (q (w 0x361418d8a1c9c87 0x247c465890f16c2 0x178465b835d1c86 0x207c0578c55020a) (w 0x2a5c2c84a1d98aa 0x209c24784890ac2 0x115a2b0c715059a 0x14b42b084b518c2)) (q (w 0x230c13f836511a6 0x2ebc34e86cf0ba6 0xc8c67f88cb036e 0x2dc4169831b063a) (w 0x1b1c3808b7718b6 0x256447488e70e36 0x196c33086630cca 0x2144449811b0cba))) (q (q (w 0x41426888b71006 0x158662a8a1d015e 0x318c48f8d9b1195 0x23a44738c5b0636) (w 0xd7408285e10cb6 0x315408288930236 0x316a057c561015e 0x387432d45619c52)) (q (w 0x3154057881e943b 0x2dde6198790815f 0x30ce3ba85c90f19 0x12042f840af815e) (w 0x31860e58bf898ab 0x16e4642cc851255 0x224a65bc5130b6e 0x2d944e84d9b8b92)))) (q (q (q (w 0x24044d285b70b76 0x17243d649a591ce 0x7da5b2c0df13a3 0x4c1bf41fb83f6) (w 0xe4e1ca83930022 0x1ae21cac1d517f1 0x1ae606d80e100c6 0x12440e789a518a9)) (q (w 0x35d40bb8c729c53 0x268453287410f96 0x1d9c20f86991c4e 0x26c465984b50a1a) (w 0x120471486bf0dea 0x21ac3d688511186 0x13442e48839116e 0x73c7034c738922))) (q (q (w 0x14ec14581b09aeb 0x12042fa8bf918c2 0x3186288879905da 0x17243d684811b8d) (w 0x35c639851118c2 0x31866cd80af01be 0x17c2639c38f06fd 0xe3c69f4dc7934a)) (q (w 0x31542dc8523089a 0x148e24084911202 0x1ae42868d43023d 0x36c07086bf0cb6) (w 0x148c50a87ca8d73 0x230c40186b91202 0x20e445b886b10a2 0x37c06b89d10b92)))))) (q (q (q (q (q (w 0x1ae628788f48a47 0xb6c12c850f0b65 0x1bd425a841d0d72 0xe545fc85691b8e) (w 0x172441c87ad0902 0x37c63082f30a46 0xe566cd8491015e 0x2352291c5111ae9)) (q (w 0xdf422846b9821a 0x27462fb862091eb 0x13ac630c5970be5 0x13ba6a1c5b90b7a) (w 0x113465b83a918c2 0x17243d684811a86 0x32b2630c511039e 0x172441c4d43807e))) (q (q (w 0x37c06b8c611b8f 0x2dba630c5f70c42 0x2daa714c5f711ce 0x189437086ef0786) (w 0x26dc25984b500c6 0x38a432d86f5023e 0x18842c084910bc2 0x11321e1c86b0bee)) (q (w 0x16dc2dc8d8f1c2e 0x27942a1824308f6 0xf0c0798db50902 0x35c2e487ad1006) (w 0x188406d80e101be 0xbcc6308dc70bee 0x2bc1ca8d9b18c2 0xbc19c87da8487)))) (q (q (q (w 0x26f2017c15d1996 0x230c4508aaf0326 0x32dc6c787d51006 0xbc0be88930ece) (w 0x175422683ef0e62 0x37042f8852d0b72 0x20e43d68481145e 0x2bc06f80d70b92)) (q (w 0x1954380402f8486 0xa042128395815a 0x1ec292812f1362 0x4643e5817902ba) (w 0x120405780d701fe 0x230c1b388031126 0xa3404d826880f7 0x2d5c39881d50aea))) (q (q (w 0xce4292820108f6 0x5f40ae80850106 0x25bc32d89b70ece 0x12041b3880300f6) (w 0x172441c87ad1ae6 0x90c1ae802f0c36 0xbe05780d701be 0x27a403dc147183d)) (q (w 0x4660e78513184a 0x1cac4b186fd00f5 0x1fac1338dab04fe 0x2064268881d0232) (w 0x11a44a288fc80f7 0x46629186f5183e 0x279455185430bd9 0x114c60f80f308d2))))) (q (q (q (q (w 0x1cac47389010dfa 0x46417982670e46 0x2bc268879700f6 0x207c53287b51012) (w 0xbc40588130922 0x17c42dc87d480f7 0x120405780d711fa 0x1ee03d802f103e)) (q (w 0x1ea08cc1031bad 0xbc40f896b13a2 0xd74718881280f7 0x144c1598c7a825f) (w 0xd9e21b8cf68487 0x38c422981031c81 0x1cac47386fd1026 0x37412182670e46))) (q (q (w 0x202405784d101b2 0x207403d835d103e 0x7544d243c3805e 0x20c1008d1916ae) (w 0x1d3c0be815d0a4a 0x1bf44098e311362 0x90c13387230e56 0x20741e187970902)) (q (w 0x202405780d709a2 0x1ec1ae802f103e 0x16d437a8c688487 0xacc40981b10a46) (w 0xba4288829f025e 0x29ea097c61b039e 0x38c430d84b308d2 0x1cac37e881306ba)))) (q (q (q (w 0x1ec121812f04ce 0x1344017881f1012 0x175421b89c8805f 0xe5c5f7407b8902) (w 0x26846318892825f 0x17244288b710d62 0x41463141b1820a 0xace5ac87228487)) (q (w 0x1ac44d082431025 0x202c193810505a2 0x2dba0d8c02f0362 0x124408285f70c6e) (w 0x2eac01e811e8787 0x196c1e183331346 0xb3441381051c42 0x13440f288930922))) (q (q (w 0xdbc1468d2287df 0x1f2c4db81790ece 0x4141e1831b066a 0x25bc32d84811126) (w 0xbbc40188930922 0x35c2e487ad07de 0xbc0d88105059a 0x2bc06d80e101be)) (q (w 0xf0e62e872285df 0x6cc21c87d90e39 0x268c25c87d50722 0xfbe2e888fd09e6) (w 0x114a291ce210e45 0x17441f784691b42 0x20744098e310a46 0x25ac1ae810501ae)))))))))) (q (q (q (q (q (q (w 0xd7408281ae8a47 0x99c391881311ce 0x6c4177881f0a46 0xbe05784d1005e) (w 0x7ea0d7c49113d9 0x198433186270d8e 0x196c08f41b1823e 0xc3c182855883f7)) (q (w 0x232a177cd7d04fe 0x3152291c02f0b92 0x94c50745598ba6 0x16fc2e08c848bdb) (w 0x1bbe0e78513189e 0x114a3ecc41f1959 0x9a24b5c0ff0926 0x72c144809706ae))) (q (q (w 0x26960bb8d230ae6 0x350a4e4c5bf1811 0x27462298455091e 0x17040ec8c730899) (w 0x120450082dd05c2 0x33c42a549e586aa 0x11343ea8389182a 0x27a628984810ba6)) (q (w 0x27a23ecc03f0fb1 0x27a6240844d076e 0x239c5eb87d911c9 0x1f6639586fd0e46) (w 0x4ac60a87e102b5 0xe3c1c4879f06fe 0x12042e9844d0faa 0x1fb42988cbe8fc3)))) (q (q (q (w 0xe2422649ed904e 0x279e08289e6941f 0x5740ad8165143d 0x1cc4302808705c6) (w 0x302427583a30702 0x16f421c84371256 0x73c28989e90b82 0x1d9a043c5590902)) (q (w 0x8040c98177137a 0x30544508aaf0a5a 0x11342e08a331892 0x174c4f28d3f071e) (w 0x21c40188c30902 0x1cb43ec8ac88327 0x314c03186308fb3 0xd8c1b2811f0652))) (q (q (w 0x2aba517c6c90cca 0x18c0d884f30266 0x23945eb841f195a 0x3fc51786ed0e02) (w 0x200c13f81930f96 0x35c268808705e6 0x22dc24080db01c2 0x172442888c310d6)) (q (w 0x148c0578b6517c2 0x152411140879b36 0x15cc3988c15146e 0x10dc4998c090c0a) (w 0x144c3f085c10b7a 0x374a099c5590ba6 0xd8c1b289d70646 0x27420c9c6c90cca))))) (q (q (q (q (w 0x10dc00649d189a2 0x131c604823f0356 0x26443ea838d1332 0x6c42798aaf0972) (w 0x9fc0c986ed13a2 0x38406b81331006 0x21ac45b848101b6 0x4145f088511186)) (q (w 0x32fc01f88e48267 0x196c13f89a1023e 0x35c462e8deb0d62 0x1f2c2498325174a) (w 0xbb441c81050266 0x21ac4618851010e 0x148c5b28be10b92 0x366c05780db01c2))) (q (q (w 0xe7c216841a810f 0xfc6c641338132 0x2ffc08f84b51966 0x3fc24988e5093a) (w 0x174c30a8c548327 0xbc2e488cb0f5a 0x21e04380af01be 0x12a20d8cb85023d)) (q (w 0x64a254c3c9079a 0x148e33189a10dfa 0x21c0178d791045 0x1c741c88c7a93a3) (w 0xe46377810d021e 0x121c2c7854f13e1 0x51c2f984b30a5a 0x1ca44b186fd0e36)))) (q (q (q (w 0x99c6d5827f0e56 0x35c26883910fd6 0x21fc40e80af0ba6 0x204c4e886171016) (w 0x21c40f802f1046 0x15c425289f08ddf 0x1bbc23b847d19ee 0xbc04388230ba6)) (q (w 0x302425c88fc8ddf 0xe3c09b871c90ff 0x1f5422684670f3e 0x144c43f8cf7086e) (w 0x131c47e4137994e 0x4dc1c48dd9195e 0x33fa3cfc5d30a26 0xc3c1b189d715aa))) (q (q (w 0x1cb44b186c90cca 0x1fac1338dab04fe 0x243c40582ed0f3e 0x203440c80d709a2) (w 0x20240178823015e 0x21c40e881f0dde 0x281c099874e8ddf 0x12943098aeb0636)) (q (w 0x11dc23e8cf70ae2 0x174c40e86ef08d2 0xbc411881302be 0x11f467b4133810e) (w 0x30342f884a3094a 0x25f2377c5d30c2a 0x26dc38e874f02ee 0x1994079810d021e)))))) (q (w 0x99c179872d13ca 0x35c26883910fd6 0x2f8440f8481015e 0x208c37781330f2e) (w 0x1c8c087005e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,93702598165064096694992915),(3,19949194611137382822494212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,981897982155915292),(15,5131925054316298229132587529584704),(17,10920940892388331790341),(18,130868728892618215167950853),(19,515044718053547161499015979150),(23,9335092931775525740569),(26,66799497952345728448790661),(29,103374078517964623246032903),(32,1720444884026400827),(33,1157564208629153856),(46,59847953106111429574983815),(61,1139532766213562525),(67,9335092931772841107481),(69,16913301628),(72,9961593115210722435078),(73,1720444882952626235),(87,1139537711398051860),(88,1540300898059345987),(98,19949194611138482535448580),(100,1878015339741216787),(106,100615985537171),(113,32702281216349055335019047576339806516242026922007),(137,12215107735),(139,1085495068914893005),(140,1261055727171215367),(142,131953475919984),(151,1540340479806595097),(153,626470203950785794253191880729),(155,2843685333565496402546669909687282515552706612),(158,1540282755446349903),(171,1153060609002873025),(172,42041703709569996246605453982092730513),(177,86441664383096057816621070),(180,8228238736214193242252),(195,421967749342159459622661945971799740268548),(196,1153061705090981983),(198,11363433064927097757716),(199,89464348029149190027550728),(201,32156849829845669214598772023220833537783253606404),(202,89464348029139843910148101),(203,10773348923201055662084),(204,10773348927599370608644),(206,9335097462319832473769),(215,1855552871975321687),(216,3579091732646768853000),(221,108203325431501441642864647),(222,13208377720715449131055),(224,10846928735012546469894),(225,10847144907794660253702),(226,10847144912193109417990),(238,279808000370424893023302664236),(253,226501073223688),(254,140754468380829),(255,815249400431542409),(256,72544293960510360868069524),(258,38387453493357689371549721),(262,76473118411300978417803400),(266,311992928758686608703401328670),(269,38387195238940657437827097),(271,3579091739246523285552),(272,4685981958111478120535),(273,12483674284),(275,11807303351597028188180),(289,12618144956902162227225),(292,1720444882952527919),(296,990861195576344640),(299,9445818463007429484711),(303,113260906135695),(307,13873091053102629331046),(316,1441187618913361937),(330,9408979020804250853545),(332,132504104681649),(333,626470506219255790949660500104),(336,1085468676608802961),(338,188029843783767),(340,279807395833728110513388732462),(345,1697926882869567510),(348,4685981958111276752966),(375,8194885799887981709009001524830237),(382,124258908332187),(383,1148548761762881695),(385,139650057355385),(395,307041168638452088749129302044),(396,307041168527758110209454997532),(399,14610298723676822274079),(408,1720444882952609823),(412,106115691372716),(414,140200686117036),(415,824246153117728864),(421,105015642783903),(422,140200551833772),(425,77380661434325732129390767),(428,1144019871287582878),(435,950372784764518452),(441,1153027619761234080),(444,991299),(445,178127595208773),(447,108311694327940),(448,109411205955716),(449,116008275722372),(450,124804368744580),(451,1468229558850871302),(456,76473081310645047639334937),(457,125908712800453),(458,13023761630398553096200),(462,13503584177088541343790),(467,126457663250566),(469,1062975419496824969),(472,1860056472676524126),(481,1697904892435685401),(482,9445881489759491514544),(483,15053020595190753755202),(485,112709740839044),(487,831924723608170158328480210953),(488,113809252466820),(490,810742502202318997),(491,120406322233476),(492,103367843486942513972305945),(493,869295344739147911),(503,4192854554788213234031266997245889810392317974),(504,139100570427549),(512,188022327484495),(514,13209454081026391023695),(516,544992731194359816),(517,67405252188283597323616392),(531,1002816059063685925770140729350),(546,14093884491596496093265),(549,995403831692378276),(556,69520355926838176094994600),(558,855784546662424726),(565,1010265462141191375150966882370),(573,139104060399773),(577,1139536613564719249),(581,119688342092277903713206338),(587,1585320400517718047),(590,1540281106178498585),(591,572014334193623119),(592,572004983512440852),(596,14966956190),(597,17047478430),(598,13208364209366676987945),(605,15436906723),(610,7121258456903845126292),(626,12080586776),(627,131404995559591),(646,122113314269304002955452469),(655,11437445244293988294681),(657,583945146962439827319809250264869069037572),(658,76473081517810631102955677),(659,544992735825420310),(660,15089828501747556081668),(661,1193512179262144556),(664,11437373169105750794247),(665,14905541226988472623148),(668,13429788191944442740780),(677,1080994217999302828),(678,1135039063399170220),(681,3579091732649453518896),(684,140754603188381),(685,72544293960483971649290372),(686,119688342114800850189107244),(687,13503521126143398363182),(688,4685896380920115945497),(689,8523251547150365327510),(700,1144046262788341934),(701,77380661434356521609183406),(702,1144046262788145326),(703,1144045712428351662),(705,1697926886091186270),(708,12987016794579311231025),(717,1261030437329993745),(724,4686017992406525075550),(743,7748727289405614060789395989651518),(751,1144052860663341242),(758,111229919670200759126196271),(766,945879886450987568304639893526),(786,1751936540138848260),(787,3481897),(788,1769950938648330244),(789,1787965337157812228),(790,1153027619828392103),(791,1751958533056086060),(792,1823994134176776196),(793,1842008532686258180),(794,7748447747163028619411),(795,188574767759422),(796,31435871731111196889497625),(797,3514653),(798,1769972931565568044),(799,11843318661460032880688),(800,227055460081734),(803,2251609936497483573855380341899308),(804,3350793),(807,3350797),(808,3318031),(809,3481873),(810,3547409),(811,14352044320389790793794),(812,1585336894333083677),(815,3449113),(817,3514649),(818,3547417),(819,3318043),(820,3350811),(821,3416349),(822,262470492037476332793191841836),(823,3547421),(824,3383583),(825,2547999),(826,3547423),(828,3252517),(830,3350821),(831,3186983),(833,3252519),(835,3350823),(836,163281168023574),(837,2892073),(838,163279154626568),(840,3547433),(841,14499618272979467206722),(842,12876304794493026664514),(843,1783483730447679532),(844,14942340130748496445506),(845,1819512527466643500),(846,1842030525603495980),(848,11252991316006586122306),(850,1265544484197007380),(852,3547445),(853,227052842434582),(854,1400689309610598431),(855,4058752127205888016406),(857,3547447),(858,49187358565167906820731697376048496644),(860,574474000446768719124063371396),(861,3350847),(862,756685010740740136),(868,3547457),(869,32040297760945562395926534),(870,3219781),(871,3318087),(872,1026900988382969956),(874,864771401797632064),(875,1134987379439861884),(876,14610298737421724516418),(877,1143994578694602878),(878,1080944183911415920),(879,80273342496854),(882,572008833883758630),(883,3449175),(885,188574767890526),(887,77078356138428422790832180),(888,2515281262251981717995589676318748),(889,819735405523927094),(894,3514721),(895,1139532215585701912),(897,3383655),(898,1616862092798517342),(899,3481959),(901,307042076661112988414421516332),(903,3006791),(904,80273342496864),(908,1585335794821341201),(909,3481969),(912,1157564208629399648),(914,3449209),(915,34156213174255431560069158),(919,9408978994412616229012),(920,119860593524856),(922,3121473),(923,1396163717603188767),(925,4685968442362645954608),(926,238048428613654),(931,725166955476254736),(932,869283249304879120),(933,1720497661725778023),(939,210560637919254),(945,119989097627488584571437060),(952,1085494516138762409),(957,1031424932129874068),(958,69824827285535),(964,1612345848116011055),(995,544992733879058492),(1000,1031430430090764457),(1001,138554573168781),(1002,125908847050900),(1003,9445881516150992003248),(1004,7646748225856745706123796234256388),(1005,77380587498735597859897489),(1006,2150098845719631791801134055735300),(1007,1139532215585308700),(1008,347130055963074227347068172241037763518612),(1009,131957302001805),(1010,153825244086824920865227695141825403731972),(1011,138003474841748),(1012,4685909891719199383574),(1017,138001058799764),(1023,111225344837124888237309997),(1031,69217792390001096586739844),(1037,6004063715210746853849495322828836),(1043,1491011),(1044,9408668240540568223894),(1050,122106193731489567728967709),(1056,1012738319093439244299231444996),(1062,14094852773211955454031),(1068,100617462030469),(1070,8855464075059792781364),(1072,9372026978707803414633),(1074,122416357268346466149736454),(1076,8855464076159304409142),(1078,80273342496888),(1080,1080990369707925609),(1082,138553766936697),(1095,89464347790445215033270289),(1102,98967322140813),(1108,9408663735840623812758),(1114,623976489818163862212545265694),(1116,58337423119985135690973214),(1118,623980117149097099099533393950),(1120,6004316231099598000573751083728900),(1127,1540287703919812687),(1128,8855473083358559150134),(1129,76473782525577637195653173),(1130,70126220757662196286144644),(1131,2892057),(1132,8412584591855373287478),(1133,9335092958717990576297),(1134,16913301625),(1135,3468379737509561810952),(1136,3579060201952221798408),(1137,1148524020133961878),(1138,12618009843414641926169),(1139,3383639),(1140,3383607),(1141,2287643984011888607240),(1142,154485544902678),(1143,279253415144636436),(1144,1153060609002873019),(1145,3416445),(1146,188022797295683),(1147,1720444884228038718),(1148,3468379737509561810964),(1149,423386195406536724),(1150,15302295673),(1151,1153061709319864540),(1152,3383679),(1153,572008835561537558),(1154,981885336094474395),(1155,8744567407048492089396),(1156,106115691282591),(1157,4685909891719199383577),(1158,2892061),(1159,140204712886465),(1160,2629929),(1161,140754603188444),(1162,1589822351347335190),(1163,77380587539282838315892845),(1164,4685981958111478136912),(1165,111225640025578959729721392),(1166,9445881521098123124895),(1167,1157494381789249600),(1168,132506520756388),(1169,9408668240539762811030),(1170,9408668240540568117398),(1171,7464798320405253595352206540283921),(1172,436900847076171846),(1173,8560329705973257527465),(1174,3579082725450198777904),(1175,1040432131384615062),(1176,3813863011482181966280712581187224926566129670),(1177,71939646596776401702412310),(1178,833265441161150488),(1179,140754603188460),(1180,57430876234641815261855886),(1181,1720444882952658999),(1182,572004985794330655),(1183,106115355779241),(1184,9445818439364506886304),(1185,7464798320405253595352206540406832),(1186,1153060609002873052),(1187,1148550412171165868),(1188,12349513875),(1189,109413554888838),(1190,9408979020801700700329),(1191,596757225156310956348273844374),(1192,1040432680804884615),(1193,10957874945921974403120),(1194,1153060607593160878),(1195,175934678769712),(1196,3416373),(1197,1080989263015518232),(1198,7010591510958125162646),(1199,101167352160404),(1200,1031445273094987924),(1201,544992733879042096),(1202,18135842811236782081998860),(1203,8560158544446727987336),(1204,11437373174605322436639),(1205,1540284404713381913),(1206,77077212179048040338997390),(1207,227055460081686),(1208,194070111248406),(1209,572010484829126678),(1210,8892199939422498898056),(1211,20771337592410081520240230993746149422),(1212,127558718603428),(1213,1544804498760589406),(1214,990879889489010821),(1215,11363487112520337170452),(1216,711616573571530775),(1217,144296839149656700434263349706304727998468),(1218,76171182117838041390874820),(1219,623994324093810174514053849224),(1220,8560320698773063245988),(1221,3449129),(1222,3023145),(1223,115461875015701),(1224,15504023716),(1225,1062275868309898563590751469634),(1226,9408654724793481027741),(1227,1540300898059345990),(1228,1139538264443338957),(1229,1441221704109449264),(1230,194072325898302),(1231,1139532215585407016),(1232,3514711),(1233,423386197419933718),(1234,631419243618955273224332673169),(1235,1148557006153900201),(1236,3579091739246523301948),(1237,188572754493532),(1238,140204578291884),(1239,725166955677581328),(1240,1585329197751713809),(1241,193528073035868),(1242,549700692145356836058130727057),(1243,1261030437330010129),(1244,945824577541333385854440710188),(1245,153941761531924),(1246,279807093712985176152765308945),(1247,101167352160420),(1248,1148555359906676799),(1249,34156213156237184156172336),(1250,34156139369260889183748144),(1251,138000857333908),(1252,1148545463832142003),(1253,9408830389920510238877),(1254,154487894016080),(1255,3023169),(1257,9408965508355296051359),(1258,648565628093014025),(1259,1261038134985170951),(1260,7121298997547969536145),(1261,2629913),(1262,2398346971949840908308),(1263,2398355979149095649300),(1264,1153027619828261009),(1265,572010485164728390),(1267,819741999438700567),(1268,5172640919135126879014293951717524),(1269,12987016795678822875185),(1270,51511276651187503491356198320379863044),(1271,1044961022799282309),(1272,9408965508355497320607),(1273,1261037034399662085),(1274,990879889623326867),(1275,62870636653085369849487502),(1276,4169428084752130891798),(1277,693313524393284977233418723336),(1278,1144006670839177256),(1279,137454121574547),(1280,824246153520529555),(1281,1441187618913329169),(1282,8523260544995784310824),(1284,3579082725450198794288),(1285,8117553768722198667412),(1286,648571125651152905),(1287,120960373596308),(1288,13614165527149926465544),(1289,1441220604597764125),(1290,1720444882482896927),(1291,9445872477612233072813),(1292,62870636662092569238446216),(1293,1720444884228038750),(1294,1265581320789745686),(1295,10604437637),(1296,77077544414117043620905126),(1297,1026923531727184040),(1298,7342632904285098229892),(1299,1144046262788087982),(1300,8117346605888185802900),(1301,314470321470415540720478142508),(1302,8781695141208258961583),(1304,1044962122310148135),(1305,8523224525002509770911),(1306,13577348635934729969705),(1307,9224227823600260079773),(1308,9408708773487305965734),(1309,1044962122311188591),(1310,1153060609606951141),(1311,1044962122310688903),(1312,124806919266468),(1313,62870599741582824055120008),(1314,1022418282630906004),(1315,1067447680156934276),(1316,8449626707038779580580),(1317,1080989266169765993),(1318,8523224525002509566087),(1319,9372026932528314458153),(1320,12064675088394053337134),(1321,7674638256169192398983),(1322,8449437547608159715461),(1323,1076461478293684399),(1324,76473819184913246393303190),(1325,111225861386506744800010288),(1326,1148555358832672879),(1327,1080943079768596521),(1328,9408668240540769550486),(1329,8117310574342186369157),(1330,572004985794191385),(1331,648584321401495593),(1332,1153060607593128101),(1333,115461677079162465094197310),(1334,8781650092015765151889),(1335,1148550412104114353),(1336,1148550411634647238),(1337,69277554573336),(1338,207262304419888),(1339,9445881516150320775340),(1340,1148550409084141728),(1342,9445881505701738938527),(1343,125355601207437),(1344,101167217918085),(1345,564567155918577178165346803860),(1346,1080994217999442085),(1347,1153061709319749822),(1348,13577880128860883583024),(1349,77380587534779237883355304),(1350,106115355779217),(1351,14647012062339038109700),(1352,1035953269896061033),(1353,13208440776058034642985),(1354,1720444883154198590),(1355,123314603042287727034376258),(1356,1261023840260128773),(1357,1144046262788145329),(1358,1441214007528095785),(1359,8560329705973257527431),(1360,544992733207773206),(1361,945862056898437408332463218775),(1362,80274080735352),(1363,12080586848),(1364,8412584580857035210768),(1365,572010485298987070),(1366,1396149973036507155),(1367,125351909728297),(1368,139653278580857),(1369,402943173672859393384863905456401867415558),(1370,869299739899117598),(1371,106115154485412),(1372,1080994217999442092),(1373,633901773527669408254901092497),(1374,10921089541962830520356),(1375,1153060607593136300),(1376,9445881522747390566559),(1377,125356540370998),(1378,72846230123373860933148820),(1379,125357211459648),(1381,828761848916811924),(1382,77380144848956864486310063),(1383,1867862),(1384,572010485164728342),(1385,1153061709319618680),(1386,14942159953224739758086),(1387,13208440776058035019846),(1388,981897982156210240),(1389,1144034165945630846),(1390,7674638256169058181253),(1391,1148557008100139198),(1392,1148550409083936913),(1393,7121267470701310509215),(1394,7637744768020833730696),(1395,65893984233300869403254917),(1396,115461861375458719365587038),(1398,9335079442971305689209),(1399,1396185707164459033),(1400,227057674731582),(1401,62870636590033325060661368),(1402,15301845112),(1403,140204713017537),(1404,864790645533081748),(1405,9445881489758954447005),(1406,1540314094212227159),(1407,277330608654923736974124138512),(1408,72539681652918763341316112),(1409,106115154485396),(1410,9445881522747390484639),(1411,9482446177196128600118),(1412,168797668150216573936684183442075429158916),(1413,1157493281471881280),(1414,9335137996363531542673),(1415,9445872497403442266260),(1416,210015244607582),(1417,1720444882952659003),(1418,990861195576434752),(1419,1157565308946219072),(1420,1157494381789184064),(1421,19932323944),(1422,1720568580225638479),(1423,436899747228540953),(1424,1441220604597854239),(1425,8412530531066719535204),(1426,1026940575633997924),(1427,77078319285472674836906174),(1428,9408965510005369061566),(1429,9297974246605583335548),(1430,544992731194376212),(1431,10367538570177045381128),(1432,31433842382078812268691464),(1433,1720444883154100286),(1434,1441221704109490207),(1435,9335097462319832539309),(1436,140204713058524),(1437,631415918482700567427897598072),(1438,194065480204296),(1439,14905446628855839596585),(1440,864790645533081757),(1441,8892375605650314944687),(1442,140204713058477),(1443,119860593524822),(1444,9445602261084835020959),(1445,572008834085142576),(1446,1148548762098712766),(1447,4685896368825488072733),(1448,519972560299795235629690440237428496515116),(1449,2398355975300804935697),(1450,1589840494832894014),(1452,1860056469454905366),(1453,1148550411030372524),(1454,9445881514501053358239),(1455,106115154485405),(1456,139103053660280),(1457,16912416869),(1459,9445872513900143829169),(1460,132505782591608),(1462,633902378470293667066085228703),(1465,9408879931163330027679),(1466,197366028484630),(1467,115461787156083527609933848),(1468,31433842382079911780335624),(1469,193528878342238),(1470,9408965499558397796542),(1471,9445881522748464226476),(1472,1585335794821480477),(1473,1148557009375207615),(1474,154487894032464),(1475,3579091732646768836616),(1476,408554369103544751602471739409),(1477,99515802632220),(1478,1080983771162443888),(1479,176475777458198),(1480,70126220951332925597876358),(1481,4685864843627626627097),(1482,77380661420845722727334094),(1483,572017632325910620),(1484,14610330271413866733609),(1485,9334975827192111595665),(1486,1153061709319905485),(1487,101167217918109),(1488,4685968444011913281567),(1489,711616023815725079),(1490,1396151622303997977),(1491,1396172513696210991),(1492,1396172513024851975),(1493,252559716987521837668862312452),(1494,59485224703725318499778094362798866448),(1495,1148557009375518910),(1496,3088737),(1497,108313439436965),(1498,9445872502353861976212),(1499,1139543212245418148),(1500,855785096551391255),(1501,126458804101254),(1502,9445872513900143747292),(1503,1148550411634352305),(1504,436900847076171798),(1505,869299743725363369),(1506,1148557009173881022),(1507,111225344855152483302244369),(1508,34156139369260889183625233),(1509,115457101755155197662339103),(1510,77380587552778788153360408),(1511,1044942874816946247),(1512,120960977502356),(1513,1010193228122421061514877747227),(1514,1153061709118160991),(1515,1585320400987488287),(1516,129757943226597),(1517,6752265023136403062824),(1518,815243901531111464),(1519,1860034478551121945),(1520,140204712665245),(1521,470472832268456841484048564264),(1522,10810269458237556883522),(1523,7121298998648018034833),(1524,227054990180374),(1525,1035925232349929606),(1526,563003285842878486),(1527,1540278906014588953),(1528,1126026915805282482),(1529,1261037034668236822),(1530,85837127677307999794470924),(1531,9445881516150320775343),(1532,1153060609002799278),(1533,4464580475936643088413),(1534,9445881521098660044934),(1535,1585320401323089951),(1536,12987651881299929128988),(1537,1148557009174118590),(1538,125906363785385),(1539,1071984270166999247),(1540,1148545463832297679),(1541,1148545463832322255),(1542,9445881521099398504670),(1543,100617462030484),(1544,1950120765420961833),(1545,9445881516149314142367),(1546,139105000063133),(1547,1697904892972556313),(1548,9445881522747860566175),(1549,14647165178680061501444),(1550,1044925280349356118),(1551,1585336894333091927),(1552,129757943210148),(1553,132506654990502),(1554,874055793956236134624525033559),(1555,292768064666525718),(1556,1441187619047546897),(1557,3468280650071825137689),(1558,129757943210210),(1559,1540284404713676831),(1560,1261055728110739464),(1561,1474584),(1562,14093884491596093464663),(1563,262474118335261271873208705030),(1564,27649843304),(1565,77380144848956864553558185),(1566,1153061709319905509),(1567,1135026966690889852),(1568,1153061706366836926),(1569,111225344864159681416273961),(1570,4685968444013859700798),(1571,62871706577752443885592712),(1572,626473226191728011716364329117),(1573,71335072983970160288530573),(1574,1441214007528112175),(1575,9408663734191356371094),(1576,269899643983874462136911577092),(1577,14905446628856040955950),(1578,140754468946077),(1579,99516138307731),(1580,1148557008100139191),(1581,1396163717401862169),(1582,1860034479021023257),(1583,131957436235919),(1585,1540300898059345942),(1586,13208413752811003355174),(1587,140754468946013),(1588,193528073035870),(1589,75324599894032),(1590,657600871001948200),(1591,869295345544569001),(1592,5132024103121221598290560886759581),(1594,89464348038143194538647559),(1595,77380587593332631719485585),(1596,1157565308946088000),(1597,125356406153268),(1598,1540278906014343187),(1599,1396149423549374502),(1600,1148557008368713906),(1601,1540282755445891091),(1603,990907380098572422),(1604,1396163716931960851),(1605,13503584176538181550119),(1606,1157564200911634496),(1607,139648580722783),(1608,9408884439712303276198),(1609,9297861653862831333392),(1610,9408965504507206557855),(1611,68915487044511961323389020),(1612,636378258548810373966470758430),(1613,1148550411634647206),(1614,15301812320),(1615,1540300897387798553),(1616,1540300897387995167),(1617,16912425056),(1618,16912425046),(1620,500916249433740747871160036878566971506754),(1621,1720444884026613847),(1622,3763487110841554223108),(1623,124809335308436),(1624,1148555357825917087),(1625,193520556818509),(1626,8486529194685113376822),(1628,8560226112736332939399),(1629,869296445055221784),(1630,8892402627796626940069),(1631,19948751844240868136501252),(1632,1319590975911280644),(1633,119860593524832),(1634,262474421489161483201370275844),(1635,122113314174702019414515753),(1636,76472749255711228795732020),(1637,8744747577974843482260),(1638,100617462030500),(1639,119687567288493311217205314),(1640,13503521126143398363185),(1641,9408965508355497320620),(1642,990907379897245829),(1643,124807321968794),(1644,1071983720074371111),(1645,89464347790445215167488017),(1646,738643119742304308),(1647,14094456473489391755326),(1648,9335115478367811109060),(1649,1085497268072390852),(1650,3300654586388159899674493626128887334977028100),(1651,1396163717401862163),(1652,1071984270166999175),(1653,626467786025566774630070681732),(1654,1540282755446136851),(1655,11806335077677747380245),(1657,89464975227449398050234376),(1658,69520245219352135872135336),(1659,981897982156111924),(1660,7010591510957521100935),(1661,89464348038147043567673380),(1662,111225344855152482161532969),(1663,14905446628856175190060),(1664,1540287703248461831),(1665,77078356079875578978869396),(1666,981897982156128310),(1667,8412539543764673265764),(1668,1085493417432424617),(1669,1130507972356915350),(1670,981897982156013608),(1671,9445881516150320652447),(1672,140200551743647),(1673,9335137994714465509540),(1674,5192928279893476526369305500295288),(1675,140204713058533),(1676,5132068672287477190451355664416913),(1677,1040457421158785193),(1678,132503634845865),(1679,8892168405978568753288),(1680,10330568523584068886553),(1681,66497340266405617623793809),(1682,9445881522747122106526),(1683,8744801638765108428936),(1684,111225344837137533896097839),(1685,633902378027490734059476557983),(1686,869294243817717814),(1687,7010591510957722427527),(1688,1031430429688012936),(1689,860288146289795231),(1690,6789226074075533926550),(1691,76775645023141754001875113),(1692,111225861386506744799698991),(1693,77380587593330983257538729),(1694,13208693008427788361832),(1695,824246153117728888),(1696,711634718332543063),(1698,1148555356684542047),(1699,9408699765738161119397),(1700,1261055728110739476),(1701,1148540514217484408),(1702,62870636594528677679530000),(1703,752181411314696312),(1704,9335137995816191828137),(1705,1153060608197492910),(1706,103374595031311085921034262),(1707,111225344864159680141066285),(1708,2150158273491163044391430960373764),(1709,5172633491494854327299237135769750),(1710,129757741392005),(1711,170435509936150),(1712,9297983259302731743356),(1713,1585329197751697425),(1714,8523220018653901873302),(1715,1044949475913162761),(1716,1071983718196207782),(1717,111225344864159682556985361),(1718,1441214007528112145),(1719,102266461036689),(1720,4169401061503622692881),(1722,1022608598670481769261687382103),(1723,111225344855152483302383633),(1725,9445602261634725052588),(1726,122113314269304002955452476),(1727,1261055726500126740),(1728,10921269685947455537160),(1729,1148557008569901247),(1730,1153061709319626942),(1731,9408879922918536241297),(1732,1860038328989442073),(1733,8560221604188903317640),(1735,132506655146191),(1736,9445881522748665946305),(1737,619039841861082948564440817814),(1738,8892118866382264983697),(1739,633901773896662836523845419167),(1740,105565196853312),(1742,1044961022799421573),(1743,14093884491596227657809),(1745,9372026945722454581353),(1746,9445881522747860328606),(1747,72846562344937562890952873),(1748,1080956277666684952),(1749,8855247895680609230900),(1750,106115154485269),(1751,9224358429639325401247),(1752,8855473075661977755750),(1753,633901773564580910798681702430),(1755,7121271975400583823526),(1756,1040437629077069993),(1757,539803518839196218551904116856),(1758,9445872508949119139936),(1759,42041703622902406137629995755284906024),(1760,140754468757724),(1761,9445872508951535820977),(1762,89464680079540369936924708),(1764,1148522920018280607),(1765,111225861422538290866479152),(1766,76473819441645366543835308),(1767,7637672709877039988872),(1768,31433842382078812268691473),(1770,2576128490155799620174094575067180),(1773,1265559328208117785),(1774,9408884439714383716527),(1775,828762948898234537),(1776,1080994217999040589),(1777,154485075001366),(1778,84633367599131830759137302),(1779,14905446628856040898589),(1780,1445703313302937625),(1781,3210026236889792905241),(1782,93702081588658444217532423),(1783,11843201538727361036295),(1784,15089945617330784911409),(1785,1035920281392980064),(1786,1080956277666685031),(1787,1080956277666685024),(1788,1148557009375518903),(1789,9371981909726180876393),(1790,8855193846987522646046),(1791,1022421581367271574),(1792,75566055071195379099197599),(1793,9371981942711529709673),(1794,8486529193585601749044),(1795,1022608598670481767612419940439),(1796,76773541770015293968515198),(1797,1035953266741813272),(1798,124809201172684),(1799,14905446626656480772125),(1800,77077581330115492394139817),(1801,8855473082259047522356),(1802,1824013929413140486),(1804,15301804085),(1805,9445881522746383933623),(1806,1860056471602651158),(1807,58488607957886571083148048905500074000),(1808,15237582615368918556697),(1809,423386195406520339),(1810,1540282755445891079),(1811,122416357268346466149736473),(1813,6752319066331931508788),(1814,140754468700379),(1815,10367642179909596930073),(1817,194065480204308),(1818,3579091732646768853012),(1819,3579060207449779937300),(1820,38386973832971925674164232),(1821,77380144830941916288123055),(1822,436896994691325972),(1823,2292174757820739162940198124306436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2740890,get4 s2740890 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2740890 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4dc2de899918f5 0x1bbc2e985130fc2 0x149468c41378902 0x19944db874f02ee) (w 0x4dc3f582670e5a 0xe4440482ed020a 0x4cc3cb848117c2 0x2bc06b84d10dde)) (q (w 0x207c01788230ba6 0x4441714133810e 0x24ac27583a30c0a 0x27a42e085bd0872) (w 0x4de2ac81cf0a26 0x1cac34880230a45 0x99c6d5827f0e5a 0x203440c85e10fd6))) (q (q (w 0xf0c1f74267903a 0xd9a1c8c0ff064a 0x12e43ea89991812 0x3743ec85d110ba) (w 0x202409b879701b2 0x202c13385130722 0x2bc06b84d1121e 0x124c40f802f1046)) (q (w 0x207409987b51026 0x11a458f40af810e 0x1ed440980af026f 0x208c59c80870266) (w 0x204c09b802f010e 0xbe04381330f6a 0x348a057c49b08a5 0xbc619413382ee)))) (q (q (q (w 0x99e24089a4826f 0x19b21b3c27f17f5 0x424481439188e2 0x11dc2f84335866a) (w 0xf0e2e983431a4a 0xba42bd816b12b9 0x5ae1a4837318b2 0x2c921b9cde30235)) (q (w 0x174c4878a3d08ee 0x37c47d43ef973a 0x170416d449b820a 0x11dc19e8d248a47) (w 0x149657b8543121e 0x1f022acc5c71131 0xbac1b846ef8b8e 0x28f4563471d853e))) (q (q (w 0x171c1f7479f8ba6 0x2e321f7c3491826 0x243c23b847d1b0a 0x26da1f7c34907de) (w 0x66c16147d9820a 0x112c26647e185d6 0x24242dd87e08897 0xa7c175871d1b2e)) (q (w 0x285c6e181ac8fc3 0x21fe474873690bb 0xd6e10b821906b5 0xaac5a48a8110b9) (w 0x21763f082e5156e 0x30aa47dc4370b85 0x3c422640c7818e 0x4c00680110706))))) (q (q (q (q (w 0x46a495c5450726 0x1a9409049a5943a 0x34ec2ea83928d4b 0xc6c1684393977a) (w 0xb9454081ac93a3 0x36f24f2c2ab156e 0x129468749e9897a 0x16c4217875a940f)) (q (w 0x1fe2217c26b04fa 0x11f466145b18b8e 0x2b341114a1788ee 0x16dc2eb819d1a3a) (w 0x1b520cec5170a76 0x285c12846d59a5e 0x225c6c18d850bc2 0x6e431c4251908a))) (q (q (w 0x28be2e3889e943b 0x15d40eb83a509e1 0xe962e48cc883af 0x35fa278c0cb01e1) (w 0xf1253dc3251bb6 0x2b2614f83c585d2 0x196c27788e7025d 0x414475811f0366)) (q (w 0x14961f78524825f 0x2b366098a071b91 0x12da575cde7198d 0x9b41b14b4988e2) (w 0x2bae575832316af 0x14925b2c0dd0a51 0x1e7e3cf85258b02 0x22925b2cb650b35)))) (q (q (q (w 0xf62292c8470a4a 0x239c37e89b71c3e 0x1cb4391872b0cca 0x7ea1ecc1050922) (w 0x7ae4d18e2103d6 0x1e0c08283d90ba2 0x12443fc885f1136 0x1f0471e878296d7)) (q (w 0x20bc46c885d01ae 0x7f43d2858116d6 0x211c29285c9102a 0x2db2292cc9d0b8e) (w 0x21762e98c13140e 0x1e264b187891bcd 0x1a6457f827d1852 0x1c8c381872d0d92))) (q (q (w 0x101c528838691b3 0xb3c4cb84d9049e 0x318c193810b0c02 0xc3c13c410b8922) (w 0x2c74127caff0cda 0x281e37a8bfe880f 0x1f044178a5190fe 0x2c942b5885d16fe)) (q (w 0x2d1459c846908ee 0x2dae29285c7173a 0x23a447389010215 0x17440f486e48217) (w 0xc9c5a5810b0e46 0x1964203410b8922 0x1b2437e84b51966 0x2404589872d0e56)))))) (q (q (q (q (q (w 0x75470341e98922 0x7a42e884f31522 0x321c2774407848a 0x15a40ea85bd021e) (w 0x13cc5488b431aca 0x1f0420387230ba2 0x226c5fc878314ca 0xaac0fe87a510be)) (q (w 0x16043fc810b105e 0xe1a203c5c9102a 0x94c2af80450e1e 0x2e5c2ff89e31782) (w 0x240439285d109fe 0x2c9437a86f907fa 0x11a423b847d0966 0x2dac4528491080e))) (q (q (w 0x14942c085c70ff2 0x2b547118426880f 0xe3e1c78cd4884f 0x3272292c32b16ad) (w 0x14542d54407880e 0x1cac37e84b7083a 0x95c61146e58ba2 0x15bc37284f31bf6)) (q (w 0x208c22581a70446 0x24dc2db85bb15b6 0x11a429d8a3d11e2 0x17244a2847d08ee) (w 0x17442798c2c84af 0x124425986f90e4a 0x11a412b8a3d0b6e 0x95e203853b128a)))) (q (q (q (w 0x1b9612b89e9080d 0x16aa387cc3d080d 0x37cc2b384f30856 0x20b419f82e28acf) (w 0x6cc1b1831b064e 0x10bc50a81f10f7e 0x15bc36486911202 0x1744111872d0e46)) (q (w 0x112c0c581a9034e 0x285c2b385c91026 0x23c44a285b70b76 0x21143878897147a) (w 0x14ec12b87f70dca 0x3745844257880e 0x4144eb811b080f 0x2b7c1a486ee885f))) (q (q (w 0x1bf45bd84870926 0x292c57685d10e56 0x352406e862a8acf 0x2ad46678ce713ae) (w 0x5ec55d84210636 0x29cc6b1876b096e 0x21cc46387b1191e 0x12042348567117e)) (q (w 0x124c39686650d66 0x174439586fd16f6 0x292c2d88aed0bc2 0x38f465d4567958e) (w 0x1eda2b7c491066a 0x1d12372c76f1a92 0x1d42377c78b1362 0x1bbc08d859b020a))))) (q (q (q (q (w 0x5ec3ed470f8922 0x15bc372870f0ff3 0x8fc5d9456f85ca 0x15ba372cb0f089a) (w 0x17fc18d86e501ae 0x1cac33289010dfa 0x2a2c2e8872d0e46 0x17d42f885b911fa)) (q (w 0x159c24885b11496 0x1bf425948f184ae 0x23c423485d10e56 0x95c2b384911496) (w 0x32ac34c4567958e 0x23c61b28d7d0b0e 0x12d46598b1d145e 0x1cac37e872d0d92))) (q (q (w 0x124458888e70162 0x292c2e887231202 0x17c42e98ab093d3 0x1bf425984691577) (w 0x163a576c5d10e56 0x1c2c3368b0f84a6 0xc3c2e3885f16af 0x1ca438d8a350bc2)) (q (w 0x123c17b827f0ba2 0x18425b5c4210912 0x2dac3d889371512 0x2aec2348481096e) (w 0xd8c18d8aed090e 0x1b24517827f12c6 0x1c6c39586fd0e5a 0x16c452585d10e52)))) (q (q (q (w 0xbbc32c86989513 0x1a1455942ef9966 0x11449888650632 0xbbc498c99708a6) (w 0x24ec1af8a2f1436 0x149425a8b1d0bfe 0x1a4436485e113d2 0x16c439586fd0e5a)) (q (w 0x2c4c58888e70162 0x1c8c4808a890922 0x95c2b38a4b0ba2 0x545f08ad88acf) (w 0x243c6c2899e802b 0x27a63f788071b06 0x95c42783ef1b49 0x2b046d243ef8ace))) (q (q (w 0x1cac37e84b3090e 0x174c2f884690ba2 0x159c4f483ef0a0e 0x124c60c87b89513) (w 0x1cac37e84b3090e 0x17c42348a890ba2 0x27a41f785070ba6 0x38f43c843ef8ace)) (q (w 0x17c42dc844d01ae 0x124c2598469071a 0x293c5e3876a9513 0x24243fc8a4f918e) (w 0x1fe62fa852d0a8e 0x275c06e80d90c55 0x1b64172883d1a92 0x123c244842113c2))))))) (q (q (q (q (q (q (w 0x358c25984b70ed6 0x1f3c3fc879108d2 0x199437e871b1512 0x1744396872b0e52) (w 0x1ec44638873117e 0x27a42e4882303fa 0x95c1f788551b46 0x3740c943ef8ace)) (q (w 0x36b43f641939c7a 0x1fe624883351c7a 0x33b44d8801b13d9 0x239c37e811f1a92) (w 0x1c8c39586b30cca 0x41416684910e5a 0x1d046cf897293d3 0x27a42e884531342))) (q (q (w 0x27a62488801020a 0x1cac3a686fd1361 0x36fc17285d113c2 0x1fe43d989e90fda) (w 0x20042e487eb0ee6 0x166a3fcc491097a 0x2c0c58e8b0101ae 0x20dc25a8cb30cb2)) (q (w 0xf6433289010dfa 0x124439687230e56 0x7aa1ecc8b310ce 0x278624881eb820a) (w 0xb6c36ec1d90db9 0x2c0c155833901ce 0x278441b8ab385ca 0x36c425c8b371b3a)))) (q (q (q (w 0xf642e884f31bea 0x172440e81fd0f56 0x159c1f787f90f16 0x38f43e143d984ae) (w 0x1f6c3ea817b01ae 0x17c42dc875f0f0a 0x5fc519870e8ebf 0x2ba41b88a8d12aa)) (q (w 0x7f437280d70ade 0x17fc18d875f026e 0x16e42dd85d71436 0x26c423485f50be2) (w 0x199448086fd0966 0x174439687230e56 0x95c3fc83d90a0e 0xf661f784910ace))) (q (q (w 0x36022b7c1d905b5 0x142c60346e580be 0x17ec56c88490a9e 0x37042a285d51436) (w 0x12cc23485f50be2 0x1c8c39589010dfa 0x213c28384910ba2 0x95c1f783d90fde)) (q (w 0x6e435743d98ace 0x196458e869887df 0x1cac48086fd1966 0x174413a85330e46) (w 0x1c3e24889630f8e 0x1d7e13f850712c5 0x12cc3e484871831 0x174439586fd17fe))))) (q (q (q (q (w 0x231c2e985f108d2 0x37d46058db08f87 0x11dc5c687c309e6 0x174c49b85f10a8a) (w 0xbcc55147c3918e 0x318c3d580f303fa 0x17c449d883703d2 0xd7429284b308d2)) (q (w 0x124440088b310ce 0x1b2412b85670f86 0x1c8c48088e70e5a 0xf642e8872b0dfa) (w 0x28b42ba8b8c8fb7 0x15d62f88abf0baa 0x307c4ff86dd1849 0x36742ba84690bd2))) (q (q (w 0x26640858837026e 0x12e42638991047e 0x13cc6fa8db1071a 0x95c40087c30fb6) (w 0x27b22bac3d90ace 0x352408f80dd01b2 0x2c143f68773020a 0x2ffc3ca87b3094a)) (q (w 0x249c2348481133e 0x1acc40385d30be2 0x1cac37e872d0cca 0x17a62e887290e36) (w 0x11a42c781890965 0x174c49b85f10a5a 0x12242108b568313 0x11a425984b7091e)))) (q (q (q (w 0x352412982148dbb 0x2ed429680d70b1e 0xc3c41186dd0bea 0x199425e85e106ce) (w 0x1e4443982f7146a 0xc6c0c4875f1512 0x9fc39686c906c6 0x1cac37e87290e36)) (q (w 0x7f418146dd8ba2 0xc6c0c486dd0f62 0x1bf439686c906c6 0x1ca438d827f0e56) (w 0xf642b385e90ba2 0x30244cf41898aea 0x174c6d885f10972 0x13cc2838da31bea))) (q (q (w 0x15d42b382570312 0x1e547138de68313 0x23c469c81fd1436 0x107c22287eb0ee6) (w 0x1fc465984b50b92 0x239c39686c90ffa 0x1ca438d87231202 0x12442e8872b0dfa)) (q (w 0x2f740eb8d0c8bd3 0x17c45da8abf0baa 0x28ec5cb46dd8972 0x1b74234899f073e) (w 0x266424885c90fd6 0x12e42638991047e 0x13cc6fa8db1071a 0x372c49845e98bd2)))))) (q (q (q (q (q (w 0xc9c20f844505de 0x1d7c2928b4b096a 0x1a44364827f0bc2 0x1c6c39586fd0e5a) (w 0x2c4c47380b10e52 0x174439189011622 0x6242f484910a0e 0x95c2b383d90aea)) (q (w 0x2a9a177cc9d0313 0x6621ecc7a303fa 0x1a5c0f88679003a 0x11162aa81b919e6) (w 0x163c2a789570c19 0x1cb439486c90e36 0x9442e8827f0ba6 0x22446fb87f705de))) (q (q (w 0x225c49b852d04ae 0x283408f42518312 0x1c6c6e5456782f6 0x75c2e8888b0e52) (w 0x3bc55f8cc30e22 0x151c2a285d501ce 0x17c46e08bb50a5a 0x15441f741d78bea)) (q (w 0xb4c66c845687df 0x31722bac4b9020a 0x163c2a785750bf2 0x239c39686b30a5a) (w 0x1744394871b0e46 0x15d608283ef1116 0x1a41ba828d0eb5 0x69c0fb89090446)))) (q (q (q (w 0x16ec2eb844b0316 0x222c25c85750bde 0x32843df856707de 0x1cb43488665020a) (w 0x1e042e8872311ce 0x2ee408d457583ae 0x69c06b81f10672 0x337469682e50316)) (q (w 0x1a443328575105a 0x204c3c085d10e5a 0x27441ba4575908a 0x41465087bf0ace) (w 0x239c39686650d66 0xdd63c085d10e46 0x337417281a71af5 0x15d41358375105a))) (q (q (w 0x1fdc17785c91026 0x94412b88911bee 0x109a1bac189108a 0x163c6f385f91c4a) (w 0x1c6c1b1852506ca 0x1ca4364866511ce 0x1e042e8872d0e46 0x9fc446885b0a5a)) (q (w 0x17441938a748acf 0xcfc348881a8aeb 0x17443df872d0696 0x15d4416878114ca) (w 0x112c0c581a70352 0x159c2f785b70b76 0x37dc2e4881303ae 0x22441ba827f04a2))))) (q (q (q (q (w 0xbbc0c487f704ae 0x2b8a0c4c18907b2 0x30520ebc9e5052e 0x5741008a7f138e) (w 0x9461f880ed06da 0xd941b0827b19fd 0x258c41a836284af 0xcac1248362852f)) (q (w 0x185440389fd03d2 0x1b243fe87f10b02 0xbbe39189010e5a 0xd8c6f385ed0be5) (w 0x640a5437592c6 0x19bc33280dd0242 0x1a64210894287b3 0xf6403e444b86ea))) (q (q (w 0x2d220a7c2fb029e 0x294c35e45678842 0x1722bac17715ba 0x1af4153806f03a6) (w 0x15d460a897d0476 0x4140bb87ed1402 0x114c3d9839701e6 0x107c378849d08a2)) (q (w 0x32cc25984b5083a 0x12043fe87f10bc2 0x18842e988010f2a 0x340a02ec18906ba) (w 0x11d22f4c48101da 0x2d9457f44758d2a 0x12d458e83c718c6 0x17b624886591966)))) (q (q (q (w 0x17e60c4861b158d 0x171c42386171149 0x75464846958922 0x12041008c148d7b) (w 0x2c642f6878a8403 0x1f0e03385288dbb 0x12c236ec8b30db9 0x2a62258c42108e2)) (q (w 0x75c47e47db80ce 0x1d74554842f105e 0x19644d887c1163a 0x185c0c988a50966) (w 0x171c44d88470f06 0x178447a86dd0962 0x2404473872d0cca 0x174439586fd0e46))) (q (q (w 0x2c720ebc6951496 0x1bf4391842f9202 0x120412844b18e56 0x4dc1d8889884a3) (w 0x1e9430b8251114a 0x1c8c2e3889f108e 0x17e40eb8a4b0ba2 0x62434a81890b62)) (q (w 0x94658888be83af 0x11522fcca351165 0x9f444746958a52 0x12040768a828ff3) (w 0x149432c8b509037 0xc3c36489010dfa 0x1cb4391872b0962 0x1c3e24885d10e1e)))))))) (q (q (q (q (q (q (q (w 0x239c480865f0bd9 0xcac12786bf0d86 0x2bfc13e8b4b0642 0x93e2488659096a) (w 0x114c2af85290e29 0x240429287db0bf6 0x1bd4364866511ce 0x13fc248824f0e02)) (q (w 0x1b9c4cb424f8e1e 0x12d458e83ff0e7e 0x2404426455f8922 0x12442af86f511ce) (w 0x1d72127c24f0abf 0x2be40bb818b0ff2 0x172440a80ed1036 0xd742e8872d0d22))) (q (q (w 0x93c3d28a650f82 0x62430a88a50f06 0x75c44d885f0b02 0x1b423fcc5c70b62) (w 0x359411181d9034a 0x594096812b05c6 0xaac53f815b02ce 0x3b440d882f15f2)) (q (w 0x1fe454881370216 0x1f0412787a50902 0xd742d8878314ca 0x160442f889b03ae) (w 0x171c0c48615114a 0xc3c13a836482cb 0x174427f89b9034b 0x1be436489010e4a)))) (q (q (q (w 0x124465987010dea 0x37346c947f98782 0x1f0411280f30556 0x28544dc8453105e) (w 0x13cc54884ff0216 0x1c942e485d1102a 0x1bd437c88e71202 0xf043fc87a51966)) (q (w 0x1854452849102ca 0x75c2d881890b02 0x11b4225410b8b8e 0x1bf439686c908d2) (w 0x1744394871b0e56 0x12cc2448b5682cb 0xc144a1841f02ca 0x17843af8363061e))) (q (q (w 0x18842e9885f1136 0x227c13f818906ba 0x1b242d881d70b8e 0x1c6c39586fd0e5a) (w 0x42c52585d10e52 0x2054185863c8783 0x5dc19b85e90d6e 0x127422987c1020a)) (q (w 0x226c2f084b308ea 0xbdc3d285f710be 0x5dc2f488148897 0x124c34c87c118a6) (w 0x94c3c1844b0912 0x305420f852d0b1e 0x226c3af83631286 0x1cb4364827f10be))))) (q (q (q (q (w 0x249c3ae872311ce 0x1bf444f87290e36 0x1e942e985d10e56 0xd7431085b10782) (w 0x42c52581d70312 0xf8c25b43c18b8e 0x1c6c1e0842119fa 0x174439587290dfa)) (q (w 0x171c0858a4b113e 0x2f8a085c5b103ae 0x2c0c17282ab0352 0xec43fd81371322) (w 0x64c3f687b30682 0x239c37e877313d2 0x1cb4391872b0cca 0x1fc408585e10ba2))) (q (q (w 0x185c4fe88070ffa 0x6243f7861b1002 0x4dc4f48dbe8327 0x64c6fa8db10ee6) (w 0x186c30b8807097a 0x64e08581890fde 0x1fec3f68b5f026d 0x1dcc2298a1b020a)) (q (w 0x201c39188e71202 0x186c400861713fa 0x15d20ebc7950312 0x24cc6868089081a) (w 0x367459b815d0f66 0xcd421c84371332 0xdac49a836d020a 0x36fc6d8844d195e)))) (q (q (q (w 0x13cc6fa80ed07e2 0x75c2e485d10fd6 0x12f40c987950902 0x185c4fe838d100e) (w 0x42c0c487ef0c36 0xefc0c586e48327 0xe3428a8bb70b5e 0x32ac228854f072e)) (q (w 0x10743bc85ed0de2 0x124425884b3096a 0x14ec5858b191096 0x6242f085810c36) (w 0x1a4433281930216 0x1c8c48088e70e5a 0x75e2e8872b0dfa 0x114422980450d95))) (q (q (w 0x22fa225c5a90783 0xf022bac84b0c2e 0x2c5407c87db198a 0x1784228845314e6) (w 0x1c8c473872d0cca 0x1bf4259846d08d2 0x112a1e0c5d10e56 0x11b420f83c11622)) (q (w 0x23d425984b50dba 0x239c39686650bc2 0x1cac37e87231202 0x210465643c18ba2) (w 0x46c08f80d900c6 0x1c8c473852908aa 0x112e39686650fb6 0x316441f45a9878e)))))) (q (q (q (q (q (w 0x15d42d4882710e6 0x1244247848914e6 0x17442f083c1090e 0x5b40968a8c8783) (w 0x1b6c04e806f017e 0x2ad44be89f515b6 0x4143a484830f9e 0x1e443d8876b01fe)) (q (w 0x25b20b6c0f30c2e 0x209425280990e8e 0x3fc0828ad90f72 0x1d4c3bc879b0906) (w 0x114c079816d0c42 0x107c21286f108b6 0x23d42f08b190aea 0x4722d8c41d08d2))) (q (q (w 0x1e2c0828b0716be 0xefa2f6c5e10f56 0x2644285818b157a 0x19c0fa46dd871a) (w 0x1e140828529038a 0xe1c34286d30dba 0x17b450d858710ca 0x114c1298397008a)) (q (w 0x1bc454a8cab08a2 0x17dc58884b10c42 0x12cc25a841d0b62 0x1cb434885e111ea) (w 0x1bf4391890111ce 0x75c1e085d10e56 0x12c60c4810b0326 0x35c05f828d0265)))) (q (q (q (w 0x1b6c08d809900de 0x120c4be816d15b6 0x358c25b876b083a 0x1ec0bc89f508ea) (w 0x1ec464788730902 0x19942f086170f22 0x121c39586fd0e5a 0x5b6244848f0922)) (q (w 0x4cc05f825b14d9 0x115406b805f072e 0x1cb4332811b023e 0xa3604c872311ce) (w 0x4140b986051931 0x2b6404c828d01e6 0x1d4c3a3841d0906 0x120403d8d63096e))) (q (q (w 0x1de43cd87b908ea 0x15d40b6883f0c42 0x123c24484931632 0xf0425884870922) (w 0x42c0c485e103ae 0x174439586fd0326 0x1b6c1d08a6c82db 0x1d2457389f515b6)) (q (w 0x1ec46478a4f00f6 0x124c24884870c2e 0xa36216828c83af 0x1ec3a38105002a) (w 0x1e6c3dc87531932 0x153c0eb86210ef2 0x16542c6826b0502 0x159c25b846907c6))))) (q (q (q (q (w 0x124c58c85810842 0xf7465984870922 0x1ca437e871b02da 0x6242f085d10e56) (w 0x2f6442440158326 0x20da0b6c61b0a76 0x367459b8ab303d6 0x36c425c81371b52)) (q (w 0x2c64248816d109e 0x54279850709fe 0x42c0c485e10326 0x5b62e48816802b) (w 0x12ca0c9c1b50739 0x2c3a0ebc48908da 0xc1434e81eb8e16 0x2a5c20f8363061e))) (q (q (w 0x1cb4364827f0ebe 0x32cc25a87290e36 0xe762e8872b0dfa 0x7ae18781eb1bcd) (w 0xf1c5808529136d 0x1f6c09e83c19166 0x1cb433288010f16 0x23d465984b503ae)) (q (w 0x1cac37e872311ce 0x101446c44b18ba2 0x131c38784b91162 0x14ec28a82ef04a2) (w 0x23d41c684b10c2a 0x42c0c484b51966 0x1c8c480870311ce 0x174439586fd03ae)))) (q (q (q (w 0x123c2d44405802a 0xe5c2278de48963 0x136c0c984de8aeb 0x107422587150aea) (w 0x22c42588471096e 0x1e4445f84c70972 0x14ec28a82ef10e6 0x1c0c39686650c2a)) (q (w 0x1cac37e81d70e46 0x64e2e8848f0922 0x174445988670b51 0x17cc2618af885df) (w 0x46c06b85c9103a 0x42c1c6844f0aea 0xd7431085d30f16 0x22a2258c189002a))) (q (q (w 0x1724270881d0366 0x20dc07989f10a9e 0x239c2588bef08aa 0x1f2424387230e06) (w 0xd7431085d30926 0x12dc20e872d0cca 0x20043c582ef08e2 0x624085838d0326)) (q (w 0x540eb8405091e 0x12c62e8872b0dfa 0x12fc2d4c2ab1901 0x2bac57c88370876) (w 0x35c2e48ad5103a 0x113c1cd85750236 0x42c1c686650d92 0x219c00a835d0c42))))))) (q (q (q (q (q (q (w 0x6243c588b31002 0x5d44828c4e8b63 0x2fa427080f30366 0x20dc1aa89f10a9e) (w 0x2e3404c85b1143a 0x1c0c39684b108ee 0x1f2424381410e46 0xd7431085d30926)) (q (w 0x108c3b2841d07ba 0x1e2c1778471096e 0x1bf40eb848f1002 0x17441c681930e56) (w 0x6240858015080a 0x17ac21b8e008963 0x69c2638b8d0446 0x142c09b8c951812))) (q (q (w 0x12c445584b91322 0x1f242e982ef07ba 0x64c31088010f16 0x121c2478493071a) (w 0xd740858189080a 0x174439586fd03ae 0xfc5844193802a 0x14a408d811f08ae)) (q (w 0x19b43e382fb07b2 0xdd4139827b1bce 0x1ff43b98a970d32 0x1cb433286c90bc2) (w 0x159c0eb87290e36 0x11a439188e711ea 0x1bf425a841f0966 0xe7201fc5d10e56)))) (q (q (q (w 0x178447a803f0bf2 0x1ca438d872311ce 0x174439586fd03ae 0x95c3f6403f8b02) (w 0x153c13989f11bce 0x178425b8ca902ca 0x1ca438d872d0d92 0x1fc43fe86990ba6)) (q (w 0x174439586fd0ace 0x19b40a787c685df 0x19bc139827b1bce 0x195c32586990e5a) (w 0x174439586fd0ace 0x258c0f58362829f 0x1a6417784af029e 0x1fc43fe87730f66))) (q (q (w 0x159c39686c90bc2 0x1cac37e85d3124e 0x121c2e887290e36 0x139c36e886283d7) (w 0x3cc2a78c4f09b6 0x1eec22a89f10556 0x2d5c1be8827101a 0xc3c1828943083a)) (q (w 0x9fc3af836706c6 0x123c24981eb0bf2 0x18842e9803f090e 0x75c0c985810ace) (w 0x42c25e81890bc2 0x1a44364801506ba 0x1c8c38188e70e5a 0x1ca438d872b0dfa))))) (q (q (q (q (w 0x1454670403f8ba2 0x11a40c9c53b071a 0x174439586fd0966 0x2e342a28c1483d7) (w 0x41441b8c491962 0x116c24e84530f92 0x1e2c2e9813d0de2 0x7ac31087ab1166)) (q (w 0xd7408581890bc2 0x239c47a8cb3007e 0x5425984690e46 0x174439586fd096a) (w 0x1dcc02e874c827b 0xfc39188e7002a 0x12d409e84250b02 0x1762e8872b0dfa))) (q (q (w 0x74116852b00d5 0x1e1426c81f503e2 0x92035c3970dba 0x8c411680670046) (w 0x1b3431e862906f6 0x3e408283370d6e 0x163c129806b093a 0x114c228852d008a)) (q (w 0xd8c37882f70be6 0x17413f8a350ebe 0x107c31085f70ba6 0x107409e8581084a) (w 0x12d465988f508d2 0x12f40c485e10966 0x1b2400a835d0216 0x1c8c473872d0d22)))) (q (q (q (w 0x1ca438d872b0dfa 0x1fb2012c03f0ba2 0x3cc082817306aa 0x120c6868099051a) (w 0x121c03d84810ba2 0x2004493874d02ee 0x1e543d985d30c2a 0x42c0c4877313fa)) (q (w 0x1c6c39586fd002a 0x124c01f85d10e52 0x16dc60a4045804a 0xe3428a805d898e) (w 0x124430a853b0f62 0x9f4011859a80d7 0x1b8425b84290782 0x22cc433865708ea))) (q (q (w 0x1d940bb828c827b 0x7ae3968665136e 0x41441b8cb11891 0x4f41ee8b8d03d6) (w 0x1f242e9848100f6 0x1ac31087ab0f16 0x1a44332835d0bc2 0x174439586fd0e5a)) (q (w 0x124c244848f090e 0x163c0dc8c8a80d7 0x1aec389833703e2 0x1a64109822d0466) (w 0x108417b8b57152e 0x3cc2a389b4827b 0x1d544d78455182a 0xdf4413879d0f76)))))) (q (q (q (q (q (w 0x174c4a18927027a 0x28d43af862106c6 0x114035858104fe 0x124424784890926) (w 0x178401f8025090e 0xd7408584bd0312 0x1cb434886c9002a 0x1cac37e872311ce)) (q (w 0x962e887290e36 0x11a45cb84d31251 0xd2c6ff82c10faa 0x1fec10d87ed17b6) (w 0x6a40d385bd0972 0x1fac1c68bb7098e 0x201c53285c90f66 0x9427980150ee6))) (q (q (w 0x42c29d81890c2a 0x229c3fc824e807f 0x37ec43187850f4e 0x13cc1c684c70972) (w 0x9400a803f09fe 0x14ec0c486150b02 0xe3402e403f8216 0x13cc085853b007e)) (q (w 0xafc3ea403f804a 0x441c140458b86 0x10e4035c43700bb 0x30246ce85eb008a) (w 0x264409b8999098e 0x36c41c685d30972 0x62401f8df50c42 0x13cc00a835d0216)))) (q (q (q (w 0x2f646fd403f804a 0x4f627986150a76 0xab4180813500d5 0x17ac1118045069e) (w 0x131c60481a9034e 0x325425c81371332 0x36c41c689910ba6 0x4f46fa86211bfa)) (q (w 0xfc24384910926 0x541ae802509e6 0x2fe200ac1890216 0x107423485b30ad2) (w 0x9630d84b50966 0x12d4259846d152d 0x379c1918c4c807f 0x42e34c806b84ae))) (q (q (w 0x2bc209ac61b1875 0x33da09ec36f0636 0xe4c23b847d0b92 0xa7c09a85ad081a) (w 0x4d629d85170c36 0x18aa083c1070ec5 0x379c12b41eb807a 0x8b630b8b5c8427)) (q (w 0x1ee2118cbb10ba1 0x95a127c7b718b2 0x42a177c69918a6 0x11dc48943378ace) (w 0x146c5828d2b1a0a 0x2fca1a7c615173a 0xf8c23a4367820a 0x36c319436f8b1a))))) (q (q (q (q (w 0x1cbc40c437581c2 0x11b4584437b9096 0x12cc659845707fe 0x108c5a44393896a) (w 0x19140368393199e 0x6c06c862b0c52 0x213c52e858c8727 0x2c2459c890f07c6)) (q (w 0x174c2f084b708d2 0x1cbc5f08796873b 0x8046b187468783 0x7f459c8961162e) (w 0x1ee43cd880b0902 0xc6c1ce84af0782 0x121c24784890926 0xe4c0038ced155a))) (q (q (w 0x35c00d853106f6 0x7942f0811b023e 0x4142e982cd104e 0xe764b08d0286f7) (w 0x239c37e871b06f5 0x1cac39486b30cca 0x29cc2e8872d0e46 0x17dc00a85e10b92)) (q (w 0x209c0eb833686f7 0x5dc1ce43c1859a 0xf043b6839d81da 0x1e2c212841f0e8a) (w 0x12d425984691672 0x1bf439686c9002a 0x21fc3b787870e56 0x1dd41bd85d10e46)))) (q (q (q (w 0x217437f43d98b92 0xf8e30a8b9d1672 0x1d143b684810739 0xf8c3c589270782) (w 0x1dbc3ba83d9091e 0x1b242e980150f0e 0x1bf4391887f0e5a 0x1744394871b0e56)) (q (w 0x258a1ecc5c906f6 0x1c65f8147014e 0x209c67684b50966 0x1bf439188e7059a) (w 0xf8e00d85d10e56 0x22cc68b85c71135 0x540f285e10726 0x1cac37e872311ce))) (q (q (w 0x17443968665023e 0x1e4c30a81fc87ff 0x1e5a202c7b50f92 0x1f7c59c442398aa) (w 0x1854609842303fa 0x258451744238ba6 0x108c40e87ab0902 0x1c556831b080a)) (q (w 0x35c43f882707fe 0x1c8c35985310036 0x1cb4332811b023e 0x17241ec81050ba2) (w 0xffe00a837b059a 0x101600d80d9197d 0x18f454b827b1285 0x1f1403686450c92))))))))) (q (q (q (q (q (q (q (w 0x2e6c67b442383ca 0x120403d8177051a 0x12da146c7970e9e 0x1c6c39586fd06de) (w 0x29743f2836f8e52 0x9ec48d44298f52 0x1431e8a9709b2 0x19240bb867f0ec2)) (q (w 0x1b410086450c86 0xa34214848112c2 0x93418d831d0846 0x1c6448aad08aa) (w 0xffc2c08927080a 0xf8c243848f0912 0x47c06b85310036 0x17841ec81050236))) (q (q (w 0x174c413801503ca 0x239c39686650d66 0x1cac37e872310fe 0xdec2e887290e36) (w 0x1f82002c5c9059a 0xa7409e428d8c36 0x24d414686ef02f6 0x1dbc37e85c90eea)) (q (w 0x174419a87230e56 0x12443bc801503ca 0xc0a09ec0050f22 0x21541c987b1098a) (w 0x114c2488c8f117e 0x46c08f80d70a62 0x1acc33288e70dfa 0x174439687230e56)))) (q (q (q (w 0x7942f0813d020a 0x141668827002a 0xe1c3678684827b 0x3624391437b8386) (w 0x145bb43878ba2 0x4f42e887231202 0x208c4b08ab0827b 0x14c41c98c010b92)) (q (w 0x90c08f80d7117e 0x1bf409e81050236 0x1cac359866511ce 0x142e8872d0e46) (w 0x7942f082cd104e 0x171c3c14005802a 0x543ba8c05027b 0xe4e2e480050eee))) (q (q (w 0xf6628c838d077d 0x24a2106c5190419 0xe3468943e388e2 0xc6c48143ff8342) (w 0x108e17383f0880b 0x185c564816b0785 0x542e488091016 0x23f20b5c137000a)) (q (w 0xf6209ac015026a 0x23f403b82b9072e 0x12d44d8841d0e9e 0x4d440e83b10dea) (w 0x5ac2e488231016 0x4d609b816d002a 0xf6202ec00d00b9 0x704632416b854a))))) (q (q (q (q (w 0xfc2c382730d0e 0x12cc391870302ca 0x1cac37e84b5083e 0x56462342a58ba2) (w 0x116c6ad84a519ee 0xa943cb86f102ee 0x107465988f5102a 0x12d420f84b308d2)) (q (w 0x174c493874f00ee 0x3cc40e87290e36 0x3fc3da83550206 0x1cac37e881908a6) (w 0x7942e8872311ce 0x1dc0b588090bc2 0x2ce440e89270e9e 0x1400a85d30b92))) (q (q (w 0x239c394871b026e 0x11a425a841d0e46 0x174439586fd0966 0xa5a15cc393026a) (w 0x75c0f486990492 0x23d4480872d0d92 0x1bf4659872311ce 0x7a62af85d10e56)) (q (w 0x20544838da718e1 0x153c2e3881d0bc2 0x7a43cb86f11956 0x12d420e881d0a36) (w 0x157c40484b308d2 0x29943da85e11202 0x23d439586fd1966 0x160c2e8872311ce)))) (q (q (q (w 0xae412885c91046 0x1c8c4808005002a 0x5b41c981350ba2 0x141d24135826e) (w 0xa5e09a8491090e 0xd5426d85d314b9 0xdf441388730f76 0x159c2e38ca88573)) (q (w 0x1bf4244848f06de 0x1744394871b0e56 0x53c3c4836286df 0x1c8c381872d0d92) (w 0x5620a7c6990ba2 0x5dc52180bf1892 0x1dc0a787970902 0xdbc20e84af0842))) (q (q (w 0x317c40e89270e9e 0x174c30986150a9e 0x20643da8355160a 0xae42e488091046) (w 0x1ca438186fd0e36 0xa5c2e887230e56 0xe4c00280150bc2 0x123c2488487026e)) (q (w 0x5b409a84930912 0x253441b4135826e 0x12ec640414f904a 0xb1460285f10882) (w 0x2c5c0a782e70556 0xd5422e414f8ba6 0x3fc59c87c9106e 0x1c8c473845301e6)))))) (q (q (q (q (q (w 0x1cac37e84b308d2 0x5400281350ba2 0x301456341598726 0x20ba1b7c825052f) (w 0x1c41bec5c71a62 0x3bc07389a70de6 0x4d400280150e5e 0x7041cb84e0874b)) (q (w 0x20bc2c3827307b2 0xfc15281650d0e 0x12cc391870303ca 0x1dc25a841f083a) (w 0x1ca438d89270ea2 0x5962e8872b0dfa 0x1d440b2839d0f31 0x1ca438d892713ce))) (q (q (w 0x12cc23481590ba6 0x1c8c47384530206 0xdbc2e8872b0dfa 0x5409a8005074a) (w 0x377c53041598726 0x114c079815905ce 0x4d42e8872311ce 0x351c4df4159802a)) (q (w 0x34f417382ab05b6 0x1c8c38181591066 0x4d400280150ba2 0x2fe431682a082b3) (w 0x67451e416585d6 0x11dc23e8c971a0a 0x7f40bf816508d2 0x20dc583828d1282)))) (q (q (q (w 0x1400a85e1104a 0x186c38e4165826a 0x7c3dc419d9786 0x7e17380f301fe) (w 0x5409a819d052d 0x7046028a2e8383 0x59609a8165002a 0x26c43a8807706f9)) (q (w 0xec437a41c1904a 0x1400a883d0382 0x7060ac8165026a 0x171c229897b1149) (w 0x17cc0e6855a852f 0xa5c0798a5905c2 0x31bc5e18c0501ce 0xb9c2c081591606))) (q (q (w 0x11a400a813510b2 0x83456342978966 0x109414b875300ee 0x541738165096a) (w 0x229214bc1350382 0x1bd41d885c7180a 0x540b281c1052e 0x2b0a0b2c159026a)) (q (w 0x7a43cc80ed12c2 0x12cc2348005107a 0x2404128872b0dfa 0x5640b285d10e46) (w 0x1b420e0c015026a 0x171c10781cd180a 0x17c31085a10b4a 0x296409085f10be6))))) (q (q (q (q (w 0x26fc06b80e70336 0xd741738859181e 0xa5e2e8872d0cca 0xa5c41e8a1b0381) (w 0x12cc293846901e6 0x1c8c39589010dfa 0x540ac81650ba2 0x56609a8393000a)) (q (w 0x59630b8ab5150d 0x303c1aa80e70da9 0x59441282e710b2 0x39c36d4165849e) (w 0x215442c8c0f07b6 0x121c0b28c8f107a 0x54243834e82cb 0x70600284930f6e))) (q (q (w 0x38a127c51912f1 0x46c3cc844f0ace 0x16fc16480d701da 0x171c41781a1049e) (w 0x79441981c1106e 0x1c8c381872d0cca 0x5642e8872b0dfa 0xe4c00a8005026a)) (q (w 0x66c4dd882881c7 0xaac60789bf01ae 0x199407181c185ce 0x5409a85d10e5a) (w 0x43470440e38726 0xf441a58d2e8543 0x26fc56d80e70336 0xa5c23b847d181e)))) (q (q (q (w 0x20f417388590542 0x124c0b280e3191e 0x1400a81590922 0xae2071c1350726) (w 0x23d461780b1090e 0x174439188e70e06 0x6844c840b181c6 0x20c42e3882f01c7)) (q (w 0x2c409a8005002a 0x269c6fc884e82b3 0x674455414f829e 0x3cc00f892f02cb) (w 0x5960b28848803f 0x36e416d840510a9 0x53c00f8165039e 0xb9c0588393000a))) (q (q (w 0x7e09a82ab002a 0x28140cd834d05b5 0x7944d389bf1092 0x15620a7c2ab05ce) (w 0x5409a80b1180a 0xb6c69b8ac682cb 0x53c0b281cf1b72 0x2c4002801f0b02)) (q (w 0x4d4155801505ce 0x24bc0798526800b 0x7a4458401f9156 0x149c079892f0f4e) (w 0x240400f8b3904a2 0x1bf425984690e46 0x70200fc5d10e56 0x53e2e8872d0cca))))))) (q (q (q (q (q (q (w 0x24bc4588aa30be1 0x53c310852701e6 0x12cc234801f0b02 0x1c8c39589010dfa) (w 0xe4c002835d0ba2 0x56421182e70162 0x24ba002c015026a 0x53c64788b10542)) (q (w 0x56442c80050922 0x2c409a8393002a 0x7e19a8db2800b 0x13dc27d861b1799) (w 0x472058c00509e6 0x2c43bc413589f6 0x1e12058c005026a 0x384a058c0b1026e))) (q (q (w 0x55c70241358b92 0x1401785c90c36 0x2c40178005026a 0x28f470240b19b32) (w 0xbc2e986150b92 0x208a0a7c00509ca 0x53c2e488090436 0x13ec08e84e50162)) (q (w 0x14272802f02da 0x47630a879e8163 0x1e0a0a7c38d176d 0x1427b801507fe) (w 0x186c248801e82b3 0xffc42388a5051a 0x7e00284f3002a 0x209465a8b0702ad)))) (q (q (q (w 0x16042f0811d003e 0x59600284f709a2 0x1f0413583251bd5 0x11dc592885d0fae) (w 0x2e7400284f31672 0x13dc68b882f0c2a 0x5b60b28159000a 0x41427b87e91149)) (q (w 0x594002801507fe 0x566058816d02b2 0x13440ac83ff1969 0x5660588005002a) (w 0x1bd44738ca10eed 0xa7c248876f004a 0x1e143bc8a73051a 0x1427980150bc2))) (q (q (w 0x7a0b2c1590162 0x25c4012401f8b8e 0xa3414f849113ce 0x7c412883d1062) (w 0x13cc00a811d02ca 0x7e0ac80b1000a 0x9637a8c670965 0x543c28d510279)) (q (w 0x156208ec1590162 0x1fa4458413d9a2e 0x9209ec105027a 0x303418d848718ba) (w 0x962e98615175e 0x242c2e38d511149 0x9600a813d004a 0x20c42e38d51105d))))) (q (q (q (q (w 0x56400f811d004a 0x93a00fc0b1002a 0x960d082eb1482 0x134427d8871109e) (w 0x1de446d895a823b 0x21c209ec11d0f0a 0x47608e8849004a 0x152c368807112cd)) (q (w 0x24dc07780e708fa 0x211c30b872f121e 0x1baa0acc4f30b8e 0x171c44f84530b0a) (w 0x124471086f5096a 0x4f4082815910c2 0x47209ec015000a 0x4f4434411d81c6))) (q (q (w 0x2c40028015023a 0x99c3e0411d803e 0x1d741e083250f4a 0x162c212841f1bd6) (w 0x1bd408d84b501ae 0x546c486bf0cb6 0x14280889b020a 0xc8c023837a827b)) (q (w 0x23a416882d308aa 0x540f2815991ce 0x27245924165820a 0x30540cd85490592) (w 0x1e9406b807b132a 0x196c37a83370236 0x1f045b981650d7e 0x121c24784890926)))) (q (q (q (w 0x28bc280889b027a 0x41448588610ba6 0x5443884d112b6 0x1e2a09ec00509e6) (w 0x115a0b2c78509f6 0x5b647386ab09ae 0x1bd408d898f0965 0x239c6aa41c18cb6)) (q (w 0xb220f4c65b11d2 0x7a4128c11b01ae 0x93c0b281050b7e 0x7a600280150342) (w 0x7060828d890381 0x123c12881590cb5 0x59408281e90382 0xe3412785bf0b7a))) (q (q (w 0x4f40d0800503ca 0x4f40d08991002a 0x38c434413d802a 0x7c08e813d11a2) (w 0x209c00280150162 0x212427b8846803f 0x2c40ce88fc8163 0x2c600f8005002a)) (q (w 0x30146cc861b02ad 0x2c600f80150162 0x38e5fc828b1c75 0x39c4ff83b7195d) (w 0x73c4a8820f0222 0x17ca08ec92f05ce 0xd646e6811d0b4a 0xaac16d819d052a)))))) (q (q (q (q (q (w 0x1ae208ec2e7039e 0x11a4071811d021e 0x25cc37a841d0966 0x215407984911aea) (w 0x4dc42c819d125e 0x2c414a800509e6 0x17c2058c015003e 0x18546408c0f0882)) (q (w 0x2b2a071c2ab0ba6 0xb9c0e381cd1646 0x341c16f411d90b2 0x216417387c1023a) (w 0x380c53285c70556 0x12ec70588fd01c6 0x2c400f8005002a 0x37fc0fc82e281c7))) (q (q (w 0x1ed41a58e2b0b7e 0xc0c2e4877514ca 0x34245db84c71a2e 0x14279838d1aba) (w 0x38c29d80b1003e 0x540718c05002a 0x47609b80e3803e 0x83c6e6859f16cd)) (q (w 0x164025835909de 0x24bc14a88d5021e 0x73c17382ab05b6 0x39c3b88aca827b) (w 0x47442c82e7027a 0x2c41ae800509e6 0x2c600a801f01c6 0x544388c050269)))) (q (q (q (w 0x38e058801f000a 0x36e44278501108d 0x7c00a895b005e 0xbe058800501c6) (w 0x29945a5858b0f91 0xd2c4308c8f12e6 0xc6c666819b1c22 0xaac49782db01e6)) (q (w 0xbc09b895b05ce 0x73c058800509e6 0x1600a801f01c6 0x7e4c881a1026d) (w 0x1600a80e3000a 0x327200ac3270f8d 0x3e408d402f800a 0x2cfc058cad50c62))) (q (q (w 0x1b243e383650642 0x38e2e8872d0cca 0x53a08ec193005d 0x6ec63a88890316) (w 0x1c0c3968691000a 0x379a09ac5d10e46 0x1f6c29280e30162 0x1bf409a811d1802)) (q (w 0x1cb439586c90cca 0x10c39087810ba2 0x6243fb8df30c2a 0x1442d888d1116) (w 0x2c600287f68087 0x7da071c0050f01 0x1a4c11786e3079e 0x164c1f084010e16))))) (q (q (q (q (w 0x239c39686911b96 0x154465587290e36 0x4762e887231202 0x22e4416810507dd) (w 0x1d6c0bd85c91026 0x1efc08e826b0502 0x17844228c8d193e 0x239c002888d10b6)) (q (w 0x4d625e85d10e46 0x109a09ec4371395 0x6640a7c48718ea 0x1a5c416867919a6) (w 0x153c2aa84451bce 0x17cc29685470b1e 0x1f6c1b28305061e 0x1994364888d10b6))) (q (q (w 0x1ca438d872d0d22 0x174c13f84bd0ba2 0x17c20e8cb882af 0xe0c0fb8cfd1986) (w 0x14b42a28439086e 0x1f540c581a90986 0x1e8c0768b410be6 0x174c2e4881302ae)) (q (w 0x4d41ae827f0c42 0x1a4400288910312 0x1744394871b0e5a 0x29b209ac38d1bea) (w 0x8f41d585790e96 0x9c05f80bd042e 0x1d6c0bd8099085a 0x4743df826b0502)))) (q (q (q (w 0x21146468c79193e 0x2244446885b0bc2 0x1744391890111ce 0x112c3864027897a) (w 0x310c2c783e10a72 0xd9418787290e36 0x47639686c904fe 0x19e40cc814f0c25)) (q (w 0x153c2aa8de70d2e 0xc14187831b023a 0x2fec3ed836506c6 0x9c1ae827f0c42) (w 0x17ac2f387a307fa 0x4d4240847d142e 0x1994348802f097a 0x38c2e8872d0d92))) (w 0x216c44681891122 0x10c6fa80050bc2 0x278162 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139096341880919),(3,19949194611137382822494212),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,4686017987456105152567),(15,1139537714687058007),(17,10920940892388331790341),(18,125907034874025),(19,9335088421578426081367),(23,139103522725975),(26,66799497952345728448790661),(29,103374078517964623246032903),(31,1010265461698437987236542169117),(32,1720444884026400827),(34,75566313352634558552907941),(46,981900731069595794),(53,122113314206249757130022941),(61,1139532766213562525),(67,9335092931772841107481),(69,16913301628),(72,9961593115210722435078),(73,1720444882952626235),(87,1540300897656692758),(98,19949194611138482535448580),(99,28412155085388391460806675),(100,1878015339741216787),(106,100615985537171),(113,139096341798936),(131,14647106643980540108804),(133,53171412006152339592386521244270780445),(137,12215107735),(139,1085495068914893005),(140,1261055727171215367),(151,589329584920166268654061821960),(153,8117351106189076889745),(155,139103724535895),(158,1148538865956675741),(177,86441664383096057816621070),(180,8228238736214193242252),(181,103371607122678193765204055),(182,124825465155388385798840342),(195,421967749342159459622661945971799740268548),(196,1153060604103041111),(198,11363433064927097757716),(199,89464348029149190027550728),(201,139104396026076),(202,89464348029139843910148101),(203,10773348923201055662084),(204,10773348927599370608644),(206,9335137974922383892649),(210,1441187617906696221),(215,1855552871975321687),(216,3579091732646768853000),(222,13208377720715449131055),(225,10847144907794660253702),(226,10847144912193109417990),(235,1585320401255981085),(238,279808000370424893023302664236),(245,14647012053542475210756),(253,226501073223688),(254,140754468380829),(255,815249400431542409),(256,76473782543651415709163668),(258,38387453493357689371549721),(262,9335083926778918805640),(265,1000352269977598010409148071965),(266,311992928758686608703401328670),(269,38387195238940657437827097),(271,3579091739246523285552),(272,4685981958111478120535),(273,12483674284),(275,11807303351597028188180),(278,9408979019154379514015),(280,23690420328),(289,12618144956902162227225),(292,1720444882952527919),(295,125909249368228),(299,122113314206249757130063927),(303,113260906135695),(316,1441187618913361937),(332,132504104681649),(333,626470506219255790949660500104),(340,279807395833728110513388732462),(345,1697926882869567510),(375,435580207154399965940830382033066233602094),(382,124258908332187),(383,1148548761762881695),(395,307041168638452088749129302044),(396,307041168527758110209454997532),(399,14610298723676822274079),(408,1720444882952609823),(411,479170744036687511012086748975743252226077),(412,106115691372716),(414,140200686117036),(415,824246153117728864),(421,105015642783903),(422,140200551833772),(425,77380661434325732129390767),(429,1144019320927789214),(435,10330568524685056909337),(441,247718871904206868),(442,15089733919008555704326),(444,991299),(447,108311694327940),(448,109411205955716),(449,116008275722372),(450,124804368744580),(451,4464580491881843449881),(455,120960373399685),(456,17614238568165740544017971682778382365),(458,13023761630398553096200),(467,126457663250566),(472,1860056472676524126),(482,9445881489759424348329),(483,15053020595190753755202),(485,112709740839044),(488,113809252466820),(490,810742502202318997),(491,120406322233476),(492,1031438677166071944),(493,869295344739147911),(497,3579091736498549604381),(504,139100570427549),(515,168797668150216573936684183444274720972806),(516,544992731194359816),(517,67405252188283597323616392),(535,1860180168674123855),(556,69520355926838176094994600),(558,855784546662424726),(565,1010265462141191375150966882370),(570,307041169708493860410606764060),(573,139104060399773),(577,1139536613564719249),(581,119688342092277903713206338),(587,1585320400517718047),(589,3468379729265103708185),(590,1540281106178498585),(591,572014334193623119),(592,572004983512440852),(596,14966956190),(597,17047478430),(598,13208364209366676987945),(605,15436906723),(632,810733704968315012),(646,122113314269304002955452469),(655,11437445244293988294681),(657,950363987329343654),(658,1441221704109383721),(660,15089828501747556081668),(664,11437373169105750794247),(665,14905541226988472623148),(668,13429788191944442740780),(677,1080994217999302828),(678,1135039063399170220),(681,3579091732649453518896),(686,119688342114800850189107244),(688,4685896380920115945497),(689,8523251547150365327510),(691,1585329197751574557),(695,8523251547150365376647),(698,693316547372078894858421985305),(701,77380661434356521609183406),(702,1144046262788145326),(703,1144045712428351662),(705,1697926886091186270),(708,12987016794579311231025),(717,1261030437329993745),(724,9408979012556504359093),(743,7748727289405614060789395989651518),(751,1144052860663341242),(756,9408979013654069641373),(766,945879886450987568304639893526),(786,1751936540138848260),(787,3481897),(789,1787965337157812228),(791,1751958533056086060),(792,1823994134176776196),(793,1842008532686258180),(794,7748447747163028619411),(795,188574767759422),(796,31435871731111196889497625),(797,3514653),(799,11843318661460032880688),(800,227055460081734),(803,2251609936497483573855380341899308),(807,3350797),(808,3318031),(809,3481873),(810,3547409),(812,1585336894333083677),(815,3449113),(817,3514649),(818,3547417),(819,3318043),(820,3350811),(821,3416349),(822,262470492037476332793191841836),(823,3547421),(824,3383583),(825,2547999),(826,3547423),(830,3350821),(833,3252519),(835,3350823),(836,163281168023574),(837,2892073),(838,163279154626568),(840,3547433),(841,14499618272979467206722),(842,123625283020393905364606980),(843,1783483730447679532),(844,14942340130748496445506),(845,1819512527466643500),(846,1842030525603495980),(848,11252991316006586122306),(850,2213847999418284015624),(852,3547445),(853,227052842434582),(854,1400689309610598431),(855,4058752127205888016406),(857,3547447),(858,49187358565167906820731697376048496644),(862,9408884439712303341743),(868,3547457),(869,32040297760945562395926534),(875,1134987379439861884),(876,14610298737421724516418),(879,80273342496854),(883,3449175),(888,2515281262251981717995589676318748),(894,3514721),(897,3383655),(898,1616862092798517342),(899,3481959),(901,307042076661112988414421516332),(904,80273342496864),(908,1585335794821341201),(909,3481969),(915,34156213174255431560069158),(920,119860593524856),(922,3121473),(923,1396163717603188767),(925,4685968442362645954608),(926,238048428613654),(939,210560637919254),(943,544997681681367081),(957,1031424932129874068),(958,69824827285535),(993,123615875086324775648419849),(1000,1031430430090764457),(1001,138554573168781),(1002,125908847050900),(1003,9445881516150992003248),(1004,10330568524684251570193),(1005,1261030437598470149),(1006,2150098845719631791801134055735300),(1009,131957302001805),(1011,138003474841748),(1017,138001058799764),(1023,111225344837124888237309997),(1031,69217792390001096586739844),(1043,1491011),(1044,9408668240540568223894),(1056,1012738319093439244299231444996),(1068,100617462030469),(1078,80273342496888),(1082,138553766936697),(1087,1860034479222349855),(1095,89464347790445215033270289),(1102,98967322140813),(1114,623976489818163862212545265694),(1118,623980117149097099099533393950),(1120,6004316231099598000573751083728900),(1127,1540287703919812687),(1129,76473782525577637195653173),(1131,2892057),(1134,16913301625),(1135,3468379737509561810952),(1136,3579060201952221798408),(1137,1148524020133961878),(1138,12618009843414641926169),(1139,3383639),(1140,3383607),(1141,2287643984011888607240),(1142,154485544902678),(1143,279253415144636436),(1145,3416445),(1147,1720444884228038718),(1148,3468379737509561810964),(1149,137454121869490),(1151,1153061709319864540),(1152,3383679),(1154,981885336094474395),(1156,106115691282591),(1157,4685909891719199383577),(1158,2892061),(1159,140204712886465),(1160,2629929),(1162,1589822351347335190),(1163,77380587539282838315892845),(1164,4685981958111478136912),(1166,9445881521098123124895),(1167,1157494381789249600),(1168,132506520756388),(1169,9408668240539762811030),(1170,9408668240540568117398),(1172,436900847076171846),(1173,626469297182814283415147675804),(1174,3579082725450198777904),(1180,57430876234641815261855886),(1182,572004985794330655),(1183,106115355779241),(1185,7464798320405253595352206540406832),(1186,1153060609002873052),(1187,1148550412171165868),(1188,12349513875),(1189,109413554888838),(1190,9408979020801700700329),(1191,596757225156310956348273844374),(1193,10957874945921974403120),(1196,3416373),(1198,7010591510958125162646),(1199,101167352160404),(1201,544992733879042096),(1202,18135842811236782081998860),(1204,11437373174605322436639),(1205,1540284404713381913),(1207,227055460081686),(1210,8892199939422498898056),(1211,20771337592410081520240230993746149422),(1212,127558718603428),(1213,1544804498760589406),(1214,990879889489010821),(1215,11363487112520337170452),(1216,711616573571530775),(1217,144296839149656700434263349706304727998468),(1218,76171182117838041390874820),(1219,623994324093810174514053849224),(1220,8560320698773063245988),(1221,3449129),(1222,3023145),(1224,15504023716),(1225,1062275868309898563590751469634),(1226,9408654724793481027741),(1228,1139538264443338957),(1229,1441221704109449264),(1230,194072325898302),(1232,3514711),(1233,423386197419933718),(1234,4685909891716514758676),(1236,3579091739246523301948),(1237,188572754493532),(1238,140204578291884),(1240,1585329197751713809),(1241,193528073035868),(1242,549700692145356836058130727057),(1243,1261030437330010129),(1246,279807093712985176152765308945),(1247,101167352160420),(1248,1148555359906676799),(1249,34156213156237184156172336),(1250,34156139369260889183748144),(1254,154487894016080),(1255,3023169),(1257,9408965508355296051359),(1258,648565628093014025),(1259,1261038134985170951),(1260,7121298997547969536145),(1261,2629913),(1262,2398346971949840908308),(1263,2398355979149095649300),(1265,572010485164728390),(1269,12987016795678822875185),(1271,1044961022799282309),(1272,9408965508355497320607),(1273,1261037034399662085),(1274,990879889623326867),(1275,62870636653085369849487502),(1276,4169428084752130891798),(1277,693313524393284977233418723336),(1279,137454121574547),(1281,1441187618913329169),(1283,1855536378965319711),(1284,3579082725450198794288),(1285,8117553768722198667412),(1287,120960373596308),(1288,13614165527149926465544),(1289,1441220604597764125),(1292,62870636662092569238446216),(1293,1720444884228038750),(1294,31435871731111196889522201),(1295,10604437637),(1296,77077544414117043620905126),(1297,1026923531727184040),(1298,7342632904285098229892),(1299,1144046262788087982),(1300,8117346605888185802900),(1301,314470321470415540720478142508),(1302,8781695141208258961583),(1304,1044962122310148135),(1306,13577348635934729969705),(1307,9224227823600260079773),(1308,9408708773487305965734),(1310,1153060609606951141),(1311,1044962122310688903),(1312,124806919266468),(1314,1022418282630906004),(1315,1067447680156934276),(1316,8449626707038779580580),(1318,8523224525002509566087),(1320,3579082729298489434143),(1322,8449437547608159715461),(1323,1076461478293684399),(1325,111225861386506744800010288),(1327,1080943079768596521),(1328,9408668240540769550486),(1329,8117310574342186369157),(1330,572004985794191385),(1331,648584321401495593),(1332,1153060607593128101),(1333,115461677079162465094197310),(1334,8781650092015765151889),(1335,1148550412104114353),(1336,1148550411634647238),(1339,9445881516150320775340),(1340,1148550409084141728),(1341,3210026233039891406868),(1342,9445881505701738938527),(1344,101167217918085),(1346,1080994217999442085),(1349,77380587534779237883355304),(1350,106115355779217),(1351,14647012062339038109700),(1353,13208440776058034642985),(1354,1720444883154198590),(1355,123314603042287727034376258),(1357,1144046262788145329),(1358,1441214007528095785),(1359,8560329705973257527431),(1360,544992733207773206),(1362,80274080735352),(1363,12080586848),(1365,572010485298987070),(1366,1396149973036507155),(1367,125351909728297),(1368,139653278580857),(1371,106115154485412),(1372,1080994217999442092),(1375,1153060607593136300),(1378,72846230123373860933148820),(1381,828761848916811924),(1382,9445881516149313994911),(1383,1867862),(1384,572010485164728342),(1385,1153061709319618680),(1386,14942159953224739758086),(1387,13208440776058035019846),(1390,7674638256169058181253),(1391,1148557008100139198),(1392,1148550409083936913),(1394,7637744768020833730696),(1397,122113314174702019078856733),(1399,1396185707164459033),(1401,62870636590033325060661368),(1402,15301845112),(1403,140204713017537),(1404,864790645533081748),(1405,9445881489758954447005),(1406,1540314094212227159),(1409,106115154485396),(1412,168797668150216573936684183442075429158916),(1414,9335137996363531542673),(1421,19932323944),(1423,436899747228540953),(1424,1441220604597854239),(1427,77078319285472674836906174),(1428,9408965510005369061566),(1429,9297974246605583335548),(1430,544992731194376212),(1431,10367538570177045381128),(1432,31433842382078812268691464),(1433,1720444883154100286),(1434,1441221704109490207),(1435,9335097462319832539309),(1436,140204713058524),(1437,631415918482700567427897598072),(1438,194065480204296),(1441,8892375605650314944687),(1442,140204713058477),(1443,119860593524822),(1445,572008834085142576),(1446,1148548762098712766),(1447,4685896368825488072733),(1448,519972560299795235629690440237428496515116),(1449,2398355975300804935697),(1450,1589840494832894014),(1452,1860056469454905366),(1453,1148550411030372524),(1455,106115154485405),(1456,139103053660280),(1457,16912416869),(1460,132505782591608),(1466,197366028484630),(1468,31433842382079911780335624),(1470,9408965499558397796542),(1471,9445881522748464226476),(1472,1585335794821480477),(1473,1148557009375207615),(1474,154487894032464),(1475,3579091732646768836616),(1476,408554369103544751602471739409),(1477,99515802632220),(1479,176475777458198),(1480,70126220951332925597876358),(1481,4685864843627626627097),(1482,77380661420845722727334094),(1483,572017632325910620),(1484,14610330271413866733609),(1487,101167217918109),(1488,4685968444011913281567),(1489,711616023815725079),(1490,1396151622303997977),(1491,1396172513696210991),(1492,1396172513024851975),(1493,252559716987521837668862312452),(1494,59485224703725318499778094362798866448),(1496,3088737),(1499,1139543212245418148),(1501,126458804101254),(1503,1148550411634352305),(1504,436900847076171798),(1506,1148557009173881022),(1508,34156139369260889183625233),(1509,115457101755155197662339103),(1511,1044942874816946247),(1512,120960977502356),(1513,1010193228122421061514877747227),(1514,1153061709118160991),(1515,1585320400987488287),(1519,1860034478551121945),(1520,140204712665245),(1522,10810269458237556883522),(1523,7121298998648018034833),(1525,1035925232349929606),(1526,563003285842878486),(1528,1126026915805282482),(1530,85837127677307999794470924),(1531,9445881516150320775343),(1532,1153060609002799278),(1534,9445881521098660044934),(1535,1585320401323089951),(1537,1148557009174118590),(1538,125906363785385),(1540,1148545463832297679),(1544,1950120765420961833),(1546,139105000063133),(1547,1697904892972556313),(1549,14647165178680061501444),(1550,1044925280349356118),(1551,1585336894333091927),(1552,129757943210148),(1555,292768064666525718),(1556,1441187619047546897),(1560,1261055728110739464),(1562,14093884491596093464663),(1563,262474118335261271873208705030),(1564,27649843304),(1567,1135026966690889852),(1568,1153061706366836926),(1569,111225344864159681416273961),(1570,4685968444013859700798),(1572,626473226191728011716364329117),(1573,71335072983970160288530573),(1574,1441214007528112175),(1575,9408663734191356371094),(1576,269899643983874462136911577092),(1577,14905446628856040955950),(1579,99516138307731),(1580,1148557008100139191),(1581,1396163717401862169),(1582,1860034479021023257),(1583,131957436235919),(1585,1540300898059345942),(1588,193528073035870),(1589,75324599894032),(1590,657600871001948200),(1595,77380587593332631719485585),(1598,1540278906014343187),(1599,1396149423549374502),(1601,1540282755445891091),(1603,990907380098572422),(1604,1396163716931960851),(1607,139648580722783),(1609,9297861653862831333392),(1613,1148550411634647206),(1617,16912425056),(1618,16912425046),(1621,1720444884026613847),(1623,124809335308436),(1624,1148555357825917087),(1625,193520556818509),(1628,8560226112736332939399),(1630,8892402627796626940069),(1631,19948751844240868136501252),(1632,1319590975911280644),(1633,119860593524832),(1634,262474421489161483201370275844),(1637,8744747577974843482260),(1639,119687567288493311217205314),(1640,13503521126143398363185),(1641,9408965508355497320620),(1642,990907379897245829),(1643,124807321968794),(1645,89464347790445215167488017),(1647,14094456473489391755326),(1648,9335115478367811109060),(1649,1085497268072390852),(1650,3300654586388159899674493626128887334977028100),(1652,1071984270166999175),(1653,626467786025566774630070681732),(1654,1540282755446136851),(1655,11806335077677747380245),(1657,89464975227449398050234376),(1658,69520245219352135872135336),(1660,7010591510957521100935),(1661,89464348038147043567673380),(1662,111225344855152482161532969),(1663,14905446628856175190060),(1664,1540287703248461831),(1668,1085493417432424617),(1669,1130507972356915350),(1672,140200551743647),(1673,9335137994714465509540),(1674,5192928279893476526369305500295288),(1675,140204713058533),(1677,1040457421158785193),(1679,8892168405978568753288),(1680,10330568523584068886553),(1683,8744801638765108428936),(1684,111225344837137533896097839),(1687,7010591510957722427527),(1688,1031430429688012936),(1689,860288146289795231),(1690,6789226074075533926550),(1695,824246153117728888),(1696,711634718332543063),(1698,1148555356684542047),(1700,1261055728110739476),(1701,1148540514217484408),(1702,62870636594528677679530000),(1703,752181411314696312),(1705,1153060608197492910),(1707,111225344864159680141066285),(1708,2150158273491163044391430960373764),(1709,5172633491494854327299237135769750),(1711,170435509936150),(1712,9297983259302731743356),(1713,1585329197751697425),(1715,1044949475913162761),(1716,1071983718196207782),(1717,111225344864159682556985361),(1718,1441214007528112145),(1719,102266461036689),(1720,4169401061503622692881),(1723,111225344855152483302383633),(1725,9445602261634725052588),(1726,122113314269304002955452476),(1727,1261055726500126740),(1729,1148557008569901247),(1730,1153061709319626942),(1731,9408879922918536241297),(1733,8560221604188903317640),(1735,132506655146191),(1736,9445881522748665946305),(1738,8892118866382264983697),(1742,1044961022799421573),(1751,9224358429639325401247),(1755,7121271975400583823526),(1757,539803518839196218551904116856),(1761,9445872508951535820977),(1762,89464680079540369936924708),(1766,76473819441645366543835308),(1767,7637672709877039988872),(1768,31433842382078812268691473),(1770,2576128490155799620174094575067180),(1774,9408884439714383716527),(1776,1080994217999040589),(1778,84633367599131830759137302),(1779,14905446628856040898589),(1780,1445703313302937625),(1782,93702081588658444217532423),(1783,11843201538727361036295),(1784,15089945617330784911409),(1787,1080956277666685024),(1791,1022421581367271574),(1798,124809201172684),(1799,14905446626656480772125),(1802,1824013929413140486),(1804,15301804085),(1805,9445881522746383933623),(1806,1860056471602651158),(1808,15237582615368918556697),(1809,423386195406520339),(1814,140754468700379),(1815,10367642179909596930073),(1817,194065480204308),(1818,3579091732646768853012),(1819,3579060207449779937300),(1820,38386973832971925674164232),(1823,2292174757820739162940198124306436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2740890 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222a021c10f05c5 0x2ea2013c005004e 0x33fc34b8631020e 0x17f460b40b1863a) (w 0x1cb43598105064e 0x2b2a083c7231202 0xcfc388895d01ce 0x47617388591a5e)) (q (w 0x4d621584310019 0x115a08ecd330239 0x84a0a7c1030736 0x204a0abc11b15aa) (w 0x1442285c9004a 0x12040768cae804b 0x93c0de81570f46 0x20b40828d01071a))) (q (q (w 0x216c68b8891180a 0x1cb433286c9111a 0x1744391870311ce 0x172440981a1004a) (w 0x4744164159800a 0x225c53281070f7e 0x17442e4881302b2 0x2a9a012c005004a)) (q (w 0x22441c68d130342 0x38c002802509f6 0x55a012c027005e 0x9444540279bda) (w 0xa044474025800a 0x41e5348abe81c7 0x92021c1d90085 0xe8c6c5411d826e)))) (q (q (q (w 0x10dc1c18a3f1986 0x38c3ad80450872 0x17942e8872d0d22 0x37dc44887810bd6) (w 0x62c00281890fee 0x131c29d8999003e 0x6a425c850b071a 0xbc0128991023a)) (q (w 0x7e30d8850800b 0x40c031839b11bd 0xbe363810a804b 0xfa08ec1d310d9) (w 0xcbc2ff41378c66 0x5960778a5482b3 0xf24218857f1979 0xf9c03e4189842e))) (q (q (w 0x14bc281858e8377 0x13a402d81da8383 0x273c2c841c789d6 0x7a6002884283b7) (w 0x21e2109c05b05c5 0x8be3fa88830a0a 0x8f624a85570c01 0x133a09ec4790279)) (q (w 0x46a128c38d0a32 0x18e200dc11f0036 0x309a133c1bf0736 0x19cc4b4428d864e) (w 0xe601c803d02c6 0x31c00d811f000e 0x124c43f8a7b0cb6 0x29c25a403d820a))))) (q (q (q (q (w 0x317432d86f5023e 0x7ac08f4163820a 0x199455682d50036 0xf1c38c87010d66) (w 0x1a5c34e8163091e 0xd8c188830704e2 0x37a40828bed06c2 0x17cc2e9862082c7)) (q (w 0x16c64d41eb8bea 0x91c167405b94e2 0x1a743868538848f 0xa56065811084e3) (w 0x204214bc2eb1595 0x300c31142a1800a 0x171443642a58c22 0xb3e2a88ba08573))) (q (q (w 0xd9216ac27f1661 0x1d0c50d43038506 0x1d5c2ff432f8d66 0xcfe07c8cbe866b) (w 0x11a42398b8b0899 0x107c2448d58869f 0xdbe15585c286b3 0xae436b80050e61)) (q (w 0xf2c1e883d7168e 0x332c51484cc86f7 0xe4e11b8a4886fb 0x23ea1cec31b17a9) (w 0x73410343a58bb2 0xac1df43ab85ce 0x131c11f83eb0356 0x17143c743c1930a)))) (q (q (q (w 0xf2e07e89b68787 0xb9447180571471 0x1cd454e40578556 0x7da1e7c3130bc6) (w 0x11bc25b43d78d1a 0xfbe0be8ae487cf 0x23321fec27f1b89 0x11e400643ff8b8a)) (q (w 0x17746d7440188fe 0xe8c03783be880b 0x141ff4423886a 0x1212213c8cb110e) (w 0x2e5a1e9c3c907a6 0x28c422b44298922 0x111608288e717be 0x112e0dc8b751525))) (q (q (w 0xb4a227cc5d140d 0x3c2197c1b9065e 0x1714410446f8012 0x26dc2128b84892b) (w 0x13161408cda8963 0x338a269c4910ac1 0x38cc25b44d78a7a 0x139613585ae89c3)) (q (w 0x93a118c231096d 0x14fc67144e78346 0x140e48088f68a03 0x145e24c832d0c01) (w 0x207a293c61b1b85 0x126425a42a18542 0x10e4072844c8a57 0xa8424a452f871a)))))) (q (q (q (q (q (w 0x11be007846e8543 0x1cb2159c2b30ba1 0x25da24ac5d10e7a 0x2c841b183650652) (w 0x15664a38cd28aaf 0x24e22adc2650af9 0x157e0bb8a8d0676 0x1f722b0cc4b07f5)) (q (w 0x2a7a07ac0f501f6 0x363c61f40fb8746 0x11341fa854d08c6 0x39c4ff84c7034e) (w 0x1b5c1c689910872 0x142c25c80fb1b3a 0xb1416c86348ad3 0x99417142d98556))) (q (q (w 0x4a132c1d5145a 0x13ac2088a27022e 0x170c4d685dd09da 0x87425c82ab0872) (w 0x39c16c41178432 0x12e421c82fd022e 0x86607382c8822f 0xaac0ea8223034e)) (q (w 0x14fc2ad42d9822e 0x88c16086090992 0x99417182df0b86 0x45c15580cb019e) (w 0xb6427584ed0822 0x69c16440cb8972 0x26642ea8012819f 0xbf42ef8c8685fb)))) (q (q (q (w 0x377413280d30b86 0x104406580cf0446 0x45c16c84ed09d6 0x32e15584b9001e) (w 0x34e26589ef06fd 0x13a40ec83810352 0x45e06584b909d6 0x34e06981a906f5)) (q (w 0x69c06784430995 0x289c304834d0b86 0x13b402c826505c6 0xaac25c80d303b2) (w 0x15a2067c1170196 0xe34263853b0572 0x12e406780fb1b3a 0x171446240cb8196))) (q (q (w 0x171440240cf800a 0x32a07dc803000a 0x176c51040cb8a16 0x9962e287cc822f) (w 0xae63e58a651195 0x69c55b42d990a2 0xe9400842fd8672 0x1734464437f8ae2)) (q (w 0xfcc1f68560874b 0xbca1f6c3f707f2 0xfce17182e10556 0x14021fbc27d1425) (w 0xf342534443871a 0x46431544a78792 0x185c70d44c98fb6 0x6ee11a81ba89d7))))) (q (q (q (q (w 0x364211ac50f0845 0x148413844238c2e 0x45e2db811684e3 0x3742280c1771369) (w 0x4141b9452184fa 0x156e1ef86f086e7 0x228a123c333048d 0x2312199c8af09ee)) (q (w 0x22ba27bc8050a0e 0x135a2b0c8c509f6 0xd3453b44d78716 0x228c28288048ad3) (w 0x36006837a8a0b 0x36da2bcc1051781 0xbdc168457d85ca 0x176426b8c3e8aff))) (q (q (w 0x164e2e488208b0b 0x296a2cfc06916f1 0x24fc10445ad89fa 0x188c3e882eb0b63) (w 0x233430786130b2e 0x114c18d84870922 0x1c8c35988e705a2 0x93c2db85d10e5a)) (q (w 0x20140d0851904a2 0x208455081b30372 0x94644a85c911ba 0xbac0d087d10b61) (w 0x23740d088208b63 0x347c46245db8b92 0x228c402858f0342 0x1c6c2e381b909b2)))) (q (q (q (w 0x1c8c47384550e52 0x1acc64481b3020a 0x2c9a26cc5d10e5a 0xe5c26c88af022e) (w 0x87422a81b3090e 0x1c4ca8c8919da 0xc3c11988210f5e 0x41443782250616)) (q (w 0x239c39686b310a6 0xc6208bc5d10e46 0x1a6c3188ad501b6 0x21bc45d835f022e) (w 0x1f3418e83230636 0x70a08bc853064a 0x1a0c64481e704a2 0xc8c34d86970c62))) (q (q (w 0x14c408b8365063a 0x6c08f805f0d66 0x2cb415988cd0cca 0x22ec4378105092a) (w 0x214c2e8872d0d92 0x26540bb8d9483cf 0x36406d87af1042 0x20143b488c5197e)) (q (w 0x89413a827904f6 0x14c408b836503ce 0x1f3408f801b00be 0xc9436486b30cca) (w 0x125459688cd0e5a 0x21bc42982b30ba2 0x1c042174117820a 0x8420f3c65b0cca))))))) (q (q (q (q (q (q (w 0x2e9c05841a38346 0x414248832e8163 0x1764251860e8467 0x2a34098815484f3) (w 0x38840fd41318166 0x22545388105119a 0x32c1d7883b110a 0x264402f80730356)) (q (w 0x22bc27b85050886 0x2fc20fdc80509fe 0x2f4436b8463055e 0xe3425c8d9d1296) (w 0x3444594432f886e 0x124c24887cd119a 0x158c16b8bf086bf 0x20ec3e6834b129e))) (q (q (w 0x23e4079810501fe 0x11843d780df06be 0xc43ea847908c6 0x10dc19788210356) (w 0xe5c1cf8885187e 0x8d40fd8895077e 0x26441c6844309ae 0x13fc457850509e6)) (q (w 0x1e3c40284f7086a 0xbfc4f882b48063 0x2fc43e6800b0946 0xcbc21b88e10356) (w 0x15942c28c3f072e 0x12e4604805b14e2 0x1a426b84431322 0x22bc3c780310ed2)))) (q (q (q (w 0x13dc282880509fe 0x38bc3ec405b89e6 0x177421b8bf083f7 0x363c1118c3f0562) (w 0x135c22184b91686 0x16c0fd88cc846b 0x20ec3c780310ed2 0x201427f88af046a)) (q (w 0x225427984f70a0a 0x388461c4031910a 0x20ec442878f112a 0xc453888cd046a) (w 0x30fc197859280b7 0x16c1cf83a309ae 0x1f5464383d480b7 0x10e4069859283f7))) (q (q (w 0x261411f83f503f6 0xe8c4c8838d098e 0xf020fdc05b0972 0x8d625c8991071a) (w 0x8d2158c41f0db1 0x131a11ac1fb00b6 0x2e4215ac38b1a4e 0x22544de876900de)) (q (w 0x261429682b50f1e 0x26441c6818b098e 0x23140fd82350196 0xc440284b900b6) (w 0x8d6667803e83f7 0xb5e003862b0c66 0x2cb2197c6c91851 0x2bac3188ad501ee))))) (q (q (q (q (w 0x1cb433287db0d92 0x8f419b435f8ba2 0x1a7c2048065050a 0x379c317863115aa) (w 0x1bf44cd8a95048e 0x3dc36486b31202 0x1cac182830f0202 0x54159872d0e46)) (q (w 0x25e211ec3270ba2 0xd7c11e43d58bb6 0x239c1218884847b 0x8f21afc5d10e46) (w 0xb3441382b30202 0x4c0088380847b 0x17c42ea8a6b073e 0x2a5c310823108d2))) (q (q (w 0x1c541ee8cd10b02 0x5c34086870d26 0x2ccc0d98bab0386 0xd7c18c8c7f0082) (w 0x240454a85f706ba 0x4042e482290e46 0x91c16688270566 0x1acc55686c91336)) (q (w 0x542e8872d064e 0x562e284d1047a 0x1c8c473824310f5 0x48200ac0150ba2) (w 0xf9a0e1c11b0f86 0x123c24483c7152e 0x6d426e424388d6 0xc1c61342478aaa)))) (q (q (q (w 0xd7e0828dee8567 0x33d21c0c1d30445 0x1a2c07143e794ae 0x1b1c37e842e8887) (w 0x11cc496442f8d7e 0x24545ff446b8626 0x122449444d78926 0x13de66088c089b3)) (q (w 0x207a282cd0b0c25 0xfd44c242a18542 0x153c0d985048a63 0x3312282c4db09be) (w 0x239407f8c830036 0x10e43ea45638926 0x10d403b83d88b0b 0x68e03a81a28b27))) (q (q (w 0x78a120c241148d 0x2f7c39145db809a 0x2f9c15684048bbb 0x149c5118298880b) (w 0x25145454299853e 0x12d411486468a4f 0x92454a83311966 0x240437e8b350a2e)) (q (w 0x1cb4391872b0d92 0x71a124c32d1696 0x71e2b284b90a12 0x9ac15189d519e5) (w 0xa5c4a48b2a8663 0x14642d8429785d6 0x2372284c00511ba 0x39c1c24517800a)))))) (q (q (q (q (q (w 0x14641ea81a3101e 0x1414381c90a2e 0x34c20d1c50905d6 0x68c14b8517009a) (w 0x2eb20d1c509000a 0x19646598707007e 0x19c37e8529096a 0x1024395872900d2)) (q (w 0x225424885d1165a 0x2d7c3d7886f1176 0x35c3c788050062 0x22bc02b88cd1606) (w 0xaac54086d703b2 0x22f214bc2e51292 0x128441d87cd1ac2 0x1b5c02b88cd052e))) (q (q (w 0x25245818a8101ae 0x1e3c41d82ab05ca 0xe160738b2a852f 0x23221eac5511385) (w 0x7ea14bc885052e 0x94445741fb8a16 0x1e3c442810503f6 0x7ee46e82970062)) (q (w 0x29044c442519192 0x128623c8a0a852f 0x142668884a502e1 0x2ea1bcc37910d5) (w 0x1fcc150407f80fe 0xa6614c83768b63 0x414355865b0fb1 0x177e547848a86ef)))) (q (q (q (w 0x2bba0f1c25d03c5 0x1a420445e58d5a 0x17ae00288c28bcf 0x33e46180cf1101) (w 0x2bdc4878a850595 0x17d600288c48bdb 0xb822fcc2e50541 0xa822fec04d0096)) (q (w 0x674293460196be 0x7ea0cec61b05ca 0x17140d1c8850346 0x111c0ce41fb8542) (w 0x33c15081fb1606 0xb96659847483f7 0x21da293c00510f5 0x1443c4605800a))) (q (q (w 0x183e2e481fa8c13 0x115a0edc1db06c9 0xa0c0ed44579356 0xa044a980e28c53) (w 0x18be64184c88c5b 0x90a31ac3110d39 0x11c61b46398386 0x18f61a08cf8808f)) (q (w 0x7021e7c473079d 0xabc10c41c184fe 0x314c67f8c4c8433 0x191e24484528c8b) (w 0xd92324c1a1052d 0x23cc36385e30456 0x8ae188865d0cc6 0x154a159c31d0565))))) (q (q (q (q (w 0x5ec0b945538506 0x195e1cf8d868c97 0x27aa339cc570541 0x4145d14679933a) (w 0x6be71081ae8cff 0x2fc05c82390119 0x4c008800c8473 0x3f607e811e801b)) (q (w 0x2f02076c0ed0541 0x46a340c48908da 0x1afc32d868399de 0x1a365aa84b28d0f) (w 0x1a4e23b847d0019 0x358a0acc48b02b1 0x1a6e2cd848b91ae 0x1a321fec1b907f9))) (q (q (w 0xbe434e8c4517a6 0x1b2433a8b3502c2 0x2e843a1827304f6 0x154419684991796) (w 0x1a7e0d382c285f3 0xcee156833b146d 0xa82356c4771c59 0x2a04150434f869e)) (q (w 0x3ee07d87f48d6f 0xe8c02181d91ad1 0x92624c824883b3 0x12660ba815302e5) (w 0x178a157c2af0541 0x199447987010b12 0x16264ee811b0cba 0xa8235cc0051175)))) (q (q (q (w 0xb0c150419b8336 0xb1e16382a08587 0xa82162c2c50541 0xb2c15042c98592) (w 0x3c615b80f08597 0xa82074c0e90541 0x3bc15040e781ce 0xb0616082a081df)) (q (w 0xa82175c2eb0541 0x7fc150419f833e 0xb9e17382a083ff 0xa82155c2ab0541) (w 0xafc15042bd857a 0xab615682a0857f 0xa820d0c1a10541 0x6a415041a7834e))) (q (q (w 0xbce15b82f28353 0x6aa176c2b705d9 0x26fc15041ab856e 0x1b3647182a08d77) (w 0xa82367ca610541 0x291415046d19482 0x1b5658182a08da7 0xa8236dcab70541)) (q (w 0x2e7c15046dd95f2 0x1b8e3bd82a08dc3 0xa82372cc870541 0x252c15041fd83fa) (w 0x116622c82a08dd7 0xa82377ccd50541 0x22d4150445d88ba 0x1bce69882a08de3)))))))) (q (q (q (q (q (q (q (w 0xa8237ccd1b0541 0x265415046ff958a 0x1c4660282a08e1f 0xa82389c94d0541) (w 0xadc67543f187e2 0x1c6659b82a08e2b 0xa8238ecd150541 0xadc04347219b3a)) (q (w 0x1c9615b892a810f 0xa82106c20d0541 0x17a41504045808a 0x13c615b84f08bd3) (w 0xa821e0c2b70781 0xeac150436f86de 0x1cbe4a482a08757 0xa8239ac2b71139))) (q (q (w 0x16a4150405780ae 0x32e06582a08b53 0xa8217ec2fd0541 0x34c150473d92be) (w 0xfb615b83ec81a7 0xa8215bc2b708dd 0x15f4150416582ca 0xa6614c82a088df)) (q (w 0xa820d1c1a30541 0xa5c1504405880a 0x86610c82a0852f 0xa821c7c38f0541) (w 0x6741504385870a 0x15f632482a0833b 0xa82128c2510541 0x1a7c15045ed8bda)))) (q (q (q (w 0xa8619d82a08c93 0x1b7a0e3c1c710f5 0x32086c10f021a 0x1332087c47908fe) (w 0x6e441c433b995e 0x76e2a781da8d3f 0xb2236fcd3f0a01 0x1b4c2654743855a)) (q (w 0x10742128d4c8997 0x1b4c2af87668da7 0x232a2afc179084a 0x11042f947458692) (w 0x12ec39385c30a5a 0x189433b8199097a 0xb2406b811b01f2 0x22b427e81f10316))) (q (q (w 0x2324348866510d6 0x110613f86c91426 0x86416480ef10d9 0x2abc0f8818b0b87) (w 0x1f6c22080cb0086 0x174c129824d0232 0xc3446482150556 0x6945098363060a)) (q (w 0x22dc461827f153a 0x20e41aa815f0bee 0x1a4433286c910a2 0xc1e18386348883) (w 0x18d623083e90e61 0x166c5a981e71ba9 0x11c4236830f028e 0x239c32f862e8cef))))) (q (q (q (q (w 0x14ca317c6bf0d86 0x1b643178361034a 0x11c423684910d32 0x18ac56a8e228e4f) (w 0xc8429986970232 0xd840d285250fb6 0x1244393842f03ce 0x19646598b508a67)) (q (w 0x19940f389010e02 0x79e29281a50cb6 0x230a393c0d91c45 0x32c45647479672) (w 0x94c2c78aaf09fa 0x20e42f9869d0a5a 0x42c1b1830d060a 0x9fc54e803f083e))) (q (q (w 0x32cc234846d0e8e 0x174c0d284b3096a 0x1c044658b811192 0x198433281e70e36) (w 0x21ac45b862f0992 0x11b415841e78e4e 0x1c0425984b51966 0x1a5c3e583230882)) (q (w 0x2a741b18305063e 0x21ac45b858104fe 0x1d1a158c1a506ba 0x2e0425988c908d2) (w 0x1a5a158c1e70562 0x9b432681bb17ea 0x79c0d283f70fb6 0x1174401821f1352)))) (q (q (q (w 0x19bc33286c9116e 0x1bdc47985e30e02 0x239c22980f30626 0x20e41aa8b810dea) (w 0x2d820ddc5cd0af2 0x185459c8b45159a 0x2c7c3e581bb1192 0x182c1b4861287ef)) (q (w 0x9462e482508883 0x131a22ec5c90345 0xe2e1c5853d0a2a 0x15e614f86190789) (w 0x133a016c02d0111 0x2202317c5190342 0x141c27f822f038e 0x1c4c65241c78fea))) (q (q (w 0x8be42185c91102 0x18642d98515159d 0x1c0433283ca8c9b 0x2d1c25184b50f7a) (w 0x107421a84310eb2 0x184443b8c41090e 0x19fc0e384948797 0xf2c18d8349068e)) (q (w 0x1fd43bf882b0c32 0x21ec58d8330868f 0x20ac1478bbf038e 0xd1c32643318fea) (w 0x13da1a3c77f0662 0x1e843ac87db00d2 0x12b42e48afb15c2 0x3dc33286910e06)))))) (q (q (q (q (q (w 0x1cb4391867f0202 0x71c0dc85d10d5e 0x153c2b2856d10f6 0x8bc3fa8331068e) (w 0x210c30c88571056 0x116207bc77f1102 0x4061a185650b92 0xd0c0808bc51949)) (q (w 0x15b45bf8ca48203 0x220430c8101042e 0x3dc2bc80f71086 0x3de44188811086) (w 0xe42080c26f1a51 0x171401841c788da 0x20ea198c231045f 0x8bc20443438b8a))) (q (q (w 0x1e344e6859a868f 0xe4644987671006 0x4c61f8383069d 0x10ac21881350022) (w 0x1e540348346826b 0x179c40243478eda 0xd1c239878f0062 0x2f4406b80ed1926)) (q (w 0xcc423485c9026a 0x4d621a841d071a 0x11dc3ea80d70811 0x1d6427f85bd00d2) (w 0x131c3bf87f5168e 0x4d429d80050a4e 0x10c421a8515071a 0x171402d41358856)))) (q (q (q (w 0xe3409a8ce30a76 0x1724317405b8a2a 0xcc61c6853b026b 0x17245fb85a30c5d) (w 0x344423381390446 0x124c46687cd0bb2 0xcc44428c3f0922 0x12dc25a8469090e)) (q (w 0x34242158431083a 0x4e62e2838d00b6 0x1e3c10581051abd 0x2edc2d3883b110a) (w 0x17240d0862f05ce 0xe3409c87010d66 0x171402d83bb0a2a 0x5b60b6865a868f))) (q (q (w 0x35c6a487111075 0x1c0433285c90dfe 0xe34442878f0272 0xcc41a385c500b6) (w 0x10dc02e405b80b6 0x181465141398872 0x10ac09c805b0663 0x1c465c405b8862)) (q (w 0xb6a1e5c3d1068f 0x165c4e9446786d6 0x12c171427984f2 0x88a24ac3bf009a) (w 0x129420d82ff013e 0x16410942ff8ad6 0x14fc0d384ce80b3 0x171401883868427))))) (q (q (q (q (w 0xcc41e184910a76 0x14ec65243878a76 0x14ec1c38ca4895b 0x68e0d18852870f) (w 0x172437c88af0436 0xe1c25685c50f1e 0xe1e198838d0a76 0x137a09ac38d026a)) (q (w 0x1a4438181f31ace 0x6e42e8872d0e46 0x12b63fa887b09fe 0x13fc0dc85dd0ba1) (w 0x13dc2e288ae89ef 0x32ba29fc00501f6 0x14fc1e1457981da 0x62c09a84ad000a))) (q (q (w 0xe341c38ce3099e 0x45a09ac05b0a2a 0xf0c2e2803104a2 0x345c6524117800a) (w 0x45c128c135110e 0xe1e2528b4c822f 0x1d41e885c90431 0x12e45a68bbb077e)) (q (w 0x145402d8117068e 0x15f21e8c56b071a 0x1f5c1df82030b92 0x16c1a386071776) (w 0x80e1c681170a2a 0x164c20d82630141 0x80c1c68515068e 0x34442b5805b075e)))) (q (q (q (w 0x2861c681171a12 0xefc10585a517f9 0xd1c1e881e30142 0x16dc08b82cd00b6) (w 0x14541c684cf0972 0x78e33f89808143 0x113c06b8469195d 0x9941e182038236)) (q (w 0xc6c68881e311da 0x141e1420b800a 0x2cb21e1c251068f 0x214a0b6c11b02da) (w 0x11a42308a5116b6 0x22bc0b680d7195e 0x12e400283c30b8a 0x3424105827903c6))) (q (q (w 0xe3426785b7022e 0x24840508e0d0a2a 0x99419882510926 0x133c0508e0d04f2) (w 0x16dc00285151242 0x45c68482510416 0x682050c38d0662 0x45c050816d8b92)) (q (w 0x944002813507fe 0x14540b689788143 0x119a050c0a1022e 0x16fc5f5861f0672) (w 0x45e26385af0b56 0x28441580050685 0x17445d88c1e826b 0x11a42e288850062))))))) (q (q (q (q (q (q (w 0x153c272416d87fe 0xfcc0d984dd03e2 0x1c0c3de810d0696 0x1cb439182490d22) (w 0x21f43fa84ff0ba2 0x149c0c581a9084e 0x14ec5db800503d2 0x7ec371837902da)) (q (w 0x16c2c081350196 0x172410984470662 0x1b5a086c38d0a2a 0x30fc06a82ff00b2) (w 0x118c24285c50f9a 0xaac21d836f0e42 0xe3428a8213069a 0x16c0868d170b92))) (q (q (w 0x130436e416d8a7a 0x1bf45ff816d03c7 0x1b8c0fd8ca50e56 0x17240868d17088e) (w 0x5b62c0833108d2 0x11fc23c8cb11c19 0x1412105c5b70e1e 0x12cc6b084870aea)) (q (w 0xc44578bff0f9a 0x133c0d485c50f1e 0x1c0c37e8ca502da 0x1cb4391872b0cca) (w 0x1454109834d08d2 0x111c37180cb071a 0x43468b83310b92 0x8bc2e8403180b6)))) (q (q (q (w 0x172422386e30062 0xd0a018c10d1a2e 0x43405080311a2e 0x2eec2b58b4c8063) (w 0x16602c84948143 0x14ca050c0a1074d 0x1da43d7810d8cee 0x221445d880510a6)) (q (w 0x153c2e2868d0f1e 0x2240c1841b02ba 0x323c255806f0092 0xd341a583bf084e) (w 0x1641d083790636 0x10e409c853b0706 0x1b8c263838b0e42 0xcc402d8caf0faa))) (q (q (w 0xe3428a82130062 0x1724155858103f6 0xd2c02c416d826a 0x1454109805b0307) (w 0x172409a82ab071a 0x23341a68058845f 0x214c11787cd14ca 0x16c3c78885070a)) (q (w 0x7ec1c685150426 0x4d42e482ab0b02 0x14ec670405b82da 0xc60188192826b) (w 0xd341a58cdf084d 0x171402d416d8636 0xd2c16c40318062 0x1e3402c834d0672))))) (q (q (q (q (w 0xc4441838d0426 0x16e28a89790b7e 0x1f2c43f865b0405 0x41448588cb1a22) (w 0x323c19a41938636 0x214419e89091196 0x84c449831b0326 0x20e4082838d0a2a)) (q (w 0x64e018878d1106 0x9020fdc0710de5 0x15405d80bf02fa 0x1d9c151806f077e) (w 0x7ec40181b906ee 0xe3426788830f1a 0x244c888ad0a2a 0xf202ac0311072))) (q (q (w 0x1f2c26b803d88e6 0x441df8279072e 0xa5c17883cb00e2 0x154428890b1196) (w 0x16c41c81050326 0x21ac3c6800f0012 0x248401888831126 0x25e42db838d099e)) (q (w 0x2ffc3e540118a2a 0x16e10c886c80ab 0xc400885bf0b85 0xd2008c51512f2) (w 0x232a01ac38f0802 0x32bc31a860b15a2 0x16dc1a7886d01ce 0x1f6440142038b7a)))) (q (q (q (w 0x214438081fb0cca 0x232c248890b096a 0x41410181930c1a 0x10742db88831072) (w 0x1d9c26785a30b32 0xd401888930f1a 0x4421a842b0776 0x145410989790b7a)) (q (w 0x35c3a14193871a 0xb8c0e9859b0446 0x17fc18d811f01e6 0x1c0437a86651202) (w 0x1e340348491096a 0x8be1a6860c8407 0x16c1d582031005 0xd40c9822f1196))) (q (q (w 0x169c2cc85a30ece 0x107421a842b0776 0x16dc2df85bd0022 0x220c4498979099e) (w 0xe3428a82130062 0x119457e86728023 0xe3443680e7195e 0x239c5b480110352)) (q (w 0x124420e84b50dea 0xd601888831126 0xaac22c81d308dd 0x7dc26a81ee80b7) (w 0xd402d885104fa 0x1a44480816d0bf6 0x124425a87010dea 0x62c1c685150426)))))) (q (q (q (q (q (w 0x107444180cb115a 0x10d43b380691126 0x1e3400881a11006 0x11e42bc40358062) (w 0x334c2ce856880b7 0x21441608a788327 0x352c1fb8caf02fe 0x11cc0c984870c6a)) (q (w 0xd4465805b0f5a 0x84c449878d0b6e 0x220c008838d0a2a 0x2da42158431086a) (w 0x11cc1c840358062 0x224c06b80ed0f5a 0xc4c36a885080b7 0x12dc37b88f30bc6))) (q (q (w 0x1f5423484790f5a 0xd4263852d00b6 0x10c42158b690272 0xc4449841d086a) (w 0x440d0838d0a2a 0x16e231836e806b 0x3540c9cb1f0f95 0x24040b6805910da)) (q (w 0x5b615588830dea 0x354387811d05c5 0x1f2c465834b1a7e 0x5b42598bff0922) (w 0x11a421d805b090a 0x178444188930f1a 0x1614436405b8556 0x34fc36780590582)))) (q (q (q (w 0x12443e588cb0696 0x84c44184b317fe 0xaac0d4838d0a2a 0x1eb208ec0311126) (w 0x23cc2f1831302da 0x16c3c6811d0dee 0xd41c584c70a5a 0x145410980110352)) (q (w 0x4760188893071a 0x1641a6834b0571 0x3b43ea843910da 0x1e3408e84730f5a) (w 0xe2c02d82ab1126 0x440d48883006a 0xe3428a80310426 0xefc3978d4e80b7))) (q (q (w 0x278c079839705c2 0x47623984911782 0x18641f38a6f0b65 0x17e43d6811d1196) (w 0x16c428860105fa 0x6844498515071a 0x32c15580110352 0x16e01a80311106)) (q (w 0x11641f3828f0b5d 0xaac06582fd0bf2 0x1eb40598154823b 0xfdc03c80b501a2) (w 0x2fac24383bf07e6 0x45c2d78cd30142 0x224c3c68515071a 0x21b442885b71106))))) (q (q (q (q (w 0x34466b40a18062 0x2fac11180b387e6 0x77c05940b584b6 0x187c301856d0ab2) (w 0x39c05080b50b6a 0x224c02c834f10da 0x17841c682130062 0x16dc15580cb0352)) (q (w 0x16c260811d0b7a 0x145400881a1006a 0x16d4135893c8143 0xd2c465861f0f96) (w 0x47442880a1069a 0x220c01a805b0982 0x17841c685150426 0xd601880110342))) (q (q (w 0x1f2c01ec03d14a1 0x232c19e8d1110a2 0x21ac3c6831b09a6 0x16e46a5861280b7) (w 0x32bc3ea856d0716 0x11cc3d680ed0e1e 0x1454109805b08d2 0x1f2c48588cb071a)) (q (w 0x220c01a8839007a 0xc43c6886b1126 0x106c1d081e08143 0x302404f85a504d2) (w 0xe2c6a587310e3a 0x15b409e805b098e 0x68401e87cb0e1e 0x1454109886b0022)))) (q (q (q (w 0x20e448588cb071a 0x224c3c68883006a 0x82c65740b38062 0x145410980ed0166) (w 0x1f2c48588cb071a 0x220c01a8839007a 0xc43c6886b1126 0x178c1f084b68167)) (q (w 0xc8c47987010cda 0x23ac32e86650456 0x1b2450940b5823e 0x287427181ed0e12) (w 0x2d402f83bf072e 0x2d34456854f0372 0xacc45b886b0972 0x242c465810517da))) (q (q (w 0x31f431840b58626 0x2bac4eb801b0aea 0x1ccc364866511ce 0x131c29685e30e72) (w 0xc4c243848f016a 0x28405987ad0376 0x242c465803d0f96 0x1e3408288b710d6)) (q (w 0x440d0880300b6 0x145410980351072 0xc44498883071a 0x12445ad88ca807b) (w 0xe3428a8213090e 0x16e01888931106 0xe5c050c6651bc9 0x2ce25984570e02))))))))) (q (q (q (q (q (q (q (q (w 0x220c082851508e6 0x1bb41d080a0816b 0xe2c229886d00ba 0x1f546578bd10872) (w 0x3b408280b308d2 0x16c0d480b50f5a 0xe3428a803d10a2 0x220c00880351072)) (q (w 0xf6018878d1126 0x26dc33287011365 0x200c01e84350ece 0x20e408280110342) (w 0x1e344498883006a 0x3b43d640118062 0x4423484730faa 0xf4218842b0272))) (q (q (w 0xd82008c0311126 0x149434b83210126 0x28f400f81a503ce 0x1c0437a86c91202) (w 0x345c46584910966 0x17cc23484810f5a 0x131c31785b71006 0xe3400888c90a76)) (q (w 0x224c45b878d0a2a 0x7a008c0311106 0x1aa406f8a3d12fe 0x232c24884b30e02) (w 0x62c3d685b71a2e 0x14ec5db8481098e 0x224c3c68515071a 0x11a400880311106)))) (q (q (q (w 0xd607f80b2803f 0x44018801f0749 0x462e68010803f 0xe3400881351191) (w 0x4600f80310a2a 0x27dc11985091195 0x35409580991072 0x1f2c2498034803f)) (q (w 0x261425c88ad003e 0xef41dd88831126 0x11a4087847f0902 0xdec072852f0262) (w 0x294039806f18d6 0x1e3400888c3071a 0x3fc59e8bfe803f 0x224c234878d1106))) (q (q (w 0x109471b403180be 0x230c06b8893006b 0x7c44187670022 0xb44bc403d8f1a) (w 0x32bc0ae83bd06fa 0x7c1c68031007a 0x1262016c7cb0792 0x38e446583491a96)) (q (w 0x12c4418893084a 0x394075886d013a 0x1e3400888c301ae 0xf2400f876700be) (w 0x12446224031805a 0xc6c1a484251196 0x106c0b988930a9e 0x13f41ea403d9186))))) (q (q (q (q (w 0xd040ec805b915a 0x1c0433287d91072 0x224c4658425096a 0xf42438d4b082a) (w 0xe840258c6d0502 0x230c0078009013a 0xa0402d403d8792 0x1d401588031322)) (q (w 0x16e00888c3084a 0x21b406a8c311071 0x12d4380866500b6 0x224c465805b884a) (w 0x4446184871a96 0xf243b3805f0f1a 0x124402d409d9106 0x17c00888c31196))) (q (q (w 0x16e3c688830ece 0x5c44c284191699 0x21b403c812b0a32 0x2861e48011071a) (w 0x1954055808f13f5 0xcea047c78d0cca 0x358c2ca84690a5a 0x13f404787010e3e)) (q (w 0x200c4c88281115a 0x2f8405080750056 0x224c212805b0692 0x230c1c6803d013a) (w 0x1d9c02f878d0022 0xc4441802d003e 0xfe40ae402d8776 0x32bc1de8139098e)))) (q (q (q (w 0xb4087838d0faa 0x26641e089788063 0x13c1de8011071a 0x14bc075886d00e2) (w 0xc4076802d021e 0xef438a8984807b 0x1c4076838d007a 0x14bc01880eb10da)) (q (w 0xf6008802d021e 0x232c0fa8c4f0d3d 0x198471c87cb0c4e 0x13f42cd8425006a) (w 0x16fc25c88ad1126 0x12c0268281007a 0x35c075886d18da 0x43c29788830062))) (q (q (w 0x230c00f8767005a 0x7e02f878d0022 0x20e408281b916f1 0x297c17984fd05be) (w 0x12c038804d18da 0x17c461800f00de 0xe92016c78d10a2 0xb443640318902)) (q (w 0xc42978caf01d6 0x16fc008838d1106 0x2612016c4b9115a 0x31b4297847f0902) (w 0xac11f81ab03ca 0xb41de8979098e 0x1f2a016c011071a 0x3cc07f86730256)))))) (q (q (q (q (q (w 0x78c267818b07ae 0x7fc401827f09fa 0x12044c284b9115a 0xe3429782af08fe) (w 0x17c3c680111186 0xb4076888310a2 0x60c3e54031877a 0x21b408280ff1072)) (q (w 0x62c0d3802b07ae 0x78c13f84fd099e 0x12e40ff88ad1006 0x11fc24089850b7e) (w 0x1e3400888c3071a 0x3b4441885100be 0xc41dd83bd005a 0x22b427e89bc806b))) (q (q (w 0x14b463684ed0ece 0x1c84037804d0316 0x32bc0698979098e 0xebc4498031006a) (w 0x1e34461838d077a 0xb6008802d01da 0x220c07f84930361 0x10943e5805f0f1a)) (q (w 0x5f43b380111186 0xb400f81791126 0x12443a2816e803f 0x9bc707402d890e) (w 0x64459882bb0063 0x107c23686330d32 0x2e1c259803f029e 0x13f403c817b005a)))) (q (q (q (w 0x256445b886b03ca 0x1c042b3865b11ce 0x232404388ad0cca 0x17c090865d0b9a) (w 0x5d2016c78d01be 0x232c1168d8318be 0x10944d88e39090e 0x25ac3e5802d18d6)) (q (w 0x3c427880c3019a 0x196c4738029056e 0x232404386650e02 0x37c02f81210b9a) (w 0x44461801f0f5a 0x11a42c240298f1a 0x1c403a8d6306f6 0x4446180fb18d6))) (q (q (w 0x232c6c18ade805b 0x11a425984870922 0x165201ac4390faa 0xa04236848f0e16) (w 0xf62128d631362 0xd401e8aa50ecd 0xa4016818d09fa 0x1c6c4ac886b097a)) (q (w 0x199438085670cc2 0x17344648087115a 0x37c02f81210cba 0x44461801f0f5a) (w 0xc0c63540298f1a 0xa4428830d153a 0x37c09086630d8e 0x1e3400f87ad00be))))) (q (q (q (q (w 0x31b2014c0111186 0x200c03a81a10432 0x2b40a28d62805b 0x194c37e859b006b) (w 0x1b0c36286c70cbe 0x358a01ec42504fe 0x10940a38143072a 0x52432980ac809b)) (q (w 0x134090869b0cc2 0x9fc212803d0606 0x1bf42b382d6807b 0xf5c06e868f0206) (w 0x22b427e82d503ee 0x864178818b0196 0x1e3445b886b0e5e 0x30c428827f03ca))) (q (q (w 0x1cc037886d009b 0x2144016803d0ece 0x1e3400f87ad00be 0xb601480111186) (w 0x6dc01d858b03dd 0x86436a818b1072 0x10e43ea8469096e 0xa400888c300be)) (q (w 0x189c32d88e7005a 0xee3c681190cc2 0x1d9c21282810069 0x194c01d837b00e6) (w 0xb5c01b81190cc2 0x17c45b886b0ace 0x35c01480111186 0x7c3d680dd01b2)))) (q (q (q (w 0x30d4465401f8f1a 0x32c36688ad006b 0x47c07981051072 0x1c0437a86651202) (w 0x17c00888c3003e 0x7e01680290f1a 0x142c51f83af1721 0x20e428f88ad0972)) (q (w 0x48432d88e903ca 0x7e3c6805f003e 0x5942fe872f10d9 0x7c17e82ab0bf2) (w 0x132a00fc02d0052 0x684175886d01ce 0x3ec28c81fb00ea 0xe34014802d003e))) (q (q (w 0x17e4170401f9106 0x7c449402985fa 0x53c3ed8136803f 0x25ec393865b0dea) (w 0x22dc43584910762 0x200c41488cb1126 0x192445686010f5a 0x1bcc15588830196)) (q (w 0x44461878d003e 0x196c1d888ca805b 0x35c14a811b00ae 0x1f2c44984930daa) (w 0x220c01680f31a7e 0x32c15588ad02ca 0xb63c680111186 0x159c01dc0d905ad))))))) (q (q (q (q (q (q (w 0x196c37a8d490fb6 0x6e4027c6ab007b 0x1e627e826700b7 0x23e4878c0916c1) (w 0x232c3d68e210079 0xad44c2808f07e2 0x1cbc43680370746 0xe3425c850b0e42)) (q (w 0x20e445b878d10d6 0x7c3798803005a 0x15201ec0111186 0x11a408786fd1962) (w 0xb4c02282230d62 0x16fc2e082ad034e 0x3b416282cb0b76 0x8cc46581b9020a))) (q (q (w 0x1bcc401803d115a 0x1e340168839003e 0x1eb2022c0111186 0xf4456804500f2) (w 0x21ac00888c3020a 0xb441c88b70f1a 0x220c00f86f31006 0x10fc162402d9126)) (q (w 0x1c0419b403d8b82 0x199424480458d8e 0x46c47c87ad0cc6 0xf43ea80d701da) (w 0x22dc435810513f2 0xb442880111186 0x1563c688931106 0x15441c82ab1449)))) (q (q (q (w 0x3c00483a3115a 0xeb40694055872e 0x1bac3728caf0872 0xd6202ac38d00aa) (w 0x11ac2c4821f0a6a 0x23242398313079e 0x130c16a81eb00ce 0x224c45b886b0316)) (q (w 0x230c428827f09e6 0x20e4082805a80f3 0x22dc43580790d76 0x8d202dc8c31126) (w 0x16c40140798ace 0x442858519115a 0x35c3c68883005a 0x21b401b80ed0f5a))) (q (q (w 0xe3437787d501ce 0x7c4182898280b7 0x1a440d28a9d0236 0x19c38f86c90cca) (w 0x62c29682d50b2a 0x11ac464829703d6 0x22dc435827f09fa 0x35c44988511186)) (q (w 0x261a047c0ed0f5a 0xe34317820d07d6 0xdfc274409d8022 0xafc41c8b931196) (w 0x12e44c880cb056a 0x200c13f808f115a 0x16c1df841d013a 0x1bbc3ea80e710da))))) (q (q (q (q (w 0x44461838d007a 0xb4428801f0f1a 0xff201ec0551106 0x6e4165818b0d12) (w 0x1a4c2984055820a 0x12e42858c09098e 0x1545c988ad1196 0xf41c6873d1072)) (q (w 0x230c016885104fe 0xf4223878d0022 0xfd44c3402d9106 0x200c28c862f041a) (w 0x441c6803d005a 0x111c164402d803e 0x68412785bf007b 0x95434281c480ab))) (q (q (w 0x2b543ec81ef0b22 0x195438d80ab09fa 0x18b434d86650d22 0x1c0437d80690502) (w 0x107421684b70ece 0x21ac01b83a1077e 0x1f642fc883880b7 0x1c040348665009a)) (q (w 0x107421684b70ece 0x1544018469005a 0x4446188930f1a 0x18c0338e3e811f) (w 0x17e4135804d138a 0x28743b388390176 0x136445684fd137a 0xefc1cb839f0826)))) (q (q (q (w 0x16c06980c3011e 0x120444187ad0482 0x69c260854d16c2 0xe3401e818b0352) (w 0x1e3443580111186 0x11a4016801f116e 0x14b402a88031126 0xaf44bc403d87ea)) (q (w 0x334c310404d8b7e 0x104450e88390bf2 0x230c27e8397081e 0x12dc221876680b7) (w 0x16c1df841d085a 0x13f42348b610bde 0x2da047c8c31126 0xdb41b5861318be))) (q (q (w 0x27630e8623067a 0x23404e8b950069 0x1d9c216810f0c6a 0x1bd4348890101c6) (w 0x10741f484b70e02 0x224c45684fd08d2 0x140c465409d9186 0x284c18d834d0d7e)) (q (w 0x43c1d387ad00b2 0x1f2a050c8ad1186 0x2ff406a88cb059e 0x2841e983a106f6) (w 0x17e4428862304fe 0xefc1cb8a1d1072 0x220c04788c9013a 0x6a40d388ad09fa)))))) (q (q (q (q (q (w 0x133c2db84b90316 0xe34026803d098e 0x7c3c680111186 0x1544018893005a) (w 0x13628f8838807b 0x1c04359843b06de 0x106a047c4690966 0x15dc04f861100b6)) (q (w 0x124c3e58d110e1e 0x16e449808f090e 0x124c20d809f0f95 0x12940c9408f890e) (w 0x38c3b3809b0836 0x23c25987010d22 0x16c4d683ad0aee 0x224c11088cb09e6))) (q (q (w 0x16e1e988c308d2 0x6e41338105009d 0x200c45b886b1072 0x3640e1404f8f1a) (w 0x333c1e3865f0992 0x87c20f86c30912 0xc4c2358a130a6a 0x17e4428827f079e)) (q (w 0x16c08787ad009e 0x22dc43588c90772 0x13cc02a880308d2 0x12fc0d3818b115a) (w 0x4446188930f1a 0xf4285802d1106 0x232c21d85a880b7 0x1a5a047c8930922)))) (q (q (q (w 0xc14187869119f6 0x12cc0f3821f0e02 0x17e4428827f011e 0x16c24087ad009e) (w 0x230c0c584bf1106 0xb445b878d0022 0x154401889308d2 0xf428588ad09e6)) (q (w 0x16c2fc86dc80b7 0x23e223802d00aa 0xe4c1f787d90ecd 0x1ac42a687d30cc6) (w 0xb242df82d3099a 0x3b45f0810f08fe 0x41411987ad1196 0x20e4178804f0372))) (q (q (w 0x44461838d011e 0x224c016801f0f1a 0x22b427980551006 0x220c02d803d0a16) (w 0x200c27e804e807b 0x1c0419b885105d6 0x1a0433186650d8e 0x20e40828d4913f2)) (q (w 0x1563c688b710d6 0x15540ee849d0429 0x7ac296858f0b5a 0x2a742b388c9060a) (w 0x1c045098363034a 0x1994473871b0d8e 0x21ac32d86610cc6 0x214413f84fd116e))))) (q (q (q (q (w 0xc14672405b9186 0x1a3c0d28a9d0332 0x23e13f84fd0d8e 0x19ec04786fd00f1) (w 0x70c07c84c90c62 0x214402d87db0236 0xb3417385f91006 0x264401b88ad00aa)) (q (w 0x39c16087ad10da 0x12f406b80ed01de 0x1e3401688b710d6 0x44461803d1106) (w 0x14a4264823480ab 0x1e62b387db01f2 0x159c03c803b0235 0x16201dc7db0232))) (q (q (w 0x130c67e886d083a 0x7ac164852d0352 0x284c1b188c90636 0x1c0437d86c90e36) (w 0x1f5421c85c1071a 0x214413f803d00aa 0x44461802d0bf2 0x1e402d803a80f3)) (q (w 0x21ac02782cd0bf2 0x220c01688b70f1a 0x230c45684fd007a 0x114a01dc8030022) (w 0x3cc69f804f9a82 0x6a40f881b307e6 0xd8c18d82c90316 0x13f442882f104fe)))) (q (q (q (w 0x196c4738803115a 0x198c36386610c4e 0x16c2fc804c80b7 0x22b43c6865b11d2) (w 0x15dc387404d9006 0x124c09c86130f96 0x5744d18085090e 0x232c3b3833d02fa)) (q (w 0x8cc0dc87d9034e 0x17e441c82c9020a 0x16e3d685c10b72 0x121c24986df0f95) (w 0x23245f6855680f3 0x34fc26187cb0be6 0x6cc20e83f300b2 0x7c425a8cb30636))) (q (q (w 0x1b2434886f506c6 0x1e422986ed11ce 0xe344fc89b70ece 0x13f42dc88b710d6) (w 0x16c428827f05e2 0x22b401d87ad009a 0x200c3c6802d1106 0x69c0c580111186)) (q (w 0x170416481a910da 0xf402a87d50872 0xb8c51b838080f3 0x3cc07f87cb0696) (w 0x6a40d3886d00f2 0xbc421c85b90592 0x17043d6804d00b6 0x1f5440188ad0076)))))))) (q (q (q (q (q (w 0x1e3401e888300aa 0xb601680111186 0xefc15a840d0271 0x142c06983a319d2) (w 0x93a01dc439071a 0x32bc01d802d0342 0x7c1c680550faa 0xdd2016c893007a)) (q (w 0x158a01dc1c30232 0xe94016403d893a 0x123c1cc8640809b 0x16e07088f880ab) (w 0xe5c1ec841d1c69 0x224c070801f00b6 0x354a02dc78d005a 0x34d41ed89230c42))) (q (q (w 0x3fc41c87cb039a 0x4402d80f3020a 0x1204297886d0f1a 0x17c202dc017009a) (w 0x18846a983511a16 0x73402684810022 0x16fc4cc8b3a80f3 0x1e42e98c4f1892)) (q (w 0x20e43e581cd05d2 0x1e34079810501fe 0x1e628c804d0902 0xe5c3808c6907b1) (w 0x1e400d88f90cca 0xb4070801f00b6 0x14bc43688930f1a 0x16e00b804d0902)))) (q (q (q (w 0xc5c48780931195 0x9bc13b88511202 0x27cc59882d50cb6 0x13f403381910d4a) (w 0x504240805b1006 0x230c07085e1116e 0xb404388ad0022 0xfa02dc78d009a)) (q (w 0xc2413787010d3a 0x1a945988665062a 0x13f403381910fb6 0x38445b886b1006) (w 0x10740b540798f1a 0x19944738701096a 0x23e449801f0cb6 0xba414e834113b1))) (q (q (w 0x2142049c30d10a2 0xd84465891f078a 0xbd417d8a1b1ade 0xfc22f86690252) (w 0x1bf4360814b02a2 0x1a9c4ac89010c76 0x1d9c04982bb0d46 0x20e400e801900ca)) (q (w 0x34841b381210f96 0x178445b886b011e 0x1eb403c80e10006 0x13404388ad00b6) (w 0x230c01688930f1a 0x24340a640038022 0x2472032c4b300b7 0x232c2e987cb0c2e))))) (q (q (q (q (w 0x198c332804480f3 0x8415d40459a92 0x8633589590296 0x48400e801912c9) (w 0x5d409180210cba 0x34fc4f8835518be 0x214418680451072 0x38400b88b710d6)) (q (w 0x21c00880791186 0x123c243878d005a 0x174c24987cb0912 0x224c00184911196) (w 0x2a43b34019809a 0xf2c1f2826b085a 0x3425b8519041e 0xf7421088030122))) (q (q (w 0xbbc0d981b90ca2 0x23bc19182d319fe 0xe3441c82ed020a 0x5c00f88b710d6) (w 0x123c04388ad0002 0x1ec240852f0912 0x23a424987cb090e 0x1c0433086530cb6)) (q (w 0x19744ac82270cca 0x2f8442886630d8e 0x124446580190f5a 0x230c449804d0006) (w 0xb43c680e10022 0x313c2e087d48003 0x317c0e98499003b 0x34fc4f883551892)))) (q (q (w 0x14bc43685d30022 0x3522010c04d0902 0x1eb401088390002 0x12443e588cb0032) (w 0x21c00184870926 0x38400b804d1126 0x6441802d0f1a 0x27c442880451071)) (w 0x1f2c46585d3045a 0x104422b84930922 0x37c45b886b072e 0x7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15368912901),(1,1551051626388781624878065631484158209256495285666689785878),(2,16979533911),(3,19949194611137382822494212),(6,14631420108),(8,1974501),(9,119860593524883),(10,21103948867122305497852509274935459865),(13,153933305790469),(14,631418639156108520152953438356),(15,15369052280),(16,5172583970568441584585403488305272),(17,10920940892388331790341),(18,3800452665380647936007),(19,29233489743258859057703015209929316687933861994518),(20,8449478081103512387636),(22,15368912948),(23,71115989949248703876587916558055432221),(24,1000289707807975867736719171613),(26,115461787259680615241097303),(28,232759023920552554471440326663),(29,123622995624126565484666905),(30,6937277362911205783907758458003481),(31,1010265461698437987236542169117),(32,1720444884026400827),(33,8523251546600273862791),(34,1260136399559269766586853486936634398634876948),(35,262474118556631218402674139167),(38,16913309816),(39,12618284581135665782806),(42,1860043277463117903),(43,1148524020133584948),(44,70125372265993148158066823),(45,13023815680191956729876),(46,981900731069595794),(50,29319919527904767895617556),(53,122113314206249757130022941),(60,9335052406525638148126),(61,1139532766213562525),(63,62870636581019528467644549),(67,1139537705156648985),(69,16913301628),(87,1540300897656692758),(88,421967749342211455522532582621320298250244),(98,19949194611138482535448580),(99,28412155085388391460806675),(100,1878015339741216787),(101,127008962437172),(103,1966192),(113,89464680084040120937947153),(115,10000425012),(116,86321663090740),(118,10537312308),(119,10000310324),(120,702643465285042229),(122,2150098845719631791801134525636612),(123,140195249438784),(125,1376296),(126,1261038134314082312),(128,111225344837137533896089641),(131,1153060607593136293),(133,53171412006152339592386521244270780445),(134,172881056634404904272801227465333502320657),(135,14832746653),(137,12215107735),(140,1261055727171215367),(151,589329584920166268654061821960),(153,8117351106189076889745),(155,58488323989294119294436829104760209412),(156,14161658060),(158,140202430685341),(167,12618036868861837647879),(171,3568500366793346693032449944603238202729480198),(172,8032780027623381437812186888495159),(177,20771337609743961784390301034488209425),(178,1031425481684066356),(180,8228238736214193242252),(195,421967749342159459622661945971799740268548),(196,76775681921134051743604901),(198,11363433064927097757716),(199,89464348029149190027550728),(202,89464348029139843910148101),(203,10773348923201055662084),(205,95119098552372),(206,9335137989766461972532),(207,92919806599220),(208,125905424130100),(209,1134975283938983988),(210,1441187617906696221),(212,125905155432500),(215,4685909894469454848025),(222,13208377720715449131055),(224,111225787599531549271793705),(227,2150175606465101724096830399414301),(235,1585320401255981085),(237,72237487172567496131051568),(243,8052413747579061154962553893527577),(244,139101106806848),(245,1139542662959562944),(254,140754468184116),(256,76473782543651415709163668),(258,38387453493357689371549721),(266,311992928758686608703401328670),(268,11007057972),(269,38387195238940657437827097),(271,3579091739246523285552),(273,12483674284),(275,11807303351597028188180),(280,544992736026787920),(282,67798660490777699302040510613112242205),(284,515044717463179285298995593348),(286,2576165633193640785307732891901977),(289,1010265462141191375150966825026),(291,13208377720715449065513),(295,125909249368228),(299,122113314206249757130063927),(303,113260906135695),(307,3837386685925652897799),(312,37480722248663321169739820),(326,571992890830938134),(332,77380587593311189632024628),(333,626470506219255790949660500104),(336,9224241334397867106356),(338,9408920472359223689406),(340,279807395833728110513388732462),(341,12282388532),(342,12550823988),(344,479170746916824337051871554308385066426393),(345,562985691509088278),(352,101715899752500),(353,101167016476724),(355,828760198978109492),(356,97867541938228),(357,101166076821556),(363,3925084980185476490402000250748499459504652292),(370,58488547095799759462933123253595029532),(371,101717107875892),(373,106115288604724),(377,105565532782645),(380,2576145826152975325735737513730070),(382,1031430430359216180),(385,1441214007528095761),(387,15089999660526313381934),(396,307041168527758110209454997532),(399,14610298723676822274079),(407,1950094376940412945),(409,9298194966416557285481),(415,1764733055693061634021262897496068),(419,8120885272),(421,105015642783903),(422,140200551833772),(425,77380661434325732129390767),(429,1144019320927789214),(431,1445703312832929799),(435,10330568524685056909337),(441,391843406701338644),(445,9798992004),(451,9408911459111648346271),(455,120960373006388),(462,1153061709117382719),(467,126457663250566),(472,1860056472676524126),(483,15053020595190753755202),(485,70125372315536041654239364),(491,31433842382078812268707848),(492,1031438677166071944),(497,3579091736498549604381),(502,8449626711985977663541),(504,139100570230836),(510,89464680079549716725309476),(514,66195809922898494143733812),(515,168797668150216573936684183444274720972806),(516,544992731194359816),(517,67405252188283597323616392),(529,1148557009375518913),(531,2080894),(532,572017632325894231),(535,176480139878479),(544,9408965508355497402529),(546,1022608598670675382811293573145),(549,4685981958108659130390),(551,29319845718411576177057817),(558,138551418126457),(570,307041169708493860410606764060),(573,139104060399773),(577,1139536613564719249),(581,1265573624208392209),(587,1585320400517718047),(589,3468379729265103708185),(590,1540281106178498585),(591,572014334193623119),(592,986376289995956372),(595,17047478477),(596,14966956190),(597,17047478430),(600,34155733495824480477560849),(605,15436906723),(610,89464680084040121072164881),(612,983009019209995691254937231378),(620,436899747497435206),(624,3579082725447514112020),(627,125909249368197),(629,1148557007093506231),(635,4464575984431777783833),(640,67102135271649454511538321),(646,122113314269304002955452469),(651,15301812311),(656,31434469571377318393446417),(657,950363987329343654),(658,1441221704109383721),(659,139103656943718),(660,15089828501747556081668),(661,1585336894332993567),(663,125908846616723),(665,172881056634404904272801227475779668123673),(668,13429788191944442740780),(677,1080994217999302828),(681,34155733495845923638968337),(685,307041169708493862060008423452),(686,119688342114800850189107244),(687,32070850690196588342734580315711086673),(688,9298240003512342618217),(691,1585329197751574557),(695,8523251547150365376647),(701,77380661434356521609183406),(703,1396149423549374486),(705,1697926886091186270),(717,1261030437329993745),(719,31433842382079911780335633),(724,9408979012556504358964),(726,111225861386506744732450857),(728,138001058529332),(743,7748727289405614060789395989651518),(749,1035927981531652233),(751,21103644608692608973194863281422131204),(754,572010482681241625),(756,9408979013652660330548),(757,139104327958615),(758,631425893449098647704700092468),(762,1080932088410931287),(764,106115288719412),(772,139103522725988),(775,106115153993840),(786,1751936540138848260),(788,34156213174242234870497297),(789,1787965337157812228),(792,1823994134176776196),(793,1842008532686258180),(795,188574767759422),(796,479164098140114835557433659434000065962004),(798,7121271975399778410631),(799,11843318661460032880688),(802,8194885795656482901275040144597036),(803,1540284404982276118),(805,67102504287595721525436558),(807,3350797),(811,1148544912465322129),(812,1585336894333083677),(815,3449113),(817,3514649),(818,3547417),(819,3318043),(821,3416349),(822,262470492037476332793191841836),(824,3383583),(826,3547423),(828,38387564236878025916399665),(830,3350821),(832,436899197472710678),(833,792366253381403565750231441430),(835,124522790807472577557241878),(837,2892073),(838,4685968444013859799102),(840,3547433),(841,16980353230),(842,123625283020393905364606980),(843,1783483730447679532),(844,14942340130748496445506),(845,34155733486817281222803473),(846,1842030525603495980),(848,11252991316006586122306),(853,227052842434582),(854,17181941979),(857,3547447),(858,49187358565167906820731697376048496644),(859,101167016222772),(860,68177841971287),(861,101167352021044),(862,9408884439712303341743),(868,3547457),(869,32040297760945562395926534),(872,124806919127092),(873,435803256100726314392596783185),(874,106115154214964),(876,14610298737421724516418),(877,106115154346036),(880,101167016419380),(883,3449175),(888,623971955755936409499168309278),(894,3514721),(897,3383655),(898,1616862092798517342),(899,3481959),(901,307042076661112988414421516332),(903,9408623198495705374772),(904,125906363686964),(908,9335097462319832473652),(909,3481969),(914,626469297182814283415147479093),(915,423386195674996755),(919,12349235252),(922,92370050850869),(923,1396163717603188767),(925,4685968442362645954608),(943,544997681681367081),(958,69824827285535),(1002,125908847050900),(1004,10330568524684251570193),(1005,1261030437598470149),(1009,131957302001805),(1011,138003474841748),(1023,111225344837124888237309997),(1043,1491011),(1056,1012738319093439244299231444996),(1082,138553766936697),(1087,1860034479222349855),(1127,1540287703919812687),(1129,76473782525577637195653173),(1134,16913301625),(1135,3468379737509561810952),(1136,3579060201952221798408),(1139,3383639),(1140,3383607),(1143,279253415144636436),(1147,1720444884228038718),(1148,3468379737509561810964),(1151,1153061709319864540),(1152,3383679),(1154,981885336094474395),(1156,106115691282591),(1157,4685909891719199383577),(1159,140204712886465),(1160,2629929),(1163,77380587539282838315892845),(1164,4685981958111478136912),(1167,1157494381789249600),(1170,9408668240540568117398),(1185,7464798320405253595352206540406832),(1196,3416373),(1201,544992733879042096),(1207,227055460081686),(1210,8892199939422498898056),(1212,127558718603428),(1214,990879889489010821),(1221,3449129),(1222,3023145),(1224,15504023716),(1225,1062275868309898563590751469634),(1228,1139538264443338957),(1229,1441221704109449264),(1230,194072325898302),(1232,3514711),(1234,4685909891716514758676),(1236,3579091739246523301948),(1240,1585329197751713809),(1243,1261030437330010129),(1248,1148555359906676799),(1250,34156139369260889183748144),(1255,3023169),(1257,9408965508355296051359),(1259,1261038134985170951),(1261,2629913),(1262,2398346971949840908308),(1263,2398355979149095649300),(1272,9408965508355497320607),(1274,990879889623326867),(1276,4169428084752130891798),(1279,137454121574547),(1281,1441187618913329169),(1284,3579082725450198794288),(1287,120960373596308),(1288,13614165527149926465544),(1292,62870636662092569238446216),(1293,1720444884228038750),(1294,31435871731111196889522201),(1295,10604437637),(1301,314470321470415540720478142508),(1306,13577348635934729969705),(1318,8523224525002509566087),(1329,8117310574342186369157),(1331,648584321401495593),(1334,8781650092015765151889),(1341,3210026233039891406868),(1342,9445881505701738938527),(1350,106115355779217),(1351,14647012062339038109700),(1354,1720444883154198590),(1355,123314603042287727034376258),(1357,1144046262788145329),(1358,1441214007528095785),(1365,572010485298987070),(1367,125351909728297),(1368,139653278580857),(1372,1080994217999442092),(1375,1153060607593136300),(1382,9445881516149313994911),(1383,1867862),(1384,572010485164728342),(1385,1153061709319618680),(1386,14942159953224739758086),(1387,13208440776058035019846),(1390,7674638256169058181253),(1401,62870636590033325060661368),(1402,15301845112),(1403,140204713017537),(1412,168797668150216573936684183442075429158916),(1414,9335137996363531542673),(1430,544992731194376212),(1431,10367538570177045381128),(1436,140204713058524),(1442,140204713058477),(1443,119860593524822),(1447,4685896368825488072733),(1452,1860056469454905366),(1456,139103053660280),(1457,16912416869),(1460,132505782591608),(1468,31433842382079911780335624),(1470,9408965499558397796542),(1473,1148557009375207615),(1475,3579091732646768836616),(1476,408554369103544751602471739409),(1479,176475777458198),(1481,4685864843627626627097),(1484,14610330271413866733609),(1490,1396151622303997977),(1491,1396172513696210991),(1501,126458804101254),(1504,436900847076171798),(1508,34156139369260889183625233),(1511,1044942874816946247),(1512,120960977502356),(1515,1585320400987488287),(1520,140204712665245),(1522,10810269458237556883522),(1526,563003285842878486),(1532,1153060609002799278),(1535,1585320401323089951),(1540,1148545463832297679),(1544,1950120765420961833),(1546,139105000063133),(1549,14647165178680061501444),(1550,1044925280349356118),(1552,129757943210148),(1569,111225344864159681416273961),(1572,626473226191728011716364329117),(1575,9408663734191356371094),(1576,269899643983874462136911577092),(1577,14905446628856040955950),(1580,1148557008100139191),(1581,1396163717401862169),(1582,1860034479021023257),(1583,131957436235919),(1585,1540300898059345942),(1589,75324599894032),(1595,77380587593332631719485585),(1601,1540282755445891091),(1607,139648580722783),(1621,1720444884026613847),(1623,124809335308436),(1624,1148555357825917087),(1625,193520556818509),(1630,8892402627796626940069),(1634,262474421489161483201370275844),(1639,119687567288493311217205314),(1655,11806335077677747380245),(1663,14905446628856175190060),(1664,1540287703248461831),(1669,1130507972356915350),(1672,140200551743647),(1680,10330568523584068886553),(1695,824246153117728888),(1698,1148555356684542047),(1700,1261055728110739476),(1701,1148540514217484408),(1705,1153060608197492910),(1707,111225344864159680141066285),(1709,5172633491494854327299237135769750),(1712,9297983259302731743356),(1713,1585329197751697425),(1717,111225344864159682556985361),(1718,1441214007528112145),(1720,4169401061503622692881),(1723,111225344855152483302383633),(1725,9445602261634725052588),(1726,122113314269304002955452476),(1727,1261055726500126740),(1729,1148557008569901247),(1730,1153061709319626942),(1735,132506655146191),(1757,539803518839196218551904116856),(1766,76473819441645366543835308),(1767,7637672709877039988872),(1776,1080994217999040589),(1779,14905446628856040898589),(1784,15089945617330784911409),(1791,1022421581367271574),(1802,1824013929413140486),(1804,15301804085),(1806,1860056471602651158),(1808,15237582615368918556697),(1819,3579060207449779937300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2740890 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x153c0a880310b1d 0x1f2c3278a6d00fa 0x2ffc1e386990e16 0x1c6c380818d0ace) (w 0x1984332866b12b2 0x1a6c08d87670cba 0xf641df880309e6 0x22dc435838d097a)) (q (w 0x37c00085e1003e 0x12043d686810006 0x22b44fc846916c2 0x224c0268883010e) (w 0x44461878d005a 0xc20e84e08007 0x11a424087ad01be 0x1e34026802d1126))) (q (q (w 0x44c0af80788007 0x66465804d18b2 0x33fc0648667024d 0x11439b831d0162) (w 0x191c47489f911de 0x1b1c113865b11ce 0x46c32e89590cc6 0x148c27382f28063)) (q (w 0x3ac13087d5195e 0x34fc624835513e2 0x3cc001802d071a 0x2ffa022c04d0ba6) (w 0x1143e58e370ab6 0x1c044fc85e10f5a 0x196c47386470cca 0xc441c88cb0236)))) (q (q (q (w 0x22b4079801910a2 0x4441804d010e 0x1e3445b802d1126 0x1f600888c310d6) (w 0x1b6415d8a9d1835 0x89c03e8567061a 0x21ac25e801910a2 0x230c4fc8001116e)) (q (w 0x19744ac88ad0022 0x199438086630d8e 0x46c32d88e70c8e 0xb404380f31126) (w 0x318c441878d009a 0x224c08d865b11ce 0x66079878d1106 0x32cc3a08cab08e9))) (q (q (w 0x114c5e086f51342 0x27e4248855112de 0x146427383ca80fb 0xc2c29c408f871a) (w 0x2a7413f870d0b1e 0x23c40184fd0076 0x1d9c20e8483001a 0x12f465989b1096a)) (q (w 0x230c44985e110d6 0x220c04388ad0022 0x1afc3c6804d005a 0x23e38b86f50cb6) (w 0x18c412b830b0c89 0x11441c8115006e 0x1afc04784930f96 0xe3465780db0002))))) (q (q (q (q (w 0x2f8442884370872 0x35c3ea807d1196 0x21c45680f30006 0x22dc44985e11106) (w 0x1eb400888c310d6 0xb43c6801901be 0x314c3144037809a 0x4cc5d3852d0ece)) (q (w 0x1146588839182a 0x18c41ee87cb001a 0xe6c6628493152e 0x191c22a84531082) (w 0x401b88e911ce 0x214421b85b901b6 0x1f5403e88cb17c2 0x22b4079800301ae))) (q (q (w 0x224c2f08883010e 0x44461886b116e 0x1e3400c80df0f5a 0x1f2a01bc04d005a) (w 0x114c41c8493008a 0x2f8447488e718b6 0x153c309831b0f5a 0x37c03e88cb006e)) (q (w 0x1e340168087115a 0x224c02685e11106 0x44461886b116e 0x6406b87d50b72) (w 0x1f2a022c0f30006 0x161c2a38bd71a22 0x1bd41b0836311a6 0x184c18d80450d7e)))) (q (q (q (w 0x2f8442880370a9e 0x1eb42dc807d1196 0x6406b80df0faa 0x22dc43580f30006) (w 0x4446188930bc2 0x1340168087115a 0x3200cc8830f1a 0x15146dd4037885a)) (q (w 0x35b4469826b0ece 0x44461836106c6 0x1204297802d10a2 0x31442c84045809a) (w 0x109414180611ac6 0x153c0bb808f0ece 0x36c65786131ab6 0x27e408d811f01ae))) (q (q (w 0x224c000886b071a 0x21c45680111186 0x1bd432d80191106 0x1e3401688510e2e) (w 0x11418d84810a5e 0x1afc026807b0ba6 0x314c181876680c3 0x31246ad824502ee)) (q (w 0x3e408286311072 0x11418d80610206 0x445b886b0ba6 0x220c04380111186) (w 0xb442886bf0032 0x13403d84810f1a 0x85c2808766808b 0x86c6a989b11072)))))) (q (q (q (q (q (w 0x11446586210922 0x22b400888c31126 0x1e340168883010e 0x120442886f50032) (w 0x27040b04045809a 0x1bb404786750a9e 0x32bc22d845f0ba6 0x35c2ad88cb007a)) (q (w 0x2f5c17c89f91966 0x3fc2498d7f17fe 0x120429780450f96 0x22dc435838d0282) (w 0x4446188930bc2 0x220c0268087115a 0xb442886f50cb6 0x40c19f40458f1a))) (q (q (w 0x46c0908a9d0606 0x1143d680df061a 0x4016886b10a2 0x4446188830f1a) (w 0x46a022c65b0d7e 0x1244030c03f0a52 0xd9c41c8c591196 0xb445b886b01be)) (q (w 0x220c3c68001009a 0x196c00888c31126 0x1f2a03dc0450dea 0xdec07f80950abe) (w 0x116c006897d00fa 0x107c2ad848302fa 0x12cc4d884b50ece 0x14bc5f088cb0922)))) (q (q (q (w 0x11403d87ad0902 0x7c45b886b0dea 0x4446188930bc2 0x1340168087115a) (w 0x11600c88830f1a 0x24044618be10069 0x20e462c803480f7 0x124c03c4035820a)) (q (w 0x232c62c88390936 0x1ec3d680351c3a 0x22b400888c31126 0x1e34026802d010e) (w 0xd602289011106 0xaec2b38be5032d 0x9fc13d89590e02 0x46c4ee865d0cca))) (q (q (w 0x7203cc0df061a 0x8462480eb04c2 0x174c001801913e2 0x1e43d68e1d1196) (w 0x27e402288e70c8e 0x21440268087115a 0x224c0008883006a 0x21ac3c688b7005a)) (q (w 0xe25e80111186 0xc2c29b81db0c25 0x61c1e38a9704f6 0x36c18d81bf0c66) (w 0xb441698ba7063a 0x13a00ec9f90062 0x174c00e88390006 0x21ac3238e1d1196))))) (q (q (q (q (w 0x230c4498001116e 0x13404388ad0022 0x11447388e91106 0x1e34016803510a2) (w 0x11c402d85668007 0x11b402a83c6803b 0xc3400e8ccf00ca 0x21ac06b81530f5a)) (q (w 0x760918851116e 0xb7417981f9049d 0x1f5465785c1189e 0xb72010c355071a) (w 0x104448283d905e6 0x2d8423b8481081a 0x356c0ba801d0042 0x174c4f8835518be))) (q (q (w 0x224c00f80111186 0x1340168087115a 0x14a401a80450032 0x1f2c08288390c56) (w 0x21ac00080f901fe 0x1e3444180030206 0x32ac4c986c68033 0x124400ec5510a1a)) (q (w 0x14a431880191196 0x2144001810301f2 0x21ac0228901006a 0x230c4498001116e) (w 0x220c04388ad0022 0xe3c6804d005a 0x352c1ee88cf078d 0x320c31980ff0f96)))) (q (q (q (w 0x21c456814f0002 0x22dc435804d005a 0x121c44988830f1a 0xc24384530006) (w 0x304403640199106 0x12d42a98b870e02 0xbcc6ff83ec8063 0xc420e83fb07b2)) (q (w 0x151401088d301ae 0x20e46a5835508fa 0x3cc08287cb072e 0x64323849d08a2) (w 0x214400e88cb0ba6 0x230c00f88b7071a 0x18c431989010022 0x464186250c86))) (q (q (w 0x22b4473814f10d6 0x121c026802d010e 0x1e3444988830006 0x1a4c39288fe8033) (w 0x2f8430b84eb0946 0x230c50d88ca803b 0x1f2a010c901090e 0xd9c41c801d1a42)) (q (w 0x1eb401f87010cca 0x18cc00c802117c2 0x21ac473814f1906 0x230c4498001116e) (w 0xb404388ad0022 0x121c441878d009a 0x37c03040198006 0x21ac5f0801d8f5a))))))) (q (q (q (q (q (q (w 0x4026802d116e 0x230c00c86f50cb6 0x121c3c688830022 0x18aa010c8930006) (w 0x1f2c6bf831f01b6 0x1eb418584831a96 0x9fc1588a9d06c6 0x1d9c45b886b0232)) (q (w 0xc642884871362 0x120c23a845b0019 0x7401ac5e10282 0xc440183d9081e) (w 0x7c45b886b0042 0x1afc026802d0002 0x1d9c65984b30cb6 0x12d420f841d1362))) (q (q (w 0x220c3c680190dea 0x444618003090e 0x3c43ea40019126 0x3c00480350272) (w 0x262348bbb081e 0x1cd42d68621122d 0x2e413580f30abe 0x5dc579807d0132)) (q (w 0xfc3d6852f006a 0x241ec88030076 0x446584a70956 0x11a43b3841d083e) (w 0x12cc65989b1096a 0x6432d86f50e2e 0x21c4568003090e 0x224c02685e11106)))) (q (q (q (w 0x1e3445b801f005a 0x441c688c310d6 0xe2eb82a08003 0x2b5a004c46d09b1) (w 0x2ae42f8400f8e0a 0x1c4407d40198bde 0x184c2528b46803b 0x84407d401f93a6)) (q (w 0xc60d080fa8043 0x228201ac61b0531 0xee46485cb009a 0x1b62022c00115e9) (w 0x25d407d404d824a 0x15608486aa809f 0x355a02dc0050f41 0x1234309866d0a9e))) (q (q (w 0x1bf438d84b3090e 0x1cac394841f0842 0x20aa030c5d10462 0x146c07d4065800a) (w 0x4e009805c80db 0x40202ec4fd048d 0x10942a9407989fa 0x1f614880fa80f7)) (q (w 0x3ea043c29301f5 0xa1c07d408f8336 0x24e14f80fa8123 0x3ea04cc51901f5) (w 0x144c07d409b8a22 0x27e17480fa813b 0x3ea050c2eb01f5 0xa2407d40a58516))))) (q (q (q (q (w 0x1de03b80fa8153 0x3ea038c07101f5 0xb9c07d40ab833e 0x2c60e480fa815b) (w 0x3ea059c1cb01f5 0x73c07d40b583a2 0x1d603a80fa816f 0x3ea061c1cd01f5)) (q (w 0x81c07d40c98412 0x34610780fa819b 0xbc2069c1e50359 0x79415340d583ca) (w 0x37e0f2851c81b7 0xa92070ccb31989 0xdc2072c3570ae6 0x12405e40eb8142))) (q (q (w 0x3b416540498182 0xc6c2df85ce817b 0x25bc07982e105be 0x3c648088e7016e) (w 0x3ee1d180b509dd 0x17c2080c0110665 0xb2c16185bb088e 0x23c35d41098142)) (q (w 0x37c41e34113815a 0x45e11487fe822b 0x2fc04280950019 0x107c24b40498092) (w 0x2561418d6a810b 0xf208ec3530af5 0x19945eb8bff07be 0x1bf439188e70e5a)))) (q (q (q (w 0xc8c168403d8e56 0x4860828d0102ae 0x5dc04180870181 0x107c24784b48107) (w 0x21e0eb85670216 0xd5c04b80a904d1 0x55a04bc5730166 0x356a059c697151e)) (q (w 0x142c4cc4123890e 0xca403041258972 0x1b241b1831b05ee 0xb22030c5d10e5a) (w 0x2cb2074c0e914c6 0xd8c07a8061028e 0x1862e8872d0d92 0x94c12681c10d69))) (q (q (w 0xc4433e83070046 0xd8c4b182430c72 0x1a4433286c904fe 0x1c6c39586fd0e5a) (w 0x8e28385d10e52 0x108454b86cb0d29 0x273c04a40f5883e 0x470c40959ada)) (q (w 0x49e20b840a8003 0x1b421a8c771af5 0x284204fc09f0126 0x1e603c826f036a) (w 0x8606485db0041 0x3262488399001d 0x394336822514f9 0xd92094c487091e)))))) (q (q (q (q (q (w 0x276c4db412b8c7e 0x1f411141319406 0x15142a38088826b 0x50e24081328113) (w 0x51630a8d8515a5 0x5160a28b450699 0x3e4294862b0469 0x12ca0a3c5670206)) (q (w 0x1c41bd414985ca 0x8a46ab407580ea 0x53629388ae8297 0x4d202dc05b0f5d) (w 0x3dc44340918122 0x4d6002889481ef 0x214a032c0651075 0x15c41c3414f83d2))) (q (q (w 0x10cc01b41519812 0x54e35c887c806f 0x50c01b80a91431 0x2a603b813d02ee) (w 0x122080c1010ac1 0x12656e837b00de 0x320a1c037151a 0x30820aac151027a)) (q (w 0x172400041578132 0x12601b80488003 0x27141878305038d 0x23dc00a416b8256) (w 0x160c4624015864e 0x53408080110ba2 0x124448580650196 0x5b600088850f1e)))) (q (q (q (w 0xaac49281651ac1 0x16dc1ce41658002 0x2644bc8c5b0292 0x239c37e81210c8e) (w 0x1cac36486b30cca 0x27e42e8872d0e46 0x233445d886f09f6 0x4431188c502da)) (q (w 0x1e3c442810506ba 0x532090c0010062 0x401881211322 0xff407a81168243) (w 0x21c0c583230632 0x15fc00d89d70c8e 0x1bf438d82cb06c6 0x1acc332869111ce))) (q (q (w 0x1cac39480d70d92 0x1744596872d0e46 0x1d7c283827f01aa 0x21bc16681050242) (w 0x22143c7835d1176 0x21e0008011118a 0x7c46b081b30de1 0x43e6818b0352)) (q (w 0x16c0338146822f 0x35c0768b2d0812 0x2b413f81170592 0x1a4437e87cd02ca) (w 0x1744396872b007a 0x32c155814d0202 0x44462808700ca 0x1e3c442816d119a))))) (q (q (q (q (w 0x225400088bb10de 0x42201ec0010346 0x143bf405b8c36 0x543d54087807a) (w 0x21f41ae862103fa 0x142e887231202 0x379c6be40158002 0x17dc11e80148203)) (q (w 0x136c5e7858c802b 0x344403b801f0a9e 0x2e946bb87bd0eb2 0x1acc0a98015110e) (w 0x1c6c39187030e5a 0x220427d85d10e52 0x2843684015800a 0x16dc43b801503d2))) (q (q (w 0x25e429685470a8a 0xe3404c8157183a 0x21c01884bd0022 0x56000803d000a) (w 0x400a801d00c9 0x112c2ef83b0802b 0x9c200ec2cd104e 0x1d7c2d684210296)) (q (w 0x9fc0208c430a4a 0x1c8c480872d0d92 0x15442e887290e36 0x7a413f899a803f) (w 0x222018c0051102 0x305402485c101d2 0x1f9c1b587d502ba 0x7f4297817917a2)))) (q (q (q (w 0xe3424083f101da 0x5645cc40418002 0x12608f81f7151e 0x345e882c10809) (w 0x12402f8dcf0d26 0x38c046875902f6 0x1c640c581a91212 0x12e44c8850b024a)) (q (w 0x159c3ed801d029a 0x1ef401880410f42 0x1b2442b81530bca 0x240439686910cca) (w 0x174439586fd0e46 0x5400888810a0e 0xe3401e80050efe 0x192c647401d8002))) (q (q (w 0xa450d8053090e 0xdec3ac811b01e6 0x6a406b80e701c6 0x1b6c36a82fd0316) (w 0x32c0a6801f03d2 0x1cb43488665097a 0x141c2e887231202 0x1dfc00a80111102)) (q (w 0x42fb803d000a 0x7c00e8064803f 0xc8c3ed80b2803b 0xd8c3d082f7061e) (w 0x9fc1f8875f13ae 0x1b2442b81e901aa 0x141c2e8872d0cca 0x416680050efe)))))))) (q (q (q (q (q (q (q (w 0x360c6c28692803f 0x54c00f8617121e 0x221c00a80111102 0xa601e8005003a) (w 0x6a4261805906f5 0x3b42978c150592 0x41c682ab0902 0x18402e82148063)) (q (w 0xc43d081a50fb6 0xbdc18d8943083a 0x215c13f875f06c6 0x1c0c39686650d92) (w 0x1c6c39586fd0e46 0x174c28385d10e52 0x472018c005110e 0x7a42fc82fd0c2e))) (q (q (w 0x32c155814d0062 0x74443802900ca 0x1dfc00a80111102 0x40a9803d000a) (w 0x4601e800510ee 0xb200ac00100b5 0x11c401740118022 0x4146a484e10cc6)) (q (w 0x79c00486d8803b 0x26248886b116e 0x462e280010021 0xa600080a10179) (w 0x4600080110059 0xb65ff80550de9 0x1f62001c0010005 0x1a2c262402f8916)))) (q (q (q (w 0x1cc1bd40319ac6 0x4161403d80de 0x12600082c68083 0xb22029c0010bf1) (w 0x416540558002 0x17600080ec80b7 0x3ba030c00101cd 0x415540738002)) (q (w 0x22600082ac810f 0x16c2046c0010d75 0x436a40998002 0x2f600086da8167) (w 0x1a065c0010631 0x406240078002 0x38e00086e0818b 0x7f2073c0010d6d))) (q (q (w 0x438740ed8002 0x42600085e881df 0x15a08bc0010e5d 0x42d440578002) (w 0x48600082d6823b 0x86201ac0010069 0x41c741258002 0x536000819c8297)) (q (w 0xfc20a9c0010bd9 0x405041578002 0x2ae00080aa8143 0x23a056c0010159) (w 0x4075408f8002 0x44e000811281d7 0x8a074c00101d1 0x2cbc2cd40018002))))) (q (q (q (q (w 0x171457a402380d2 0x2b3a0aec01102b3 0x39c1bd41658022 0x1cc1bd416d822e) (w 0x2ac024406180c2 0x29c08f404980e6 0x1afc32d84b506c6 0x29e1938b59133a)) (q (w 0x17c42f9861b0a95 0x284027411f8022 0x1f404780cc809f 0x186c075407d8142) (w 0x23c48440cd8126 0x16a00ac015019a 0x2ae1bd805b8156 0x2c603880b1009d))) (q (q (w 0xd14484808f0041 0xdec039805a8043 0x1ce08b80aa80b7 0x13a02dc11700b5) (w 0x82027c071016a 0x28404980cd00da 0x22405882228043 0xa40718073011e)) (q (w 0x1a32014c0a100ba 0x9742a78abf08d2 0x10d41ad80d10b66 0x17dc04f806d00ee) (w 0x5430d80930142 0x2282039c0cd0636 0x1e32044c011068e 0x594049c78f000a)))) (q (q (q (w 0x59404485cb0157 0x2c6485814e8113 0x32cc05784030d41 0x267431b84b5050a) (w 0xa3405382290496 0x21445c98205064e 0xb344138491116e 0x171405840a7820a)) (q (w 0x29e0b28089014e 0x2be002801110e9 0x17cc03885a501a1 0x38e0368bf900b6) (w 0x3ae05680c300b5 0x38e11185d701c5 0x18421c83b70899 0x294068807100ea))) (q (q (w 0x2b44234806d01c6 0x2b407582df01e6 0x232441c8113010e 0x59405380af1186) (w 0x1b457a85c500db 0x1a0c3d6406d8022 0x6bc19386bf0cb6 0x21444648b5902ae)) (q (w 0xb34058810501aa 0x52426486d880eb 0x4404540a59966 0xa6c533873a8117) (w 0x1f9c65e83b70a9e 0x11ec60a800d16d2 0x12042fb85430312 0x1bb41978766814f)))))) (q (q (q (q (q (w 0xe5c209845100fe 0x15042d283bf001a 0x1f9c5e88c1516d2 0x29c06980330056) (w 0x120407680050922 0x24440f9407f8022 0x342c0348a030366 0x4cc0658c150ece)) (q (w 0x34fc10b82250a86 0x12040a088b701a6 0x4404380550316 0xe5c06288de814f) (w 0x1d9c1df80690a42 0xac5e8817716d2 0x29c00b803301d2 0xcb419583210f96))) (q (q (w 0x1344435807f0636 0x9400288a109f2 0x62c24081410922 0x96008808700aa) (w 0x16841da87e71829 0x960768481004a 0xedc086829b0ecd 0x17543f38aab001a)) (q (w 0x17dc2a181890be6 0x1443588b70922 0xe5c1f1800880ff 0x2f445b4849f077e) (w 0x1fc06980330056 0x228427c84d10922 0x1f9a004c011000a 0x16842f8407f876a)))) (q (q (q (w 0x87a03fc07f0be6 0x124413a830f0a66 0x2603f8008814f 0x26a434683050ab9) (w 0x79c004846900ff 0x21ac45b80a70922 0xc8434b4009800a 0x29c00480af8656)) (q (w 0x943d681e700aa 0x1445b886b0922 0x9b439d4009810e 0x11b41828a2b0d2e) (w 0x1fc24884710a66 0x29c05780a70922 0x2402e87ad03ce 0x1445b886b0922))) (q (q (w 0x15046c780128013 0x52c60a8caf17a2 0x143c0698dcd0066 0x4404380550902) (w 0x363c507800c8027 0x11ec60a85b70b72 0x4e24080130a86 0x197c37e8a950149)) (q (w 0x1b0c363842f1202 0x2d3c34b85250d7e 0x2bc05384910e4e 0x21ac24881e7014e) (w 0x4c4564025916e 0x943d6805d0012 0x1441c8165000a 0x214a004c1650116))))) (q (q (q (q (w 0x17aa009c851000a 0x1d4009808b0012 0x57403681650156 0xd4039817e8013) (w 0x2840b284910042 0xce22e88c88043 0x5fc027809f0041 0x186c01a801500b6)) (q (w 0x5605080290066 0x22ba010c61b01d9 0x382014c8c909ee 0x1c9c340837301ba) (w 0x387450e86f5020a 0x1eb445684f90372 0x1401088b71142 0x24c08284910052))) (q (q (w 0x2c343b340218022 0x1f6404580050f96 0x84287896f0cb6 0x24c24881050efa) (w 0xa603288388043 0x23240a684470165 0x5401080290c1e 0x260b28009019e)) (q (w 0x2200ac5f51185 0x812004c01102b2 0x5942488b930cf2 0x4c05583270012) (w 0x1824451402182ca 0x40201ac0111142 0x1a642348abf048a 0x1afc37a86590966)))) (q (q (q (w 0x24641d880c90842 0x2fa027c1130922 0x2afc12c826318d6 0x6043b38469083a) (w 0xd2c4d884b3096a 0x22b407882db0dea 0x21ac45b87ad009e 0x1407680eb0226)) (q (w 0x188424880ad0116 0x21c2fb80090b02 0x840148013006a 0x943d6402182ca) (w 0x24c045800501da 0x160431080130042 0x5740b285f70012 0x1cfc3738c628043))) (q (q (w 0x9608284911436 0xf242eb8469023d 0x153c54d80910852 0x1c407d80d100fa) (w 0x2d405085f7013a 0x16c2c08025115a 0x2692012c0050142 0x18f406b87cb01fe)) (q (w 0x9401480eb0166 0x24c019800500b6 0x84050800902ca 0x275c00d8136804b) (w 0x1c9c710865b0dea 0xb3441381050922 0x27d42508142809f 0x1eb402e84810006))))))) (q (q (q (q (q (q (w 0x1f2c0bd88b7009e 0x12c400287670efa 0x240458491020a 0x5940108093004a) (w 0x1bc22483be8007 0x26c425a8767083a 0xec406f83970dea 0x160424884d1001e)) (q (w 0xda4369400f8022 0x1bd4234852b020e 0x1444b78ad10f96 0x29341a080f30096) (w 0x14c04384910ade 0x3c456404b817a 0x34c10b82370096 0x2f405980e702da))) (q (q (w 0x21c0298033000a 0x59401a80030052 0x4401280210012 0x224a001c01102b2) (w 0x172c0018165026a 0xe00880031112 0x160c789110349 0x802004c5c70069)) (q (w 0x145c43c400f8022 0x171c010c0111142 0x2b343498b38804b 0x33ba019c615168a) (w 0x113c43f8a7b0d7e 0x1eb44498035864a 0x185401980ed0f96 0x1a025c0031196)))) (q (q (q (w 0x29ec32d80c70036 0x414249803510fe 0x2c241128de0800f 0x6c32381bd0196) (w 0x239c381857f0236 0x1c7c38b86b30cca 0x10945e48d770256 0x30543b3852d0506)) (q (w 0x22dc3d6805d0152 0x4144fc88cb0ba6 0x13d413380070f96 0x2324010804b002a) (w 0x209c055883902ca 0xd60018011004a 0x42c56a84210039 0x364090404f80d6))) (q (q (w 0x46c00d805b8ace 0x1b0c363865f0dfa 0x99c01a8681009e 0x41445b882713f2) (w 0x2324025801509ea 0x59405580251072 0x5601288930042 0x6e00881770211)) (q (w 0x5601085cb0029 0x1841bd809913fd 0xd34047808c8043 0x84061803585b6) (w 0x8605680870092 0x12ec00a80251196 0x56008800309a2 0x12600880031561))))) (q (q (q (q (w 0xdc04b808301dd 0xe4097404b80ee 0x13e1928493000e 0x1ae3e5803316c5) (w 0x209c04d8565009e 0x232c00a88ad1142 0x59404480251072 0x3f2027c0110006)) (q (w 0x1c43f865b0072 0x111437a40078926 0xe240948caf1362 0x5440aa810f07ba) (w 0x2fb40b1831b0646 0xd7446486230566 0x230c08288cb116e 0xc02e80070f96))) (q (q (w 0x88c2a481548073 0x5a4096816701ca 0x305424087e302b6 0x1d9c01c85d3001e) (w 0xd7409e805d0096 0x1c3e5804f1196 0x209c41c81650112 0x5401288ad013a)) (q (w 0x1a1a007c0030022 0x9a01cc10518ba 0x1c0436486b30cca 0xd7c2034027820a) (w 0x42c18789dd0097 0xfc20f869d022a 0xc8c18e8027096a 0x11c408286810072)))) (q (q (q (w 0x42c025801c8073 0x11c401c84af091e 0x317200ec1050d02 0x12cc37a80270646) (w 0x282413980268073 0x2e3c085403f896e 0x414340803f0842 0x3d201fc039091e)) (q (w 0xd7c4ee88e701ba 0x42c08a8de70d7e 0x9c2b384b70d32 0x123c01f8323063a) (w 0xec2f0801d0072 0x22dc00787ad0d02 0x13c4618105002a 0x209c41c81650112))) (q (q (w 0x3e0128893004a 0xc25d80211161 0x23c02040218022 0x2dc16d8049069a) (w 0x2b404380150042 0x2dc01a4021801e 0x2b401088cb115a 0xc00a800f010e)) (q (w 0x560018426801f 0x44007851701ed 0x111c48740218006 0x33201ac8c902a6) (w 0x2144461803b1706 0x8600a800f0042 0x172c008803510a1 0x2842c088a1002a)))))) (q (q (q (q (q (w 0x94008800f10a2 0x9f42cf400f8042 0x1c0354021801e 0x540b288a1104e) (w 0xb2003c0110112 0x11a445687cb0372 0x232448784230066 0x54022800f10a2)) (q (w 0x230c41c8165000e 0x1e0128893004a 0x2bd446181451191 0x1c0128011002a) (w 0xd7400f88dc800f 0x1744394871b146a 0x7e00780110a0e 0x20b403280011055))) (q (q (w 0x1ca438d8a35003e 0x3c41385070ba2 0x163c4e7810a8003 0x9c154854f0ace) (w 0xc6c191831d0c26 0x1a04450827f007e 0xe42478487020a 0x3c0088acf116e)) (q (w 0x174c0ab87ad003a 0xd7445b80d51192 0x440078acf104e 0x1c0008af4803b) (w 0x54000801d0022 0x3a000c089000e 0xa200ec011155e 0x224c003801d0002)))) (q (q (q (w 0x32cc0264001804a 0x1bf42648161010a 0x1b1c06c86710cbe 0xd8c4ef86bf0d86) (w 0x3c07f849304fe 0x2de402388e0803f 0x9e00780ff000a 0x23e46f3841f1c29)) (q (w 0xb606b89dd1c6e 0x7404a8d451ae1 0x1ec07981228067 0xd610a82f70262) (w 0xc6c17180590221 0x1c1c26f83630366 0x1bb437483970d92 0xf42298037077e))) (q (q (w 0x4744ff8437087a 0x160426884bb01be 0x21c2e9827f003a 0x52201cc011001e) (w 0x5845ff808508be 0x1afc36386710dfa 0x1c13f8363003e 0x7e00780ff0926)) (q (w 0x87412f80db0175 0xf34219813f05c6 0x2c50f802b0792 0x8fc0ad80d30a96) (w 0x120460a80550fc6 0x44007808700ba 0x28c02882e28017 0xecc11c86bd04be))))) (q (q (q (q (w 0x2f440a583b50752 0x36043800d0272 0x1540f5823f0445 0x10e42b9813b0602) (w 0xf342548a0f054a 0x6040438693001a 0x36a006c5d30016 0x287c04082e303aa)) (q (w 0x105c09382390172 0xf242b8842d054a 0xae0078181010e 0x18c015802d0019) (w 0x2c3d6802700be 0x22b400f831b0652 0x3fc25887670072 0xd7400e815f0926))) (q (q (w 0x22dc44985d304fe 0x22c000886b1142 0x54012858102ca 0x4400780070112) (w 0x51c02d89de8017 0x6c0ca81190f5a 0x1d9c4c5865f0dfa 0xd8c01986c30d8e)) (q (w 0x174c003827f003a 0x3c43588a1116e 0x14b45c4400d8022 0x6c60a80550ece) (w 0x3c2e9801d00ba 0x1403c80348037 0x1d9c0c28069084a 0x224c1ae801d0b02)))) (q (q (q (w 0x1eb43e588a1116e 0x44001800f09a2 0x2eec5be83a6800b 0xf401b8059077e) (w 0x27fc21b843d000a 0x134425d80df023a 0xd5416685d30b02 0x21c44987cb0036)) (q (w 0x482002c011001e 0x11c434780dd0dfa 0x6cc01881f50046 0x3cc07c8103189e) (w 0x21c003827f003a 0x5aa00fc00f00d2 0x123c12682f70552 0x12c401081310912))) (q (q (w 0x9fc00e8425003e 0x51a00fc00f000e 0x34c34780170dfa 0x7ac0c5823f03e2) (w 0x3cc62781b300aa 0x9fc1ae801d0b02 0x5e008800f010e 0x741eb818b00a9)) (q (w 0x163a010c00f04fe 0x94c12681f1131a 0x7ac10a818b0a5a 0x160417b830f00aa) (w 0x3c13f835d003a 0x159c090401d8006 0x277436380d90dfa 0x18c033801d153a))))))))) (q (q (q (w 0x195c34980170042 0x10c030801f0ece 0x6c3d68005115a 0x2c3e58355001a) (w 0x224c45b88a110d6 0x22c00082cd010e 0x540b2802504fe 0x440078089000e)) (q (w 0x1102000c01102b2 0x2ec06084170832 0xbc3b38037007a 0x8fc11d8469024a) (w 0x174c56980190fc6 0x23243568af7121e 0x244658893123e 0x16040b280130052))) (q (w 0x440448001000e 0x5b2002c003001e 0x4c029842700ae 0x4002808702ca) (w 0x881590006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h16 h28 h36 h44 h58 h59 h64 h81 h94 h100 h106 h108 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2264 100) 106) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2740890 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4030,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1030,(R u37 Z1960 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z285,(R Z4129 u107 107),Z285,Z285⟩,Z1201,(R u106 Z2374 106),Z3500⟩,⟨Z520,(R Z1496 u94 94),Z2658,Z3764⟩,⟨(R (R Z826 u76 76) u112 112),(R u101 (R u65 Z1698 65) 101),Z2859,(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4048,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1073 85),Z2025,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R Z347 u69 69),(R Z4145 u124 124),(R Z347 u69 69),(R Z347 u69 69)⟩,Z1227,Z2401,Z3551⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1557,(R u37 (R u21 Z2710 21) 37),Z3854⟩,⟨Z924,(R u100 Z1798 100),Z2896,(R Z3951 u107 107)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4066,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1112 85),(R u106 Z2150 106),Z3341⟩,⟨⟨Z405,Z4161,Z405,Z405⟩,Z1328,Z2574,Z3615⟩,⟨Z671,Z1585,Z2793,Z3885⟩,⟨Z957,(R u37 Z1873 37),(R u121 Z2944 121),Z3973⟩⟩,⟨⟨⟨Z146,Z4088,Z146,Z146⟩,(R u85 Z1168 85),(R u101 Z2304 101),Z3436⟩,⟨Z473,(R Z1392 u123 123),(R Z2619 u59 59),Z3689⟩,⟨(R Z747 u16 16),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2830,Z3912⟩,⟨(R Z986 u81 81),(R u37 Z1908 37),Z3158,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1037,(R u37 Z1972 37),Z3252⟩,⟨⟨(R Z296 u69 69),(R Z4133 u112 112),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1214,Z2383,Z3508⟩,⟨Z531,Z1506,Z2674,Z3792⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 (R u100 Z1749 100) 106),Z2875,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4052,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1078 21),(R Z2034 u36 36),Z3319⟩,⟨⟨(R Z377 u16 16),Z4149,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1232,(R (R Z2430 u107 107) u112 112),Z3570⟩,⟨(R Z644 u5 5),Z1561,(R u101 (R u85 Z2745 85) 101),Z3862⟩,⟨Z929,(R u108 (R u100 Z1846 100) 108),Z2903,Z3955⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4072,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1131 21),(R u108 (R u106 Z2158 106) 108),Z3359⟩,⟨⟨(R (R Z429 u25 25) u41 41),(R Z4165 u124 124),(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,(R (R Z1339 u94 94) u122 122),(R Z2589 u122 122),Z3619⟩,⟨Z691,Z1589,Z2799,Z3897⟩,⟨Z968,(R u101 Z1889 101),(R u58 (R u57 Z2950 57) 58),Z3977⟩⟩,⟨⟨⟨Z158,Z4096,Z158,Z158⟩,Z1180,Z2329,Z3449⟩,⟨Z502,Z1425,(R Z2641 u123 123),Z3721⟩,⟨Z754,Z1642,Z2839,Z3916⟩,⟨Z996,(R u101 Z1933 101),Z3192,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4040 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1041,(R u101 Z1996 101),(R Z3262 u123 123)⟩,⟨⟨(R Z326 u5 5),(R Z4137 u112 112),(R Z326 u5 5),(R Z326 u5 5)⟩,Z1219,Z2388,Z3515⟩,⟨(R (R Z560 u76 76) u107 107),Z1515,Z2680,Z3823⟩,⟨Z897,(R u100 Z1754 100),(R Z2883 u64 64),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4058,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1084 21),(R u100 Z2049 100),Z3325⟩,⟨⟨Z387,Z4153,Z387,Z387⟩,(R u121 Z1274 121),(R (R Z2456 u44 44) u64 64),Z3578⟩,⟨Z650,Z1569,Z2765,Z3868⟩,⟨(R Z934 u81 81),(R u100 Z1854 100),Z2909,Z3960⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4076 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1143 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3388⟩,⟨(R u65 Z443 65),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2594,Z3649⟩,⟨(R Z697 u16 16),Z1596,Z2811,Z3902⟩,⟨Z972,(R u101 Z1894 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z3981⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4100,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1190,Z2344,Z3460⟩,⟨(R Z506 u76 76),(R (R Z1445 u76 76) u124 124),(R Z2646 u123 123),Z3746⟩,⟨Z774,(R Z1654 u94 94),Z2849,(R Z3920 u76 76)⟩,⟨(R Z1011 u28 28),(R u101 Z1937 101),(R (R Z3207 u94 94) u122 122),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4044,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1062 85),(R u101 Z2000 101),Z3299⟩,⟨⟨Z335,Z4141,Z335,Z335⟩,Z1223,Z2392,Z3522⟩,⟨Z567,Z1525,(R u100 Z2689 100),Z3828⟩,⟨Z908,Z1782,Z2888,Z3945⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4062 u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1105 85),(R u121 (R u106 Z2100 106) 121),Z3335⟩,⟨⟨Z401,(R Z4157 u124 124),Z401,Z401⟩,Z1305,(R u121 Z2516 121),Z3610⟩,⟨Z660,Z1580,Z2778,Z3879⟩,⟨Z945,(R u108 (R u100 Z1861 100) 108),(R u121 Z2940 121),Z3966⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4084 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1157 85),(R (R Z2196 u41 41) u59 59),Z3417⟩,⟨Z460,Z1375,Z2613,Z3665⟩,⟨(R Z721 u94 94),Z1603,Z2815,(R Z3908 u107 107)⟩,⟨Z982,(R u101 Z1901 101),(R u121 Z3143 121),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4125 u107 107),(R Z188 u76 76),(R Z188 u76 76)⟩,Z1196,(R u106 Z2362 106),Z3491⟩,⟨Z516,(R u21 Z1455 21),Z2651,Z3760⟩,⟨Z806,Z1659,Z2854,(R Z3925 u76 76)⟩,⟨Z1017,(R u101 Z1941 101),Z3231,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4031 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1032,(R u37 Z1961 37),Z3245⟩,⟨⟨Z287,(R (R Z4130 u107 107) u124 124),Z287,Z287⟩,Z1202,Z2375,Z3501⟩,⟨Z521,Z1501,Z2660,Z3784⟩,⟨(R (R Z828 u76 76) u112 112),(R u101 (R u65 Z1703 65) 101),Z2862,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4049,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2026,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R Z352 u69 69),Z4146,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1228,Z2424,Z3563⟩,⟨Z618,Z1558,(R u37 (R u21 Z2716 21) 37),Z3858⟩,⟨Z925,(R u100 Z1801 100),Z2899,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4069 u107 107),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1128 u94 94),(R u106 Z2152 106),Z3351⟩,⟨⟨Z406,(R Z4162 u124 124),Z406,Z406⟩,(R (R Z1336 u94 94) u122 122),Z2580,Z3616⟩,⟨Z688,Z1586,Z2794,Z3886⟩,⟨Z959,(R u37 Z1875 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3974⟩⟩,⟨⟨⟨Z149,Z4089,Z149,Z149⟩,(R u85 Z1169 85),(R u101 Z2310 101),Z3437⟩,⟨(R Z484 u42 42),(R Z1393 u123 123),(R (R Z2620 u49 49) u59 59),Z3690⟩,⟨(R Z749 u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2832,Z3913⟩,⟨(R Z988 u81 81),(R u37 Z1913 37),(R (R Z3182 u61 61) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4035,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,(R u101 Z1986 101),(R Z3258 u123 123)⟩,⟨⟨(R Z297 u69 69),(R Z4134 u112 112),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1215,Z2385,Z3510⟩,⟨Z532,Z1511,(R u100 Z2676 100),Z3816⟩,⟨Z883,(R u100 Z1750 100),Z2878,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4055 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u100 Z2043 100),Z3321⟩,⟨⟨(R Z378 u16 16),Z4150,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u121 Z1265 121),(R (R Z2431 u107 107) u112 112),Z3572⟩,⟨Z645,Z1562,(R u101 (R u85 Z2746 85) 101),Z3863⟩,⟨(R Z930 u81 81),(R u100 Z1848 100),Z2906,Z3957⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4073,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),(R u106 Z2161 106),Z3372⟩,⟨⟨(R u65 Z434 65),(R Z4166 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1340 u94 94) u122 122),(R Z2591 u122 122),Z3620⟩,⟨(R Z692 u16 16),Z1591,Z2802,Z3898⟩,⟨Z969,(R u101 Z1890 101),(R u58 (R u57 Z2951 57) 58),(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4097 u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1182,Z2332,Z3452⟩,⟨(R u106 Z503 106),Z1431,(R Z2642 u123 123),Z3722⟩,⟨Z757,Z1650,Z2840,Z3917⟩,⟨Z999,(R u101 Z1934 101),Z3198,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4041 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1044 21),(R u101 Z1997 101),(R Z3263 u123 123)⟩,⟨⟨Z331,(R (R Z4138 u112 112) u124 124),Z331,Z331⟩,Z1220,Z2389,Z3517⟩,⟨(R (R Z561 u76 76) u107 107),Z1516,(R u100 Z2683 100),Z3824⟩,⟨Z898,(R u106 Z1755 106),(R Z2884 u64 64),Z3940⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4059,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R u100 Z2050 100),Z3327⟩,⟨⟨Z391,Z4154,Z391,Z391⟩,(R u121 Z1277 121),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3579⟩,⟨Z654,Z1571,Z2766,Z3873⟩,⟨Z936,(R u108 (R u100 Z1855 100) 108),Z2910,Z3963⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4077,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1144 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3395⟩,⟨(R u65 Z447 65),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2600,Z3651⟩,⟨Z698,Z1597,Z2812,Z3903⟩,⟨Z979,(R u101 Z1895 101),(R u121 Z3132 121),Z3983⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4101,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1191,Z2345,Z3465⟩,⟨Z512,(R (R Z1446 u76 76) u124 124),Z2647,Z3756⟩,⟨Z775,(R Z1655 u94 94),Z2850,(R Z3922 u76 76)⟩,⟨(R Z1013 u28 28),(R u101 Z1938 101),(R (R Z3209 u94 94) u122 122),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4045,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),Z2009,Z3305⟩,⟨⟨Z336,Z4142,Z336,Z336⟩,Z1224,Z2394,Z3524⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1553,(R u100 Z2692 100),Z3829⟩,⟨Z920,Z1785,Z2889,Z3946⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4063,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),(R u108 (R u106 Z2144 106) 108),Z3337⟩,⟨⟨Z402,Z4158,Z402,Z402⟩,(R (R Z1309 u25 25) u28 28),(R Z2537 u81 81),Z3612⟩,⟨(R Z666 u69 69),Z1582,Z2790,Z3880⟩,⟨Z946,(R u108 (R u100 Z1862 100) 108),(R u121 Z2941 121),Z3967⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4085 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1159 85),Z2276,Z3432⟩,⟨Z462,(R Z1389 u123 123),(R (R Z2615 u49 49) u59 59),Z3666⟩,⟨(R Z722 u94 94),Z1605,Z2823,(R Z3909 u112 112)⟩,⟨(R Z983 u81 81),(R u101 (R Z1904 u69 69) 101),(R u121 Z3144 121),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z4126 u107 107),Z247,Z247⟩,Z1197,Z2365,Z3495⟩,⟨Z517,(R u21 Z1461 21),Z2652,Z3761⟩,⟨Z811,(R u37 (R u1 Z1666 1) 37),Z2855,(R Z3926 u76 76)⟩,⟨Z1022,Z1957,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4032,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1033,(R u37 Z1969 37),Z3246⟩,⟨⟨Z288,(R Z4131 u107 107),Z288,Z288⟩,Z1205,(R Z2379 u112 112),Z3505⟩,⟨Z522,Z1503,Z2662,Z3787⟩,⟨(R (R Z829 u76 76) u112 112),(R u101 (R u65 Z1704 65) 101),Z2865,(R Z3933 u76 76)⟩⟩,⟨⟨⟨Z61,Z4050,Z61,Z61⟩,Z1076,Z2031,Z3317⟩,⟨⟨Z353,Z4147,Z353,Z353⟩,Z1229,Z2428,Z3564⟩,⟨Z622,Z1559,(R u101 (R u85 Z2736 85) 101),Z3860⟩,⟨Z926,Z1810,Z2900,Z3953⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4070 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,(R u108 (R u106 Z2154 106) 108),Z3352⟩,⟨⟨(R u1 Z408 1),Z4163,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1337 u94 94) u122 122),Z2586,Z3617⟩,⟨Z689,Z1587,Z2796,(R Z3895 u76 76)⟩,⟨Z962,(R u37 Z1879 37),(R u58 (R u57 Z2947 57) 58),Z3975⟩⟩,⟨⟨⟨Z152,Z4092,Z152,Z152⟩,(R u85 Z1170 85),(R u101 Z2311 101),Z3439⟩,⟨(R u106 Z492 106),Z1421,Z2627,Z3716⟩,⟨Z751,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2837,Z3914⟩,⟨Z989,(R u37 Z1914 37),Z3186,(R Z4011 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4036,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1039,(R u101 Z1987 101),(R Z3259 u123 123)⟩,⟨⟨(R Z298 u69 69),(R Z4135 u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1216,Z2386,Z3512⟩,⟨Z550,Z1512,Z2677,Z3817⟩,⟨Z894,(R u106 (R u100 Z1752 100) 106),(R Z2880 u64 64),(R (R Z3937 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4056 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R u100 Z2044 100),Z3322⟩,⟨⟨(R Z379 u16 16),(R Z4151 u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u121 Z1268 121),(R (R Z2433 u107 107) u112 112),Z3575⟩,⟨Z647,Z1563,Z2753,Z3864⟩,⟨(R Z932 u81 81),(R u108 (R u100 Z1852 100) 108),Z2907,(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),(R (R u106 Z2168 106) u122 122),Z3375⟩,⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1341,(R Z2592 u122 122),Z3633⟩,⟨(R Z694 u16 16),Z1592,Z2803,Z3900⟩,⟨Z970,(R u101 Z1891 101),(R u58 (R u57 Z2953 57) 58),Z3979⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4098 u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1187,Z2333,Z3456⟩,⟨(R u106 Z504 106),(R (R Z1443 u76 76) u124 124),(R Z2644 u123 123),Z3724⟩,⟨Z771,Z1651,Z2841,(R Z3918 u76 76)⟩,⟨Z1008,(R u101 Z1935 101),(R Z3205 u122 122),Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4042,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),Z3292⟩,⟨⟨Z333,(R Z4139 u112 112),Z333,Z333⟩,Z1221,Z2390,Z3519⟩,⟨(R (R Z562 u76 76) u107 107),Z1517,(R u100 Z2685 100),Z3825⟩,⟨Z899,(R u106 Z1758 106),(R Z2885 u64 64),Z3943⟩⟩,⟨⟨⟨Z87,Z4060,Z87,Z87⟩,(R u21 Z1086 21),(R u100 Z2056 100),Z3328⟩,⟨⟨Z396,Z4155,Z396,Z396⟩,(R Z1282 u81 81),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3602⟩,⟨Z656,Z1572,Z2767,Z3874⟩,⟨Z943,(R u108 (R u100 Z1858 100) 108),Z2911,Z3964⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4078,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1145 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3399⟩,⟨Z455,(R (R Z1366 u28 28) u59 59),Z2601,Z3661⟩,⟨(R Z718 u94 94),Z1598,Z2813,Z3904⟩,⟨Z980,(R u101 Z1896 101),(R u121 Z3137 121),Z3985⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4102,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1193,(R Z2354 u42 42),Z3467⟩,⟨Z513,Z1447,Z2648,Z3758⟩,⟨Z776,(R Z1656 u94 94),Z2851,(R Z3923 u76 76)⟩,⟨(R Z1014 u28 28),(R u101 Z1939 101),(R (R Z3210 u94 94) u122 122),(R Z4024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4046,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),Z2011,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨Z344,Z4143,Z344,Z344⟩,Z1225,Z2395,Z3525⟩,⟨(R (R Z589 u28 28) u44 44),Z1554,(R Z2695 u124 124),Z3830⟩,⟨Z922,(R Z1788 u36 36),Z2893,Z3947⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4064,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),(R u108 (R u106 Z2145 106) 108),Z3338⟩,⟨⟨Z403,Z4159,Z403,Z403⟩,Z1316,Z2541,Z3613⟩,⟨(R Z669 u69 69),Z1583,Z2791,Z3881⟩,⟨Z954,(R u108 (R u100 Z1864 100) 108),(R u121 Z2942 121),(R Z3971 u107 107)⟩⟩,⟨⟨⟨Z139,(R Z4086 u112 112),Z139,Z139⟩,(R u85 Z1166 85),(R u37 Z2278 37),Z3433⟩,⟨Z470,(R Z1390 u123 123),(R (R Z2616 u49 49) u59 59),Z3668⟩,⟨(R Z723 u94 94),Z1606,Z2824,Z3910⟩,⟨(R Z984 u81 81),Z1905,(R u121 Z3150 121),Z4001⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4127 u107 107),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1199,(R u106 Z2372 106),Z3496⟩,⟨Z518,(R u85 Z1490 85),Z2654,Z3762⟩,⟨Z817,(R u37 (R u1 Z1672 1) 37),Z2856,(R Z3927 u76 76)⟩,⟨Z1026,Z1958,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4033,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1036,(R u37 Z1970 37),Z3247⟩,⟨⟨Z291,(R Z4132 u107 107),Z291,Z291⟩,Z1213,Z2382,Z3506⟩,⟨Z528,Z1504,Z2665,Z3789⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1733 u36 36) u42 42),Z2869,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4051,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),(R Z2033 u36 36),Z3318⟩,⟨⟨Z372,Z4148,Z372,Z372⟩,Z1230,(R (R Z2429 u107 107) u112 112),Z3569⟩,⟨(R Z642 u5 5),Z1560,(R u101 (R u85 Z2742 85) 101),Z3861⟩,⟨Z927,(R Z1817 u107 107),Z2901,Z3954⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4071,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1130 21),(R u108 (R u106 Z2156 106) 108),Z3353⟩,⟨⟨(R u1 Z411 1),Z4164,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1338 u122 122),(R Z2588 u122 122),Z3618⟩,⟨Z690,Z1588,Z2797,Z3896⟩,⟨Z967,(R u37 (R Z1888 u5 5) 37),(R u58 (R u57 Z2948 57) 58),Z3976⟩⟩,⟨⟨⟨Z155,Z4095,Z155,Z155⟩,(R u85 Z1171 85),Z2325,Z3447⟩,⟨(R u106 Z495 106),Z1422,Z2639,Z3719⟩,⟨Z753,Z1641,Z2838,(R Z3915 u124 124)⟩,⟨Z995,(R u37 Z1915 37),Z3187,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4037,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1040,(R u101 Z1995 101),(R Z3260 u123 123)⟩,⟨⟨Z300,(R Z4136 u112 112),Z300,Z300⟩,Z1217,Z2387,Z3514⟩,⟨Z555,Z1514,(R u100 Z2679 100),Z3821⟩,⟨Z896,(R u106 (R u100 Z1753 100) 106),(R Z2881 u64 64),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4057,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),Z2047,Z3323⟩,⟨⟨Z381,Z4152,Z381,Z381⟩,(R u121 Z1271 121),Z2437,Z3577⟩,⟨Z648,Z1566,Z2764,Z3866⟩,⟨(R Z933 u81 81),(R u108 (R u100 Z1853 100) 108),Z2908,Z3959⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4075,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),Z2188,Z3380⟩,⟨(R u65 Z441 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2593 u122 122),Z3645⟩,⟨(R Z695 u16 16),Z1595,Z2806,Z3901⟩,⟨Z971,(R u101 Z1892 101),(R u58 (R u57 Z2955 57) 58),Z3980⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4099,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1189,Z2343,Z3458⟩,⟨(R u106 Z505 106),(R (R Z1444 u76 76) u124 124),(R Z2645 u123 123),Z3742⟩,⟨Z773,(R Z1653 u94 94),Z2842,(R Z3919 u76 76)⟩,⟨(R Z1010 u28 28),(R u101 Z1936 101),(R (R Z3206 u94 94) u122 122),Z4019⟩⟩⟩,⟨⟨⟨⟨Z35,Z4043,Z35,Z35⟩,(R u85 Z1060 85),(R u101 Z1999 101),Z3294⟩,⟨⟨Z334,(R Z4140 u112 112),Z334,Z334⟩,Z1222,Z2391,Z3521⟩,⟨(R (R Z563 u76 76) u107 107),Z1524,Z2686,Z3826⟩,⟨Z906,Z1765,Z2887,Z3944⟩⟩,⟨⟨⟨Z88,Z4061,Z88,Z88⟩,(R u85 Z1103 85),(R u121 (R u106 Z2096 106) 121),Z3333⟩,⟨⟨Z400,(R Z4156 u124 124),Z400,Z400⟩,Z1288,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3608⟩,⟨Z657,Z1579,Z2769,Z3875⟩,⟨Z944,(R u108 (R u100 Z1859 100) 108),(R u121 Z2939 121),Z3965⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4083 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1156 85),(R (R Z2195 u44 44) u59 59),Z3403⟩,⟨Z459,Z1369,Z2604,Z3663⟩,⟨(R Z720 u94 94),Z1599,Z2814,Z3905⟩,⟨Z981,(R u101 Z1898 101),(R u121 Z3138 121),Z3987⟩⟩,⟨⟨⟨(R u100 Z186 100),(R (R Z4124 u107 107) u112 112),(R u100 Z186 100),(R u100 Z186 100)⟩,Z1195,(R u106 Z2361 106),Z3488⟩,⟨Z515,(R u21 Z1449 21),Z2649,Z3759⟩,⟨Z805,(R Z1658 u94 94),Z2852,(R Z3924 u76 76)⟩,⟨(R Z1015 u28 28),(R u101 Z1940 101),Z3211,(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4047 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1068 85),Z2019,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨Z346,Z4144,Z346,Z346⟩,Z1226,Z2399,Z3545⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1556,Z2700,Z3832⟩,⟨Z923,(R u100 Z1797 100),Z2894,Z3948⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4065,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),(R u108 (R u106 Z2147 106) 108),Z3339⟩,⟨⟨Z404,Z4160,Z404,Z404⟩,Z1322,Z2571,Z3614⟩,⟨(R Z670 u69 69),Z1584,Z2792,Z3883⟩,⟨Z956,(R u100 Z1867 100),(R u121 Z2943 121),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,(R u85 Z1167 85),(R u37 Z2285 37),Z3434⟩,⟨Z471,(R Z1391 u123 123),(R (R Z2618 u49 49) u59 59),Z3670⟩,⟨Z724,Z1608,Z2829,Z3911⟩,⟨(R Z985 u81 81),(R u37 Z1907 37),Z3155,Z4003⟩⟩,⟨⟨⟨Z284,(R Z4128 u107 107),Z284,Z284⟩,Z1200,(R u106 Z2373 106),Z3498⟩,⟨Z519,(R u85 Z1493 85),Z2656,Z3763⟩,⟨(R (R Z825 u76 76) u112 112),(R u101 (R u65 Z1692 65) 101),Z2858,(R (R Z3930 u76 76) u107 107)⟩,⟨Z1029,(R u37 Z1959 37),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
