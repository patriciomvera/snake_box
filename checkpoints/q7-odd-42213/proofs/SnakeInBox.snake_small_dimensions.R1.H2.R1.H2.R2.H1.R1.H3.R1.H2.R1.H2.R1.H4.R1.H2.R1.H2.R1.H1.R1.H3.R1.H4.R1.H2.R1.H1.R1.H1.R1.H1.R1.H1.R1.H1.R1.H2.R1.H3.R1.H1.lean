import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2695527 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 57349) (lf 57349)) (lf 56628003282983) (lf 56630687948871) (lf 123709890961617)) (node (node (lf 110510650499205) (lf 3260781) (lf 110510650499205) (lf 110510650499205)) (lf 7449468967) (lf 14832738445) (lf 136904835899561)) (node (node (lf 10182981059645083369476) (lf 138549069316126) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1466535) (lf 12470404365078758055954) (lf 132507057856721)) (node (node (lf 34636696870935) (lf 136355548954736) (lf 34636696870935) (lf 34636696870935)) (lf 4362592303) (lf 136904298930329) (lf 139105067049149))) (node (node (node (lf 10000343173) (lf 3326257) (lf 10000343173) (lf 10000343173)) (lf 26940786663461) (lf 1035941177416278150) (lf 1876069)) (node (node (lf 87420906365063) (lf 98965710602256) (lf 87420906365063) (lf 87420906365063)) (lf 62125695688745) (lf 13893165199) (lf 68726792429613)) (node (node (lf 47830433718279) (lf 123157382692916) (lf 47830433718279) (lf 47830433718279)) (lf 12953493657) (lf 121510599237843) (lf 811059)) (node (lf 35736342749209) (lf 35738356162593) (lf 16846151899) (lf 141304224751809))) (node (node (node (lf 4764917767) (lf 3260741) (lf 4764917767) (lf 4764917767)) (lf 385069) (lf 119310502125705) (lf 1062975421309026468)) (node (node (lf 6493974569610265067656) (lf 116558433779736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607919) (lf 53331750395921) (lf 1135037413527748780)) (node (node (lf 118208171532435) (lf 117661166649416) (lf 118208171532435) (lf 118208171532435)) (lf 12685107355) (lf 47834259308566) (lf 2040055)) (node (lf 106113677861009) (lf 1613893) (lf 123709890978005) (lf 3252619))) (node (node (node (lf 40134925950983) (lf 3293521) (lf 40134925950983) (lf 40134925950983)) (lf 12685025453) (lf 14631420108) (lf 9076843046387410583718)) (node (node (lf 14161191059) (lf 1867876) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 114912724066449) (lf 131957436039342)) (node (node (lf 10805780629) (lf 126458199326806) (lf 10805780629) (lf 10805780629)) (lf 11658900736126696767532) (lf 136903762043093) (lf 16846119099)) (node (lf 55528894341157) (lf 125907571875973) (lf 122609976598687) (lf 3162391)))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (lf 1324114368627269638) (lf 12027736550504854511622) (lf 123709622460577)) (node (node (lf 110512261177481) (lf 3211631) (lf 110512261177481) (lf 110512261177481)) (lf 11879702671) (lf 5436465223) (lf 8855486620552901755048)) (node (node (lf 117110136316053) (lf 116559507521576) (lf 117110136316053) (lf 117110136316053)) (lf 1368215) (lf 14698602707) (lf 132507057660081)) (node (lf 88521357582479) (lf 11732417495893935505438) (lf 9150562459341049888920) (lf 1153060609606910172))) (node (node (node (lf 11074117765) (lf 3244349) (lf 11074117765) (lf 11074117765)) (lf 26391030841380) (lf 40136939708425) (lf 59930162274341)) (node (node (lf 96217938911367) (lf 117657408552976) (lf 96217938911367) (lf 96217938911367)) (lf 62125695672361) (lf 8781650092566125265038) (lf 139104396091621)) (node (node (lf 10256777031044749778950) (lf 136351522422836) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 16711688361) (lf 121510599237781) (lf 2023651)) (node (lf 53330676293663) (lf 35738289143840) (lf 9224371956933029675162) (lf 141303956250849))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 7969930299079227113608) (lf 61029808136231)) (node (node (lf 7674638256168252850312) (lf 126454038577176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607917) (lf 62128917192721) (lf 62129856897071)) (node (node (lf 14429708439) (lf 131954818023496) (lf 14429708439) (lf 14429708439)) (lf 12550824091) (lf 119311441649815) (lf 2039929)) (node (lf 864779649745617040) (lf 46734143692805) (lf 139103322218709) (lf 3326211))) (node (node (node (lf 40134925950981) (lf 3244381) (lf 40134925950981) (lf 40134925950981)) (lf 11611185293) (lf 7315529805) (lf 136904835916005)) (node (node (lf 14161240211) (lf 2064508) (lf 14161240211) (lf 14161240211)) (lf 29140480991253) (lf 123709085524113) (lf 62129856946225)) (node (node (lf 1270046982769172498) (lf 125359358771296) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 139101174472885) (lf 123709622509721) (lf 68727731888189)) (node (lf 95119098552453) (lf 125908377182341) (lf 1008928926440472734) (lf 3326231)))) (node (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (lf 15503532199) (lf 127008023060679) (lf 9445746397716005126304)) (node (node (lf 7379454317793767399558) (lf 3342703) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 16040452263) (lf 7449731087) (lf 1941613)) (node (node (lf 954862087250813074) (lf 126455112319016) (lf 954862087250813074) (lf 954862087250813074)) (lf 1482905) (lf 1744981) (lf 8892402629997261095088)) (node (lf 7010483411371519295630) (lf 12953575583) (lf 6241869907) (lf 1153060608667254972))) (node (node (node (lf 13221798021) (lf 3211583) (lf 13221798021) (lf 13221798021)) (lf 11342766245) (lf 40136872591368) (lf 59380406452260)) (node (node (lf 927837190414786694) (lf 131951059927056) (lf 927837190414786694) (lf 927837190414786694)) (lf 62126769446953) (lf 44535523123217) (lf 139104396091565)) (node (node (lf 118207768879251) (lf 117660629778496) (lf 118207768879251) (lf 118207768879251)) (lf 4228358203) (lf 990910679573217428) (lf 2056403)) (node (lf 53330676293649) (lf 12953575585) (lf 68725718605909) (lf 1157563659344281792))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (lf 1417261) (lf 8560262142083443753096) (lf 60480052314150)) (node (node (lf 1812111379) (lf 1294366) (lf 1812111379) (lf 1812111379)) (lf 132504104607889) (lf 123709085573321) (lf 7449927727)) (node (node (lf 13745439023113) (lf 123159530176596) (lf 13745439023113) (lf 13745439023113)) (lf 35738222026805) (lf 9076798002144061571270) (lf 2056315)) (node (lf 1351717) (lf 11953868503918762827780) (lf 1135030266232520908) (lf 3326217))) (node (node (node (lf 40134926082057) (lf 3318163) (lf 40134926082057) (lf 40134926082057)) (lf 15906218125) (lf 14027432133) (lf 132506789404873)) (node (node (lf 46730922074131) (lf 109961766567966) (lf 46730922074131) (lf 46730922074131)) (lf 29140413874196) (lf 8855378520966094717072) (lf 508967238280806448)) (node (node (lf 120409073901723) (lf 138553498501216) (lf 120409073901723) (lf 120409073901723)) (lf 1135012671898730676) (lf 123709622493385) (lf 68727664771132)) (node (lf 125906229502117) (lf 1026937276964839556) (lf 6510313552) (lf 3326235)))) (node (node (node (node (lf 2483200005) (lf 3211569) (lf 2483200005) (lf 2483200005)) (lf 127005338427527) (lf 118211393151111) (lf 6913040483)) (node (node (lf 112159850864772) (lf 83572547584016) (lf 112159850864772) (lf 112159850864772)) (lf 8781505959783715618958) (lf 16040730831) (lf 68727060930637)) (node (node (lf 17044108140563) (lf 105565196386356) (lf 17044108140563) (lf 17044108140563)) (lf 2040001) (lf 50583239802948) (lf 1007715)) (node (lf 8191210140627843072142) (lf 864796144299262110) (lf 14832853203) (lf 999486))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (lf 97318121808009) (lf 119310502125765) (lf 130307497435301)) (node (node (lf 44533509529617) (lf 92369177608216) (lf 44533509529617) (lf 44533509529617)) (lf 91882494582086001678942224) (lf 53331750395977) (lf 130307497500845)) (node (node (lf 10268893319) (lf 131954281152576) (lf 10268893319) (lf 10268893319)) (lf 4228341811) (lf 1761367) (lf 1728691)) (node (lf 123705863954585) (lf 106115557105825) (lf 68725718556749) (lf 3162371))) (node (node (node (lf 1122313) (lf 3293515) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 181425459019852) (lf 131407143297191)) (node (node (lf 3025491222364862709779) (lf 1638472) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3959857203) (lf 123709085573265) (lf 132507192058031)) (node (node (lf 17593863946260) (lf 136353669906516) (lf 17593863946260) (lf 17593863946260)) (lf 68723839311925) (lf 9076798002144061472918) (lf 1007707)) (node (lf 29139809902597) (lf 125907840344261) (lf 123710025162959) (lf 3178773))) (node (node (node (lf 110510650499207) (lf 3342691) (lf 110510650499207) (lf 110510650499207)) (lf 4228259887) (lf 14832738501) (lf 136905372803301)) (node (node (lf 46732801155093) (lf 125354929586206) (lf 46732801155093) (lf 46732801155093)) (lf 12148056213) (lf 6107603027) (lf 132507192107241)) (node (node (lf 119859250970779) (lf 138553766936676) (lf 119859250970779) (lf 119859250970779)) (lf 1564735) (lf 119311307448473) (lf 141304224768221)) (node (lf 1026919682631073957) (lf 43435608825863) (lf 141302345490653) (lf 3178789))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (lf 56627600613383) (lf 56630687883271) (lf 141302345474265)) (node (node (lf 110511187370117) (lf 3309933) (lf 110511187370117) (lf 110511187370117)) (lf 7449600047) (lf 15906480269) (lf 128108474212521)) (node (node (lf 117108257235091) (lf 98967321215016) (lf 117108257235091) (lf 117108257235091)) (lf 1466519) (lf 14430150867) (lf 132507057856689)) (node (node (lf 88521357615255) (lf 138554572243056) (lf 88521357615255) (lf 88521357615255)) (lf 4362592287) (lf 136903761928345) (lf 141304224653533))) (node (node (node (lf 11074084997) (lf 3227955) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 1035945575865442438) (lf 59930162520133)) (node (node (lf 96217938927759) (lf 105562780467216) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446959) (lf 16040845519) (lf 13429734148748914294828)) (node (node (lf 47830836371475) (lf 125356405981236) (lf 47830836371475) (lf 47830836371475)) (lf 16711688373) (lf 119311307530437) (lf 679987)) (node (lf 53328528793625) (lf 35738221944865) (lf 14967070875) (lf 141304224686305))) (node (node (node (lf 4765048839) (lf 3293509) (lf 4765048839) (lf 4765048839)) (lf 483373) (lf 128106595147913) (lf 1062977070777794724)) (node (node (lf 7674566190327676371080) (lf 117657945423896) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849681) (lf 62128917192777) (lf 1957999)) (node (node (lf 14429642899) (lf 123158724870216) (lf 14429642899) (lf 14429642899)) (lf 16845873339) (lf 5839044630) (lf 16577781975)) (node (lf 123705863905425) (lf 46734412161093) (lf 139103322218715) (lf 3260675))) (node (node (node (lf 13745036271621) (lf 3162451) (lf 13745036271621) (lf 13745036271621)) (lf 11879686285) (lf 1679437) (lf 9076870068535266164902)) (node (node (lf 10403111059) (lf 1884262) (lf 10403111059) (lf 10403111059)) (lf 1532083) (lf 132506252353741) (lf 131407076245678)) (node (node (lf 10268876937) (lf 131955757547606) (lf 10268876937) (lf 10268876937)) (lf 11658900734477227950124) (lf 119311441764505) (lf 138555311210682)) (node (lf 55528894275589) (lf 125908377247941) (lf 1008928926708973774) (lf 3211543)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (lf 96218610196615) (lf 118211393167559) (lf 9445746397716005191888)) (node (node (lf 110512261243017) (lf 3244399) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 7449747535) (lf 9150634525732254580904)) (node (node (lf 117110136283269) (lf 117659019165736) (lf 117110136283269) (lf 117110136283269)) (lf 1107989973884518550) (lf 14430134419) (lf 141303419117745)) (node (lf 122606352326799) (lf 12953575611) (lf 9150593986187843141784) (lf 1153060609606910140))) (node (node (node (lf 13221601413) (lf 3277117) (lf 13221601413) (lf 13221601413)) (lf 22542538801160) (lf 44535120453641) (lf 59380406698052)) (node (node (lf 113811198828687) (lf 123154966773776) (lf 113811198828687) (lf 113811198828687)) (lf 35737416605713) (lf 1712209) (lf 132507057823949)) (node (node (lf 10256777031044682629126) (lf 138550545711156) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 16711688345) (lf 119311307415701) (lf 2023635)) (node (lf 35736342700049) (lf 35738289045536) (lf 1810525) (lf 141303956250817))) (node (node (node (lf 13355786375) (lf 3227975) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 8560226109437932765320) (lf 60480052543558)) (node (node (lf 7674638256168252833928) (lf 131951596797976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 101553310987325458780586000) (lf 7584211023)) (node (node (lf 14429642887) (lf 136352864600136) (lf 14429642887) (lf 14429642887)) (lf 16845856923) (lf 122609976631495) (lf 16712130777)) (node (lf 1008894837821472912) (lf 55530236715013) (lf 139103322218701) (lf 3350935))) (node (node (node (lf 22541666230281) (lf 3277149) (lf 22541666230281) (lf 22541666230281)) (lf 15906218149) (lf 6241755205) (lf 128108608659657)) (node (node (lf 7748434236364146507923) (lf 92369580261406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661720085) (lf 132505178546321) (lf 62129856716849)) (node (node (lf 1270064576834289691) (lf 126458870415456) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 139101174472877) (lf 136903762043081) (lf 68726792364093)) (node (lf 125905692598437) (lf 1026937276964864197) (lf 1004422578034032798) (lf 3244315)))) (node (node (node (node (lf 1409359877) (lf 3309867) (lf 1409359877) (lf 1409359877)) (lf 127004935774343) (lf 118210990497927) (lf 9445746397715736690848)) (node (node (lf 7379454317793767399556) (lf 3252619) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 12819226767) (lf 495439944778039310) (lf 68727060930661)) (node (node (lf 954862087049461892) (lf 131952670539816) (lf 954862087049461892) (lf 954862087049461892)) (lf 2039989) (lf 51132995625029) (lf 9445818464107209818288)) (node (lf 8191075032088930599054) (lf 106115691307167) (lf 8255152219) (lf 8255299647))) (node (node (node (lf 7231862348606289805445) (lf 3277119) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879653543) (lf 43985364631560) (lf 130307766132933)) (node (node (lf 927837191354310790) (lf 138548129792016) (lf 927837191354310790) (lf 927837191354310790)) (lf 62125695639569) (lf 62128917192783) (lf 132507057627309)) (node (node (lf 87421443301511) (lf 123158187999296) (lf 87421443301511) (lf 87421443301511)) (lf 4094124083) (lf 972894631594852500) (lf 2056371)) (node (lf 10625756950164884619280) (lf 12953559217) (lf 53332555767885) (lf 1157563659344150720))) (node (node (node (lf 13355901063) (lf 3195211) (lf 13355901063) (lf 13355901063)) (lf 3288703013) (lf 647245) (lf 131407277777063)) (node (node (lf 5570207763) (lf 1376296) (lf 5570207763) (lf 5570207763)) (lf 7084346957107568115856) (lf 132505178595529) (lf 7449731119)) (node (node (lf 18143619768329) (lf 125358553464916) (lf 18143619768329) (lf 18143619768329)) (lf 68723839311931) (lf 8191327264458147414166) (lf 1024123)) (node (lf 29140078370853) (lf 11953940561512800755716) (lf 1135028616763703500) (lf 3178765))) (node (node (node (lf 79791760533807327459983364) (lf 3162467) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8707709976289488437388) (lf 14832771277) (lf 132506789404841)) (node (node (lf 46732801122323) (lf 116558836432926) (lf 46732801122323) (lf 46732801122323)) (lf 32988905898004) (lf 8855446076609906966672) (lf 508967238280806448)) (node (node (lf 120409073868947) (lf 126459138850916) (lf 120409073868947) (lf 120409073868947)) (lf 1135012671898730668) (lf 136904298930389) (lf 563017030879117372)) (node (lf 125905692565637) (lf 1630279) (lf 6510313504) (lf 3211553)))) (node (node (node (node (lf 4630683653) (lf 3244337) (lf 4630683653) (lf 4630683653)) (lf 15503515783) (lf 127007486173319) (lf 194620404039779)) (node (node (lf 112161729937549) (lf 1179664) (lf 112161729937549) (lf 112161729937549)) (lf 1450033) (lf 14027448463) (lf 68727060930605)) (node (node (lf 47830433718291) (lf 109963242962996) (lf 47830433718291) (lf 47830433718291)) (lf 1384601) (lf 50583239802900) (lf 1007699)) (node (lf 8191210140077751713934) (lf 1581121) (lf 16846135515) (lf 901182))) (node (node (node (lf 4764803079) (lf 3178821) (lf 4764803079) (lf 4764803079)) (lf 11342749833) (lf 119311039013063) (lf 1062977070778040516)) (node (node (lf 2951623176328392572936) (lf 98966247473176) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 91882494649641645491191824) (lf 62127843418185) (lf 139104127393965)) (node (node (lf 118207768879239) (lf 136352327729216) (lf 118207768879239) (lf 118207768879239)) (lf 8254906427) (lf 47834326425623) (lf 1126035161941164210)) (node (lf 106113677910161) (lf 12953460897) (lf 12839366271999406669900) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 3342667) (lf 13745036271623) (lf 13745036271623)) (lf 7315234853) (lf 1695949) (lf 9076870068535266394310)) (node (node (lf 10134659219) (lf 1736788) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 132505178595473) (lf 132507191861423)) (node (node (lf 13745371906056) (lf 138552693194836) (lf 13745371906056) (lf 13745371906056)) (lf 68723839311917) (lf 9076798001593970114710) (lf 1007675)) (node (lf 55528894308389) (lf 112713432342661) (lf 123710025162911) (lf 3227925))) (node (node (node (lf 110511187370119) (lf 3178861) (lf 110511187370119) (lf 110511187370119)) (lf 7449485359) (lf 15906480325) (lf 132506789388489)) (node (node (lf 46732801122309) (lf 126454441230366) (lf 46732801122309) (lf 46732801122309)) (lf 103915996881045) (lf 5704933395) (lf 141303419363565)) (node (node (lf 119859250946194) (lf 131956831289446) (lf 119859250946194) (lf 119859250946194)) (lf 35738356244511) (lf 136903762026649) (lf 141304224768189)) (node (lf 1026915284316102788) (lf 56630687899719) (lf 123710025212065) (lf 3227941))))) (node (node (node (node (node (lf 155655) (lf 3227943) (lf 155655) (lf 155655)) (lf 1324083581899038726) (lf 12027664488512367419398) (lf 123709890961569)) (node (node (lf 110512261111941) (lf 3342701) (lf 110512261111941) (lf 110512261111941)) (lf 4058562945784431820814) (lf 8707854109071898083468) (lf 136905372803273)) (node (node (lf 117110136283283) (lf 105564391079976) (lf 117110136283283) (lf 117110136283283)) (lf 1564839) (lf 14698586323) (lf 141303419347153)) (node (lf 88521357615247) (lf 4228341791) (lf 8265118743802991411352) (lf 141304224653501))) (node (node (node (lf 13221568645) (lf 3309875) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 1646665) (lf 59930162520101)) (node (node (lf 113810124972175) (lf 109960827043856) (lf 113810124972175) (lf 113810124972175)) (lf 35737416605737) (lf 14966972559) (lf 13429788193594314162220)) (node (node (lf 47830836371463) (lf 126455917625396) (lf 47830836371463) (lf 47830836371463)) (lf 12148088985) (lf 121510330785941) (lf 67076786634802)) (node (lf 35736342749201) (lf 292768064666468384) (lf 14698569883) (lf 141304224686273))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (lf 483375) (lf 119311039013061) (lf 1892455)) (node (node (lf 7674638247921714299016) (lf 123155503644696) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833321) (lf 53331750363153) (lf 7584211047)) (node (node (lf 10671546503) (lf 125357748158536) (lf 10671546503) (lf 10671546503)) (lf 12819325083) (lf 119311441748167) (lf 2023655)) (node (lf 123708011454617) (lf 55530505183301) (lf 139103053766869) (lf 3293443))) (node (node (node (lf 22541666164741) (lf 3178845) (lf 22541666164741) (lf 22541666164741)) (lf 15906250925) (lf 5436448837) (lf 9076870067985174806694)) (node (node (lf 14161207443) (lf 1966192) (lf 14161207443) (lf 14161207443)) (lf 1466515) (lf 123709085556881) (lf 1974385)) (node (node (lf 14563877013) (lf 136353804124246) (lf 14563877013) (lf 14563877013)) (lf 139101174472891) (lf 123709622509769) (lf 2072701)) (node (lf 10773348923201055662084) (lf 117111747289221) (lf 1008928926708973726) (lf 3277079)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 127007486189767) (lf 8302034753247350751392)) (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 7449731143) (lf 9150666052579047833768)) (node (node (lf 810731505810817156) (lf 123156577386536) (lf 810731505810817156) (lf 810731505810817156)) (lf 1581237) (lf 14698569875) (lf 9445818464107210014928)) (node (lf 122608365609119) (lf 106115691405471) (lf 9150593986187708924056) (lf 1153060609606779068))) (node (node (node (lf 11074183301) (lf 3309885) (lf 11074183301) (lf 11074183301)) (lf 26391030841352) (lf 44535120437257) (lf 59380406698020)) (node (node (lf 783713206245908614) (lf 125353990062096) (lf 783713206245908614) (lf 783713206245908614)) (lf 62126769446957) (lf 53331750412361) (lf 132507057823917)) (node (node (lf 87421443301523) (lf 109964048269376) (lf 87421443301523) (lf 87421443301523)) (lf 1116998272785121432) (lf 121510330671253) (lf 2023603)) (node (lf 53328528744465) (lf 35738154827808) (lf 53332555817045) (lf 141303956119745))) (node (node (node (lf 10134610055) (lf 3293511) (lf 10134610055) (lf 10134610055)) (lf 1532079) (lf 8560262138234951729288) (lf 60480052543526)) (node (node (lf 1204243) (lf 136349643374616) (lf 1204243) (lf 1204243)) (lf 132504104607913) (lf 101553901283135817486237712) (lf 7584210991)) (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (lf 9224227824150620029082) (lf 118211661586583) (lf 17249018073)) (node (lf 1008911880453079192) (lf 55531042086981) (lf 139103053717709) (lf 3178761))) (node (node (node (lf 40133852274697) (lf 3293533) (lf 40133852274697) (lf 40133852274697)) (lf 12684992653) (lf 7315497029) (lf 128108608659625)) (node (node (lf 1220629) (lf 98966650126366) (lf 1220629) (lf 1220629)) (lf 32988906012708) (lf 132506252353681) (lf 62129789829200)) (node (node (lf 102815008776339) (lf 131956428636256) (lf 102815008776339) (lf 102815008776339)) (lf 139100905971885) (lf 119311441666201) (lf 68727664902236)) (node (lf 125906229469349) (lf 954875284611965060) (lf 1843297) (lf 3277083)))) (node (node (node (node (lf 2483101701) (lf 3326251) (lf 2483101701) (lf 2483101701)) (lf 11745419399) (lf 127007083520135) (lf 9445746396616225063072)) (node (node (lf 1207006484530044932) (lf 3187075) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 16040583343) (lf 14027448519) (lf 62129722662989)) (node (node (lf 954862087250813060) (lf 136350717116456) (lf 954862087250813060) (lf 954862087250813060)) (lf 1581225) (lf 51132995624981) (lf 9445818464106941382832)) (node (lf 8191210140627843104918) (lf 12819325087) (lf 549489738181656602) (lf 999534))) (node (node (node (lf 1105927) (lf 3309887) (lf 1105927) (lf 1105927)) (lf 11342766217) (lf 43985364615176) (lf 130307766132901)) (node (node (lf 44532435656713) (lf 1245208) (lf 44532435656713) (lf 44532435656713)) (lf 62126769446929) (lf 53331750412305) (lf 139104127590605)) (node (node (lf 10671562903) (lf 125357211287616) (lf 10671562903) (lf 10671562903)) (lf 4094124059) (lf 990909030104334484) (lf 1859795)) (node (lf 10625756967207516225552) (lf 12953559201) (lf 68725987057749) (lf 1157563658807279808))) (node (node (node (lf 13356032135) (lf 3244363) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 745549) (lf 128108608413863)) (node (node (lf 3422740499) (lf 1474612) (lf 3422740499) (lf 3422740499)) (lf 8855301943827497320616) (lf 114912858284177) (lf 13503521126143398363182)) (node (node (lf 18143619751945) (lf 126458065109076) (lf 18143619751945) (lf 18143619751945)) (lf 68723570860085) (lf 9076798002144061571222) (lf 8389615707)) (node (lf 24741763391493) (lf 11953940565911115702276) (lf 123710025195735) (lf 3260685))) (node (node (node (lf 79791760605864921497911300) (lf 3228003) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1433647) (lf 15906513101) (lf 136904835915977)) (node (node (lf 29138736029701) (lf 117658348077086) (lf 29138736029701) (lf 29138736029701)) (lf 12685058213) (lf 1728595) (lf 62129789599792)) (node (node (lf 102265185853586) (lf 131956697071716) (lf 102265185853586) (lf 102265185853586)) (lf 1135011022429913260) (lf 123709622493337) (lf 68726725247036)) (node (lf 125906229436549) (lf 47834058006599) (lf 6510215200) (lf 3244321)))) (node (node (node (node (lf 4630814725) (lf 3260721) (lf 4630814725) (lf 4630814725)) (lf 1035923583082487942) (lf 127008023044231) (lf 15504023779)) (node (node (lf 112161729912964) (lf 86871082516496) (lf 112161729912964) (lf 112161729912964)) (lf 35737416622121) (lf 14966972615) (lf 62129722466349)) (node (node (lf 17044108140551) (lf 116560312827956) (lf 17044108140551) (lf 17044108140551)) (lf 2039977) (lf 46734747664404) (lf 1007667)) (node (lf 1318945) (lf 35738356260913) (lf 14832853147) (lf 141304224751857))) (node (node (node (lf 1543626759) (lf 3195205) (lf 1543626759) (lf 1543626759)) (lf 11879653513) (lf 128107132035271) (lf 1062977070778040484)) (node (node (lf 2951695233922430500872) (lf 105563317338136) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 132503030849705) (lf 44535388905489) (lf 1080994217999302828)) (node (node (lf 14429659287) (lf 138551351017536) (lf 14429659287) (lf 14429659287)) (lf 3959840795) (lf 5839142982) (lf 16712130791)) (node (lf 123705863954577) (lf 17248559265) (lf 12839492374438441861196) (lf 3195139))) (node (node (node (lf 22541666164743) (lf 3211601) (lf 22541666164743) (lf 22541666164743)) (lf 7315365933) (lf 1794253) (lf 9076870068535266394278)) (node (node (lf 10403094675) (lf 1753174) (lf 10403094675) (lf 10403094675)) (lf 1378133375302656018) (lf 123709085556937) (lf 131407143362735)) (node (node (lf 17593863946248) (lf 123159664394326) (lf 17593863946248) (lf 17593863946248)) (lf 68723570810925) (lf 123709622509781) (lf 16980599003)) (node (lf 55528088969221) (lf 125908377215173) (lf 123710025097375) (lf 3277077))) (node (node (node (lf 110512261111943) (lf 3195245) (lf 110512261111943) (lf 110512261111943)) (lf 4228243495) (lf 13758931085) (lf 132506789388457)) (node (node (lf 10182836929063844724740) (lf 131951999451166) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 846776247694688404) (lf 6107619411) (lf 132507192107217)) (node (node (lf 1302559) (lf 136354877866086) (lf 1302559) (lf 1302559)) (lf 4362592315) (lf 136904298930377) (lf 139105067180253)) (node (lf 1026919682362613892) (lf 47833655336967) (lf 141302345490649) (lf 3309861))))) (node (node (node (node (node (lf 141838207991812) (lf 3309863) (lf 141838207991812) (lf 141838207991812)) (lf 1324114368224616454) (lf 12027736546106405347334) (lf 141302345474209)) (node (node (lf 110511187435657) (lf 3162479) (lf 110511187435657) (lf 110511187435657)) (lf 11879702695) (lf 1695823) (lf 132506789159081)) (node (node (lf 117108257235077) (lf 109962437656616) (lf 117108257235077) (lf 117108257235077)) (lf 1564823) (lf 14295916691) (lf 141303419347121)) (node (lf 105014166282395) (lf 4228243487) (lf 9150593986187843240088) (lf 139104127525053))) (node (node (node (lf 10000375941) (lf 3178813) (lf 10000375941) (lf 10000375941)) (lf 216195324652584968) (lf 44535120453701) (lf 55531981545509)) (node (node (lf 113811198713999) (lf 116557896908816) (lf 113811198713999) (lf 113811198713999)) (lf 26941055115281) (lf 16040714383) (lf 13429788191944442740780)) (node (node (lf 10256524826167014998022) (lf 131953475846196) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 16711590041) (lf 121510599237829) (lf 2056439)) (node (lf 53328528793617) (lf 35738289143856) (lf 16846119067) (lf 141304224555201))) (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (lf 163831125229612) (lf 8560262142083443769540) (lf 61029808365639)) (node (node (lf 7674638256168252850316) (lf 125354526933016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751766673) (lf 62127843385361) (lf 62129856897103)) (node (node (lf 118208171532423) (lf 126457259802696) (lf 118208171532423) (lf 118208171532423)) (lf 16845889723) (lf 122610110881991) (lf 2023639)) (node (lf 123708011454609) (lf 55531042054213) (lf 123709890928845) (lf 3318163))) (node (node (node (lf 40133852209157) (lf 3195229) (lf 40133852209157) (lf 40133852209157)) (lf 12684992677) (lf 6241787981) (lf 132506789404901)) (node (node (lf 12013756563) (lf 2031736) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 132506252353737) (lf 62129856946257)) (node (node (lf 7969714099905612644488) (lf 138552827412566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139100906021045) (lf 136904298930391) (lf 68727732019293)) (node (lf 10773348927599370608644) (lf 125907840311429) (lf 1008928926708908190) (lf 3293463)))) (node (node (node (node (lf 9798992004) (lf 3244331) (lf 9798992004) (lf 9798992004)) (lf 11342766215) (lf 113812943986823) (lf 9445746397716005191840)) (node (node (lf 7379454317793297612932) (lf 3309935) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11745419407) (lf 5302181903) (lf 9150666052578913616040)) (node (node (lf 954846693886673028) (lf 125355600674856) (lf 954846693886673028) (lf 954846693886673028)) (lf 1482921) (lf 981902380739747986) (lf 9445818464107210014896)) (node (lf 122606218043535) (lf 12953575599) (lf 1794139) (lf 1139548160517701820))) (node (node (node (lf 13221666949) (lf 3326269) (lf 13221666949) (lf 13221666949)) (lf 26391030824968) (lf 43985364631620) (lf 55531914428452)) (node (node (lf 927828394321764486) (lf 126453501706256) (lf 927828394321764486) (lf 927828394321764486)) (lf 35737416572945) (lf 62127843434569) (lf 139104396091597)) (node (node (lf 10268893331) (lf 116561118134336) (lf 10268893331) (lf 10268893331)) (lf 1531963) (lf 990910679573217476) (lf 2056419)) (node (lf 53330676293657) (lf 12953575601) (lf 68725987057755) (lf 141303419248833))) (node (node (node (lf 11208351879) (lf 3342663) (lf 11208351879) (lf 11208351879)) (lf 12483674284) (lf 8560262142083443769480) (lf 56631426072614)) (node (node (lf 1543675923) (lf 138548666662936) (lf 1543675923) (lf 1543675923)) (lf 132503030800529) (lf 101553901350691461298487312) (lf 7449927759)) (node (node (lf 18143619768341) (lf 117661971955796) (lf 18143619768341) (lf 18143619768341)) (lf 1548349) (lf 122609976533143) (lf 1153058410315186392)) (node (lf 1008911880453030032) (lf 55531042021381) (lf 1008927827197329612) (lf 3293449))) (node (node (node (lf 40134926016521) (lf 3342685) (lf 40134926016521) (lf 40134926016521)) (lf 15906349229) (lf 7315628109) (lf 136905372803303)) (node (node (lf 29138736029715) (lf 105563719991326) (lf 29138736029715) (lf 29138736029715)) (lf 32988906012692) (lf 8855446076609906966728) (lf 62129789829168)) (node (node (lf 120407194820755) (lf 136354475212896) (lf 120407194820755) (lf 120407194820755)) (lf 864795044787683500) (lf 136903762043033) (lf 68727664902204)) (node (lf 125905424130181) (lf 1026932878649892996) (lf 53332555735073) (lf 3293467)))) (node (node (node (node (lf 4630585349) (lf 3178801) (lf 4630585349) (lf 4630585349)) (lf 15503581351) (lf 127008023109831) (lf 1859683)) (node (node (lf 94567664820356) (lf 3219847) (lf 94567664820356) (lf 94567664820356)) (lf 16040452239) (lf 14966989007) (lf 62129722662957)) (node (node (lf 1237015) (lf 138549740404776) (lf 1237015) (lf 1237015)) (lf 1581209) (lf 51132995510293) (lf 9445818463007429755056)) (node (lf 8191210140627843104910) (lf 12819226783) (lf 14967087323) (lf 8188182590))) (node (node (node (lf 1543577607) (lf 3326271) (lf 1543577607) (lf 1543577607)) (lf 15637749927) (lf 114912455614661) (lf 128108474179749)) (node (node (lf 44533509398537) (lf 86871619387416) (lf 44533509398537) (lf 44533509398537)) (lf 91880723694654925561987088) (lf 62127843434513) (lf 139104127590573)) (node (node (lf 118208171548823) (lf 126456722931776) (lf 118208171548823) (lf 118208171548823)) (lf 8254890043) (lf 990910679573102740) (lf 1859763)) (node (lf 88521357598865) (lf 17248559293) (lf 68725987057741) (lf 1157561459784024256))) (node (node (node (lf 7305658333200028598407) (lf 3260747) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 745551) (lf 127008828350631)) (node (node (lf 5570224147) (lf 1572928) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 132506252353743) (lf 132507192058063)) (node (node (lf 144128933447761928) (lf 131955623329876) (lf 144128933447761928) (lf 144128933447761928)) (lf 35738221977645) (lf 9076770979996205891734) (lf 8389615675)) (node (lf 55528357437477) (lf 117111747322053) (lf 123710025195679) (lf 3244303))) (node (node (node (lf 84122371432583) (lf 3309923) (lf 84122371432583) (lf 84122371432583)) (lf 3288719399) (lf 14027432077) (lf 128108608430249)) (node (node (lf 46730922074117) (lf 123155906297886) (lf 46730922074117) (lf 46730922074117)) (lf 12685058197) (lf 5839167571) (lf 62129655382064)) (node (node (lf 119857371898002) (lf 136354743648356) (lf 119857371898002) (lf 119857371898002)) (lf 1135012671898681516) (lf 136903762026697) (lf 141304224768237)) (node (lf 810742502202318980) (lf 56630151028807) (lf 53332488618016) (lf 3293473)))) (node (node (node (node (lf 9463472261) (lf 3309873) (lf 9463472261) (lf 9463472261)) (lf 1384489) (lf 963883583378350214) (lf 15436906723)) (node (node (lf 9961593097067841052678) (lf 92368640737296) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 26941189333009) (lf 16040714439) (lf 68726792429645)) (node (node (lf 47830836387863) (lf 117659824472116) (lf 47830836387863) (lf 47830836387863)) (lf 2039961) (lf 50583239688212) (lf 811091)) (node (lf 18144022437905) (lf 35738356260897) (lf 14967070931) (lf 141304224751841))) (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (lf 8560081976655523119240) (lf 114912455614601) (lf 1044961022799544484)) (node (node (lf 97317584773257) (lf 109961363914776) (lf 97317584773257) (lf 97317584773257)) (lf 106114751783057) (lf 62128917192781) (lf 1135039063399170220)) (node (node (lf 10671546515) (lf 116561655005256) (lf 10671546515) (lf 10671546515)) (lf 12819341499) (lf 5839142934) (lf 16712130775)) (node (lf 123708011454623) (lf 9445602264933595480224) (lf 12839492372788973043788) (lf 3227907))) (node (node (node (lf 40133852209159) (lf 3260753) (lf 40133852209159) (lf 40133852209159)) (lf 11879686309) (lf 1794255) (lf 8781695141208057757862)) (node (node (lf 12013707411) (lf 1835104) (lf 12013707411) (lf 12013707411)) (lf 1482931) (lf 132505178579145) (lf 131957436235982)) (node (node (lf 17593863929864) (lf 125358687682646) (lf 17593863929864) (lf 17593863929864)) (lf 11658630518499585720364) (lf 119311441764553) (lf 16980598971)) (node (lf 29140078338053) (lf 117111478853765) (lf 122610245099679) (lf 3326229))) (node (node (node (lf 84122371432581) (lf 3244397) (lf 84122371432581) (lf 84122371432581)) (lf 3154436111) (lf 15906611405) (lf 136904835899593)) (node (node (lf 10182981044251920580612) (lf 136350046027806) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1564851) (lf 5839151123) (lf 141303419363537)) (node (node (lf 34636831121431) (lf 138553901154406) (lf 34636831121431) (lf 34636831121431)) (lf 35738356146207) (lf 123709622395033) (lf 139105067180221)) (node (lf 1368103) (lf 56629748359175) (lf 123710025179297) (lf 3326245))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14f24c2c3fb0a79 0x1fc00749878802 0x1d4c3cc498980ee 0x263627b853e9317) (w 0x263e3b6871b0a31 0x3a4c8c71b0f31 0xbba4c9c07b0106 0xfec2a1499581f2)) (q (w 0x266607c8158932f 0x266e02e8065000d 0x19724cec2970161 0x1e5a396c72d0e6e) (w 0xbc1f7499f8d8a 0x1e2429785310d52 0x5d24d0c5050eba 0x1b40ae49a381ba))) (q (q (w 0x17742eb8460934b 0x26a6391853e934f 0x26ae3c487310a61 0x10824d6c4f70a35) (w 0x26be2a985550e86 0x3a4d8c7530ee1 0x1562096c12d0266 0x102c099c5530e56)) (q (w 0xf7c29945538bb2 0xb8c0bd45598216 0x47c2a149b385ca 0x1e843cf8932936b) (w 0x25c43d6893c936f 0xe4c12749b9936e 0x1864325438d871a 0x246c2bb891c8727)))) (q (q (q (w 0x15dc49749bb9252 0x24fa4dec93b125a 0x25624dfc57b0b06 0x26fe4df894b0af2) (w 0x233445f85771181 0x16044a149bf937e 0x15fc4a545818b06 0x23122c0c58112de)) (q (w 0x160446688bf0afa 0x270608485308b03 0x22024e1c89710a5 0x15e44a84881911a) (w 0x15d449f49c59286 0x20324e2c9c50afe 0x1c7c31749c7912e 0x24b434189349393))) (q (q (w 0x1a0c31d49cb920a 0xc5c18d8904939b 0x22e418a88bc939f 0x104433049d1939e) (w 0x2756208855693a7 0x15524ebc7530f29 0x1c6c3ca49d98bb6 0x14ba4eec53d13b7)) (q (w 0x13dc28e49df87ae 0x278e3a9879693c3 0xd324f2c4130265 0x42446d49e78ebe) (w 0xf5c29b49e991aa 0x27b6273861493d7 0x1e424f7c71d0f29 0x1f1c3f349f18d52))))) (q (q (q (q (w 0x1f9e36286f48f8f 0x1164409887110b1 0x41400749f3848e 0x123c24889dc93eb) (w 0x1246209800e891f 0x20524fbc34f0f19 0x18ba40ac2470f96 0x1d7c12749f98e42)) (q (w 0x27f6362879a93f7 0x27fe188831b1205 0x1fa2500c31b11a5 0x280e09387e98f96) (w 0x2462502c6af0f21 0x155a503c921038a 0x1a443c84a098e72 0x28362ed81329417))) (q (q (w 0x1c32507c7590f31 0x1c743cc4a118d52 0x28563ae85a89427 0x147250bc5cb0c15) (w 0x204c1234a198e46 0x286e24f86e29027 0x118250ec47b0e19 0x28862cb8a1f88f2)) (q (w 0x288e3098615093a 0x1c5a512c71d05e1 0x14fa513c6b1058a 0x4bc0074a299322) (w 0x10344a04a2b8272 0x42c4fa4a2d882e 0x28be0ed82f293eb 0x28c60838103001d)))) (q (q (q (w 0xbb2519c08702cd 0x6741d64a3586b2 0x1d4c3b74a378536 0x28ee157889c9473) (w 0x28862998a210a61 0x22ea51ec3591361 0x178a51fc31f0626 0x6640c8849d0b46)) (q (w 0x290e1ee863e9483 0x1cea522c50508c1 0x1c8c1774a478ec2 0x292e06d800e9493) (w 0x2222526c1a9116d 0x270e36a84591386 0x6a4527c3830755 0x294e037889894a3))) (q (q (w 0x1afa52ac8930f7d 0x295e31d863f04d6 0x7da52cc36d049d 0xd9c52c4a5b805a) (w 0x1c52a885494b3 0xe0436a4a5588b2 0x297e1a3876294bb 0x295a530c34b0ec5)) (q (w 0x224c42a4a6387d2 0x299e38c862c94cb 0x18f2534c6b50c75 0x76c3174a6b8d6a) (w 0x1f263e587c894db 0x18aa170c2e101d5 0x29be28c87cb8e3e 0x1e5a538c2e30e75)))))) (q (q (q (q (q (w 0x169c3b14a738daa 0x2042284a758e76 0x29e60ed822894ef 0x34628d80d102d1) (w 0x1cea53dc7530ed9 0x76c3184a7d8eba 0x24d41e3892c94ff 0x2a0e26185f69503)) (q (w 0x1c3c24a86b308c1 0x9943864a858e2a 0x15843a74a878e2a 0x1c3454386c09513) (w 0x10ec38a89569517 0xd641d6443b8aee 0x247c547c1af151b 0xa6c18c83131262))) (q (q (w 0xac41164a918e2a 0x24c454ac0711527 0x258c10883191216 0x10ca548c1ff1522) (w 0x2a4254bc0710986 0x15dc20f8941092a 0x1d3c32c8055129e 0x10ca548c6550e7a)) (q (w 0xfcc54b4a9980e2 0x24242bb89069537 0x26ec1ac83ad0562 0x1a6c3b74a9d8e92) (w 0x2a8626185f4953f 0x241254ec1af153a 0x1d2454e89bd152e 0x29044774a9d87e6)))) (q (q (q (w 0x29062f6819d0346 0xeb2551c11f02b9 0x2a9e38a8aa58536 0x14f427a8a610e75) (w 0x107c22f849d0336 0x29863b283f3084a 0x12542068aa71291 0x10ea553c6590caa)) (q (w 0xd64553841f154a 0x195402a87491376 0x1c4551443b8cb2 0x2a9e48188ed154b) (w 0x1c544898aa511f9 0x6bc5538a8f0536 0x2a942508a60954b 0x10ec212841f092a))) (q (q (w 0xc4c54e88d7035e 0x15418283090602 0x1d3c54883190cae 0x84432a86590e7a) (w 0x10ec54488da8877 0x10ee45a86550e7a 0x1462530c4c90be9 0x1a443b64a91878e)) (q (w 0x1c6c28d4a9d8c7a 0x2a9e1ac8770954b 0x91a554c7530b6a 0x1efc3e08aab901e) (w 0x1efc0034aad800e 0xc644984aaf8f82 0x2ace391851a9563 0xa1c1df4ab585e2))))) (q (q (q (q (w 0x1c446c428d851a 0x3e42da8ab4956f 0x57a55cc43b116a 0xc6449a4abb80e2) (w 0x2ae40e881db153a 0x195c32a877106b2 0x234c3a9843b0b6a 0x2a544ba443b8422)) (q (w 0x10c255cc90f126a 0x1a4c3b64abd878e 0x2b060388430957f 0x2352561c4ab0e29) (w 0x10ee21d8ac58626 0xfb2563c06b02b9 0x1c440188ac988e2 0x14245234acb8c7a))) (q (q (w 0x1aac1278461148f 0x2b2c31d4acd8d5a 0x144410b8301159a 0x2b3601881f69597) (w 0x18f431d831304be 0x1ed439e8acb0e0e 0x2b2e2f687650736 0x2b3e48d83c71245)) (q (w 0xfcc481891b1582 0x2242568c5b5154e 0x45c0ac4ad3902a 0x222444b87bc95ab) (w 0x2b4256bc6d5000e 0x196432a8acb0626 0x105c20887530cae 0x2b2e108843b116a)))) (q (q (q (w 0x93a568c46d0ed9 0x1eac493420d841a 0x1db449189190d26 0x16d428f4ad98b6a) (w 0x2b663a98ad901f2 0xf1c3d58abf1291 0x1d4c2da8ad91502 0x104447088b50876)) (q (w 0x74455a4a819596 0x2a763a980f9153a 0xca44938a971205 0x2a7448d89190f56) (w 0x195c32a83f31502 0x16d4208843b116a 0x11ec1f643299596 0xca618983289503))) (q (q (w 0x2a4c45882af044d 0x2a4c493422780e2 0xbba54ec0711232 0xd6407c8abf8e3a) (w 0x1c6c3b64aa7954e 0x1eac46b4acb8a36 0x2b6e0ce815e95b3 0x29c242ac85508b1)) (q (w 0x2a1c143824f0ebe 0xc41f64a878e2a 0x2b7e13381f695bb 0xfb423c879105ea) (w 0x89a570c63b0062 0x1e443878473018a 0x2b8e1e38ac0844f 0xa411386af12ea))))))) (q (q (q (q (q (q (w 0x2a540e881fb0046 0x2b8635a8ae0844f 0x244c15a84c90ded 0x8c0628227113e) (w 0x93c0fd828f050e 0x1abc3bf848308ea 0x1d7c0ff86910d76 0x1c3454188e4844f)) (q (w 0x7e2572c5ab08e6 0x2b943c882f504ce 0x1d742308ae1044e 0xfcc0d783010e76) (w 0x235a113c2310a22 0xc0439d4ae18632 0x23641138ae095cb 0x195439e874f0a8a))) (q (q (w 0x105c20886570cb2 0xac453c4227916a 0x2ba60d785f495cf 0x24b44828a971271) (w 0x2bb607c815e95d7 0x244a54ec071153a 0x236454e8aef9542 0x8c457581af0626)) (q (w 0x22d41f981ff0822 0x2bc6038822a953b 0x89c3d0879d1539 0x2a7654a88d8844f) (w 0x2ae2579ca9511a5 0x3e41784ab995c6 0x2bd60d788d695c7 0x229257bc0f911a9)))) (q (q (q (w 0xbf257cc4c30992 0x2bcc46b4afb85ae 0x2bf610888b503fe 0x2bfe038806d113d) (w 0x266a57ec31915f9 0x18f2580c7c10f7e 0x104446c4b038d6e 0x9843c84afd95fa)) (q (w 0x1abc542c473150a 0x1d743af8461049e 0x2a1c10b83010e76 0x25243ce874f0a8a) (w 0x195c32c86550e7a 0x2a1a582c4170822 0x244a542c6bb150a 0x93c5358a851572))) (q (q (w 0x1cec3ae875f08c2 0xfcc3a683190602 0x15439e89af03fe 0x104432b86590caa) (w 0x2ae2542c217082e 0x1e74489846114d6 0x14242a2874f0f42 0x18f455c4b0787e6)) (q (w 0xc04489873b0eee 0x7fc3a787a10f3a 0x151c2a48a849573 0x1cf41f98b071572) (w 0x105c32b865503fe 0x89c1088afd160a 0x1ee40034227916a 0x89c47447b98f76))))) (q (q (q (q (w 0x3e44d642278652 0x1eee08b85428653 0x237427b83f30a79 0xb8c1a64227844e) (w 0x2ae60768158950b 0xdba57ec577083d 0x1e241a08b0584de 0x2c1e39d85210f1a)) (q (w 0xa0c36a837d15a5 0x2362584c7950f32 0x15dc46d4b0b881a 0x57a587c41f161b) (w 0x1c4cd8b1181ea 0x91c40787c10f7e 0x1efe0d78a951376 0x10343df8aa1120d))) (q (q (w 0x1d7c1278251161e 0x48439d837d0702 0x150c27a84ff1322 0x7fc1f987490a7a) (w 0x14e43a782270cae 0x1cf402a83010626 0x1efe45a81af0caa 0x1f06497857715d5)) (q (w 0x22d41f986e50f7e 0x195410b874f044e 0x2a8c46847bf8e7a 0x2c1c0cd88d900e2) (w 0xc244728a870e62 0x203e0d783050602 0x244c54384f50a79 0x128424a849d101e)))) (q (q (q (w 0x17b41f98585083e 0x195c58680550a72 0xc4c3a78227116a 0x1efc39e86590caa) (w 0x23bc583819a901f 0x29045438aa30e62 0x107c2508495093a 0x241449c857700e2)) (q (w 0x1efc407892f137a 0xc4c18483050602 0x195c32c80550e92 0x1cf43a78227116a) (w 0x1efe10885390caa 0x2372407c22711b5 0x1d3c3df880f0ac2 0x8aa3dfc6550e7a))) (q (q (w 0xc643df499b83b6 0x17342e284608f7f 0x26ba520c52f1377 0x237420884170a06) (w 0x25024d7c0550612 0x24c44b1890b152a 0x2bae5798b0a950f 0x15420f821103fe)) (q (w 0x1e743d087c095e7 0x1f0457988e48f83 0x89c1f985610aee 0x22d43df880f0f3a) (w 0x2bac20f42278422 0x2a5c49647c18a72 0xfcc47287c1120a 0x2bd45608aee8f83)))))) (q (q (q (q (q (w 0x1cec3bc852f0782 0x26bc543854b11b2 0x1540ff83f30f82 0x203c3ce87a10cae) (w 0xc0410888b50f7e 0x11823e0c73d044e 0x1cec3ae877913be 0x103446e853d09ea)) (q (w 0x89c18087c10822 0x203c32b873d07e6 0xfa431f42278f7e 0x1c415889488f7f) (w 0xc400747c1875a 0x2a1e038815c935f 0x2bae137834306e5 0xbbc577c71d0ee1))) (q (q (w 0x2c1e11388e895e7 0x3b4585cabb11a5 0x236418485551442 0x104420b85610a06) (w 0x6bc108880f0e7a 0x178a510cae1116a 0x1dc22f1c49d0b42 0x1cc41eb852f0b56)) (q (w 0x28bc4704b0d8ea2 0x14bc07683dd161f 0x2c34230859b0a62 0x15420f88d30aee) (w 0x2342586c73106b2 0x3c55180dd0336 0x2364469802f00e2 0x2a8e02a853111ba)))) (q (q (q (w 0x14ba589c5ed0ba1 0xc241828b131546 0x178c398874d035e 0x128422f845b0bda) (w 0x2c1c5108b0d081a 0x89c407821115c2 0x1a443b745e3916a 0xd641d6829b0e22)) (q (w 0xe6c3da8753035e 0x22d424a85ed044e 0x2a8e58386550cb2 0x1cea586c0711335) (w 0x17ca589c50705ca 0x2a8c46a4b158b5e 0x2412551cae10626 0x10ec4744b178422))) (q (q (w 0x2bf2113c2271546 0x107a21dc74f1512 0x288602a82271442 0x1dce34887530ee5) (w 0x2c3a551c2b111c9 0x14dc076802d1486 0x3c1ef85f30b56 0x195c2f188d31626)) (q (w 0xd6445a81af063a 0x154113843b15c2 0x195439e8a210aee 0x89e5838ac5101e) (w 0x89a21dc07f0185 0xd3c1764227863e 0x203e566863a8bc7 0x324060847709dd))))) (q (q (q (q (w 0x288601481f68183 0x64a57ec41111b9 0x20341234b0781ba 0x2b4c36a480d912e) (w 0x2c662da88da95a7 0x1cea58dc5030aa9 0x1e621a4c34b0692 0xd743b7434b8706)) (q (w 0xa3c0584b1d8d36 0x2c8615783ac963f 0xdc61b8824b06ed 0x18321bbc6cd0f29) (w 0x1c6c28e4b238bb6 0x2c9e1e08536964b 0x1bba594c4950c19 0x140c2994b2b8d22))) (q (q (w 0x2cbe390862c965b 0x1c41164b3185e2 0x2cd638f864a9667 0x131c2194b378a82) (w 0x2cee05180c89673 0x200a59ec6c50f29 0x271e1048247138e 0xe66124824b0731)) (q (w 0x1cf4334861d0cc1 0x2d0619f8372967f 0x15425a1c5d90aa1 0x155a5a2c5090baa) (w 0x1d1c0a18b478a16 0x2d2e0a1800e9693 0x17fe2ad85ff0aad 0x18ac5a6c7190ed9)))) (q (q (q (w 0x1c403588a4969f 0x2d4e30c864c96a3 0x1b8241ec8971079 0x1b444f94b55893e) (w 0x1c7c3274b578d9e 0x2d6e30e865c96b3 0x1bba5aec6c50c95 0x1c643254b5f8d8a)) (q (w 0x172c26e861496c3 0x2d964d388ec96c7 0x184a5b3c4d70c25 0x1a4c3b74b698bb6) (w 0x2db6349863096d7 0x1bc5b7c4c70869 0x2dce051829896e3 0x18ba5bac55d1635))) (q (q (w 0x1b0c32d4b778782 0x2dee046844e96f3 0x19825bec6a90f15 0x4242994b7f8096) (w 0x2e0e1e084349703 0x2e1633d84e70e29 0x1a5c3c4830139 0x1d0c33047c98f92)) (q (w 0x10d25c4c61d0cce 0xfec2a04b8b80de 0x2e3e1fd8650971b 0xe925c8c415089d) (w 0xabc45843a58706 0xd0c39d4b938562 0x2e5e30c864e972b 0x1d443c74b9987f6)))))))) (q (q (q (q (q (q (q (w 0x1d4c1a54b9b8d22 0x2e7e12f82d4973b 0x2e8644c82b31195 0x7ea5d1c0a50951) (w 0x19c422741fb87ba 0x131c44c4ba589ce 0x2ea62e48530974f 0x2eae35583d90c75)) (q (w 0x2eb61b58365049d 0x19025bcc3f316f1 0x9341ba4baf8c3a 0xacc49c43758492) (w 0x18cc3c44bb19146 0x2e9620a8ba49767 0xf4c22c8a65107d 0x2ed6397864094cb))) (q (q (w 0x27ec3c64bb78f12 0x2676253899c9773 0x154a58fc04f163d 0x1cfc54445538aca) (w 0x2bae3bf8aea9513 0x1a5ddc11f132d 0x1ef400347c58f8a 0x1e3e180068f7b)) (q (w 0x91a3e1c80b048d 0x208c16e42479022 0xb7641282dc9017 0x1162408c85108b1) (w 0x215c22c482390a6 0x214642c8458904b 0x140222cc85b08b1 0x21d430d450190c6)))) (q (q (q (w 0x215e43c861a90a7 0x186a42cc8770c35 0x22543f0461b90e6 0x200644a88008fc3) (w 0x221a423c895108d 0x22543e1485b912a 0x204644a88108f87 0x186a280c8950a01)) (q (w 0x225c433461b912a 0x219e44b887c90c7 0x208a3dec8970f79 0x224c3ed4823912e) (w 0x1fee44987fa8fb7 0x20fa402c8931009 0x224c425483f9126 0x202e449880a9097))) (q (q (w 0x2102429c89310a5 0x22343ea4841911a 0x2076446881c8fab 0x1a42fc88d10bd) (w 0x22341234007911a 0x20964468824848f 0x1fba3e7c8710f9d 0x21c43fb47ef90e2)) (q (w 0x210e43888428fef 0x2182426c8711099 0x21c4436486190e2 0x1f1643887c490db) (w 0x20da428c87110a1 0x20e43ff48379072 0x1fc641c87f08fff 0x1f42404c8391011))))) (q (q (q (q (w 0x20e43ef47d19072 0x20be41c882e8fbf 0x2682410c8391041 0x76c598483988ba) (w 0x76c4fc82ec90e3 0x141c1ef800e90e7 0x21d62e485310a6e 0x2ab243bc35911d1)) (q (w 0x76443cc2db05b2 0x114243ec2f305de 0x221e273867b07ba 0x1982446cb2f05d9) (w 0x225610888938e8a 0x225e35e826f0f19 0x14c429b847b0e62 0xea24d0c5c91356))) (q (q (w 0x11b44f94b318706 0x2ef6316862f04ae 0x2efe48d83fb1249 0x13fc5e0c3fd155d) (w 0x24925e1c53f0a86 0xeaa5e2c9270d8a 0x225c3c44bc7856a 0x2f2626b860a912f)) (q (w 0x2f2e297847b112d 0xbb25e6c4c70ded 0xf0429a4bcf83b6 0x2dac38e8bce97a3) (w 0x2f56361879697a7 0x2f5e39787510cca 0xf425ecc1af1505 0x18ac40881dd1076)))) (q (q (q (w 0xac41d64bdb8c5a 0x2d365a6862c97bb 0x2f7e27d84f914a9 0x235a5f0c4c30869) (w 0x12fc2fb4be386d2 0x2f9e13586bc97cb 0x27ea5f4ca1905dd 0x27ee3c8878d04ca)) (q (w 0x2fae10082031559 0x93a5f6c6c30ddd 0x11625f7c2c7057e 0x1c925f8c4b3097e) (w 0x1f245f84bf38f26 0x2fde3ac879497eb 0x1cc42ab4bf997e2 0x2ff63758bf897f7))) (q (q (w 0x2fc43cb875b1029 0x1e325ffca0f0dd6 0x17c43cc85ab0ea2 0x1f0c41383629803) (w 0x12fc5ef851a9807 0x1652602c5ef0966 0x2fc427c875901a2 0x34612388150fda)) (q (w 0x19402e81551809 0x301600387e48fdb 0x3c401f8c078256 0x57c0ae822d01ee) (w 0x214444186a69813 0x303627c851a9817 0xf4a607cbf10be9 0x20fc06880f703ae)))))) (q (q (q (q (q (w 0x1d6c28d85190d9a 0x26443cd8855045e 0x12cc25f87ed0f32 0x283c0d185ef0986) (w 0x304608e87c881a3 0x57460480f701e2 0x188c3924c0982be 0x2b560ce8ad49827)) (q (w 0x17ca60ac5ad0a31 0x8241144c178b5a 0x1b1460dc6271833 0x1d4437783770e4a) (w 0xf4c3c8878d0d22 0x146c28e80d50b56 0x2f7c55780f102b2 0x302441f806500ba))) (q (q (w 0x130c60788551012 0x302660b84bf0966 0x1bdc60ec5ab1415 0x189c3924c1f8bee) (w 0x3c408c81589843 0x1e2c23f86bc9847 0xb1c15f875f13f6 0x30965ef851c858f)) (q (w 0x1bd434a86290d96 0x1740aa87ed0dee 0x1fb6114822d002a 0xc2c1bc80d11801) (w 0xb7c0a487ed03fe 0x24c449a88ef0e8e 0x307a068c1af0346 0x17b43db80d11812)))) (q (q (q (w 0x34618688db0dca 0x2f923f6c059045d 0xc3457a4c018b66 0x309e00387dc9813) (w 0x14c4614c5ab0be5 0x272615c55f0a06 0x7741e84c2d88fa 0x16fa617c62b0c5a)) (q (w 0x155a618c81110ca 0x524082810b0922 0x157c52788d11856 0x140c46c88d70e8e) (w 0x307e6048c1f0986 0x307a615c7510f31 0x34437285ed0f6e 0x277a068c8dd061a))) (q (q (w 0x18645ae4c1f8b9a 0x30ce31486f696bb 0x1c42618435045e 0xd3c1d688d6986b) (w 0x346068836915ea 0x1bb45cdcb9b0f29 0x30e620888e2986f 0x30ee03883c70869)) (q (w 0x20dc61ec75b0711 0x310618688d6987f 0xe143cc4c438562 0x17408e815c988b) (w 0x34662180d0988f 0x2052621c10102b5 0x2ff45ff87950676 0x23ba19dc5f50dd6))))) (q (q (q (q (w 0xa8419d4bfd8292 0x30e446c433b8552 0x30e636286ec97ff 0x29ea4f2c14713c9) (w 0x1d4c5b54c498b6a 0x31263498c489897 0xc3449e8935125e 0x209c1af4c4d8562)) (q (w 0xcdc40a8bf0989f 0x1dd43b685f70eaa 0x1a4c2da8b4c98a3 0x31360688c4c98a7) (w 0x1d5419b8811189d 0x1dd43b684b3097e 0x314c34981d70dee 0xb9c47083378b6a))) (q (q (w 0x313406888e90736 0x1c643aa8bda989f 0x3156198898a97b7 0x7fc11481d706be) (w 0x25543a184110cca 0x20ec61786170c32 0x16bc5f88811105e 0x1b0c5ed8b6b0eda)) (q (w 0x1bbc49f84b3097e 0x254c3498c350dee 0xb9c1cd8c4f12b6 0x24d2627cc4d01a2) (w 0x314262bc1af066e 0x75c37783ab0506 0x16d46298693066e 0xb9c4748c5711c2)))) (q (q (q (w 0x314e2d78c0e866f 0xd6c141881518a2 0xeb41d586ef06a6 0x254c4978693035e) (w 0x3134627833712b6 0x157c298433781a2 0xcee604833a989b 0x8bc318806507a1)) (q (w 0x314662a8814989f 0x91414183ab06bd 0x20ec62781d718a2 0x17bc6078811105e) (w 0x2f6c5b5876d0b5e 0x1bdc37784b3097e 0x4ca1afc693186a 0x1d5c3b84bdb8bc2))) (q (q (w 0x23a41af88e0981f 0x34419b85110676 0x29ea068c8dd05ce 0x52c5a543378d26) (w 0x9e413d87968677 0x9e413d879a86bf 0x2f563a88bd49697 0x30d63cb86c30e25)) (q (w 0x8aa628c2df05f9 0x315602e815d007e 0x133462bc82310b9 0x316e15788d698b3) (w 0x206262ecc090be5 0x11a415d86a510ce 0x21ec3524c5f84ae 0xf1c46c4c619022))))))) (q (q (q (q (q (q (w 0x319612b8c6098c7 0x1864633c6d50f29 0x90c1298bbd0e32 0x208c40c88890576) (w 0x31ae3e1881698d3 0x6c3184c6d8576 0x31c6186893c98df 0x1e2c5eacbd50e25)) (q (w 0x1d0c208855098e7 0x31de12b86a498eb 0x211263cc40b08c1 0x31ee00d83d10f92) (w 0x31f6281855f0aa9 0x57a5b9c39716e5 0x74457d4c7f8036 0x4ac1e58c0495f7))) (q (q (w 0x57c0678c550c62 0x2aaa602c07102ba 0x1162640c3391016 0x18643924c839042) (w 0x29ba643c6d5190b 0x2d3a537c69f079a 0x207a34fc69f08ca 0x309c0804b4f9086)) (q (w 0x3226020864e984f 0x322e13d827716a5 0x323603280f702bd 0x31fa647c6190c59) (w 0xfc6444c7f80ca 0x3246557881a9913 0x18aa649c46507a1 0x8245784c958c32)))) (q (q (q (w 0x31be0ee8c6e95e3 0x115622b84550999 0x325e235846f0c61 0x2abc43580f10b7d) (w 0x1e5a64cc855104a 0x34c2804c9b8712 0x321a069c5150b22 0x1e643ca8c810916)) (q (w 0x1d6c067885b01a6 0x31b40ae815f102e 0xb9c12982250576 0x2bc464945159696) (w 0x22442d6883d1012 0x122c36a8c691112 0x18c438c8c7f0f2a 0x145462a8c8f0c5a))) (q (q (w 0x17d42338b4b18be 0x20f62818c4c8a2b 0x302428a830d18b5 0x18aa28ac0d118ba) (w 0xe32578cc2f0a2e 0x1ccc3c64c2f8d62 0x319262dc2fd189b 0x22245394c5f88de)) (q (w 0x1c644f9882306fa 0x222664b862d191e 0x29ce63b88151109 0x1e52634c5ad0201) (w 0x12b42458af10e32 0x1f744228c6913e6 0xdf45398247102a 0x33c628834f0752))))) (q (q (q (q (w 0x7740ae815f01da 0xa7417381d1044a 0x6bc2fa8467054a 0x317c1be8a0e95e3) (w 0x1c645844c5f94e6 0x317e62f862d191e 0xdf438c8a730c59 0x317c245879b0f2a)) (q (w 0x3442fa8af108ce 0xa9414e81af18ba 0x1d6c3cc45158a2a 0x11bc3154af186fa) (w 0x31a6208865a98bf 0x14d263bc6191911 0x1a443c44c878a06 0x34c06b815a993b))) (q (q (w 0x1dbc31287250a02 0x205c63683390662 0x16d40d682bb1316 0x94c3a9835f0b5e) (w 0x2ec25a8c66993f 0x1f5440e80950576 0x31dc3ec87dd10b6 0x33c6138101007a)) (q (w 0x77464f815d02be 0x16dc2da8253044a 0x262a01ec75306be 0x20343e3812b070a) (w 0x18641048803100e 0x31fc637862f04ae 0x5740af80cf184e 0x31543a9835f0456)))) (q (q (q (w 0x17d424587948177 0x1a8412a876e8fab 0xaec03580ba8fbb 0x30243ea8811102e) (w 0x16dc2da82e7007a 0x1d4c3ee835f0b5e 0x40440887d8807b 0x7740ae815f019e)) (q (w 0xdf41d440bb844a 0x22244f9876b044b 0xf40d787d50176 0x16bc2db85b505ce) (w 0xf63a987dd06be 0x10ca05dc6250e49 0x299c3ee4625895a 0xf428a47dd8d42))) (q (q (w 0xf647080d118ba 0x8aa068c2170615 0x35c28d45158032 0x1f544f9481d81e2) (w 0xeb41d5833110b7 0xeb41ad83ab0702 0xeb42db85af0ed2 0xeb41988c029113)) (q (w 0x20244224a678756 0x323c627cc4f0412 0x8a464b8c55180a 0xeb453381d704ba) (w 0x774032822e94cf 0x323c0388c4e980b 0x974114822f192e 0x299c6238c0303ae)))))) (q (q (q (q (q (w 0x299e1d683ab0662 0x313e281855f13a9 0x299c62ec3810755 0x208a444c2e71112) (w 0x315410488030faa 0x8a4647862d0e32 0xcc460181d704ba 0xb9c2d685b30b6a)) (q (w 0x22241d683ab0702 0xc2a01ecc41007a 0x302401e48898436 0x299e1bc8798807b) (w 0x1b5262ac1490615 0xb2c3894c679116 0xf601e85f298df 0x174263fc75b0f2d))) (q (q (w 0x31ba64fc53308f2 0x302401e4c6f8d86 0x45c0ff830a807b 0x1194234898e9813) (w 0x311c6118a549943 0x1a8a651cc8d182e 0x1b52652c8511106 0xf44704ca79122)) (q (w 0x311c6118aac807b 0x16d42f94ca9991a 0xefc61787169957 0x8961a98224985f) (w 0x32b614e82a51025 0x32be36c82170cb9 0x32c63a3833b0aa9 0x1d1c209814b0aad)))) (q (q (q (w 0x32d657889f29967 0x93a65bc4f90a31 0xf2c2184cb9872a 0x32f630c862e9977) (w 0x118265fc88f0da9 0x6ec1df4cc18eba 0x6ec6174cc385a2 0x30be3d282d109d6)) (q (w 0x31d62af850318e9 0x113a662c6c30f29 0x33263388cc78822 0x332e26984df08c1) (w 0x14c4299847907dd 0x333e22f85d0999b 0x1e2a668c75f0f15 0x93c52c8cd38d62))) (q (q (w 0x308c6468aae99ab 0xf042184c23988e 0xf6189803c988f 0x287e2988a1f0a65) (w 0x198a66bc4ad0be9 0x3052516c6d7145a 0x12e42fb4c1589f2 0x15842984cd98b66)) (q (w 0x3b40af4cdb8a06 0x130626085f699bb 0x337e16482c1049d 0x338608b83f30ab5) (w 0x338e2ad87350cc1 0x18aa672c4c311c9 0x140c2ac4ce788ca 0x33ae1ed845099d3))))) (q (q (q (q (w 0x111a676c7550ed9 0x111a677c44f004a 0xe0c3cd4cf187e2 0x33d6082853299e7) (w 0x2041ed84e10891 0x33de3a9899e89c3 0x3a67cc59b0ec5 0x8843774cfb9692)) (q (w 0x4ca67ec62d16a6 0x3a67fc4130296 0x14b417e4d018a16 0x18643628cfc8a5b) (w 0x340e24c86e099fb 0x1012682c47b07dd 0x210c4414d078086 0x342e3518d0987a6))) (q (q (w 0x343624584890c95 0xfcc2174d0f8bea 0x32400f80c69a23 0xaae15583ac9a27) (w 0x1a8a68ac3590edd 0x49a68bc7c310f6 0x17d2003c0070fca 0x27268cc1ad098a)) (q (w 0x7e06380c9003e 0x177468dc4d10c25 0x64c14980b09a3b 0x1b144eb4293832a) (w 0x9c240809c9a3f 0x348606180c904c6 0x1bba691c49d0845 0x1ec0074d258d26)))) (q (q (q (w 0x34a62088b489a4f 0x14da695c7a30f11 0x1aa43c44d2d8b92 0x34c602584209a5f) (w 0x34ce2aa85570bb2 0x34d62b4813713b1 0x1c5a5bfc04916fd 0x1a443154d378d56)) (q (w 0x34ee09e85549a73 0x15414886590439 0x155424e84209a7b 0x1b1c1fb864a9a7f) (w 0x7ee1ef81fa9a83 0x350e3dc883b07a5 0x27ca6a2c6b70f1d 0x1e6424686cd0eb6))) (q (q (w 0x6626a3c53d0f36 0x2d644c240b18162 0x1ab40f8863c96b3 0x196c113865c9a93) (w 0x35360d485f49a97 0x18ea6a7c61d0c79 0x3a6a8c6690c3a 0x155a6a9c13f028a)) (q (w 0x7ec29b4d558a06 0x2cfa6abc57703f7 0x18746a54d598436 0x1e526adc73d0cd2) (w 0x4843e44d5d8d96 0x11645e18d5f8236 0x123c2494d6190aa 0x124e36583f5091f))))))))) (q (q (q (q (q (q (q (q (w 0x14ba6b1c5030a5d 0x7ea6b2c57107ba 0x1b45b741fb8ae2 0x359e143821c96df) (w 0x1c5a6b4c5c90f21 0x1b459c4d6b89ce 0x35b60a58d549673 0x18326b7c5b71505)) (q (w 0x1764268860b077a 0x35c62738612877b 0x187439d4d738aca 0x35de1ac8bd29aeb) (w 0x35e6297802f0a61 0x5626bdc61d0841 0x15d44e04d7d835e 0x139c2b2860a9383))) (q (q (w 0x1e8c27686109aff 0x360e206865a9b03 0x31a2594c5d91651 0x12ac2174d858e86) (w 0x184c24d81989b0f 0x362e13581f69b13 0x14ca4eac74313a9 0x10442264d8d87ba)) (q (w 0x33c66778cf09b1f 0x35ac27385650d5e 0x364e04d80329b23 0x36562aa849d0aad) (w 0x365e39f85610aa9 0x27620dbc1b71465 0x1cf43a749d98ace 0x2ea26cdc6751b33)))) (q (q (q (w 0x11e42994d9d8ae6 0x327c2984d9f8a62 0x36860d485f2993f 0x1d3a6d1c2af0755) (w 0x36626d2c73d0cde 0x14c2aa4da78cd2 0x10640994da98aa2 0x36a26d6c1471b57)) (q (w 0x36be39f85030ac2 0x1d3a6d8c4a30dc1 0x36ce39f85670f52 0x18f26dac6a90c79) (w 0x11ec3c44db785ea 0x1cac319874e9b73 0xfba6ddc9ab1a5a 0x307a6dec6a90d5e))) (q (q (w 0x156a6dfc5030abe 0x167429844198832 0x68c2f94dc18b4a 0x371620a844c9b87) (w 0x5da6e3c7310f19 0x27926e4c5a30bb6 0x6841d449e58bb6 0x373616687169b97)) (q (w 0x4246e7c3dd0a6d 0x33463548cd09ba3 0x36ae2ec813b1b55 0x36326e9c2710d7d) (w 0x175450a4dd58a0e 0x375e3988788942b 0x376623884750a5e 0x376e3a184110cc5))))) (q (q (q (q (w 0x2a7a6eec1b90bd5 0x9bc35f4a9f86b6 0x378615886f49bbf 0xea26f1c50b13a9) (w 0xf742234de5869e 0x102c269867b1bcf 0x37ae0e886429bd3 0x11226f6c6db0e1d)) (q (w 0x4ec099807b092e 0x37c603d81669bdf 0x358a6e8c5791ba1 0xde41854d6387ba) (w 0x37d628485549be7 0x1b8a6fbc7350c75 0x362c31d4df98516 0x11426c5c7350c7e))) (q (q (w 0x40c6ea4dfb89ce 0x1e3c34886f69bfb 0x38060d883ac9bff 0xc2a701c7a313e1) (w 0x165c2f34e058e8e 0x38262e4852e9c0f 0x1e3a58dc7471635 0x20141044e0b8b56)) (q (w 0x383e13481f69c1b 0x1122708c3590751 0x11ec1f84e138102 0x34021f8c44719de) (w 0x1d0c0998555083a 0x385e14586e09c2b 0x108a70cc4f70a81 0x111c228849f0096)))) (q (q (q (w 0x313e3a18c4e9c37 0x1d3a538c74514e1 0x99c5664e1d8ae6 0x387e31e8acd8c76) (w 0x1aa44f887890e5e 0xa041024e218f3a 0x2252711c64b0c9e 0x13545d148958c3a)) (q (w 0x38960a985f49747 0x6bc5264e278866 0x3cc07d87c8949b 0x141c08282e09c53) (w 0x76c1ac86a69c57 0x2c1e06d8b069c5b 0x28562e185091429 0xe5452c8d45049d))) (q (q (w 0xd140bd4d45872e 0x134426e84609c5f 0x9bc19f824e9c63 0xbba719c78d0f12) (w 0x38bc0c9487990f2 0x38de1ae87709c6b 0xbcc16d801d000d 0x4ca71cc51705de)) (q (w 0x190271dc13d0ad2 0x19b444a4e3d8d72 0x277e2e389de912b 0x1dd271fc25b1a2d) (w 0x39061ae82ed04b6 0x28a2721c489080d 0x16ac4d84e458706 0x33a62af8ce89c8f)))))) (q (q (q (q (q (w 0x14d2724c11f1c89 0x85c5ad4b7796ee 0x392e348862c96b7 0x223a726c9db0a7d) (w 0x1f5436a84cd10c2 0x17d42f984670f2a 0x1ac0af4e4f835e 0x394e035822a9ca3)) (q (w 0x363272ac1f11605 0x1ca72bc5030abe 0xd3c3c74e598fa2 0x1b8272ec6911cb7) (w 0x18746344e5f894e 0x3986236842e98d3 0x150a731c5b51359 0xf7429a4e65829e))) (q (q (w 0x39a641b84589ccf 0x27b2735c57d0e9d 0xd3c5054e6d8afe 0xf4c420882a9417) (w 0x149c6a8482b86c2 0x39c639885349cdf 0x2ea2593c0ed164d 0x371e2ba85c91b8e)) (q (w 0x1c92739c4970c29 0x119c2df4e758eb2 0x39e60d785f29cef 0x39ee27385710c29) (w 0x1f54244871b0a79 0x2d6e3a28b5a9cfb 0x28e273fc4ab0be9 0xd3c60e4e8186b2)))) (q (q (q (w 0x4c60988de29d07 0x378e35784e30e2d 0x184a742c56d13a9 0x2ea2743c1c309da) (w 0x374a744c5030aba 0x140c6cb4dd38906 0x27962b289e49b2f 0x37f26b1c55f1ac5)) (q (w 0x15b40984dfd8af2 0x221e2b888868263 0x37626a5c73d1a95 0x1cfc4ec4dd988e6) (w 0x3a2e39e8d7493b3 0x37a26b6c7471ad9 0x171441c4de98abe 0x21d62b888749073))) (q (q (w 0xef2537c5b914dd 0x96471643bd8aca 0x2f5e3938bd69c5b 0x333a3eec2530fb9) (w 0x1e8c6c84ccf88b6 0x24400480929b23 0x44400581148123 0x179422f85e88127)) (q (w 0x197c39486628223 0x179633c8e20822b 0x32822f4c4670d3d 0x12bc249465f8b72) (w 0x198e06d8b468927 0x1a7e2d685b308b1 0x22fa536c61914d9 0x29fa529cb5114a6))))) (q (q (q (q (w 0x2d1e4398a911d06 0xbc2650c8570e49 0x1741154e2183c6 0xb2c38b4e838406) (w 0x1e242d5851a9d1b 0x3a4623d87909d1f 0x56a561c6c31585 0x13a430a4e9380e2)) (q (w 0x3a5e23c8adc9d2b 0x46c2a04e998c7a 0x204a74dc3fb09fe 0xb643ca87c50d9a) (w 0x18a4178871d05b6 0x18dc1f74e9d8d2e 0x1dd274fcd9f0062 0xfec32547758d26))) (q (q (w 0x1e42751c6191d43 0x182a752c6b106da 0x31ea753c4e70ae2 0x3aa60af815d019e) (w 0x44a755c11b0a7d 0x2952756c00d0012 0x14f408d8eaf8802 0x1a543154eb1931a)) (q (w 0x14c2759c71f078a 0x3ad64fa85350872 0x3ade2dc8ad10a31 0x3f63dc87d901f9) (w 0x14fa75cc25303cd 0x69c44d4ebb8e3e 0x96c3524ebd91a2 0x183a75fc62f0c56)))) (q (q (q (w 0x16442f84e739ce6 0x9dc14086f49d83 0x3b1638d8d5c9d87 0x21c2763c55d1c11) (w 0x6ac1554ec981f2 0x11c02581328557 0x176c0a08e149d97 0x10445a24ecd8016)) (q (w 0xf7c7094ecf8e86 0x3b460de81929c27 0x14fa769c11f1c99 0x213c2034ed5823e) (w 0xb644ca4ed78f92 0x139426c8460932b 0x225c35b878889cb 0x3b6e39a85349db3))) (q (q (w 0x47c76ec1a102b9 0x17d423385f29dbf 0x1cfc3ce874e9dc3 0x3b9625689f29dc7) (w 0x25926e5c3831b95 0x230a773c8cd0ac6 0x3b9e77385610af6 0x15be4a7856f1181)) (q (w 0x3ba636586cf12f5 0xbba775c1170a7d 0x20944354eed9426 0x19ac6344eef9cee) (w 0xe0c0d483a898d3 0x12341fe8ad69de3 0x15ba56bc9850a7a 0x19722b7c7491dce))))))) (q (q (q (q (q (q (w 0x3b9e30e82110cda 0x3bce4af81db1215 0x9a438884a70189 0x97c3884ef58d62) (w 0x1ee43e64ef784d6 0x1f143fe47cd80ea 0x20141024ef983ca 0x130c37a4efb9556)) (q (w 0x12b41fa842e9dfb 0x1d1c0a185549dff 0x1aa438b4f018a16 0x3a4623c8e909e07) (w 0x1e2c3c8875d0b9d 0x3c1e0ed82f09e0b 0x22fa784c7330f11 0x23425d3c8cb174e))) (q (q (w 0x3e446d4f0b833e 0x3a42d2817a9e1b 0x4ec76581669e1f 0x2c6e09e8b1a9d97) (w 0x3c4640888650b75 0xbb417780191df1 0x9bc13283be9df3 0x3c561fa853c9e27)) (q (w 0x68478bc11f02b1 0x924126836e9e33 0x3c760f082ec9e37 0x3f2519c56d1465) (w 0xf0c52a40fd819e 0x3c862bc85369e3f 0x1122791c3df020e 0x3c961ef85370042)))) (q (q (q (w 0x3b9a793c1db1569 0x76c1174f298e8a 0x215442584069e57 0x3cbe0d685f69e5b) (w 0x56a798c19f02b9 0x1a6c4f94f3381f2 0x3cde0778c7a9e6b 0x2e0a79cc1c70c29)) (q (w 0xfcc3dd4f3b80e2 0x1d1433287bb8616 0x203e407863c9e7b 0x293a79fc4ff0e49) (w 0x15f420f4f418342 0x140c7634f438ace 0x17242818d789d8f 0x96412e862c9e8b))) (q (q (w 0x3d2614189f29e8f 0x2faa7a5c9911309 0x2a9a7a6c2d905b6 0x6bc1d54f4f8b6a) (w 0x2d661fd8b589ea3 0x1db27a9c7fb1555 0x8ba7aac7550b62 0x34c40b34f5780e2)) (q (w 0x1542104f598aae 0x3d7617583ac9eb7 0x201a7afc1db191d 0x16bc5ab4f618f8a) (w 0x3d960e882f29ec7 0x2d72110c2210c99 0x1c7c7504f6787f6 0x130c2f84f69930a))))) (q (q (q (q (w 0x3db607c8be89ed7 0x3dbe34b869513e5 0x108279bc0f91e6d 0xf1c28e4f7180a2) (w 0x3dd607a8e209ee7 0xbb27bbc0ef14a9 0x1b3c3ca4f7985b2 0x3df607a83d09ef7)) (q (w 0x3dfe07c83c717d1 0x3e062ed855d0c19 0x32da7c1c7dd1559 0x14f265bc3c70b62) (w 0x3e1e1fd8f8589fa 0x8aa7c4c2db180d 0xa941174f8b8c92 0x315c2674f8d83ae))) (q (q (w 0x46c078815a98af 0x7741e7862e9f1f 0x80c2018b969f23 0x10d423585f69f27) (w 0x17c6484f958972 0x31fa648c2b900ce 0x15945914f9786fa 0x1224762853c9647)) (q (w 0x27cc19889e29f33 0x3e7603884349f37 0xe9a7cfc27d0459 0x314c2f94fa18562) (w 0x1d5c1aa876e98a7 0x1a9a7d2c9f31f47 0x1b345554fa788d2 0x3eae15683a69f53)))) (q (q (q (w 0x3eb637a82570dd9 0x16f2708c1af1c21 0x11ac7d7c82510d6 0xe041be88129f63) (w 0x3ed627b8eb69f67 0x21f27dbc4c71d85 0x59a7dcc2f303a6 0x123422c4fbb80ee)) (q (w 0x3efe0ff86509f7b 0x3b927e0c4ed0e25 0x283c152829d1dc2 0xe0c52881a91a9a) (w 0x3f0e38c864c9dcb 0x27ca7e2c6c5167a 0x209c1b04fc78916 0x16dc2604fc98f86))) (q (q (w 0x9f4141864c8983 0x3f3625584489f97 0x27227e7c25d0ded 0x6c46d149c9878e) (w 0x3f4e2da89b09fa3 0x2aba7eac0510325 0x123437a4fd781f6 0x212472184071fb3)) (q (w 0x14f408d81210f7a 0x56a7edc4f7131a 0x8b27eec05d0242 0x101c01d8fdf8086) (w 0x21246af85411fc3 0x2f1a7f1c82308b2 0x30147ed4bc78356 0x3f27f2c2b10c8a)))))) (q (q (q (q (q (w 0x13dc4c6853d0082 0x4c0ee822e9fcf 0xb9c1588fe51fce 0x1c943668c1a9fcb) (w 0x202406a875917ee 0x212442787bd1046 0x3f6260dc0411fc2 0x3f6629e8c1b1f32)) (q (w 0xf3c28d846b131a 0x3f9e15884f70a3a 0x3f9a7f4c01d045d 0x234c47086451fca) (w 0x1f147d94fe5884a 0x3f967f288e49fcf 0x9f419882591025 0xeb4116822f0f8a))) (q (q (w 0x53c0a881210756 0x1f2420185409fd7 0x3ecc3cd4fed9abe 0xe9a7f7c3d31086) (w 0x3fc616e83390666 0x146219ec33d0b29 0x204a62fc3cd18be 0xa7415287c515e2)) (q (w 0x164c3924ff39f26 0x21bc7f885bd1feb 0x26327f8cfed0f8a 0xb9c7f88ff78236) (w 0x14741e7851b08d6 0x3fc67c9861909ee 0x2d5a7fcc4f71d61 0x3fee5a9822903ae)))) (q (q (q (w 0x3fc47c985b11ff1 0x14741e7851b08d6 0x12344eb4ff189ee 0x3fca7ffc53d1ffb) (w 0x13dc28e83cf1fee 0x3fc67f888e29fe7 0x32425080a10845 0x3fcc4714ff78896)) (q (w 0x13dc29e4ff19fe2 0x112c2738586a003 0x115c2de5003889a 0x8a27f0cfe1200b) (w 0x21bc7f0500784fa 0x357c4c64fe1909e 0x147423590011fc2 0x3f8a7f0c4f70a36))) (q (q (w 0x11ac7f085b11ffe 0x14741e783c70a36 0x101a7f0c64509ee 0x213c43785bd08ae) (w 0x1640ad81211abe 0x53429c83f32006 0xf0428887492002 0xf3c1e3851b08d6)) (q (w 0x19c432284f70a3a 0x8ac314876e9fc7 0x200c40982090eae 0x4841d187bd0f8a) (w 0xf3c7c7815b02be 0x1c927c7c29d054a 0x1dbc1d486230672 0x1f14409875706a6))))) (q (q (q (q (w 0xfcc2a0811b02a6 0x3e3c02c805d2006 0x14443a486711fc6 0xf3c1e0814d0a72) (w 0xa9432284f70a3a 0x3fc47f08fe5053a 0x318c28e46238c42 0x393a311c62309ee)) (q (w 0x9047a387190c32 0x3d441d6833106c6 0x390c29e4363835e 0xd8c7f985f518c7) (w 0x1ac28d85b5078e 0x20b46af884f02be 0x564090811b0f8a 0x13dc28e83cf035e))) (q (q (w 0x3f6c4c3869e86c7 0x5646af83630562 0xf3c1e3851b035e 0xb9c31184f70a3a) (w 0x1d543b8436391a6 0x32b2727c5b10c47 0x4843e28feb15e2 0x3c407b898d1f1f)) (q (w 0x32dc203436386c6 0x3f6e3e4884f08b2 0x234a7f0c6a10edd 0xce4509436386c6) (w 0x146c2c9872505ba 0x18644c6811b05ce 0x2bec3924fe389ee 0x3b428b85930c5e)))) (q (q (q (w 0x1c7419e82dc95f7 0x2f8c57d8e75067b 0x1c9257dc4f705ce 0x23a42d88755067a) (w 0x1f147fc8fe315f6 0x13dc30c8f9118be 0x48408d836305ce 0x2d2c7cf433d931a)) (q (w 0x17d43ad838902a6 0x1d942de87950f36 0x146c235811f06c6 0x1ef44188d5f10de) (w 0x3b5c246848908ae 0x48428e83c7079e 0x14f419e898d0236 0x275c638475589ee))) (q (q (w 0xf3c76b848d0eaa 0x14f41b1851d078e 0x2634090811b09ee 0x9dc1044755867a) (w 0x314257dc22b045e 0x744076836317c6 0x3dc3de880315f6 0xcf43aa81510236)) (q (w 0x3f6a73ac98d0242 0x39d46388a6f1ffa 0x48419e875501ee 0x13dc4c6853d0236) (w 0x357c34f433d86c6 0x1d56021822a86c7 0x3eba19ec33d11a5 0x1e6a638c76517ee)))))))) (q (q (q (q (q (q (q (w 0x31c434f8795187e 0x7411582010c92 0xfec2008d43002e 0x11ac29e81210236) (w 0x47c27b851b0a3a 0x90c16e4c71931a 0x164c57d872503ce 0xfd46b088030ffa)) (q (w 0x1ef43e2885700e2 0x48408d8d5f1a86 0x198273ac46b0a7a 0x24b4115866b03fe) (w 0x39d41e48017003a 0xfcc49b87450c3a 0x3f6e49a84f70a7a 0x13dc28d851d18e2))) (q (q (w 0x1e52638c2e7131a 0x3f963c78fe38ea2 0x3c0e33d87a31e05 0x192463889d71279) (w 0x350c00b801d0456 0x46c1738fdb07f6 0x11ac29e898d0242 0x31c627b851b0a3a)) (q (w 0x19247edc3a10f35 0x74646822b045e 0x11ac1fd8d43002e 0x3fc63ab876e9fd7) (w 0x101c40684570b7a 0x218c433884d0d46 0x200c40382b1054a 0x8bc0d783a304ee)))) (q (q (q (w 0x74646822b15f6 0x3fac73a83c9002e 0x146c28e846b18e2 0x46c27b853d05ce) (w 0x822433c98d0242 0x3ae40f3822d0482 0x46c7c74c7195f6 0xcf443380f711ae)) (q (w 0xfec6a1433d931a 0x14f4090811b1cea 0xc3419e486788d6 0x39d60fa800e867b) (w 0x1f1440187fd18e1 0x3ae41164f8f8f7a 0x9641174eb98456 0xcf619e88d29fd7))) (q (q (w 0x3fce00b84291a85 0x29e27fcc01702bd 0x1dac17950018c92 0x402e7fe8458a013) (w 0x9547e4500d8b62 0x403e57182f305b2 0xcb2808c6490f35 0x404e3a4814d067a)) (q (w 0xbcc12e82d906c1 0x235476481db15c6 0x46c3e2882d0736 0x2f2764c98d0242) (w 0x204c14f822d04fe 0x6d42c9872505b2 0x2bec0e985bd012a 0x57c1fd842710b2))))) (q (q (q (q (w 0x3b244338ff31a86 0x21bc3e2839b023e 0x1ef440187f31abe 0x14f408d87b90fa6) (w 0x1474235898d0242 0x402a04ac4f70a36 0x147404a85b108d6 0x14f44c68d5f0a36)) (q (w 0xa0c1c4409589ee 0x25657b8094817b 0x9fe1cd900f11a9 0x1f4e4eb864915f5) (w 0x13dc29e900d1012 0x12344f948678456 0x10044f94ec993ae 0x9dc433827ea017))) (q (q (w 0x11ac00e822b045e 0x3dc032851b0a3a 0x26340909013012a 0xb7204ac33d09ee) (w 0x389457d427f8f8a 0x1a7c4018eb10912 0xf3c0ed8d5f0f7a 0x14f44c681210236)) (q (w 0x146c2d985ad0a3a 0x116216ec4f701f2 0x46c6af8d4307ea 0x9dc7e448678242) (w 0x8ac11782d904aa 0x219c00e8ae305e6 0xb747f9815f035e 0x14742d685b30b6a)))) (q (q (q (w 0x48446a80f90a36 0x13dc4c6853d0236 0xbca04ac33d012a 0x3ef216ec35703c2) (w 0x3ecc3cc879b0b26 0x357c433c7c5067b 0x11ac07c83cf05ba 0x234a712c1210236)) (q (w 0xa341854095812a 0x1e341df872713f6 0xa0c764428d8f4e 0xd74764c9d71316) (w 0x3f6436a4fbd8b62 0x101c426888f195a 0x1c06a87250c32 0x1e645fb834b0702))) (q (q (w 0x115c29e804115e2 0x25427b859311ae 0xf1c1e7846b131a 0x3f861ad8fe0a01b) (w 0x32b410481d70451 0xcf65788807067a 0x3f62807c7a31cd9 0x32142034fd98562)) (q (w 0x21543e4884b01aa 0x275c3a9848d08b2 0x6e48074c858082 0xe0c7ec88ed124e) (w 0x3ebc24684010f36 0x248456789191256 0x403445a8c850622 0x146c23585ab012a)))))) (q (q (q (q (q (w 0xf3c310898d0a7a 0x3f6627b851d078e 0x403633884e7088d 0x306a809c30d1175) (w 0x263437a848d0d8a 0xf1c1e784f70a7a 0x12ac27488a10566 0x403c3d389270c2a)) (q (w 0x2b3c4958a070afe 0x25480983211242 0x3212495c39b0c42 0x26347ec892b0b62) (w 0x146c23585ab0a7a 0x13dc28e83c7079e 0x101c32387249257 0x306e22b859317ee))) (q (q (w 0x20fc42388690b7a 0x350c1e980d51076 0x321629e804108d6 0x1c9475c87ff10ad) (w 0x1c33280d503fe 0x164c5fb834b0d86 0x1fe44028c709fb3 0x3f64807c81110aa)) (q (w 0xfec464861d0e8a 0x11ac64283f50852 0x231c29e804107e6 0x1c5a7ecc98d09ee) (w 0x3c0a80ac6a90cf6 0xac444c88cb09d2 0x22fc117829b055e 0x3f641e48017003a)))) (q (q (q (w 0x3c0e46388c5119e 0x202411486490411 0x12343b7845904b6 0x1d4c12082a506b6) (w 0x3c0c2d88ec913ae 0x14f4020846b15e2 0x31c2781c98d09ee 0xfec8074fd99012)) (q (w 0x147280bc3f50852 0x3c0e27b851b1e06 0x299421483fb18e1 0x406622c88090ffe) (w 0x5c00e8f8b1e59 0x275c24690190792 0x404c45e4f8b8b62 0x1fe47ec4f039e06))) (q (q (w 0x1c947ecc61b10ae 0x321406a842907f6 0x14f4020834b000e 0x164c80b8c84a027) (w 0x14f4020846b2026 0x321627b898d11ae 0x402a809c3111231 0x2aac40582091836)) (q (w 0x32b4426880d1006 0x9dc8098af1054a 0x5c00e822f0456 0x11ac64280030792) (w 0x263427b853d0082 0x14f4020846b1f16 0x403a60dc98d09ee 0x3547ec87250b26))))) (q (q (q (q (w 0x79c1144c859f1e 0x3e3e1a98ff09f17 0x13dc28d8c1b0a39 0x306e04a892b1e06) (w 0x211440087ff18e1 0x306a638c3d31076 0x24ac04a8f03062e 0x219e3e488669257)) (q (w 0x17d260dc0951169 0x27cc244848d1fb6 0x27ca781caf1053a 0x271a7ecc4010402) (w 0x3cb4246879b0702 0x3e34781822d1fb2 0x14f402088d715e2 0x3f6e2d6898d09ee))) (q (q (w 0x1ca781c2a51e05 0x3f643e88f471c02 0x18642008ffb0d3e 0x1f3c19e4e018b5a) (w 0x6c41c080730fa2 0x122424685f50f36 0x2bc47818e011e5a 0x13dc29e804111ae)) (q (w 0x11ac7ed85ad131a 0x1ce04a83c7079e 0x29943f48003024d 0x10a4642433d8d3e) (w 0x13dc4c283c907ea 0xcf23e8c04108d6 0x211219ec5ad08d6 0x31c61e98c711cb2)))) (q (q (q (w 0x31c4642c0171fd1 0x261c24485f50362 0x1047818a51067a 0x14f423585ad0fa2) (w 0x1cc46b898d09ee 0xc8446a4073812a 0x1cc04a88b5067b 0x13dc28d851d1256)) (q (w 0x1f4610d866080e7 0x24ae1c5838f049d 0x8ba28ac0130a29 0x233a638c0130032) (w 0xe0c8084e018622 0x1f1c402812715f6 0xa741528cad1556 0x4c00c8c710456))) (q (q (w 0x2bc407e8041019e 0x104039809511ae 0x1ce4c684f70a7a 0x3f60dc81c31139) (w 0x1ca72cc80315f5 0x1bb2781c2e7061a 0xbca7edc489091a 0x284a7f4c1d306ae)) (q (w 0xbc4179822f073a 0x2aaa7fdc017003a 0xbac1ab82290502 0x32b41c183a70f36) (w 0x3cc55787c5000e 0x3fec433500b81f6 0x3fee28e8fe908d6 0x403e0e9825505e5))))))) (q (q (q (q (q (q (w 0x2aaa622c75b1889 0x1162808d00f1696 0x1e6c3cc848d0eb2 0x1c847a38ff2a027) (w 0x74c17882f3045e 0x404480983871556 0x95c1175011988a 0x14742359010a02f)) (q (w 0x1043e48aaf0a36 0x1c4c684f70a7a 0x263427b853d0082 0x29c40b8850ea023) (w 0x85c127875f069a 0x1b0c33283050602 0x1adc49684270dda 0x18fc320866b0d22))) (q (q (w 0xf041f987450c3a 0x1b145fb8a64a033 0x32e280dc3fb0802 0x406449b4cb9872e) (w 0x24d470189392036 0x404a80cc53911de 0x406e14e839d102a 0x1e6c3ac848d1f5d)) (q (w 0x824116501d8f32 0x20141e9842907f6 0xe047d98aab1086 0x2bc480dd01b203a) (w 0x74c1a79019203f 0xbc417781d103b6 0x404406682db0246 0x263429e80410a22)))) (q (q (q (w 0x147423585ab0eca 0x406a80cc4f70a36 0xb6c17882ef03b6 0x24cc5788fe91ff6) (w 0x263429e80412032 0x146c28e846b0eca 0x2cf457d501989ee 0x380c5558939100a)) (q (w 0xb641a7825504ee 0x8ac49989350e3a 0x3fec17882f3045e 0xc0ec83cf002e) (w 0x146c28e85ab2032 0x263427b853d0082 0x235c578900aa033 0x263427b853d0082))) (q (q (w 0x1ce04a80732032 0x1a92781cf0311a9 0x76c43882f304ba 0xa36626828ca033) (w 0x2d1a626c6cd0f35 0xc5c60d4b47878e 0xb6c808407380e6 0x14740ed83cf05e2)) (q (w 0x407c49e501b89ee 0x11ac4c6853d0082 0xbbc27b851b0a3a 0x16c41aa8ec8a03f) (w 0xb6c177901f1d93 0x7640ed81d32022 0x146c28e846b0a7a 0x3ef449e501f89ee))))) (q (q (q (q (w 0xbcc16d82d91ff6 0x14f4020901f05e2 0x146c28e846b131a 0xc5c4674fbd89ee) (w 0xb6c1778ec9203f 0x146c28e846b0a7a 0xd82764cfbd09ee 0x209c57d864913ae)) (q (w 0x403c55587c3100a 0x8ac11782d904ee 0x76400b82f105e6 0x14744c6853d0082) (w 0x74c764482789ee 0x209c80882db05e2 0x1652764cfbd0736 0x60424688550b62))) (q (q (w 0x1d4c4c589d71d6e 0x3114805893d0303 0x3ec0798007155e 0x60480f4eb78082) (w 0x3cc55780071d6e 0x14f40208ec901f6 0x15a0c0c98d09ee 0x6047814eb78142)) (q (w 0x17d2039c09500e6 0x606809848902fe 0x3b264c3898514c9 0x3ef63ad83310f31) (w 0x8b47d982810f35 0x20bc2148b4b06c2 0x1a7c796885113e6 0x3ef42da85b30b5a)))) (q (q (q (w 0xfd47f7882aa017 0x3b247de900b091a 0x74c80882db05de 0x263429e804103b2) (w 0x406c2d985ad0a3a 0x20ae27b851b0b6a 0xb6c7fd88272021 0x10428d882b05e2)) (q (w 0x209e4c684f70a7a 0x6062d981810d3d 0x17c40bf84652025 0x1c0c085190be6) (w 0x209c07d80f31c52 0x263427b853d0082 0x1ce03980951e06 0x1bc204ac4890be9))) (q (q (w 0x606150822d0502 0x135c378c4e308c1 0xfd41e948278c22 0x219443588111082) (w 0x2aaa415c46b0b7a 0x1a9a420c2a90542 0x16c442a4ec988de 0x19ec3214f038b72)) (q (w 0xd547bc4fef8d52 0xdec1bf8aaa9ef3 0x401622990049ff7 0x350a805c2230869) (w 0x403e28d851d08d6 0x404649a8317118d 0x2eda80dc04f0439 0x1aa44f8834f1eca)))))) (q (q (q (q (q (w 0x35c62bf8d709ecb 0x1d5280fc1b911a1 0xdc11550218076 0x40868108541007e) (w 0x3ec628d8fb10a39 0x408e3d187a51265 0x383a812c46d0ded 0x383e32080298052)) (q (w 0x40965f8902508b1 0x22d272dce5b05dd 0x8043285027862e 0xff40308430a053) (w 0x40b6397863aa057 0x18ea817c3171231 0x1adc0fb50318cce 0x40c630e9030a067))) (q (q (w 0x79a60cc2591831 0x33c003503584b6 0x40e618688d4a06f 0x278a81dc2b10ded) (w 0x304a81ec28104fa 0x1b645b947678ece 0x1ce10f807296e7 0x304e46f81bf11a1)) (q (w 0x388a81fc0370865 0x18a40f250419912 0x1f2401d8540a087 0x6bc0788d5f02ba) (w 0x1c74176504589ee 0xc441878c1aa08f 0xd441ab88129837 0x412e09f800ea093)))) (q (q (q (w 0x413646280f91241 0x226a827d0470ee1 0x3e449350518356 0x2bdc45a50539196) (w 0x248c07c88c6a0ab 0x407e80f88dea0af 0x93a822c0f72089 0x388a82cc2bd058a)) (q (w 0xc5448c505b8c32 0x357c7fc851ca0bb 0x3f327fcc4f7208a 0x3f360af85f500b2) (w 0x19dc1e78eb1126d 0x272e49684f71396 0x82e10580a900ad 0x1e32133c2670f21))) (q (q (w 0x1a1c38a4eb194b2 0x74807504589ce 0x25ac44a8968a0bf 0x3c761ab8f1ca0c3) (w 0x1a7a831c1c31135 0x3fe60d785f31ff2 0x234a832c6c90de9 0x122422c506780e6)) (q (w 0x17d460b8ee11abe 0x4112834c14f01ee 0x411616686871c36 0x1d9c392864710b1) (w 0x1e547de8ff10672 0x15fc6f843398ea6 0x1d9e1e48f1e8aff 0x416a6f8cb3111d5))))) (q (q (q (q (w 0x30e44644f1f98ee 0x22544634c399196 0x1b343cb4ff19192 0x317e30c8c5ea0d7) (w 0x3b9a60dcc1b11a9 0x3b9e3a2889516aa 0x252836c5dd08c1 0x13dc29e8ff9035e)) (q (w 0x13dc82a851c812b 0x41527fccc1b05ce 0xc6c7fc506f85ce 0x41c612d82ec9ff3) (w 0x3ecc3cb86e9074d 0x1d4c1ac876f163a 0x1e8c26b8610a0e7 0x1ebc3d1893ca0eb))) (q (q (w 0x41e61af83a6a0ef 0xbcc12d801d2085 0x1bba821c3590ede 0x2abc781507b8d9a) (w 0x147428c80f301f6 0xe2408f89d0a0fb 0x1fec41883392086 0x16c4781882310a2)) (q (w 0xa0c3a98fb50a2e 0x1044eb848d20fa 0x2ab219cc4f70a7a 0x38dc7de80f301f6) (w 0xa0c19c89b10a36 0x263429e89d70082 0x1cc27b87531316 0x205465043399836)))) (q (q (q (w 0x38e4003835705b6 0x20ac1c183810eb2 0x10423584f7203a 0xfec1e383c915e2) (w 0x19f4354902c9943 0x329c5fb4f039a5e 0x328441583811abe 0xf1c1e4846b203a)) (q (w 0x96c37b482b87f6 0x219c1cf83a105e6 0x3284415811b02be 0x109c78a8429203a) (w 0x10423585170792 0x306c4c684f70a7a 0x741cf82f28853 0x46c7f9900f02be))) (q (q (w 0x11ac28b84f71c4a 0x407445a882b8082 0x306c21485ed08d6 0x263427b853d0bda) (w 0x219e18a88d68853 0xf3c74e8fdb1dad 0x46c49b8895126a 0x1041f98c1b117a)) (q (w 0x32864c684f70a7a 0x2cf422c827d187d 0x47c4fe84011f8a 0x11ac28b88bd1942) (w 0x13dc29e898d1ff2 0xce42148866987f 0x1e6a214c31b1ff2 0x38e2650cfb316ae)))))))))) (q (q (q (q (q (w 0x214465083571de2 0x104200846b1f5e 0x16b46b08ff09943 0x3c541f983fb20c2) (w 0xf241e384f70a7a 0x20ac80e4ca788d6 0x38e2415c46b118a 0x35342fa879b073e)) (q (w 0x32847968489091a 0x2bc441585ad012a 0x13dc29e804108d6 0xc544994095931a) (w 0x6b404488a29057 0x24e44e58fcd2006 0x1d2429c8511117a 0x14f402083f30782))) (q (q (w 0x236418a898d09ee 0x161c235851700e6 0x16b428887490a72 0x3fe465380951056) (w 0xce4214831b1836 0x1cc18a8c3e80e7 0xce404a882b0b5a 0x10a418d8c1b194e)) (q (w 0xb641c440739ff2 0x41bc4d64095906e 0x419c18d8c1b00e6 0xbbc12c81e480e7) (w 0x10a6233842e8673 0x19722c3ccdf077d 0x1cc473482b96aa 0x306e2da88de9397)))) (q (q (q (w 0x14f261fc1210f89 0x328627b898d20d2 0x329e26e83db0891 0x19726a6c1eb1605) (w 0x13b430a4e258db2 0x3a762ee90749c73 0x34ba796c6db0e25 0x1b145b04fb58f46)) (q (w 0x3fc635b824e9f9b 0x18f27fcc47907d9 0x182a801c63f1502 0x117423a86151bba) (w 0x377644b878908b6 0x40763cb86c30cb9 0x2a02821c35f20f5 0x2a0631f863d005e))) (q (q (w 0x3cd2830c0cd001d 0x6b444d4f358d32 0x3f560298fd4a0cf 0x41a637b848b0ddd) (w 0x344283ec3ed14ad 0xf643214d118956 0x172c230507f8d56 0xe0483c50818b86)) (q (w 0x420e151907aa0f3 0x108a842cbed0cb9 0x421e2268451092a 0x2952844c6c30229) (w 0x745f44a5587fa 0x4236394863ea117 0x423e21880390c9d 0x42462dc85b113e5))))) (q (q (w 0x3fea849c4e307d9 0x318c2f85095955e 0x425e1cb830a98c7 0x1c5a84cc4e30c29) (w 0x15f44f6509b89be 0x427618e89ca93db 0x1b8a84fc4f71ee5 0x100c75750a189ae)) (q (w 0x42261f990889d5f 0x1182851c7591679 0xd5c0f250a58d6a 0x1eda853c2ef05e2) (w 0x3d4c0f250a98dca 0x2157 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1106912743459221716996),(15,62871669684270893737582734),(20,98967322140813),(30,8412530502476195242009),(57,8120885333),(72,900812294652559497),(73,116560313385109),(74,123615026522593184941719582),(88,4503205020737253030085446568378502),(93,4501496501875354517541),(94,11732629165626513375262),(96,4868332964281059952614886513688712),(104,9076838520244573429910),(105,1751951388109856789),(126,1013398437112299536),(136,123160269340830),(138,1071984270166769830),(150,87421443301508),(152,1040449724912705683),(153,999917878962077846),(192,4169450593401734242312),(219,65289410566464070132859025),(253,557139516457718221803860828308),(261,59848285192545700758487175),(262,1040433780048076967),(272,4058747620857078947877),(274,68723839295520),(275,1121523314164293729),(291,220455974060076),(307,9445872506202152607909),(319,2140056527769685770244),(326,5192923324204900820964112870932630),(329,549707643026093256057979797638),(341,292766964148019217),(355,5192923328738667792423052050309265),(366,454899300049461268),(368,7748447747163028619411),(404,414379000178581529),(411,68727060865116),(412,722987208043732520057752944644),(413,14429642884),(414,12953264180),(420,1108009767241474203),(421,8187813919),(431,8187682863),(433,240188478356786131135161884676),(440,138551351550132),(442,138551150149807),(443,8188207151),(454,106115691282591),(457,60480052568134),(460,105565935476894),(466,292766964349403167),(478,8302025743298712903873),(504,586853704731496090487578239174),(524,74357129229057803783684231),(532,418877101442646084),(541,62870046267194771252543621),(554,12396716470724299653136),(556,224306412503116),(583,495443793135919174),(584,968384434159108228),(585,62128246087753),(608,563003284902903825),(624,7969916788280344584325),(626,123709689569425),(640,14351972260597132320786),(650,22542538678277),(662,66801010733996155004666020),(681,1013428127551529110),(684,7969952822025367494789),(695,1121515609998917656),(703,68009493665100585403318407),(704,977347096280104984),(707,77380144655278989490208928),(753,103907406004260),(754,76473745654667421699965096),(756,68726255394893),(767,74357239909522245437104278),(781,213861857525859),(785,68725651497020),(786,436892599463755784),(815,68725181653069),(817,9076770979995400183955),(847,1837521980522930254),(888,1085491219885859022),(918,1071984270166614182),(938,319778115947659271),(947,27203967239142594794635270),(953,130300517253180),(954,563012082607030332),(988,213856219611140),(989,9076694405056497500247),(990,216055242866692),(991,8560320698775009263749),(992,594271667546310231512334934025),(993,213858904293420),(994,222652312633348),(995,3318039),(996,224851335888900),(997,59380406575172),(998,21762140573662811898560516),(999,3318025),(1000,9076843046387410583687),(1001,727946524651288886296765857798),(1002,67076719501344),(1005,3252501),(1006,68726255132717),(1007,3350805),(1008,3186967),(1011,62129319837744),(1012,3350807),(1014,75319768064036),(1015,3318043),(1016,3350811),(1019,3318049),(1021,3252517),(1023,3350821),(1024,3186983),(1026,3252519),(1028,3350823),(1029,1787960941393371154),(1030,216057927548972),(1031,71335183677961894102401192),(1032,213861052039244),(1033,222105241501740),(1034,224854020571180),(1038,414377896640176147),(1040,3350833),(1041,216060075294796),(1042,220458121805900),(1043,77380144799411771899855008),(1045,609139043437913678974176051366),(1047,3350845),(1051,3350847),(1052,77380587593325485431103688),(1054,990910129817329812),(1055,3252549),(1056,1783487578738401321),(1057,3318085),(1059,3187015),(1061,3252551),(1062,3318087),(1064,222657145061452),(1065,218259904036963),(1066,217709342736460),(1067,224307217989731),(1068,222108194734179),(1069,302086689357514680561196957728),(1071,3285329),(1072,3318097),(1073,3219805),(1075,1384512),(1078,3318109),(1080,486444288650321940),(1081,454900949786730537),(1082,9335065928324669931654),(1083,138542827675701),(1084,18135842856281024290144260),(1086,18135842856281025699545094),(1088,3285357),(1091,8892362091552025682056),(1092,9076838520244573225095),(1094,486444289120182308),(1097,1044962122311188646),(1098,127008962560169),(1099,77380587633869427754893516),(1173,12953575596),(1218,56630687973449),(1219,56630687973455),(1220,84122438606985),(1221,1024062),(1222,5839167510),(1223,563009333223923780),(1224,679998),(1225,110511187443849),(1226,382838957635182617),(1227,56630687899670),(1228,382835107532316694),(1229,454892702174330888),(1230,131401304367238),(1231,67077793439806),(1232,633901773527669425848832401556),(1233,102265185853589),(1234,328780366661992465),(1235,123710025072799),(1236,5838888982),(1237,77380587570808037050065044),(1238,50583374045204),(1239,108312969494662),(1240,8389361724),(1241,14631198875),(1242,47833453682713),(1243,1157564209166024768),(1244,1157562001754161216),(1245,139103053717710),(1246,8006751685094735937600),(1247,977347095474798616),(1248,8302025742199402438809),(1249,33854018585810625662386222),(1250,977365238222061640),(1251,3763397025106856566790),(1252,454910297179234340),(1253,16643711061),(1254,8707894651363880632489),(1255,10268180520),(1256,4295295000),(1257,74357498236005668642955430),(1258,8523368657784919367830),(1259,1024110),(1260,9187491976835109216406),(1261,901203),(1262,7382687814),(1263,8302007727800893153481),(1264,47834460618772),(1265,8389509182),(1266,1013428127148531847),(1267,9334908288592877338778),(1268,84122639433780),(1269,8117540287063462060180),(1270,77380440019376194557911200),(1271,901171),(1272,9445872508951536042172),(1273,3320765255823988736044),(1274,117110136283270),(1275,1153060609606778941),(1276,55529901023268),(1277,9445872497403912134830),(1278,7584145470),(1279,10268082216),(1280,1253416),(1281,15089571773478917521414),(1282,9445872508950931939516),(1283,6641553030194527731764),(1284,9076770979995400429718),(1285,1153060607592603709),(1286,8302007728899599098006),(1287,745534),(1288,77380587593335931865440464),(1289,507955),(1290,1139534415481462938),(1291,77380587521269540660576461),(1292,46733808001044),(1293,131407076188334),(1294,77380144857964063808397509),(1295,8043753310768959438996),(1296,810742502202318989),(1297,77379554463061318557016224),(1298,67623522172948),(1299,77380587593332631719485609),(1300,5838979094),(1301,10268893316),(1302,609139345669368572183893950536),(1303,454896551270359060),(1304,117108257235078),(1305,64987179116064012466552977),(1306,562985691106394148),(1307,97317584117820),(1308,8389492796),(1309,5829819681375976235038),(1310,68725651284021),(1311,16710533144),(1312,9335025395928628052164),(1313,8560320698775009566884),(1314,117112150016204),(1315,9076816018191838306482),(1316,45633759518740),(1317,83023128215684),(1318,711652310518341665),(1319,35737349390367),(1320,53330676416543),(1321,900803498021822473),(1322,222855504085979456873701720068),(1323,76171182117838041390874820),(1324,139100905971886),(1325,810742502202318997),(1326,110620845065366719391342655),(1327,138555311210687),(1328,62128916791313),(1329,623994323909329235074650570885),(1330,30226466255621554296102916),(1331,1564794),(1332,9335097462319832735940),(1333,9335097462319832735908),(1334,463926291520200745),(1335,68726255427661),(1336,1126026915603955899),(1337,307042983687456031321362907180),(1338,76171403451734880096239771),(1339,70125667467947571225436293),(1340,454892702644117542),(1341,8389492828),(1342,9335160511064878760114),(1343,486444289657053225),(1344,70126147164364328548991125),(1345,508960090381426720),(1346,1126004373065261210),(1347,328785314934104086),(1348,1153058409375523029),(1349,633901471333153050184327495884),(1350,562985691106377760),(1351,4612122903328927907865),(1352,454914145604223049),(1353,508942494772543496),(1354,4169292959168036388889),(1355,4169401049959085973529),(1356,360328107062009881),(1357,7342313101425507639321),(1358,7379206571978593189913),(1359,563017031214440493),(1360,62128917127200),(1361,131945757810729),(1362,67626139820052),(1363,4612100396326712680473),(1364,563003285440045109),(1365,217707194990636),(1366,2140029502323630850052),(1367,218254266122244),(1368,136903559659584),(1369,50583239548948),(1370,414377898519330836),(1371,109953914445833),(1372,81915763957782),(1373,328785314934104084),(1374,454910296508121096),(1375,67623992074260),(1376,328801260268757017),(1377,9445818460804647608401),(1378,2039860),(1379,184665178586136593),(1380,954878033391034500),(1381,563009333223923732),(1382,584377824689863841435209760933),(1383,8412616116498780954676),(1384,563017029805252677),(1385,33854018585804027250196524),(1386,88520819679252),(1387,277332119701522291667169853444),(1388,141303956250688),(1389,88512363921416),(1390,954875284611965093),(1391,851279296895164548),(1392,2039872),(1393,382835108740366361),(1394,1126035161941164199),(1395,4169419059958408093734),(1396,53331683188761),(1397,138004615659709),(1398,382835107532316680),(1399,68725651243059),(1400,532539),(1401,563000534983155732),(1402,105559626096665),(1403,98961750958101),(1404,900799097895395409),(1405,10847144905045612494854),(1406,127007083520086),(1407,756683907134595081),(1408,1787951593732325385),(1409,9335097462319832473764),(1410,1067458677488173236),(1411,8191075032088595030158),(1412,4501510013223724130348),(1413,756644871720345620),(1414,3726571094801937383449),(1415,1026853703946412052),(1416,238708374114467845),(1417,1126035161941188755),(1418,68725987041312),(1419,1040437078246555688),(1420,116556621946973),(1421,999917878962200729),(1422,563017031214342189),(1423,113260906021007),(1424,292766963879641105),(1425,68010194889103605864071327),(1426,67625669918740),(1427,990910679572062229),(1428,68010194893611054185111712),(1429,130299712094256),(1430,972895731307806868),(1431,59380406312996),(1432,35738154696735),(1433,328789163828887577),(1434,60480052420678),(1435,495452589698629654),(1436,508946894765105169),(1437,62870636662092569238446216),(1438,8188207207),(1439,1121523316177813670),(1440,1135012672032972972),(1441,74357239914028594649227462),(1442,9076811514592278274246),(1443,633901768398830479986183807017),(1444,118761685827731),(1445,401455),(1446,563009333827960868),(1447,2662705),(1448,900799093062967305),(1449,60480052568102),(1450,131957435981998),(1451,4095641104608263618604),(1452,56630687899686),(1453,1071984270167023791),(1454,62129320009798),(1455,62129655570480),(1456,67627347927110),(1457,77380587521266241387438240),(1458,8302039248048467902494),(1459,77380144799411771631329440),(1460,77379554463065167451390111),(1461,563017031214735420),(1462,563012082606833700),(1463,508946894630887441),(1464,508946894631018513),(1465,72846303820273214414905489),(1466,9076811516241478590614),(1467,66498779337617297264885796),(1468,9076843046387409870919),(1469,38551993393280761245843148327401603204),(1470,9445872513900143747260),(1471,9076843046387410083975),(1472,7969952822025031950489),(1473,108307264643080),(1474,77380144857962415681773744),(1475,130303671771268),(1476,8892371100950437871782),(1477,360328106927792145),(1478,463918595878494230),(1479,495452589698654246),(1480,70126220906302428157116551),(1481,1080943079768596521),(1482,9076816013242291151026),(1483,56631627399206),(1484,463926292795432998),(1485,1139531664621158509),(1486,8389140511),(1487,8855301943827497287845),(1488,8855121781692070961176),(1489,71939277553794800009076881),(1490,72846304040972138493051015),(1491,8855337958878606925848),(1492,9335065929974743187604),(1493,8892375604550803497161),(1494,139101174472878),(1495,1062976521021980836),(1496,8855301925678172479529),(1497,77380587633865579531305157),(1498,1130533264211607716),(1499,77380587570812985120686244),(1500,9445872497403912110252),(1501,463918595274170393),(1502,250093509938992619872183500836),(1503,8486403092793753395252),(1504,14647106647829904506884),(1505,1787976885721022468),(1506,1080990366486618164),(1507,508942496181723153),(1508,77380144799411771899838671),(1509,42540427933789595742189732397735125202),(1510,508966136420106257),(1511,454896551270432809),(1512,990909030103941189),(1513,4612194980714644938793),(1514,77380513806358535904559166),(1515,1130530513351917630),(1516,4169401060404647960601),(1517,7969961827575153287318),(1518,508942496047636512),(1519,3136320334185749331972),(1520,508960089106317320),(1521,139100905971776),(1522,508960090381459488),(1523,1080994217999302821),(1524,382843355748802580),(1525,31131979875570177766735876),(1526,131399223705648),(1527,106115355779217),(1528,1837530776884428881),(1529,499953440211329074),(1530,34155733477832071730741252),(1531,901211),(1532,1837530777756901457),(1533,9261373529272213880982),(1534,968379483134885918),(1535,118210855485512),(1536,508960089911697440),(1537,4575067281746565644332),(1538,454889953395154949),(1539,3172975101312455720964),(1540,1107989973883478039),(1541,37480722248671019093557292),(1542,50583642480660),(1543,68725651243067),(1544,15089576277628300705796),(1545,106113677393950),(1546,53332421550148),(1547,53332421550112),(1548,727939572958922749751106805766),(1549,123153691680853),(1550,1153060605445120093),(1551,9335025395928628043977),(1552,4501460462632102674469),(1553,14647097623035846582297),(1554,25692551701197325070286852),(1555,3099287203109908037636),(1556,14831853600),(1557,2056254),(1558,108313439215748),(1559,626470506219228780348556173457),(1560,4575211414528975290444),(1561,4169419068205819101221),(1562,77380144848943668265959486),(1563,9335043396576731840592),(1564,8855473066865012113432),(1565,3726625152843020312601),(1566,11732683208822041722910),(1567,14942254526617757040644),(1568,1482816),(1569,683368291046315804709298962436),(1570,483359),(1571,108306794856456),(1572,563012082607071317),(1573,68727060865084),(1574,7583809583),(1575,1040449725718405270),(1576,103366241058964),(1577,1837537375027994656),(1578,9076766462650535428255),(1579,33853465129440271045066768),(1580,33853243727977340482420752),(1581,77380587498732848476881044),(1582,35737349513248),(1583,463926292661289037),(1584,37480832969667857997201452),(1585,807167736801550841577814425606),(1586,37480832969667857997201457),(1587,14610325770565971460142),(1588,9076870067985376272585),(1589,167679415926828),(1590,33852284393686771224117264),(1591,77380144848943668064821359),(1592,26391030702085),(1593,633901773564598933445542281278),(1594,1040453574143418569),(1595,56631627014151),(1596,981902929958609095),(1597,25390246441303524251942918),(1598,9076798001594171465878),(1599,7382483003),(1600,2324523968508660645906),(1601,167681563672652),(1602,37936372719621),(1603,990910129817288852),(1604,56631425687559),(1605,56631627227183),(1606,382828510462550021),(1607,59380540940324),(1608,18610672678221916912980718385530798089),(1609,11953868506667541897220),(1610,59380540940356),(1611,55531578957860),(1612,2515249074903823188992562502352900),(1613,96114104160348151795269662),(1614,1153060609606778989),(1615,76170591758970140204089492),(1616,436896998315204629),(1617,240186060173064955812898922521),(1618,33853944789827131569438764),(1619,68010047270111171421732997),(1620,210467337800197694562903515161),(1621,68725986992160),(1622,1819489987478298665),(1623,9076883579334148505775),(1624,999917878962176132),(1625,972895731106521223),(1626,3320765255824458498092),(1627,563005484866117705),(1628,12819202207),(1629,454903699236519941),(1630,56631627382820),(1631,14905473675745324285998),(1632,139105066926284),(1633,77380144655278989489987729),(1634,1958010),(1635,70126220906306276918108296),(1636,72846304000439192561197192),(1637,132505782591689),(1638,68916741670855888258367620),(1639,138553499295951),(1640,9445872508951535780027),(1641,9445872513900143411373),(1642,77380587633869974691815598),(1643,53331616145440),(1644,436895898267099168),(1645,1121517267924459668),(1646,81915763957768),(1647,132504104681649),(1648,9076798001593969074199),(1649,609136625549340423124380074134),(1650,131947905556553),(1651,486444291670548557),(1652,968391031363379333),(1653,70125667467949770584162437),(1654,68726725247067),(1655,8560262142083443769477),(1656,574473094970082798742581878982),(1657,7382507551),(1658,7969952822025031950483),(1659,68727060881470),(1660,138555311235258),(1661,972895730300665988),(1662,508966138433806377),(1663,999917878962102407),(1664,118211661054084),(1665,131957436063918),(1666,1067478469435760772),(1667,12027664488512367419431),(1668,13466573575556983988228),(1669,277331515718200808123054522372),(1670,56631426162767),(1671,463924644199129120),(1672,114912320364612),(1673,7674638256168252850309),(1674,563017030878896181),(1675,33853944789819433645621292),(1676,53331213099025),(1677,77379554490087314904653984),(1678,77379554463060768935116959),(1679,8389533799),(1680,66800826099900788803485832),(1681,1035950524204638342),(1682,563012083211083824),(1683,905307647540011140),(1684,1040450275608436883),(1685,9335178533710866424028),(1686,9335065929974743072916),(1687,9445872513900143747292),(1688,1035941177416278153),(1689,4990042282926429514369593045598345),(1690,9076811512392851906713),(1691,77380144830940816776732848),(1692,130298906689604),(1693,9076798002144061571225),(1694,131404995559591),(1695,4990042280206309504225034221305990),(1696,508963389319012425),(1697,30225949719762040749342724),(1698,76473782494107423842148511),(1699,34155475209904794563493932),(1700,8892375604550803300525),(1701,9187550532977523703905),(1702,9335097462319832473769),(1703,1062977070912282788),(1704,1121526065091354820),(1705,10671546500),(1706,9076770979996407218326),(1707,616560638343416474999018791060),(1708,1121523316177813639),(1709,1121527164602982497),(1710,8188207183),(1711,1842020078028251140),(1712,27204041026120539168776196),(1713,1031445275377049801),(1714,8449622216635707965641),(1715,1035925232349929606),(1716,9445872506202488479932),(1717,77380144848956865694474416),(1718,972895731307823239),(1719,4612194978516762697760),(1720,77380144799411770624311449),(1721,77380144799411771564171424),(1722,9224480049372071608498),(1723,4612194980714980483113),(1724,990910679573217413),(1725,8449631216137508806790),(1726,436884899660742676),(1727,77380144799411771899830473),(1728,76473450434700800018350225),(1729,74357719601440902302261449),(1730,8781695141208057897161),(1731,114903864623172),(1732,5192853998655858964055549866664086),(1733,70126147096801536703266948),(1734,8449581680390569533588),(1735,70126220906306276448305288),(1736,42041724001885539835292774635983650992),(1737,505138779740014902056903049349),(1738,9076770979996205965462),(1739,1121518367436087446),(1740,1153058409375654104),(1741,1153058409308422345),(1742,9335174021313602404500),(1743,972894631594926228),(1744,53332488495135),(1745,292768063391268881),(1746,1153058409979633880),(1747,1153058409308528856),(1748,9076798002144061571207),(1749,8302007728900203028615),(1750,8191327264457945768071),(1751,1121518367436087431),(1752,131957436178606),(1753,1121528813937500375),(1754,9335137996365948010660),(1755,8707908163813707849909),(1756,9445872513898734264517),(1757,42540427931310390674857142852433633428),(1758,9335137999112780685444),(1759,1139528917520589001),(1760,986407079945396372),(1761,53332488216601),(1762,70126220906298579530875015),(1763,77380587521264590978752660),(1764,1013432526134534290),(1765,35738154688537),(1766,77380144848956864553558185),(1767,8449599696438547783828),(1768,8449599694788474871961),(1769,138554573168781),(1770,8449581680389965119635),(1771,1153060608667254995),(1772,9445872495206566863053),(1773,8781695141207319584934),(1774,42540427933789595410134828272081092761),(1775,1135039063399170237),(1776,508967236401635369),(1777,77380587593332632860598448),(1778,103908211408928),(1779,70126147119328882568274118),(1780,8892362086054467592393),(1781,1062977070777794597),(1782,77380144848956864486310063),(1783,534855084371945943980223701127),(1784,6198817613245688643616),(1785,1107983376009314367),(1786,9076798003793396162710),(1787,1062977070777917636),(1788,131407076245681),(1789,72846340934460285912645768),(1790,1031441426146336915),(1791,76473782453557429774450736),(1792,138550612819992),(1793,9335137994716412084412),(1794,968378385436033174),(1795,1008928926910234782),(1796,9335065929974743187652),(1797,1139548160517439581),(1798,1787985130246430726),(1799,71335072983970160288530573),(1800,4612122903329531928601),(1801,65289853509024612403519621),(1802,8523395679932774531204),(1803,131957436039345),(1804,47834460635158),(1805,591805464962424588981524570308),(1806,9445854497302006997205),(1807,71335183677961894706446504),(1808,454892702778163205),(1809,10847149439983603220486),(1810,74357830281905344559308966),(1811,3579028678406714892311),(1812,1842018980395655174),(1813,959366236768223379),(1814,901253294632539205489865859109),(1815,119859586490514),(1816,123709689569481),(1817,9445872513898734149806),(1818,549711270947254738863902572686),(1819,563017029805056045),(1820,77380144799410672119316625),(1821,1013431976379072665),(1822,8449626711987856973988),(1823,33853944789819433645621285),(1824,563000534513369133),(1825,12027736547755672788998),(1826,47833118138390),(1827,14832083004),(1828,47833118138393),(1829,130298906689572),(1830,7382687766),(1831,68725584339004),(1832,184665178586120209),(1833,184668477859242001),(1834,9335097462319832539309),(1835,1031442526463664276),(1836,14462706743492684611590),(1837,76473782525632611971645460),(1838,1139548159443050557),(1839,131957435777167),(1840,490936345016475718),(1841,563003285574426644),(1842,391851652703002645),(1843,8449599694789079015572),(1844,175378145067084),(1845,9445854497302006997193),(1846,77380144799410671112683673),(1847,75264340174670879870623957),(1848,1130524467044843668),(1849,9445746396616225054880),(1850,1031423831544316038),(1851,12839492372788973043793),(1852,53332488495129),(1853,77380144799410671918325920),(1854,436896998047211552),(1855,14026547232),(1856,68726725025845),(1857,463893304023654407),(1858,8523364151435908554902),(1859,77380144799411771630887057),(1860,1139534415213011092),(1861,9224493560170953719986),(1862,77380144848956864553394321),(1863,77380587633867219133939732),(1864,1153060606586691772),(1865,328785314464317460),(1866,77379554481080115246923921),(1867,995412079304810661),(1868,584377824689863859029543551173),(1869,463918595274121235),(1870,76473450434699699634307231),(1871,576945348160505239364827390100),(1872,495452590436966473),(1873,495452590638293065),(1874,9445872508950931742893),(1875,77380144799411771899814089),(1876,207996898847158476719700115462),(1877,47834258939923),(1878,116560313360519),(1879,31133160660864922755940356),(1880,9445872513898734067886),(1881,508962288800735305),(1882,66498779337646440900370566),(1883,59847953106111429574983815),(1884,88255274414892394825711620),(1885,6644490262),(1886,86871083065377),(1887,110016824881920225047052356),(1888,53332421533776),(1889,62127776063527),(1890,7583981647),(1891,1139534415213011140),(1892,13429788191944442880044),(1893,67103352950413652806238343),(1894,8523409190731656716435),(1895,8523409192380991725769),(1896,68010268423848631332905102),(1897,60478978252825),(1898,47834258989081),(1899,30830486416546749686530052),(1900,77380587633869427217891501),(1901,1022438075987951764),(1902,292751019887214600),(1903,391848903789715464),(1904,6510190624),(1905,9335174030110970544343),(1906,3578997148810471612447),(1907,1080990919531282601),(1908,131956831281231),(1909,10134151250),(1910,34088887427092),(1911,37480131907821365780660300),(1912,53330676514847),(1913,8412679160296561352741),(1914,42041724001879494541936253008205717640),(1915,8892402627796626940069),(1916,247606143699950350403966746630),(1917,2140029502325107515398),(1918,508967237542551600),(1919,436896997912944708),(1920,122060287959187),(1921,77380587593330983257538729),(1922,77380587570810235804811452),(1923,454892702778335252),(1924,1153060608667254963),(1925,86863633391633),(1926,116551789518869),(1927,14161494171),(1928,3542193746401240399948),(1929,9445800424966601416864),(1930,47834259382345),(1931,391830761847857172),(1932,391848903789715476),(1933,105565801316527),(1934,454899300049502253),(1935,10847149441632870662167),(1936,8117526769666905809044),(1937,990909029500002437),(1938,66498890031625530464845957),(1939,3726656680787848798228),(1940,130857387729065),(1941,454892702644117512),(1942,77380144848943670346776751),(1943,436899746758729745),(1944,139625333820366856),(1945,382835107062530056),(1946,37783101318059662709833774),(1947,22972247214602081519443974),(1948,77379554481080115716956305),(1949,887253111956381721),(1950,71939609680750471044972631),(1951,549493036447842323),(1952,35737349382169),(1953,9187491977934352736390),(1954,9335065929974877429893),(1955,55531914371117),(1956,33551012259561783922475052),(1957,56630687899710),(1958,31131795439656287464644612),(1959,4612122914324849532953),(1960,436884902143983641),(1961,161082346160172),(1962,68726725238869),(1963,328789163828871193),(1964,334876068736615116461166612390952561721492),(1965,1035941177416278183),(1966,2398315446753254703125),(1967,486445391383273513),(1968,162179173105668),(1969,309518561313305554164793163820),(1970,633901773564567414845756317716),(1971,508963389520404553),(1972,60480052453449),(1973,62128917282889),(1974,382843355748802585),(1975,34156176249234388490338350),(1976,1035941177416278159),(1977,454910297112125460),(1978,454892702778204165),(1979,222852783928994738480156295172),(1980,68723436593188),(1981,8188125263),(1982,802210535703367721661031981077),(1983,3726625148993857298457),(1984,68010194889106355112902815),(1985,309515537338333352333466976260),(1986,6107619398),(1987,56630956449865),(1988,25993860706286415682519044),(1989,722987208006830026910370938884),(1990,454899299512557576),(1991,68726725025851),(1992,454917444138770437),(1993,463926292795170823),(1994,436891499951816712),(1995,7382507579),(1996,62128246104143),(1997,309518258602149726851275538476),(1998,360328106927792153),(1999,283753167957860360),(2000,508942496182009897),(2001,68726724976693),(2002,309517654139239919536151314476),(2003,13429788191944442781740),(2004,1783487582295244844),(2005,508942496182009901),(2006,62129789599789),(2007,4575224926977527496780),(2008,37480242588286357860892692),(2009,222105711403052),(2010,9335178533710396661980),(2011,508946893221715985),(2012,2213848004916915896326),(2013,65287897906426778783719559),(2014,499771),(2015,91816603738182),(2016,77380144857966263972266129),(2017,67627347927078),(2018,7584145446),(2019,33551012273072582468943916),(2020,4575080794195117850668),(2021,56631426015279),(2022,67627549253702),(2023,508950742452011053),(2024,436884902143926289),(2025,68725986992188),(2026,8191250673024489439367),(2027,14647097629632178044934),(2028,2089311044680134223620899460161575),(2029,62129655373895),(2030,391835709247488007),(2031,319781964573900807),(2032,563017030409134125),(2033,2056302),(2034,1139540462862303342),(2035,2398360480549229871108),(2036,292763115857453076),(2037,274745968568901640),(2038,123616465476733266517180420),(2039,9335137994714801275044),(2040,1139541013222080686),(2041,30225949715258441121996806),(2042,441403896880578610),(2043,315820256148460409418912161102249963167880),(2044,995412079304810628),(2045,1783461190794838047),(2046,8389255239),(2047,68725315878991),(2048,33551491978487742350098473),(2049,70126147164364328548991108),(2050,1567320846489067599),(2051,283753167957860388),(2052,4612176961917619044372),(2053,2951807851952473432101),(2054,72846304040972138493558980),(2055,247613700556333164107648778244),(2056,125351036977176),(2057,224305472921662),(2058,77380587593330982452273328),(2059,490917101146767368),(2060,901257829432690471489281269780),(2061,1035923583082487951),(2062,74357498236005665353973822),(2063,88520954478622),(2064,391858250309730311),(2065,1157564208629153856),(2066,123314603001751481291939888),(2067,1581080),(2068,495452588557590569),(2069,391853304319385607),(2070,1130533264413204676),(2071,98966314680372),(2072,1085497268072390852),(2073,76473302878739515617616004),(2074,10773389486384832880644),(2075,1106912743459423043588),(2076,1581108),(2077,508966136890007593),(2078,8388993063),(2079,360328107061862407),(2080,10847149439983603220503),(2081,67077793480751),(2082,348489191385925354324619846342153684394153),(2083,67623992074276),(2084,1819489987679658030),(2085,87421308944516),(2086,8264952076524132671509),(2087,563000534983155748),(2088,79169199546393),(2089,8855247886883912065045),(2090,98966247743509),(2091,8412526029114077519893),(2092,132503634845865),(2093,10847149441632870662150),(2094,98967388422196),(2095,2028451434957481501056686832631814),(2096,8993669139),(2097,123705863905296),(2098,508963388110798895),(2099,79171347030041),(2100,62129655373872),(2101,67077793103919),(2102,1013432526336262303),(2103,83568588398613),(2104,490925348289396781),(2105,1819522976518250549),(2106,76473450434700800018735264),(2107,1157557610485874752),(2108,67074571862063),(2109,62129655119919),(2110,5111761501465225093730987721425028),(2111,8892375604549394178212),(2112,139103322218702),(2113,62129655259183),(2114,609136625549358410579149946928),(2115,574473699433001609407595872390),(2116,1044962118283944007),(2117,3136216737647807332357),(2118,1112516666678870180),(2119,3800470672084522532871),(2120,37782363340203724858834988),(2121,72846082621492610465308804),(2122,19647369056666438735020036),(2123,9076599821217180147862),(2124,77380144799410672119685280),(2125,77380144848956864352297136),(2126,11342110805),(2127,454911396825079828),(2128,8892407130297883828398),(2129,7584145499),(2130,1139541013222342862),(2131,722987208486467894123423760388),(2132,1157561458710020209),(2133,30225285519868054475153412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695527,get4 s2695527 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695527 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x147428d83cf06c5 0x42b607c836389ee 0x42b4857c4b30be9 0x107c33250ad835e) (w 0x42ce25f8d46a163 0xc2a85ac0631621 0x42b40ac50b7963e 0x93a856c0f9035e)) (q (w 0xc2c39b82e31c4a 0xbca85cc7451972 0x1e2282fcbe920be 0x40b635a83d9205a) (w 0xcc485dc2591f91 0x42fe3cf88dea17b 0x3fda860c1b114c1 0x12ec7d74ff78112))) (q (q (w 0x430e1d186f69f5f 0x352a862c2ad1df5 0xcac45a50c7998a 0x1e443488a7e8657) (w 0x432e36e8460a193 0x433624e84950c21 0x1cf433a85830e9d 0xcae19588d6a19f)) (q (w 0x1e32563c1ad158d 0xb1c5f74fe39fc6 0x6b472842c7877e 0xfcc0ff8b3ea1a3) (w 0x8bc4028840a1a7 0x19d473550d595f6 0x43661a782f2a1af 0x225a191c32311a9)))) (q (q (q (w 0x282c43850db9982 0x19fc7354a0b85e6 0x437610b90b89cd7 0x1c5286fc1bf11d5) (w 0x2b844e550e18dae 0x439610d800ea1c7 0x40ce31d90330c7d 0x439e1f081f50c7d)) (q (w 0x1c5a874cbad077d 0x337c1ec846109a6 0x3344397863b0eba 0x21c2875c6a916fa) (w 0x2d6a60ec51b183a 0x175c4d950ed8516 0x43aa4d9c1990322 0x1c6459e50eb8cf6))) (q (q (w 0x40562739014a1df 0x3622807c2db201d 0x334466f4d898bba 0x29a61ec8a68a1e3) (w 0x22d2870c4d321c1 0x93a879c8e7219e 0x1cbc3af8d4b0db2 0x30a43c650f58d62)) (q (w 0x43d687181af21ea 0x6bc87a8c290f21 0x1cf486b88df21c6 0x93a879d0f311ce) (w 0x32bc3c890f58d62 0x43de3c6872f0ebe 0x252a879d0f311b1 0x43ce879866f0ce2))))) (q (q (q (q (w 0x76c87cc0f905e5 0x22d41a788d521f7 0x43cc47088e7219e 0x1e7447350cf91b2) (w 0x360a867d0cf21e7 0xa1c3874d838dae 0x43fe73c88b4a1fb 0x1c52880d0e30b56)) (q (w 0x32e41858291050e 0x3e460e5103849e 0x323c464510589ee 0x23e2882c1db220a) (w 0x3c6408b84d32206 0x415c463898d08c2 0x1ccc3ae875f220a 0x1e3434886b10d5e))) (q (q (w 0x17b42c291010f22 0x1d3c87185390a22 0x44063ce8741063e 0x1e7427b8c1d12d1) (w 0x15f446c510381f2 0x1d3c88085812206 0x23622c0c7410f3a 0x160686785810d0a)) (q (w 0x2352867cf5f11c5 0xa4487e45818b02 0x440618f88b4a1fb 0x417a87dc34f21f6) (w 0x415c4c681210236 0x13dc87d831f118e 0x160646a8581069e 0x239a60ec4f71839)))) (q (q (q (w 0x97c38b45818b02 0x203c31e844520af 0x19e430e8d51088b 0x18746a88d991d32) (w 0x387c5be4d998cf2 0x1e7435487270e52 0x43fc8714e1f8cf2 0x3a662f285ab063e)) (q (w 0x111633c84450c75 0x1e7470f8e6b11bd 0x16062c08e9911b2 0x18f24d6c5ab1359) (w 0x18f270fc80f20ae 0x239a12fc80f04be 0x2d5a2c0c8d30b02 0x3a663cc879506fa))) (q (q (w 0x2a4282bc3c710e5 0x29fa548c7910b56 0x1a4454850fb878e 0x23843ce84f721f6) (w 0xd3c82b88e09523 0x2a462c088d51522 0x232282bc31f20a9 0x32bc12750fb863e)) (q (w 0x21ca87fc72f0ebe 0x3a4456e5103869e 0x2df4397863b0c7a 0x441633c86a90f3a) (w 0x13dc18f90551d1d 0x44143c0879d0d52 0x2a4421285e50a22 0x353a2c0c8d30b02)))))) (q (q (q (q (q (w 0x160447347818cce 0x76c86c8c1c8b03 0x1cbc3a890c69523 0x353e3628fe2983b) (w 0x2a4682b8a9111c1 0x182a747c73d21ad 0x2a4446950c78bba 0x30c14482d49523)) (q (w 0x6ac0af50d78196 0x42b488050d980d6 0x237c87188e511c2 0x2a46548879f0b02) (w 0x93c243827513e5 0x307474c897aa15b 0xd3c1ab878d0ea2 0x16cc2d58c1720be))) (q (q (w 0x46c09084f71cf2 0x441e87181af02b2 0x1e6477488511f65 0x1e343a88c1d0f2a) (w 0xac41d6834f06ae 0x441c60b85ab0b66 0x3ba687181af1cf2 0x1182883c041000d)) (q (w 0x1d743af86b7215a 0x2322856c78d0f22 0x442636186c51ab6 0x442e3c4872f101d) (w 0x19fc3108ee92201 0xd5c1a890aca21b 0x46c816905f069e 0x305c2d585b30242)))) (q (q (q (w 0x13dc0d78e7902b2 0x22e2816d0e30c42 0x19fc886902d063e 0xd3c6a78946a05b) (w 0x3ba41d685ab0cd2 0xac431081af1cf2 0x22fa6a7d0e31292 0x241c6a78ee9863e)) (q (w 0x32347f34d4fa05a 0x2632816c2b10756 0x1d04735498d8242 0x44361c0887ca15b) (w 0x23646a790ad11bd 0x2a4682b85811522 0xeb408d83572059 0xac40d7898d02b2))) (q (q (w 0x234c87188e52202 0x353e2348c0a931b 0x415c3cf898d11bd 0x5724c6c5811522) (w 0x2d8c4d34a9180ba 0x40b668e90810c1e 0x2aea4c6c98d11a9 0x11d444b510f835e)) (q (w 0x444e19f836ea223 0x27da888d1110f11 0x353c6f049f78ea2 0x425e10b9096a22b) (w 0x107a88bc3ed2065 0x1b8432e865b0436 0x143c0059116a233 0xdbc538911908be))))) (q (q (q (q (w 0x1e3435b86b51e36 0x2c0a88cc61d0f12 0x2d6a133c6b704ce 0x442c12786b52196) (w 0x44643ae875f04ce 0x2384334861d135a 0xe6c29c85110e7a 0x13dc8718f73084a)) (q (w 0x13dc4c288e2935b 0x40ac71449ad935a 0x16cc2d6849308b2 0x26b2815cf6b0a2e) (w 0x442477e49ada0ae 0xc7c88782b1118e 0x237c87184f71ee6 0x40ac46f50578f3e))) (q (q (w 0x26b43cf88e520ae 0x40ae1519048935b 0x263446a89ad11a5 0x38347fd45818b02) (w 0x74c176498d86fe 0x2fdc7cb8fd8935b 0x415e3a290969c1b 0x3a607485a50a1d)) (q (w 0x16961718a71069a 0x204a84bc0610459 0xa5c85850cb83a6 0x30b2054c0ab0152) (w 0x15947674c2d8056 0x31a63a18c689d9f 0x3d1258dc5631635 0x19ec83f4f458aba)))) (q (q (q (w 0x378e3d18de2a0ff 0x32ba80ac7a32029 0x19c46c14caf8e8a 0x29ce12b8a729b07) (w 0x338a871c4fd1da9 0xa3c0544ce38e86 0x364680a8d908153 0x3fca77ac2cb1de9)) (q (w 0x136c77a4ff38076 0x3a3e3cf8e8e9deb 0x182a2c0c3130b01 0x1bd2884c5d70b86) (w 0x1d7c87a4d4f9a9e 0x1c5287ac78d0f22 0x160288cc4d30db6 0x1b40af4581a13a))) (q (q (w 0x1c3288dc1ab213b 0x170c6ee511d9c36 0x1ccc185511f8eba 0x16044e551218e4e) (w 0x45424d86e08b03 0x84c02b820b089e 0x1b1476b420b882a 0x97437742138d96)) (q (w 0x448e0ec82f09397 0x22d25bccb790f35 0x3f0c4cf5125835e 0x44a63ce8da4a24f) (w 0x118255fc39f157d 0x10dc564512ba212 0x44b603985809593 0x1e02897c7271c49))))))) (q (q (q (q (q (q (w 0x14f2566c61d159a 0x3a5bcc38316f2 0xde43cd5131882a 0x1cdc899c6c30616) (w 0xfcc08b8661022a 0x44d63a2853d0a7e 0x441e29e91070a7d 0x17d47f9848906c5)) (q (w 0x46c2d9815f0a7a 0x6bc4f081590be6 0x29645dc436389ee 0x3fce397878c9773) (w 0x1e7489bc5770e9d 0x19c43a288e711b6 0x6bc5855139a25a 0x44ee7c68b089617))) (q (q (w 0x250a585cb0b11b1 0x44f64a5893f1c3a 0x236c46f8e1d11cd 0x25ba89fd12d0e8a) (w 0x2c2c89f879d0f46 0x282e0ed8a0a9617 0x44e4585866f11cd 0x44b446d4b0b916a)) (q (w 0x44fe16d82f0a273 0xd5c6568fb31ea1 0x1943e282f306a2 0x76c89f815f1fba) (w 0x3fa47d95141835e 0x17489f8f510f8a 0x3134409514380ca 0x46c0ac51459f66)))) (q (q (q (w 0x45141a883a6a28f 0x450c0e987c51f66 0x451c158805d00ca 0xd5c8a25143835e) (w 0x4504470514586a2 0xbcc0f18878a293 0x164429e514b85ba 0x390e42688511c86)) (q (w 0x16448a6c1210a7d 0x234a8a7c8511c86 0x12cc8a75149a292 0x45268a488d4a2a3) (w 0x454e8a0910f1289 0x2ba28aad10f1291 0x3a3c4b64ae98986 0x3ecc1d551579302))) (q (q (w 0x28bc1ab82b10f8a 0x44fc0af805d00ca 0x3a3c4b4515983b6 0x1b344e3515b92ee) (w 0xd5c1cf8ae70f36 0x13fc109515d86a2 0x1748ae82f2a2bf 0x76c158822f03b6)) (q (w 0x455c8ad864522b2 0x45663cf8e1ca2af 0x456e4c0895712da 0x3d5c4a1879f2279) (w 0x44f689682b103b6 0x76c89e8f571295 0x45644b4513d8562 0x44f28aec97712a6))))) (q (q (q (q (w 0x1d148ae915b22ae 0x4564486513da25a 0x24828abc9151212 0x44f4494891d22b2) (w 0x2c2c896914922ae 0x19d48a9513d8e8a 0x45248a08976a293 0x45265748906a283)) (q (w 0x450448a89130cea 0x19d4887891aa283 0x45068a089291206 0x282a8a9cdd908c1) (w 0x25b43cf915d8b92 0x4586896895712ea 0x250a8b1cab702bd 0x45960ed82b11eae))) (q (q (w 0x18547398dd921b5 0x45942b9879f0b92 0x236c8b09163033a 0x239c33a88e1225a) (w 0x269a86dc8d32282 0x185430788ed1bb2 0x269e2e4819d0342 0x15cc3cf891b1576)) (q (w 0x247448189210cea 0x44f48a090db1252 0x822585cb0b225a 0x2b9c11790db8072) (w 0xeac1c0880d1006 0x76c517835106ae 0x1d7444b4a2f8562 0x2c2e58588b495cf)))) (q (q (q (w 0x44a43ce86a90889 0xb46ab44458c3a 0x18ec819826b0f06 0x355e1ee8a43226e) (w 0x255c89ed14302bd 0x187489684451aae 0x45060d786690e7a 0x1aa42f28e6f0b09)) (q (w 0x434c5994e6fa252 0x44f2869c2b1152e 0x45047379155035e 0x36628a0c5390bda) (w 0x1aa42f28e6f1c3a 0x3666334873d0f3a 0x450446d915911bd 0x2c2c334873d225a))) (q (q (w 0x40cc0168d2c9cdf 0x19ac1ee8a430ae2 0x2b3470150338c3a 0x18328a0c6670d52) (w 0x39bc473514389b2 0x366457489129cdf 0x19a48ab8d57120e 0x39bc48a89090e7a)) (q (w 0x2c2c30e912d0a72 0x248486989269cdf 0x355c8ac891b1b32 0x2474481873d0cd2) (w 0x44b429c8e6f1252 0x247645a8b0b0c3a 0x1182585c319125d 0x11442c7840d07ae)))))) (q (q (q (q (q (w 0x17d42558bf1089e 0x16402e80650f92 0x19d40ed913f02be 0x1e475b4d998aee) (w 0x86c20a81451cdf 0x24e457a8d989d6f 0x2c2c89b87a10f3a 0x246439e8675225a)) (q (w 0x2c2c89b87a1126a 0x1cf448e912d0cea 0xc6455d892c9b33 0x455e18c8af4a1a7) (w 0xc6448c50d3a1a6 0x24746cc90d2a2c3 0x434e18c89329b33 0x26e439e8b0b1c3a))) (q (q (w 0x457449a51638eca 0x26e4896892f1266 0x36648b083190eca 0xc6448249b9923a) (w 0x458c57a815e9b33 0x24b4038912d0cd2 0x18745858d571b32 0xc6489686690e7a)) (q (w 0x22d448e8d991372 0x26e636c8714923b 0x30bc1688b0b975a 0x247648e88e6985f) (w 0xfa43df802d0a6d 0x2eb41dc89b89b33 0x139c73d867121ee 0xee63d385c90e8a)))) (q (q (q (w 0xafe1df82bf13f5 0x19c487b49b9869e 0xe6c196515d8e8a 0x458e48e91618e92) (w 0xcb2617c671185d 0x1c7466251658e92 0xecc177871522cf 0x45a6338915d069e)) (q (w 0xecc59dcb3b1759 0x45a445881bb057e 0x2c2c87b51698722 0x23f444e867105a2) (w 0xafa585c74522d2 0xe4416881bb1676 0x2cee4a488f1114a 0x249c4768c2f1141))) (q (q (w 0x17d42558b3b1616 0x2aec868815f00b2 0x14f427e8bf49617 0x2cee2fa84b31dae) (w 0x57c0ac80650236 0x2aec3228b0b1fba 0x3c5c2f985ab22ca 0x43745d64b0b923a)) (q (w 0x2fd6338915d06d6 0x12b42158f851ac1 0x26e41794c2f80ce 0x2cec44f80150376) (w 0x241c5fa89130992 0xdc08b85ab185e 0x5642f98ee10bea 0x23ac1c8914702be))))) (q (q (q (q (w 0x19145858903120a 0x2dca4dccf1722c6 0xb441df8bad042e 0x2c2e1c8889b11ca) (w 0x1d7c5388521088d 0x2fbc30e83dd0cd6 0x7a5b9c3bf058e 0x13545b9836b0766)) (q (w 0x23625b9c5cd081a 0x11840528b731ed6 0x236c2e685c51136 0x16ac1c88b0b0dca) (w 0x3cf25b9c8d1225a 0x1e3414582170e66 0x2fd67f983bf13f6 0x2eb446a82751f71))) (q (q (w 0xe447ee8bf5069e 0x67457a8b7311a2 0x26e446981ad0346 0x2fd643888e09373) (w 0x3ee6493887112e9 0x17d248ed1651239 0x2cec47250dd9cfa 0x57c0ac80650236)) (q (w 0x1e943228abb1fba 0x284c05e8794a2c7 0xbcc1788fbd0e3a 0x2cec7218015106a) (w 0x3b842fa80370966 0x2a840af81590be6 0x458c4818913228e 0x191448e839b0f4a)))) (q (q (q (w 0x435205ecf171372 0xf5286ac2f31f7a 0x451e7b58be108d6 0x17c463184fd17e1) (w 0x21047de887c98c7 0x17bc76486f70302 0x2abc424887b18c6 0x6063de87b90f92)) (q (w 0x318e10d84151cdd 0x3b5a737c2d70615 0x84c7265163891a 0x21148a351658a86) (w 0x7640ed8d5f0302 0x46c0a990d503a6 0x457a0c0d12d0eca 0x150c726807100ca))) (q (q (w 0x23540c0815b0a7e 0x2bd43d28fdd11ca 0x234c05e89b90c8a 0x26442468f48817b) (w 0x14fc2a18e4d09fa 0x39ba0c0caf11dc2 0x2eb4177892b042e 0x26e63a2834f06d6)) (q (w 0x3f92737c217049d 0x22d27a4c6910dce 0x40ac1d540bd817a 0x43567d9902b8752) (w 0x3a528a3c1d915f5 0x40cc4704e958ae2 0x2940cc515f91b2 0x290a8b5c5dd22d3)))))))) (q (q (q (q (q (q (q (w 0x3228b6c61d0cd6 0x45be0528199092e 0x45c635a83e30c81 0x1e344fd82172241) (w 0x2f446f49fb877e 0x26e64dc89fa817b 0x1a4435b887111f1 0xe2c5d6824f1ad2)) (q (w 0x47c4dc8391071e 0x26e63d385c9022e 0x45ce3d385c9057d 0x45d652990331159) (w 0x45cc4a286b71255 0xd3c6b491751d2a 0x26a417882ef03b6 0x26e40ad807100d6))) (q (q (w 0x40b24dcc7a70b92 0x1cdc4d980a90ae2 0xe444fd8bad20ae 0x14e408b811f11da) (w 0x40b63d385c90e8a 0x1ac48d8e951141 0x26e4816815b00e2 0x1bda4dcc7a70b92)) (q (w 0x234a816c25b04a6 0x1ac44e49b99372 0x57c0ac811f11d6 0x26e40ce81bf038e) (w 0x2f648e9139017a 0x22d20d9c7f70365 0xc7447340bd817a 0xa8c8a547f7817a)))) (q (q (q (w 0x26e660f8460923b 0x1bb28b9c7510695 0x39e446f51758976 0x6bc46f51778b56) (w 0x45ee1568fb2a2f3 0x45f630e81ef0f7d 0x1b0c08a872d0f75 0x1c6c4c8879506f2)) (q (w 0x8443ddc745226a 0x236a8bfc0bd226b 0x284c17851818b92 0x2abc6268aaaa307) (w 0xb741a88a131c42 0xe9a8c2c1210236 0x24760909185123a 0x25444ab8ae9127d))) (q (q (w 0x237c57a8de4a30b 0x14bc6bc83ef1d22 0x415c1bc8e330e62 0x3c226f2c7450616) (w 0x379439987391796 0x2f2e3a491770f6e 0x2f2c08b917902b1 0x2a844784bcb8422)) (q (w 0x3c6447b8a4d11fa 0x14e42c591851796 0x25225e5c749225a 0x11826f2d11b178e) (w 0x41248a551798836 0xa8c3668284a30b 0x1f5c103809f230a 0x27e3e28aaf100e))))) (q (q (q (q (w 0xe8c5eb8e5d0ded 0x150417783f30856 0x27e04f84ff05b6 0x5640ad801500be) (w 0x124c103c91d2306 0x379447288e111b2 0x87c322830b06f2 0x3c6433686770ce6)) (q (w 0x44b43a282112302 0x28437090b0850b 0xbfc8b589b30146 0x236488d889b037a) (w 0x1cdc10887450a72 0xa1633b8673050a 0xbfe1c0839f2295 0x124c033805f013e))) (q (q (w 0x191447288e111b2 0x45c0ac81ab02b6 0x19dc339821f050a 0x84433691811e32) (w 0x81a04fd12d017a 0x124c88d8f190c8a 0x56408d8c3e840f 0xa161778e21073e)) (q (w 0x5640ad805f05fd 0xa1416b830b022e 0xb7410383791f66 0x27c47e88f111f2) (w 0x1d1410f912d2302 0x3c6433b86730422 0xeb204fc0bd0cda 0x2352103c3a922f6)))) (q (q (q (w 0x19dc3398bcb013e 0x1fdc8bf80bd0cda 0x116434a9174813f 0x78443c428597ee) (w 0xf2c4fc47d785e6 0x3623fbc1e31c42 0x3acc42a491d85b6 0x27e629f8bc309fa)) (q (w 0x2f418a809f11ad 0x2f600b862e813f 0x1abc60f87311a55 0x81c12090489797) (w 0x39763e28de5a1aa 0x42c66f284b31c85 0x82a86ac14520ad 0x82e33b814500fa))) (q (q (w 0xc2a04fc09f1169 0xe8c6ff517585c6 0xb641774dff869e 0x20ae4158b3ea2f7) (w 0xeb2844d0891c99 0x45fe1ab82f304a6 0x461e39e8675226d 0x1c9c39787512039)) (q (w 0x462624a8460a03b 0x3b9e3c68f1b1dcd 0x198432e849f08c1 0x1d7429a820d07c6) (w 0x187439387310ebe 0x19b41338ee70cda 0x8362e488e10c3a 0x3cf2133c5711b9d)))))) (q (q (q (q (q (w 0x1cbc3998751198a 0x3b6c1718f3c998b 0x116c23d836f0dc2 0x1e2444b826f1e36) (w 0x38ca6e7ccc50f1a 0xde41cb87990ea2 0x84472488d11b9e 0xad41d64dcf91ae)) (q (w 0x1d445338cc49dcf 0x3b43108dce94cf 0x1b0c4ee4cc58b92 0x225644a8f2907e6) (w 0x27c0768cc50419 0x45c8448542841b 0x299c3c486b12172 0x84446b8e4911a2))) (q (q (w 0x237c2e4820d0ce6 0x33160de8d80841b 0x8ba446c1db1119 0x1c043964dcf855e) (w 0xf8c230472d9e12 0x236c106832c9e53 0x2a848a8420da25a 0x39e42fa8ee11bca)) (q (w 0x235c57a88e51bcb 0x19cc89a4f3d8c8a 0x45461068f3d2113 0x23826f2c1af1bc9) (w 0xf0434886a914fe 0x462e2c585371356 0xa946568c3f0301 0x462c8ae834f075a)))) (q (q (q (w 0x235c57a917715e2 0x6062f6853911a6 0x3cf261fc1af0751 0x3d407691510302) (w 0x236c106809f01de 0x82c43a4181a25a 0x53c72e420b8ae2 0x83607780f50242)) (q (w 0x225644a89f911c1 0x10d421983c514a9 0x124c106889494ab 0x3924468820b11b2) (w 0x3d407688d711ca 0x2f0c2468c668417 0x1eda44ac5431c9a 0x82e04f81810416))) (q (q (w 0xcb2633c05f02b9 0x237a105d1390416 0x82e0c0820b0f46 0x3934246803b1dad) (w 0x3bc07a81510a86 0x17b484487b69cbb 0x283c1c08ad69e7b 0x12b46b084fd17ee)) (q (w 0x82c79e832c95af 0x12ec79d41818302 0x13d427e88550a6a 0x26ca105c53f1786) (w 0x2eb482b87370152 0x2344609839113f6 0x124c1058117023e 0x237c47288d92302))))) (q (q (q (q (w 0x1d14896853911a6 0x40cc4d049fb862a 0xc544fd88df0ae2 0x60404f80f501da) (w 0x39663de8e5893f7 0x8bc13b88950242 0x238403881db1336 0x46041dc914111b2)) (q (w 0x191489688d311be 0xc5407780f50dca 0xee604f818113f6 0x3dac0a785ab0415) (w 0x27ee0768aa10926 0x399c11581db11c1 0x150c8b284f50086 0x2cea79ec8d90a7e))) (q (q (w 0x3bc07a8121029e 0x6740d18b729677 0x2cec0ae8ac71e7a 0x234c47289fb1cba) (w 0x3bc07a80ed0c8a 0x27c0c083b9062a 0x1eec10b8bac958f 0x14e48c5867122ba)) (q (w 0x6b45854b738bda 0x370c2f988d1033a 0xc544698b730b56 0x3b41dc8ac70dca) (w 0x44b446d8181013e 0xee43d388de8773 0x1bac2f84ac78302 0x3cf402185ab045a)))) (q (q (q (w 0x39748b285431c9a 0xc5446989fb1676 0x3d4076864511ca 0x13d429f49fb81de) (w 0x27ee3d289fa9617 0x236a59dc83b07a9 0x27c8968ac713f6 0x458a0c0c1810772)) (q (w 0x150c726807100ba 0x60446a43b982ba 0x27ee0908a908303 0x2642548c12118cd) (w 0x2254726853f0506 0x2b1e18e8180912b 0x1e7c2b98da71341 0x319e7ae822e96e7))) (q (q (w 0x27c0768b7311bd 0x15cc46f4e5d8302 0x60472e91291e7b 0x3d40d783b89cbb) (w 0x191446b88d301de 0x3e5456b85f48773 0x235a7aec0f501de 0x27c1dc88e5041a)) (q (w 0x3d72106ce5d158e 0x234c57a88d900e2 0x1b94894857711ae 0x27c0c08e5d041a) (w 0x236c0c08319158e 0x44a45b94181a25a 0xdf4656420d8ae6 0x23521dcc3ad0752))))))) (q (q (q (q (q (q (w 0xac463341818302 0x30a563c071035e 0x2aaa5b9c02b004a 0x22d272ec2ed03a6) (w 0x13f429f50338302 0x1ee43ec80fea113 0x1bd434e8fa8a273 0x215442084bb0dee)) (q (w 0x2abc0928bc29f53 0x454681b9164824b 0x1842a1803f1525 0x13fc29f43fd87fa) (w 0xff48aed139206e 0xff61588c7114a2 0x1e644c887591a8d 0x37fe6ff839f0976))) (q (q (w 0x44367f4910d074d 0xc2c44d80a11365 0xde480f88d1179a 0x1e3c1d58a4f0d22) (w 0x299c886834f1bfe 0xc6c46982b11fd2 0x239401a81390436 0x3b42e48745001e)) (q (w 0x460a050c1070206 0x3c1c0ed82d71be6 0x86c18d88d322be 0x1d14819800f0272) (w 0x40c08388df0142 0x1832050d03301da 0x1394230843b094a 0x141429b83e50056)))) (q (q (q (w 0x3eea533c5750a62 0x418c533800f1456 0xc6c4698b711136 0xf04298850711ca) (w 0x1832533c5750a6e 0x19942558f290946 0x2dfc02584350d1e 0x4e410d816700b2)) (q (w 0x14dc1e084250e8a 0x17245334bcd8aea 0xac415a889e94cf 0x1e241718b049bff) (w 0x2c16890830b0f1a 0x2848198a6711bd 0x15c253846094cf 0x10541eb821b0cca))) (q (q (w 0x1d1446c800f00f6 0x141428387351a5a 0x3c8c46c4fbb9752 0x23c27ddc5c91f76) (w 0x4d40078f231c8a 0x17247dd81170272 0x299c4e28ba90a0e 0x2860509033225a)) (q (w 0x237a02bc4a700ad 0xc5c46b40a18142 0x1a3c20d8f288273 0x27163ae901d17ae) (w 0x15e20d80570cc9 0x28605081392065 0x14fc27e8bc31f51 0x40cc89689e894cf))))) (q (q (q (q (w 0x2dc45bc80fc93d3 0x27fc18d868f02ce 0x21d41f480251236 0x13d44938745001e) (w 0xf045d485070e6a 0x2de681985751a5a 0x6742bf8bcd1235 0xc6c1bc82b10756)) (q (w 0x2de410d830b13fe 0x2ea439c87350a0a 0x1724493874513d2 0x40cc81790330aea) (w 0x35e22bfc0a11242 0x15fc08b8a2b1616 0x28449085c90aea 0x20e437840a1a066))) (q (q (w 0x39b42bfc6151ce6 0x1bc63d185750b92 0xd3c3c69173203d 0x2cc451d83ac93d3) (w 0x6e40ce88d313d2 0x40cc18d86f10386 0x27fe05087a30b92 0x34b46e383c12205)) (q (w 0x241449a8a0b01da 0x15d42e4831b2282 0x40cc4ff83170f46 0x415c12740a18142) (w 0x1ccc3af86b113ff 0x2f42515c78d0f22 0x282c4398a3b81da 0x21cc59382f296f3)))) (q (q (q (w 0x235405088de964f 0x2f361f78e088143 0x18546ee8dd90e62 0x3a3c08381610cd2) (w 0x8348ac85c90f3e 0x237c2bd91290e7a 0x28681985390142 0x26cc3c780a91fe1)) (q (w 0x1d14185912105c6 0x28446d40a98c3a 0x40dc4d440a1a25a 0xbcc00d834b2042) (w 0x76c439871d0e46 0x1d7c4ff420d979e 0x1e443c686b70e66 0x1034335844c8af7))) (q (q (w 0x23642bc83dd010e 0x15ec2d589bb1ed6 0x26ce44d88d1026a 0x130c7b58ec92075) (w 0x45b440a88d9110a 0x27fe31081d103a6 0xff4638803922a1 0xbcc117822905b6)) (q (w 0xff61588ef105da 0xf7433d8df71b19 0xb6c63d4bd18d52 0x14142974bd785e6) (w 0x199c5664df78b8a 0x1c7c29e4acd8d52 0x28ee51d8a7e9d93 0x2dde27a871f16ed)))))) (q (q (q (q (q (w 0x1c4a296c52d0c81 0x22b27ddc6b104c2 0x34142974ff18992 0x14f280fc7891af2) (w 0x1a1489b502f8e46 0x44de13b8c6ca21b 0x448416b85e30f19 0x149c31d45e38616)) (q (w 0x1cac3a5901ea2a3 0x1d74794474b8e4e 0x34ba781cd2f1e06 0x1b5c2938f290eba) (w 0x44a43548d5b1aa2 0x25a47af896a8a4f 0x714378501f921a 0x29fe1e08a7ea2bf))) (q (q (w 0x458e39886910a6a 0x34aa2bfce7b0afd 0x2f3c39887211c96 0x392e0ed85c916f2) (w 0xd3c6b491630f19 0x172450580ed1c96 0x15fa8b1c8e11c97 0x2a622bfc5c9076a)) (q (w 0x24945df8ea31586 0x246c49189030d16 0x248e398852e8d17 0x2b0e29a80ed1ec9) (w 0x14d28b2c4a30e25 0x2eb252dc64114b6 0x337c26b87130db6 0x337c796517386ca)))) (q (q (q (w 0x3b7a796c365175a 0x67455c517780e2 0x17242b88e7b1752 0x2ac2ee819a9573) (w 0x185c69c8d2aa307 0x1b643a286650e5e 0xfec1f98937042e 0x15c41e0892d1582)) (q (w 0x462e2e48ba90a6a 0x47c4778cb92305 0x1abc230853f022e 0x13d42828f0f1a56) (w 0x460e12685c90e62 0x46360ee83cb0c5d 0x93a87acbad21e9 0x1d7c6a690591bda))) (q (q (w 0x353633e86a90e5e 0x2f362e48d791799 0x307a6a6cd4d1e05 0x447c8a94c1f8af2) (w 0x17242ba81c50c2a 0x15d40e28e729bdb 0x65c071817a9ce7 0x106c33241978332)) (q (w 0x182a781c6dd0432 0x7fc53c515389a2 0x464606d810ca31f 0x37b62e48e731bd9) (w 0x39ce2b884dd0c15 0x27c42f2872f1b6d 0x179633c86a91a5e 0x2f326dbce4b1231))))) (q (q (q (q (w 0x1e3435791938e62 0x15fe2e4857f1ad2 0x44448cac3b50c29 0x465474851978f1a) (w 0x1cc45e6852f1bb2 0x15fe2e4857f232e 0x18aa8cac7311c11 0x26ac69686910782)) (q (w 0x3c6447551978b92 0x1c04230860b0bba 0x466641c85c90d5e 0x9848cdc6e30e25) (w 0x2f341b7845b1bb2 0x34ac398875f1e36 0x465c07691991ad2 0x465e30c839b0b92))) (q (q (w 0x46660ed8691191d 0x1d2c3a78e4b232d 0x238c2b991290b92 0x26128cbc5732252) (w 0x431a8cecd9d09ea 0x37648c950c789ae 0x36726ecc5c92222 0x36762b985c91b76)) (q (w 0x2ece3ae8bb31bed 0x35a43c686332329 0x375c70446338b92 0x36ee2e48f29214a) (w 0x323c1e28f4718c1 0x18640ed8a6d179e 0x2ee67528bb89baf 0x1f12704c46d07a1)))) (q (q (q (w 0xb6c00d8cad2042 0x21cc179872305b2 0x375a852c1db179e 0x3a8c39184fd0d9e) (w 0x464e46c8dd7930a 0x200c71384b91045 0x410427e86cf1172 0x265c4c28ea3062e)) (q (w 0x1864483890507f6 0x1b943b291929c4f 0xc5c8194e279c4e 0x389c46b82e711c6) (w 0x2846eb896a9c4f 0x1d94713890d1286 0x375e47082e70dca 0x1c8c713cf1d1df5))) (q (q (w 0x2614368919598ee 0x241c5cc8ea3132e 0x1b943b2919315e2 0xd3c16b8bce9d47) (w 0x234477288d8a327 0xa044f94ee595e2 0xe8c507879b0452 0x17cc24384b9073e)) (q (w 0x28ac2d589bb0be2 0x8341ab834f026a 0xb9c4719033029a 0x3b9446c81db15e2) (w 0x237c6eb8ea311a6 0xb0c00f420d91c2 0x370c45a4a2b8492 0x246c186892c9baf))))))))) (q (q (q (q (q (q (q (q (w 0x346416888a09d47 0xc5c81988bb0d16 0x8343a48c411232 0x3b9646f820d1d46) (w 0x2c2214ec29d0755 0x467e27e8759130a 0x14dc4d580111a09 0x48408d80ed184e)) (q (w 0x22d40388abb02ba 0x17cc2d583110b16 0x463a4912d0a72 0x6bc8d0c3111169) (w 0x235446980112347 0x4646c820d1dca 0x237a106c06f1b9d 0x141c69340118022))) (q (q (w 0x43226e7c53102ce 0x3b842f98c7b0b56 0x31ec8814ee5a25a 0x14fc81080cf1dca) (w 0x16ac50580ed16ee 0x76c8968ee10be6 0x15e47918dce9dcb 0x45c0a7819d116a)) (q (w 0x282c0768b770a7e 0x375c4684b7783b6 0x2ddc2d583171b9f 0x39c25bbc4251dca) (w 0x39c6505878901da 0x6b47968cc31135 0x12ac45a89bb0722 0x1a4473885ab0be2)))) (q (q (q (w 0x238c5368c8f0782 0x76c17383172066 0x235c5bb84251dca 0x4446b88d32072) (w 0x23425bbc8df11c2 0x10944698ee50352 0x29cc1748c8e9ce3 0x4292539c3ad2296)) (q (w 0x31c48ae50a58746 0x3c1c17f8a12a193 0x29e411780392192 0x76c77281af214a) (w 0x44b4738817d11a6 0x1947c64e71884a 0x1c94640cc8104fe 0x22d4471811b0c32))) (q (q (w 0x2ee418882df20ae 0x10408b88d111aa 0x14f429f834b0702 0x3bbc27e8759141e) (w 0x17cc77085ab1cfa 0x2bc489687650bea 0x2352772ce7111a6 0x3b940d790a5a342)) (q (w 0x23845bb80111ce2 0x19c4870401191be 0xa761c0829c96ef 0x17d40ce81971d79) (w 0x12ac24d84db092e 0x30244cb41979e5a 0x65c49b892d16b2 0x2b0c56683dd1e52))))) (q (q (q (q (w 0x1c9c3548f0905ce 0x27c43ae875f0e62 0x34bc3a8879906f2 0x246c5df8d86832f) (w 0x337c33d83c10e26 0xdac566910b14b6 0x1cbc4f886a906d2 0x2efe697875f0e62)) (q (w 0x65c5df8be31231 0x27c43a887950d86 0x3cb44dd41979a5e 0x1b0c8788712977f) (w 0x2efc5be87510f2a 0x9b400f4bbf8d52 0xd040c84c09818e 0x93c63787948323))) (q (q (w 0x31be5be8cd10ea2 0x17c42558bbf11ad 0x203a0cbc1970b56 0x27c4397836b06d2) (w 0x425dfc6a91a5e 0xa6c3894197832e 0x361e2fa83ad0956 0x227444c812d0331)) (q (w 0x4b624d849709b6 0x6c40968fbb06dd 0x1b0c6c3819d035e 0x1e64778879506f2) (w 0xb9c56183e91e52 0x1d4439886a90736 0xd3c697875d0ebe 0xbec29a412d93e2)))) (q (q (q (w 0x4b446a4497976e 0x1b0c8d18d86825b 0x1d441a7812d0f2a 0x4b63548d2f13e2) (w 0xdbc88981350321 0x31bc1738c090596 0x22d444d80a51456 0x6740d889bb11a2)) (q (w 0x39e42f885f30956 0x16ac1cd86a91b42 0x30220c8c12d0b9a 0x296405584db0586) (w 0x23544dd88d11136 0x17cc0ce81a90362 0x93a055c5cd0b56 0x136c05281f11456))) (q (q (w 0x26ec468889b0a5a 0x6740d481b111aa 0x334439787330be6 0x17340c880ab16fa) (w 0x1aa40cb812d0b56 0x93a008c8df0022 0x354c18540ab8586 0x2234470412d86f2)) (q (w 0x436c1144191869e 0x234c0c888d4832f 0x86420f41918d22 0x307c347865d0cb6) (w 0x2eb44888219a066 0x244c4828461167a 0x2de447042c38a72 0x8645d6449b869e)))))) (q (q (q (q (q (w 0x126c48c8461178a 0x1d743ca86c30586 0x1c9c39787310ea2 0x1d2429c81910f12) (w 0x23520c8c01117c6 0x225c39888d30936 0x440c88be308b6 0x2fbc053801e8323)) (q (w 0x40840bf8006814f 0xb6c4d4814f0036 0x2f3c17987231426 0x2eb2003c87303b6) (w 0x29e1b58365014e 0x12ac49384c91142 0x25d40538ff08433 0x235c2308219000e))) (q (q (w 0x17cc2f8819d0956 0x17344698be3069e 0x440c885ab0b8a 0x6460e082be814f) (w 0x40ca0e0ca3b1415 0x29844b988ad0322 0x1e343a88975167a 0x40cc0c888a08433)) (q (w 0x7044938bc514c2 0x1cc43c886910432 0x1d443cc83790f2a 0x2cf44b942198f1a) (w 0x27c5e281c11f72 0x14d429780ed02ca 0x67478986bd1d22 0x1e643ca83790432)))) (q (q (q (w 0x1d4439887910d22 0x29c469830d0f1a 0x3c4c35e409f8022 0x11946a3892682cb) (w 0x2644316862b03b6 0x70485989748383 0x1e2c34886bd04a2 0x283c4c887510e32)) (q (w 0x1b1447241c18f32 0xc5c10cd03311c6 0x5943c587510f2a 0x17c40ce81c106f2) (w 0x419c45a41658be6 0x31c05289ba8383 0x1e643a8878b04e2 0xb1c1bc83af071a))) (q (q (w 0x12ac1908dcf0382 0x5942f985f1033a 0x234c04f85ab0b9a 0x27e46b8011014e) (w 0x81c3758bf710a1 0x3b8473e88e5075a 0x1c47040a78bea 0x7060d78165a14a)) (q (w 0x29c0d7816511a5 0x596008809f069e 0x390c60188071831 0x14f429f80412162) (w 0x2cf4777820789fa 0x1e641ce88e51542 0x16ac73e878d0ea2 0xa742f985f51dc2))))) (q (q (q (q (w 0x234c8968765014e 0xe7c0e040a795e2 0x7063c687510f32 0x21c690813502cd) (w 0x22d405284ab0af2 0x3dac2f888d111b2 0x7042d5889b1376 0x6bc0d481b111ca)) (q (w 0x59446980a7033a 0x235204fc011013e 0x30f459e40a797c6 0x2cf4471413593fa) (w 0x7063ac903302cb 0x44b43b28eef062e 0x39f477085f306d2 0x409a161c8e50bea))) (q (q (w 0x76481b42c78346 0x322417782ed029e 0x1e54726871d0e32 0xc5c10c903311c6) (w 0xb1e1b4834f058e 0x29a190c7511939 0x4416188d3058e 0xb1e20784608587)) (q (w 0x3baa161c2c311ad 0x1c6c4c2436989ea 0x15e4297438d967a 0x44472449b87ba) (w 0x126c0c888a489b7 0x23ea0c8c78d0e62 0x399c0dd80ed1e2e 0x22bc4648947057e)))) (q (q (q (w 0x14b60c8878d0e62 0x14b435ec30d2065 0x2cf43cc83790322 0x29842d5878d0ea2) (w 0x27c26d8aa10be6 0x248c3c641918586 0x6b415f88ae8a5b 0x2cf43cc88c906f2)) (q (w 0xafe0ce878d0ea2 0x9f45f888370269 0x8647e289fd17ee 0x16ac2f88dd711c6) (w 0x118215fd033057e 0x19ac46c488d9e06 0xc5c18682be912f 0x644161801111ca))) (q (q (w 0x64657a88bc8023 0x1332008c01111ad 0x39f44308851233e 0xea42fa8ee11f66) (w 0xafe1d682a5055e 0x234a161c2c70891 0xd3c00882c797ba 0x3e9c37a44cd89b6)) (q (w 0x238a491c6c516be 0x2054442892313fe 0x44b43b283fd03a6 0x27c1c08af10c42) (w 0x6bc46982b1074e 0x441a784db099a 0x6bc45a831111aa 0x20ca1fec011099a))))))) (q (q (q (q (q (q (w 0x2d7c1034247848e 0x16ac2598f491dde 0x2a842f98ee10bea 0x44b43b28bdd053a) (w 0x238a103caf10562 0x3f8c36288b51366 0x6bc86082b114a2 0xda46c644cd840e)) (q (w 0x15e40438d2102ce 0x234446c84d5014a 0x26ec44d8f6b116a 0x6740d784cd0b56) (w 0xac452890c1040e 0x441fe84db11a6 0xc845af4011813e 0x4446f4087967a))) (q (q (w 0x27e85a84548023 0x2c2443087c5130a 0x1d640d783572092 0x14fc08d8a0f0702) (w 0x48c092420789fa 0x325c61841259786 0x443d288d68643 0x2f5c43943698bda)) (q (w 0x1eda1fec1db179e 0x443a48455862e 0x357a266c3690bda 0x19458844db80ca) (w 0x1b1c20083929247 0x301463286309367 0x31646b083cb03ba 0x30c42f985f1035a)))) (q (q (q (w 0x28ae1b488e493ff 0x1e6c30c8fcb0269 0xc34819821911c6 0x30c44128dc31066) (w 0x28ac45a912d0eca 0x219210cc369099a 0xa84154875b0f86 0x17c437a87950b7e)) (q (w 0x1d9410c84b30d96 0x86651588d3225a 0x1334515830d0381 0x10408d82128383) (w 0x18ac38f853d0a7e 0xc8423581dd1f3a 0x12fc34a85f10dda 0x22d40e0821908a6))) (q (q (w 0x133489687651456 0x443a487b711a6 0x70647083690bda 0x29e411780392191) (w 0x2352109c1db2032 0x32b410982198622 0x21446d0887b15e2 0x44b43b28c311022)) (q (w 0x1b940a688d30382 0x8a440490da8643 0x1b540eb8f8d1122 0x77413f4a2b9612) (w 0x1924392822901aa 0xe7c0038a2b0c32 0x14fc29e80410742 0x10ac89d40078702))))) (q (q (q (q (w 0x4004721427f930a 0xe0415f9049073a 0x429415fc5f50be6 0x2fdc00385f504fe) (w 0x1045788759141e 0xc8427e853d0a7e 0x1b940a688d30382 0x1c6430c8b088643)) (q (w 0x11ac31581d783ae 0x18c2515c46f192e 0x11a4232862b03ae 0x7041908a2b0be2) (w 0x42920ebc6e511a6 0x21b44408cad0426 0x1d942f885bf10d6 0x1b940a688d3225a))) (q (q (w 0x6a4578845708a6 0x84e0e081d721ba 0x84c244848b13b9 0x443a487b703ae) (w 0x75e0e0839b0bda 0x44b43b289ff1169 0x84e37281d711a6 0x1e543cc8af1000d)) (q (w 0x13f42fa85f10b26 0x21ae0eb88b48643 0x32fa13fc27f0a79 0x32043928619229e) (w 0x283c5fb829d057e 0x21ac08d827f15e2 0x14fc02085f30b26 0x84c19084fd0a7a)))) (q (q (q (w 0x9fe46981c10dca 0x1d64507800717ed 0x84c27e827f15e2 0x437437288d30382) (w 0x1e0eb81c1224a 0x70400391251dc1 0x7041cd87b703ae 0x23842f680110e92)) (q (w 0x31c41528b08800f 0x437455d8ad7130a 0x14fc08d81af0bea 0x27f413e81348383) (w 0x1b0c38841359f8a 0x1e5414186d483af 0x9fe38d89910427 0xafe1b48ce50be9))) (q (q (w 0x15e4223866b11c5 0x112a190c8d907ba 0x45b433581d10fda 0x19411646d587ba) (w 0x1b544648d5f0412 0x201c427832111b2 0x2cf43758e43080e 0xfcc02082bf11ca)) (q (w 0x2fdc29e853f0506 0x3bbc27e8759141e 0x17cc2fa84ab21ba 0x234c1b4912d0eca) (w 0x239215fcee1000e 0x187434643218f4a 0x1a440e886410c86 0x2e2c37b822f0782)))))) (q (q (q (q (q (w 0xda621282b300de 0xc862f683210021 0xe3435ec6bd11c5 0x4e40c881390642) (w 0x39a409a46d5857e 0x1c6c362898717ee 0x12fc61b46eb967a 0x22d23f6c6c50dd6)) (q (w 0xedc3f6486b8346 0x44190886b0d7a 0xede15f84cd0bda 0x238c30e866b0c75) (w 0x1e0c2f884bf0dd6 0xf7443583b70b56 0x4436a88d90642 0x1c15f84cd0bda))) (q (q (w 0x64615f84cd0322 0x150a15fc1d10f01 0x26141fd871f2082 0xfcc69384488643) (w 0x3c8c24d84f50a7a 0x17cc2fa85ab0956 0xede6fe857907ba 0x2c241528feb0759)) (q (w 0x14f44c2842b11a6 0x12b477784fd0b26 0x17cc770912d0eca 0x42a446c85f50322) (w 0xe6c2f680110e92 0xede00383b70322 0x44b43b290dd1861 0x3b840e044cd9dc2)))) (q (q (q (w 0x13f42c988b511b2 0x22ea0e0c5f3099a 0xd3c17d815f05e6 0x3b6c02c878f01da) (w 0x18ec22581d10e5e 0x7041ee867b1fde 0x133427e853d07e6 0x12ac2f985ab0d52)) (q (w 0x1d2446987b70bea 0xe6c00385ed0022 0x1d248548191076e 0x6441cd85ed0022) (w 0x13fc03087b88383 0x219429e8433002e 0x30c42df83f51dfe 0x33487287ba85f7))) (q (q (w 0x14ec31d910707d2 0x238c44a86670c3a 0x10d403483b787f6 0x17c417d846b085e) (w 0x6bc0d4912d0eca 0x1aa446981910382 0xafc11742fb800e 0xafe1fd842b11c6)) (q (w 0x13fc13f8c89024d 0xafc29e85430e3e 0x1f944478af1195a 0x12b425c8851104a) (w 0x7040d781a905f6 0x1c35488d30322 0xe840ea822e824f 0xedc3cc8b0900d2))))) (q (q (q (q (w 0x14f422b81a9035e 0x1d6435484fd130a 0x6440e08007024e 0x1182093c8d911a6) (w 0x226c60f807b1dea 0x41c39a800f03ee 0x2f446fb863b0212 0x15e46fe867b1fde)) (q (w 0x1c354812707ba 0x1edc0c881c10362 0xe6c2f680110e92 0xf7479040078322) (w 0x1d248548006824f 0x6441cd85ed0022 0x1e0c881c1224a 0x13f440188631ced))) (q (q (w 0x2152008c9850642 0x1c6c27e88051ef6 0x27e20c8c9850642 0xc6c00341c187ea) (w 0xafe3d28dcc83ab 0x15e4045868308a1 0x135423042fb87ba 0x13361878926876f)) (q (w 0x10cc217801707a9 0x1af639a8a688b7f 0x1b5607a80ef0f91 0x112a375c1d51169) (w 0x1f323f2c68307ba 0x5640ae84ff01ea 0x1fb62a184030a7e 0x218e003821f0321)))) (q (q (q (w 0x56427e80f51931 0x219677085f30a7e 0x438c4da84011ddd 0x1ef442f809e90d7) (w 0xb641c488311066 0x191c090811b0e4a 0x2fdc29f853d0506 0x3bbc27e8593141e)) (q (w 0x3b84435886321ba 0x1d9489685f50be6 0x2fdc411409f8dd6 0x217e09a86c51062) (w 0x3b84435809f0966 0x44b43b285f50be6 0x27e003905d0dd6 0x1c04f8315126d))) (q (q (w 0x219204fc1d52066 0x5742a184b50076 0x3bba3f6c5f50fda 0x218e38f84fd1a1e) (w 0x251433e86a90e21 0xeb4392829b14e6 0x81c1c086c30c8e 0x12ac5788a0f17ee)) (q (w 0x3bbc2c9853b0242 0x17d4770821f0fda 0x17cc3b2912d0802 0x2c440f180bc840f) (w 0x22146498ebe817b 0x186405e87c9108a 0x219658887c48c8f 0xf743f2823b0c85)))))))) (q (q (q (q (q (q (w 0x81c34388e10d52 0xfcc09086470956 0x87c00887ed0236 0x17cc2fa8ee1000e) (w 0x23943b2912d0dd6 0x3bbc2c98b3c8023 0x218c4c3853d0022 0x17d4770912d0eca)) (q (w 0x4604f88d50be6 0x17d46178f5d02bd 0x29745fb42079dc2 0x453c4478eef141e) (w 0x249486e8de5040e 0x17d42f98ee10022 0x1bac8968765013e 0x1a008c1d52066))) (q (q (w 0x290a008c011061e 0x219c003409f8d06 0x1e3758011035e 0x1132008cdf708c1) (w 0x22c6fe83dd2262 0x18ea0ead17d0af2 0x81e277847508e2 0x125423086bd183d)) (q (w 0x22c17d8df7089a 0xc2a045c3dd0af2 0x164e39b87290462 0x40ca323c0dd0219) (w 0x7568b681d503da 0x281c4828e4b1269 0x7b681186f122be 0x22e44638e4b1175)))) (q (q (q (w 0x22f20f6d02303da 0x36dc49a46bd861a 0x1fb65858ab88dd7 0x218e8b98f2914b5) (w 0xfec560486786d6 0x220600388de90d7 0x249e35481611355 0x5342ba86f103da)) (q (w 0x218a4d5c7a30b92 0xdac39787310eba 0x22f43548e031f6a 0x1e8c2e4800703da) (w 0x458c66f868a90c7 0x27763d183650d17 0x1a2a375c7a30dd5 0x1bac4ee878d0ebe))) (q (q (w 0x234c3d185c90e92 0x220400389ab10c6 0x1aa43d188668d17 0x1d74398872f1c06) (w 0x2b0a433c5c91f6a 0x24641fd8071188e 0x3ed43988867125a 0x26ac43188d30d16)) (q (w 0x22043d185c9000e 0x219c34548639882 0xc344408863126e 0x22b2345c863126e) (w 0x218e3d188a11c96 0x14b4357810707dd 0xeb41a78d691b8e 0x17244698863055e))))) (q (q (q (q (w 0x70c0ce85750f46 0x15d437889270de2 0x1a2c8b087a30b92 0x6f452943ef9102) (w 0xeb415788a48de3 0x23c474e819d037a 0xd3c1e08f2910d6 0x17247da875d1c06)) (q (w 0x46841f7486791c6 0xf2c5788bea924f 0x21ac4708b991f1a 0x238c46c80711d36) (w 0x249e34588d3124e 0x448436d82870e25 0x23ac6a98bb91972 0x1bc421849ab9d4a))) (q (q (w 0x232445b83fb1d3a 0x135c4d58867117e 0xd2c1e083e91e52 0x1cc43a8875d092e) (w 0x249c3548e031f6a 0x172434583ef0622 0x24121f7c8810f46 0x392c4764497a1be)) (q (w 0x125c37581bf11f2 0x1c0f687ed023e 0x17243d183ef1cf6 0x19ec88e41ed9102) (w 0x26e2345c6a907ba 0x23bc8c190c72212 0x2ee445e87ed023e 0x7b47528311061a)))) (q (q (q (w 0x15c4273868b0b92 0x14e444087a307de 0x6e44f48df083db 0x1c3a4832d033a) (w 0xe6c2e487a31cf6 0xd3c0b08dc68dd7 0x70c43182af075a 0x1bac196819d0f46)) (q (w 0x17243d18e7b0e92 0x17245e546eb8736 0x27dc1a546f18ae2 0x431c89547ed9662) (w 0x17243f688b710c7 0x392446847ed8f46 0xc4437887ed10c6 0x67434581ed0dd6))) (q (q (w 0xfbc2b884e71cf6 0x14e444085c90f46 0xfbe1c6891283db 0x238c46c838d11c9) (w 0x232a375c1ed0d17 0xaa4123438d871a 0x21c09a82010eb6 0x1b147698fc5167a)) (q (w 0x4242ba89a0826b 0x1fb66af8844848f 0x1a545ae8e0d0c99 0x18643628cfd0d2e) (w 0x219e0838d8a90c7 0x132c1d680b5045d 0x302c42e825d04b6 0x37842348f991046)))))) (q (q (q (q (q (w 0x1b141588bf716be 0x23b61e08bb6816b 0x3ecc42e8bc70995 0x1a5c34a88511046) (w 0x217a42ec6ef0dea 0x1b147698cfd0d2a 0x1e9c6f6485f9366 0x249e29c89391196)) (q (w 0x14e449a8ded118d 0x26e62e480869357 0x91e45e82471231 0x37b45d081c71d29) (w 0x26ac50582471372 0x172429c89a101da 0x2462123c9270ae2 0xc4463f833107fa))) (q (q (w 0x2d745a98bf71fb2 0x33f434b86951f26 0x1e9c45e89350d8a 0x10948968927048e) (w 0x249e7188450848f 0x2394470886311a5 0x1bac44088d3048e 0x4d4469424783da)) (q (w 0x220412388e50b92 0x217c49a413583da 0x7b409a87a71272 0x4d6123888111a6) (w 0x12e228804b088d 0x217242fc1ed11c9 0x1c4d986c517ee 0xac43758247084a)))) (q (q (q (w 0x2d4469813510be 0x1c3b2813510be 0x4d646986eb084a 0xbbc3908221010d) (w 0xd3c05386c505e6 0x3b42b883dd0a5a 0x21e47285c904ce 0x21e04387a711ad)) (q (w 0x1c3b280b511c9 0x21e0438621084a 0x4d2053c1450615 0x7b44698881010e) (w 0xc54043c8e30dd6 0x41044cb40b591ae 0x21a09ac61907f6 0x88645a81ed8636))) (q (q (w 0x3bec7b782ad16bd 0x26cc5a98bf70806 0xe041be86c516ba 0x100c38e8e26848f) (w 0xdf45a983930f2a 0x465429e452d8702 0x2ab2375c6490a86 0x1b4478e8c770236)) (q (w 0x1e6c5788a131452 0x3f9a42fca131eea 0x14fc4d484ff1e3a 0x323c2368a728a7f) (w 0x46140f0814f0c5e 0x1f143928fb32092 0x100c29f811b0a76 0x14b43c986eb0c9e))))) (q (q (q (q (w 0x14b61c0837d0c32 0x405e80f505fd 0x1b9405ec6190a5a 0x3d8217fc76510be) (w 0x3a6c4cb813518ee 0x4d40338cba826b 0xc3c5b2413587f6 0x1e8c2e486f11d4e)) (q (w 0x14b4187891a8a5b 0x87c17f821f026a 0x88405a88811c92 0x150a09ac8e1010e) (w 0x3aaa17fc1210806 0x91c05e452d89fe 0x2f610f876510be 0x91e10f82470999))) (q (q (w 0x100c42e8c8b2189 0x3d9c5fb8b5318fe 0x239436289b316ba 0x87c00380bd048e) (w 0x4842018b36817b 0x21c05e88e0848f 0x2d61108135016a 0x2f62e48d4d1f69)) (q (w 0x3a82045c6830115 0x4d636287970e32 0x886043821f13a1 0x2d7a05ec7a30179) (w 0x200c15688230d3a 0xfc29dc2051df6 0xfec2498b370ca2 0xe041be86c517ee)))) (w 0x141c6cc810c8a7f 0x1a0c6b282670e6a 0x34ec5c90ae2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1139527811834060887),(8,9335025395928359600324),(15,62871669684270893737582734),(20,98967322140813),(30,8412530502476195242009),(37,8560262142083443753095),(43,609136323133350497794323972231),(57,8120885333),(67,9335088446320591970391),(69,9335083942723179585689),(72,900812294652559497),(73,116560313385109),(74,123615026522593184941719582),(79,8449626716386238996644),(80,1139537711398125655),(83,9076653866061976035463),(84,23112570688101369780689708677646502388654062952598),(85,1085469776657350801),(88,4503205020737253030085446568378502),(90,76473044619837022843756631),(93,4501496501875354517541),(94,9335137994716412027049),(96,4868332964281059952614886513688712),(104,9076838520244573429910),(105,1751951388109856789),(116,117661972979867),(126,1013398437112299536),(136,123160269340830),(138,1071984270166769830),(146,1787976885721096196),(147,8449599694788474642580),(150,9076599816268907839551),(152,1040449724912705683),(153,999917878962077846),(154,508963388580765758),(156,1253440),(178,15436038257),(192,9335092931777203462169),(200,463918595475841064),(203,88859811093664354722414601),(217,14942295063412919697424),(219,65289410566464070132859025),(224,34155881038269468035432452),(234,626467786099367271071049130071),(235,8892393620597372223599),(246,9335088446319585337431),(253,557139516457718221803860828308),(259,594281345004146902877802709192),(261,299483876587890043319226034568254086889476),(262,328798509677707281),(265,13503566162689427882047),(268,1253428),(272,76473044552232448616300568),(274,68723839295520),(275,1121523314164293729),(291,495452589698260999),(303,71335183677961894102442152),(307,8449622216635707891860),(319,1648379043114541134),(322,15053052131384805146697),(326,5192923324204900820964112870932630),(329,549707643026093256057979797638),(334,35737282355232),(341,292766964148019217),(351,76473450484245892672528553),(353,539807146797449369332682391687),(355,756666864167780384),(366,454899300049461268),(368,7748447747163028619411),(381,8449568166842304110745),(383,56630687506439),(400,1324114921134825512),(401,16711688244),(404,414379000178581529),(405,16710631448),(411,68727060865116),(412,722987208043732520057752944644),(413,14429642884),(414,12953264180),(420,1108009767241474203),(421,8187813919),(431,8187682863),(433,3579060210200840708116),(436,5030631862141673035567899817091089),(440,138551351550132),(442,138551150149807),(443,8188207151),(454,8855121759154632990744),(457,60480052568134),(460,105565935476894),(466,292766964349403167),(475,981899631423725713),(476,1819489987612450848),(478,8302025743298712903873),(503,8855193816748670918696),(504,586853704731496090487578239174),(510,250089278182088114108220383238),(524,74357129229057803783684231),(532,418877101442646084),(541,62870046267194771252543621),(546,626472924403044530714580517032),(554,1157561459784024217),(556,224306412503116),(583,495443793135919174),(584,968384434159108228),(585,62128246087753),(587,8301791526421677801502),(589,8449599694789079015577),(608,563003284902903825),(614,131952737648692),(621,15089828488003660734473),(624,7969916788280344584325),(626,123709689569425),(640,14351972260597132320786),(650,22542538678277),(659,633901773859769369270167445601),(662,5838675987),(669,18777434751503896350008839696172769286),(671,34155954825245762471321640),(681,1013428127551529110),(684,7969952822025367494789),(695,1121515609998917656),(701,633901773195632533371029282966),(703,633901773084934052332917293249),(704,139096274690133),(707,77380144655278989490208928),(713,1022421580360491158),(722,619039843447665090482360778939),(735,97926681115946059326627910),(753,5192923330551761360416920465481764),(754,77380587629366377950445736),(756,68726255394893),(767,74357239909522245437104278),(781,213861857525859),(785,68725651497020),(786,436892599463755784),(793,633901773269419512416526049468),(803,810733155279609988),(815,68725181653069),(817,9076770979995400183955),(837,131956832010327),(846,626466879183569567022136500376),(847,1837521980522930254),(862,99516003385368),(874,1842001386330562566),(918,5192923329041268353362563037552806),(933,633901773859796389218060247240),(938,319778115947659271),(947,27203967239142594794635270),(953,130300517253180),(954,563012082607030332),(960,1085497268072390820),(988,213856219611140),(989,127558852329559),(990,216055242866692),(991,8560320698775009263749),(992,594271667546310231512334934025),(993,213858904293420),(994,222652312633348),(995,3318039),(996,224851335888900),(997,59380406575172),(998,21762140573662811898560516),(999,3318025),(1000,9076843046387410583687),(1001,727946524651288886296765857798),(1002,67076719501344),(1003,30527590793274302167826436),(1005,3252501),(1006,68726255132717),(1007,3350805),(1008,3186967),(1010,69218862422772157221511304),(1011,62129319837744),(1012,3350807),(1014,1463717709329129476),(1015,3318043),(1016,3350811),(1019,454903698095767557),(1021,3252517),(1023,3350821),(1024,3186983),(1026,3252519),(1028,3350823),(1029,1787960941393371154),(1030,216057927548972),(1031,71335183677961894102401192),(1032,213861052039244),(1033,222105241501740),(1034,224854020571180),(1038,414377896640176147),(1040,3350833),(1041,216060075294796),(1042,220458121805900),(1043,77380144799411771899855008),(1045,5050929130352703849243490825650342),(1047,3350845),(1051,3350847),(1052,77380587593325485431103688),(1054,990910129817329812),(1055,3252549),(1056,1783487578738401321),(1057,3318085),(1059,3187015),(1061,3252551),(1062,3318087),(1064,222657145061452),(1065,218259904036963),(1066,217709342736460),(1067,224307217989731),(1068,222108194734179),(1069,302086689357514680561196957728),(1072,3318097),(1074,122405694734981950330699782),(1075,4706086068968265545804269367795861),(1077,3800421132488487018521),(1078,3318109),(1080,486444288650321940),(1081,454900949786730537),(1082,9335065928324669931654),(1083,138542827675701),(1084,18135842856281024290144260),(1086,18135842856281025699545094),(1088,1139533865322225751),(1091,8892362091552025682056),(1092,9076838520244573225095),(1094,74357461319995124302078087),(1097,1044962122311188646),(1098,4132530087506586288132),(1099,128108608659528),(1142,77380587570812985120424005),(1166,3025504733163744821267),(1169,238713322386694149),(1171,70125999554385140944240776),(1173,12953575596),(1218,56630687973449),(1219,56630687973455),(1220,84122438606985),(1221,1024062),(1222,30830006760653594594369542),(1223,563009333223923780),(1224,679998),(1225,110511187443849),(1226,382838957635182617),(1227,56630687899670),(1228,382835107532316694),(1229,454892702174330888),(1230,131401304367238),(1231,67077793439806),(1232,633901773527669425848832401556),(1233,102265185853589),(1234,328780366661992465),(1235,42540427871885339337343057334399934489),(1236,5838888982),(1238,270245118056177705),(1239,108312969494662),(1240,8389361724),(1242,47833453682713),(1243,1157564209166024768),(1245,139103053717710),(1246,8006751685094735937600),(1247,977347095474798616),(1248,8302025742199402438809),(1249,33854018585810625662386222),(1250,2821385952321448669251534879840742422269190206),(1251,3763397025106856566790),(1252,454910297179234340),(1253,508967235126427693),(1254,8707894651363880632489),(1255,10268180520),(1256,4295295000),(1257,74357498236005668642955430),(1258,8523368657784919367830),(1259,1024110),(1260,9187491976835109216406),(1261,901203),(1263,8302007727800893153481),(1264,47834460618772),(1265,8389509182),(1266,1013428127148531847),(1267,9334908288592877338778),(1269,8117540287063462060180),(1270,77380440019376194557911200),(1271,901171),(1272,9445872508951536042172),(1273,3320765255823988736044),(1274,117110136283270),(1277,391835709717291015),(1278,7584145470),(1280,1253416),(1281,15089571773478917521414),(1282,9445872508950931939516),(1284,9076770979995400429718),(1285,77380587498685011130130452),(1286,8302007728899599098006),(1287,745534),(1288,77380587593335931865440464),(1289,507955),(1290,1139534415481462938),(1291,77380587521269540660576461),(1292,46733808001044),(1293,131407076188334),(1294,77380144857964063808397509),(1295,8043753310768959438996),(1296,810742502202318989),(1297,77379554463061318557016224),(1298,67623522172948),(1299,77380587593332631719485609),(1302,609139345669368572183893950536),(1303,279805280213431181176075452436),(1304,117108257235078),(1305,64987179116064012466552977),(1306,562985691106394148),(1307,97317584117820),(1308,8389492796),(1310,68725651284021),(1311,16710533144),(1312,9335025395928628052164),(1313,8560320698775009566884),(1314,117112150016204),(1315,9076816018191838306482),(1316,45633759518740),(1317,83023128215684),(1318,711652310518341665),(1319,35737349390367),(1321,900803498021822473),(1322,2048746225472978488259036617703428),(1323,76171182117838041390874820),(1324,139100905971886),(1327,138555311210687),(1329,623994323909329235074650570885),(1330,30226466255621554296102916),(1331,279800745893093430471828881412),(1332,9335097462319832735945),(1333,9335097462319832735908),(1334,463926291520200745),(1335,68726255427661),(1336,1126026915603955899),(1338,76171403451734880096239771),(1339,70125667467947571225436293),(1340,454892702644117542),(1341,8389492828),(1342,9335160511064878760114),(1343,887268506998317097),(1344,70126147164364328548991125),(1345,508960090381426720),(1346,1126004373065261210),(1347,328785314934104086),(1348,1153058409375523029),(1349,633901471333153050184327495884),(1350,562985691106377760),(1351,4612122903328927907865),(1352,391853301903335431),(1353,508942494772543496),(1354,4169292959168036388889),(1355,4169401049959085973529),(1356,360328107062009881),(1357,7342313101425507639321),(1358,7379206571978593189913),(1359,563017031214440493),(1360,62128917127200),(1361,131945757810729),(1362,67626139820052),(1363,4612100396326712680473),(1364,563003285440045109),(1365,217707194990636),(1366,2140029502323630850052),(1367,218254266122244),(1368,136903559659584),(1369,50583239548948),(1370,414377898519330836),(1371,109953914445833),(1373,328785314934104084),(1374,454910296508121096),(1375,4538191810746502094868),(1376,328801260268757017),(1378,2039860),(1379,279803768023138994761872121877),(1380,954878033323925636),(1381,563009333223923732),(1382,76473450461726243993059496),(1383,8412616116498780954676),(1384,563017029805252677),(1385,33854018585804027250196524),(1386,88520819679252),(1388,141303956250688),(1389,88512363921416),(1390,954875284611965093),(1391,851279296895164548),(1392,2039872),(1393,382835108740366361),(1394,1126035161941164199),(1395,77380587588826833874542796),(1396,508960089106292761),(1397,138004615659709),(1398,382835107532316680),(1399,68725651243059),(1400,532539),(1401,563000534983155732),(1402,105559626096665),(1403,98961750958101),(1404,900799097895395409),(1405,10847144905045612494854),(1406,127007083520086),(1407,756683907134595081),(1408,1787951593732325385),(1409,9335097462319832473764),(1410,5192923330551761369437315873947798),(1411,8191075032088595030158),(1412,4501510013223724130348),(1414,3726571094801937383449),(1415,1026853703946412052),(1416,238708374114467845),(1417,1126035161941188755),(1418,68725987041312),(1419,1040437078246555688),(1420,116556621946973),(1421,122060220833945),(1422,563017031214342189),(1423,113260906021007),(1424,292766963879641105),(1425,68010194889103605864071327),(1426,67625669918740),(1427,544758907138594382882588139556),(1428,68010194893611054185111712),(1429,130299712094256),(1430,972895731307806868),(1431,59380406312996),(1432,35738154696735),(1433,328789163828887577),(1434,60480052420678),(1435,495452589698629654),(1436,508946894765105169),(1437,14315123807345938309124),(1438,8188207207),(1439,1121523316177813670),(1440,1135012672032972972),(1441,74357239914028594649227462),(1442,9076811514592278274246),(1443,633901768398830479986183807017),(1444,118761685827731),(1445,401455),(1446,563009333827960868),(1447,2662705),(1448,900799093062967305),(1449,60480052568102),(1450,131957435981998),(1451,4095641104608263618604),(1452,56630687899686),(1453,1071984270167023791),(1455,62129655570480),(1456,67627347927110),(1457,77380587521266241387438240),(1459,77380144799411771631329440),(1460,77379554463065167451390111),(1461,563017031214735420),(1462,563012082606833700),(1463,508946894630887441),(1464,508946894631018513),(1465,7674732831760427630725),(1466,9076811516241478590614),(1467,9445818460256972906672),(1469,38551993393280761245843148327401603204),(1470,9445872513900143747260),(1471,9076843046387410083975),(1472,7969952822025031950489),(1473,108307264643080),(1474,77380144857962415681773744),(1475,130303671771268),(1476,8892371100950437871782),(1478,463918595878494230),(1479,495452589698654246),(1480,70126220906302428157116551),(1481,1080943079768596521),(1482,9076816013242291151026),(1483,56631627399206),(1484,463926292795432998),(1485,1139531664621158509),(1486,8389140511),(1487,8855301943827497287845),(1488,8855121781692070961176),(1489,71939277553794800009076881),(1490,72846304040972138493051015),(1491,8855337958878606925848),(1492,9335065929974743187604),(1493,8892375604550803497161),(1494,139101174472878),(1495,1062976521021980836),(1496,8855301925678172479529),(1497,633901773269419509667948331221),(1498,1130533264211607716),(1499,77380587570812985120686244),(1500,9445872508950931742894),(1501,463918595274170393),(1502,250093509938992619872183500836),(1503,633901773564580930594052513960),(1504,14647106647829904506884),(1508,77380144799411771899838671),(1510,626466576952128180762808254664),(1511,454896551270432809),(1512,76473450452711899523522708),(1513,4612194980714644938793),(1514,77380513806358535904559166),(1516,4169401060404647960601),(1517,7969961827575153287318),(1518,508942496047636512),(1519,3136320334185749331972),(1520,508960089106317320),(1522,508960090381459488),(1523,1080994217999302821),(1524,382843355748802580),(1525,31131979875570177766735876),(1526,131399223705648),(1527,106115355779217),(1528,1837530776884428881),(1529,499953440211329074),(1530,1026880092225478676),(1531,901211),(1532,1837530777756901457),(1533,9261373529272213880982),(1534,968379483134885918),(1535,118210855485512),(1536,508960089911697440),(1537,4575067281746565644332),(1538,454889953395154949),(1539,3172975101312455720964),(1541,37480722248671019093557292),(1542,50583642480660),(1543,68725651243067),(1544,15089576277628300705796),(1545,106113677393950),(1546,53332421550148),(1547,53332421550112),(1549,123153691680853),(1550,1130540411238801505),(1552,4501460462632102674469),(1553,14647097623035846582297),(1554,25692551701197325070286852),(1555,3099287203109908037636),(1556,14831853600),(1557,2056254),(1558,13221855373),(1560,4575211414528975290444),(1561,4169419068205819101221),(1562,77380144848943668265959486),(1564,8855473066865012113432),(1565,3726625152843020312601),(1567,436884902144081945),(1568,1482816),(1569,683368291046315804709298962436),(1570,483359),(1572,563012082607071317),(1573,68727060865084),(1574,7583809583),(1575,1040449725718405270),(1576,103366241058964),(1577,1837537375027994656),(1578,9076766462650535428255),(1579,33853465129440271045066768),(1580,33853243727977340482420752),(1581,77380587498732848476881044),(1582,35737349513248),(1583,463926292661289037),(1584,37480832969667857997201452),(1585,8523301073000156242055),(1587,19647000139804861551255560),(1588,1071983720276877513),(1589,167679415926828),(1590,33852284393686771224117264),(1592,26391030702085),(1593,633901773564598933445542281278),(1594,1040453574143418569),(1595,56631627014151),(1596,981902929958609095),(1597,25390246441303524251942918),(1598,9076798001594171465878),(1599,7382483003),(1601,167681563672652),(1602,37936372719621),(1603,990910129817288852),(1604,56631425687559),(1605,56631627227183),(1606,382828510462550021),(1607,59380540940324),(1608,18610672678221916912980718385530798089),(1610,59380540940356),(1611,55531578957860),(1613,96114104160348151795269662),(1614,1153060609606778989),(1615,76170591758970140204089492),(1616,436896998315204629),(1617,240186060173064955812898922521),(1618,33853944789827131569438764),(1619,68010047270111171421732997),(1620,210467337800197694562903515161),(1621,68725986992160),(1622,1819489987478298665),(1623,1085495069049110703),(1624,999917878962176132),(1625,972895731106521223),(1626,3320765255824458498092),(1627,563005484866117705),(1628,12819202207),(1630,56631627382820),(1632,139105066926284),(1633,77380144655278989489987729),(1634,76473450434700800018342033),(1635,70126220906306276918108296),(1636,72846304000439192561197192),(1637,132505782591689),(1638,68916741670855888258367620),(1639,138553499295951),(1640,9445872508951535780027),(1641,9445872513900143411373),(1642,77380587633869974691815598),(1643,53331616145440),(1644,436895898267099168),(1645,1121517267924459668),(1646,81915763957768),(1647,132504104681649),(1648,9076798001593969074199),(1649,70126220933327874010955926),(1651,486444291670548557),(1652,968391031363379333),(1653,70125667467949770584162437),(1654,68726725247067),(1655,8560262142083443769477),(1656,574473094970082798742581878982),(1657,7382507551),(1658,7969952822025031950483),(1659,68727060881470),(1660,138555311235258),(1661,972895730300665988),(1663,999917878962102407),(1664,118211661054084),(1665,131957436063918),(1666,1067478469435760772),(1667,12027664488512367419431),(1668,13466573575556983988228),(1669,277331515718200808123054522372),(1670,56631426162767),(1671,463924644199129120),(1672,114912320364612),(1673,7674638256168252850309),(1674,563017030878896181),(1675,33853944789819433645621292),(1676,53331213099025),(1677,77379554490087314904653984),(1678,77379554463060768935116959),(1679,8389533799),(1680,66800826099900788803485832),(1681,1035950524204638342),(1682,563012083211083824),(1683,905307647540011140),(1684,1040450275608436883),(1685,9335178533710866424028),(1686,9335065929974743072916),(1687,9445872513900143747292),(1688,1035941177416278153),(1689,4990042282926429514369593045598345),(1690,9076811512392851906713),(1691,77380144830940816776732848),(1692,130298906689604),(1693,9076798002144061571225),(1694,131404995559591),(1695,4990042280206309504225034221305990),(1696,508963389319012425),(1697,30225949719762040749342724),(1698,76473782494107423842148511),(1700,8892375604550803300525),(1701,9187550532977523703905),(1703,2515298598551167508531403343396908),(1704,1121526065091354820),(1705,10671546500),(1706,9076770979996407218326),(1707,42041886295825899222089921275677278376),(1708,1121523316177813639),(1709,1121527164602982497),(1710,8188207183),(1711,1842020078028251140),(1712,27204041026120539168776196),(1713,1031445275377049801),(1714,8449622216635707965641),(1715,1035925232349929606),(1716,9445872506202488479932),(1717,77380144848956865694474416),(1718,972895731307823239),(1719,4612194978516762697760),(1720,77380144799411770624311449),(1721,77380144799411771564171424),(1722,9224480049372071608498),(1723,4612194980714980483113),(1724,990910679573217413),(1725,8449631216137508806790),(1726,436884899660742676),(1727,77380144799411771899830473),(1728,76473450434700800018350225),(1729,9076883578784056991945),(1730,8781695141208057897161),(1732,633893310161393813069164175510),(1733,70126147096801536703266948),(1734,8449581680390569533588),(1735,70126220906306276448305288),(1736,5132046386948807711423298992128176),(1737,505138779740014902056903049349),(1738,9076770979996205965462),(1739,1121518367436087446),(1740,70126147164368727669645445),(1741,1153058409308422345),(1742,77380587629359780612186260),(1743,972894631594926228),(1745,292768063391268881),(1746,1153058409979633880),(1747,1153058409308528856),(1748,9076798002144061571207),(1749,8302007728900203028615),(1750,8191327264457945768071),(1751,1121518367436087431),(1752,131957436178606),(1753,1121528813937500375),(1754,9335137996365948010660),(1756,9445872513898734264517),(1757,633901773121827541580049457358),(1758,9335137999112780685444),(1759,1139528917520589001),(1760,986407079945396372),(1761,53332488216601),(1762,70126220906298579530875015),(1764,1013432526134534290),(1765,35738154688537),(1768,8449599694788474871961),(1769,138554573168781),(1770,8449581680389965119635),(1772,5192923328738667936553635034046664),(1773,8781695141207319584934),(1774,42540427933789595410134828272081092761),(1775,1135039063399170237),(1776,508967236401635369),(1777,9335137996365679403184),(1779,70126147119328882568274118),(1780,8892362086054467592393),(1781,1062977070777794597),(1783,534855084371945943980223701127),(1785,1107983376009314367),(1786,9076798003793396162710),(1787,1139531116745236676),(1788,131407076245681),(1789,72846340934460285912645768),(1790,1031441426146336915),(1791,756683909819277361),(1792,138550612819992),(1793,9335137994716412084412),(1794,968378385436033174),(1795,1008928926910234782),(1796,11953981098307493601284),(1797,1139548160517439581),(1799,71335072983970160288530573),(1800,4612122903329531928601),(1801,65289853509024612403519621),(1802,8523395679932774531204),(1803,131957436039345),(1804,47834460635158),(1805,591805464962424588981524570308),(1806,9445854497302006997205),(1807,5192893616968946859784893688610984),(1808,454892702778163205),(1809,10847149439983603220486),(1810,74357830281905344559308966),(1812,1842018980395655174),(1813,959366236768223379),(1814,901253294632539205489865859109),(1815,119859586490514),(1816,123709689569481),(1817,9445872513898734149806),(1818,549711270947254738863902572686),(1819,563017029805056045),(1820,77380144799410672119316625),(1821,1013431976379072665),(1822,8449626711987856973988),(1823,33853944789819433645621285),(1824,563000534513369133),(1826,47833118138390),(1827,14832083004),(1828,47833118138393),(1829,633901773564549396592580796457),(1830,7382687766),(1831,68725584339004),(1832,184665178586120209),(1833,184668477859242001),(1834,9335097462319832539309),(1835,1031442526463664276),(1836,30829121195326570865147908),(1837,76473782525632611971645460),(1838,119685870012375052243550249),(1839,131957435777167),(1840,490936345016475718),(1841,563003285574426644),(1842,391851652703002645),(1843,8449599694789079015572),(1845,9445854497301805670601),(1846,77380144799410671112683673),(1847,127006076666023),(1849,77379554490089514330595529),(1850,1031423831544316038),(1852,53332488495129),(1853,77380144799410671918325920),(1855,14026547232),(1856,68726725025845),(1857,463893304023654407),(1858,8523364151435908554902),(1859,77380144799411771630887057),(1860,1139534415213011092),(1861,9224493560170953719986),(1862,77380144848956864553394321),(1863,1139547610426384585),(1864,1153060606586691772),(1865,328785314464317460),(1867,995412079304810661),(1868,4501469474229873811500),(1869,463918595274121235),(1871,576945348160505239364827390100),(1872,495452590436966473),(1873,109955995140148),(1874,9445872508950931742893),(1875,77380144799411771899814089),(1876,207996898847158476719700115462),(1878,116560313360519),(1879,31133160660864922755940356),(1880,9445872513898734067886),(1881,508962288800735305),(1882,66498779337646440900370566),(1883,1040442025512673415),(1884,88255274414892394825711620),(1885,6644490262),(1886,86871083065377),(1888,53332421533776),(1889,62127776063527),(1890,7583981647),(1891,1139534415213011140),(1892,6644490310),(1893,67103352950413652806238343),(1894,8523409190731656716435),(1895,1040455223679312073),(1896,68010268423848631332905102),(1897,60478978252825),(1898,47834258989081),(1899,30830486416546749686530052),(1900,77380587633869427217891501),(1901,1022438075987951764),(1902,292751019887214600),(1903,391848903789715464),(1904,6510190624),(1905,9335174030110970544343),(1907,508942496047562769),(1908,136902620020760),(1910,34088887427092),(1911,37480131907821365780660300),(1912,53330676514847),(1913,8412679160296561352741),(1915,8892402627796626940069),(1916,247606143699950350403966746630),(1917,2140029502325107515398),(1918,508967237542551600),(1920,122060287959187),(1921,9076838540037728886919),(1922,77380587570810235804811452),(1923,454892702778335252),(1924,1153060608667254963),(1925,86863633391633),(1926,116551789518869),(1927,14161494171),(1928,3542193746401240399948),(1929,9445800424966601416864),(1930,47834259382345),(1932,391848903789715476),(1933,105565801316527),(1934,454899300049502253),(1935,10847149441632870662167),(1937,990909029500002437),(1938,66498890031625530464845957),(1939,3726656680787848798228),(1940,1031444175731146949),(1941,454892702644117512),(1942,633901773564598933446817489085),(1943,436899746758729745),(1944,139625333820366856),(1945,382835107062530056),(1946,37783101318059662709833774),(1947,22972247214602081519443974),(1948,77379554481080115716956305),(1949,887253111956381721),(1950,136903762026592),(1951,549493036447842323),(1952,35737349382169),(1953,9187491977934352736390),(1954,1139534415213011077),(1955,55531914371117),(1957,56630687899710),(1958,31131795439656287464644612),(1959,4612122914324849532953),(1960,436884902143983641),(1961,161082346160172),(1962,68726725238869),(1963,328789163828871193),(1964,334876068736615116461166612390952561721492),(1965,1035941177416278183),(1967,486445391383273513),(1968,162179173105668),(1969,309518561313305554164793163820),(1970,633901773564567414845756317716),(1971,508963389520404553),(1972,60480052453449),(1973,62128917282889),(1974,382843355748802585),(1976,1035941177416278159),(1977,454910297112125460),(1979,222852783928994738480156295172),(1980,68723436593188),(1981,8188125263),(1982,802210535703367721661031981077),(1983,3726625148993857298457),(1984,68010194889106355112902815),(1985,309515537338333352333466976260),(1986,6107619398),(1987,56630956449865),(1988,25993860706286415682519044),(1989,722987208006830026910370938884),(1990,454899299512557576),(1991,68726725025851),(1992,454917444138770437),(1993,463926292795170823),(1994,436891499951816712),(1995,7382507579),(1997,309518258602149726851275538476),(1998,360328106927792153),(1999,283753167957860360),(2000,508942496182009897),(2001,68726724976693),(2002,309517654139239919536151314476),(2004,119687825511375798970826793),(2005,508942496182009901),(2006,62129789599789),(2007,307043285439372167850207330377),(2008,37480242588286357860892692),(2009,222105711403052),(2010,9335178533710396661980),(2011,508946893221715985),(2013,77380587593335930254500013),(2014,499771),(2015,91816603738182),(2016,77380144857966263972266129),(2017,67627347927078),(2018,7584145446),(2019,33551012273072582468943916),(2020,4575080794195117850668),(2022,67627549253702),(2023,508950742452011053),(2024,436884902143926289),(2025,68725986992188),(2026,8191250673024489439367),(2027,14647097629632178044934),(2029,62129655373895),(2030,391835709247488007),(2031,319781964573900807),(2032,563017030409134125),(2034,1139540462862303342),(2036,292763115857453076),(2038,123616465476733266517180420),(2039,9335137994714801275044),(2041,1153060608063275196),(2042,441403896880578610),(2043,315820256148460409418912161107197832716433),(2044,995412079304810628),(2045,1783461190794838047),(2046,8389255239),(2047,68725315878991),(2049,70126147164364328548991108),(2050,1567320846489067599),(2051,283753167957860388),(2052,4612176961917619044372),(2053,2951807851952473432101),(2054,72846304040972138493558980),(2055,2028451434957481429006789376000004),(2056,125351036977176),(2057,224305472921662),(2058,9335137994716411928752),(2059,490917101146767368),(2061,1035923583082487951),(2062,1130531065322324030),(2063,69521647352037471857410101),(2065,1157564208629153856),(2066,123314603001751481291939888),(2067,1581080),(2068,495452588557590569),(2069,14905478154053499658272),(2070,62127776047141),(2071,5839044659),(2072,1085497268072390852),(2073,1139537711398584407),(2074,10773389486384832880644),(2076,1581108),(2077,508966136890007593),(2078,8388993063),(2079,360328107061862407),(2081,67077793480751),(2082,348489191385925354324619846342153684394153),(2083,67623992074276),(2084,1819489987679658030),(2085,87421308944516),(2086,8264952076524132671509),(2087,563000534983155748),(2088,79169199546393),(2089,8855247886883912065045),(2090,98966247743509),(2091,1040429382202810518),(2092,132503634845865),(2093,10847149441632870662150),(2095,2028451434957481460533086279319558),(2096,8993669139),(2097,123705863905296),(2098,508963388110798895),(2099,79171347030041),(2100,62129655373872),(2101,67077793103919),(2102,1013432526336262303),(2103,83568588398613),(2104,490925348289396781),(2105,1819522976518250549),(2106,76473450434700800018735264),(2107,1157557610485874752),(2108,67074571862063),(2109,62129655119919),(2110,5111761501465225093730987721425028),(2111,1085493418036633764),(2112,139103322218702),(2113,62129655259183),(2114,609136625549358410579149946928),(2115,574473699433001609407595872390),(2116,6107619350),(2117,3136216737647807332357),(2118,1112516666678870180),(2119,3800470672084522532871),(2120,37782363340203724858834988),(2121,72846082621492610465308804),(2122,19647369056666438735020036),(2123,328789163828887559),(2124,77380144799410672119685280),(2125,77380144848956864352297136),(2126,328780366661976081),(2127,454911396825079828),(2128,8892407130297883828398),(2129,7584145499),(2131,722987208486467894123423760388),(2133,30225285519868054475153412),(2134,1153058409174278345),(2135,62128917176352),(2139,74356538820639858382471311),(2140,72846340961457692071944342),(2141,4575080794195117850661),(2142,4575080795294830805029),(2143,141304224751712),(2145,4169450593402942365729),(2149,14905230449475850674213),(2150,9445746396615621009568),(2151,1035887294701543465),(2152,436871705521192977),(2153,136904230830144),(2154,1040429382202810503),(2155,4868293345967529398097962876371080),(2156,292756517445337105),(2157,1324114368627269641),(2158,53332153065504),(2161,50033617788953),(2163,8560320698774204096645),(2164,77380587377136757714043040),(2165,77380587593330981982445756),(2166,1044962122512343215),(2167,7584145507),(2169,141304224686200),(2170,9445872508950931841198),(2171,633901773749088905377800224956),(2172,382838957232390169),(2173,136904633532440),(2174,9445818463007429484711),(2175,76473819464168312550514860),(2176,2039832),(2178,76473745654667421163258044),(2181,5192923327529889708908190853595304),(2182,9445854497302610878665),(2183,3578997148809330630676),(2184,77380587633869427754893521),(2185,864796144500637868),(2186,20605326119331164229889256190248321065),(2187,42041541452770861791971978035911262340),(2188,77380144830928721678827695),(2189,328798508603834385),(2191,5192923328738667936555284502855833),(2193,238718270792957957),(2194,83569393803297),(2195,508967237945114662),(2196,1139547611097522392),(2198,16979255381),(2199,75868987556423631027691686),(2201,1108016911919399062),(2202,127558852354135),(2203,33852284393686771089858576),(2204,3099161102320341663748),(2206,2292152471876795013740459003682836),(2207,29139474219027),(2208,626470506182461410585037144232),(2209,68010268698602297288294545),(2210,1819516376227225653),(2211,88859811116179601865359365),(2212,60452489595700313713868825),(2213,30527775292244086690578438),(2214,47834258939911),(2216,71335183677961896854233301),(2217,77379554490089514531938505),(2218,594271669280470820821989007380),(2219,136895707488281),(2220,9335174032859749687509),(2221,626472017671790775265550663764),(2225,633901773564562913996048867369),(2226,77380144848951916751347888),(2227,1957939),(2228,67103020796430335752716433),(2229,68009715161141307633746065),(2230,1040457422299799716),(2231,512564606734553706001419346056),(2232,9335083949870810767524),(2234,1107989974488498326),(2235,3210062267335139647513),(2236,1040451374381850759),(2237,32989308690452),(2239,292763115857379348),(2240,139103322218580),(2241,344405802881432332671889069914371004039193),(2243,1153058409308397769),(2244,119860794851527),(2245,23112682186380850518198150611432964279166128431129),(2246,454917443333464069),(2247,752156666665238569),(2248,810731505945059460),(2249,851278742642139177),(2251,1569464773670070267932866882879613042565289173492737417241),(2252,1067409743314067497),(2253,633898146602645627224366383278),(2254,626472923812667611025783840841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695527 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a8438c853f133d 0x232c362869d117e 0x88444080bd03da 0xb9c05a8087043e) (w 0x2314192892083db 0x886003808703da 0x1a76043821f139d 0x4d2192c3251235)) (q (w 0x1a7419284cd0a7e 0x2f40f6821f0116 0x22e04380b50442 0x27e6b28735013d) (w 0x7b4045830f1175 0xc5449c408b810e 0x12ec0338432826b 0x81440188230f7a))) (q (q (w 0x194438c879704fa 0x124c1238bf71d42 0xfec74d81350d8a 0x4d644080bd043e) (w 0x3c65c820f014d 0x1ce428381eb03de 0x23bc6b2809f0e56 0x1b147698315125a)) (q (w 0x2f42e4813511ca 0x21c05a808b1102 0x4d611d8450813f 0xab41ab907116bd) (w 0xa8c6a7908283db 0x1b14726420f8482 0xc96877864a8443 0x83c7e28af10a75)))) (q (q (q (w 0xc943628bf70802 0x1d9447286c5048e 0x220405e8621043e 0x22c04f8087016a) (w 0x2a12045c8e3010f 0x284045409f8716 0x7042a14007800e 0x2d618880068143)) (q (w 0x2f63c78be705f9 0x2f443a888d14b1 0x24d48c1918a817b 0x3a945dc830d120a) (w 0x2d435e85c90f46 0x22d20e0c0071102 0x28dc3084325816a 0x107c26b849d0e2a))) (q (q (w 0x3b6c1a78d050012 0x32bc87b81151a56 0x1e8c2e4853921fe 0x133610b86d90e8a) (w 0x415c1cb818f0531 0x63e724821711a2 0x6240ae807111e1 0xde41858299022e)) (q (w 0x184229dc19d0752 0xd3c469853b031e 0x34ac3c687010e06 0x85c36c87450f46) (w 0x2b0446c418f9c92 0x14d41f983c111a6 0x63c39787310cca 0x1b6410b8325099a))))) (q (q (q (q (w 0x22c3a28ea51772 0x17243d181c105be 0x415a0c7c0071102 0x3a0e0c8eb1aa6) (w 0x1d74357866522f2 0xbdc3c687911fe6 0x1d145dc86d9042e 0x1e8c0c781050216)) (q (w 0x220400385c90116 0x13366208006831f 0x1f0229dc2b11ead 0x299a29fcedf0342) (w 0xe9c82b837d022e 0xac42498a59180a 0x392447088e511a2 0x1a7646c82df069e))) (q (q (w 0x1af60388aa3045d 0x1a7462881d111b2 0x1c045832511a6 0x82234ec4cd031e) (w 0x1f2440382850502 0x124c6028b330f8a 0x46c47088e50562 0x23647ee807102b6)) (q (w 0x1a7407688b511a6 0x22c322818f099a 0xf5c05e418f816a 0x1cc439c87350a0a) (w 0x17245d48d2d0e56 0x32bc52c40bd8ae2 0x2ea40fd873518b6 0x172475286710ae2)))) (q (q (q (w 0x2e944fa42858f46 0xa14076815f00b2 0x1e8c73d819d064a 0x15c400385c90116) (w 0x29a142c881031e 0x318c44d40a78436 0x1ac08b89f511a2 0x3b478c815f02b2)) (q (w 0x234475b889a8d3b 0x234c34e81ab13ea 0x22d405e80ed1e32 0x2d4003808b050a) (w 0x2d62668881031e 0x2d405ec30f000d 0x1e3c31c82fc816b 0xa161f48640831f))) (q (q (w 0x35144e287770c81 0x296231cc2f906f2 0x3ca40c7800f1e06 0x1ce4283850507d2) (w 0x2704696872b0e62 0x172430e85750212 0x1aa487e912e831f 0x1a7630e8fb50cce)) (q (w 0x8bc0ad80190415 0x415c1588493022e 0x14fc16f88d111ca 0x1a74469832500e2) (w 0xd3c04580b50b92 0x2204266800714b2 0xa160fa82848417 0x22e472482df0381)))))) (q (q (q (q (q (w 0x1a7686a88b68383 0x2c4c00790d511a1 0x22d429f874505be 0x1e143bd82850382) (w 0xd3c52c820b0f46 0x1334003818f0c3a 0x82e04580b51102 0x354c5898889001d)) (q (w 0x93c475875f072a 0x704724874505be 0x22c05a861d1172 0x1a740918e448383) (w 0x200c3de80cd001e 0x336322827521b6 0x1e3c34886352109 0x7fc066824f0ebe))) (q (q (w 0x8bc114806900c2 0x232c158874505be 0x1724701808b0c3a 0x7c40fa81c103a2) (w 0x70435e8007016a 0x31440e881f103ea 0x63c2e4820b1c06 0x2d444084cd000e)) (q (w 0xbdc00340cd8116 0x86c31c80a88247 0x45c4fa88d10af6 0x1c455d815b033a) (w 0x380c1928f1911a6 0x14e406680ed0246 0x1c2e4861d0e92 0x22c05a8881099a)))) (q (q (q (w 0x111a054c0bd11b2 0x4140078e31082a 0x17242b881fb1bee 0x1adc00381f51102) (w 0xf74335863b03aa 0x2d430e80a922da 0x22e47380078116 0x22a054c3ef1221)) (q (w 0x2b8404540b5863e 0x33618c8936817b 0x6bc2fa84b90321 0x178a091c9111172) (w 0x45c7a583791852 0x7fc0ed81af02ba 0x1d0447080711732 0x48c47188b50116))) (q (q (w 0x1a247b3915a8247 0x2f409188de831f 0x1e741c64123816a 0x1c8794191919a) (w 0x1f147c68fb28383 0x455407780f51e96 0x25d40388b990406 0x6440e080a9152e)) (q (w 0x2d405e800707f6 0x2b1c51740a98246 0x23243ce81af12f6 0x2a44be89731222) (w 0x48c05a80bd000e 0x1e743a0818e8153 0x2a44b5896912de 0x2364003912d0246))))) (q (q (q (q (w 0xc7c48a40a991aa 0x392c4bb40b5800e 0x1c05a831f0f46 0x116c2f540b5916a) (w 0x185439881b9179a 0x376488f8ddd0c16 0x260205ec5750b92 0x1e7c091c9771ece)) (q (w 0x1c29c80bd031f 0x15cc3a5874e817b 0x2f4466879f0323 0x172400380b50d12) (w 0x15fc48240b58152 0x24544878573232e 0x458a05ec7a3000e 0x2d405480bd0f46))) (q (q (w 0x6440038122816b 0x2d4344818f0b92 0x43ea05ac0a9000e 0x456449b8689232e) (w 0x1e7c2b9874b0afe 0x1c05a897d12e6 0x22fa05ac0a90b92 0x24b4344831f232e)) (q (w 0x15cc3a5857f22b2 0x2d44a589450f3e 0x2d605485c9000e 0x1c44d38cdd2339) (w 0x15cc2bf8919147e 0x249448d89030f3e 0x1c05480b51252 0x2a4189808a8153)))) (q (q (q (w 0x40ec314822e8153 0x2d626182b117c2 0x40ca05ec1b11135 0xc4c054808b063e) (w 0x4f474240a98116 0x76c1e3862e8247 0x140c2ae8550831f 0x362485b81988323)) (q (w 0x1e8c74381b90e72 0x4f43a385691a6a 0x75608b815a8383 0x16320fdccef001d) (w 0x292428d420b8a06 0xc963ce852685ef 0x3bda1c6c6750cb5 0x92422d84df0dc6))) (q (q (w 0x13363488d1487df 0x149e2eb85c10c19 0x14fe29b88670a5d 0x34322bdc5dd2285) (w 0xd040ba45e39d92 0x1e3431cc18301c6 0x1af6873800e8d3b 0x139c4f2843d2222)) (q (w 0x117c41c84f08dd7 0x359488846f188ba 0x170c3ae86f109ce 0x3b64375836e8e07) (w 0x37d409987290f1a 0x285434e816f02e2 0x183c0df875d08ba 0x1bae2e1860b09ce))))))) (q (q (q (q (q (q (w 0x2564381c5050e05 0xf1c30c8d388e97 0x1d0c4bb878912fa 0x252c2788df51f6a) (w 0x259450a86eb0306 0x117422f874b225a 0x183c0de860b0eba 0x3b8c46e46eb8b86)) (q (w 0x117422f84f10e02 0x1d2e3ae85c30f12 0x1dee27390ad2221 0x1d2e3ae85c30e96) (w 0x1b44aa83fb0865 0x24fc89488c1114e 0x117422f84f10de2 0x1d2c2c0877b0956))) (q (q (w 0x6e4305875d0dd6 0x16062e1860f037a 0x44b4375c00711b5 0x1d2e77389628de3) (w 0x10f46fa8e752119 0x10f64f28133086e 0x10f4498874b1151 0x160437884e72222)) (q (w 0xd3c30581bd033a 0x5c41b7818302de 0x1e24137860f037e 0x5be3ae85c30f1a) (w 0x1d0c7ad8299049d 0x237422f8df50266 0x5bc27887090dfa 0x5c40c18187030a)))) (q (q (q (w 0x1604378845d08be 0x9bc305860f037a 0x1d742e187890f1a 0x5bc50a88dc82df) (w 0x23720b7c5810de2 0x1d1c2aa4183a25a 0x142450a860f0d3a 0x6162e1875d0306)) (q (w 0x5d4099800d0841 0x61e3c683410c72 0x37d221ec3090cb9 0x117c0c387430d3a) (w 0x5bc2e1860f0eba 0x1c0c46d4187942a 0x182c30781c30b03 0x26920e1c1850b86))) (q (q (w 0x229c4a7893f023e 0x18e638188f31182 0x1a7649780071261 0x247c2d483671345) (w 0x1d7400385051752 0x39244a747038b86 0x1e3438188f31182 0x18e40e3869d0eba)) (q (w 0x182c0ce816f0386 0x6140c385c30c1e 0x35e432385a8830f 0xb9c46d85051752) (w 0x170c3ae81c3030e 0xd044d14187830a 0x1d742828ba90b52 0xac41d241c38b86))))) (q (q (q (q (w 0x255c49786811212 0x1d3c38083b52222 0x1e24307819d0c16 0x25643a0878d069e) (w 0x61c3c681c311e6 0x6140b785c30eba 0x614274858082df 0x5be2e1860b02de)) (q (w 0x6160ae8ce10865 0x61e22c81191821 0xbbc01b80671f11 0x23720e1c15902be) (w 0xb6c82f43a58dd6 0x68444e43b58e46 0x67c45145818356 0xc2a2d4c58111de))) (q (q (w 0xd043c6463980aa 0x1a063ae864782ea 0x34649580d1049d 0x1084068836b0f19) (w 0x38c0b980e70ab6 0x117c0df8681001a 0x1d743a38a150b86 0x17540b785650a12)) (q (w 0xdac3c846eb8f4e 0x156c21080d10d62 0x34071817301ce 0x117422f84f10d02) (w 0x1082340c5090e8e 0x340b980e701a2 0xd0414640d188be 0x3b6449580d102ea)))) (q (q (q (w 0x1d743a3845d0a92 0x159430886811b02 0x170c3d38a1502de 0x50c32340d18baa) (w 0x28543ae80d10ab6 0x17542e185090e8e 0x2fbc87440d18f4e 0x1cb470240e78146)) (q (w 0x39c2788b1f133a 0x6642ad80510842 0x117c0b883910292 0x344284874708ba) (w 0x18440b78565142a 0x1bac2ea85c30f4e 0xc6447340d191ba 0x34606886f101cf))) (q (q (w 0x5ce46d83190115 0x2ea20bac40b0aa1 0x140c2ae8f45021a 0x32cc63c8cfa851b) (w 0x15747a2857f1b7e 0x237406887a70a06 0x15262ec907489e3 0x1c44cd8277045d)) (q (w 0x13c446d464783b6 0xdac51044f182e6 0x1ad42428791176e 0x1a063d384dd07b2) (w 0x36ea375c5d922a5 0x15747a28cb10bb2 0x1e9c06888dd0a06 0x5ce0b984f111b6)))))) (q (q (q (q (q (w 0x13c624a847508c1 0x1e5a380c3c71929 0x127c38947039f86 0x1cb60c181728e13) (w 0x9a631e8269101d 0x5d62ec856502e9 0x7ea3a5c5ab1565 0x13442058cff1e02)) (q (w 0x147a268c5d90aca 0x3c9c567477b95ee 0x234c4708af70ef6 0x22e479388c68ef7) (w 0xc343bd88bb20aa 0x1dee2d5831502e6 0x22e44638a0b1175 0x415450588d48f0b))) (q (q (w 0x1e9c0b9877b061a 0x1a443e5479391c2 0x3db41a787910a3a 0x241c48783c70f83) (w 0x41543c287931206 0x1dec18681730f4e 0x3c2c44d477b862a 0x30e43c9c1590f0b)) (q (w 0x1f2c18486648f97 0x1cc42ad81170292 0x1e447f9878d0d22 0x39bc33248398e8e) (w 0x5243e5485d8c3a 0xcc6c5855b022e 0x2fa417983c103a2 0x2174346910b0d22)))) (q (q (q (w 0xd3c1b2836b0136 0x126424a80911072 0x152430884ab09b2 0x24c18c87470f4e) (w 0x1dec18690550a22 0x176422d8173062a 0x32743e540918e5a 0x4cc2a881170e62)) (q (w 0x12ac30484d7092a 0x2e9c3f3409b8bb2 0x380a1b2c8cb1742 0x23241b286a91e5a) (w 0x241a1b2c7a71172 0x57c2a4caff14a6 0x1e9c04d83650f97 0x26e0e381bf033a))) (q (q (w 0x22644658ba706d1 0x1f2c1b2c8b9117e 0x6740e3809b2282 0x1cb418c87470122) (w 0xc543bd830d20aa 0x744476409182e6 0x1e441a782f317d2 0x24482a84610d6a)) (q (w 0x1dec18680d10f4e 0x24618688d502e6 0xb8c0cf8bef1135 0x7fc01f830b180e) (w 0xa6c0af815b045a 0x1f9e1c3906a8137 0xd3c1df8ab70135 0x146c39184fb05de))))) (q (q (q (q (w 0x56a04dcab503b2 0x217e08b8839956e 0x322435b8baf11f5 0x218e1c88c071256) (w 0x236423084870ecd 0x1c7c27c8863023a 0x147c28d881d0782 0x20e455a81d103b2)) (q (w 0x1e9c469885f0136 0x16ac396874701a2 0xc3404890550b96 0x5cc89683150ef6) (w 0x71c3e54091a072 0x415445a8091033a 0x2460b98315061a 0x146a04dc5cb0d01))) (q (q (w 0x1bac0ba85ab09ea 0x26c340c4610aca 0x3443d3830d20aa 0x2443968747062a) (w 0xc3457b409b82e6 0x22b450588a08ef7 0x3c7c488481d9ca2 0x36e241cc3f30822)) (q (w 0x20e42ff84490e62 0x45c08c87c5100e 0x56402c805b00c6 0x243c24b889f02be) (w 0x172c26e830d103a 0x71c04d877b0d02 0x3443d3839b033a 0x2442b28747062a)))) (q (q (q (w 0x346a02dc1730e5a 0x3cc204dc5650bb2 0x26c230417380d6 0x3443d3805b16c6) (w 0x22d439680910aca 0xacc37a405b862e 0x17540b740918d8a 0x5be82a815881a3)) (q (w 0x1e2424bc72717f5 0x26c56a85528bff 0x155c2cf85e68137 0x1b2c3cd46818266) (w 0x57400981588e5b 0x5241198e048ef7 0x71c06442339972 0x1874334865a903b))) (q (q (w 0xd744d648398e7a 0x218e39c8d9e90bf 0x1162433c9f50a61 0xec32748818b5e) (w 0x222663b815d0072 0x142c172814301d5 0x22860398930911b 0x131c1b448bb8d3a)) (q (w 0x205444286a686d3 0x240e334863e91db 0xe9a48ac3591de1 0x6ac590491986b2) (w 0x1c742668642923f 0xd6417982ef03a2 0x44b40038950899b 0x63c38f8f729243)))))))) (q (q (q (q (q (q (q (w 0x24963d48da4831f 0x1e02415c6691055 0x11ac21449298d52 0x252e2378f108853) (w 0x3f5a4b2c6b50c81 0x13ec28d496f81e6 0xd824bec0f312eb 0x64a4cec69f105e)) (q (w 0xa4e09982930942 0x10824d1c4a10331 0x2e0c64349a7892a 0xada4d5c0ed02aa) (w 0x117c3b149ad98d6 0x26e607c818e9367 0xf0e1e18699131d 0x192a4c7c6c519e5))) (q (q (w 0x33b24e0c64d1a0e 0x2cbc71049c58b5e 0x6fc5b449cf83c6 0x20ae39e882a93bb) (w 0x45324f4c5c10c1d 0x3bc2dd87c509fa 0x27de43680f501f2 0x56a4fcd0cd083d)) (q (w 0xe4418549ff8072 0x2c8a503c7470292 0x4dc5064a1589d2 0x16e41e14a0d8ad2) (w 0x3c407b87c48787 0x196c14886e09443 0x15842994a298cc2 0x28be0388f329457)))) (q (q (q (w 0x2a8251bc1a31331 0x16d42f84a3b8346 0x294633f8a56947f 0x3a8252dc5770a5d) (w 0x17546d44a5d8d8a 0x1cec2d3846094c3 0x377a533c61d082e 0xa14628863f0cce)) (q (w 0x29ce30e83e903ea 0x2a1617a8aeb0c81 0x2ace71585070691 0x3ce255bc6cb13ad) (w 0x14ca55cc7af09da 0x3bc3de4ac3820e 0x19d42068cf0959f 0x2b5e5778bce95ab))) (q (q (w 0xeb2575c1b11641 0x2682577c2af034a 0x14624d0c5731b3a 0x16dc2fb4b0b9392) (w 0x2c8e74f85329643 0x362a597c1bf1a39 0x1aac31d4b5d87ba 0x2d765ae8d8c96c7)) (q (w 0x24625b2c5df1be9 0x140c5154b698562 0xc40168a2a96f3 0x9243704a2b8a06) (w 0x196c25185509707 0x128c0994b8b8e86 0xfc0ae4b99893e 0x105c5a14ba180be))))) (q (q (q (q (w 0x17042984b438e86 0x62c0654ba58a06 0x171c84c418b818a 0x97412b83ac974f) (w 0x2ede30e8892975f 0xf525dcc50719e9 0x1e9c2bf4bc388ca 0xc2c11a808e8aff)) (q (w 0xe6400680b3018a 0xa3478d81c904c2 0x3c24511875f06de 0x34142e487890f22) (w 0x11f4238845b1e8a 0x176c2ab8ec7179a 0x140c2bf87470aaa 0xa362578fae8393))) (q (q (w 0x182a1b7c5d51be9 0x240a238c4d70f52 0x177c794457f8c3a 0x240e1ef8ac28f4f) (w 0x288e28381050a61 0x1a162b586851dc5 0x2b0e12a825305e5 0x2f1601680df001d)) (q (w 0x426a0d2c1a51b45 0x19fc6f34bc78d66 0x116c24c8ad49797 0x29421c6c38d1452) (w 0x1cac39489df07ba 0x2b5614b80b293bf 0x208a5e6c6cb2121 0xc2a5ebc8492146)))) (q (q (q (w 0x192c0ff83f31412 0xac47a04a098c9a 0x177c63c855697c7 0x177e2818dbf18fa) (w 0x177a5f3c79d2219 0x2408645df8292 0x2fee8c88ccc97df 0x3d140e491911341)) (q (w 0x18420e4c5670f3e 0x5245ba4c099c8e 0x19c21a4b758e8e 0x306620e8d6c9823) (w 0x1bb2074c0e90691 0xaa437b4c1f8986 0x30de36189d6985f 0x20e432e805513f1))) (q (q (w 0x1cf473586690c3a 0x29d61a48a749073 0x45d261cc4df1a6d 0x1cea61ec7470716) (w 0x36c06f85550b42 0x311e355903081bf 0x156a628c29b0e21 0x2b5262dc1490e8e)) (q (w 0x17c5574ad5894e 0x1d1c69d4c6380ce 0x31ae356903098cb 0x36341ee873514a1) (w 0x20fc2df4a518aee 0x1e3c37d878c98df 0x31f609b81b68f1b 0x1982640c1a30be9)))))) (q (q (q (q (q (w 0x104430e866b0522 0x1b7e36f86e10e86 0x10ba109c2130f31 0x324e2568795091a) (w 0x10bc21a803b0811 0x327625685f09933 0x1f9603e840f0fc9 0x32c616887af1f81)) (q (w 0x292e6d78a4b1b2d 0x18c265dc5c708c1 0xd6c1c4463184b2 0x275c1418fbd13e6) (w 0x214441a87530f32 0x2fbe0068bee906b 0x269265fc2550755 0xfa464349a5835a))) (q (q (w 0x35e45258cda99c3 0x1b82672c5030ac2 0xcec6274ced852a 0x22245564cf587be) (w 0xfb2556c6191916 0x2b3a645c02b08fa 0x12242f14acf81ea 0x155c2218d308bc7)) (q (w 0x1c7442f4cfb9b2a 0x383c2424cfd953e 0x341e2a4815a99ff 0x346e45c83691195) (w 0x1a4453d8f851e21 0x12f425883c12062 0x2eda258c4330862 0xfcc4638d2d83fe)))) (q (q (q (w 0x1b0c5fb8f9a9a63 0x10d425584bd0e2a 0x18fc34883c11472 0x34c411581d10f02) (w 0xa7c15388bd0f5e 0x199c30e829b055e 0x8b214fc3f5118e 0x12c41f9829f1a5a)) (q (w 0x294c28885ed0cce 0x22e444c88c71a36 0x230c4668007119e 0x15cc2b888bf0aba) (w 0x3efc62a429f8aea 0x1554099873907e6 0x5c1e842a78292 0x46408e90948963))) (q (q (w 0x46408e8aae897b 0x1d1420a87d09a37 0x34b66c18460882b 0x14d423f86bf0b36) (w 0x414589863b03e2 0x1d141ee916d0a0e 0x187420a90e7001e 0x259c5f68d849a63)) (q (w 0x3b448b82b113c2 0xbf41878983127a 0x1a4413786ad061a 0x7c431f863d0782) (w 0x34c44ad82df0c3a 0x33b432e4bed8cd6 0x34c63a285a5060a 0x400a170c30905c1))))) (q (q (q (q (w 0x2fb630e81f117da 0x2d6c14ac2950615 0x34c269ac745042e 0xcfc230841f1756) (w 0x1d14449830b093e 0x1cc400682df0c3a 0x1434072850b0a0e 0x34c669686be867f)) (q (w 0x18fc31e847b07da 0x1d142d2836705ea 0x1cc4125800b0c3a 0x34de286850b0a0e) (w 0x34dc182833f0cb9 0x107a19fc61d0e8a 0x2d540a184611756 0x224c32e830b093e))) (q (q (w 0x1cec1a38761001a 0x1d1430e82df067e 0x11ec6984bab849a 0xbe4540863f0c7a) (w 0x1d845d582e1020a 0xcfc39d83490ebe 0xb7c30e87450496 0x1db460d88da85c3)) (q (w 0x28a421c84370c16 0x11842cd85a10f62 0x2fb439d87511366 0xc4c08280e11502) (w 0x9bc35682fd061a 0x18fc31e847b0d22 0x85c12781f11caa 0x2c16f861d0e8a)))) (q (q (q (w 0x1ab4676433f85c2 0xc2c12782f90c7a 0xb8416f80db1a6a 0xcfc32e8893093e) (w 0xbf21a4c7450c3a 0x10de0f8863d04de 0x259a21cca691981 0x3ad44eb895b1c32)) (q (w 0x107c39d843919f2 0x34d408b814301ca 0x1b0c1a48437049e 0x224c32e83f3093e) (w 0x1d1400682e1067e 0x2e52072c2df0c3a 0x117c17e824f0a1e 0x18f420f8a810d5a))) (q (q (w 0xb8600481f521ce 0x43fc3c68ff90c75 0x34d43708a590d52 0x224c32e80530836) (w 0xb7c3a284150436 0x394007861d1caa 0xd267248900867f 0x2d6c36e841f1125)) (q (w 0x2a0417e8a59042e 0xcfc00481f521ce 0xd8a19fc2df0c3a 0x24f44b88e011942) (w 0x275c19f895b12ce 0xd9c1274363861a 0xf9c21b82fd0d7e 0xb8431f863d1502))))))) (q (q (q (q (q (q (w 0x86c00781f521ce 0x1d1432e865b16b6 0xb8607282df0c3a 0xbc5408415001d) (w 0x18740f884370c7e 0x182a20dc0e505be 0xfb431d86fb0dfa 0x143c2cf859908ba)) (q (w 0x16241b183470e76 0x2d5418983110616 0x105410d889300a6 0x39416f861d0e8a) (w 0x39400782e10d86 0x182a21bc41b049e 0x1cec230859f0b32 0xd0c36b86fb0dfa))) (q (q (w 0xbf41b185890d7e 0x18f4540831307ce 0xc440fa90e70c7e 0x18743a2824f086e) (w 0xcfc17086c305be 0x439c20f433f8836 0x34d44498053001e 0x187419f82170dba)) (q (w 0xb8617080e505be 0x14147948b6308c1 0x14c18583470e76 0x93c16f8659083e) (w 0xb8430e8caf1a92 0x39d219fc6d70e8a 0x1efc00743638436 0xd8e10d8363086f)))) (q (q (q (w 0x1874072833f0cc2 0x10da19fc74505c2 0x197221bc00f03ea 0xb84072861d06c6) (w 0x34d45aa43638e8a 0x10dc10d889300a6 0xb8407282df0c3a 0x105435e42e186c6)) (q (w 0x18741b182e1067e 0x39421b42e181ca 0x10743e8433f8c3a 0x1b5c35f43638e8a) (w 0xbf431e846106ce 0x3c01789af07ce 0x39d431f44378c3a 0x106c1278a47086e))) (q (q (w 0x1d14330865b042e 0xd8c19f80e505be 0x1afa21bc61d05c2 0x1cec10b8e250efe) (w 0x11845238509049e 0x18f454083e705fa 0x106c00781f50c7e 0xcfc07282df0e8a)) (q (w 0x105c208861d06c6 0x2392072c2e1086e 0x1d8a170c0e50cce 0xcfe22e83470d6a) (w 0x29f220dc2f91119 0xf9c4b244378a12 0x226221cc1f508c2 0x30aa2c4c8b906d2))))) (q (q (q (q (w 0x142c702873b06f2 0x10e4007859f8286 0xb7c30e8745086e 0x105c20e80e50caa) (w 0x6740ac88b48cb3 0x162445f46bd81da 0x8435e90d71a0e 0x1ae423a82fd01da)) (q (w 0xf9c3208a851ba6 0x1534007873b03ea 0xc2c18681170286 0x19ac16f861d0e8a) (w 0x1954333866d0cd2 0xb8432c841d01ca 0xd942d487ca8a9b 0x1626076802121ae))) (q (q (w 0x7342c48b4105f9 0x1514007854b0c16 0x32e439d87b10a16 0x1ae423f8475067e) (w 0x18743a286351ba6 0x19b4334866b05be 0x196420e80e50cce 0xf9c32041cd8a9a)) (q (w 0x297c39d454583ea 0x7342a2800f0a16 0x107416f861d0e8a 0xc342a6865908ba) (w 0x24b45b788a2839b 0x6740de83a9117a 0x152e21788d88a8b 0xe642a286110956)))) (q (q (q (w 0xdcc1bc87b1069e 0xc3418385550b1a 0x241c5ee892c8a8b 0x16a42a6c15d15fe) (w 0x152c25580c506ca 0xdcc12482610166 0x15141858c55022e 0xbf42cd85a1069e)) (q (w 0x322c012802f0e76 0x190452385090782 0x18743a281f508c2 0x19a4333866b05be) (w 0x39432a83f30cda 0xc341708417083a 0x19022a2c659039a 0xfb42858a670836))) (q (q (w 0x18743a28545001e 0x1074072866b05be 0x2b6c308441b839a 0x167a2a2c4ab085a) (w 0x32c455454b85be 0x2b040ce84ab0a8a 0x22d455d8a99152e 0x1ec446988d906d2)) (q (w 0x142439d859b0b42 0x152c00784610042 0x377c13282fd01da 0x106c31a8dd30d7e) (w 0x18743a281cd061a 0x19b4334866b05be 0x39432a83f30cce 0x19641708417083a)))))) (q (q (q (q (q (w 0x106e186892e839b 0x15020e6c3110399 0x21144088d5f09fa 0x2f0c25d84af1076) (w 0x2b047ab8a99003a 0x230420d85418562 0x24fc188894f07e6 0x19b433586211212)) (q (w 0x237220dc1cd01ca 0x152e473854580e6 0x106c0e680e50cd2 0x230c56089408837) (w 0x1cc4c045899216 0x73420d895712c6 0x73607286690cce 0x32e418580532095))) (q (q (w 0x106e16f81f503e2 0x22d22cfc09d21ad 0xfcc31088d90a82 0xb840e688d30a22) (w 0x394336866b0622 0x1401f8c428a83 0x1f7c37782810412 0x20ec42286911002)) (q (w 0x74400e8bc30c82 0xf045998f571532 0x25042c482b100e2 0x18842a0890b1186) (w 0x19ac173861d0c8a 0x73428883f30cda 0x150617080e50622 0xf54000801d15f5)))) (q (q (q (w 0x208c40888031076 0x2a6425d84af1f0a 0x24b449880711582 0xb842a088bd120a) (w 0x19ac3228621061a 0x39418883f30cda 0x11822a0c1cd0a22 0x3384142859b08fe)) (q (w 0x190420d81788b13 0x299c2d383e3067e 0x50c7158ab31c0a 0x27d439d8589001e) (w 0x150420e84170a06 0x18743a28655039a 0x1d8a0e6c0e505be 0x140c1f185350b9a))) (q (q (w 0x17840bc433f8b4e 0x156c2d3833f08c2 0x7340a18e2b1566 0x187416f85030e76) (w 0x11fc6ef433f8e8a 0x7d414282fd0efa 0x128c676441b99c2 0x86c2ad86651c0a)) (q (w 0x106a2a0c7450296 0x41419f441b8216 0x1cec2a0841b001e 0xb7c30e87450a06) (w 0xcfe0e680e50cce 0x106e0f8836d05f9 0x93c42e82170529 0xa560e682df0e8a))))) (q (q (q (q (w 0x244c49c891f1161 0xa5420d87628a83 0xb7c7158ab30b4e 0x18743a28b13020a) (w 0x168657f815c8b13 0x15062d4854d0a81 0x22f445b8aef1131 0x11822a0c5411172)) (q (w 0xdcc3ae854da2e2 0xc24332824f0dba 0xd0c2c4830d039a 0xbd430e87451626) (w 0x9b468180c48cb3 0x23c32c824904c2 0xc243328ad50016 0x340e6861d0e8a))) (q (q (w 0x4bc09f830d0a82 0x199c3368589022e 0x167a130c0e50cd6 0x162c30285c70c02) (w 0x18dc0f88b230a6a 0xb7c2a0826105fa 0x141c19f86690cce 0x4bc047813f022e)) (q (w 0x19ac006866d0b12 0x414186800b01ca 0x16a42a4815c84c3 0x180404e90d706ca) (w 0x14d42c586050b8e 0xbf431b81f11646 0x199c16f8261069e 0x45c283833f0cd2)))) (q (q (q (w 0x1624097808f027e 0x394335800d0cda 0x276082830d0016 0x4be3b1845f0dc1) (w 0xa14007821b0cca 0x92c0f882fd04de 0xb7c30e87450492 0x2740e680e50cce)) (q (w 0x18dc1b982fc827f 0xb7c39d8cf90a6a 0x98607287450c3a 0xa7c2d485a111b1) (w 0x162c3028145003e 0x2c8c08b8535001e 0x116c253863703ea 0x1b8468182fd0616))) (q (q (w 0x9341a1834705aa 0x19ac310866504c2 0x394333866d0cd2 0x1cec04e833f039a) (w 0x7e3a2861d05be 0x21741a18e7505f9 0x4fc00f86530436 0x1cec04e81cd01ca)) (q (w 0xc443a2861d05be 0x11842e68534803f 0x217412786dd1e52 0x7c3ae875f0836) (w 0x187416f873b039a 0x15341b9401f8e8a 0x1e3a09fc50505ea 0x392446742618b9a))))))))) (q (q (q (q (q (q (q (q (w 0x9b61c189e312ce 0x9b44988ed31179 0x22dc29d88f084df 0x9bc47588ef11fa) (w 0x3c0a2846104c2 0xbf40e881f50c6a 0x1b0c36e8311027e 0x1d1442e8295049e)) (q (w 0x19b433582df0c3a 0xcfc0e680e50cce 0x7c2828731013a 0xa7e0d082c6827f) (w 0x258c48991771291 0xd3c45a829f058f 0x233a14fc1d105fa 0xbd64618007173a))) (q (q (w 0x1c4c6835b1299 0x8bc114894100ba 0xac45ee8f570756 0x392448543478342) (w 0xa7c17a82c7068e 0x19b433582df0c8a 0x235c19f80e50cce 0x39433488e711a2)) (q (w 0x39433488e6853f 0x1a4451c88e8858f 0x187417e8641069e 0x29a17ac00707c6) (w 0x2a4c4b140a78e8a 0xbd617a83479216 0x7fc17a8a391279 0x116c21c87450616)))) (q (q (q (w 0xbf41a786910a0a 0x7d4241803300b2 0x3c142833f0cda 0x7c04e82df014e) (w 0x3941f1861d0cce 0xbd612686e0803f 0x1d14332845b0cce 0xdce07281cd0c3a)) (q (w 0x199c1b98b83027d 0x1994186845b01ca 0xdce0e6861d0e8a 0x1bba2a0c1f11c79) (w 0xc241b945498562 0xa7c1638cb9003e 0xf8c2a0830d0622 0x16a40ac401f8c3a))) (q (q (w 0x22dc13688bc853f 0x11d424180c5053e 0xc3417c864122e2 0x45c0a28047009a) (w 0x1b0c17a82951c2e 0x424007821b0cca 0x1d1400f80ed0216 0xcfc0e680e50cce)) (q (w 0xf8c2a0845b013a 0x278c49e401f8c3a 0xde4361893b1176 0x9b64f188e8828b) (w 0x83c4028209068d 0x25044b18fa900e2 0x1d6413680071216 0x8264f18f970f2e))))) (q (q (q (q (w 0x514676848711ce 0x19143108379061a 0x1b0c01a86670cda 0x18743a2821b0cca) (w 0x19ac334833f039a 0x33cc47f414581ca 0xa7e1c188d0841f 0x83c37084870412)) (q (w 0x68446842098d86 0x4fc0768159041f 0x18841048249049a 0xd433686670c8a) (w 0xcfc0e6861d0cca 0x29c072866b0cd2 0x5141858117061a 0x82616f87450436))) (q (q (w 0x24ec45d826f11dd 0x187433286c30412 0x394334833f039a 0xb7c0a2830d014e) (w 0x233a0a2c7450436 0x2334461800713ae 0xcfc0728669028a 0x73410d86650d86)) (q (w 0x51618887450c3a 0xbf435b8367027d 0x7d41428a73061a 0x7c0a2800f0216) (w 0x7e04e82df0c3a 0x23742858a751119 0x27603982df0e8a 0x230c47a80711db9)))) (q (q (q (w 0x27630e809c827f 0x45c053814b027d 0x2dcc2d48364814f 0x6742a5814915aa) (w 0xbf4320834f17ba 0x1a44053800f03ea 0x1b0c6f086ef0956 0x1d1418483070cca)) (q (w 0x73433582df0c3a 0x19a41588073061a 0x39433682e10cce 0x22d2053c09d0622) (w 0xde470281ff1666 0xb7c17e834f074e 0x33b4185413f8562 0x7fc02b81458cca))) (q (q (w 0x8bc114800f00b2 0x18743a281d103ea 0x734072866705be 0x15c09f854a80af) (w 0x19a404e8311014e 0x15e17082b101ca 0x15e02b889701c9 0x39404ec66d11a5)) (q (w 0x15e00f88db00ae 0x2ccc0ff91330cc9 0x22d415882df0e8a 0x19ac30e88d311b2) (w 0x39433682e1039a 0x52447540a78622 0x1cc0ac890b0342 0x4fe08b89091172)))))) (q (q (q (q (q (w 0x1c447881491281 0x45c0ac815b0342 0x8260768073116a 0x82449f8e931181) (w 0xc440538117027e 0x19b4335805701da 0x239c620801f01ca 0x93a02bc0e50cd2)) (q (w 0x5dc32086b713ce 0x296417e802f060e 0x10e418486650dba 0x52c0a4800f03ea) (w 0xb7c30e8745086e 0x230a053c057039a 0x236a09fc8c1225a 0x44b448541838306))) (q (q (w 0x29c0c142099212 0x60a053c057003e 0x15c00f80a70286 0x9be2a288da814f) (w 0x11841b68e910a81 0x1d7c2fe85d9052a 0x2d2439d855b0b1a 0xc4413784370a16)) (q (w 0x73400f82c7014e 0x15c072866b0cd2 0xb863a2861d05be 0x10e4007821b0289) (w 0xb1c053826f086e 0x39433381cd003e 0x1d1430e82df00ae 0x1524497414585c2)))) (q (q (q (w 0x1e5c3ac8fb112ae 0x1e2c301878e85eb 0x684216815e867f 0x22e4475851d0dda) (w 0x24244898907120a 0xbf465c80ed05ea 0xcfc34886350d6e 0x1b741858a5906f2)) (q (w 0x1d9416f86c30ca6 0x13d439885ed090e 0x176409987450ab6 0x29c188826f028a) (w 0x199c00f830d00ae 0x39433681cd0cd6 0x2e4c5d842f5858e 0xd96529822d068f))) (q (q (w 0xdce05284d90189 0x241445c911b113d 0x5dc1b98365120e 0x3b40138021069a) (w 0xbf4182829505aa 0x3c19f81f50d6e 0x7fc10b821b14b2 0x4cc39882f50cca)) (q (w 0x9bc21b85d90ab6 0xc3416380a70622 0x199c33681cd003e 0xb7c02b80e50cd6) (w 0x51417087450c3a 0x85c2e78eb0852b 0x163424b8b990cca 0x51422d82950f6e))))) (q (q (q (q (w 0x29c188826f086e 0x73400f830d058e 0x39433586670cd2 0x1d1430e82df00ae) (w 0x15e43b88d6803f 0x120c23e847719fd 0x2fbc29940a78902 0xb7c19640e58a0a)) (q (w 0x1cd429941458616 0x1bfc04680211a96 0x19c4223844d09d6 0xf7463541cd8aee) (w 0xb1e0dc8526852b 0x24a2170c4df08a1 0xbd635490311d2e 0x10ba188c36f09c9))) (q (q (w 0x124c24586a30796 0x11a4730433f90a2 0x2aba1b2c42914f6 0x27cc19f848b207e) (w 0x150c29e84fd09fe 0x2054555888513ae 0xa0c4eb433f9026 0x191404343739316)) (q (w 0xf2e2ed8b74810f 0x39ca1f1c1bd22d5 0x159437544298b8e 0x11de2848a608873) (w 0x30e223ec1bd1429 0x1e7c4d045418cf6 0x15262bb8bca8a8b 0x31522a5c55d1749)))) (q (q (q (w 0x1e94875454d8e8e 0x162e3d290f48b13 0x2e2a2c6c5c51765 0x1c9c87f459f882e) (w 0x17f63d28bbe8b43 0x702301c61d1055 0x15dc4ef41c18bb6 0x18de1fa85428c6b)) (q (w 0x44fa329c3c71615 0x119c777465981de 0x19b66ca8f5888cf 0x28221c6c73d0719) (w 0x3e43e046b78e8e 0xda610f83688d7b 0x32c06182890165 0x1ebc0e28d708167))) (q (q (w 0xa261ec8c468197 0x71406585971cd9 0x1b7650e8a8a838b 0x1dc2375c01f1235) (w 0x1ea471c46fb8b6a 0x2c006808e8dff 0x1dfe450892e801b 0x1e3633583e10c7d)) (q (w 0x1d0c30e866b13a5 0x1aa45da8b7c8f83 0x1e8c6b447cb8f4a 0x1f7e33c8db28fa3) (w 0x2006896800712a9 0x23a2245c48b13ad 0x2422043c8db010e 0x1942415c917000e))))))) (q (q (q (q (q (q (w 0x10c242ec27d0506 0x27a244bc4331786 0x11cc30945d78bae 0x11e4678489f8c1e) (w 0x107c51448a1888e 0x14142e08d649163 0x22fe0d688b29177 0x1f22466c56d18f9)) (q (w 0x3fa460548ff83b2 0x3b3c7188cee9237 0x13e427d8766923f 0x2f7a49dc51f0a36) (w 0xf1c28f8f7308de 0x56426d815e92cb 0xa941ad83ac89b7 0x26365f88b209303))) (q (q (w 0x120e13884830d81 0x26863508f471471 0x3aa426d88450961 0x29ea4d9c9fb18f6) (w 0x80432649d38b56 0x67c61146c98d92 0xf142f4843493bf 0x18961fa86248bd3)) (q (w 0x2aa1f2c3e50a6d 0x21467540ab8596 0x362c0118a428597 0x1b0c6f049e78e6a) (w 0x3a324f4c4c31ab6 0x2ebc51c4a098d5a 0x1ebc0df8e7a942b 0x291e08f8eba943b)))) (q (q (q (w 0x294e428888f0425 0x30ec65b8ac10912 0x297e5378753078e 0x298620b85d91c75) (w 0x1db2533c77b1d5d 0x29ce2db85f108d2 0x26d408f852d14cd 0x1e942c34a678346)) (q (w 0x29d634d8c2e8b0f 0x1dba53ec271170d 0x2a1625d86992186 0x1bb437a82571359) (w 0x4dc4d19080935b 0x2a2e2508f709347 0x3f1a508c7a31421 0x311477085f504aa))) (q (q (w 0x2cc46798b4b141e 0x6a61c181a90756 0x1a0c4e684f10899 0x1a0e273904489e3) (w 0x370a4e6c46b15a1 0x11b44d94a938b56 0x309a4d9c62f0c5a 0x1d641094ab38a2a)) (q (w 0x2b56039895295a3 0x1e8c50b4aef800e 0x2bee0d783ac942f 0x1132040c081001d) (w 0x3f3459e4aff99ea 0xf962e383e49617 0x29b2590c67f0e9d 0x42843874b238782))))) (q (q (q (q (w 0x2d061aa8c0e8e1f 0x14da5b1c46d1a15 0x29fe2d5876b14fe 0x111a4f5c5c713d5) (w 0x299c76b4b6f881e 0x17d477084890076 0x5743bd85430a5a 0x157c2ef4489962a)) (q (w 0x1dee2f08c5a8bbf 0x1122533c2db1e7d 0x1b0202ac0550092 0x10446774b7388fe) (w 0x1b8c38a4b758ce2 0x174a5c1c4e709a2 0x10e62ec84390322 0x1b8c50d845b08be))) (q (q (w 0x102c2ec84a8970f 0x2e1e5c387129717 0x1b8c230847f0e25 0xec42a9836f0c2a) (w 0x1ebc183838f075e 0x139c2b28b750e8e 0xdbc181873a875f 0x2b45c584610a12)) (q (w 0x92c7898cf9038e 0x2402d8b7308fe 0x2b62b289dd0e8e 0x1641d8c15d1169) (w 0x30f408b854f194e 0x67423086b3049e 0x35fc1de86150baa 0xc5c3d786f9015a)))) (q (q (q (w 0xc54004821d075e 0x15945ba867b0c3e 0x16c5c18b8709ce 0x15945ba87470f5e) (w 0x45c1d840ad89ce 0xcc02c84430266 0x12040fc80931ad6 0x15041ed842908fe)) (q (w 0x5bc46d41f98aca 0xdbc2e08117116a 0x1ebc2fd81f908c2 0x6742b283150e8e) (w 0x7e65fa88d282df 0xec62738c370e25 0x238c47082eb191d 0xec43488a3903f2))) (q (q (w 0x139c2b28b750a82 0x35fc2ea846111d2 0x235418b831502de 0x2b41ba83bf0492) (w 0xebc3d7830d00b6 0x117c2058438815b 0x3ccc4ad416f88b6 0x277c46d4375919e)) (q (w 0x22d444d88d311a2 0x275c71b82831556 0x1d4402c83751316 0x11841a68ca70b8e) (w 0x37242d581170a9e 0xcbc1718c3d0baa 0x337c6b386130c2a 0x2b416883bb0766)))))) (q (q (q (q (q (w 0x2774004800b075e 0x235418b8b75062a 0x139c2b2816f061a 0x2b602d87af0e8e) (w 0x2f1a0b7caf711b5 0x1cc46d42c98592 0xebe056826e86eb 0x10a42e38a1d0bd5)) (q (w 0x116c22e83af0763 0x37ea1d7c0ad0f5e 0x14dc21180210ce2 0x139c23085c11e4a) (w 0xef61ef85710012 0x24021edc40d2019 0x10a63c9811f14f6 0x233a21cca7b12cd))) (q (q (w 0x3b421c842914f6 0x120c360826b0066 0x1c4c5c284430d22 0x71c2d583bb0e2a) (w 0x32c3098ea7037e 0x139c3d78d23093e 0xef41ed805b0012 0x572065c57107be)) (q (w 0x23440dfc11f0f0a 0x2cbc46e88b500b2 0x32c70984490106 0x1ebc2b883df077a) (w 0x165c30a40cb89ce 0x3e455a43bd8c26 0x10e64a78ef30853 0x2b41d780cb04dd)))) (q (q (q (w 0xf046f540ad91ca 0x29ec3488cb08197 0x16447488d1037e 0x15c4273805b0892) (w 0x6fe3d78e7b0b56 0x2b4c4698a6d11c1 0x26c41b98e370662 0x40e43a9898b13ae)) (q (w 0xf7436e868711d2 0x128c24e81bf0782 0x39ec3098d1d0b56 0x15c427387af00b6) (w 0x5cc46941bf890e 0x5ce609889b023e 0x6fc18a85ed038e 0x6fe813826f08c2))) (q (q (w 0xebe10d8d3d16f5 0xef42f681731169 0x7142e08ab9062a 0x6fc27385710f5e) (w 0x5ce47288dd04de 0x31e20dfc36f08c1 0x15940a18b4906de 0x154c23041c58e8e)) (q (w 0x1d1c2b2814b08ee 0xef40e2800e877b 0x1c4a0b9c0ad02e6 0x11e423d86150776) (w 0x381410a80550dc6 0x52c22d84e70f5e 0xeee2b28cb30e72 0xe3c66f86b32335))))) (q (q (q (q (w 0xeec1dec38b1256 0xeee22d84e70f5e 0x1cea1dec45b0779 0x9342a087630c3e) (w 0x117402d821d1ace 0x139c28583bd1c0a 0x3c17281430f5e 0xc543a386450776)) (q (w 0x207472988ae8287 0x7fc10e8d67051e 0x142c67d83bd1c0a 0x23240ed800f05ca) (w 0x19c44b983bb1222 0x159427387af0cf6 0xc3446a83170e8e 0x2ffc5a4430d862a))) (q (q (w 0xeee2b283bb001e 0x1ce400780491c09 0x10444ea8cc91692 0xc34164892b0776) (w 0xcec2b284e70f5e 0x15c44f541438286 0x50c1d8826e861b 0x2b40b9845b08ba)) (q (w 0x2b646c88e50f5e 0x147c4e684f91949 0x2ad412e81db0a36 0x50e3a98acb0ee2) (w 0xbca0b9ccd511a9 0xec61ae8a3904b6 0xeee08f81a30911 0x140c2af8cb310cd)))) (q (q (q (w 0x11e62d58e668887 0x137c5e386710779 0x230c6e188f4877b 0x155a241c95d0903) (w 0xc1c2418c790abe 0xef41c88007062e 0x1e442d5838b19be 0x1e2c3ae87310e4e)) (q (w 0x3c143d2892b0d62 0x1ac41c58cdf077a 0x2ad2183c7a51256 0x23ca1c5c2e7209a) (w 0x4fc21c912d1b86 0x23ac0ed88f8877b 0x10e607c8ab51b86 0x239446c80ad060d))) (q (q (w 0x231a183c38f175a 0x162a1c7c8b91ebe 0x2342241c8e50b56 0xb4444c44899b86) (w 0x69e0ce81a7077e 0x17ca168c021001d 0x120c24488b7034e 0x69e47287a5060e)) (q (w 0x1d7c3be8cdf0e25 0xc0c2a8873b0946 0x26ec2698d950816 0x1e94281855f0b16) (w 0x16ac50543bf8e8e 0xefc4a8904d0716 0xb9c486896903b6 0x187c0d383bf8f4a)))))))) (q (q (q (q (q (q (w 0x236481c83150b12 0x25820d3c8e5015a 0x1c240454f9002 0x25721dec483077a) (w 0x69c1de84819242 0x162418a9039015a 0x3cda0d3c8e511b2 0x3a0c64790d108da)) (q (w 0x3bcc46188a914da 0x26ca1dec90b12be 0x18640ed81ad0cb2 0x2bbc41588c1114e) (w 0x12041de8007225a 0x56a1dec7650a9e 0xc07a84838256 0x1f8442183d10962))) (q (q (w 0x3d1c352887b1106 0x3a0c647846d07fa 0xff630c81db14da 0x254a258c7470bbd) (w 0x10a22efc90907fa 0x22b40ed8a0b0b56 0x177c46980f921a2 0x5f447287a50eca)) (q (w 0x3d1c414836082fb 0x13ec1778aaf1a86 0x146c00e87230e3e 0x12142d58ab50a3e) (w 0x118c26f86af1d22 0x173c2c544858eca 0x2401a8097090a 0x27c61e8171043a)))) (q (q (q (w 0x1e941cd824b065e 0x93a04bc4b10292 0x330c04b848599a6 0x466a04bc7a5062a) (w 0x173c3be845b09be 0x1d7c3ae858b19be 0x415404b45df8f4a 0x162466183bd05ce)) (q (w 0x255204bc7a5062a 0x177c04b88c102fa 0xef429c83bf0962 0x40e405681a71986) (w 0x1e9418383150c3e 0xc5c47288d90b12 0x1abc2ce85ce812f 0x12c4071817682fb))) (q (q (w 0x146a071c59d189e 0x5f43c541a793b6 0x162c46e87a501c6 0xb9c18b9033013e) (w 0x118204fc7a5090a 0x1d742d08d830592 0x19c43a2809f0e5e 0x1e9481c80ad012e)) (q (w 0x2ba04bc8e511b2 0xc2c0c4804d09d6 0x2ddc39b82990e2a 0x1d1465786d9042e) (w 0xff447d404d8ce2 0x10e46e188eb11f2 0x16ac3b2901f013f 0xe3c46440af8de2))))) (q (q (q (q (w 0x40e418b80ad015e 0x76c1c58950815f 0x27c48689691376 0x1a4438986db116a) (w 0x13ac0dd86f1015e 0xc5c81c8765015a 0xc5446c82c1009a 0x16ac47287a5060e)) (q (w 0x2be0ed8428813f 0x38e486896912a2 0x23040ed90551569 0x5f617388b9118e) (w 0x12c40be85f301c5 0x16ac04f83bd0396 0xc5c0ce9039015a 0xb041268587009a))) (q (q (w 0x1e941838315012e 0x27e47288d90b12 0x40e446990cf11c1 0xb041268587009a) (w 0x16241838315012e 0x27c3c8869111b2 0x31ea026c8e50f4a 0x18b4471846d1d06)) (q (w 0xbcc39082db01f2 0x234c0ed8bcf10e6 0x45204bc34f11c2 0x1b6410b903315fa) (w 0xb9c0a680970ce2 0x40cc46e4097975a 0x38e577895e813f 0x13446c8097204d)))) (q (q (q (w 0x237204bd03911ca 0x5bc3c9417d8de2 0x11842e288b505ce 0xc5c08b817d0a9a) (w 0x1ca439b84eb0616 0x17f440790fd0e2e 0x19ec35485412232 0x40e417388d9012e)) (q (w 0xb041b583070f4a 0xc54472804d175a 0x25e2db8f62809b 0x62640688310711) (w 0x424a0e5c2f50bc9 0x3d47bb42998062 0xc9422281ca8583 0xb261a889948397))) (q (q (w 0xbd603881af15d9 0xc1e14e90490771 0xea2192c56b1a51 0x352a1b5c30b06f2) (w 0x23a4334861d186e 0xe3e4f4890a8717 0x298c1f4847f1aa1 0xee6334861d1b32)) (q (w 0xef617780ef1df1 0x1cf458983b9001d 0x1afc40743b98c3a 0x187472f8d4a877f) (w 0x126427743fd8cd2 0x10e41fe80c48873 0x17b4334861d1a96 0x10e61588a8e87fb)))))) (q (q (q (q (w 0x237423fc56b1b1d 0xf843c680230cd2 0x7c30e838b2066 0xc9400f809e890b) (w 0x10541c58485001e 0x1bca192c61d0cd2 0xff61fe8dff15f2 0x1a440148023173e)) (q (w 0x352c3618d510afe 0xc7400f91170736 0x121630e86690716 0x2c0c34882d507f9) (w 0x26bc012802b0c7a 0x156c88b850b090a 0x85c184845b0946 0x1b0c39e86611452))) (q (q (w 0xc741c5839b1a96 0x19a430e8363003e 0x66c2ce8b048057 0xac467988ea85ab) (w 0x33cc47843fd8de6 0xb541fe84c3090b 0xb561cd874d0a8e 0x2d945268aa10909)) (q (w 0x118421b830305aa 0xa5c40786910d6a 0x34f45aa8ced0492 0x1b0c39e802b082e) (w 0xe2c334861d1a96 0x2502015c01f063a 0xc74015820913d2 0x7c1c59033064a)))) (q (q (w 0x252417a89128057 0x82600f88d5063a 0x1b7c16ac3091731 0x255c104856b0f82) (w 0x40cc01589631196 0x19a430e8d4b003e 0x2502015c31f0716 0x355a104c31d071e)) (q (w 0x36640074325863a 0x203c3bb87831626 0x140c2cf86e10492 0xc742b08a8906c6) (w 0x1cf430e8669003e 0x71f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,139102516093015),(6,900812294652584073),(8,9335025395928359600324),(15,15504023733),(20,98967322140813),(21,75264487748623468942073921),(30,8412530502476195242009),(37,8560262142083443753095),(38,1139516816717905992),(42,7969930299079092658311),(43,138551350501429),(45,16980385985),(57,8120885333),(64,905303799182205062),(67,558512881160347732),(69,139104865656919),(72,508963388110741521),(73,116560313385109),(74,123615026522593184941719582),(75,37783027504065619404734508),(77,77379554458557169306640404),(78,128108608659496),(79,1139537713680515224),(80,4169419072054378020868),(83,8449626711986783191181),(84,9335079439123485098071),(85,132503634845841),(86,1013416027151532104),(87,3726656680787848798233),(88,4503205020737253030085446568378502),(89,515045321926098099812703469702),(90,34155881083305463906639880),(93,4501496501875354517541),(94,79171347292193),(96,4868332964281059952614886513688712),(101,1062977070776754213),(102,136904633532480),(104,9445872500154771898583),(105,1751951388109856789),(111,609134811717862121814629720211),(113,1139536064412590180),(114,66196658576715274691739783),(115,1581176),(116,9076816015442857910427),(126,1013398437112299536),(136,123160269340830),(138,1071984270166769830),(145,1040449725517078681),(146,1787976885721096196),(147,8449599694788474642580),(150,9076599816268907839551),(151,9298289548613519884462),(152,1040449724912705683),(153,999917878962077846),(154,70125667467947571225632933),(156,1253440),(159,1139528367697231896),(161,309518863138878036757067407380),(162,614092615507860416647996309654),(178,15436038257),(183,116560312344597),(185,77380587633869974691758132),(186,9076811512392852299977),(190,16980295801),(192,9335092931777203462169),(193,16980295892),(194,4990022472863264430258459691393032),(195,27203708975695270909239300),(196,2361467000100271521822),(197,67405289081771194986889352),(199,3726625148993387438100),(200,9076811516241478590662),(203,88859811093664354722414601),(210,292768063391260689),(211,60479314239508),(212,6510092319),(217,14942295063412919697424),(219,65289410566464070132859025),(223,74357239914028594380767382),(224,76473450434696949714378905),(225,212947751867141371484684099604),(226,1013428127350202515),(228,42041886280969409677222251162068484248),(229,5192923331459230673061209500352609),(230,2865984719296317465459196090040519308830883937),(234,83014805782536),(235,8892393620597372223599),(246,4169428067157662908461),(252,1026913081265397780),(253,70125667467947571359662214),(259,594281345004146902877802709192),(260,5050891988826315061432991296962625),(261,74961665934851361511899288),(262,328798509677707281),(263,86865780940825),(265,1648384541343924302),(268,1253428),(272,62129319895062),(274,68723839295520),(275,1121523314164293729),(281,7932901689747102310559),(291,495452589698260999),(303,71335183677961894102442152),(304,9335178530960543686844),(307,8449622216635707891860),(308,71335183677961894102368397),(310,16912334910),(311,14363033721),(319,1648379043114541134),(322,8707894651364685815941),(324,1085494519158907081),(326,37480869804610860333277257),(329,4503229787093308596941964618891398),(330,8892371100950303678637),(332,72846082621492610465308837),(334,35737282355232),(335,10603733055),(339,609133602681357525396252115047),(341,292766964148019217),(351,76473450484245892672528553),(352,27203708975707365537128454),(353,539807146797449369332682391687),(355,68010158000121807321161881),(356,382841706414252057),(357,70125667467949770584432773),(360,81923415285894),(362,1076479072627450023),(366,454899300049461268),(368,72846340893921841952358536),(378,29319587400945798593454105),(379,414377898989232148),(381,8449568166842304110745),(383,56630687506439),(387,1819489987142688800),(390,1013427027905683604),(392,74357239914028594581651601),(400,1324114921134825512),(401,16711688244),(402,5132066198220934963634023593222324),(404,414379000178581529),(405,16710631448),(411,68727060865116),(412,722987208043732520057752944644),(413,14429642884),(414,12953264180),(415,2535571097681963826411982419247148),(419,1080969473349263401),(420,9297870650066298478617),(421,8187813919),(431,8187682863),(433,1044962122311327879),(434,68724644716614),(436,74962256284648831390654481),(437,74355505694869940722958368),(439,9076811514592278274198),(440,138551351550132),(441,1024047),(442,14228070487),(443,8188207151),(453,1135044010799046753),(454,41377089721584385052265164368393085126),(455,626472924366187072465571340501),(457,60480052568134),(460,105565935476894),(466,139102583201876),(471,325348495074066405043366455094995154239620),(472,68723033874452),(474,247613700187344257582085865478),(475,981899631423725713),(476,5111786265404351385595626097647750),(477,4612122915424830742553),(478,247606143699950350403966803974),(479,5111761501465225093726588064071848),(481,563012081533165641),(485,123709488275615),(493,72846304040972138896236740),(497,8301967182756440096913),(498,8302007727800557142149),(503,72846340956972236735357093),(504,586853704731496090487578239174),(522,1044962122311213191),(524,74357129229057803783684231),(525,9335083925129450070164),(532,414377898519330841),(539,9335160511064878801074),(540,37783101264002721608179737),(541,62870046267194771252543621),(542,9076870068535266394263),(545,990910129817329845),(546,626472924403044530714580517032),(554,1157561459784024217),(556,224306412503116),(563,4575211414528975315022),(568,75264524615086170844102863),(571,9076811514592278274183),(572,8449568167941815566429),(574,8302025743298309906577),(575,75264192600710592270467208),(576,1139533865389334624),(577,688320654854710392780750913542),(580,86867928907801),(581,8389271631),(583,495443793135919174),(584,968384434159108228),(585,62128246087753),(587,1130522268155822230),(589,8449599694789079015577),(600,1139528917520556191),(606,19647369056666439204921348),(608,563003284902903825),(614,70126147029208501911461908),(616,1044958823038181577),(621,15089828488004130512916),(624,7969916788280344584325),(626,123709689569425),(632,4645231414028416622768143690178696),(640,14351972260597132320786),(650,22542538678277),(659,68010158000121807321170079),(662,5838675987),(669,4169292959168036372505),(671,4706086071084070274140598082797721),(674,9335174029560744943764),(676,9187509990133973196998),(677,1013430327111753876),(678,968378385436033183),(679,1139537163924217958),(681,1013428127551529110),(684,7969952822025367494789),(695,1121515609998917656),(701,68010194893606652984156305),(703,1121523316177797284),(704,711647910324084761),(710,77380587557302186171629781),(713,1022421580360491158),(722,619039843447665090482360778939),(724,864777999537676313),(735,97926681115946059326627910),(747,77379554476576516424859807),(753,56630687965263),(754,77380587629366377950445736),(756,563005483926495240),(767,633901773380059439514267467926),(769,9187559539626887987366),(781,213861857525859),(785,68725651497020),(786,436896997912944648),(792,486444289657118765),(793,633901773269419512416526049468),(794,623997044545875231447554105545),(795,47834058006550),(796,9076694405056497369223),(803,3726571094802340061209),(809,454914145604149284),(812,29139474259987),(815,68725181653069),(817,9076770979995400183955),(822,40878426359450087458611458900663386260),(832,609134207144267341509550129302),(833,42540184495352216104079567238062416041),(834,1139547611097391305),(837,131956832010327),(846,9335016377178527531072),(847,1837521980522930254),(859,65289927214908070496624738),(862,633901772789227628772026916889),(868,508963389318750249),(874,1842001386330562566),(879,8855513641600037798089),(885,1040457421426327604),(888,16979533911),(893,563017030140862524),(895,75264524615085071063580817),(896,486445391383535689),(897,60480052248614),(900,77380144848943670346965168),(903,5192893616968946864287943627243694),(918,7583948862),(933,121501739540500),(938,319778115947659271),(947,27203967239142594794635270),(953,130300517253180),(954,563012082607030332),(957,968389382498730143),(959,963886881375723584),(960,1085497268072390820),(979,69219231389185426411004063),(988,213856219611140),(989,127558852329559),(990,216055242866692),(991,8560320698775009263749),(993,213858904293420),(994,222652312633348),(995,3318039),(996,224851335888900),(997,76473450452700903064961188),(998,21762140573662811898560516),(999,3318025),(1000,9335137998564702724284),(1001,727946524651288886296765857798),(1002,67076719501344),(1003,30527590793274302167826436),(1005,3252501),(1006,68726255132717),(1007,1121528813736173783),(1010,69218862422775455957721223),(1011,67077792981023),(1012,3350807),(1014,1463717709329129476),(1015,3318043),(1016,3350811),(1019,454903698095767557),(1021,3252517),(1023,3350821),(1026,3252519),(1028,3350823),(1029,1787960941393371154),(1030,216057927548972),(1031,71335183677961894102401192),(1032,213861052039244),(1033,222105241501740),(1034,224854020571180),(1040,3350833),(1041,216060075294796),(1042,220458121805900),(1043,77380144799411771899855008),(1045,6198664521646495924264),(1047,3350845),(1050,4612091385279905505310),(1051,3350847),(1052,5192913424614001442187910292619424),(1054,990910129817329812),(1055,3252549),(1056,1783487578738401321),(1057,3318085),(1059,3187015),(1061,3252551),(1062,3318087),(1064,222657145061452),(1065,218259904036963),(1066,217709342736460),(1067,224307217989731),(1068,222108194734179),(1069,302086689357514680561196957728),(1070,56629546967087),(1071,562979093835259945),(1072,3318097),(1073,972894631259168916),(1074,122405694734981950330699782),(1077,3800421132488487018521),(1078,3318109),(1080,486444288650321940),(1081,454900949786730537),(1082,9335065928324669931654),(1083,138542827675701),(1084,18135842856281024290144260),(1086,18135842856281025699545094),(1088,15053106167432971141196),(1091,8892362091552025682056),(1092,3800484196624749502471),(1094,118207835963539),(1097,1044962122311188646),(1098,4132530087506586288132),(1099,97926681115942210632744964),(1103,9445746397715736666272),(1104,574473095154568256077478568134),(1112,4990067043843388858164698697760902),(1117,1031448024424554697),(1119,9297807599672186118169),(1126,7933005262641651941521),(1142,37480722248663321169739820),(1151,15089675365617135403014),(1153,7969952822025367265413),(1162,563003284097769503),(1164,562985691710398512),(1165,20605244964928205628136988629046468628),(1166,3025504733163744821267),(1167,574474001996506921287833665669),(1168,1139533859148005463),(1169,238713322386694149),(1170,1121528813870391512),(1171,70125999554385140944240776),(1172,1139543212379906212),(1181,3394583758416736583686),(1189,4021822604766240997454),(1202,269901457077455982749745725444),(1207,1787975784867209222),(1210,50583239294995),(1214,50583239565331),(1216,562985690569449504),(1218,56630687973449),(1219,56630687973455),(1220,84122438606985),(1221,1024062),(1222,123315045795670693455175712),(1223,62129319714847),(1224,679998),(1225,110511187443849),(1226,382838957635182617),(1227,56630687899670),(1228,382835107532316694),(1229,454892702174330888),(1230,2515258979331090100191407926362156),(1231,67077793439806),(1232,68726255534125),(1233,42041399458570964633667109215316205721),(1234,436889297707253777),(1235,1035942826683719814),(1236,5838888982),(1237,544758604907044910778602954773),(1238,279807697290302658488111005712),(1239,108312969494662),(1240,8389361724),(1242,47833453682713),(1243,1157564209166024768),(1244,3726625148993387438105),(1245,139103053717710),(1246,8006751685094735937600),(1247,977347095474798616),(1248,98531513046213137300832328),(1249,33854018585810625662386222),(1250,68726725288027),(1251,3763397025106856566790),(1252,454910297179234340),(1253,508967235126427693),(1254,68727664648261),(1255,486444288650149893),(1256,4295295000),(1257,14832083052),(1258,8523368657784919367830),(1259,1024110),(1260,9187491976835109216406),(1264,47834460618772),(1265,8389509182),(1266,1013428127148531847),(1267,4706086068968265568331064403099785),(1270,77380440019376194557911200),(1271,901171),(1272,9445872508951536042172),(1273,3320765255823988736044),(1274,117110136283270),(1275,1002760449472315026431040233493),(1276,633893310308999296356407574662),(1277,391835709717291015),(1278,7584145470),(1279,175654130839355399),(1280,1253416),(1281,15089571773478917521414),(1282,9445872508950931939516),(1283,968380034703474847),(1284,77380144830940816776470673),(1285,77380587498685011130130452),(1286,1013428126947205273),(1287,745534),(1288,76473450493253093336817872),(1289,507955),(1290,562985691576115232),(1291,76473450434700799750308045),(1292,46733808001044),(1293,131407076188334),(1295,8043753310768959438996),(1296,1824004580007124998),(1297,990910679572979859),(1298,67623522172948),(1299,77380587593332631719485609),(1300,74357793388417197140459718),(1301,1121514519010779269),(1302,609139345669368572183893950536),(1303,3136275284443231625238),(1304,117108257235078),(1305,64987179116064012466552977),(1306,562985691106394148),(1307,3579051185407118221334),(1308,8389492796),(1309,508960089106014233),(1310,68725651284021),(1311,68725986992208),(1312,9335025395928628052164),(1313,8560320698775009566884),(1314,117112150016204),(1315,54431664300057),(1316,45633759518740),(1317,9187478466036428349572),(1319,35737349390367),(1320,623997044287571266022216900756),(1321,4501510013224529543244),(1322,2048746225472978488259036617703428),(1323,76171182117838041390874820),(1324,139100905971886),(1325,9187469457737461080260),(1326,508963389319077961),(1327,309518863507884979674929242137),(1328,1040455223410811033),(1330,30226466255621554296102916),(1331,549493036447866899),(1332,9335097462319832735945),(1333,9335097462319832735908),(1334,463926291520200745),(1335,68726255427661),(1336,1126026915603955899),(1337,68727664812109),(1338,563012081197359145),(1339,70125667467947571225436293),(1340,454892702644117542),(1341,8389492828),(1342,15905955972),(1343,4381527881580363850244113905917993),(1344,70126147164364328548991125),(1345,508960090381426720),(1346,37783433377460240830177313),(1347,328785314934104086),(1348,1153058409375523029),(1349,126457260597391),(1350,562985691106377760),(1352,391853301903335431),(1353,121502544683033),(1354,4169292959168036388889),(1355,4169401049959085973529),(1356,360328107062009881),(1357,7342313101425507639321),(1358,7379206571978593189913),(1359,563017031214440493),(1360,62128917127200),(1361,131945757810729),(1362,67626139820052),(1363,4612100396326712680473),(1364,563003285440045109),(1365,217707194990636),(1366,2089338270595290063989420543066116),(1367,218254266122244),(1368,136903559659584),(1369,25389360857959355314749446),(1370,414377898519330836),(1371,8389533775),(1373,328785314934104084),(1374,454910296508121096),(1375,4538191810746502094868),(1376,328801260268757017),(1377,29140346839060),(1378,2039860),(1379,279803768023138994761872121877),(1380,954878033323925636),(1382,76473450461726243993059496),(1383,1769943792292634630),(1384,1648379043114606670),(1385,33854018585804027250196524),(1386,1026937271394009175),(1387,4612140932571314167849),(1388,141303956250688),(1389,88512363921416),(1390,954875284611965093),(1391,851279296895164548),(1392,2039872),(1393,382835108740366361),(1394,1126035161941164199),(1395,77380587588826833874542796),(1396,508960089106292761),(1397,436884902009708561),(1398,382835107532316680),(1400,532539),(1401,563000534983155732),(1402,105559626096665),(1405,436884902009765913),(1407,574474001664461023261922738312),(1408,1787951593732325385),(1410,5192923330551761369437315873947798),(1411,8191075032088595030158),(1412,4501510013223724130348),(1413,7584145478),(1414,3726571094801937383449),(1415,1026853703946412052),(1416,238708374114467845),(1417,1126035161941188755),(1418,68725987041312),(1419,1040437078246555688),(1420,116556621946973),(1421,122060220833945),(1422,563017031214342189),(1423,113260906021007),(1424,9445854497301805596873),(1425,887265758219247657),(1426,67625669918740),(1427,544758907138594382882588139556),(1428,68010194893611054185111712),(1429,130299712094256),(1430,972895731307806868),(1432,35738154696735),(1433,328789163828887577),(1434,60480052420678),(1435,495452589698629654),(1436,508946894765105169),(1437,14315123807345938309124),(1438,8188207207),(1439,1121523316177813670),(1440,68725651234869),(1441,8523409190731657134287),(1442,9076811514592278274246),(1443,633901768398830479986183807017),(1444,118761685827731),(1445,401455),(1446,563009333827960868),(1447,2662705),(1448,900799093062967305),(1449,60480052568102),(1450,131957435981998),(1451,4095641104608263618604),(1452,56630687899686),(1453,1071984270167023791),(1454,4706086069875033720009534223843460),(1455,62129655570480),(1456,67627347927110),(1457,33853944789817235360546820),(1458,9076784491345179041942),(1459,77380144799411771631329440),(1460,4612194960923569856553),(1461,563017031214735420),(1462,563012082606833700),(1463,70125667467950870096281735),(1464,508946894631018513),(1468,1121514519011033236),(1470,9445872513900143747260),(1471,9076843046387410083975),(1472,7969952822025031950489),(1476,8892371100950437871782),(1478,463918595878494230),(1479,495452589698654246),(1480,70126220906302428157116551),(1483,56631627399206),(1484,1076479072627450006),(1485,1139531664621158509),(1486,8389140511),(1487,8855301943827497287845),(1488,328784215422476295),(1489,71939277553794800009076881),(1491,77380144799408472895103136),(1492,9335065929974743187604),(1494,139101174472878),(1495,59927746158624),(1498,1130533264211607716),(1499,1044962122512515238),(1500,972894630655205523),(1501,463918595274170393),(1502,250093509938992619872183500836),(1504,14647106647829904506884),(1506,98417364869254),(1508,77380144799411771899838671),(1510,309519166071345247860969291820),(1511,454896551270432809),(1512,76473450452711899523522708),(1513,4612194980714644938793),(1514,77380513806358535904559166),(1515,1472739207469973580),(1516,4169401060404647960601),(1517,7969961827575153287318),(1518,508942496047636512),(1520,508960089106317320),(1521,508942494772486169),(1522,508960090381459488),(1523,9335174032860353568969),(1524,382843355748802580),(1525,31131979875570177766735876),(1527,98966248267911),(1528,1837530776884428881),(1529,499953440211329074),(1530,1026880092225478676),(1531,901211),(1532,1837530777756901457),(1533,4624924244112600568747583002042500),(1534,968379483134885918),(1535,118210855485512),(1536,508960089911697440),(1537,4575067281746565644332),(1538,454889953395154949),(1539,3172975101312455720964),(1540,77379554490082913703403580),(1541,37480722248671019093557292),(1542,50583642480660),(1544,360328106927661061),(1546,53332421550148),(1547,53332421550112),(1548,1040450275608535175),(1550,1130540411238801505),(1551,508967238280945737),(1552,4501460462632102674469),(1553,14647097623035846582297),(1554,25692551701197325070286852),(1556,14831853600),(1557,2056254),(1558,13221855373),(1560,4575211414528975290444),(1561,4169419068205819101221),(1562,77380144848943668265959486),(1563,1958013),(1565,3726625152843020312601),(1567,436884902144081945),(1570,483359),(1572,563012082607071317),(1573,68727060865084),(1574,7583809583),(1575,1040449725718405270),(1576,8892402629997261094961),(1577,1837537375027994656),(1579,33853465129440271045066768),(1580,33853243727977340482420752),(1581,999917328870719647),(1582,35737349513248),(1583,463926292661289037),(1584,37480832969667857997201452),(1585,1787969185918369801),(1586,999917878962176153),(1587,19647000139804861551255560),(1588,1071983720276877513),(1590,33852284393686771224117264),(1591,119989577323913041765015622),(1592,26391030702085),(1593,633901773564598933445542281278),(1594,1040453574143418569),(1595,56631627014151),(1596,981902929958609095),(1599,7382483003),(1600,53331682910233),(1601,167681563672652),(1602,37936372719621),(1603,990910129817288852),(1604,56631425687559),(1605,116561655931021),(1606,382828510462550021),(1607,59380540940324),(1608,18610672678221916912980718385530798089),(1609,549492486155345988),(1610,59380540940356),(1611,55531578957860),(1612,98531217821736868141146180),(1613,96114104160348151795269662),(1614,53332488609865),(1615,76170591758970140204089492),(1617,240186060173064955812898922521),(1618,33853944789827131569438764),(1620,210467337800197694562903515161),(1621,68725986992160),(1622,1819489987478298665),(1623,1085495069049110703),(1625,972895731106521223),(1626,3320765255824458498092),(1627,563005484866117705),(1628,12819202207),(1629,1013431426824708302),(1630,56631627382820),(1631,292768064733552672),(1633,77380144655278989489987729),(1634,76473450434700800018342033),(1635,70126220906306276918108296),(1636,72846304000439192561197192),(1637,132505782591689),(1638,68916741670855888258367620),(1639,138553499295951),(1640,9445872508951535780027),(1643,53331616145440),(1644,436895898267099168),(1645,1121517267924459668),(1646,81915763957768),(1649,70126220933327874010955926),(1650,1121518367771648213),(1651,486444291670548557),(1652,968391031363379333),(1657,7382507551),(1658,1040449725718405317),(1659,68727060881470),(1662,4612194960922965811241),(1663,4787215711312213236697871265726632),(1664,118211661054084),(1665,131957436063918),(1666,1067478469435760772),(1668,13466573575556983988228),(1670,56631426162767),(1671,463924644199129120),(1672,114912320364612),(1673,7674638256168252850309),(1674,563017030878896181),(1675,33853944789819433645621292),(1676,53331213099025),(1677,1787946096174227460),(1679,8389533799),(1680,66800826099900788803485832),(1681,1035950524204638342),(1682,563012083211083824),(1683,905307647540011140),(1685,9335178533710866424028),(1686,74357830277398995616235721),(1687,9445872513900143747292),(1689,4990042282926429514369593045598345),(1695,4990042280206309504225034221305990),(1696,508963389319012425),(1698,76473782494107423842148511),(1701,9187550532977523703905),(1704,1121526065091354820),(1705,10671546500),(1706,9076770979996407218326),(1708,1121523316177813639),(1710,8188207183),(1711,1842020078028251140),(1712,27204041026120539168776196),(1713,1031445275377049801),(1714,8449622216635707965641),(1716,9445872506202488479932),(1719,4612194978516762697760),(1721,77380144799411771564171424),(1722,9224480049372071608498),(1723,4612194980714980483113),(1724,990910679573217413),(1725,8449631216137508806790),(1726,436884899660742676),(1727,77380144799411771899830473),(1729,9076883578784056991945),(1730,8781695141208057897161),(1733,70126147096801536703266948),(1734,8449581680390569533588),(1736,5132046386948807711423298992128176),(1737,505138779740014902056903049349),(1738,9076770979996205965462),(1739,1121518367436087446),(1740,70126147164368727669645445),(1741,1153058409308422345),(1746,1153058409979633880),(1747,1153058409308528856),(1748,9076798002144061571207),(1749,8302007728900203028615),(1750,8191327264457945768071),(1752,131957436178606),(1753,1121528813937500375),(1754,9335137996365948010660),(1758,9335137999112780685444),(1759,1139528917520589001),(1760,986407079945396372),(1761,53332488216601),(1762,70126220906298579530875015),(1765,35738154688537),(1768,8449599694788474871961),(1769,138554573168781),(1770,8449581680389965119635),(1773,8781695141207319584934),(1776,508967236401635369),(1777,9335137996365679403184),(1780,8892362086054467592393),(1783,534855084371945943980223701127),(1785,1107983376009314367),(1786,9076798003793396162710),(1787,1139531116745236676),(1788,131407076245681),(1790,1031441426146336915),(1793,9335137994716412084412),(1794,968378385436033174),(1795,1008928926910234782),(1796,11953981098307493601284),(1797,1139548160517439581),(1800,4612122903329531928601),(1802,8523395679932774531204),(1805,591805464962424588981524570308),(1806,9445854497302006997205),(1807,5192893616968946859784893688610984),(1808,454892702778163205),(1809,10847149439983603220486),(1812,1842018980395655174),(1814,901253294632539205489865859109),(1815,119859586490514),(1816,123709689569481),(1817,9445872513898734149806),(1818,549711270947254738863902572686),(1821,1013431976379072665),(1823,33853944789819433645621285),(1824,563000534513369133),(1831,68725584339004),(1835,1031442526463664276),(1836,30829121195326570865147908),(1837,76473782525632611971645460),(1838,119685870012375052243550249),(1841,563003285574426644),(1842,391851652703002645),(1843,8449599694789079015572),(1845,9445854497301805670601),(1852,53332488495129),(1855,14026547232),(1856,68726725025845),(1857,463893304023654407),(1860,1139534415213011092),(1861,9224493560170953719986),(1863,1139547610426384585),(1868,4501469474229873811500),(1869,463918595274121235),(1872,495452590436966473),(1873,109955995140148),(1878,116560313360519),(1879,31133160660864922755940356),(1881,508962288800735305),(1883,1040442025512673415),(1884,88255274414892394825711620),(1886,86871083065377),(1888,53332421533776),(1889,62127776063527),(1890,7583981647),(1891,1139534415213011140),(1893,67103352950413652806238343),(1894,8523409190731656716435),(1895,1040455223679312073),(1896,68010268423848631332905102),(1897,60478978252825),(1898,47834258989081),(1901,1022438075987951764),(1904,6510190624),(1905,9335174030110970544343),(1908,136902620020760),(1910,34088887427092),(1913,8412679160296561352741),(1915,8892402627796626940069),(1917,2140029502325107515398),(1918,508967237542551600),(1920,122060287959187),(1923,454892702778335252),(1924,1153060608667254963),(1925,86863633391633),(1926,116551789518869),(1927,14161494171),(1928,3542193746401240399948),(1930,47834259382345),(1933,105565801316527),(1934,454899300049502253),(1937,990909029500002437),(1939,3726656680787848798228),(1940,1031444175731146949),(1941,454892702644117512),(1943,436899746758729745),(1945,382835107062530056),(1946,37783101318059662709833774),(1949,887253111956381721),(1950,136903762026592),(1952,35737349382169),(1953,9187491977934352736390),(1954,1139534415213011077),(1955,55531914371117),(1957,56630687899710),(1958,31131795439656287464644612),(1959,4612122914324849532953),(1960,436884902143983641),(1961,161082346160172),(1962,68726725238869),(1963,328789163828871193),(1965,1035941177416278183),(1968,162179173105668),(1970,633901773564567414845756317716),(1971,508963389520404553),(1972,60480052453449),(1973,62128917282889),(1974,382843355748802585),(1977,454910297112125460),(1980,68723436593188),(1981,8188125263),(1982,802210535703367721661031981077),(1983,3726625148993857298457),(1984,68010194889106355112902815),(1985,309515537338333352333466976260),(1986,6107619398),(1987,56630956449865),(1989,722987208006830026910370938884),(1990,454899299512557576),(1991,68726725025851),(1992,454917444138770437),(1993,463926292795170823),(1994,436891499951816712),(1995,7382507579),(1998,360328106927792153),(1999,283753167957860360),(2000,508942496182009897),(2001,68726724976693),(2002,309517654139239919536151314476),(2004,119687825511375798970826793),(2005,508942496182009901),(2006,62129789599789),(2009,222105711403052),(2011,508946893221715985),(2013,77380587593335930254500013),(2014,499771),(2017,67627347927078),(2018,7584145446),(2020,4575080794195117850668),(2023,508950742452011053),(2024,436884902143926289),(2025,68725986992188),(2026,8191250673024489439367),(2029,62129655373895),(2030,391835709247488007),(2031,319781964573900807),(2032,563017030409134125),(2034,1139540462862303342),(2036,292763115857453076),(2038,123616465476733266517180420),(2039,9335137994714801275044),(2042,441403896880578610),(2043,315820256148460409418912161107197832716433),(2045,1783461190794838047),(2046,8389255239),(2047,68725315878991),(2050,1567320846489067599),(2051,283753167957860388),(2052,4612176961917619044372),(2053,2951807851952473432101),(2055,2028451434957481429006789376000004),(2056,125351036977176),(2057,224305472921662),(2058,9335137994716411928752),(2059,490917101146767368),(2061,1035923583082487951),(2062,1130531065322324030),(2065,1157564208629153856),(2066,123314603001751481291939888),(2067,1581080),(2068,495452588557590569),(2069,14905478154053499658272),(2070,62127776047141),(2071,5839044659),(2072,1085497268072390852),(2073,1139537711398584407),(2074,10773389486384832880644),(2076,1581108),(2077,508966136890007593),(2078,8388993063),(2081,67077793480751),(2083,67623992074276),(2084,1819489987679658030),(2086,8264952076524132671509),(2087,563000534983155748),(2088,79169199546393),(2089,8855247886883912065045),(2090,98966247743509),(2091,1040429382202810518),(2092,132503634845865),(2093,10847149441632870662150),(2096,8993669139),(2097,123705863905296),(2098,508963388110798895),(2099,79171347030041),(2100,62129655373872),(2101,67077793103919),(2102,1013432526336262303),(2103,83568588398613),(2104,490925348289396781),(2105,1819522976518250549),(2107,1157557610485874752),(2108,67074571862063),(2109,62129655119919),(2110,5111761501465225093730987721425028),(2111,1085493418036633764),(2112,139103322218702),(2113,62129655259183),(2115,574473699433001609407595872390),(2116,6107619350),(2117,3136216737647807332357),(2118,1112516666678870180),(2119,3800470672084522532871),(2120,37782363340203724858834988),(2123,328789163828887559),(2126,328780366661976081),(2127,454911396825079828),(2129,7584145499),(2131,722987208486467894123423760388),(2133,30225285519868054475153412),(2135,62128917176352),(2140,72846340961457692071944342),(2141,4575080794195117850661),(2142,4575080795294830805029),(2143,141304224751712),(2149,14905230449475850674213),(2152,436871705521192977),(2153,136904230830144),(2155,4868293345967529398097962876371080),(2156,292756517445337105),(2158,53332153065504),(2161,50033617788953),(2163,8560320698774204096645),(2166,1044962122512343215),(2172,382838957232390169),(2176,2039832),(2178,76473745654667421163258044),(2182,9445854497302610878665),(2183,3578997148809330630676),(2185,864796144500637868),(2186,20605326119331164229889256190248321065),(2189,328798508603834385),(2193,238718270792957957),(2194,83569393803297),(2195,508967237945114662),(2196,1139547611097522392),(2198,16979255381),(2202,127558852354135),(2203,33852284393686771089858576),(2204,3099161102320341663748),(2206,2292152471876795013740459003682836),(2210,1819516376227225653),(2211,88859811116179601865359365),(2212,60452489595700313713868825),(2213,30527775292244086690578438),(2216,71335183677961896854233301),(2219,136895707488281),(2226,77380144848951916751347888),(2227,1957939),(2228,67103020796430335752716433),(2230,1040457422299799716),(2231,512564606734553706001419346056),(2237,32989308690452),(2239,292763115857379348),(2240,139103322218580),(2243,1153058409308397769),(2244,119860794851527),(2246,454917443333464069),(2247,752156666665238569),(2248,810731505945059460),(2249,851278742642139177),(2252,1067409743314067497)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695527 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2c819820912c5 0xc7c192838f003e 0x352c00f873d0056 0xae1c586690c3a) (w 0xac3ce831d0395 0x4412015c01f0716 0x72e00f831d159a 0x26bc172850b1d15)) (q (w 0x826334861d06c6 0xae18c802b11ad 0x461a192c3090aad 0x24458438b8f6a) (w 0x295c13581f708b6 0x187439e8d510afe 0x14ec46b438f8cd2 0x414c1ac82f287fb))) (q (q (w 0x121646a893912ae 0x24fc277c35921f1 0x235447483fd125a 0x11fc4748485116a) (w 0x9ac0fb8a2b0046 0xc7c6a8857f03a2 0x24221fec01f0cd2 0xff445c890509de)) (q (w 0x235418c831f11d2 0x9ac0fb8a2b03a2 0xff62bf801f1aa2 0x12163cf856701a1) (w 0x314277d11b1155 0x25444a1820701f2 0xa5c2428933118a 0x29c412790ed16b6)))) (q (q (q (w 0x1ad4230875d0a12 0x235418c831f0c3a 0x8c23f8a2b0052 0x7c6a8826b03ee) (w 0xff420b86690afe 0x22ac07c90d8840f 0x243449988c512a2 0x129c06282d50ace)) (q (w 0x85c5cf8a291a06 0x8c10386610cb6 0xa413581f71456 0x187439e8d510afe) (w 0xc7c18c801f11aa 0x9241df40298cd2 0x105c230843716aa 0x1cf41818309167e))) (q (q (w 0x10f400f86690c3a 0x187439e833b07ce 0x1ed2103c0290cd2 0x118214bc43706de) (w 0x62c27742d587ce 0x25444a185e701f2 0x1d8c3cf89b7118a 0x1cec12f880f0496)) (q (w 0x2b2470a850b08f6 0xb5400783ed011e 0xc0414b8f291916 0xc6418f83631b4e) (w 0x81c014801f11aa 0x196c20b865d1b0a 0x62e30e86690e7a 0x24cc4628a951285))))) (q (q (q (q (w 0x62c2b3890d12da 0x1cf46c2865d03fe 0xc64334831f0c3a 0x19840ff8b328317) (w 0xac4038843107e6 0x25b449988c51286 0x1cf42b3856b121a 0x125a14bc6690c3a)) (q (w 0x203c104824916aa 0x7c334861d0c7a 0x2d9467988f68413 0x2d52181c93308c2) (w 0x1e7c1df8a290492 0x2e64104847b0606 0x62c36182971b4e 0xc7c01483c1040e))) (q (q (w 0x7c334861d0e7a 0x2f72014c02b0632 0x239446b818b86b2 0x31c0ce88d511a6) (w 0x143c005907d075e 0x117c25383b90e76 0x340c0978d590602 0x9945aa86030dc2)) (q (w 0x374c1df82490496 0x187439e879f11d2 0x369c00f8669063e 0x257481987b4840f) (w 0x81e23d82068413 0x57a14bc35911ad 0x31c0ce88b502de 0x41f422783af00b2)))) (q (q (q (w 0x356422d84a70772 0x180c3708d03025e 0xc4124824b16aa 0x97c31e880f04d2) (w 0x1874104879f040e 0xc64334831f1b4e 0x1c7468a4207803e 0x97e07c89e08413)) (q (w 0x295c23a8451071d 0x7dc01186690c3a 0x15fc00f8d5104d6 0x40cc3cf895c84d3) (w 0x169c04980ea8607 0x1184007850d1d16 0xf741ec83e1081a 0x143c005907c86c7))) (q (q (w 0x92c3b1873b0772 0x107c22d845f077e 0x86c184830106c6 0x9a4103865d0cb6) (w 0x1cf418f8da70606 0x81e00f86690c3a 0x92c287876315c9 0x117c1f683bf0016)) (q (w 0x15f47a1838f08b6 0x86c32d801f0ae6 0x187439e86690cba 0x2392134c20711be) (w 0x236444d88d316e2 0x9431e8265018a 0x129c1df907d0062 0x1cf4514845b0932)))))) (q (q (q (q (q (w 0x322c1e086690c3a 0x15f42b9801f071e 0x203c23d83be804b 0xe3c0128b550492) (w 0x7c334861d0afa 0x110486b88aa804b 0x2a341c7819d0356 0xefc6e9847b08ea)) (q (w 0x18745aa8249101e 0x243415888d50cd2 0x996474893312da 0x4bc4a885230e75) (w 0xefc1e0824b04be 0x85c180845b14ae 0x231413286611452 0x187439e8269004a))) (q (q (w 0x235418c82070cd2 0x960158029003e 0x253c7b683c1071d 0x25741ac85730afa) (w 0x235401289311186 0xa41038319003e 0x9618f802b11d2 0xa4012831f013d)) (q (w 0x45440e54025803e 0x1aa489485e5088a 0x7c334861d0f3a 0x4be3b085a48053) (w 0x1a4446b8e8111a9 0x23a418c801f1aa2 0xa6470f41cb8052 0x1bf441c42078c7a)))) (q (q (q (w 0x1ea42b386010c12 0x1184182812e84bf 0x27e41b884a30cc2 0x187439e86111072) (w 0x4be004801f0cd2 0x1c5414d8a8d11ad 0x19a43b082d50dae 0x2cfa132c01f11aa)) (q (w 0x143c182845f1e86 0xdc41328e8b069a 0xb8c014812f033a 0x1aac1f680090016) (w 0x1ab412780e904be 0x32bc00f87a9040e 0x18742b386690afa 0x1664745400b8e7a))) (q (q (w 0xb8c00585d30ec2 0x81c35686ab049e 0x32bc00f857d0f52 0x237c014861d0cd2) (w 0x23a418c8f3d0396 0x249446f400b8052 0xc7401580250016 0x961ac87748017)) (q (w 0x1182014c0f5139d 0x1c405a402b9686 0x21c40768a7e816b 0x27ca074c1db169a) (w 0x234a097c49306ee 0xd6c40a41cb863a 0x82610482ee840f 0x176c0a483110c19))))) (q (q (q (q (w 0x23846bb88d684bf 0x2c469831904cb 0x9a618988d5063a 0x23644dc91811415) (w 0x3a3c46a816f0f3e 0x2c45a88d311c2 0x9a4474831f063a 0x26e449642998626)) (q (w 0x72216ac935125e 0x7261898e8f063e 0x7244858a0b12bd 0x2a418980ed11aa) (w 0x1e7c14c85450b92 0x2c13488e91d1e 0x76c59340a9863a 0x7242d58ad68393))) (q (q (w 0x2a605488e48393 0x2532134c7350829 0x2d621c8979016a 0x4ba14cc8d5013e) (w 0x2d344e285b70ed2 0x2f4c349835506ba 0x2ac40ed8181127a 0x239414c8935125a)) (q (w 0xc4c46a8319063e 0x40cc467412f8016 0x231c19588c31aee 0x2394005812f0533) (w 0x4be18988d5063e 0x55a181c62514a9 0x6bc181811b01de 0x16bc34980290986)))) (q (q (q (w 0x18dc42a4157804a 0xc0e077815118c6 0x6bc0ac8d5f18a5 0x55c18186930052) (w 0x245c0128d6f0b5e 0x241c48581af0302 0x4bc48788b9120a 0xc7c472831d0016)) (q (w 0x9618988d50632 0x245c7a7838b1211 0x22e4482890b0302 0xc6418f80a9063a) (w 0x96012831311aa 0x23546bb818111d1 0xa6189831f11ba 0x257c0c0818b12f1))) (q (q (w 0x23540d7831f0052 0x136c62940298626 0x23940058028825f 0x9414c8ae1004a) (w 0x235418f88e50016 0x10441c640258626 0x452014c6750ad6 0x154418484610946)) (q (w 0x45c4cc41578aae 0x2ba4483856b13aa 0x45220c0c735035e 0x60648481810052) (w 0x275408b8a3717f9 0x24b42b580290e6a 0x241449a892f1372 0x235418c831d0016))))))) (q (q (q (q (q (q (w 0x62e88080250626 0x27540a4829f0755 0x6bc2b580290e6a 0x23644dc88e08053) (w 0x236c15880290533 0xc74005818b0302 0x9418988d511ca 0x2f6446c4029a202)) (q (w 0x26ec20b81570cea 0x37dc29785ab0b9a 0x3c1c390862f0782 0x2c39e88e103b6) (w 0x158418988d511ca 0x440401280290a06 0x33d456388d882af 0x23940ab80ed16f2))) (q (q (w 0x4404012831311aa 0x235c18e88d30052 0x35dc4a640298632 0x35dc4ad4157928a) (w 0x26e44bc418192a6 0xb540ab81811e9e 0x55c2b58d9a82af 0x461c05a88d682af)) (q (w 0x2354472800b02ae 0x1ed488080250626 0x234c18c80290152 0xf446a4025863a) (w 0xb641a88bce8053 0x9405488de816b 0x2a614c88b4804b 0x55e48282d51179)))) (q (q (q (w 0x242c487909f120d 0x236c46a80a901f2 0x3874189831f063a 0x1cf4012866f0f52) (w 0x234a054c8df0016 0xd640b782f303b6 0x19bc70e88d711aa 0x1ea474788e90e7a)) (q (w 0x2a400588e1004a 0xc7418c88df0626 0x9433788df1b66 0x4fe6d9813e8153) (w 0x23a41ac905505e5 0x236c19581db027e 0x2c05488b9118e 0x235439e8e1d063e))) (q (q (w 0x19bc46f87a90626 0x452a054c31d004a 0x4fe1ac83a90702 0x3bc3e28fb31c21) (w 0x6bc548813f01ea 0x398c498413f9fc2 0x234a0b7cf4f01f2 0x89c19241819372)) (q (w 0x236a0c5c0a90e7a 0x243a16ac3591fa6 0x63a0c0c18105ea 0x60445c88c720aa) (w 0x36942b081570152 0x235418f8319063a 0x236c00580250626 0x23640128da50ac2))))) (q (q (q (q (w 0xc7c189809e8303 0x23a204fc18111d2 0x27c886856b0306 0x27e0128da50e7a) (w 0x1c44cd8ba11cb1 0x6060af80ef01ea 0x44344a0830380e2 0x2ac47a781af129e)) (q (w 0x1914485895f1de6 0xc74054800b0e7a 0x9418988d5013e 0xc0e0ed83028623) (w 0x6bc4a98909127e 0x15842b581571e9e 0x2a400586450622 0xc6418f8da5063a))) (q (q (w 0x9418988d5013e 0x15bc554832a82af 0x27c6d280a902ae 0x55e012831311aa) (w 0x2042188c35915ad 0x3fc03087d90c4a 0x76c179918d2272 0xd645e782db0e42)) (q (w 0x144418885af0b6e 0x14e42f684250b0a 0x22e400588c70656 0x36940ab831d063e) (w 0x27c012831311aa 0xfd419f40ff8152 0x16d482743119612 0x76c1ac80ff137e)))) (q (q (q (w 0x1d2445c88c70656 0xc4c46a80a90016 0x9418f8da5063a 0x14e40b740ff813e) (w 0x3de43ea8ad282df 0xa740ed89d71fc2 0xc9646a8753035e 0xc944a9910d1289)) (q (w 0x1cf43228749137a 0x3fc0b786e50016 0x369418c809f02ae 0x94054831311aa) (w 0x33c43283068657 0x6bc548815d221e 0x235c19fc07111aa 0xc640ab80ff0656))) (q (q (w 0x241a195c0a90626 0x2424482910d027e 0xc74005873d121e 0x55c07f816f0ea6) (w 0xc4c46a8319013e 0x27e19580250152 0x45207fc02515b2 0xa20abc6d7082e)) (q (w 0x2a400588b51e9e 0xc7c18e80ff11a6 0x287c07682f282df 0x76c478814916ca) (w 0x241c516891506b2 0xc4c18e818b11aa 0x250449f85030ac2 0x19bc005873d128a)))))) (q (q (q (q (q (w 0x5bc07f80a9004a 0x6bc0ed81808317 0x3b4887418180e2 0x5245b28d95143e) (w 0x254c47c85610a06 0xf446a89150302 0x5bc005873d0c8a 0x22d446980a901fe)) (q (w 0x604014403d8316 0xf44af88c31216 0x3fc054800b0c8a 0xf618e831f0316) (w 0x9404f879d11d1 0x243a01ec03d02df 0xcfc18e8753027e 0xb9c0b780ff0016))) (q (q (w 0xf688080a9007a 0xc94483413f9dd2 0xf44a2813f063a 0x1b94005864505ce) (w 0x5bc07f80250152 0xb54474403d958a 0x9404f879d0152 0x4fe18988d501fe)) (q (w 0x104460c8cf50399 0x15dc18f809f0152 0x4fc46e8025063a 0x86c3dd416f807a) (w 0x6060b780250cde 0x5bc012866f0f75 0xd34139824e82df 0x26606e83710132)))) (q (q (q (w 0x118404c8dc101d5 0x134c275870b0e0a 0x370464f40998a0e 0x3c28385ed01d6) (w 0x60418e81cd07be 0x1e741848301063e 0x2a40b78227013e 0xf409f8577004a)) (q (w 0x264227805919ba 0xf5c0fe800f183a 0xc2418081cd07be 0x5bc10b8227060a) (w 0x1e7400581af0302 0xc4c07f809f0f56 0x4fc18e8577063e 0x2a401e80250cde))) (q (q (w 0xcec4ea400ba202 0xf61588d24804b 0x17d204cc65f13e5 0x1584297409f95ea) (w 0x16bc2f840a98a06 0x3fe58e8fa481d7 0x2f4a09fc13717b5 0x2e42074c69301d2)) (q (w 0xcdc49a416f96fe 0x62e17c8a808303 0x736497912d1261 0x3cd20fec56711bd) (w 0x26e446d42178d96 0x89e1ae8aaa8437 0x1dba139c8111675 0x257a16ac35d20e2))))) (q (q (q (q (w 0x238a184c8f90bb6 0x5042aa43138016 0x1e7c3a741418a16 0xf7445d8926864b) (w 0xf6409a907e8657 0x424419b413589be 0x1a5c0f08c8e867f 0x421c0048b5c869b)) (q (w 0x160c0058993064e 0xc9e6fe83dd0cfe 0x14ba1b1c73f1689 0x3f5421143719e52) (w 0xe2e22e8ae686ef 0xe2a1c6c82d06c1 0x82c099438b8b8a 0x19c07a815a8417))) (q (q (w 0x4fe205813e871f 0xcda1d7c6711bb5 0x102c6f743b99e22 0x1b345a586f4877f) (w 0x324689808e87cf 0xfd62568a5287db 0x20aa1feca151f65 0xf7429f440b80e6)) (q (w 0x176423844158af2 0x107e2718a16882f 0x2bca21ccf292061 0x1c8c16a443d86b2) (w 0x1b341af86f48883 0xb6462583bc888b 0x113e3a98b1d06aa 0x411a22ec25b16bd)))) (q (q (q (w 0x2ebc1d68d1504a6 0x12ec21a447186ae 0x42446a447b939a 0xbf617e88d48213) (w 0x44a086c2e70219 0x41446a411385ce 0x42e08588d4820b 0x235217cc2f911a9)) (q (w 0xb7c46a430f861e 0xd9e1b388d485bf 0x23520f8c1f111a9 0xb9c19641f583ea) (w 0x7de17381f6865b 0x23521b6c36d11a9 0x296446a447f9702 0x129e2ac88d4892f))) (q (q (w 0x2352277c9f511a9 0x351446a45099ba2 0x143e1738d8a8a1b 0x3ab2291cce911a9) (w 0xb9c049453b85ce 0x14fe1738f1a8127 0x414a2a0c2e72099 0x439c46a454785ce)) (q (w 0x15661738b048aa3 0x23522b7c2e72225 0xb9c8194285850a 0x160e17391908aff) (w 0x2b7a2c2ca2311a9 0x2ee446a458785ce 0x162e1738bfa8b13 0x33fa053c2e7014d)))))))) (q (q (q (q (q (q (q (w 0x106c46a459985ce 0x39617380e48837 0x23522cfc2e717dd 0xb9c4f3401f803e) (w 0x110e22188d48b43 0x23522d2c2e716b9 0xb9c20a418b8316 0xf3c50c8e2085cf)) (q (w 0x14743918ae2879f 0x169e00b8015082b 0x173e4ac800b12a9 0x174e30c86c51381) (w 0x35747aa904301fd 0x177e53787530d26 0x179607d908b05e5 0x448a2fdc1d305e5))) (q (q (w 0x44b44b045fd81ea 0x159466345cf8b9e 0x157428183708c03 0x81e1a9820686e3) (w 0x1a4c34d8f532069 0x41c2c386408c07 0x41e29785370e6a 0x99c283859f05a1)) (q (w 0x1c42168cd650656 0x1a1c3618451047a 0x1184475879507ae 0x28e41c186910392) (w 0x8f63a983591316 0x23a44718d1f0159 0x1094331841111ce 0x296c1868dbf0e8e)))) (q (q (q (w 0xcae281856507ae 0x1a4c076831503f1 0x3c1ef88e10a6e 0x239c4748425015a) (w 0x140c6598d630886 0x7e602d83190aca 0x7e60fc832b0389 0x23ec68f823d11f9)) (q (w 0xf2c2b285390612 0x1754281874702ea 0x372c467423d973a 0x40c43b823d1202) (w 0x13746df830d11ae 0x3c045a481c50822 0xf2c6b185650b0a 0x15946bc410383f2))) (q (q (w 0x140c659800f0a06 0x23a2081c1030aca 0x1d1c0ba41f99362 0x171c2e0850308c2) (w 0x172c63c41038206 0x36f476341758b86 0x8f608187d11e8a 0x53c5578ee110a9)) (q (w 0x16c34e432b81ea 0x259a1efc5391242 0x256c4b889010796 0x23bc1e5869c8887) (w 0x110c46f805b125e 0xf7e1ef88e889bb 0x44b447444dd89ba 0x1c418b88c48b0b))))) (q (q (q (q (w 0x13ec3dc4587845a 0x23142a0805d0a3a 0x220c42183d3062e 0x76423486a710f6) (w 0x8b411486ef0dea 0x40e42c3804d14f2 0x23a418a805b121a 0xf8c840458789ba)) (q (w 0x12ac26386111146 0x8ca2e0c9390dea 0x8ce162905905c6 0x3c1f5916f1b25) (w 0x8c411a85cb2102 0x2df47028827009e 0xd040b8816d0126 0xc3c127875f05c6))) (q (q (w 0x176c0a481950332 0x24e0e682330382 0x2c5c11b870f144d 0x5b6358821f1c0a) (w 0x3c242ad84a12101 0x24c358816d0e72 0x24b43a385c10466 0x7340a485db0332)) (q (w 0xb5c3998e5a8127 0x2c5c7e2893682db 0x22f407c816d1c0a 0xf8c840860d0ad2) (w 0x1a4425584c71146 0x41dc49c86ef0dea 0x24b449985db0126 0x7340a4830f043e)))) (q (q (q (w 0x24e477851111d2 0x41bc45e909d1145 0x24c0ce81b9037a 0x24b44778933061e) (w 0x15a44d1825e8127 0x22f445180fd141a 0x2414116807100de 0x24cc2ed892d0126)) (q (w 0x144447481cd0e8e 0x8dc165409391de 0x104439c8e05043a 0x15540078e3108c2) (w 0x154c7808df50266 0x524049856513ca 0x73449985db0e8e 0x1444474858711de))) (q (q (w 0x9e413e828309ba 0x9d41208381070e 0xdbc794409386f2 0x140c2ae8ec71b2a) (w 0x5b636f8c6881fb 0x2d240128269001d 0x5c613788e6804b 0x405a0cac1db0ca5)) (q (w 0x19ec31d41c183a6 0x2212118c3d90d56 0x8ce3528361105e 0x14cc016826b03ed) (w 0x1ca4395908d0c76 0x8de23786a2846b 0x9a61ac87711a2a 0x1afa13ac05d045d)))))) (q (q (q (q (q (w 0x76c11b42798f0e 0x8de1218f791f46 0x7cc32082710065 0x7ce00388dc8067) (w 0x242c4828a3d0815 0x11a40f688ec84e3 0x3e5c3908b5f0702 0xac47d089b11bc2)) (q (w 0x258c49886c50c96 0x7b6310853d12c2 0x7b446e800700ad 0x239c2d582710b56) (w 0x49c1f9867b09ea 0x19fc335840f1462 0xbec1ee844908a2 0x15e42818dfd1326))) (q (q (w 0x9e417e4057862e 0xcc02b81f5050a 0x103c518800f024e 0x112439a873908b6) (w 0x264c2bc84510cf6 0xdaa019c3dd1bfa 0x59c0ce813910ee 0x1ce439585250b9a)) (q (w 0x140c211805300aa 0xf7422484510cd6 0x118410c89930af2 0x15e6fe85050066) (w 0xea475e820912e1 0x17ac3d8889f10ee 0x5841bc8cb921ae 0x3b421180530616)))) (q (q (q (w 0x262c49e41618736 0x1cac185831706f2 0x1ae435a81610e72 0x15c09385990d22) (w 0x1540298219014e 0x19ac01984610846 0x1144224867f0cf6 0x1cac2bc83dd05f6)) (q (w 0x140c28287350e72 0x1742019cdfd1326 0xcc718805588e6 0x1b2443c40578a0a) (w 0xbbc0e981d90e42 0xa8483240a785e6 0x7b63b585f082c3 0x27cc44d8463076d))) (q (q (w 0x7b437b80eb0566 0xd7446e898702c2 0x12ac27a80a706aa 0x237c47188d311ca) (w 0x19ec335803511d2 0x49c173800f01da 0x38c428180571e46 0x15e6fe85050066)) (q (w 0x1cd42bc83dd09e1 0xcc6fe89930a0a 0x11345349188814f 0x41c13041278e6a) (w 0x1cc423089bb08ea 0x24445441078a0a 0x1c2a7890b12c6 0x135428188e70123))))) (q (q (q (q (w 0x19fc33d866b020e 0x15e41ee8057024e 0x141401984ab1326 0x15202bc0a71bfa) (w 0xc9c47388dd000e 0x29c02b85090212 0x141428180331c62 0x13cc0488cce8067)) (q (w 0x1bda02bc4ab08e6 0x226c26482b303da 0x23a457988d311ca 0x112420789bb11be) (w 0xb0a02bc5ab00ae 0xf7445d85c71c62 0x37f4007807b0936 0x2462bc80331206))) (q (q (w 0x3482053c19d0be5 0x17c2028c44900a2 0x237c05380510956 0x16ac076857900ae) (w 0x19ac6e2405180f6 0x26ec2cb805480af 0x104c1df81330892 0x14403d85790276)) (q (w 0x15c6c6847f0636 0x37f4007809100f6 0xcc24d85791206 0xc7c473405187ba) (w 0x349c228405180a2 0x6741bb8ebc814f 0x104c083c8df0bee 0x15c22685970b3a)))) (q (q (q (w 0x12ac2d5807b08c2 0x13ac273849b08e6 0x240c33d80a709a6 0x15e401980511bfa) (w 0xcc481800f07ba 0x226a019cdfd0af2 0x13ac46f88b51e5e 0xf7422384ab09ce)) (q (w 0x1462d5867b0066 0x36345e287451ae9 0xa242e885050b36 0x1c667842322da) (w 0x15e2f680510a72 0x23742cb8f010219 0x363435485d1005a 0x1cac846863b0462))) (q (q (w 0x19ec01983dd0e52 0xfbc0fb407b8bda 0x160c5b285d1062a 0x23443488643005a) (w 0x17b42d58dc314f6 0x395c07684cd11ae 0x23a401988b50cf6 0x29e1ee8de91376)) (q (w 0x37a41ee8dbf0021 0x237420880a68023 0x15e028805700f6 0x237a03dc5c90901) (w 0x16a40af40a780ae 0x1ebc084c6070326 0x1274250849f0e2a 0x37423080890472))))))) (q (q (q (q (q (q (w 0x3b4086858303ee 0x18ec6c6802304d6 0xf74394872b211a 0x22ec273867b0066) (w 0x49e44380590b8e 0x23209dc7af0d05 0x16840e38d8d0042 0xf74691813b0c26)) (q (w 0x221c273867b0066 0x1874696413b8f5e 0x3bdc11d81f6838f 0x9c656d861283db) (w 0x16427380890212 0x184c05f87148213 0x1c1c30380c6817f 0x29f4084808d017e))) (q (q (w 0x36c07681ed0c86 0xcc0078dd501ba 0x19ec2738e1b1a46 0x108c250813b07ba) (w 0x22ec2e38127038e 0x23602880a7110e 0x21401085a11b19 0x133445e40bf87ba)) (q (w 0x233c07683db0276 0x3c0468dd508c2 0x221c45d85c7017e 0xcc1ee807b014e) (w 0x1ee02b80510cf6 0x1ec046c10311bd 0x2a24473405780ae 0xb422886430e0a)))) (q (q (q (w 0x395c33d83dd0042 0x1ec52588e680f7 0x4d40fb407b9cae 0x8c83f867b07de) (w 0x174402a907f08a2 0x1044008807b0b2e 0x14433d83dd0206 0xa24211401180ae)) (q (w 0x15c473405588b6 0x1ea411a910c80af 0x1ee33d83dd063a 0x333c354879d0e19) (w 0x108c21f849f00f6 0x4402b800b210e 0x4633d83dd00a2 0x1f411888870ba1))) (q (q (w 0x36345e885a50e6a 0x44004859f01ca 0x4633d803307ba 0x1cd42838d990219) (w 0xf74008852f0a6e 0x1f92008c67b0066 0x1184287800f09a6 0x14633d83dd0a0e)) (q (w 0x15e23084d316dd 0xf740088589001d 0x15c26f804a80f7 0x154439a84a680af) (w 0xf7402b807a814f 0x15e33d8011014e 0x22ec22f84ab020d 0x12c275859d0b56))))) (q (q (q (q (w 0x3c3948da90c3a 0x165c2c4867b014e 0x14141ee80110a5e 0x3af4455407b80ae) (w 0x57c0ce81931e16 0x3b445d8033116a 0x14bc2cb84eb0b3a 0x1642828d8d0096)) (q (w 0x1ec2268045008e 0x19ec0538057001e 0x12e1ee80110b12 0x363402582f91485) (w 0x19ec00880570a0a 0x419c01988b48023 0x12e25585f509d6 0xbcc82780ed08f1))) (q (q (w 0x1ee45f88ce80af 0x442b8804b11bd 0x442b888de8097 0x15e1ac8056814f) (w 0x112c02480470615 0x14e02986388093 0x2fe35681f10c85 0x31e008855f11b9)) (q (w 0x190a028c50500a1 0x15c1ac81d10ee6 0x14842d5867b07ba 0x157c4618007119e) (w 0x87c4e880330022 0x1a4461b871080af 0x1ea06dc2cd14f6 0x44d42f9819d1fee)))) (q (q (q (w 0x370c06d89671202 0x157c33d8033059a 0xf74053804b0022 0xafa03dc0570b56) (w 0x12c33d807b0d52 0x442af81f280f7 0xaf450d844a81b7 0x1ecc38b870d0472)) (q (w 0x15c433d90310c86 0x1ec06d83dd0096 0x24f2072c0110aee 0x16ac53d81079cf2) (w 0x1ec05380db00ae 0x23a202bc0e50d22 0x3fbc321869113a6 0x333a03dc67b07ba))) (q (q (w 0x35d2072c0110ae2 0x23743dd87450602 0x39423084230b36 0x8c22580550a42) (w 0x157c025867b07ba 0x1ec0fb80090022 0x333c371405580ae 0x92414a8ef700af)) (q (w 0x12c2b8867b00aa 0x157c0f9807b0022 0xa2c02b40558022 0x29ec34887170e1a) (w 0x41c46740578b56 0x15e3d985ab00ae 0x193411486c318a1 0x354c65c814503fe)))))) (q (q (q (q (q (w 0x1ca430b81a911ea 0x18ec0e881f51216 0x3fbc003869d0a9e 0x40e418780570d52) (w 0x157c0198511003e 0x29c02585710aee 0x19ec02a80bf0022 0x14c024405587ba)) (q (w 0xfcc81782f08093 0x8ec225405791ba 0x157c076804b00ae 0x1ab40fb81d10022) (w 0x290c01683dd0c76 0x164c0fb40578cf6 0x1b0c1bc81171dee 0x31c3ca87991352))) (q (q (w 0x12c33d82f10e3a 0xb40e8805701da 0xec404b89d6805b 0x23a47d188e314f6) (w 0x31e1bc898a80f7 0x3fbc321869100f5 0x3b402b861d005a 0xb6053867b07ba)) (q (w 0x116404b90291029 0x28e42d785b706ba 0x25844858fa314f6 0x112c1f9853d12ce) (w 0x1aa42438d830046 0x291402881ef0d22 0x18ec118872b09ea 0xb476d8e671486)))) (q (q (q (w 0x442af867b07ba 0xb602a80a70096 0x11425486c304d9 0xde465c844b0222) (w 0x1aa40078049081e 0x15443958507148a 0x3b6c733863b0462 0x2fc02a804b0ae2)) (q (w 0xb416f83dd0cf6 0x4232022c0110abe 0x12c65c804905f2 0xb7c1ee867b017e) (w 0x24f41a4802d008a 0xcc467896709de 0xb481c80110abe 0xd6c65a4051808a))) (q (q (w 0x238c46b83731ef6 0x29ec51c85af0b6e 0x1ca431d86910ea6 0x15402484ee80ab) (w 0xf7433d804b018e 0x29c022801f05be 0x36c028802d2072 0x46008857711ce)) (q (w 0x395c2918105001d 0x136c4fd86d4805b 0x2cd429e404598a6 0x3f22024c6c70802) (w 0x3d34178404b9f7a 0xff41d440518446 0x2940108d2080ab 0x1ee3a9831080af))))) (q (q (q (q (w 0x216a04bc03b0f91 0x16dc2d78257044a 0x34540d79079075a 0x2fe3a983591362) (w 0x45ea063c0431df5 0x424431140db86a2 0xe0462640e593e6 0x28e434d80e4820f)) (q (w 0x4462618a3e8213 0x10a2093c56918c9 0x105209ac0f92012 0x18ec31e83c103a2) (w 0x11dc210413b81f2 0x51639f856706c6 0x1b142228ec31f85 0x7b665f83a8838f))) (q (q (w 0x27020f8c747054d 0x1e5c40687191092 0x9dc7e141f598fe 0x1e8c6bf422386be) (w 0x2c22f81448463 0x8d636889e2828b 0xc9211cc96f1275 0x8ee2b2867f0e7e)) (q (w 0x3e3c8418d5d067d 0x9263498753153e 0xa3212bc3f31579 0x3ec1e7426d8986) (w 0x9de12e863081f7 0x212438c83f51931 0x318441187010c56 0x25bc43f42798b66)))) (q (q (q (w 0x10bc31583f90d4a 0x9e464984ad0e32 0x122c21742798b66 0x172c50242859ffa) (w 0x3c3483788c08513 0x43c02b81768517 0x3b4202bc45f01ba 0xfb4006804702f6)) (q (w 0x1f1418340478192 0x315c63740c99246 0x1b3c24740dd90aa 0x3f847d9410f8916) (w 0x8541cb8e0482ef 0x1b14893414b8296 0xa3618788d2842b 0x10d42178013012d))) (q (q (w 0x25e58c88e88027 0x32214ac041180d 0x45142fd42a79d06 0x12cc428879b1f66) (w 0x1b142d985ad1bc2 0xc03a42b381f2 0xd7c62e40758256 0x214422c8055040e)) (q (w 0x1d4c0d884c1162a 0x6c6665844880ab 0x31fa15fc131001d 0x1c847a342c38662) (w 0xb2e85d8fc905e2 0x23b2166c09320d5 0x65c11742e388d2 0xb9e051901a832f))))))))) (q (q (q (q (q (q (q (q (w 0x237a107c20f1169 0x27f447242fba24a 0x7c0b242fd89da 0x236c3a9824911c2) (w 0xdf471f8f5682cb 0x11f44c588d90742 0x26c483c85ab0b72 0x9263a990511472)) (q (w 0x924180c39f1315 0xc047278e988493 0x1d4c1248a6f1fc2 0x159433888a08493) (w 0x297c46c8bff08fa 0x924471801f11c2 0x236c0b288e509da 0xbec18788d30796))) (q (q (w 0x2e8a0b2c21920a2 0x11842ee840d0dae 0x15c42778527061a 0x28e2124c4ed1d6e) (w 0xdcc578807b073e 0x236403885e91316 0x41440ce88e50492 0xc3c46982fb04de)) (q (w 0x238c00f88e11fc2 0x2b14473816511ba 0x2daa124c7530432 0x7c47082490602) (w 0x2aba124c75311c6 0xdf45558c050a5a 0x3f844c583810742 0x372180c7531f26)))) (q (q (q (w 0xfec1b2810f1f0a 0xc0447080a711b2 0x1cc1248d1f11ca 0x234c0b288dd04de) (w 0x239c0d59125061e 0x662053c219158a 0x5960a48e0505ce 0x11f4397868d0315)) (q (w 0x2b141878cc50a1a 0x32e420d83cb0bb6 0x15c0c9418b85be 0x172c2e18461014a) (w 0xf2c0a4841b0316 0xc3c2ed81651972 0x34061405785be 0x11c0c982631c5e))) (q (q (w 0x362ed80a50aa6 0x1e3c4728751133d 0x11842e586bb198a 0x15c30f8437001a) (w 0x32e41ca849705fa 0x19140b28379072e 0x4144187819d05be 0x5f42ed81490e8e)) (q (w 0x239c17d80a711d2 0x4072023c219158a 0x331423e878f0d1e 0x15e2ed85cb0d76) (w 0x1a3c038825719c5 0x234c662847d11b2 0x30e470817d0bb6 0x170c23084d90019))))) (q (q (q (q (w 0xe5418280570186 0x236c0a483791972 0x2392006c17d0796 0x4204662847d153a) (w 0x3470283e303fe 0x238c00f9057092e 0x5f40a485db008e 0xb7c82880a711d2)) (q (w 0xbec18788d3033a 0x22d410c8ac511ce 0x3610c820f0432 0x11e273867b1421) (w 0x1e3a02bc7a30511 0x2c5465a40a7976a 0x1d1c6f940c38faa 0x62e4b2870082cb))) (q (q (w 0x64e07689bb0a69 0x1af2124c68711a5 0x15b409f4257878e 0x98e2f08dac827f) (w 0x21a144c54f0b9d 0x6f42bd40878b0a 0xbf6655858485cf 0x2942180c0110c69)) (q (w 0x31242c243058022 0xc460818d90861f 0x88a06fc0e101bd 0x1b3410b40e184f6) (w 0x8261ac8208842f 0x41e2111c25d0465 0x1d1c12f42338ea6 0x43e200810e84bf)))) (q (q (q (w 0xb4213dc0f70b4d 0x186444442d18ae2 0xb1616288d28637 0x234a0f4c1e911a5) (w 0x19cc469431d8cfa 0xd0633b88d2864f 0x234a18ac31511a5 0xaf446942cf859e)) (q (w 0x22604488d2857b 0x234a03ec07d11a5 0x7ac46942118422 0x7be0f788d283d7) (w 0x234a042c08511a5 0x87c10e423f847e 0x7de10f81f6843b 0x1a22169c21f05a5))) (q (q (w 0x87c0474349843e 0x87e10f832c811f 0x28e2196c6e506d1 0x7da1b1c35d0382) (w 0x9ae31f863b04d6 0xda63a282110cc1 0x3cac7bc803f1f05 0x1c40ed8b0d0c8e)) (q (w 0x8ac3ee913686d7 0xec40c44377845e 0xe5e4fd80c8872b 0x3d40ad801505e1) (w 0x844193823e876f 0x403a1e7c2cf077f 0x11ac1e943db8e46 0x18021f5c51d07c7)))))) (q (q (q (q (q (w 0xe479943ed89ce 0xfdc0c543f598ee 0x28844ba87c48317 0xe4e367839287fb) (w 0xaf616282bd049d 0x23ca200c567082d 0x225a205c94f0bb6 0x12bc2df440d908a)) (q (w 0x318c3e48855108a 0x23a207c06700be 0x3b6c32044138042 0x3d443e844e882b) (w 0xa2220bc3550002 0xa2629c857f000e 0x1a48a3442191d2 0x1a640281250002))) (q (q (w 0x7ea092c3571f55 0x187436f849902de 0x10443a18c690cd6 0x3d3401f8e5882df) (w 0x3c1c3fb815b05b6 0x7ee586807103b6 0xee01d804102b5 0x2542211c3590391)) (q (w 0x10de07680f91cae 0x1efa21fcd3f1aa9 0x7be04e861d03de 0x111e1a0841115fd) (w 0x7da226c3e91659 0x19ec17043ef87de 0x4c40b742e187b2 0x9ae39a826a87b3)))) (q (q (q (w 0x140c004859f1999 0x10fa22dcee30cf2 0x6745ee443f8a06 0x34941408a7888bf) (w 0xd548bd44738542 0x3de447f845888eb 0x2eda23bcf350d32 0x8d223cc211013a)) (q (w 0x3bc43c42358702 0x764117447d800a 0x2d5c4eb447f80ca 0x125624a8708891f) (w 0x8fa24cd1650ab5 0x27245a341e983d2 0x125424c423f83b6 0x36d46f18adc892b))) (q (q (w 0xd0c39782bd0c76 0xc7435489f11a5e 0xd0e2ec8bc8863b 0x1b8c7dd82d30e25) (w 0x126602d892e85a7 0x3d941a783c11ed9 0x1c4a24dc0f913e2 0x358224ec4e30d66)) (q (w 0x261439184fd0bfa 0x129e2eb906c893f 0x7ae0f586ad0f01 0x12a625e87c52055) (w 0x4a260c721214d 0x3f3a079c0f30a2e 0x1fec43f44c984aa 0x16447fa44cd83ca))))) (q (q (q (q (w 0xab403384bc89a7 0xea41d6815f02b2 0x318c0ae42ad8342 0x3bc07a8aab097a) (w 0xab41bd837f08e2 0x350479a42ad8342 0x1c6c38f84fd1a2a 0xfec42e898506f6)) (q (w 0x34543748ea086f7 0xdec38d871f1232 0x1334134437b930a 0x11d468b820884d3) (w 0xc6c2028e2286ff 0x26437b44bd8c32 0x9b204ccf5520d2 0x9b67b9851f09f2))) (q (q (w 0xd640d082ad0751 0x13361019096855b 0x32e17880cb0a3d 0x87226acc89180d) (w 0x145c80544d9851e 0x1d5c37d44db85da 0x2d0455544dd86aa 0x132a26fc97d155e)) (q (w 0x342460a44cba0d2 0x12cc12e8c0b0d4e 0x13be37a8efd0dde 0x68c60090af1945) (w 0x10cc2468de089e3 0x2152279c071095e 0x3bc55787c9131a 0x248c0ae815900ba)))) (q (q (q (w 0x2f92282cb15215e 0x61c28245078b6e 0x141c49190af162a 0x3f6c07f41878346) (w 0x3e2a07fc4730d26 0x31c4141827d007a 0x4bc1ad87ff040e 0x3d440d78afb18a6)) (q (w 0x13c26c403d8562 0xd6c0068bdc809f 0xf4c28e412f99fa 0x1dbc2dc8d16840f) (w 0x51c20c435b8ee2 0x10660368c90828f 0x19c3e2904910f1 0x5640af811d0232))) (q (q (w 0x46425444d9a2fe 0x474033917f02b2 0x27ca08cc15902be 0x3e8a254cf111c82) (w 0x2aea282c243194a 0xcaa283c07118ce 0x57c0ae80ef023a 0x2fac4e3411d8346)) (q (w 0x31c4198825904fa 0x2f745998f570756 0x3092284cabb0562 0x17d4256842d885a) (w 0x3ecc5a583aa8a1b 0x423a287c851196a 0x1c74390821307fe 0x38a428b825305da))))))) (q (q (q (q (q (q (w 0x143c1ab917f075a 0x214444784590be6 0x336460b85f5095a 0x2abc06790a6895b) (w 0x148650088b48a1f 0x19c02f8cd90a19 0x236c2908f0d02be 0x52445b450d91b2)) (q (w 0x14967de89948a47 0x27cc1c484c91dd9 0x16b407c869f106e 0x149e1f385250b66) (w 0x14d63ca8abf0f35 0x27442f68a0105f5 0xc5457a45378a1a 0x151a286c50d0a6e))) (q (q (w 0x44449c8143062e 0x4462da8aa9193a 0x307a29bc2c31f91 0x59450945479736) (w 0x3cc48d416585ae 0x3dac34f85ad0b66 0x3cc7f445518d96 0x40ec2a88de08ab7)) (q (w 0x235c08886210986 0xbbc0e98fc88aa3 0xb6c32c83e70a4a 0x3e7401d83c9180e) (w 0x22d451d8a2f152e 0x15441cd831720de 0x143429c84c30222 0x22d422a823e8aa3)))) (q (q (q (w 0x23a42a8829911c2 0x14342f687490222 0x1a7a11fc8d911ca 0x16b43678b570ab6) (w 0x136c7e142998b66 0x1e5429a839f0e3a 0x2bc42f782990f36 0x133411c4299895a)) (q (w 0x11564288855195a 0x5a426682390fd5 0x1d6450785950742 0x17c425c845509f2) (w 0x25f464e84ad15e2 0x3620b4c1a90532 0x1c7484b87670252 0x9fc64c89f30502))) (q (q (w 0x5ac7f485350426 0x3cc4478cad1092 0x214441187f10fd2 0x16cc2d681a90d3e) (w 0x8e625685ef15e2 0x2abc094816b1239 0x144c03087c70fde 0x10cc4098aab0792)) (q (w 0x14d424686d3085e 0x25bc72e40619fd2 0xfe438e8381073e 0x3cc2178c932026) (w 0x17bc11c80610a2e 0x16b42d984ad15e2 0x74c1b040618352 0x1b3c1fb8b6081e7))))) (q (q (q (q (w 0x3cc17841299ef6 0x9dc43940f385de 0x16d41e3818f04f2 0xbd4030416b8b5a) (w 0x126c45a40618532 0x18446b87a5062e 0x16ac04b816b11c2 0x8fc37285390a1a)) (q (w 0x1c6c1288b0880c3 0xf04018851903ee 0x5a447190311252 0x2aa447488e10d52) (w 0x8fc64e81950dca 0x235a018c50d00c2 0xd3c47488e10f96 0xbdc0a183c103a2))) (q (q (w 0x4e4837851f156a 0x1840ca8c9d0062 0x2364286823f0dca 0x217c5e78d168063) (w 0x1b341508efc80c3 0xbbc85e82f08273 0x210c1ea8c928287 0x2f3c44181d9194a)) (q (w 0x3e8c1aa82371ef2 0x16dc3a9824305b2 0x4f429141698b5e 0x6560e588e682d7) (w 0x37e230861f01bd 0x10fc6ca8dbf1ac6 0x140c2c1859f021a 0x8fe2f087a68473)))) (q (q (q (w 0x29b4470891511a2 0x339405483c111c6 0x16d447388db0016 0x4ea121c1950b56) (w 0x9de30e86670d52 0x29e213cc31311cd 0xac405a834d17d6 0x35e418f823884ff)) (q (w 0x2c281856119b6 0x23a446d85ab0e7e 0x4402121c8e70486 0x65412188e50566) (w 0x8e2140c27911ce 0x140c2b08cdb1af2 0xa6646d873f0016 0xc7c837910f1169))) (q (q (w 0x144404b868511b2 0x65447382810486 0x90e26985bc812f 0x33da134c3c904d1) (w 0xa0646588b70706 0x36546b183d701bd 0x167c2c1810d087e 0x2a42b08cdb1af2)) (q (w 0x236c39f800b0a06 0x1b8c055849c8153 0x14fc169875f049e 0x1abc27180571a56) (w 0x1e7c005840108c2 0x52c71940ab890a 0x1cc439c89a700a6 0x182c2aa81331c62)))))) (q (q (q (q (q (w 0x1cfc00585db0292 0x37e242879f0ace 0x16ac1cd80ab11c9 0x1b1414f879a8157) (w 0x37c055800b11c6 0x2ae46f88e90b56 0x37e1ac87df161d 0x23441bc85db03e1)) (q (w 0x23946e58cf70d8a 0x238c1ac856701be 0x41bc05588b50016 0x16ac05481cb11be) (w 0x15ba04bc31f012e 0xd0c23040a98732 0x2ae3d1841f01a2 0x24f204bc09711cd))) (q (q (w 0x37e49789330b6a 0x17ea04bc09715c1 0xffc16041f186ba 0x33d411c424f87ee) (w 0x157c41e852f1af2 0x239a11cc7470a06 0x741ea4097812e 0xa7c07a82f0853f)) (q (w 0x17641b842b387aa 0xf2460842c18baa 0xbd63668bcc85a7 0x11440118b2b0c85) (w 0x12ac37a402387c2 0xd0e2b3867f0046 0x7a2051c0a30181 0xd5411340c1810a)))) (q (q (q (w 0x89e1c88cc283d3 0x11821b8cc6d0459 0x17f45b1439996ca 0x146c28f876d0e46) (w 0xf2607c8aa501f2 0x316c39c804f1c09 0x154c0df404f9516 0x31e418841bf8aca)) (q (w 0x15943d180d11bc6 0x5d60ba88a08623 0x6621ebc411123d 0x6e471a83f9809e) (w 0x3c043a3813d06de 0x100671d8a8b0ad2 0xb8483f808307dd 0x1cd46c140838cf6))) (q (q (w 0x15b409e81230d02 0x36aa170c4110e86 0xf0c4f943ef8ad2 0x455c54143c39682) (w 0x33600580cc88ab 0x22d2242c3191279 0xfe222ac8d908aa 0x38411643f98292)) (q (w 0x1154472448d8402 0x1c7c64441fd83fa 0x194222ac51b1276 0x24ec213849d8406) (w 0x7f2213c4af0a3e 0x35520fec8e7012e 0x3a256c73f1536 0x26ec11f814104c6))))) (q (q (q (q (w 0x11342998cdb11a2 0x12b408b815b01da 0x1c439f85f50346 0x3dea0a0c5030986) (w 0x56c28d84550e36 0x6bc18c892f126e 0x3e4038800b02be 0x27a0a0c14111b6)) (q (w 0x1d3c3d0809f8986 0x2c39f81410692 0x3cec299414191ca 0x12b408b815b01da) (w 0x115628184c300e2 0x13e41e183f7152d 0x146c39182f103a6 0x3340b0848501f2))) (q (q (w 0x236c07c815f035e 0x1154261814100e2 0x25c0ca88b511ca 0x33646c81fd11ce) (w 0x6020a0c3cb11f1 0x28f449c4161947a 0x17241608a4a8303 0x140c46f8ba91e8a)) (q (w 0x176465d82c08787 0x3b414b8af28583 0x365c18c833b089a 0x23a446f81450582) (w 0x3340fe80970786 0x5840c0414591ce 0x237c19287ad11d2 0x25c0a283490e9e)))) (q (q (q (w 0x65406681fd0e7e 0x37820a2c8e70016 0x434c4b686c5084e 0x2c4b589510a82) (w 0x3784255827082c3 0x83c576418180e2 0x1c446d81810bb6 0x3c3418986c50f3e)) (q (w 0x2394473805b11ae 0x3340ca814502c2 0x336473809703fa 0x24bc1ac8f0d15e5) (w 0x58455388d682c3 0x25c06688e90632 0x236445a814511ce 0x5161608b1a819b))) (q (q (w 0x336473831f0199 0x29da0b0ca3d11d1 0xf841a1834709d2 0x239a0c0c67f0ad6) (w 0x1c6435b41fd95c2 0xac41d583790d8a 0x39e40b582fb167a 0x17b42b58313131e)) (q (w 0x3340ca809711ca 0x2c82138c1fd11ce 0x58439f856b217e 0x6c03284828583) (w 0x1964536827f17c6 0x804101880d0fc6 0x76c05a834d14f2 0x14e400588e311c2)))))))) (q (q (q (q (q (q (w 0x7f413882c10562 0x25c47380cd032a 0x27644f28d0084ff 0x604467833b0502) (w 0x2324362839b0476 0x25bc79341818016 0x29e410082031556 0x60446380b5069a)) (q (w 0x232446281031182 0x2c04b82b104fe 0x239c066819503fa 0x239c18f88e504e2) (w 0x33610d88e0816b 0x19e42b08ee302c1 0x72c786910e8303 0x60646c81810437))) (q (q (w 0x22d40c087df11bd 0x10fc0a484888303 0x2d439f800b08b6 0x8ee4738561012e) (w 0x7f411d809702c1 0x239c0fe821b0477 0x2514057893e8437 0x2d40e581810436)) (q (w 0x7f411d809711ce 0x237c2e48298815f 0x23ea10dc8e70a22 0x25a211dc96b0796) (w 0x86c0b041418282 0x2be05781fd012e 0x23640e581810199 0x25c47380b5015e)))) (q (q (q (w 0x582057c8b503fa 0x2bc04b81fd0d0a 0x239c18f88e7016a 0x101c02e8754812f) (w 0x11d408f8388815f 0x262c6b080f5071e 0x2d6412883306e6 0x438c4c583730311)) (q (w 0x84404e865c82c3 0x1b5455d41818c3a 0x17d47c384b908b2 0x86e0d78cd71522) (w 0x1d4c4d8894b0edd 0xbcc12d826884e3 0xd641048be91efe 0x9a610890b884b7))) (q (q (w 0x5646af80170a39 0x116427b80f915da 0xa9a00bcaa70b72 0x9fe0d780ef03b6) (w 0xa0605984a10875 0x2c04b868b11b9 0x8c135429991ce 0x238433f83dd1b1a)) (q (w 0x12ac89e80ed04fe 0xac42bb86c50bea 0x161446d81cb15c2 0x8e472800b11c6) (w 0x8c1ac8bdd0395 0x239c88088e515c2 0x8e04b88dd0532 0x8c18c8af52201))))) (q (q (q (q (w 0x2d7a011c8df11ce 0xac436290a3222a 0x9fe22f861484d7 0x39ac2e4838b1c62) (w 0x15f43a081cb0f3e 0x2c8214cc02311ce 0x432160c57d0602 0x11842508021160e)) (q (w 0x171c2a48451060a 0xb4471885f90c0e 0x19fc45d83dd0582 0x139413f410d8afa) (w 0xd24319858d069e 0x446c3a0889b064a 0x3b42b991810f3e 0x236447288d70a8a))) (q (q (w 0x46646b4427f8016 0xa64590834f11c2 0xc7c45a827f0e82 0x60c3cf85730396) (w 0x25c46e88e90b0a 0x235c473800b11c6 0x9fe01188e501ce 0x17b424990a304e1)) (q (w 0x144400588e311ca 0x2f7214cc8d706b2 0x2364048810d041e 0x1d9404b88dd0532) (w 0x39c13288d706b2 0x23940ca827f0046 0x7c443c402391ce 0x22d4145847f1fba)))) (q (q (q (w 0x8c67b8381063e 0x9fc1ac81950562 0x239447180e711ae 0x239c005809711ba) (w 0x2463ac88508047 0x1f6042807d001d 0x150a042c09711b9 0x35f407a80ef1d5e)) (q (w 0x4362f985b7162a 0x175c2538b6708c1 0x237a13fc573174e 0x1e743a086791c3a) (w 0x86c470802311ce 0x2140ca827903fa 0xa9e32c82a68533 0x9e40ca829903b6))) (q (q (w 0x1bfc2c0429983fa 0x237c2b985c904fe 0x8c3ce8299033a 0x9e40fe821b11ce) (w 0x32210dc085032a 0x326543811b0242 0x261214cc23310f9 0x150c1ac814f1492)) (q (w 0xfec10d88e90192 0x2140ca827903fa 0x8c5f388d88193 0x275a10dc8e70e82) (w 0x16dc6af84590d9e 0x4342f98b151246 0x32410d410d835e 0x65408688e90437)))))) (q (q (q (q (w 0x4360fe808504f2 0x19e44a187a91c39 0x1ea488642c18022 0xb06160894512d2) (w 0x250c47887a904fd 0x9fc2bb81c884ff 0xd645ce82a7033a 0xb040ca81fd03b6)) (q (w 0x9e401187410192 0x239c086821b11d2 0x43618c81cc8193 0x39c49780df0651) (w 0x32404288e7021a 0x236a04bc5ed012e 0x21404b81af05fa 0x32446d40978192))) (q (q (w 0x9e427b89848193 0x27b206fc0850192 0x23640ce88df0f52 0x25c01188e7002e) (w 0x2bcc2d885ab01be 0x9e44c380f906b2 0x32427b858503fa 0x239c18f88b5010a)) (q (w 0x8e0218896802f 0x16dc2d78d5d10a1 0x1d4c1aa83371026 0x25e12a89ca810b) (w 0x6b4064c2b72049 0x3bc6318f9517c2 0x283c39688511dda 0x20543e18189102e)))) (q (q (q (w 0x37e51d8aab1026 0x18a44d282b70ded 0x20642618c99180e 0x24f2073c7bd1092) (w 0x5c144810d862a 0x6407383bc832b 0x73617780ef05da 0x186c3928ec10a01)) (q (w 0x320a0fec1e50ff2 0x1bdc39282b71d82 0x26941e286290c4e 0x17c5f084330082) (w 0x3bc0fe8a3b039a 0x265417682ef0032 0x130c06f875b05b2 0x3ac2db80b4839b))) (q (w 0x35740e68f6b032a 0xf9c26180df0eb6 0x1d140c040b58986 0x60647188e101d7) (w 0x1c840c086970c59 0x3eb4361902d05da 0x5ac4c3016a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,139102516093015),(5,2040039),(6,4362502177),(8,132506520821961),(9,15089796980401340850194),(11,983093),(15,15504023604),(17,802215371701798572461016539140),(18,70126220906306276448321668),(20,8412152194057900466201),(21,69823768099481484590203084),(22,8449577176790337634356),(24,64987585124560023428177973),(25,125908377215129),(29,39034340671495),(30,309519165554809381203818651673),(34,309519165554809374606010613785),(35,9335137999664482885833),(36,62129319895119),(37,558481542260047916),(38,1139516816717905992),(39,4665503919204469264037075410346025),(40,255031667983396377978766172164),(41,1107994922492248199),(42,563003284970283025),(43,1139543211977056444),(45,16980385985),(48,20771459333908819869865572055300554793),(52,119989651124396285650870303),(57,8120885333),(58,46196027622608639522112334557918339078),(61,170159794863445433416895061316957062414380),(62,110510717607976),(64,905303799182205062),(65,4888630236117096936823538732933161),(66,309519165702428367590812663852),(67,68177841938519),(68,110510650499112),(69,139104865656919),(70,118211795820640),(71,7379382251952721133609),(72,222659359653964),(73,558512880690389039),(74,123615026522593184941719582),(75,62129789444141),(76,309519165960628739777614954540),(77,77379554458557169306640404),(78,128108608659496),(79,864753257372262425),(80,4169419072054378020868),(81,39881383643390443131888712562026619016),(83,76473265985273360310304932),(84,864796144500457525),(85,76473450434700800018809047),(86,1013416027151532104),(87,807167736100484485985459273753),(88,4503205020737253030085446568378502),(89,515045321926098099812703469702),(90,25257624084767701382786369148282011673),(93,4501496501875354517541),(94,79171347292193),(95,563003284097769497),(96,70125113921494776686878760),(97,309521885637853974523158036512),(99,2619698892536864374823),(100,4549765822635736039091132578730172977739268112),(101,584377824689260301902013677588),(102,8412670100868289601561),(104,9445872500154771898583),(105,1751951388109856789),(109,35738087759892),(110,18611220419660878860834362446597111824),(111,153823748218487453118032106091161462308889),(112,6912614447),(113,1139536064412590180),(114,309510702373046261654355296300),(115,46490626478540936605957799240148133621243868596663749940541964292),(116,65289853135177458309832745),(117,130857387728936),(121,782415583890212866594286411796),(125,55531041890309),(126,76473634920157584555679894),(127,2535603291981925487562397982302249),(129,123709488275657),(130,117107988783156),(131,7583834159),(132,309519165112046997085994041390),(133,117107988668468),(134,138546787123240),(135,68726389661775),(136,72540161299792075868774441),(137,954845044417790005),(138,1071984270166769830),(140,279796514173019347066399432724),(142,29319771890897935279529992),(145,1040449725517078681),(146,508942496181952557),(147,1013431976379170969),(148,6912860233),(150,9076599816268907839551),(151,563012080190726185),(152,1040449724912705683),(153,999917878962077846),(154,4612176957519572533273),(156,508960089106145321),(157,71335183677961887726084121),(159,968387732828315801),(160,8412683688636140224542),(161,37479061875050856176795668),(162,8449622215536330580121),(163,74357129229057803783757959),(165,968371788164882567),(171,8892375605649576943782),(176,37782289562226932693958681),(178,118208641286195),(180,2535578528345141326569956111196201),(181,118207633670168),(182,8855477612803018834121),(183,72544072604082880648913042),(184,16644751572),(185,77380587633869974691758132),(186,42041541450294679814041758599604732105),(187,14905532228587726839871),(190,16980295801),(192,130848729628712),(193,16980295892),(194,4990022472863264430258459691393032),(195,37783101263996123733024793),(196,2361467000100271521822),(197,255046176606008900353307754500),(199,3726625148993387438100),(200,9076811516241478590662),(201,9335011883480209981461),(202,45943756397301183650635816),(203,10847144908894574551076),(210,292768063391260689),(211,60479314239508),(212,6510092319),(216,72845824385085578860331144),(217,14942295063412919697424),(219,65289410566464070132859025),(223,9076811512392449597590),(224,490921499461754888),(225,212947751867141371484684099604),(226,1013428127350202515),(227,62129319837743),(228,65289853135170858488602665),(229,2039848),(234,83014805782536),(235,8892393620597372223599),(244,1783494176009527342),(245,1085494519158644776),(246,35738289020960),(247,1040457422299242536),(248,562979093499682836),(249,139102583955577),(250,272377941655830038214613516332),(251,774709854475821097),(252,16912187452),(253,30528070408619120513982484),(259,802215371738732613350342164484),(260,563009331411722260),(261,5030592245946530154435173256724630),(262,328798509677707281),(263,86871619674145),(264,15503515688),(265,1648384541343924302),(266,62129319690278),(267,4612194986215491715130),(268,1253428),(270,1035923583015108649),(271,1116998270905131049),(272,62129319895062),(273,37480832969660160476160058),(274,68723839295520),(275,9445818439364976566417),(280,76473450434700800018800841),(281,68723839303727),(282,68726389481519),(283,110016861775403971802210345),(284,76472675626408758866018357),(285,8486470664931112648734),(286,9335137992516717682876),(287,8449613206687674048671),(289,105181121540408564450426930),(291,495452589698260999),(292,132506789158952),(295,255042851727963566798520131605),(299,633901772789227628772362461209),(301,20771662165435217185023097206019923988),(303,68010194893611051030667409),(304,9335178530960543686844),(305,972895730904850567),(306,8412580057467071143977),(307,8449622216635707891860),(308,72846340961457691602108456),(309,307043285697658103481388859433),(310,307043285623803574841944604692),(311,14363033721),(312,4612118413475276505148),(313,30226466282644251840389124),(314,216195324518277127),(315,76473450461726237012697113),(317,382835107062423557),(320,34563964486107510164466600366448885893),(322,68724778934340),(324,9334737114967692730421),(325,116558433525781),(326,426024),(329,4503229787093308596941964618891398),(330,3173159752745804251140),(331,105561505374261),(332,309504657079761810266274299910),(334,35737282355232),(335,11953940565911115702309),(339,31132238170519606145581081),(341,292766964148019217),(342,37783101155916330551205913),(345,802215371701812099755593318425),(350,132503634845736),(351,8523364146484884848772),(353,7382474811),(354,132503030833192),(355,68010158000121807321161881),(356,382841706414252057),(357,307039657481177570463130697748),(358,4575342035962545569839),(359,132503030603816),(361,382849953690755077),(362,563017027187785773),(366,454899300049461268),(367,1466420),(368,72846304036467989110046873),(369,37480722248666069948809260),(371,8302025743848468373649),(378,37783101327068511701778476),(379,414377898989232148),(380,11074183220),(383,56630687506439),(385,30831334971267845892341785),(387,1819489987142688800),(388,8412728730129971986462),(390,1013427027905683604),(391,508962289740341333),(392,76473450466227646342176944),(394,1581096),(397,463926289104052231),(398,5192923329040936284947638702899240),(400,1324114921134825512),(401,16711688244),(403,132506789404712),(405,1967616584337292349532083813761030),(406,9150616447001911697425),(411,68727060865116),(412,722987208043732520057752944644),(413,14429642884),(414,12953264180),(415,309519165702374333741468598316),(416,128108608430120),(421,8187813919),(429,2535603291679657116643798167175212),(431,8187682863),(433,562979093499682824),(434,68724644716614),(435,139100906020916),(436,1044962122311188520),(437,2535551286409246197309061845893124),(438,139100905906228),(439,9076811514592278274198),(440,2271788349465137299205109686861832),(441,1024047),(442,14228070487),(443,2535578529552997117917126090424328),(445,309519165776170314487252295711),(447,2535578529251208416403032958664724),(454,14905527693099577851948),(455,328791911534084101),(457,56631627472966),(458,309504354959009893997512736788),(459,26296534892061089178263570),(460,74356907868126720044556438),(466,139102583201876),(471,8892402627247341117606),(472,68723033874452),(474,247613700187344257582085865478),(475,238718269719232517),(476,309519165702423879936184533068),(477,4612122915424830742553),(479,8892371071809956675624),(484,20771459311630735788407439703673217049),(485,123709488275615),(487,8892371065211611840552),(491,70126220946839223790018693),(492,72544072604082880648913049),(493,247613700187312731283102154756),(495,4575337518617277923392),(497,11953940570858649591812),(498,8302007727800557142149),(499,7583957039),(501,802215372033894032627111985156),(502,72846340961486832418758792),(503,1013428127551135879),(504,586853704731496090487578239174),(506,31133566480214698580189191),(508,569519521387264314457717989417),(510,14942277077601376845828),(512,569520428339951001953434279977),(517,8302039252440206442526),(518,123314123327849423301574660),(519,18777373904276899189622926607334391817),(521,7379382258549992243241),(522,71335072956957909446852756),(523,309519164152703698768664666117),(524,2271810629665761341916591599796233),(525,9335083923479846879284),(527,9335137992517187469517),(528,5608368711288796930101),(529,65289853135170858824146985),(532,414377898519330841),(534,1724205386173613933998291294404612),(539,567044245771607813137906212885),(540,72846488535441621319852238),(541,62870046267194771252543621),(542,563000535318700052),(543,609136020532996767301737037958),(544,563017029201076269),(545,9297717512285738139678),(546,67077793251375),(547,69823436044575708728590376),(551,37783101092859337825787910),(556,224306412503116),(558,508963385963290661),(563,4575211414528975315022),(568,562985691106353184),(569,4612194980714175127593),(570,68723436593172),(571,20771479616322655425964912011175411718),(572,127008962560040),(573,4612235519709502054408),(574,18135842856281024625795076),(576,1139533865389334624),(581,8389271631),(582,56628003282952),(583,4612149938672131063852),(584,968384434159108228),(585,62128246087753),(586,42540285934638239735802494555430191254),(587,139100905914420),(588,1139534415010627648),(589,633901773564567414838307233817),(590,495452588557541383),(591,255041945107399344019871178777),(596,20771134768315858466097421907279626286),(600,1139528917520556191),(606,54172004111704972054859685248264044569),(608,722987209740900535980469157892),(612,62127776178221),(613,6815169433920379027678899676250128),(614,463910897015136263),(616,1044958823038181577),(617,53882311630898),(618,31133455804241210492731396),(620,180758892735796312849699250196),(622,563003285439995957),(623,309512818251381413798393987076),(624,7969916788280344584325),(626,123709689569425),(631,20605326119328444036092139734431039492),(632,4169401056554209501209),(633,4169319985165457760281),(642,309518863434048459936100737077),(643,22065294523413735961526297),(644,279796514172965303870468276230),(646,954873078675316776),(647,65968862002038371337840084454058541060),(650,22542538678277),(656,327704),(658,46733204037657),(659,18777313064476030849375307363426484249),(662,5838675987),(666,495431696695697428),(667,4575287961427445661740),(669,116558232870965),(675,76472675504756587238269001),(677,1013430327111753876),(678,968378385436033183),(679,1139537163924217958),(681,1013428127551529110),(684,5192923330551761369437314934292533),(703,1139537709519003701),(704,711647910324084761),(706,8322211925),(709,4624924244112600568732189771989045),(719,83572884037685),(745,98531623726679228825583688),(751,563012082606972981),(753,56630687965263),(754,46733271146501),(766,238718270792998917),(767,633901773380059439514267467926),(768,70126220946838673564442760),(769,309519165997400627436425879556),(781,213861857525859),(803,3726571094802340061209),(812,29139474259987),(822,40878426359450087458611458900663386260),(832,609134207144267341509550129302),(847,1837521980522930254),(874,1842001386330562566),(885,1040457421426327604),(888,16979533911),(897,60480052248614),(918,7583948862),(933,121501739540500),(957,968389382498730143),(959,963886881375723584),(960,1085497268072390820),(988,213856219611140),(990,216055242866692),(993,213858904293420),(994,222652312633348),(995,3318039),(996,224851335888900),(998,21762140573662811898560516),(999,3318025),(1001,727946524651288886296765857798),(1002,67076719501344),(1003,30527590793274302167826436),(1005,3252501),(1011,67077792981023),(1014,1463717709329129476),(1021,3252517),(1023,3350821),(1026,3252519),(1028,3350823),(1029,1787960941393371154),(1030,216057927548972),(1033,222105241501740),(1034,224854020571180),(1040,3350833),(1047,3350845),(1050,4612091385279905505310),(1054,990910129817329812),(1055,3252549),(1056,1783487578738401321),(1057,3318085),(1059,3187015),(1061,3252551),(1062,3318087),(1064,222657145061452),(1065,218259904036963),(1066,217709342736460),(1067,224307217989731),(1068,222108194734179),(1070,56629546967087),(1071,562979093835259945),(1072,3318097),(1073,972894631259168916),(1077,3800421132488487018521),(1078,3318109),(1080,486444288650321940),(1082,9335065928324669931654),(1083,138542827675701),(1084,18135842856281024290144260),(1086,18135842856281025699545094),(1088,15053106167432971141196),(1094,118207835963539),(1097,1044962122311188646),(1098,4132530087506586288132),(1099,97926681115942210632744964),(1104,574473095154568256077478568134),(1117,1031448024424554697),(1126,7933005262641651941521),(1142,37480722248663321169739820),(1164,562985691710398512),(1169,238713322386694149),(1172,1139543212379906212),(1214,50583239565331),(1216,562985690569449504),(1220,84122438606985),(1221,1024062),(1224,679998),(1225,110511187443849),(1226,382838957635182617),(1227,56630687899670),(1230,2515258979331090100191407926362156),(1231,67077793439806),(1232,68726255534125),(1235,1035942826683719814),(1236,5838888982),(1237,544758604907044910778602954773),(1238,279807697290302658488111005712),(1240,8389361724),(1242,47833453682713),(1245,139103053717710),(1249,33854018585810625662386222),(1250,68726725288027),(1251,3763397025106856566790),(1254,68727664648261),(1259,1024110),(1265,8389509182),(1271,901171),(1273,3320765255823988736044),(1275,1002760449472315026431040233493),(1277,391835709717291015),(1278,7584145470),(1279,175654130839355399),(1280,1253416),(1281,15089571773478917521414),(1283,968380034703474847),(1284,77380144830940816776470673),(1286,1013428126947205273),(1287,745534),(1289,507955),(1292,46733808001044),(1295,8043753310768959438996),(1296,1824004580007124998),(1298,67623522172948),(1303,3136275284443231625238),(1304,117108257235078),(1305,64987179116064012466552977),(1306,562985691106394148),(1308,8389492796),(1309,508960089106014233),(1312,9335025395928628052164),(1315,54431664300057),(1319,35737349390367),(1326,508963389319077961),(1328,1040455223410811033),(1330,30226466255621554296102916),(1331,549493036447866899),(1333,9335097462319832735908),(1334,463926291520200745),(1335,68726255427661),(1337,68727664812109),(1338,563012081197359145),(1340,454892702644117542),(1341,8389492828),(1346,37783433377460240830177313),(1347,328785314934104086),(1349,126457260597391),(1350,562985691106377760),(1353,121502544683033),(1355,4169401049959085973529),(1356,360328107062009881),(1359,563017031214440493),(1360,62128917127200),(1361,131945757810729),(1364,563003285440045109),(1365,217707194990636),(1366,2089338270595290063989420543066116),(1367,218254266122244),(1369,25389360857959355314749446),(1371,8389533775),(1373,328785314934104084),(1374,454910296508121096),(1376,328801260268757017),(1377,29140346839060),(1378,2039860),(1383,1769943792292634630),(1384,1648379043114606670),(1385,33854018585804027250196524),(1386,1026937271394009175),(1393,382835108740366361),(1396,508960089106292761),(1397,436884902009708561),(1400,532539),(1402,105559626096665),(1405,436884902009765913),(1408,1787951593732325385),(1412,4501510013223724130348),(1413,7584145478),(1414,3726571094801937383449),(1416,238708374114467845),(1417,1126035161941188755),(1421,122060220833945),(1422,563017031214342189),(1423,113260906021007),(1425,887265758219247657),(1426,67625669918740),(1428,68010194893611054185111712),(1429,130299712094256),(1430,972895731307806868),(1432,35738154696735),(1433,328789163828887577),(1435,495452589698629654),(1436,508946894765105169),(1438,8188207207),(1440,68725651234869),(1442,9076811514592278274246),(1444,118761685827731),(1447,2662705),(1448,900799093062967305),(1449,60480052568102),(1451,4095641104608263618604),(1452,56630687899686),(1455,62129655570480),(1458,9076784491345179041942),(1460,4612194960923569856553),(1462,563012082606833700),(1470,9445872513900143747260),(1476,8892371100950437871782),(1478,463918595878494230),(1479,495452589698654246),(1483,56631627399206),(1484,1076479072627450006),(1486,8389140511),(1494,139101174472878),(1495,59927746158624),(1501,463918595274170393),(1502,250093509938992619872183500836),(1504,14647106647829904506884),(1511,454896551270432809),(1513,4612194980714644938793),(1514,77380513806358535904559166),(1515,1472739207469973580),(1518,508942496047636512),(1520,508960089106317320),(1521,508942494772486169),(1524,382843355748802580),(1525,31131979875570177766735876),(1528,1837530776884428881),(1529,499953440211329074),(1530,1026880092225478676),(1531,901211),(1532,1837530777756901457),(1535,118210855485512),(1537,4575067281746565644332),(1538,454889953395154949),(1539,3172975101312455720964),(1540,77379554490082913703403580),(1541,37480722248671019093557292),(1542,50583642480660),(1547,53332421550112),(1548,1040450275608535175),(1551,508967238280945737),(1552,4501460462632102674469),(1553,14647097623035846582297),(1556,14831853600),(1557,2056254),(1558,13221855373),(1560,4575211414528975290444),(1561,4169419068205819101221),(1562,77380144848943668265959486),(1565,3726625152843020312601),(1567,436884902144081945),(1570,483359),(1573,68727060865084),(1575,1040449725718405270),(1580,33853243727977340482420752),(1581,999917328870719647),(1583,463926292661289037),(1585,1787969185918369801),(1588,1071983720276877513),(1590,33852284393686771224117264),(1593,633901773564598933445542281278),(1594,1040453574143418569),(1595,56631627014151),(1596,981902929958609095),(1600,53331682910233),(1602,37936372719621),(1603,990910129817288852),(1604,56631425687559),(1606,382828510462550021),(1607,59380540940324),(1610,59380540940356),(1611,55531578957860),(1612,98531217821736868141146180),(1613,96114104160348151795269662),(1620,210467337800197694562903515161),(1622,1819489987478298665),(1625,972895731106521223),(1627,563005484866117705),(1628,12819202207),(1630,56631627382820),(1634,76473450434700800018342033),(1636,72846304000439192561197192),(1640,9445872508951535780027),(1643,53331616145440),(1644,436895898267099168),(1649,70126220933327874010955926),(1651,486444291670548557),(1657,7382507551),(1658,1040449725718405317),(1659,68727060881470),(1666,1067478469435760772),(1670,56631426162767),(1671,463924644199129120),(1672,114912320364612),(1674,563017030878896181),(1675,33853944789819433645621292),(1676,53331213099025),(1677,1787946096174227460),(1679,8389533799),(1680,66800826099900788803485832),(1689,4990042282926429514369593045598345),(1705,10671546500),(1706,9076770979996407218326),(1710,8188207183),(1721,77380144799411771564171424),(1725,8449631216137508806790),(1727,77380144799411771899830473),(1738,9076770979996205965462),(1748,9076798002144061571207),(1752,131957436178606),(1761,53332488216601),(1765,35738154688537),(1773,8781695141207319584934),(1776,508967236401635369),(1788,131407076245681),(1793,9335137994716412084412),(1794,968378385436033174),(1795,1008928926910234782),(1796,11953981098307493601284),(1797,1139548160517439581),(1809,10847149439983603220486),(1814,901253294632539205489865859109),(1815,119859586490514),(1816,123709689569481),(1821,1013431976379072665),(1824,563000534513369133),(1835,1031442526463664276),(1842,391851652703002645),(1852,53332488495129),(1855,14026547232),(1857,463893304023654407),(1860,1139534415213011092),(1868,4501469474229873811500),(1869,463918595274121235),(1873,109955995140148),(1881,508962288800735305),(1884,88255274414892394825711620),(1890,7583981647),(1891,1139534415213011140),(1893,67103352950413652806238343),(1894,8523409190731656716435),(1895,1040455223679312073),(1897,60478978252825),(1898,47834258989081),(1917,2140029502325107515398),(1920,122060287959187),(1923,454892702778335252),(1926,116551789518869),(1927,14161494171),(1928,3542193746401240399948),(1930,47834259382345),(1934,454899300049502253),(1937,990909029500002437),(1939,3726656680787848798228),(1941,454892702644117512),(1946,37783101318059662709833774),(1952,35737349382169),(1954,1139534415213011077),(1955,55531914371117),(1957,56630687899710),(1960,436884902143983641),(1961,161082346160172),(1963,328789163828871193),(1965,1035941177416278183),(1968,162179173105668),(1971,508963389520404553),(1972,60480052453449),(1973,62128917282889),(1974,382843355748802585),(1977,454910297112125460),(1980,68723436593188),(1981,8188125263),(1982,802210535703367721661031981077),(1984,68010194889106355112902815),(1987,56630956449865),(1990,454899299512557576),(1992,454917444138770437),(1994,436891499951816712),(1995,7382507579),(1999,283753167957860360),(2001,68726724976693),(2004,119687825511375798970826793),(2006,62129789599789),(2009,222105711403052),(2011,508946893221715985),(2014,499771),(2017,67627347927078),(2018,7584145446),(2020,4575080794195117850668),(2024,436884902143926289),(2030,391835709247488007),(2031,319781964573900807),(2032,563017030409134125),(2034,1139540462862303342),(2036,292763115857453076),(2038,123616465476733266517180420),(2039,9335137994714801275044),(2045,1783461190794838047),(2046,8389255239),(2047,68725315878991),(2050,1567320846489067599),(2051,283753167957860388),(2056,125351036977176),(2058,9335137994716411928752),(2065,1157564208629153856),(2067,1581080),(2072,1085497268072390852),(2076,1581108),(2078,8388993063),(2081,67077793480751),(2084,1819489987679658030),(2088,79169199546393),(2091,1040429382202810518),(2093,10847149441632870662150),(2096,8993669139),(2097,123705863905296),(2101,67077793103919),(2105,1819522976518250549),(2109,62129655119919),(2112,139103322218702),(2113,62129655259183),(2116,6107619350),(2120,37782363340203724858834988),(2129,7584145499),(2131,722987208486467894123423760388),(2133,30225285519868054475153412),(2140,72846340961457692071944342),(2141,4575080794195117850661),(2149,14905230449475850674213),(2152,436871705521192977),(2156,292756517445337105),(2158,53332153065504),(2161,50033617788953),(2189,328798508603834385),(2211,88859811116179601865359365),(2213,30527775292244086690578438),(2227,1957939),(2228,67103020796430335752716433),(2239,292763115857379348),(2247,752156666665238569),(2249,851278742642139177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695527 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76033801d17c1 0x206c0d680c91931 0x1ffc3fd8aa1108e 0x1b3426181e50ff2) (w 0x326178801d0d96 0x56c5f080d71841 0xadc6198c98839b 0x214442a881f1096)) (q (w 0x7340a980d91d66 0x130c0738aa1035a 0x7436586cd1476 0xec219401d85e2) (w 0x7406440d980be 0xcc41998335141e 0x13240ca8fc90eb6 0x1b3426180d9016a))) (q (q (w 0x3260c4898a803b 0x28ec366801d06aa 0x7626180b50992 0x130c26483e71f91) (w 0x11140c440e78586 0xb0c073875313c6 0x132451d801d01cf 0x12a00ec4c3016a)) (q (w 0x1b3405a84c30992 0x283c23d89f282a7 0xd540f4818918c6 0x1b3436581530ea6) (w 0x130c05a84c91476 0x1324073801d01de 0x23942618a3b016a 0x2d657488e4803b)))) (q (q (q (w 0x17c219401d803a 0x1d6c59e40e787fe 0x1b147d681c701be 0x62467b40df8986) (w 0x3eb406f82c31f92 0x130c3628a3b038e 0x7600e80b511ca 0x2aac6318d1b02b9)) (q (w 0xd4415180f501de 0x2cc45278119024a 0x7446f40df8706 0x82c62d401d916a) (w 0x28c5d641258292 0x2540a140a38766 0x30c42048a0f109e 0x104c05185470d96))) (q (q (w 0x26ac64380d90b3e 0x4e41e08a970a22 0x32044688289033a 0x2a840d6889b0986) (w 0x3dac23585ab084a 0x25600b807117c2 0x28e00b803111b5 0x234409285e1012a)) (q (w 0x320454b83f30e92 0x237400b84250986 0x7447480170512 0x3fc20b8272812b) (w 0x3dac4c585af0312 0x29d409c8c8117c2 0x1d4c038847b0986 0x2540888a971ffa))))) (q (q (q (q (w 0x25647288d7003a 0x2540d78aa30a0d 0x1d646184095803a 0x130c59e8f6b0a4e) (w 0x68c0d78a9707ee 0x1b1460f846d1542 0x25468f807117c2 0x3ea200ec8e5003a)) (q (w 0x1b2c3ac85fd1a36 0x1e6c3cc8a13188a 0x7446f409582fe 0x1f14011822a803b) (w 0x1dc440982eb1086 0x3e7c83540239682 0xd6408440ff8542 0x20343f981b509e6))) (q (q (w 0x3e45178475012a 0x1d4c07f847b163a 0x7445a410980e2 0x3264009884e803b) (w 0x4462a7897e8027 0xcea092c1f311d1 0x11840ac80ed07ca 0x6446aa85d9022e)) (q (w 0x23a209cc55d168a 0x64607681539d12 0x41820cac0df0885 0x19c11d8c07083a) (w 0x57c0ac811900be 0x17b47448f4501da 0x17b43a38139032a 0x4e618a88d70a22)))) (q (q (q (w 0x65646b805b11d1 0x10bc1f9833b1aa9 0x110c7638f450782 0x157428885ed0e8e) (w 0x83a0e6c1a1003a 0x12ac22185c91f02 0x17b40ca81a1039a 0x4e40ce801d0a22)) (q (w 0x12ec2164139803a 0xc5446b41cd895e 0x186c436824283fb 0x11ac0f287f90ffa) (w 0x13ec4be851d1ee6 0x36460382db0cb2 0x732105c0f905a6 0x45fc105805f00ce))) (q (q (w 0x3e40ac815f0232 0x742f681fd11b6 0x65400e41198272 0x14741cf8990832b) (w 0x4ea0e6c0f91eda 0x187404e86ed0d22 0xf1c0c088e10d86 0x14d204ec1cd11c6)) (q (w 0x60607c81810d86 0x2740c083c704d9 0x4640ca88db01f2 0x235a04ec8dd0272) (w 0x4e600e811980b6 0x35520c0c05b1261 0x56c560811707e6 0x3a2476380ed0782)))))) (q (q (q (q (q (w 0x271a0cac0710aba 0x28bc164803f020e 0x3d5c0e98b3311b6 0x1d0c0ca403f8562) (w 0x238c01f88dd032b 0x23a400e809d0272 0x2762ed88d0807f 0xab409cc3cb11a1)) (q (w 0x275a0e6c31511ae 0x1d4c68a8a8d0dd2 0x7360e688dc8417 0x86e01f820b03f9) (w 0x3647fe909109bd 0x131c59c82d3088a 0x3e423a8753163a 0x163c2728c0881b3))) (q (q (w 0x394138840b114e 0x1ec4119837d156e 0x6840d5898b150a 0x2c740fe839b06b2) (w 0x1d942f687490ea6 0x5c00e803f039a 0x14c20e6c21b033a 0xac471421b8a06)) (q (w 0x140c2a5821b0b8e 0x3b4786802b8aba 0x16ac298421b9576 0x56c07680ef0046) (w 0x140c2888071071e 0x90c04a81388487 0x1c43a980ff163a 0x742ae80e90436)))) (q (q (q (w 0x422121c03f039a 0x742f688db01b2 0x8ac17484d281b3 0x21b444b80430b76) (w 0x204c41f8853155e 0x8c07780711556 0x3bc038847b163a 0x86c12180d88087)) (q (w 0x23740e6803f003a 0xb6c5a9850e807f 0x1fec4028c63040a 0x19c1618aab1f92) (w 0x57c0ac81c300be 0x3a2422140d98d8a 0x17b406c810981da 0x4240e141cd8a22))) (q (q (w 0x1b142f681cd012e 0x24c4fe41098a22 0x70c04b80d8839b 0x73408488db01f2) (w 0x36636280170bda 0x57c02f806710f1 0x1b1429b81910213 0x117417941c381be)) (q (w 0x25c0c882059586 0x93c0af421b8d8a 0x1c643ac864b0856 0x1b140e387e70976) (w 0x14dc07c81088487 0x37c36281c311b6 0x3c3410240df8486 0x37c0e1c0970436))))) (q (q (q (q (w 0x7446e86c501b2 0x12644ad40d9807e 0x265485582f281bf 0xb640c487968437) (w 0x1b1429b82ef0e3a 0x192c063864c8487 0xbbc1cf899e818f 0x3e5c06387210e32)) (q (w 0x17b40e686c50486 0x3a2446d4243802e 0x3b407c8443049f 0x1b140e185ed0486) (w 0x36401f801d11ba 0x1c8416c80c68387 0xe32121c53705de 0x1c743ac82ef10a2))) (q (q (w 0x71c3f384af0976 0x9b63628243048a 0x8120c0c18112cd 0x1b141368205812e) (w 0x3e40a980de84db 0x6840c0826d01da 0xfc00e80d90386 0x127206cc03f1a3e)) (q (w 0x54c0c041c387fe 0x3e407788db0a12 0x21f20a9cabb01da 0x1b14102426d8a6e) (w 0x1b140e1826c840b 0x5c10285ed039a 0x2d7c25d8e2c84f3 0x196413c82b11bc2)))) (q (q (q (w 0x20543e388850256 0x81443e82c31026 0x1b140e1807102b6 0x9e600b85ed039a) (w 0x9fe0c08e8901bd 0xac47cb90cb1ead 0x3bc22187c504fe 0x9e407680f901ea)) (q (w 0x1b140e185ed039a 0x64406f41cd802e 0x2540c08a2f02b6 0x70c0a981cd0342) (w 0xfc00e80710d8a 0xfe01f8d1f01b2 0x2aba04ac0170842 0x3bea06cc805228e))) (q (q (w 0x1e5c161818904d6 0x1c8438c82ef059a 0x29741028b8f048e 0x1b145dd8f670926) (w 0xfc00e85ed012a 0x1b9c21a4153802e 0xa7c2dd8bf718c6 0x8cc421886d1556)) (q (w 0x5c1ac807320e6 0xb6c34c86930d36 0x82421e82ef05e6 0x11d42f681fd06b2) (w 0x6d47db8b328323 0x6d63fa8aab1082 0x6d4599827d1231 0x47c06c8aab1082))))))) (q (q (q (q (q (q (w 0x7c47ee815b0236 0x17b40c880711576 0x21740c4411b88ea 0x64623a8cf70762) (w 0x29720dac11b07f6 0x6d41ac82ef0e42 0x740a9811b1776 0x544206411b807e)) (q (w 0x3d9c1238b370daa 0x1cc04a83fb0d8a 0x46c07a8017007e 0x21545e08430812b) (w 0x484227415384e6 0x1d4c58e908902c2 0x1cc23d8152836b 0x1a648214153802e))) (q (q (w 0x318c22788551556 0x70e3a98b1d00be 0x70c23d83b902a5 0x124c3a98073036a) (w 0x216426941b5802e 0x54c02189f705b2 0x3bc07a80730046 0x11ec07f8b1d0926)) (q (w 0x10e00b875300e2 0x6d4021836b0141 0x26c2021c0ef01ea 0x41cc1058a8513ee) (w 0x17b43a9804306b2 0xfc08d8095003a 0xd942078152803b 0x1d4c2498f671f0e)))) (q (q (q (w 0x10e00b83fb00e6 0x72050c7ed112d 0x3d407780950086 0x28200ec03f0236) (w 0x74472403f82a2 0x3e47448956803b 0x5fc4c5404381da 0x11bc4fb8882812b)) (q (w 0x2aaa050cfa3046e 0x8c05080c900d2 0x1d4c07780f500e2 0xdac44a402386e6) (w 0x3d403883630046 0x2540ad402381de 0x38426c409582be 0x46e07c825a81ff))) (q (q (w 0x2d5c4f9885d13c5 0x43c7c383650762 0x123a0a8c47507f6 0x3c443918b411c82) (w 0x54422c80f51fda 0xfec0878f8706ca 0x7445a41539d36 0x3d1419d80fc803b)) (q (w 0x30344f940fd8e8e 0x11d44eb86cb05ea 0x6ce0d9907282ff 0x24ca034c0691ff5) (w 0x6b40af41b59a32 0x9a444e406d80da 0x7441df83cf058a 0x19c08b8c070cb2))))) (q (q (q (q (w 0x57c0ac805900be 0x10c20e1c32700da 0x21520e6c15d052a 0x734631888b15a2) (w 0xf0466b80130972 0x70c07a80ef0326 0x7f446f86e5035e 0xc9c10881570a06)) (q (w 0x1e5435781d68027 0x119c2c7875908c2 0x370c45184ab059e 0x6d40d18c8119ae) (w 0x8440ab85111266 0x237a0c9c315064e 0x238c00981930352 0x237a009c01d11d2))) (q (q (w 0x237421280130a1a 0x162c05485588027 0x3f411e85c91e8a 0x157400e84250f46) (w 0x84447483cb0a06 0x2a647183150e8e 0x1e8c46d825711c1 0x420421287a3063a)) (q (w 0x74193821102ae 0x4c47180a911d2 0x4e00b842111ba 0x2b040ff83f31711) (w 0x40c40e883c10456 0x2a603886a91252 0x226c5039193044d 0x6b457a87a511a2)))) (q (q (q (w 0x2c340ff83030346 0x237c00e80a911c2 0x55e46e88e30026 0x23740ca80a90199) (w 0x4c00e88e302ae 0xe3c44a401391d2 0x5c2108012819b 0x122c14189c28027)) (q (w 0x29cc4eb898b0b5e 0x55e3a98dc31902 0x64e1ae86a11471 0x7f20cac88b0425) (w 0x18a468841b5817e 0x28d41b48d170e2e 0xb5c39b8251058a 0x11bc0a4854d04d2))) (q (q (w 0x26c41bc88f70d22 0xe0c1c0837d1a2a 0x1ecc49983591316 0x25741938211062a) (w 0x1b943a481b512d6 0x4c3a98765003a 0x3de406441c3802e 0xd8c0ed864703af)) (q (w 0x40f411641f180e2 0x5a2105c75306be 0x2fc0648b4109ba 0x1c4105836302ae) (w 0x744348878082af 0x3244b48f791f46 0x1c4105836303e2 0x89e372815712d6)))))) (q (q (q (q (q (w 0x1b940e1815711bd 0x7520e1c013003a 0xb5c16d8e0518c6 0x7561d882ef1556) (w 0xdf40ea80ed0a61 0x1574108898b06f2 0x8cc2f6823b0a06 0xd644d885ab1b96)) (q (w 0x46e3a9811a83ab 0x1b9408d81d511b5 0x452c01d843083ab 0x345c16d862918c6) (w 0xec417782f31556 0x1d4c68a846f0466 0x9a211dc3591362 0xc9c0f581ef1aa6))) (q (q (w 0x16ec22b8b0883d7 0x257c7f0881510de 0x23d44c5837d03d6 0x46c0ea894f12c2) (w 0x26c41198dcb08de 0x1b940fe83591a2a 0x17b40098753003a 0x34c39241d58386)) (q (w 0x2d0411b887b0c36 0x7c406482d908ea 0x1c410583630ea6 0x3b4015828a81a7) (w 0x1b9446e80d3012a 0x1c40e18013003a 0xe84181402b83aa 0x11bc1be8d171e56)))) (q (q (q (w 0xd6468a898b1362 0x1c41b1820b0056 0x1d4c00e86e503aa 0x47c066402b8026) (w 0x34e23a80c8819b 0x33411341c38762 0x8c0e141d58dca 0x1c41058073019a)) (q (w 0x7f40ea85ed002e 0x74372802b0026 0x75623a823a8047 0x42e44b481ef1aa5) (w 0xc9c10882511fc2 0x25ac47b89511f66 0x11bc4c580bf13ee 0x1d4c68a83591362))) (q (q (w 0x46c06681d503d7 0x3c5413840cd8dca 0xb540a787232112 0x8ec4fb8fb308e2) (w 0x26c4237898b06fa 0x7be3a98d1506b2 0x1b9408d80cd0bda 0x55c03981ee819b)) (q (w 0x1b940158023019a 0x4e0098017003a 0x8e2ae85c90155 0xae368838713c5) (w 0x18645a98bf31ea1 0x1fec40c90a70572 0x2ae555880d1df6 0x33607083811ea1))))) (q (q (q (q (w 0xd4416d80d70155 0x446c0d48109180e 0x19c02f917f02b2 0x19e06681af02be) (w 0x463b84c11911 0x1fec631815b0256 0x237c11e88da8157 0xd3c82d818b0886)) (q (w 0x1416d847d214e 0x1fec40280ab0006 0x744098aab0f8e 0x1e6a002c1fd0026) (w 0x42636880ab8126 0x4c00e86e500ce 0x19c002801703fa 0x7f406d801d0dca))) (q (q (w 0x3d02002c8dd0026 0x331207fc1a101fe 0x414410788e90bb6 0x4e446d851b0b56) (w 0x1c8c0fe801d11be 0xd5c8bf88dd05de 0x7f403380ff000a 0x1600e86e50026)) (q (w 0x734556884307a9 0x10641be8fb31f2a 0x3d407c8afb187e 0x6a406681af01de) (w 0xffc18d889680cf 0x2aac42187c518c6 0x19c1a8904901ff 0x6bc07780f501f2)))) (q (q (q (w 0x10ac2fa4067819a 0x17c56788031c46 0x17c26a815c80bf 0x2bec12982ed0e42) (w 0x3d40d4806706ae 0x225a02fc1af01de 0x210c3e2806787fe 0x3ecc20c8aad0237)) (q (w 0xea41d6809306fa 0x2064578880c82af 0x133a0c5c3a70572 0x10c444b83c50726) (w 0x21843e283ff01ce 0x3840c540e79086 0x5540738fb3074e 0x3e400b81570356))) (q (q (w 0x204a0c5c0ef01ea 0x24c1d540ff81fe 0x7be00b80ff01c2 0x39c82486d10f35) (w 0x7bc0d58155073e 0x3d407c818b06a2 0x7ba073c05f01de 0x4e446d418b86a2)) (q (w 0x372c46e88df03df 0x17c07c80e706ae 0x1b9400981fd000a 0x4e41454005803a) (w 0x2fc46e88df00bf 0x140ea83591b96 0x1600e86e503fa 0x3d2c391827d0285)))))))) (q (q (q (q (q (q (q (w 0xfec0a8853d16b2 0x265c367832a81cf 0x3e1c74d82ff1ed2 0x54c1ef80168273) (w 0x5c03980e70272 0x5c0a8808681cf 0x5c0c58156810f 0x1c8c01f8b8c82a3)) (q (w 0xeb412982ed191e 0x3a6c0a88357175e 0x1cc09c815301ea 0x265a01fc01707f6) (w 0x39c043803f029e 0x4c00e80050dca 0xfe5618fc8800b 0x31b43908fbd05dd))) (q (q (w 0x21f2043c4cd1912 0x21e04380e78096 0x4e60e98ac31ead 0x68c0d780d3010d) (w 0x4e40ad8abb00da 0x39a036c071091a 0x1c4246813907fe 0x2ccc3248534810f)) (q (w 0xffc43e80870746 0x1c424681391576 0xbbc3908c88810f 0x123402580d390fa) (w 0x12e038815b0272 0x225c267900512f9 0x21b42668c85155e 0xe8c555884310c2)))) (q (q (q (w 0x12c88d80db2092 0x21c54c8ac108ca 0x34c03681fb1576 0x1c40ad8139091a) (w 0xd5404a80c88097 0x1234069804b06b2 0x12e09c807102b6 0x12a036c5db07f1)) (q (w 0x14009801d0dca 0xacc5a782ba8097 0x73426284cd0636 0xb6462285f5180e) (w 0x123454380ff1f2a 0x2fac1b8408780e2 0x39e324879481a7 0x2b3c40c82bb045a))) (q (q (w 0x1234069875b07fe 0x3fe03880f501de 0x1ee441082bb0999 0x2f3c44b883b108a) (w 0x34c16c80ff1f7a 0x3d407c8087035a 0x21e038848d01de 0x2fac4098b0d0235)) (q (w 0x3bc07a80f900e2 0x110c13f88de81a7 0x21c07c80ed188a 0x1c424680d30dca) (w 0x1ee44218066810f 0x2f3c11b887b1106 0xb6404383551682 0x3d407c86e501a6))))) (q (q (q (q (w 0x19e038848d01de 0x211438e80e7112d 0x323c12a86d505da 0x7047ab8e830456) (w 0x3d407c806703a6 0xa947ab406780e2 0x19c57880d303a6 0x740258071091a)) (q (w 0x127a00ec0050026 0x2a642f1886b08ca 0x4c002801d07f6 0x110429e4005916a) (w 0x40f453c40138ea6 0x2d0200ec75306be 0x11bc03d404b82d2 0x28e44d8823306fa))) (q (q (w 0x12c40940679316 0x12e00b807306e6 0x1414037848d13e5 0x123a037c36501ba) (w 0x12c03781db1ef2 0x3e1c087836510a2 0x4c1fd801700e6 0x31a4456401387f6)) (q (w 0x12e45288a9115e 0x1be47684cb0ded 0x27cc68d87591935 0x2dc25b8b1102ba) (w 0x1bb437782b70172 0x20c440c8aab11da 0xdc0af407b901a 0x21e05d82f0806f)))) (q (q (q (w 0x376a01bc03702b1 0x6044ae40b78682 0x2ee06f89508173 0x1c74416836105dd) (w 0x1cb48358a0f10a2 0x339c37640d3848a 0xdc03a40dd8d2a 0x2fc203ac15902be)) (q (w 0x2fe437640e78eb2 0x3fe7cb881511da 0x84446e80b711b1 0x46e36180b791c6) (w 0x20543ca80e70be9 0x39e0d7811b1f2e 0xd047678e310c01 0x3ac4af894512d2))) (q (q (w 0x3ac04489448273 0x242025c1390096 0x429c34a8087096e 0xb6c06b86ef0dea) (w 0x1d409582b500c6 0x57c0ac87c70f9e 0x545124087806e 0x21c1c18d1b0f2e)) (q (w 0x563fd815902be 0x236c46e8c7511b1 0x46c29a8014810f 0x5606d88131556) (w 0xd3c1ce8b2b1fc9 0x21d44a040918f36 0x1a443c487b71d12 0x79406e83d10c56)))))) (q (q (q (q (q (w 0x1d4438c809105da 0x128c3ca89bb13de 0x1d24221808711b6 0x1b0c00b839b0dca) (w 0xd43fd86c319e6 0x204c55588450f8a 0x2dc3618f97102a 0x3b407c80f501de)) (q (w 0x41c07388e3002a 0x235a00ac00503fa 0x43401ac017009a 0x36c2043c015000a) (w 0x454671873720ae 0x104410888930292 0x25ec4b188fd0682 0x16ac41e40919292))) (q (q (w 0x45c0ac85f301da 0x39fc22540b7989e 0x301c06b851d0782 0x56401b805904f6) (w 0x2dc46d80f902be 0x237446c8411064e 0x6bc0d4809111c6 0x57c76685808123)) (q (w 0x180402c808900fa 0x15940218ecf1c62 0x260c4b1896d0682 0x176c6b940439292) (w 0x1b0c096879a8113 0xebc39b82c50182 0x8441b4814904d2 0x3062088743064e)))) (q (q (q (w 0x15941f68b4900f9 0x104419380c111ee 0xa6c18888de80fb 0x23a4193807d1e82) (w 0x238c46e804311b2 0x21c00a80050122 0x10e026892e802b 0x254a03ec71d0285)) (q (w 0x2d240b7408788f2 0x5c21080148123 0x30600288d8802b 0x157c0ad8059088d) (w 0x2cb206ecc4f022e 0x157c06e80ed19ea 0x39e65c854c81bb 0x12a075c11911bd))) (q (q (w 0xb7417781af22ce 0xaac29c88e322fe 0xb5c073404b86ae 0x21c10888f31e3a) (w 0xd5c6e5804b01f2 0x104412880dd03fa 0x1400a88e30182 0x4442bf88dc802b)) (q (w 0x23a400b80150097 0xc6018893e802b 0x2342043c5e122d1 0x237c05b81a30962) (w 0x35744ce40dd8206 0x3be179871d05b2 0x23840ed8f071e4e 0xe440dd808702da))))) (q (q (q (q (w 0x226c27888d10292 0xa2c86886e511b6 0x235c00b8005009a 0x2da043c0dd01d6) (w 0x2de08188df035e 0x3ae0d0829d1951 0x304043839b043d 0x5c00a874911c6)) (q (w 0x9d40328f60810f 0x904154822f032e 0x13449a410783a6 0xbcc12e8871021b) (w 0x239402180f904ee 0x5c32c80dd020e 0x2dc78640dd83a6 0x238c06080dd1fd2))) (q (q (w 0x23a40438015000a 0x10a200ac0170096 0x12e07c82f101de 0xe5a00ac01511d1) (w 0x2342043c1af0a5a 0x236425882391526 0x13447740b7800a 0x1b1410282428183)) (q (w 0x217401d840481bb 0x12fc25980d317ae 0xa2c10280dd038e 0x382a069c015000a) (w 0x3e417780cb069e 0x1792065c13b0e5e 0x16b4532878f069e 0x147428d846b0b56)))) (q (q (q (w 0x32c38e87231ef6 0x434354813b0e5e 0x3be07c88e5002e 0x2dc00280d30069) (w 0xd600b86f111ba 0x2372069c04d1259 0x41e00b8007016e 0x236a018c031002d)) (q (w 0x12fc2774111820e 0x1b1429b82a1038e 0xbbc38e8b3c822b 0x12c0ed81d9022a) (w 0x444025c0f9040a 0x432088c015006a 0x239400b80ef0cf6 0xf3416c822281df))) (q (q (w 0x29b4783887105e6 0x10c07c80ef03b6 0x41c00b80310222 0x10e0028015006a) (w 0x1f2025c04b129d 0x14b41958b3d0402 0x88402490a30f36 0x1b1402582ff1f8a)) (q (w 0x41c021877f009a 0x540028017006a 0x186468784bc806b 0x4ac03182db214e) (w 0x21343fd880500ea 0x204c55587cf0f8e 0x45fc0ac815f006e 0x33414581af01b6))))))) (q (q (q (q (q (q (w 0xd405b81a90a72 0x5a021c005002a 0x10e021818303e6 0x12fc25985d301fd) (w 0x1b145ee86f506ae 0x126183884d0562 0x1aa401b83db0195 0xa2c47288e10cf6)) (q (w 0x2dc018800511b6 0x1402482a703b6 0x540d7829d1246 0xc629c8043006a) (w 0xf0406580f91431 0x3fbc33d86a9129e 0x7440ed80e30022 0x124153894112c6))) (q (q (w 0x5c0d7829d010e 0xd400a80050062 0x16c4a140318086 0x10e0468035925a) (w 0x3e41ed833915c5 0x1ec23289ac8093 0x12e07c86c5040a 0x30481180891265)) (q (w 0x16e01a88e5009a 0x1d6468684651815 0xb340e3907b0e32 0x3e4102804b01c2) (w 0x35c1f5404b802e 0x1ff43dc884307fa 0x12607c80490ff2 0x1d6c5ab80ab2175)))) (q (q (q (w 0x317c39281e109a6 0x35c32c897d05de 0x186400b80f905b6 0x1b3c80281a680eb) (w 0x201c4348849097a 0x1d43e28aaf0f7a 0x57c01b827b0092 0x372024c0f902b2)) (q (w 0x5c02d86c50156 0x126c3a580ca80eb 0x43481182490d52 0x5c07c803511ca) (w 0xb340258b2480f7 0x3e403d80dd048a 0xfd45cb404b802e 0x22aa03dc0f90076))) (q (q (w 0xaf4188871509d6 0x14dc16586c3065e 0x408c12487d71e8e 0x186401a80dd11ca) (w 0x12c07d807b0212 0x1240ce8075033e 0x10c05d80f90a72 0x1c06f4049802e)) (q (w 0x12e24080b900e6 0xf4a024c0170092 0x62442181f508a6 0x3f0c16640759026) (w 0x1494079407d8402 0xf4c422882f0113 0x35c4be851d08d6 0x2ae07c83db180e))))) (q (q (q (q (w 0x2ac61188290111 0x56401b892307b6 0x1234136403781f2 0x814362800100ca) (w 0x14dc03a8f6c8113 0x1f6362807c80eb 0x1f429b899500e9 0x16c36282050112)) (q (w 0x2ec01b819d01f2 0x12c29c80490086 0xb6401f4037802e 0x17f42f2848d045e) (w 0xfe07c806503b2 0xbdc7b6884307c5 0x16e07c8fc91026 0x3e474183db15c5))) (q (q (w 0x804049870280eb 0x1aa4065407d8da2 0x1b14472810d0cf6 0xb643ad83850f2e) (w 0xdc03a81d300b6 0x2ec01f807d006a 0x12400b804b0086 0xbcc16c82ca806b)) (q (w 0x3e401a81db1e0e 0x1f402580430176 0xae201ac0170092 0x18c1c18f41042a) (w 0xc0ac815f0256 0x1b3c20240378002 0x1c8401fc0c71c46 0xdc0d0812b076e)))) (q (q (q (w 0x1f1c00180011df6 0x20644018813109a 0x193a001c0db101a 0xde01d8c8913fe) (w 0x429c39082db0f8a 0x204c3e187f90006 0x1f340ad400381b6 0xb6c0ef8037180e)) (q (w 0x6ac17782f30e42 0x2b0c8bf83571e82 0x213401f40038006 0xde40688031026) (w 0xfe01a85390005 0x93c4a1843712d1 0x2e5a01fc03f01da 0x31dc01d815b0072))) (q (q (w 0x14e406d82dd006e 0x18b201cc619006a 0xbac4218cbd1c12 0x254201dc6192092) (w 0x372c02f8943011a 0xfc01c80f50076 0x1400a8031006a 0x1b441c0879a8073)) (q (w 0x1ec16e80368077 0xe16480030c32 0x14e401d803901f2 0x540028031006a) (w 0xe61d28016806f 0x1cc07c803b0005 0xd400b80370072 0xe00280150062)))))) (q (q (q (q (q (w 0xde49f80fd1289 0x3b1a01cc10311b5 0xe449f80371646 0x11a4037403b91be) (w 0xac43628b5f0dea 0x8c424d8308807f 0x23943d1809b2102 0x218429c88d9007e)) (q (w 0x3fa407588df1026 0xec07c90d90592 0xfe00b803500fa 0x3e4403d86590f89) (w 0x204c01f81db0c32 0xec07c82c91fd2 0x5f400b803500fa 0x540188003002e))) (q (q (w 0x1e52001c8e9000a 0x5636882011f86 0x4372018c4750729 0xa01acffd1cca) (w 0x16bc4d8403b836a 0x1b54557845903d2 0x262c539803101ea 0xdcc05f83bb0a5a)) (q (w 0xfe3a982ff1ef6 0xeda021c5b71101 0x2b449640499352 0x40c46e404b9286) (w 0x24c4081892e80b7 0x484203405f815a 0x115c27e90890a7a 0x3e42f2821a80c7)))) (q (q (q (w 0x213443680630b76 0x28e48398b1d0d32 0x1d4c11989b11896 0x5da037cd1f06b2) (w 0x99c470898b13ee 0x28e423785ab0ea6 0x1d607683591362 0x236400b807311b6)) (q (w 0x21bc03185ba80f7 0x36c1d88815109e 0x11bc119807300f6 0x5c1ac89b11472) (w 0x2e7407c81ea80f7 0x1c8c7ff8b0880fb 0x25b403e83b105de 0x1bc03d83590ea6))) (q (q (w 0x14001803b03fa 0x53c2388fb280f7 0x9c44fb90891316 0x26c451c846f021e) (w 0x1f600b807306b2 0x345c0f182ff10f1 0x8d406d83b105e6 0xd644d88a3908de)) (q (w 0x1403d806f00fa 0x1be00181fd0076 0x3e403dc05b11b5 0x237c00288d900de) (w 0x8cc10d407d8076 0x8245f482f30c52 0x2261ac85e50762 0x1bc044807b11b1))))) (q (q (q (q (w 0xc0fe807d000a 0x236201dc03b11be 0x424202dc00500b6 0x8cc0ed837f156e) (w 0x16e41d880db05e6 0x1be1ac80f9087a 0x1044048407d91b6 0x17410581888113)) (q (w 0xbbc0ed83b51316 0x3e423a83b105e6 0x5c0568296811b 0x238a048c003000a) (w 0x4cc1f984110322 0x24e2b285db0292 0x24c47c808911f5 0x177c68f86e50aca))) (q (q (w 0x1f4137808d0122 0xec02d88db01f2 0x23600b80050006 0x2db464b8f7d10e1) (w 0x76c34983371076 0x31143f389530f86 0x347c4aa8089163a 0x15943a9805f0dca)) (q (w 0x17e00b807d04de 0x42447fe86cf0ca1 0x24dc015805109be 0x164032805d1992) (w 0x11d41d88565012a 0x239405684e701f2 0x16e41fe402b802e 0x204c0bf806500ba)))) (q (q (q (w 0xac028c7e7012a 0x17c07c83b108ea 0x1403e826f011a 0xc3a980170076) (w 0x1b344eb402b80b6 0xec4025805f8192 0x12c028801708ea 0x3e403783b108ea)) (q (w 0x17b402d802b127e 0x1d4c01d8017000a 0x2fc46f402b8006 0xddc58081e88097) (w 0x76c00e81c90cb2 0x157c46f90d111c2 0x12c472801111ba 0xec402f405188ea))) (q (q (w 0x12c028805b88ea 0x740c981d680a3 0x75a03ec1db00df 0x7647081db003a) (w 0x4400e819311c1 0x212044c04b11ca 0x1d4c58e8bd308e6 0x7443488414810b)) (q (w 0x2d047bc8fa30b56 0x257c1ee805f011b 0x1d4c58e895d010a 0x17c72b801c80bf) (w 0x1440768089163a 0x47200ec04b0ea6 0x16dc2d78c5900d6 0x61c640848b1b86))))))))) (q (q (q (q (q (q (q (q (w 0x7600e88df0097 0x3e40ed813510e1 0x16d41d883c880a3 0x2fc03e88db01f2) (w 0x17c145805a80bf 0xec00e88df017e 0x16e0158003000a 0x1b0c5ab8c6912d5)) (q (w 0x17e2d885b913ae 0x76427c8ec514c9 0x146c28f83c90d32 0x25a402f8a7b0852) (w 0x3e402883b108ea 0x12c00e895d12a2 0xac01d800500b6 0x7600288d90006))) (q (q (w 0xae0ed842300dd 0x24d2028c3590531 0x16e4728011015a 0x11bc03a83b106fd) (w 0xd644d88d150466 0x17b43a9802b00b6 0x362015c571002e 0x215c53387c500ca)) (q (w 0x204c40a8aab19ee 0x3f7402884750062 0x16e1b98753163a 0x41aa02fc5ed00e9) (w 0x3cd417582a1200e 0x58424389b114f6 0x99c04684610b56 0x17c47083dd1176)))) (q (q (q (w 0x3a402d80ed061a 0x15c43a9802b163a 0x2bc1758a388057 0x100c7ee8213042e) (w 0x3ff442687c51122 0x26d442f8813102a 0x26a427f8385070e 0x262c8718ed30092)) (q (w 0x1d4c015811f1daa 0x3f741d880508057 0x42247ff82708093 0xc1c030814f0e46) (w 0x16e1ba801680a3 0x16a02fcec51ffd 0x27dc028402b8056 0x345411980a108de))) (q (q (w 0x1463a983591362 0xec00e802b11b1 0x70a015c0050006 0x25a2024c04906e6) (w 0x1444a8801100fa 0x18a028c0f912da 0x29cc0ca89c31096 0xdcc4eb803f006a)) (q (w 0xd602480510ea6 0x2b4c4e68a6d12d1 0x217c7fe84a90022 0x13dc1c2838712a2) (w 0x3b4c47289a90a86 0x3b544c5804b21c6 0xd63a98035023e 0x150c23b86e91fbd))))) (q (q (q (q (w 0x53c0aa8fa32112 0x262c01880c90a5a 0x1141b989d7010e 0x17c3a98b1d11be) (w 0x61c46f4031806a 0xac46c80350062 0xec0018005003a 0x217c38e8b1c8007)) (q (w 0xe00188b4800b 0x760a48747037d 0xa015c4d11bf1 0x15d416340319402) (w 0x4dc09f8398806b 0x1bc4474403b8ada 0x1160d488d6807f 0x168c791888d0921))) (q (q (w 0x12658d85e71c0e 0x2bac45684231165 0x12425888cd10ee 0xc40198cb31462) (w 0x4f42818d951aaa 0x2342024c7470006 0x634029404b8352 0x355458d866d10c6)) (q (w 0x36545b28461087e 0x1463a3813d0a06 0x238443b823f1481 0x1440768f0705de) (w 0xc47ad81650096 0x4f42818d951aaa 0x1240018b1b0e8e 0x12e70385308093)))) (q (q (q (w 0x28c40258b65143d 0x365458d80491832 0x1d1c001813d0a06 0x114468404991ae) (w 0x214425a889a808b 0xc1c46d8c170bea 0xc409e81b7017a 0xc3a3803b08c6)) (q (w 0x20c3528bf48097 0x2c2c40a88e5110a 0x236c55488e3002a 0x4f43a3855707e6) (w 0x3fa406d84630006 0x14d468740518062 0x3a645ab89f30e32 0x146c47185ad002a))) (q (q (w 0x3fa402884f511b6 0x118c02580ed01b6 0x1d1c00180450076 0x199200ac0490062) (w 0x2e6447c82b1231e 0x1a041ec81a911fa 0x4f43a3803105c2 0xc09187350822)) (q (w 0x112405e8e7e808b 0x12c089802f09c2 0x10444c980450076 0xc3a380150262) (w 0x12405188d70092 0x15b4051401591be 0x237c00a80030ac6 0xbbc38e834a802b)))))) (q (q (q (q (q (w 0x118427187b0805f 0x1d24594860f0c1a 0xc5068569002e 0x2e74474403b8bb6) (w 0x29aa024c8d1008b 0x23840fb86570caa 0x2af4230824b0616 0x17646998179068a)) (q (w 0xb94285888d07e6 0x23640078b491e02 0x236c02c807f00ee 0xc474481671466) (w 0x15a409e874706de 0x27f4471404b8006 0x15c01388e5057e 0x154c0df853b0166))) (q (q (w 0x15a41b784e50206 0x341413040518006 0x14ec2308ec7028a 0x1d1c1b7800907de) (w 0x260018569027a 0x142c2ec8d7b0e75 0x1d1c5a48f0105ca 0xa042528e3a80b3)) (q (w 0x44c013843b0166 0x236c0c788e100b2 0x14446c80091462 0x1d1c1b784e51856) (w 0x12c0768569027a 0xe0c0d290631136 0xa004c0310006 0xd3c017402782c6)))) (q (q (q (w 0x12c07680270012 0xe0c0d290631136 0x5400180490062 0x16ac0fc400991a2) (w 0x21dc3a3836f0076 0x240dc81370ad2 0x2c2013c003002a 0x10047178a6120ae)) (q (w 0x3b2c4c489930526 0x3c040dc803102ce 0x15a409b874706de 0xc2ed81270e72) (w 0x15342508b1e805f 0x3c041498e2f0332 0x348405290808077 0x8401d825f09ca))) (q (q (w 0x1ce4017853b0226 0xf2c780812706de 0x28342b480270e8e 0x176c00181b9026e) (w 0xc5c46b80150012 0x5c09280098006 0x2600488dc802b 0x3ffc0208a030085)) (q (w 0x1c8c16d89a90a7a 0xdf42d7821700c2 0x275c4d88a3914e6 0x6a41b987531316) (w 0xd640188003029a 0x8600a800911be 0x8340e9801300cd 0x541ac80090062))))) (q (q (q (q (w 0x9e001803311b2 0x238c17380350871 0x4c2d588d10d22 0x13b44d880451472) (w 0x239446c80271136 0x2400380310066 0x15d400a8359002e 0x108c47080030042)) (q (w 0xc400180210aea 0xdec0344007802a 0x240188b69000a 0xcc46c832d0366) (w 0x17b40038bdd04ca 0xe6c00a83590042 0xc4001814d0e92 0xc5c0014005802e))) (q (q (w 0x1cc46d800511ae 0x864001c0170012 0xa32003c8b5000b 0x4446c40098006) (w 0xb42af8cb28023 0x73a009c0030a06 0x8741438c2d018a 0x13c02989a7011e)) (q (w 0xfa411f8c5b07f2 0x32e40a487470a06 0x5600182df01ce 0x5ec24a87791625) (w 0x66c12682870c2e 0xfcc545821d0c9e 0x1dec2f081470956 0x16ac2e289bb0bee)))) (q (q (q (w 0x39c0ff8015190e 0x1d1c281841b1972 0xc0a486a905be 0x14ac11f8da8802b) (w 0x414085800f0a06 0x14a413140178006 0x414085800f1376 0xbe405340218006)) (q (w 0x52c24b80170042 0x54082810b001e 0x13400681a911a2 0x250c37286a901a6) (w 0xdc16f8747128e 0x4c37585110c42 0xc4748009000a 0x12fc04b88ec801f))) (q (q (w 0x378414e8bdd16be 0x1b1400682b11f2e 0x3c4a48ea30006 0xdc3758943128e) (w 0x23a428886210026 0x2342007c0030012 0x17b42128005002a 0x3b41cd88e90152)) (q (w 0x3c00381af1576 0x2a40d488e30012 0x23a4004800f000e 0x5600190388027) (w 0x4e00a801311ad 0x2d400a809f1271 0x3e00780070026 0x23a400780fd11bd))))))) (q (q (q (q (q (q (w 0x2b12007c8e7024a 0x2b1400740138006 0xd9c668400f8006 0xc55940178006) (w 0x202419089c28043 0x335c1b980430b5e 0x1d4c4eb8a730be6 0x1f4c56040279542)) (q (w 0x400d80190a2a 0x33c3ed88050202 0xa74112815d1556 0x1c40068abb1302) (w 0x347c47140018006 0xc00f800f11ca 0xc81c88d68033 0x4600880188037))) (q (q (w 0x144400880010035 0x3e0038009001e 0xc191401191b6 0xb603c80808033) (w 0x79a017c00305bd 0xc1b640318006 0xd600184968067 0x5ca01bc0031015)) (q (w 0xc601403b8006 0xa600180288083 0x7a021c0031d71 0xc301401f8006) (w 0x126001833c808b 0xf2006c0030019 0x3c0b840038006 0xf602e8042801f)))) (q (q (q (w 0x1ffc3e482030085 0x2562025c0f701e2 0x25c171404d8032 0xa747cb86f516be) (w 0xac4006862117ba 0x102027c6c50012 0x2cc47a082a5188a 0x146004800d053a)) (q (w 0x39c3cb81ff1f85 0x13ac38a8a090d86 0x3d447e8829b1166 0x14e33d8009005e) (w 0xff47e18f7b0d3d 0x10c38a805d0d86 0x2aac45987fb09d6 0xa941578cad102a))) (q (q (w 0x4400486210536 0x3d4c01840438cf6 0x10c1d6822904b2 0xde41be854d03fe) (w 0xa74017862100a6 0x240068011191a 0x336402584588087 0x12e0388abb0252)) (q (w 0x1ecc60b8043129a 0xe6c310898312e2 0x1444688011001a 0x102021c009000e) (w 0xa741d481ed15e2 0x81a029c009001a 0xff43e285b309f6 0xf202cc8431442))))) (q (q (q (q (w 0x32b455580590ff6 0x440048621054a 0x96402c8fb2807b 0xeb4116822900ba) (w 0xdf42a681ff007a 0xa74017862106f2 0x240068011191a 0x23442128053007b)) (q (w 0x30a43c7405380a2 0x341d48c2b069e 0x24310804a80b3 0xf435480588097) (w 0x305c029804b1292 0x1444688011001a 0xf646f8043000e 0x238a021c37d0081))) (q (q (w 0xaa01ec01f007a 0x7c02390150cf6 0x2df42768bd48057 0x69414d834f1132) (w 0x341c18a4f1662 0x11e00486a90f46 0x1b6c24a87310075 0x13b466287132102)) (q (w 0x1e8c14d82af1132 0x18146ca403b8bb6 0x2df403690810e62 0xeac1a783791c06) (w 0x22dc01d804b875a 0x1d1c006804702d6 0x14354801f0012 0xee01587a3002e)))) (q (q (q (w 0x170c61a84e51135 0xd3c5558e030eb6 0x308c0f681a50536 0x441c18a4f1662) (w 0xa7401d86a90f46 0x1252023c009001a 0x2df4840873109ae 0x1aa43d187471c06)) (q (w 0x2d440c288a480a3 0x66c0de84ab1e1e 0xa44147806d0e26 0xcc01a80e71972) (w 0xbc14d82af00a2 0x243a3800d003e 0x5243d180170d52 0x23440a4804b0bb6))) (q (q (w 0x1e8c015803b008e 0x243a3800d11d2 0x5e01e88e5003e 0x7fc11482590085) (w 0xeac015c3790a9a 0xeb402788fb053a 0x3400f802f149e 0x5e00b80090562)) (q (w 0x2aec27d85b9040d 0x188451087c507fa 0xe744c5401f8012 0x20fc409801f04ea) (w 0x323455587fb0062 0x26043a9862106b6 0x44003829d044a 0x7a019c009001a)))))) (q (q (q (q (q (w 0xc401982b104ea 0x2aac40987fb107e 0x2604112829d191a 0x440068621000e) (w 0x3c00980170012 0x3e00a88d70026 0x4600380290011 0x372c0008fbd0081)) (q (w 0x1c47c6800d053a 0x7e00788e0802f 0x3aa008c00f0021 0x1472014c38303da) (w 0x56427d80d51842 0x8a402e8a21155e 0x4446f4031845a 0x239a019c08b0023))) (q (q (w 0x316201ac011007e 0x17d401380550b5e 0x6bc53987d51cf2 0x148446b87530022) (w 0x23a2013c1cb006a 0x260406140338066 0x343a98a7306e6 0x4c01a802711ae)) (q (w 0x28044634027802a 0x3f8446b403b801e 0x27147de8a7313e6 0x262c4eb82831896) (w 0xf634987531aba 0xee01a80270076 0x27cc41a8a471341 0x312c4e28fbd14e6)))) (q (q (q (w 0x35744c589d70506 0x7c020c6930ea6 0x9c008803b0087 0x14463403b806a) (w 0x24d2002c03d001e 0x14020800f0006 0xd401380110076 0x3c56a89768007)) (q (w 0xe0098002800b 0x6600180190065 0x9c0088043204d 0x13200cc0190006) (w 0xc0088585007e 0xc3c46040338032 0x3c024839b2022 0xd40208004806b))) (q (q (w 0x9c00180190066 0x347c4b940038022 0x347c4aa4005801e 0xc0058005061e) (w 0x4401380190066 0x13f45de400391be 0xdc0ee8c050e4a 0x5d46bf40058f8a)) (q (w 0x1e8c2b284e70492 0xa2005c00f0046 0xcec2ff401195e2 0x19c41eb83f11142) (w 0x1e8c2b284e70822 0x1e8c6394019801e 0x2c4ad40238006 0x3d02005c1030816))))) (q (q (q (q (w 0x92400583110536 0x2e001810312b6 0x325401683c10361 0x15c34881c518f2) (w 0xa6c453834f0046 0xe0c7a081a51b96 0x40c00c895509ce 0xc2b287a301a2)) (q (w 0x102c20f801c8033 0x256c005801911a2 0x2e00185650206 0x2342008c1a10021) (w 0x2742b2841f003a 0x2c004801111d2 0x4400b400b8006 0x6600f8007129a))) (q (q (w 0x8f40088017127d 0xc6e5834f0032 0x2400f80070016 0xf1c07881cc8023) (w 0x323446c80711576 0x2400881ef001a 0x7c00380030016 0x4601c80028017)) (q (w 0x32dc1c0828513e5 0x3f84478898b078e 0xff200bca6f0ea6 0x29bc18d848f0b62) (w 0xf5c20880248033 0x23ea00ec5650ce2 0x645ff40238032 0x8c2ed81490266)))) (q (q (q (w 0xa746468813003a 0x1594008800d044a 0x1d4c7f08003084a 0xf2c000893e8023) (w 0x1c5ce800311a2 0x122c61d88d88033 0x7fc018839d01ca 0x5c4c583790a9a)) (q (w 0xa7464688131556 0x29bc017800d044a 0x2e7400480110032 0x1d4c00f80071fc2) (w 0x237400a88d70016 0x4601f800b91ca 0x1864087852d0009 0x2aac0058753003e))) (q (q (w 0x840af40059026 0x14b44e38aaf00ca 0x1cc5558005002b 0x2aaa002c00b13f6) (w 0x12005c9fb002a 0x3f84006829d044a 0x44003801f0ea6 0x4c473801b0012)) (q (w 0xeac01588d0800b 0xac45f1829d17ba 0xbc00380050012 0x424403d4011801a) (w 0x1a4c19b8d5d2106 0xc1128a9f003e 0x443a9800d000a 0x32340228f56802b)))))))) (q (q (w 0x5044a989450132 0x3c00280030bda 0xcfc00088d88007 0xd4c14e80150006) (w 0x3d0455b83ad025e 0x1c00280090562 0x6c46e8011001a 0x1a001c03f0003)) (w 0xd4c14e8d1f0016 0x24158812f075a 0x40398005001a 0x4c473801b0006))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  intro h14 h27 h28 h44 h47 h52 h58 h59 h63 h64 h78 h92 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u91 := (R (R (R Z3945 u14 14) u27 27) u78 78)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2695527 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R u1 Z3 1),(R u1 Z3 1)⟩,Z943,Z1782,Z2472⟩,⟨⟨Z180,Z3814,Z180,Z180⟩,(R u21 Z1142 21),(R u101 Z1940 101),Z2688⟩,⟨⟨(R Z484 u14 14),Z3979,(R Z484 u14 14),(R Z484 u14 14)⟩,(R u92 (R u91 Z1369 91) 92),(R Z2086 u33 33),Z2897⟩,⟨⟨Z736,Z4162,Z736,Z736⟩,(R u63 Z1562 63),Z2268,Z3194⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3551,(R u65 Z63 65),(R u65 Z63 65)⟩,Z990,(R Z1814 u97 97),Z2541⟩,⟨⟨Z331,Z3901,Z331,Z331⟩,Z1189,(R u101 Z1997 101),Z2771⟩,⟨⟨Z521,Z4041,Z521,Z521⟩,(R u92 Z1432 92),Z2144,(R u57 Z2927 57)⟩,⟨Z783,Z1614,(R u101 Z2316 101),Z3303⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1044 21),Z1853,(R Z2592 u122 122)⟩,⟨⟨Z400,Z3929,Z400,Z400⟩,Z1217,Z2026,(R Z2804 u117 117)⟩,⟨⟨Z551,Z4104,Z551,Z551⟩,(R u85 Z1481 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z820,Z1712,Z2356,Z3322⟩⟩,⟨⟨⟨Z151,Z3694,Z151,Z151⟩,(R u85 Z1104 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2644⟩,⟨⟨(R u65 Z441 65),(R (R Z3953 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1271 121),Z2050,(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u92 Z603 92),Z4126,(R u92 Z603 92),(R u92 Z603 92)⟩,(R Z1524 u14 14),Z2252,(R u121 Z3150 121)⟩,⟨Z901,Z1754,Z2426,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z962 u17 17) u27 27),(R Z1791 u33 33),Z2479⟩,⟨⟨Z186,Z3820,Z186,Z186⟩,(R u85 Z1158 85),(R u37 Z1959 37),Z2696⟩,⟨⟨Z501,Z4023,Z501,Z501⟩,(R u92 (R u91 Z1375 91) 92),(R u121 Z2102 121),Z2901⟩,⟨Z755,(R Z1574 u27 27),Z2273,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3601,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1822,Z2560⟩,⟨⟨Z343,Z3908,Z343,Z343⟩,Z1195,Z2009,Z2790⟩,⟨⟨(R Z537 u27 27),Z4047,(R Z537 u27 27),(R Z537 u27 27)⟩,(R u92 Z1438 92),Z2156,(R u121 Z2936 121)⟩,⟨Z787,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2325,Z3307⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),Z1866,Z2613⟩,⟨⟨Z404,Z3933,Z404,Z404⟩,Z1223,Z2031,Z2813⟩,⟨⟨(R u91 Z557 91),Z4110,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u85 Z1490 85),Z2205,Z3052⟩,⟨(R Z824 u78 78),Z1727,Z2367,Z3327⟩⟩,⟨⟨⟨Z157,Z3745,Z157,Z157⟩,(R u85 Z1108 85),(R u37 Z1908 37),Z2675⟩,⟨⟨(R u65 Z450 65),(R (R Z3959 u14 14) u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1296,Z2055,Z2863⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4133,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,Z1539,Z2256,Z3168⟩,⟨Z921,Z1758,(R Z2433 u127 127),Z3430⟩⟩⟩,⟨⟨⟨⟨Z35,Z3522,Z35,Z35⟩,(R u91 Z971 91),Z1799,Z2485⟩,⟨⟨Z192,Z3825,Z192,Z192⟩,(R u85 Z1168 85),(R u37 Z1974 37),Z2753⟩,⟨⟨(R Z508 u78 78),Z4027,(R Z508 u78 78),(R Z508 u78 78)⟩,(R u92 (R u91 Z1423 91) 92),Z2117,Z2908⟩,⟨Z771,(R u91 Z1585 91),(R u37 Z2281 37),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3608,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1017 92),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z349 u69 69),Z3914,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1200,Z2018,Z2794⟩,⟨⟨Z542,Z4069,Z542,Z542⟩,(R u21 Z1449 21),(R Z2166 u122 122),(R u121 Z2940 121)⟩,⟨Z797,(R u92 Z1638 92),Z2335,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1076,Z1870,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z411 1),(R (R Z3940 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1228,Z2042,(R u63 Z2824 63)⟩,⟨⟨Z567,Z4115,Z567,Z567⟩,Z1501,Z2217,Z3105⟩,⟨Z883,(R Z1734 u33 33),(R Z2379 u78 78),Z3359⟩⟩,⟨⟨⟨Z161,Z3756,Z161,Z161⟩,(R u85 Z1112 85),(R u101 Z1932 101),Z2679⟩,⟨⟨Z463,Z3969,Z463,Z463⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2060,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z660,Z4139,Z660,Z660⟩,(R Z1549 u78 78),Z2260,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z927,(R Z1763 u97 97),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3546,(R u1 Z43 1),(R u1 Z43 1)⟩,Z981,Z1809,(R u57 Z2490 57)⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3895,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1180,(R u101 Z1987 101),Z2767⟩,⟨⟨Z513,Z4035,Z513,Z513⟩,(R u92 (R u91 Z1427 91) 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨Z775,(R Z1603 u127 127),(R u101 Z2307 101),(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1027,Z1846,Z2586⟩,⟨⟨Z373,Z3922,Z373,Z373⟩,Z1205,Z2022,Z2798⟩,⟨⟨(R u91 Z546 91),Z4075,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u21 Z1458 21),Z2170,(R u121 Z2944 121)⟩,⟨Z810,Z1646,Z2346,Z3317⟩⟩,⟨⟨⟨Z141,Z3668,Z141,Z141⟩,(R u21 Z1081 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2639⟩,⟨⟨(R Z429 u137 137),(R (R Z3949 u14 14) u78 78),(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1242 57),Z2046,Z2839⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4121,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1513,Z2221,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z897,Z1750,Z2413,Z3412⟩⟩,⟨⟨⟨Z174,Z3774,Z174,Z174⟩,(R u21 Z1131 21),(R u101 Z1936 101),Z2684⟩,⟨⟨Z475,Z3973,Z475,Z475⟩,(R u92 Z1328 92),(R u57 Z2070 57),Z2886⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4146,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,Z1553,Z2264,Z3187⟩,⟨(R Z931 u81 81),Z1772,Z2464,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,Z946,Z1785,Z2473⟩,⟨⟨Z182,Z3816,Z182,Z182⟩,(R u21 Z1144 21),(R u101 Z1941 101),Z2689⟩,⟨⟨Z489,Z4017,Z489,Z489⟩,(R u92 (R u91 Z1370 91) 92),(R u121 Z2093 121),Z2898⟩,⟨⟨Z751,Z4163,Z751,Z751⟩,(R u63 Z1563 63),Z2269,Z3198⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3557,(R u65 Z64 65),(R u65 Z64 65)⟩,Z992,(R Z1817 u97 97),Z2547⟩,⟨⟨Z334,Z3903,Z334,Z334⟩,Z1191,(R u101 Z1998 101),(R Z2776 u53 53)⟩,⟨⟨Z525,Z4042,Z525,Z525⟩,(R u92 Z1433 92),Z2145,(R u57 Z2928 57)⟩,⟨Z784,Z1620,(R u101 Z2317 101),Z3304⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1046 21),Z1854,(R Z2593 u122 122)⟩,⟨⟨Z401,Z3930,Z401,Z401⟩,Z1218,Z2028,Z2806⟩,⟨⟨(R u91 Z554 91),Z4105,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u85 Z1482 85),(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R u121 Z3039 121)⟩,⟨Z821,Z1723,Z2358,Z3323⟩⟩,⟨⟨⟨Z152,Z3697,Z152,Z152⟩,(R u85 Z1105 85),Z1905,Z2645⟩,⟨⟨(R u65 Z443 65),(R (R Z3954 u14 14) u78 78),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 (R u91 Z1274 91) 121),Z2051,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u92 Z605 92),Z4129,(R u92 Z605 92),(R u92 Z605 92)⟩,(R Z1525 u14 14),Z2253,(R (R Z3155 u117 117) u127 127)⟩,⟨Z903,Z1755,(R Z2429 u127 127),Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,Z1796,Z2482⟩,⟨⟨Z187,Z3821,Z187,Z187⟩,(R u85 Z1159 85),(R u37 Z1961 37),Z2697⟩,⟨⟨Z505,Z4024,Z505,Z505⟩,(R u91 Z1393 91),(R u121 Z2106 121),Z2905⟩,⟨Z759,(R u91 Z1580 91),Z2274,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3602,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1825,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z346,Z3909,Z346,Z346⟩,Z1196,Z2011,Z2791⟩,⟨⟨(R Z538 u27 27),Z4048,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u92 Z1439 92),Z2158,(R u121 Z2937 121)⟩,⟨Z794,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2329,Z3308⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),Z1867,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z405,Z3936,Z405,Z405⟩,Z1224,Z2033,(R u63 Z2814 63)⟩,⟨⟨(R u91 Z558 91),Z4111,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u85 Z1493 85),Z2207,(R u92 Z3088 92)⟩,⟨(R Z825 u78 78),Z1728,Z2369,Z3328⟩⟩,⟨⟨⟨Z158,Z3746,Z158,Z158⟩,(R u85 Z1109 85),(R u37 Z1910 37),Z2676⟩,⟨⟨Z455,Z3963,Z455,Z455⟩,Z1305,Z2056,Z2869⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z4134,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,Z1541,Z2257,Z3178⟩,⟨Z922,(R Z1759 u97 97),(R Z2434 u127 127),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3524,(R u1 Z37 1),(R u1 Z37 1)⟩,Z972,Z1800,Z2486⟩,⟨⟨Z193,Z3854,Z193,Z193⟩,(R u85 Z1169 85),(R (R Z1983 u47 47) u167 167),Z2764⟩,⟨⟨(R Z510 u78 78),Z4030,(R Z510 u78 78),(R Z510 u78 78)⟩,(R u92 (R u91 Z1424 91) 92),Z2122,Z2909⟩,⟨Z772,Z1587,(R u37 Z2284 37),(R u63 Z3226 63)⟩⟩,⟨⟨⟨Z87,Z3610,Z87,Z87⟩,(R u92 Z1020 92),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2579⟩,⟨⟨(R Z352 u69 69),Z3916,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1201,Z2019,Z2795⟩,⟨⟨Z543,Z4070,Z543,Z543⟩,(R u21 Z1452 21),(R Z2167 u122 122),(R u121 Z2941 121)⟩,⟨(R Z799 u14 14),(R u92 Z1643 92),Z2340,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1077 21),(R u37 Z1873 37),Z2627⟩,⟨⟨(R u1 Z415 1),(R (R Z3943 u14 14) u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1229,Z2043,(R u63 Z2826 63)⟩,⟨⟨Z570,Z4116,Z570,Z570⟩,Z1504,Z2218,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z894,(R Z1735 u33 33),(R Z2380 u78 78),Z3372⟩⟩,⟨⟨⟨Z163,Z3765,Z163,Z163⟩,Z1128,(R u101 Z1933 101),Z2680⟩,⟨⟨Z469,Z3970,Z469,Z469⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2061,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z663,Z4141,Z663,Z663⟩,(R Z1550 u78 78),Z2261,(R (R Z3182 u64 64) u190 190)⟩,⟨Z928,Z1765,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3547,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z982 91),Z1810,(R (R (R Z2511 u17 17) u33 33) u53 53)⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R (R Z3896 u14 14) u78 78),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1182,(R u101 Z1988 101),Z2768⟩,⟨⟨Z516,Z4038,Z516,Z516⟩,(R u92 (R u91 Z1428 91) 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2924 57)⟩,⟨Z776,Z1606,(R u101 Z2310 101),(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u92 Z1029 92),Z1849,(R Z2588 u122 122)⟩,⟨⟨(R Z375 u136 136),Z3923,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1206,Z2023,Z2799⟩,⟨⟨Z547,Z4076,Z547,Z547⟩,(R u21 Z1462 21),Z2185,(R (R u121 Z2945 121) u122 122)⟩,⟨Z811,(R u92 Z1649 92),(R Z2351 u14 14),Z3318⟩⟩,⟨⟨⟨Z146,Z3670,Z146,Z146⟩,(R u21 Z1083 21),(R u101 Z1889 101),Z2641⟩,⟨⟨(R u65 Z434 65),(R (R Z3950 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1245 57),Z2047,Z2842⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4122,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1515,Z2222,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z898,Z1751,Z2415,Z3415⟩⟩,⟨⟨⟨Z176,Z3810,Z176,Z176⟩,(R u21 Z1133 21),(R u101 Z1937 101),Z2685⟩,⟨⟨Z479,Z3974,Z479,Z479⟩,Z1331,(R u57 Z2074 57),Z2887⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4150,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1556,Z2265,Z3188⟩,⟨(R Z932 u81 81),Z1773,Z2465,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z957 u17 17) u27 27),(R Z1787 u33 33),Z2474⟩,⟨⟨Z183,Z3817,Z183,Z183⟩,(R Z1154 u151 151),Z1957,Z2690⟩,⟨⟨Z495,Z4019,Z495,Z495⟩,(R u92 (R u91 Z1372 91) 92),(R u121 Z2096 121),Z2899⟩,⟨Z752,(R u63 Z1569 63),Z2271,Z3199⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3560,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1001,Z1818,Z2548⟩,⟨⟨Z335,Z3906,Z335,Z335⟩,Z1193,(R u101 Z1999 101),(R Z2777 u53 53)⟩,⟨⟨Z530,Z4043,Z530,Z530⟩,(R u92 Z1434 92),Z2150,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z785,(R (R Z1627 u28 28) u160 160),(R u101 Z2320 101),Z3305⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1050 21),Z1855,Z2594⟩,⟨⟨Z402,Z3931,Z402,Z402⟩,Z1221,Z2029,(R u63 Z2811 63)⟩,⟨⟨(R u91 Z555 91),Z4106,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u85 Z1487 85),Z2198,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z822,Z1724,Z2361,Z3325⟩⟩,⟨⟨⟨Z155,Z3742,Z155,Z155⟩,(R u85 Z1106 85),(R u37 Z1906 37),Z2646⟩,⟨⟨(R u65 Z447 65),(R (R Z3957 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2052,Z2859⟩,⟨⟨(R u92 Z607 92),Z4130,(R u92 Z607 92),(R u92 Z607 92)⟩,Z1530,Z2254,Z3158⟩,⟨(R Z906 u17 17),Z1756,(R Z2431 u127 127),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,Z969,Z1797,Z2483⟩,⟨⟨Z188,Z3823,Z188,Z188⟩,(R u85 Z1166 85),(R u37 Z1970 37),Z2698⟩,⟨⟨(R Z506 u78 78),Z4025,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u92 (R u91 Z1421 91) 92),(R u121 Z2109 121),Z2906⟩,⟨Z760,Z1582,Z2275,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3603,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1831,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z347 u69 69),Z3910,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1197,Z2016,Z2792⟩,⟨⟨Z539,Z4067,Z539,Z539⟩,(R u92 Z1446 92),Z2161,(R u121 Z2938 121)⟩,⟨Z795,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2330,Z3309⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1066 85),Z1868,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z406,Z3937,Z406,Z406⟩,Z1226,Z2034,(R u63 Z2815 63)⟩,⟨⟨Z565,Z4112,Z565,Z565⟩,Z1496,Z2211,(R u92 Z3097 92)⟩,⟨(R Z826 u78 78),Z1729,Z2372,Z3351⟩⟩,⟨⟨⟨Z159,Z3747,Z159,Z159⟩,(R u85 Z1110 85),(R u37 Z1911 37),Z2677⟩,⟨⟨Z459,Z3964,Z459,Z459⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2057,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z656,Z4137,Z656,Z656⟩,Z1544,Z2258,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z924,(R Z1760 u97 97),Z2435,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3525,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u91 Z979 91),Z1801,Z2487⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3866,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1170 85),(R u101 Z1985 101),Z2765⟩,⟨⟨(R Z511 u78 78),Z4031,(R Z511 u78 78),(R Z511 u78 78)⟩,(R u92 (R u91 Z1425 91) 92),Z2124,Z2910⟩,⟨Z773,(R u91 Z1591 91),(R (R Z2299 u47 47) u173 173),(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨Z88,Z3611,Z88,Z88⟩,(R u92 Z1023 92),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2580⟩,⟨⟨Z371,(R (R Z3918 u14 14) u78 78),Z371,Z371⟩,Z1202,Z2020,Z2796⟩,⟨⟨(R u91 Z544 91),Z4071,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u21 Z1455 21),(R Z2168 u122 122),(R u121 Z2942 121)⟩,⟨(R Z801 u14 14),(R u92 Z1644 92),Z2341,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1078 21),(R u37 Z1875 37),Z2630⟩,⟨⟨(R u1 Z420 1),(R (R Z3944 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1230,Z2044,(R Z2829 u53 53)⟩,⟨⟨Z576,Z4117,Z576,Z576⟩,Z1507,Z2219,(R u57 Z3111 57)⟩,⟨Z895,(R Z1737 u33 33),Z2409,Z3376⟩⟩,⟨⟨⟨Z164,Z3769,Z164,Z164⟩,Z1129,(R u101 Z1934 101),Z2681⟩,⟨⟨Z473,Z3971,Z473,Z473⟩,(R u92 Z1325 92),Z2064,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4144,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,(R Z1551 u78 78),Z2262,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z929,Z1770,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3548,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z985 u81 81),Z1811,(R u121 Z2516 121)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3897,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1187,(R u101 Z1995 101),Z2769⟩,⟨⟨Z517,Z4039,Z517,Z517⟩,(R u92 (R u91 Z1429 91) 92),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨Z777,Z1608,(R u101 Z2311 101),Z3301⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u92 Z1032 92),Z1850,(R Z2589 u122 122)⟩,⟨⟨(R Z376 u136 136),Z3925,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1215,Z2024,(R Z2802 u117 117)⟩,⟨⟨(R u91 Z548 91),Z4077,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u21 Z1464 21),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R u121 Z3027 121)⟩,⟨Z812,(R u92 Z1651 92),(R Z2353 u14 14),Z3319⟩⟩,⟨⟨⟨Z149,Z3690,Z149,Z149⟩,(R u21 Z1085 21),(R u101 Z1891 101),Z2642⟩,⟨⟨(R u65 Z437 65),(R (R Z3951 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1256 u17 17) u27 27),Z2048,Z2851⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4124,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1518,Z2250,(R u121 Z3137 121)⟩,⟨Z899,Z1752,Z2417,Z3417⟩⟩,⟨⟨⟨Z177,Z3811,Z177,Z177⟩,(R u21 Z1140 21),(R u101 Z1938 101),Z2686⟩,⟨⟨(R Z480 u14 14),Z3977,(R Z480 u14 14),(R Z480 u14 14)⟩,(R Z1339 u122 122),(R u57 Z2076 57),Z2888⟩,⟨⟨Z724,Z4151,Z724,Z724⟩,(R u63 Z1557 63),Z2266,Z3192⟩,⟨(R Z933 u81 81),Z1774,Z2467,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3505,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R Z960 u17 17) u27 27),(R Z1788 u33 33),Z2477⟩,⟨⟨Z185,Z3818,Z185,Z185⟩,(R u85 Z1156 85),Z1958,Z2692⟩,⟨⟨Z500,Z4022,Z500,Z500⟩,(R u92 (R u91 Z1373 91) 92),(R u121 Z2100 121),Z2900⟩,⟨Z753,(R u63 Z1573 63),Z2272,Z3204⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3598,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1010 u28 28) u148 148),Z1819,Z2551⟩,⟨⟨Z336,Z3907,Z336,Z336⟩,Z1194,(R u101 Z2000 101),(R Z2778 u53 53)⟩,⟨⟨(R Z533 u27 27),Z4046,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u92 Z1436 92),Z2154,(R u121 Z2935 121)⟩,⟨Z786,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 Z2322 101),Z3306⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1865,Z2606⟩,⟨⟨Z403,Z3932,Z403,Z403⟩,Z1222,Z2030,Z2812⟩,⟨⟨Z556,Z4107,Z556,Z556⟩,(R u85 Z1488 85),Z2201,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z823,Z1726,Z2366,Z3326⟩⟩,⟨⟨⟨Z156,Z3743,Z156,Z156⟩,(R u85 Z1107 85),(R u37 Z1907 37),Z2674⟩,⟨⟨(R u65 Z449 65),(R (R Z3958 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,Z2054,Z2862⟩,⟨⟨Z613,Z4131,Z613,Z613⟩,Z1533,Z2255,Z3166⟩,⟨(R Z908 u17 17),Z1757,(R Z2432 u127 127),Z3428⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3521,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u91 Z970 91),Z1798,Z2484⟩,⟨⟨Z191,Z3824,Z191,Z191⟩,(R u85 Z1167 85),(R u37 Z1971 37),Z2699⟩,⟨⟨(R Z507 u78 78),Z4026,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u92 (R u91 Z1422 91) 92),(R Z2112 u97 97),Z2907⟩,⟨Z768,(R u91 Z1584 91),Z2276,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3604,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z348 u69 69),Z3911,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1199,Z2017,Z2793⟩,⟨⟨(R u91 Z541 91),Z4068,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1447,(R Z2164 u122 122),(R u121 Z2939 121)⟩,⟨Z796,(R u92 Z1637 92),Z2332,Z3310⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1869,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u1 Z408 1),Z3938,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1227,Z2035,(R u63 Z2823 63)⟩,⟨⟨Z566,Z4114,Z566,Z566⟩,Z1500,Z2214,(R Z3099 u122 122)⟩,⟨(R Z829 u78 78),Z1732,(R Z2377 u78 78),Z3357⟩⟩,⟨⟨⟨Z160,Z3749,Z160,Z160⟩,(R u85 Z1111 85),(R u37 Z1913 37),Z2678⟩,⟨⟨Z462,Z3966,Z462,Z462⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2058,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z657,Z4138,Z657,Z657⟩,(R Z1547 u78 78),Z2259,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z925,(R Z1761 u97 97),Z2450,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3545,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u91 Z980 91),Z1808,Z2488⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3868,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R u85 Z1171 85),(R u101 Z1986 101),Z2766⟩,⟨⟨Z512,Z4032,Z512,Z512⟩,(R u92 (R u91 Z1426 91) 92),Z2135,Z2911⟩,⟨Z774,(R u91 Z1596 91),(R u101 Z2304 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3612,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u92 Z1024 92),Z1845,Z2583⟩,⟨⟨Z372,Z3919,Z372,Z372⟩,Z1203,Z2021,Z2797⟩,⟨⟨Z545,Z4072,Z545,Z545⟩,(R u21 Z1456 21),(R Z2169 u122 122),(R u121 Z2943 121)⟩,⟨Z808,(R u92 Z1645 92),Z2343,(R Z3315 u127 127)⟩⟩,⟨⟨⟨Z139,Z3666,Z139,Z139⟩,(R u21 Z1080 21),(R u37 Z1879 37),Z2636⟩,⟨⟨(R u1 Z421 1),(R (R Z3946 u14 14) u78 78),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,Z2045,Z2838⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4120,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,Z1511,Z2220,(R u57 Z3112 57)⟩,⟨Z896,Z1749,Z2412,Z3385⟩⟩,⟨⟨⟨Z172,Z3773,Z172,Z172⟩,(R u21 Z1130 21),(R u101 Z1935 101),Z2683⟩,⟨⟨Z474,Z3972,Z474,Z474⟩,(R u92 Z1326 92),(R u57 Z2067 57),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4145,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,(R Z1552 u78 78),Z2263,Z3186⟩,⟨(R Z930 u81 81),Z1771,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3550,(R u65 Z62 65),(R u65 Z62 65)⟩,Z989,(R Z1813 u97 97),(R (R (R Z2537 u81 81) u97 97) u117 117)⟩,⟨⟨(R Z322 u5 5),Z3900,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1188,(R u101 Z1996 101),Z2770⟩,⟨⟨Z519,Z4040,Z519,Z519⟩,(R u92 (R u91 Z1430 91) 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨Z782,Z1609,(R u101 Z2313 101),Z3302⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,Z1851,(R Z2591 u122 122)⟩,⟨⟨Z396,Z3928,Z396,Z396⟩,Z1216,Z2025,(R Z2803 u117 117)⟩,⟨⟨(R u91 Z550 91),Z4103,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u85 Z1475 85),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R u121 Z3028 121)⟩,⟨Z813,Z1656,(R Z2354 u14 14),Z3321⟩⟩,⟨⟨⟨Z150,Z3692,Z150,Z150⟩,(R u85 Z1103 85),(R u101 Z1895 101),Z2643⟩,⟨⟨(R u65 Z440 65),(R (R Z3952 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2049,(R (R Z2853 u117 117) u127 127)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4125,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R Z1521 u14 14),Z2251,(R u121 Z3138 121)⟩,⟨Z900,Z1753,Z2421,Z3420⟩⟩,⟨⟨⟨Z178,Z3813,Z178,Z178⟩,(R u21 Z1141 21),(R u101 Z1939 101),Z2687⟩,⟨⟨(R Z481 u14 14),Z3978,(R Z481 u14 14),(R Z481 u14 14)⟩,(R u92 (R u91 Z1368 91) 92),(R u57 Z2080 57),Z2893⟩,⟨⟨Z730,Z4152,Z730,Z730⟩,Z1561,Z2267,Z3193⟩,⟨Z936,Z1775,Z2468,Z3496⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
