import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2637238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (node (lf 121508719730837) (lf 1925187) (lf 121508719730837) (lf 121508719730837)) (lf 9224227824150620029082) (lf 68725718605853)) (node (node (lf 92919001325701) (lf 3490145) (lf 92919001325701) (lf 92919001325701)) (lf 106113677910161) (lf 105015642808479) (lf 141302345441441)) (node (node (lf 1220629) (lf 15436283928) (lf 1220629) (lf 1220629)) (lf 96768365985928) (lf 1794253) (lf 2023669)) (node (node (lf 118208171532423) (lf 2031779) (lf 118208171532423) (lf 118208171532423)) (lf 106114751766673) (lf 123159329751184) (lf 210014909087806))) (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 105014166282395) (lf 14362173526) (lf 105014166282395) (lf 105014166282395)) (lf 68723570810909) (lf 139103322218701)) (node (node (lf 112710479093893) (lf 3187075) (lf 112710479093893) (lf 112710479093893)) (lf 303139) (lf 141300197744817) (lf 9003074083391570215076)) (node (node (lf 46732801122309) (lf 123155772080156) (lf 46732801122309) (lf 46732801122309)) (lf 3288703013) (lf 100344827939109294114897932) (lf 16980582645)) (node (node (lf 119307280507029) (lf 16912810108) (lf 119307280507029) (lf 119307280507029)) (lf 12550824083) (lf 1531274456545656852) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3457353) (lf 11074183301) (lf 11074183301)) (node (lf 8191210140627843072142) (lf 16913318012) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139101174472861) (lf 52232909938719)) (node (node (lf 1187857) (lf 86871082516496) (lf 1187857) (lf 1187857)) (lf 125905424130181) (lf 811075) (lf 1941739)) (node (node (lf 1237015) (lf 117658348077086) (lf 1237015) (lf 1237015)) (lf 15906218125) (lf 7449731143) (lf 136905708437720)) (node (node (lf 87421711769747) (lf 13087719478) (lf 87421711769747) (lf 87421711769747)) (lf 1098981675319459988) (lf 9076798002144061571222) (lf 3227925))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (lf 35736342732817) (lf 4362592303) (lf 1004422578034032798)) (node (node (lf 7674638256168252850312) (lf 16644177936) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 127004935774343) (lf 127008023109831) (lf 909359)) (node (node (lf 84022336846697872777953286) (lf 548899) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11745419407) (lf 1712209) (lf 1711436586065559612)) (node (node (lf 51129237069845) (lf 15436611648) (lf 51129237069845) (lf 51129237069845)) (lf 1107986125593821334) (lf 6376087579) (lf 3326235)))) (node (node (node (node (lf 548871) (lf 3260715) (lf 548871) (lf 548871)) (node (lf 8117414157133615939732) (lf 16913031292) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311931) (lf 68725987057741)) (node (node (lf 756688309476966532) (lf 3309923) (lf 756688309476966532) (lf 756688309476966532)) (lf 106113677893785) (lf 1581121) (lf 9445746397716005126304)) (node (node (lf 29139004465171) (lf 138548666662936) (lf 29139004465171) (lf 29139004465171)) (lf 483375) (lf 1925327) (lf 2007219)) (node (node (lf 7895918115861830975622) (lf 12215189558) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 864788446912544912) (lf 6107603027) (lf 141304224751841))) (node (node (node (lf 2483101701) (lf 3211583) (lf 2483101701) (lf 2483101701)) (node (lf 87421577519247) (lf 15302656096) (lf 87421577519247) (lf 87421577519247)) (lf 95509714816837451367415836) (lf 1135030266232520908)) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (lf 1351843) (lf 141300197728417) (lf 127008828350631)) (node (node (lf 86321931657363) (lf 15771861020) (lf 86321931657363) (lf 86321931657363)) (lf 3020201997) (lf 14027432077) (lf 16980549813)) (node (node (lf 720660063086346376) (lf 13087703092) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363464594523139899412) (lf 1540282755446358038) (lf 3350935))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 18144022470673) (lf 16913358972) (lf 18144022470673) (lf 18144022470673)) (lf 139100905906333) (lf 6376054815)) (node (node (lf 82209907429036952849072136) (lf 98965710602256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 125906229436549) (lf 1859779) (lf 1941613)) (node (node (lf 17044108140551) (lf 10604077086) (lf 17044108140551) (lf 17044108140551)) (lf 4228259887) (lf 100949364644900102929432590) (lf 1024123)) (node (node (lf 120407060603027) (lf 15302311990) (lf 120407060603027) (lf 120407060603027)) (lf 1396149973036711974) (lf 136904298930391) (lf 3277079))) (node (node (node (lf 13355901063) (lf 3490135) (lf 13355901063) (lf 13355901063)) (lf 53328528744465) (lf 4228341791) (lf 12986944728738600452128)) (node (node (lf 1812127763) (lf 10200834072) (lf 1812127763) (lf 1812127763)) (lf 6715398561535624495238) (lf 1035941177349128326) (lf 7449976913)) (node (node (lf 100615582834835) (lf 1335380) (lf 100615582834835) (lf 100615582834835)) (lf 16040452239) (lf 53331750412305) (lf 141304224768221)) (node (node (lf 85837127663781805736280084) (lf 138551351017536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 4094124083) (lf 14832853147) (lf 3359007)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 1302559) (lf 1884244) (lf 1302559) (lf 1302559)) (lf 35738221977645) (lf 51132995575837)) (node (node (lf 24740957921293) (lf 3482023) (lf 24740957921293) (lf 24740957921293)) (lf 123708011454621) (lf 1441187619047702576) (lf 1594332548849745954)) (node (node (lf 29139004497941) (lf 11275567132) (lf 29139004497941) (lf 29139004497941)) (lf 1433773) (lf 6241787981) (lf 2023603)) (node (node (lf 18143619768329) (lf 1376340) (lf 18143619768329) (lf 18143619768329)) (lf 3557187603) (lf 14698602707) (lf 141304157634784))) (node (node (node (lf 4630814725) (lf 3440961) (lf 4630814725) (lf 4630814725)) (node (lf 122606218076303) (lf 138553498501216) (lf 122606218076303) (lf 122606218076303)) (lf 103916399665309) (lf 6510338139)) (node (node (lf 113809185431687) (lf 3359103) (lf 113809185431687) (lf 113809185431687)) (lf 1351717) (lf 1153027620231151776) (lf 1071983720075411622)) (node (node (lf 99516339658901) (lf 10940039198) (lf 99516339658901) (lf 99516339658901)) (lf 11879686309) (lf 15906611405) (lf 16712130743)) (node (node (lf 972865490711134344) (lf 15302295604) (lf 972865490711134344) (lf 972865490711134344)) (lf 11363464594523139899412) (lf 119311441748167) (lf 3514795))) (node (node (node (lf 1543626759) (lf 3440973) (lf 1543626759) (lf 1543626759)) (lf 35736342749209) (lf 1564735) (lf 123710025195679)) (node (node (lf 114910844559503) (lf 13087408144) (lf 114910844559503) (lf 114910844559503)) (lf 8412526040113556504708) (lf 125907840311429) (lf 139104127590573)) (node (node (lf 47830433718279) (lf 1376291) (lf 47830433718279) (lf 47830433718279)) (lf 7449468967) (lf 14027448463) (lf 1007675)) (node (node (lf 120409073868947) (lf 16644489270) (lf 120409073868947) (lf 120409073868947)) (lf 11437260579116744491030) (lf 136354476007638) (lf 3424537))) (node (node (node (lf 1677795335) (lf 3490139) (lf 1677795335) (lf 1677795335)) (lf 87046201075363972919820304) (lf 4228243487) (lf 1585320401323032608)) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (lf 92919941079177) (lf 663621) (lf 7449747505)) (node (node (lf 118208171548823) (lf 15033720928) (lf 118208171548823) (lf 118208171548823)) (lf 4362477615) (lf 794705) (lf 141304224653501)) (node (node (lf 103914654638235) (lf 14362894422) (lf 103914654638235) (lf 103914654638235)) (lf 12819341499) (lf 16846119067) (lf 3244321)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 86441664369572614550798350) (lf 16912449620) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723839311917) (lf 105181121517887267174711324)) (node (node (lf 95118293082253) (lf 3506547) (lf 95118293082253) (lf 95118293082253)) (lf 123708011454609) (lf 1441187618913386528) (lf 1099008066820260036)) (node (node (lf 46732801155093) (lf 10469531676) (lf 46732801155093) (lf 46732801155093)) (lf 1532067) (lf 7315497029) (lf 1859795)) (node (node (lf 1261021641035644936) (lf 1884328) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12550840499) (lf 1531274456545771588) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 7010483411371519295630) (lf 2031844) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557138589) (lf 6510338127)) (node (node (lf 113810124955783) (lf 3506559) (lf 113810124955783) (lf 113810124955783)) (lf 95119098552453) (lf 1597507) (lf 893035)) (node (node (lf 810733705035423890) (lf 105563719991326) (lf 810733705035423890) (lf 810733705035423890)) (lf 11611185293) (lf 1695823) (lf 141303956283609)) (node (node (lf 50029859676187) (lf 16644472884) (lf 50029859676187) (lf 50029859676187)) (lf 1098981675319574692) (lf 118211661586583) (lf 3244301))) (node (node (node (lf 4765048839) (lf 3424597) (lf 4765048839) (lf 4765048839)) (lf 53330676293663) (lf 35738356211759) (lf 122610245099679)) (node (node (lf 6493974569610265067656) (lf 15302000656) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 96218610196615) (lf 1630279) (lf 1067481769849749676)) (node (node (lf 30238650327047) (lf 12214255651) (lf 30238650327047) (lf 30238650327047)) (lf 12819243183) (lf 16040845519) (lf 1135045110511911098)) (node (node (lf 981886983818403986) (lf 12885590080) (lf 981886983818403986) (lf 981886983818403986)) (lf 105015642742935) (lf 1794139) (lf 3195163))) (node (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (lf 123705863954589) (lf 106115691372719) (lf 141302345490593)) (node (node (lf 14161207443) (lf 10201235480) (lf 14161207443) (lf 14161207443)) (lf 96768366002340) (lf 745549) (lf 1007699)) (node (node (lf 100615985488019) (lf 1884323) (lf 100615985488019) (lf 100615985488019)) (lf 97318524493969) (lf 123709085573265) (lf 9445872513899808129212)) (node (node (lf 103914386186381) (lf 1867971) (lf 103914386186381) (lf 103914386186381)) (lf 12819325083) (lf 68725987057755) (lf 3227941))))) (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (node (lf 121508719730829) (lf 2031683) (lf 121508719730829) (lf 121508719730829)) (lf 1548349) (lf 53332555767885)) (node (node (lf 92919001391241) (lf 3514795) (lf 92919001391241) (lf 92919001391241)) (lf 123705863954577) (lf 864796144299327662) (lf 9445746397716005191888)) (node (node (lf 15944596496403) (lf 10201423896) (lf 15944596496403) (lf 15944596496403)) (lf 385069) (lf 1925325) (lf 2056437)) (node (node (lf 118209782210711) (lf 16912449571) (lf 118209782210711) (lf 118209782210711)) (lf 106114751733905) (lf 123159329734800) (lf 210014908956734))) (node (node (node (lf 1089541) (lf 3391803) (lf 1089541) (lf 1089541)) (node (lf 122606352326811) (lf 15772336214) (lf 122606352326811) (lf 122606352326811)) (lf 68723570745373) (lf 123709890863261)) (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (lf 319523) (lf 141300197744801) (lf 1099008066820014244)) (node (node (lf 83417800140907063963435012) (lf 15302098972) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4094042157) (lf 14027432133) (lf 16712114405)) (node (node (lf 119307817394327) (lf 100067638165556) (lf 119307817394327) (lf 119307817394327)) (lf 6863008549520194945170) (lf 1761367) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3539273) (lf 13221666949) (lf 13221666949)) (node (lf 8191210140077751713934) (lf 2031723) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 103915996946589) (lf 6376087583)) (node (node (lf 44533509398543) (lf 9663963152) (lf 44533509398543) (lf 44533509398543)) (lf 99517413499013) (lf 1614019) (lf 1958123)) (node (node (lf 17044108140563) (lf 123155906297886) (lf 17044108140563) (lf 17044108140563)) (lf 8707709976289488437388) (lf 5302181903) (lf 140754200477912)) (node (node (lf 102815008792731) (lf 12214501430) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 9076770979996205891734) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3408215) (lf 11208351879) (lf 11208351879)) (lf 53328528777233) (lf 4362592287) (lf 1843297)) (node (node (lf 7674638256168252833928) (lf 138548129792016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 127005875364007) (lf 127007486173319) (lf 7449731119)) (node (node (lf 84023517438318590189256710) (lf 1597475) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040452263) (lf 6510223439) (lf 14020088513050138345532)) (node (node (lf 51131384569883) (lf 12885778496) (lf 51131384569883) (lf 51131384569883)) (lf 1107989974220062870) (lf 8255135771) (lf 3440925)))) (node (node (node (node (lf 286739) (lf 3309867) (lf 286739) (lf 286739)) (node (lf 8117414157133615939724) (lf 14362001492) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 33539064504349) (lf 53332555702301)) (node (node (lf 756688309946753158) (lf 3342691) (lf 756688309946753158) (lf 756688309946753158)) (lf 123705863938201) (lf 35738356260897) (lf 9445746397715736690848)) (node (node (lf 46731190509587) (lf 86871887822876) (lf 46731190509587) (lf 46731190509587)) (lf 876591) (lf 1794243) (lf 2056439)) (node (node (lf 7896026205551422750854) (lf 12886278208) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1466419) (lf 5704933395) (lf 141304224751809))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 105014032031895) (lf 15436873824) (lf 105014032031895) (lf 105014032031895)) (lf 106115557187765) (lf 1008927827197264028)) (node (node (lf 25840603766799) (lf 3441021) (lf 25840603766799) (lf 25840603766799)) (lf 1368227) (lf 141300197630113) (lf 131407143297191)) (node (node (lf 99516071190675) (lf 16644276252) (lf 99516071190675) (lf 99516071190675)) (lf 7315234853) (lf 14832738501) (lf 16443547829)) (node (node (lf 7969714099905612644488) (lf 12080283700) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1387141674136125476) (lf 1540278906820018198) (lf 3416479))) (node (node (node (lf 1543577607) (lf 3260747) (lf 1543577607) (lf 1543577607)) (node (lf 35736342749213) (lf 16913465468) (lf 35736342749213) (lf 35736342749213)) (lf 7084401006900703232156) (lf 6375989279)) (node (node (lf 97316511015053) (lf 100065222246416) (lf 97316511015053) (lf 97316511015053)) (lf 6641602578041397330052) (lf 1613893) (lf 8389501005)) (node (node (lf 30238650343447) (lf 15771877406) (lf 30238650343447) (lf 30238650343447)) (lf 3288719375) (lf 14027448519) (lf 8389615707)) (node (node (lf 102815008776339) (lf 15436529718) (lf 102815008776339) (lf 102815008776339)) (lf 1396149973036711958) (lf 123709622509721) (lf 3326231))) (node (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (lf 53330676293657) (lf 34638307647519) (lf 1585320401457348640)) (node (node (lf 5570224147) (lf 10939990040) (lf 5570224147) (lf 5570224147)) (lf 8486285992611741450374) (lf 581701) (lf 7449976881)) (node (node (lf 118207768879251) (lf 14362001443) (lf 118207768879251) (lf 118207768879251)) (lf 8781505959783715618958) (lf 6510223437) (lf 141304224768189)) (node (node (lf 85837127663780156267462668) (lf 688195) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 4228341787) (lf 14967070931) (lf 3440927)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 34636831121431) (lf 876628) (lf 34636831121431) (lf 34636831121431)) (lf 35738221977629) (lf 68725718556701)) (node (node (lf 42333143965709) (lf 3359091) (lf 42333143965709) (lf 42333143965709)) (lf 106113677861009) (lf 1441187619047702560) (lf 15504023779)) (node (node (lf 46731190542357) (lf 98966515908636) (lf 46731190542357) (lf 46731190542357)) (lf 1532077) (lf 7315529805) (lf 2056419)) (node (node (lf 18143619751945) (lf 14362673238) (lf 18143619751945) (lf 18143619751945)) (lf 3959873587) (lf 14430134419) (lf 141304157634752))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 105014031999119) (lf 1884388) (lf 105014031999119) (lf 105014031999119)) (lf 139100906021045) (lf 53332690034719)) (node (node (lf 96217938927759) (lf 3383707) (lf 96217938927759) (lf 96217938927759)) (lf 29140078338053) (lf 9445602264933595480224) (lf 1108012517094375590)) (node (node (lf 99516071190661) (lf 11275583518) (lf 99516071190661) (lf 99516071190661)) (lf 12685025453) (lf 14832738445) (lf 16577781975)) (node (node (lf 972865490711117960) (lf 15436513332) (lf 972865490711117960) (lf 972865490711117960)) (lf 1387141674136010772) (lf 119311441748119) (lf 3547567))) (node (node (node (lf 2617368583) (lf 3359055) (lf 2617368583) (lf 2617368583)) (lf 53328528793625) (lf 35738356244535) (lf 123710025162959)) (node (node (lf 97316510998665) (lf 9664364560) (lf 97316510998665) (lf 97316510998665)) (lf 1368103) (lf 125358017388738) (lf 130307497500845)) (node (node (lf 47832447000599) (lf 1376419) (lf 47832447000599) (lf 47832447000599)) (lf 7449600047) (lf 14966972615) (lf 16980599003)) (node (node (lf 837756402579759250) (lf 138550679928886) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642841255) (lf 123159866687640) (lf 3473689))) (node (node (node (lf 1677795333) (lf 3178845) (lf 1677795333) (lf 1677795333)) (lf 88521357631641) (lf 96111964126363120197550110) (lf 123710025212065)) (node (node (lf 14161191059) (lf 105563317338136) (lf 14161191059) (lf 14161191059)) (lf 97318121824393) (lf 5436383241) (lf 892977)) (node (node (lf 100615582834823) (lf 1867811) (lf 100615582834823) (lf 100615582834823)) (lf 4362477613) (lf 6510223377) (lf 9445872513900345131228)) (node (node (lf 121506840682651) (lf 15033172035) (lf 121506840682651) (lf 121506840682651)) (lf 12685107355) (lf 9224371956933029675162) (lf 3293473)))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 86441664369572614550765582) (lf 123159664394326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723839311901) (lf 139103322218715)) (node (node (lf 112710479126669) (lf 3539315) (lf 112710479126669) (lf 112710479126669)) (lf 8265006124671624773784) (lf 106115691421857) (lf 1099008066820260004)) (node (node (lf 29139004465157) (lf 13087506460) (lf 29139004465157) (lf 29139004465157)) (lf 1925307) (lf 5167947789) (lf 1859763)) (node (node (lf 1261025489527685128) (lf 1376363) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12148170899) (lf 1531274456545771540) (lf 3187075))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (node (lf 8191075032088930599054) (lf 16913301628) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139101174472885) (lf 53332689936415)) (node (node (lf 113811198828687) (lf 3539327) (lf 113811198828687) (lf 113811198828687)) (lf 125905692598437) (lf 565315) (lf 909419)) (node (node (lf 810731505810817156) (lf 10603749406) (lf 810731505810817156) (lf 810731505810817156)) (lf 15906218149) (lf 7449747535) (lf 1153058410315284696)) (node (node (lf 10404224882845128286226) (lf 138550545711156) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1098981675319574676) (lf 122609976533143) (lf 3326223))) (node (node (node (lf 9597689991) (lf 3473749) (lf 9597689991) (lf 9597689991)) (lf 18143888220177) (lf 35738356211743) (lf 122609976598687)) (node (node (lf 7674566190327676371080) (lf 15436218384) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 127005338443943) (lf 5839118407) (lf 1135037413930401964)) (node (node (lf 47830836371463) (lf 12215148598) (lf 47830836371463) (lf 47830836371463)) (lf 11879702671) (lf 14966972559) (lf 2072701)) (node (node (lf 981886983952621714) (lf 117660629778496) (lf 981886983952621714) (lf 981886983952621714)) (lf 855784546461073558) (lf 6376104027) (lf 3244315))) (node (node (node (lf 92919001325703) (lf 3375457) (lf 92919001325703) (lf 92919001325703)) (lf 88521357598865) (lf 106115691372703) (lf 141302345474265)) (node (node (lf 12013756563) (lf 117657945423896) (lf 12013756563) (lf 12013756563)) (lf 792726454291169416) (lf 745551) (lf 1007667)) (node (node (lf 118208171532435) (lf 876579) (lf 118208171532435) (lf 118208171532435)) (lf 106114751783057) (lf 123709085556881) (lf 9335178535360133824700)) (node (node (lf 88521223348365) (lf 1884227) (lf 88521223348365) (lf 88521223348365)) (lf 16845889723) (lf 53332555816989) (lf 3309861))))) (node (node (node (node (node (lf 155655) (lf 3195179) (lf 155655) (lf 155655)) (node (lf 6936696433977169445004) (lf 2031811) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 35738222026805) (lf 68725987057749)) (node (node (lf 684626317392527492) (lf 3539297) (lf 684626317392527492) (lf 684626317392527492)) (lf 123708011454623) (lf 864796144299262110) (lf 8302034753247350751392)) (node (node (lf 29138736029715) (lf 15771828248) (lf 29138736029715) (lf 29138736029715)) (lf 483373) (lf 1695939) (lf 2007267)) (node (node (lf 118209782145159) (lf 16912769148) (lf 118209782145159) (lf 118209782145159)) (lf 864788446912544936) (lf 1728595) (lf 210014103650366))) (node (node (node (lf 872488965) (lf 3178813) (lf 872488965) (lf 872488965)) (node (lf 105014166282391) (lf 16644751446) (lf 105014166282391) (lf 105014166282391)) (lf 95507501207548606221221916) (lf 139103322218653)) (node (node (lf 918828892453732493) (lf 3375485) (lf 918828892453732493) (lf 918828892453732493)) (lf 417827) (lf 106115557105825) (lf 131407143526599)) (node (node (lf 83418980732527781374738436) (lf 15436316700) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7315267629) (lf 14832771277) (lf 16712114357)) (node (node (lf 119307280507017) (lf 105565196386356) (lf 119307280507017) (lf 119307280507017)) (lf 1482805) (lf 52232641372183) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 1318945) (lf 2031851) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 6376054863)) (node (node (lf 44531361882121) (lf 10939924496) (lf 44531361882121) (lf 44531361882121)) (lf 125906229502117) (lf 1630403) (lf 1925347)) (node (node (lf 30238247673875) (lf 15302115358) (lf 30238247673875) (lf 30238247673875)) (lf 1433647) (lf 7449862223) (lf 140754200461528)) (node (node (lf 120407194837147) (lf 117659958689846) (lf 120407194837147) (lf 120407194837147)) (lf 34638307680279) (lf 9076798002144061472918) (lf 3211543))) (node (node (node (lf 13355835527) (lf 3424599) (lf 13355835527) (lf 13355835527)) (lf 53330676293661) (lf 34638576148511) (lf 53332690051105)) (node (node (lf 1204243) (lf 85772107743256) (lf 1204243) (lf 1204243)) (lf 127005338427527) (lf 127008023044231) (lf 131407143362735)) (node (node (lf 84023517546408279781031942) (lf 1335363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819226767) (lf 663631) (lf 1711436585126035516)) (node (node (lf 51131384602653) (lf 15772155968) (lf 51131384602653) (lf 51131384602653)) (lf 9076653868811560468630) (lf 104576584825608357357961242) (lf 3490077)))) (node (node (node (node (lf 9518817198302440767492) (lf 3326251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8117414155484147122316) (lf 15033172052) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570860085) (lf 68725987057693)) (node (node (lf 756688309946753156) (lf 3285391) (lf 756688309946753156) (lf 756688309946753156)) (lf 106113677893777) (lf 35738356162593) (lf 9445746396616225063072)) (node (node (lf 46732801122323) (lf 10469269532) (lf 46732801122323) (lf 46732801122323)) (lf 483363) (lf 1053962173398220994) (lf 2023651)) (node (node (lf 1253401) (lf 1376323) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 6107619411) (lf 141304224555201))) (node (node (node (lf 2483200005) (lf 3375425) (lf 2483200005) (lf 2483200005)) (node (lf 122606218076311) (lf 15033262176) (lf 122606218076311) (lf 122606218076311)) (lf 106115557187741) (lf 1826911)) (node (node (lf 9961593105863934074886) (lf 3506557) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1466531) (lf 869299194305052832) (lf 1108016365720846534)) (node (node (lf 99516339626131) (lf 138548935098396) (lf 99516339626131) (lf 99516339626131)) (lf 7315365933) (lf 15906480325) (lf 16712130791)) (node (node (lf 972865490711134356) (lf 117659824472116) (lf 972865490711134356) (lf 972865490711134356)) (lf 1387141674136125460) (lf 1540282755446259734) (lf 3449251))) (node (node (node (lf 2617319431) (lf 3293515) (lf 2617319431) (lf 2617319431)) (lf 53328528793629) (lf 9298023808194401697964) (lf 105784551419033653416149022)) (node (node (lf 88520417992841) (lf 105562780467216) (lf 88520417992841) (lf 88520417992841)) (lf 8412526040113757855906) (lf 5704884293) (lf 8389500973)) (node (node (lf 47830836387863) (lf 16644292638) (lf 47830836387863) (lf 47830836387863)) (lf 7449485359) (lf 14966989007) (lf 8389615675)) (node (node (lf 120407194820755) (lf 12214689846) (lf 120407194820755) (lf 120407194820755)) (lf 1396146124410372118) (lf 136903762043033) (lf 3375385))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 53330676293649) (lf 4228309039) (lf 12986944728738600452128)) (node (node (lf 10134659219) (lf 11275534360) (lf 10134659219) (lf 10134659219)) (lf 8486322024707295297670) (lf 4765294601) (lf 909393)) (node (node (lf 87421443301511) (lf 14362632278) (lf 87421443301511) (lf 87421443301511)) (lf 1450033) (lf 5436448785) (lf 139105067180253)) (node (node (lf 85837127663781805736230924) (lf 1597524) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 8254873627) (lf 14967070875) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 52231030448159) (lf 1925204) (lf 52231030448159) (lf 52231030448159)) (lf 68723839311925) (lf 68725718491165)) (node (node (lf 9887797121270329483268) (lf 3391859) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 123705863905425) (lf 11806208975238779502624) (lf 8634112179769926238370)) (node (node (lf 29138736029701) (lf 100066027552796) (lf 29138736029701) (lf 29138736029701)) (lf 1433763) (lf 5436448781) (lf 2056403)) (node (node (lf 10330320810210796666888) (lf 15033761888) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3691405331) (lf 14698569875) (lf 141304157438144))) (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 122608365592727) (lf 1867883) (lf 122608365592727) (lf 122608365592727)) (lf 139100906021021) (lf 6510338135)) (node (node (lf 113810124972175) (lf 3408255) (lf 113810124972175) (lf 113810124972175)) (lf 1315075282931302404) (lf 1153027620231053472) (lf 1108016365720617126)) (node (node (lf 99516339626117) (lf 98966650126366) (lf 99516339626117) (lf 99516339626117)) (lf 15906250925) (lf 15906480269) (lf 16577781943)) (node (node (lf 1269787) (lf 12080472116) (lf 1269787) (lf 1269787)) (lf 99517816152213) (lf 122610110881991) (lf 3383707))) (node (node (node (lf 2617434119) (lf 3375445) (lf 2617434119) (lf 2617434119)) (lf 35736342749201) (lf 35738356244511) (lf 123710025162911)) (node (node (lf 114908697043081) (lf 117657408552976) (lf 114908697043081) (lf 114908697043081)) (lf 1324083581831888902) (lf 112163408068740) (lf 139104127393965)) (node (node (lf 47830836371475) (lf 12080021539) (lf 47830836371475) (lf 47830836371475)) (lf 7449468943) (lf 16040714439) (lf 16980598971)) (node (node (lf 981871590655615122) (lf 12885450816) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642841239) (lf 136354006220952) (lf 3490073))) (node (node (node (lf 1677860873) (lf 3277149) (lf 1677860873) (lf 1677860873)) (lf 88521357631633) (lf 106115691405495) (lf 123710025179345)) (node (node (lf 10403111059) (lf 10201096216) (lf 10403111059) (lf 10403111059)) (lf 97318121808009) (lf 565257) (lf 663601)) (node (node (lf 118207768879239) (lf 1867939) (lf 118207768879239) (lf 118207768879239)) (lf 4362477585) (lf 663569) (lf 9445872513900345131196)) (node (node (lf 86322065875085) (lf 15033983072) (lf 86322065875085) (lf 86322065875085)) (lf 16845873339) (lf 1810525) (lf 3326241)))) (node (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 86441664369572064459407374) (lf 15302574166) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 33538661785629) (lf 123709890977949)) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (lf 8265006124671490523280) (lf 141300197744829) (lf 1062975421309026468)) (node (node (lf 46731190509573) (lf 10469670940) (lf 46731190509573) (lf 46731190509573)) (lf 1053944579064430754) (lf 7315628109) (lf 1728691)) (node (node (lf 1261025489527668744) (lf 1925288) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12550856883) (lf 1531270608053633044) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3408201) (lf 11074117765) (lf 11074117765)) (node (lf 8191210140627843104918) (lf 1884267) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557073053) (lf 6510338079)) (node (node (lf 927837190414786694) (lf 83572547584016) (lf 927837190414786694) (lf 927837190414786694)) (lf 99517145063557) (lf 581699) (lf 876643)) (node (node (lf 810733704834072708) (lf 13087522846) (lf 810733704834072708) (lf 810733704834072708)) (lf 12684992653) (lf 5436465167) (lf 140754200477940)) (node (node (lf 10404369013426366930962) (lf 105565330604086) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1098977826827436180) (lf 9076798002144061571270) (lf 3457297))) (node (node (node (lf 10134560903) (lf 3490133) (lf 10134560903) (lf 10134560903)) (lf 35736342732825) (lf 4362592311) (lf 1008928926708973774)) (node (node (lf 7674638247921714299016) (lf 9664552976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 100616656707719) (lf 5839052807) (lf 1957999)) (node (node (lf 47832447049751) (lf 12885426211) (lf 47832447049751) (lf 47832447049751)) (lf 16040468655) (lf 16040714383) (lf 1711436586065690716)) (node (node (lf 1286173) (lf 123158187999296) (lf 1286173) (lf 1286173)) (lf 1107989974220161190) (lf 6241869851) (lf 3277083))) (node (node (node (lf 84122371432581) (lf 3408225) (lf 84122371432581) (lf 84122371432581)) (lf 106113677910169) (lf 106115691307167) (lf 123709890961569)) (node (node (lf 14161240211) (lf 123155503644696) (lf 14161240211) (lf 14161240211)) (lf 92919873962120) (lf 12175328519692063703106) (lf 679987)) (node (node (lf 118209782145171) (lf 1925155) (lf 118209782145171) (lf 118209782145171)) (lf 106114751766697) (lf 123159329751244) (lf 9445872510601273245884)) (node (node (lf 103914386137229) (lf 1884355) (lf 103914386137229) (lf 103914386137229)) (lf 12550824091) (lf 68725718605909) (lf 3211559))))) (node (node (node (node (node (lf 286727) (lf 3244331) (lf 286727) (lf 286727)) (node (lf 8117288054694580748428) (lf 16912449603) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738222026781) (lf 53332555767837)) (node (node (lf 756683911430455428) (lf 3228003) (lf 756683911430455428) (lf 756683911430455428)) (lf 88521223381137) (lf 860289795624386718) (lf 9445746397716005191840)) (node (node (lf 46730922074131) (lf 16644243480) (lf 46730922074131) (lf 46730922074131)) (lf 385059) (lf 1794255) (lf 2007251)) (node (node (lf 6715326495144419672198) (lf 12080971828) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 797232803100295312) (lf 5839167571) (lf 1720442135247568958))) (node (node (node (lf 1409359877) (lf 3277117) (lf 1409359877) (lf 1409359877)) (node (lf 122608365609119) (lf 138552827412566) (lf 122608365609119) (lf 122608365609119)) (lf 95509714830349899919622172) (lf 139103053652125)) (node (node (lf 918828892453707908) (lf 3391869) (lf 918828892453707908) (lf 918828892453707908)) (lf 811043) (lf 141300197728433) (lf 131407143526567)) (node (node (lf 83418980840616371454885892) (lf 10469859356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4094009381) (lf 15906513101) (lf 16980549861)) (node (node (lf 119307280490633) (lf 12080144436) (lf 119307280490633) (lf 119307280490633)) (lf 33538661834773) (lf 1540282755446358086) (lf 3326211))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 18144022470681) (lf 16912449643) (lf 18144022470681) (lf 18144022470681)) (lf 139100905971869) (lf 52232641437727)) (node (node (lf 26940249612297) (lf 11275468816) (lf 26940249612297) (lf 26940249612297)) (lf 125905692565637) (lf 1728707) (lf 2056427)) (node (node (lf 47830433718291) (lf 15436333086) (lf 47830433718291) (lf 47830433718291)) (lf 3288719399) (lf 7449731087) (lf 2056315)) (node (node (lf 102814874558611) (lf 123157516910646) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579116744491030) (lf 9076798001593970114710) (lf 3227927))) (node (node (node (lf 11208417415) (lf 3473751) (lf 11208417415) (lf 11208417415)) (lf 35736342700049) (lf 4228341815) (lf 1585320401457348688)) (node (node (lf 1543675923) (lf 86871619387416) (lf 1543675923) (lf 1543675923)) (lf 127005875298439) (lf 963883583311200390) (lf 131407344681134)) (node (node (lf 87421443301523) (lf 688163) (lf 87421443301523) (lf 87421443301523)) (lf 16040583343) (lf 6510223439) (lf 141304224768237)) (node (node (lf 85837127537679366701088780) (lf 16644571200) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 4228358203) (lf 14967087323) (lf 3522845)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 8117414157133615890572) (lf 1867860) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570860061) (lf 68725718556749)) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (lf 123705863938193) (lf 35738221944865) (lf 1859683)) (node (node (lf 15944596496389) (lf 10940022812) (lf 15944596496389) (lf 15944596496389)) (lf 10994736881380318609442) (lf 1679437) (lf 2023635)) (node (node (lf 13745439023113) (lf 1597608) (lf 13745439023113) (lf 13745439023113)) (lf 3959857203) (lf 5839151123) (lf 141303956119745))) (node (node (node (lf 4630683653) (lf 3408193) (lf 4630683653) (lf 4630683653)) (node (lf 105014032031887) (lf 16644833376) (lf 105014032031887) (lf 105014032031887)) (lf 139101174472891) (lf 53332690034775)) (node (node (lf 87420906365063) (lf 3539325) (lf 87420906365063) (lf 87420906365063)) (lf 1859747) (lf 1153027620231151792) (lf 1108016365720846502)) (node (node (lf 86321931657349) (lf 10603487262) (lf 86321931657349) (lf 86321931657349)) (lf 7315234829) (lf 13758931085) (lf 16712130775)) (node (node (lf 972861642219094152) (lf 123157382692916) (lf 972861642219094152) (lf 972861642219094152)) (lf 1387137825643986964) (lf 12617996332616565440534) (lf 3482023))) (node (node (node (lf 4764803079) (lf 3342667) (lf 4764803079) (lf 4764803079)) (lf 18144022437905) (lf 9298010295745849426076) (lf 123710025195735)) (node (node (lf 97317584773263) (lf 9664225296) (lf 97317584773263) (lf 97317584773263)) (lf 8412490009117514285188) (lf 5704818693) (lf 139104127590605)) (node (node (lf 30238247673863) (lf 138549069316126) (lf 30238247673863) (lf 30238247673863)) (lf 4228243495) (lf 16040730831) (lf 1007707)) (node (node (lf 120409073901723) (lf 15772074038) (lf 120409073901723) (lf 120409073901723)) (lf 1396149973036613654) (lf 136904298930329) (lf 3408153))) (node (node (node (lf 1122313) (lf 3440987) (lf 1122313) (lf 1122313)) (lf 87046200935750735069642768) (lf 4228309023) (lf 1585320401457250336)) (node (node (lf 10403094675) (lf 98966247473176) (lf 10403094675) (lf 10403094675)) (lf 97318121824421) (lf 581641) (lf 909361)) (node (node (lf 100615985504407) (lf 15033172003) (lf 100615985504407) (lf 100615985504407)) (lf 35737416622097) (lf 6510223437) (lf 141304224653533)) (node (node (lf 88521223397525) (lf 14362001475) (lf 88521223397525) (lf 88521223397525)) (lf 94905178124558541550665754) (lf 14698569883) (lf 3522847)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 86441664369572614550798358) (lf 2031700) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 35738221912093) (lf 105181121531399715726917660)) (node (node (lf 86321394720901) (lf 3424627) (lf 86321394720901) (lf 86321394720901)) (lf 123708011454617) (lf 1441187619047604256) (lf 130307497435301)) (node (node (lf 46730922074117) (lf 105563585773596) (lf 46730922074117) (lf 46730922074117)) (lf 1532079) (lf 6241755205) (lf 2056371)) (node (node (lf 1261025489527685140) (lf 1867944) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12282405043) (lf 981902380672499858) (lf 141303889002688))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 122608365592719) (lf 1925348) (lf 122608365592719) (lf 122608365592719)) (lf 106115557138605) (lf 53332690001951)) (node (node (lf 96217938911367) (lf 3441023) (lf 96217938911367) (lf 96217938911367)) (lf 99517413531813) (lf 1153027620096835744) (lf 9076870067985174806694)) (node (node (lf 702645114753925252) (lf 100066161770526) (lf 702645114753925252) (lf 702645114753925252)) (lf 12684992677) (lf 8707854109071898083468) (lf 16577650871)) (node (node (lf 32437673631771) (lf 15772057652) (lf 32437673631771) (lf 32437673631771)) (lf 846776247694688404) (lf 119311441649815) (lf 3178765))) (node (node (node (lf 4764917767) (lf 3391829) (lf 4764917767) (lf 4764917767)) (lf 53328528793617) (lf 4362592315) (lf 123710025097375)) (node (node (lf 97317584773257) (lf 123154966773776) (lf 97317584773257) (lf 97317584773257)) (lf 100617059377319) (lf 125357547602052) (lf 1135037413930598604)) (node (node (lf 47832446984211) (lf 12080930868) (lf 47832446984211) (lf 47832446984211)) (lf 11879702695) (lf 13893165199) (lf 16846119099)) (node (node (lf 981886983952629915) (lf 13087801408) (lf 981886983952629915) (lf 981886983952629915)) (lf 100617327796375) (lf 136354476007576) (lf 3522841))) (node (node (node (lf 84122371432583) (lf 3211615) (lf 84122371432583) (lf 84122371432583)) (lf 106113677910173) (lf 106115691405471) (lf 141302345490649)) (node (node (lf 12013723795) (lf 13087473688) (lf 12013723795) (lf 12013723795)) (lf 792726454291169416) (lf 1477224662940811272) (lf 1657385143260282928)) (node (node (lf 118209782161559) (lf 1884195) (lf 118209782161559) (lf 118209782161559)) (lf 106114751783081) (lf 6510223377) (lf 9445872513900345000124)) (node (node (lf 103914386186389) (lf 1867843) (lf 103914386186389) (lf 103914386186389)) (lf 12819325107) (lf 53332555817045) (lf 3178789)))) (node (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 88521357615255) (lf 15436791894) (lf 88521357615255) (lf 88521357615255)) (lf 68723570810925) (lf 139103053766813)) (node (node (lf 95118293049477) (lf 3449251) (lf 95118293049477) (lf 95118293049477)) (lf 1335331) (lf 106115691323553) (lf 1099004218327990436)) (node (node (lf 46732801187861) (lf 117658213859356) (lf 46732801187861) (lf 46732801187861)) (lf 1417261) (lf 7315496973) (lf 9224480056518695862450)) (node (node (lf 84122774184073) (lf 2031784) (lf 84122774184073) (lf 84122774184073)) (lf 12282388627) (lf 12544200348022960848916) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3424585) (lf 13221601413) (lf 13221601413)) (node (lf 8191210140627843104910) (lf 2031846) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139101174472877) (lf 6376087639)) (node (node (lf 927837191354310790) (lf 85771570872336) (lf 927837191354310790) (lf 927837191354310790)) (lf 125906229469349) (lf 680003) (lf 1007723)) (node (node (lf 810733705035423876) (lf 10603888670) (lf 810733705035423876) (lf 810733705035423876)) (lf 15906349229) (lf 6375989319) (lf 1153058410315284696)) (node (node (lf 10404369013426501148690) (lf 12214362166) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9002857884217955877012) (lf 8191327264458147414166) (lf 3178773))) (node (node (node (lf 11208302727) (lf 3539285) (lf 11208302727) (lf 11208302727)) (lf 53328528777241) (lf 35738356146207) (lf 1008928926708908190)) (node (node (lf 7674638256168252850316) (lf 15771762704) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 127005875314855) (lf 12027664488512300269574) (lf 909391)) (node (node (lf 47832446984199) (lf 12886237248) (lf 47832446984199) (lf 47832446984199)) (lf 12819226791) (lf 8781650092566125265038) (lf 1711436586065690684)) (node (node (lf 33537051025429) (lf 15302393920) (lf 33537051025429) (lf 33537051025429)) (lf 1107989974220161174) (lf 6376087635) (lf 3293467))) (node (node (node (lf 92918464454789) (lf 3440993) (lf 92918464454789) (lf 92918464454789)) (lf 123705863954585) (lf 105015911309471) (lf 141302345441489)) (node (node (lf 7748434236364146507923) (lf 15302066200) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 96768366002312) (lf 1695949) (lf 1666398938913718322)) (node (node (lf 100615985488007) (lf 2031651) (lf 100615985488007) (lf 100615985488007)) (lf 97318390276241) (lf 114912791199888) (lf 210014909087838)) (node (node (lf 121506572181645) (lf 876611) (lf 121506572181645) (lf 121506572181645)) (lf 16845856923) (lf 51133398294557) (lf 3309863))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2936125845b0925 0xf6e1ed871107c5 0xf8e3e8889f10fd 0xede1db87090781) (w 0x293e09a82c30886 0xeda528c39707bd 0x295609a8a53857a 0x11bc52bc7490f05)) (q (w 0x296e2c385a894b3 0x29763ae86f90b31 0x157a52fc6f90f05 0x76c32b824100d2) (w 0x298618b835906ba 0x1de63be87030ef1 0xe343bec1190759 0x299621c83ba94c7))) (q (q (w 0x2062533c8b310c1 0x29ae3e68a699166 0x29b61c681970796 0x18f452c4a6f8232) (w 0x29ce45488a694e3 0x29de3ae8a7590fa 0x1c143514a798cd6 0x1fdc15a469d8d3a)) (q (w 0x1a8e00687990f36 0x29ee388871b0d5d 0x76a53ec153032d 0x29fe103820f07e6) (w 0xf2a540ca670f99 0x207c541c7830df6 0x21a43d687b1116e 0x19442864a8590ca)))) (q (q (q (w 0x1bf42d44a878cae 0x2a2e1c683ca9513 0xe7c2414a8d82ba 0x161c2cd4a8f8742) (w 0x4ac09980209523 0x170439984e89527 0x22cc4584a958b7e 0x1e0c54cc8a5152f)) (q (w 0x1d243248a9b8ec2 0x7040968204953b 0x59c0b68020953f 0x16aa551c0971543) (w 0x2a9e2c38aa582ba 0x5743248a850b51 0x1c3c2e24aa98b0e 0x4441d645bf8b7e))) (q (q (w 0xe7c1ce81d88b8b 0x1ed445887849557 0x1e2c3c489dc955b 0x28c43c789e8955f) (w 0x1c2c3b94ab1955e 0x11dc23e831c9567 0x2ade13e81b0956b 0x215255cc2bf05f9)) (q (w 0x279a55dc8611166 0x2af6517894d050a 0x2afe409889f0fc5 0x20ba1d4c3a903da) (w 0x1c043a14ac19152 0x228c42347458e8a 0xa5c13e89429587 0x2b1e459887a958b))))) (q (q (q (q (w 0x2b2e3378ac99162 0x1bfa566cabb0b39 0x1cea567c7b51126 0x227c4094ad18e42) (w 0x1eac43e866c95a7 0x2b5e43d866e95ab 0x215a56cca69101d 0x2b7643e8adb9152)) (q (w 0x169c563cac710c1 0x2b86556887a95bf 0x20d4571c8831101 0x2042573c66f15cb) (w 0xfb40df4ae99582 0x2b5442b43ed8bc6 0x2b563a4877e8bc7 0x1f8c575c89f10b1))) (q (q (w 0xeba576c1ed0b3e 0x2bbe42e87b1102a 0x1dfa578c6550b81 0x2bd62d38af38df2) (w 0x1eac57bc87d0ce1 0x2b2c3c14af990ae 0x2bf63a4878095f7 0xadc15f8a370639)) (q (w 0x1d02580c2a915ff 0x11743c14b038e5e 0x20b2583c749160b 0x228c3ec4b099166) (w 0x1ed441684968fb3 0xa244854b0b9162 0x2c3e3e28160961b 0x2c462f085dd0cd9)))) (q (q (q (w 0xf24589ca691059 0x9cc11c4b15892e 0x2c6638883ba962f 0x125a58dc37d0639) (w 0x9cc11d4b1d88ba 0x2c8629a877a963f 0xeba591c8190791 0x1c844dd4b25871a)) (q (w 0x1cc43a04b278e4a 0x17ec30584fc9653 0x1f963d887e49657 0x2132596c721142d) (w 0xc3c27e880b10f2 0x2cc6397873e965f 0x2cce39487211371 0x1cfa59ac2dd07c1))) (q (q (w 0xe6c1dd4b378e62 0x150c2a38af49673 0x151e15b83b68a87 0x1ca457ac43b0eed) (w 0xc3c3d4880c9677 0x169a59ec84f101b 0xb741ed4b3f94be 0x111c39487769683)) (q (w 0x2d163aa831c9687 0x1f1a5a3cae7092d 0x9cc49947c7913a 0x2d2e1cb83ba9693) (w 0x22043d88835092d 0x1f2e3d487ca9103 0x20425a6c3310639 0x28140104b4f9152)))))) (q (q (q (q (q (w 0x1c1c3bb4a059302 0x2174441881496a3 0xe34577859c96a7 0xb7c39a86b496ab) (w 0x2d6622383ba96af 0x22c25adc2d707b5 0x2c2c3c24b5d9612 0x2d8657c85a096bf)) (q (w 0xc741be82b70601 0x2d96441885c96c7 0x1dda5b3cb530b39 0x9cc4a146798cf2) (w 0xaac17e4b698516 0xcd418e4b6b8552 0x2dbe23e847716db 0x1e0a5b8c6550b7d))) (q (q (w 0x1c741f04b738e9e 0x1bec3c14b758e1e 0x2de63a985f296ef 0x16725bdc61f0a19) (w 0x202c1874b7d8dfa 0x2dfe17082fe9017 0x17ca5c0c6251685 0x1e125c1c5950392)) (q (w 0x297c2d44b858dba 0x1ed443088b1170f 0xbfa5c4c66f10f6 0x4c40d94b8b86ee) (w 0x24f40104b8d8512 0x5c40ba816b1262 0x27c455089409263 0x7b2498c93112da)))) (q (q (q (w 0x2a8449f493d8c1a 0xf82550c9ed12d2 0xab44ad8b8f8e6e 0x1ca45ac4b918556) (w 0x18d45c44b59872e 0xa2422084b69713 0x2e5658984929727 0xeb45cbcad31155)) (q (w 0x44430684210ec2 0x2e6e5cb87609733 0x20bc5cec45d0925 0xe341d688110f56) (w 0x2e863068760973f 0x104c513878b13b5 0x1d243b04ba38842 0x293458983c6974b))) (q (q (w 0x29a445243c788b6 0x1d2422e87610792 0x2a543168b04949b 0xf3c1e481410df6) (w 0x20b43da88191162 0x2a6a54ac45d092e 0x11741e44a9b8e92 0x2ea63da8819174f)) (q (w 0x18145074bab901e 0xd5c2564bad8ec2 0x4a40104baf86be 0x2e541e44bb1825e) (w 0x1a6c47f4b9588ba 0xe345ca4bb38d92 0x229a5dac2650826 0x2ee62498bb79582))))) (q (q (q (q (w 0x10845d782891239 0x4bc0d94bbb8806 0x2efe29686da977b 0x154c32ec5ed0cb9) (w 0x20b25e0c2410472 0x1c7a5d4cb1d1752 0x1ecc4574bc38eae 0x18345cd83aa978b)) (q (w 0x18d42d34bc78842 0x2f2e3da88611793 0x239a5e6c6fd0759 0x9644734bcf8486) (w 0x22dc4348b3e97a3 0x207440f87ad0f62 0x2cfe22e86350792 0x22dc5e9c89f10c9))) (q (q (w 0x1bf458285a717ab 0x2cfe31a8b3f0df6 0x1d7a5ebc72d0e81 0x20725e2c821178a) (w 0x2f6645b881d913e 0x1e7a5edc7830792 0x344038bdd913a 0x1a7c19d86da97bf)) (q (w 0xcec1804be18d32 0x1c7a5f1c6db066a 0x111418e4be58eb2 0x2f9e1dd84338866) (w 0x13f40068bdd1091 0xf7c1fd875897bb 0x199a5f4c39f0e3e 0x229c3b04a7794ee)))) (q (q (q (w 0x29d43b04beb8f56 0x1d7a5f7c67117db 0xe341d54bf1914a 0x2fd61cb83bc97e7) (w 0x23fa5fbcbcb10a9 0x22a441e4bf98e46 0x2fe43a04bfb90ae 0x1cb42d185d317fb)) (q (w 0x1ed45914bff8cc6 0x71430f85f29647 0x96447288e71803 0x239a601c75304ca) (w 0x18f42f988e5038a 0x19c433785f50c0e 0x3014591887a980b 0xb7c478845d1806))) (q (q (w 0x1d4c38f838b11da 0x1cb4262850d0b22 0x23e448286a905a6 0x1c845ff88fb09c2) (w 0x2c8e2b8878b11e6 0x1d02601c6cf0d35 0x3016390872d0b62 0xe84603c7550e3d)) (q (w 0xaec010831d1813 0x1b3c34c869b09a2 0x30361c683c89817 0x131416d8c0b11fd) (w 0x241403582ab0e5a 0x902607c6a90e42 0x303c4764c11848a 0x2ffc47d8b23180a))))))) (q (q (q (q (q (q (w 0x301613a82409647 0x303e21a84490639 0x189c5bd4c13841e 0x1b54021853696f7) (w 0x3bc286831d0042 0x83c10581c50386 0x2e0a60acb7b181e 0x25c28680210ea6)) (q (w 0x305e5bd8c150136 0xc7401080410685 0x83c105875501de 0x149c29480d10ef6) (w 0x2fc6078c170afa 0x2dec1558361017a 0x305e564878281a3 0x2bee231863d15f5))) (q (q (w 0x90411d83f90905 0x1e9e3d487a69833 0xc0434f8335177d 0x2d823d4c2bf0d36) (w 0x3fc2568101048a 0xfec1ff83f50f2a 0x16c42db83a10e3e 0xb043a08bbf8042)) (q (w 0x14b418e869f05de 0x198c2628be30da6 0xc7260dc06b0556 0xaec1608741177e) (w 0x131460d869b05de 0x241403582ab0cc6 0x23fc47c89090c0a 0x1be45d9875c977f)))) (q (q (q (w 0x1eac42b88a70b32 0x1bc17884f7107a 0x242430284d9177e 0x91457b4bb391f2) (w 0x1e5445384ad0f56 0x1d1c1fd83f50eba 0x842d883a10e3e 0xb043648741063a)) (q (w 0x1a7c34c82ef0576 0x2fe45d984cb11fe 0x1ac1558663098a 0x23e44848605120a) (w 0x1aa439682db0ae2 0xcdc18e4af791f6 0x29441de83bb08fe 0xe7438f4bb3872e))) (q (q (w 0x198c2448794977f 0x22e457186669837 0x23b260eca710c7a 0x2bde5ff8b2315ee) (w 0x1e52591ca671149 0x1ba43bf4bff8cc6 0x229445b86670eba 0x21943da87ad10f6)) (q (w 0x220c4344c1f90c2 0x2ce2611c81f1843 0x29540108b39825a 0x309e0968b58984b) (w 0x295a614c39d0639 0x22dc33587610916 0x1eb4615c87b114a 0x169c43088650f6a))))) (q (q (q (q (w 0x219630287490b0e 0x2ff2616c45d1819 0x1cb426284e70b6a 0x2bde57b855300d6) (w 0x1c7a5fec45d17b5 0x47c2cd4c2f8ea6 0x1b5418e4c318c0e 0x1ddc3a987550a1a)) (q (w 0x30ce5bd8c0f0ef2 0x2f6a61ac7250e79 0x30de3a4863d08de 0x19c261cc5710cdd) (w 0x1cb439e4a7594ea 0x2bde5fc8af71877 0x19aa61ecae50925 0x2b743354adf95be))) (q (q (w 0x3106391873a987f 0x169a621c4030965 0x2ba42494c458b0e 0x19c2624c3ad188f) (w 0x31361358c4b8ae2 0x1d7a627cbed0cd5 0x10545ca4c51976e 0xf32629c38d04d6)) (q (w 0x315e2d68c559846 0x316631a8153071a 0x1d7a62dc6cd0ebd 0x9d411e4c5d8dd6) (w 0x1f5e3d987d698bf 0x12dc25a843d1569 0x10b42584c6184ee 0x31841be831d156a)))) (q (q (q (w 0x15dc3374c6384ee 0x319e3918a0e98cb 0x244a634c72d0e7a 0x1c8c39e4c6b8226) (w 0x31be39689b118db 0x1684638caeb1155 0x1b242658c738eba 0x166a63ac69b0d3e)) (q (w 0x22ac42e87610df2 0x204c40a87ad0f62 0x314e62989c898ef 0x27241e6814f0d45) (w 0xebc20f82a10062 0x12ec37e858b075a 0x204c42c85a10b36 0x22ac3da87ad1032))) (q (q (w 0x248a63cc119114a 0x277c4a28a3718c6 0x1e843cf800c98c7 0xe3461b8c6298f7) (w 0x108462982db0556 0xb4c16f8c790ec2 0xb7c4e487490c0a 0x318e2018a6298a7)) (q (w 0x31bc61d872318a5 0x31d2629c72d186a 0x21642cd4c798e46 0xeb445586fd0f5a) (w 0x1a6263ecc770ec2 0x2fec27b4c7f8e46 0x2fdc2cd4bfb8b42 0x1cb46364c818b0e)))))) (q (q (q (q (q (w 0x321614684b69907 0x215c1d786fd0b35 0x31b44cb4c879022 0x2bdc6348c530e5a) (w 0x31a6189875898a7 0x174a644c1c30479 0x18f44a04c8b8cc6 0x16445e14c8d8c6a)) (q (w 0x46420a8c7c9787 0x132c34f89b0991f 0x146628c875c9923 0x19c2649c36d092d) (w 0x30a41ef44f189e2 0x265a64ac2ab05c6 0x2fa264bc9c905be 0x8426a85010a06))) (q (q (w 0x2fa663f869b008a 0x261a64cc3970771 0xfec38f4c9b8232 0xc7464a839d193b) (w 0x208264fc2e30556 0xe6c01048218f66 0x328e1dd8a551943 0x306a652c2db0639)) (q (w 0x329e6298c1b8eb6 0x31d25f4c72317d1 0x1b0464f833b1936 0x1c8c3a085b717d2) (w 0x1cb42628585132e 0x1d6c354806b0556 0x2fa264dc2df0e92 0x1c8c3a085b70b62)))) (q (q (q (w 0x1b244cb8be9898a 0x21643d688ab0eba 0xaac3968c9b0b32 0x1d243ad86a900d6) (w 0x16c464f4c9b85be 0x1d04360833b0b6e 0x325c3918c7f0d3e 0x1cb41e18c9b0996)) (q (w 0x82a64dc6050d52 0x24dc18e8ca98386 0x94c2018baf122a 0x19c41d8824504be) (w 0x14c429a85710dfa 0x268c08c8be10b36 0xac436082ab137a 0x31fc391869f0676))) (q (q (w 0x2c9608c8b249957 0x244c1b081c30639 0x91412f8241047a 0x1e5455a8c4b0556) (w 0x24d4656c2ab0cc6 0x21646558a71164a 0x1eb4458887d1026 0x229c45587b50f56)) (q (w 0xac419d875d114a 0x31fc34f86c10d92 0x1c8c30287490eb6 0x14b403f84d49027) (w 0xdf415d869b0602 0xc4413482e91192 0x26dc1558cad0ce2 0x63c1e64cab8ae2))))) (q (q (q (q (w 0x16642d084f70dfa 0x1eb440c8857107e 0x21f443f87b50f56 0x307449a8cab10f6) (w 0x136426289a50ae2 0x18143ad806b05a6 0x63e40984cb0e46 0x2c943d9c7b3102d)) (q (w 0x31e42d082b110be 0x18143a4818f0232 0x38a0c7c8130996 0x14bc46589890706) (w 0x914134806f0a46 0x1145b08bfb09aa 0x268c08c8c790ae2 0x204c265818f137a))) (q (q (w 0x1c8c3a085b50b6e 0x18143a484d9098a 0x12fc26086fe831f 0x205e2b88bfa9027) (w 0x204c00680290062 0xc3c40387a10f3e 0x53c0a286b90542 0xf343ae8b2508da)) (q (w 0x224c45588150792 0x1ed43d687b11032 0xe3442a885910ba 0x1d2463e840d083e) (w 0x12b23cfc6050232 0x9a422888d90706 0x1f3c40d819d0792 0x11b431c8bda8f43)))) (q (q (q (w 0x200c422830f09fa 0xf340c886708f63 0x1eac40d887d0f42 0x1e6c3fb82b5190e) (w 0x15c45d782e90f62 0x28d4491894504ee 0x162426784cd12e6 0x1e7c2d0859b0976)) (q (w 0x2e6403582ab09b2 0x100c169838d186e 0x1d2463e840d083e 0xc3a3cfc6050232) (w 0x1e7c4ef47a197be 0x326c0c789b11392 0x314c57b86a90e5a 0x14b426a418f994e))) (q (q (w 0x1ea434d869f0072 0xba23cfc725057e 0x1c7c3ac831717d2 0x13542c9839b0a02) (w 0x31fc34d80450042 0x1c8c03582ab098a 0x1d642808be08f63 0x1d6c15582e9062e)) (q (w 0x5f464f48138e46 0x164c1cd871f1026 0x1a7c16282c90042 0x204e39182ab0e5a) (w 0x2fd417483110db5 0x1a5c29685a10202 0x1eb442c88130996 0x1b243cf875d1156)))))))) (q (q (q (q (q (q (q (w 0x1ac15584c50d82 0x1c8c302875b0d52 0x1ec2409c18f0e92 0x11415f84d50a06) (w 0x63c4098c7f0d36 0x1d6c354872d098a 0x132c34f47b18e46 0x20fe63b83ac9027)) (q (w 0x105408c88598df6 0x201c187485d991e 0x1d74638859a900f 0x166c37c875c9127) (w 0x13f25efc855114a 0x10e46124be99092 0x321e14080bc98f3 0x3bc23b8243095a))) (q (q (w 0xee41dd8b0105de 0xd45b14b018736 0xaf41dc83b70732 0x2eb42018b010042) (w 0x19c443e87ab114e 0x30744a2892304be 0x1d243028a370ae2 0x198c3ad879518f2)) (q (w 0xc72580c2ab0e4a 0x2c044e44b638856 0x16dc4cb82df05b6 0x63c39287410b6a) (w 0x2bdc035872d098a 0x63e3d88c5309c2 0x110e22184310639 0xaf465047b19946)))) (q (q (q (w 0x1d92580c3c10776 0x1be43b04bb7976e 0x215c453859918f3 0x22444474c8f8f56) (w 0x135401c8be2911f 0x1c8c34d869f0a5a 0xc742c98c089937 0x302616082bb0042)) (q (w 0x1f3a650c60716c1 0x30ea651c8111152 0x2df41d74ca78e42 0x1eac655c81110ae) (w 0x14bc04480dc995b 0x31fa657c0450a46 0x70414e4cb18996 0xa760228caf0042))) (q (q (w 0xb34657c0410775 0x90c14e8c7f059e 0x2bec28689330482 0x1d1c3b3876b0ea6) (w 0x1e2c39086630e3e 0x3014499429d933a 0x181c31e88c71222 0x125c338866f06ea)) (q (w 0x20643da882d10f6 0x117414e838b0792 0xc441b0835f06ae 0xb4c15582e91312) (w 0x301601b8088853b 0x205a659c2c7132d 0x244426586070226 0x12142868c150a6e))))) (q (q (q (q (w 0x1c7c1ef87690ea6 0x1d46598021073e 0x131406c8581118e 0xc4c4ce866309b2) (w 0x205e19d83390662 0x305609f82c5132d 0x132c24b8ac11955 0x231c4c3853706ea)) (q (w 0x305413a8c270b02 0x88428680ff0202 0x1da43a98451090a 0x841cf871f07be) (w 0x26741588663098a 0x88619d83390626 0x2fc1178c1501fd 0xe7c40b83df01a2))) (q (q (w 0x327c65980210442 0x9ac4ce829d05c6 0x1e2c15586631316 0x16c42b88c050b6a) (w 0x1c8439687410b6e 0x1aa457b84e1194e 0xeea110c4c500d6 0x301c18e429d866e)) (q (w 0x2c9219bc2b70736 0x26c464b838d1756 0x31fa3b4c9df05a6 0x302428186c109aa) (w 0x1b1c38f48178e42 0x205c3b4839b066e 0xaac39684c50042 0xac439086a900d6)))) (q (q (q (w 0xb043b4481785b6 0x16c41108817057a 0xac4653878b0e82 0x8863908af70e5a) (w 0x29ba3b4c119075d 0x1cf240bc14b08de 0x30163908bab8f16 0x301e1dc876b0e3d)) (q (w 0x11145ca89cf0639 0x302616982ab0806 0x10c34f8ba91391 0xaac2628c091602) (w 0x233260ac06b05a6 0x279403a831d06fe 0x1bc180836d182a 0x204c4ef4c278556))) (q (q (w 0x32ae2b884f71027 0x2c041b680350601 0x21046558c09182a 0x309c0ce87d30f5e) (w 0x1ac15584d9098a 0x10c34f89de982b 0x279418e84451602 0x4045804c27898a)) (q (w 0x13146138c09182a 0xc72604c06b0556 0x97c4f28917149e 0xe640108c0904d6) (w 0x1314603838b0736 0x3062527c06b0556 0x245c49c80d181a2 0x9ac12f825313ca)))))) (q (q (q (q (q (w 0x2102604c663048a 0x32ac3e98c159122 0x9d40684c27833a 0x90c067823c81a3) (w 0x1d5438f83fd07ee 0xc04466837f063a 0x24e4613806f00ea 0x26f44d288170232)) (q (w 0x3341804c2793ca 0x1a7c49140cd819e 0x19c427b86070996 0x1f443d6887f0ae2) (w 0x33e3e987af1082 0x6723d6c11918d5 0x8f2067c7ad019e 0x1d5438f83fd07ee))) (q (q (w 0x1bc180837f063a 0x2f406880cd019e 0x13140358c090cc6 0x90a066c4d90556) (w 0x1d5438f83fd07ee 0x210607d83a28f5f 0x23641bf809d0685 0x1dac3a9869b0a1a)) (q (w 0x90c420871f0ece 0x3343d78483063a 0x3361558a4f098a 0x33c60780990685) (w 0x1dae1bf830100de 0xc0422e836d1629 0x8403f89c90f5f 0x1d5438f838b0742)))) (q (q (q (w 0x1364262876b063a 0xdb45d48c968ed7 0x14d4293807f01ba 0xc4c1d086d90042) (w 0x2c561c582d30556 0x210436a85f30a19 0x1d9c38f8b15063a 0xaac262876b0ede)) (q (w 0x2fc16f86a905a6 0xc723b5c06b05b6 0x1b442f9871f07fa 0x1a6c286876f0ece) (w 0x1dac46c4b159816 0x302461380cd162a 0xb6c52784c500d6 0x136415586a905be))) (q (q (w 0x252c62f8928819b 0x2e5440b84131082 0x237c241871f071a 0xc6c36389cf136e) (w 0x302461382d3019a 0xb6c52784c500d6 0x136415586a905be 0x26dc1c68ba8819b)) (q (w 0xe344d8431b939e 0xc6c58a89c91752 0x302461380cd06ea 0x16d42db85b1149e) (w 0xaac26c84c50e82 0x1384354806b05a6 0x301416d82df0e42 0x132c5b040cd8e5a))))) (q (q (q (q (w 0xa8425d86a28637 0x203c42a87690b3a 0x53c40c83730f6a 0x29bc6068ba9028a) (w 0x1dae22e8119071a 0x2e9c46fc6fb1609 0x21ec3da88191162 0x205a458c26b0cde)) (q (w 0x884066492984a6 0x249c3d040cd95ee 0xdcc2028413121a 0x2e540a284bf06e2) (w 0xe34537876b1752 0x3284489476b88ba 0x1cc3b54a4f9922 0x1eb452780cf00e2))) (q (q (w 0x204c5b040cf8ae2 0x1dae2b889170c0e 0x245434f86070635 0x1eb43b580cf1392) (w 0x100c5ca40cf8ae2 0x26dc3ba838d0637 0x1b0436389cf13ca 0x16dc60480cf1866)) (q (w 0x33439d8c350b6a 0x131416f82db180a 0xb4c155872d09b2 0x2bdc27086a900d6) (w 0x231a066c2210e42 0x5041ba824104ea 0x11741c68a6f1752 0xdd41c58ba8819f)))) (q (q (q (w 0x9d40f788c7077e 0x83a3b5c2410486 0x231c13a8813812e 0x2a540108375026a) (w 0x1dac2db85b902f6 0x24cc0678987088e 0x131413588b10c7a 0x2dec390898b0ae2)) (q (w 0x215c2d040cf898a 0x1a7c43e84cb0f56 0x181c08989970ce2 0x16e62b8826b1222) (w 0x2dec3bd86d1132d 0x125a3b5c4c5133a 0x1a6c4cb49b79062 0x16c464f876b0ece))) (q (q (w 0x30cc39687410b6e 0xb8c60784c509c2 0xaac4ce86a90b72 0x18b4067476b8e42) (w 0x26241b0835f1162 0x16e44ce876b05d2 0x1aa403582d30556 0x262c2b8872109c2)) (q (w 0x336066822115ee 0x332067c075118d 0x336390872d1756 0x8860ce83e30ce1) (w 0x16722dcc6d10d35 0x1c843a0476b8996 0x9ac12f8916933b 0xf3c535819a939f))))))) (q (q (q (q (q (q (w 0x29ae56d87ce949f 0x1e663cd87990019 0x28ea3cdc929129d 0x29242628a958f3e) (w 0x8f46438242962b 0x8418e8ab50396 0x28ec64d82c10576 0xaac2628817129e)) (q (w 0x292427086a900d6 0x2dee4dd82db13a6 0x8455a81c10479 0x28ec64d82c10576) (w 0x97c129892d129e 0x131458a8b7b048a 0x2924354806b0556 0x1cb43a085b70b6a))) (q (q (w 0x1e5439e4b159342 0x2c56331872d162a 0x2c545bdc7231475 0x302623d84ac962b) (w 0x2c54605c2df1341 0x33657b818f019a 0xba20c7c6071901 0x299c4074b15975e)) (q (w 0x29f454085aa984f 0x2f22619c58702a6 0x174c3a04c5f8b0e 0x198c643c72d18d7) (w 0x19aa64bc0cd1923 0x2f2c43d4ca18c0e 0x315662a85aa9797 0x320264bcb7b192d)))) (q (q (q (w 0x26c2655c6050232 0x32d63928cb38e46 0x16b2432c63510c9 0x1c8c50e4cb78282) (w 0x32e465589b09973 0x32ae26c87250e46 0x32ee2cd8a6b032d 0x32f615082a50ed1)) (q (w 0x33464b8cab1921 0x1ec41744c9195ee 0x229c5d247b18556 0x2e7464bc82f0f56) (w 0x32fe3318c6a9957 0x199a660c2810959 0x7142864cc38dda 0x1f4644f87d0998b))) (q (q (w 0x33260cb8cc79062 0x2cfc48a4ccb892e 0x2b7e31a8ade999b 0x3343968721197d) (w 0x2b0442b40cd9922 0x2b0626284e690af 0x2182648c0730339 0xb7c4c84b099612)) (q (w 0x2cac2038b3c997f 0xdc42018c25123a 0x125c249867106e6 0x27ac4b3882d10f6) (w 0xaf40104b2b9426 0x2e9c1c58c07066e 0x18e459587b51032 0x15c44c888b105b6))))) (q (q (q (q (w 0x2cfc22e8a0b0b62 0xb4c15584d9098a 0x9ac50a86a900d6 0x334653878b13b2) (w 0x1c84396874115ee 0x1ed665f89c2866f 0x32fa19bc0cd066e 0x18f449f4b2b819a)) (q (w 0x234c45882db01a2 0xdd42b8891d1322 0x13842da85b70826 0xe345058b951752) (w 0x26ac59589c3167e 0x27641358741066e 0x1cb426c84c5142a 0x2bdc03582d30cc6))) (q (q (w 0x329c3c58721019a 0xc743b38bbe81a3 0xb6c2198b00866f 0x2f9a458c7210556) (w 0x2cae15582e9072e 0x16aa59ec46f1539 0x331c0cd4ba98dfa 0x28543cf8a0e977f)) (q (w 0x34435484c51322 0x31643da479f819a 0xb4c57b879f1356 0x6723dac0cd09b2) (w 0x9dc49f4be7822a 0x1e54256891d186e 0x1d1c1fa83fb1732 0xc742d883a10e3e)))) (q (q (q (w 0xbbc15d87410042 0x13143918c9b0582 0x285403582ab0cc6 0xb4c50c89c3071a) (w 0x264416f82db141e 0x26ac62987b51416 0x2bdc354872d1432 0x3363cf80d1019a)) (q (w 0xf3422881411781 0x155c27340d18792 0x1e7e04c80de85df 0x1ed61d686fb0ec1) (w 0x1eae3d58811114e 0x19ba408c47b1781 0x301e2d68af7958e 0x31a464f4c258c6a))) (q (q (w 0x264a629c7150d8e 0x70407f4c598c6a 0x90c13b8aaa98d3 0x22b440a87b49557) (w 0x2b9657286708f6b 0x2cfc4d182df130d 0x26ec4d6878b134a 0x1d042e684d905a6)) (q (w 0x326e0668b270e5a 0x327e4c98b3f1311 0x2cac171898b0b9a 0x1364169878b1162) (w 0x1d042e684e70a12 0x1ac1558a930e5a 0x2682458c4c5019a 0x22c435484c5152a)))))) (q (q (q (q (q (w 0x173427385091936 0x1ac262872d0e82 0x1cb439e8b27019a 0x3f42cb48b1964e) (w 0x317c2b88af6952b 0x2b7a595c6351386 0x32fe3038c9b84ca 0x26820c7c11f031d)) (q (w 0x17343a08ccf8e42 0x334606682df0e5a 0xcda669c07d01b5 0x4434d85b90b2e) (w 0xcde26984d5008a 0x4466ac5970e3d 0x1b4418e82cb073a 0x265c34c869f0ece))) (q (q (w 0xe941558c0b066e 0x333c28384ff05c6 0x334403584c509ce 0x1cb445882df0d52) (w 0xcdc667873c866f 0x1d0219bc2df0e5a 0x139c3908c0b8b9a 0x1cb419b85091492)) (q (w 0xcde066806b098a 0x15f25fec38d17f9 0x14a607080d90a52 0x334667c72d1815) (w 0x20c55180da99a3 0x33344658aa39832 0x964132826d126e 0xb4c59f8b2b048a)))) (q (q (q (w 0x122426284d90556 0x247c55188d49657 0x964132826d1282 0x20c0704aa38912) (w 0x125c1b6837511aa 0xa1c46a4aa39546 0x125c2098375123e 0x20b45518245172a)) (q (w 0x117461688191166 0xaac59589c5071a 0x139c2ab854b0aa6 0xb6c169806b098a) (w 0x334419b88b1019a 0xcdc26c82d3193e 0x11bc554481999a2 0xff40e38cd49547))) (q (q (w 0x1d1c3bd86d1063a 0x227444386910dfe 0x2ec410484fd1092 0x17dc3018245181e) (w 0x19bc4ef89170bea 0x21ec44c8c310cce 0x21a4459888310aa 0xe342c38c5f10c2)) (q (w 0x276431a82db0ae2 0x25744ea89e3137a 0x1cf43c589db1316 0x136439682ab1032) (w 0xcdc45880cd0d52 0x139c29c85070a12 0xcde03584c519a2 0x1a6c107833f0db5))))) (q (q (q (q (w 0x2ec426a8045007e 0x28ec496824517c2 0x215443d8c310cde 0x15c431488611166) (w 0x141c31a858718be 0x17342738a2709fe 0x131426c87411432 0x1ac1558a490cc6)) (q (w 0x181c57c8c309033 0x1cb440c48498b0e 0xcdc45880cd0d52 0xcdc3908b7a866f) (w 0x2ec413981ac866f 0x108408f883e9033 0x40412281ac907f 0x31540a08c8115be))) (q (q (w 0x18141c684d905a6 0x33450e87390b0e 0x342434c723066e 0x229c454881b05de) (w 0x9f403584c505a6 0x2ec417981b281a3 0x2eec256891d05d2 0x3445d684030842)) (q (w 0x276449f845104fa 0xb4c59f8c3717b6 0x1ac26284d90556 0xe3439c87230cc6) (w 0x34650586350e92 0x342177c0ef0475 0x34619b80cd10d2 0xba2179c38d186d)))) (q (q (q (w 0x8e41b080bd0106 0x22a445a878308a2 0x2eb401088a701de 0x248c0d68421006a) (w 0x2064391827d156e 0xaac262806b0e72 0x2ff439189de9033 0x18b43a482d31032)) (q (w 0x1ce438381710b82 0xe341698c369033 0x138440c8723128a 0xcdc066872d01a2) (w 0x20662b8866681a3 0x21a645388a910fa 0x34606887231391 0xeaa453c11f18f9))) (q (q (w 0x31dc1d848b1988e 0x10841268c4e9493 0xb7c39189969553 0xf4c66a40d181a2) (w 0x9cc58f8bc10382 0x10844534af9898a 0x155c6298af9123e 0x17344a084e70a0e)) (q (w 0x1ac262872d0e82 0x1d6c06686630d52 0x229e19b860501a2 0x21043ac8a950e3d) (w 0x13145e0823b07f2 0x2a5413e8bfe952b 0x288c27385070aae 0x1ac26282ab0b9a))))))))) (q (q (q (q (q (q (q (q (w 0x1d041d2875b0cc6 0x288c60589409447 0x1cb43168635114e 0x1d2406880cd0d52) (w 0x154c2734b2b866e 0x302c4a08a23167f 0x317a511c06b098a 0x2eb63028749183e)) (q (w 0x1d042a985cd09cd 0x2cac5d68a23114e 0x1ac26284d90e5a 0x1d2406880cd0d52) (w 0x20444ec48a7866e 0x1084627824504ca 0x314c57c891d0c1a 0x139c28385530aae))) (q (q (w 0x1cb43a0893f0b9a 0x198c354806b098a 0x34419b875b019a 0x27645da891c9023) (w 0x155c54a827d04e6 0x270c2e684e70a0e 0xb4c3a08a15127e 0x198c03584c50556)) (q (w 0x302c2734a23874a 0x288c2a9806b098a 0x334354872d1022 0xcdc3a480d10eb6) (w 0x302c5054811914e 0x1cb445388110c6a 0x2f92408c0d1019a 0x18d462b48a78746)))) (q (q (q (w 0x5c44e18a0b071a 0x1364169893f02de 0xff438f4a238282 0xfdc64e4a9587fe) (w 0x165c4538a95047e 0x18d45d648a782ce 0x25040b788a695f3 0x139c283855715f2)) (q (w 0x288c3a085cd0346 0x131426c872d0556 0x1d6c06686a900d6 0x204406883a5066e) (w 0x13142dd8b3e914f 0x139a511c06b0b77 0x229c284894b02e2 0x1ac26288111446))) (q (q (w 0x2eb44e14811819a 0x136416982f3138a 0xbce408863d066e 0x229e366841f0ebd) (w 0xcdc26c8bad1321 0xbcc16f88110c7a 0x302c17982df1326 0x34606880cd0e5a)) (q (w 0x21da179cbd30b4d 0x334a408c4fd1586 0xfcc2264877812e 0x252e1b080bc889b) (w 0x1d02511cc230b55 0x32cc3a04ac38e4a 0x1cb42e68b2b9586 0x76259fc0d1019a))))) (q (q (q (q (w 0x2eb6120823f02ce 0x13644d68af91355 0x34659f80d1066e 0x11ec24e8b0105d1) (w 0x1ac26282ab06be 0x10e45d787b09763 0x1ec62cb8a9503b2 0x31fc1cb8b1513bd)) (q (w 0x1b242658b010776 0x1d843ae85990806 0x91445988a510aa 0x1d245e48adf10c2) (w 0xaac54984d90b0e 0x181439284c500d6 0x9040b387b090c3 0x250413e8bb1047e))) (q (q (w 0xaac54989c5183a 0x1ec639284c500d6 0xeec58ac43716c5 0x15c43d8839705c6) (w 0x2a4c354886113b6 0x141c28487250556 0x34427385570aa6 0x2cfc26280cd0e5a)) (q (w 0x1ec619b860500d6 0x9f4612815d127d 0x270c1748baf048a 0x136458083bb072e) (w 0x131403582ab1526 0x30745d6893e90c3 0x2474171860d1386 0x10ac254849d063a)))) (q (q (q (w 0x15c443084370872 0xaac3d88a0b13b2 0x141c2848725066e 0x34427385570aa6) (w 0x1ac59f84c5019a 0x34460d833681a3 0x12243ad879481a3 0x18341318c4e89cf)) (q (w 0x247446986350e92 0x136457c8a1c8a13 0x1d0c3918a0f0b9a 0xcdc066872d0e7a) (w 0x2b641d640cd81a2 0x125c58983ce81a3 0x8f42ab8cc4866f 0x1d0e2628a870482))) (q (q (w 0x2b0a3d8c52d0d35 0x152c34248618b9e 0x44c12e8c32950f 0x2b6663885989527) (w 0x20fa580ccc90931 0x1b241a1483f8c26 0x19242318782967f 0x2eb60b783de96c7)) (q (w 0x2ec6210861318f9 0x2a445dacc710ec1 0x2eee210811f0c26 0x2c525f2c4e10ba5) (w 0x2ff625a84b106f6 0x2a42605c1131229 0x17245984c1b8c26 0x1c5c19883b89663)))))) (q (q (q (q (q (w 0x166a60fc3350eea 0x308e3098bb5976a 0x2cc0704c258e92 0x3156309859a98a7) (w 0x6de0db81b9165d 0x6e618883130909 0x315e39686930d65 0x31c6008800f0311)) (q (w 0x1c94640c78f1661 0x327e32985bc993b 0x32be1cb8caf1931 0x32ce52d8abb0b35) (w 0x3316216843d0639 0xc4c1cc82cf0771 0x1a403583e0999b 0x3b40208a0499a3))) (q (q (w 0x33561cb83bb1932 0x1aba66bc5550dcd 0x17c0d84cd98d26 0x6cc01b83bc99b7) (w 0x192452c4cdd8266 0x12dc23c8cc499bf 0x19543454ce1896a 0x33960bb8b9099c7)) (q (w 0x339e327861d0d0d 0x167a674c4d90d6d 0xd40d64ceb96a6 0x1c8c3a04ced8362) (w 0x12d2678c72d19df 0x2c5455a8cf386ae 0xe0455a4cf5886e 0xdaa67bc4b1096e)))) (q (q (q (w 0x33d455a837b0166 0x33d667b8437162a 0x1ddc67cc7170775 0x16642ce85f50202) (w 0xb4c26c86b299f7 0x33fe17183dc99fb 0x1002680c4750639 0x2f5452d4d038386)) (q (w 0x341e33e85c09a0b 0x342601a8037076d 0xba2685c1c30411 0x34361af83d900ce) (w 0x337a5a6c3591699 0x34160ae86491a0a 0x2d32687c0610d65 0x12dc1dd83c10732))) (q (q (w 0x344601c869e8783 0x344e382871b0771 0x1c6c1de4d158d36 0x149c3464d178e0a) (w 0x1e9e3d3800c9a33 0x7a40f68091036d 0x184c59e40918492 0x1a4c39986b2836f)) (q (w 0x347617383e09a37 0x90268fcd051299 0xfc42424d218166 0x2a762318a9c9a47) (w 0x349639582c90779 0xf82693c36307b9 0x34a61cb8a5106be 0x348a695c73514a1))))) (q (q (q (q (w 0xef2691ca511a52 0x3c0c5429d853a 0x30842d74d2d8022 0x184c54e4d2f9172) (w 0x20e441b4d318836 0x34ce1ab83da906f 0x16a269ac03d041d 0x19245b18d3797aa)) (q (w 0xcc41c24d398e92 0x34a45d98d229a77 0x2cda69ec3970776 0x1c7a59bc7250f1e) (w 0x161c6124d3f81e6 0x2ad425a4d418226 0x19c1ee4d43850a 0x33961e18ce49a8b))) (q (q (w 0x351e21f842f0639 0x113a6a4c11f18a9 0x12d2227c311062e 0x32ca699c4791a66) (w 0x1a4c51c4cb38b0e 0x35363a48bba9a97 0xbce45b864905e5 0x1fba612c11f1849)) (q (w 0x1d245b147ef9072 0x353c2318b0a9a9f 0x354638986a09617 0x1b043ba4d538ee6) (w 0x12c41dd83c10e2e 0x5744e543c18876 0xe6c0c54d55928e 0xce4167418b872e)))) (q (q (q (w 0x18c4a54d57807a 0x34361558d0c9297 0xe8a6abc2a91aad 0x1b1c3ac43a3855a) (w 0x13a626284e88d8f 0x134a34ac4c90d29 0x131c2cb44d38986 0x135626184d48b2f)) (q (w 0xba226bc4c309ad 0xaac17642e98556 0xbae15582ea85db 0x1b5a373c6c30dcd) (w 0x1b0436c46d78d82 0x1b6e36086da8db3 0xb2a167c2a9059d 0xaa416842cb8552))) (q (q (w 0xb3615482cc85a3 0x2fd23acc73114a1 0xff44204bf58e4a 0x35663988c349083) (w 0x335a5a6c2a91699 0x4c45324cd78d86 0xb5615182d49ab7 0x1a4226fc4bd09bd)) (q (w 0xa8415a46918d7a 0x300e3938c02856b 0x2eb22dcc7270b71 0xa1c43b4bad8e62) (w 0x354e3938d5290ef 0x3252222c445183d 0x1b045f14c1f8e6a 0x2ec608f8bb097c7))))))) (q (q (q (q (q (q (w 0x33323a1c2790e85 0xa0467b4c958632 0x150e3228542999b 0x33d2554c60d1551) (w 0xd6c5304cf58502 0x2ece6948bb294c3 0x33ea3d4c7250f51 0xa843514cf78e52)) (q (w 0x1e963d2800c8d47 0x323cec79d0019 0x200c187400d8f46 0x200e402830e8f47) (w 0xfba187c809061d 0x211427e43ef9046 0x202642384fc900b 0x13f2411c84b09f9))) (q (q (w 0x213c27e4845909a 0x1486428852089fb 0x17922a4c8530a91 0x21c42f2484790da) (w 0x179643785e49097 0x1a42426c8870d21 0x2224348484f9116 0x214644a86fe8d23)) (q (w 0x1bfa429c8970dfd 0x226437f486d9136 0x1fa645987e88dff 0x211a2a4c8b30a91) (w 0x22a41f748479166 0x2146454885087df 0x214a3dec8910f79 0x220c3ea4853913e)))) (q (q (q (w 0x1fb644187ec8fab 0x1f9a425c8831095 0x22843d147e79072 0x201645088048f47) (w 0x200a3cec8a30f39 0x228c40448039146 0x1f0644e87c09013 0x20ea3fcc89d0ff1)) (q (w 0x22744264839913a 0x36446800c9077 0x208a187c88d061d 0x21e43ef4823911a) (w 0x1fce43c87f28fbf 0x21123d2c8790f49 0x20ac3dd484590f2 0x1f8641587e08f77))) (q (q (w 0x1fd2400c82b1001 0x141401047f59056 0x131e26380208a0b 0x82261c4c30041) (w 0x12e4010482b92c6 0x131626280208973 0x82264c4c90041 0x263c010450b8a16)) (q (w 0x21be4fc8020909b 0x82438c9ed0041 0x2824010487993ae 0x221e4f880209107) (w 0x82444c9c10041 0x23dc010488b93fa 0x22464fa8020911b 0x8244ac9a90041))))) (q (q (q (q (w 0x246c010489791a2 0x7e00f850c8043 0x143200ac0150a19 0xabc34a401b8036) (w 0x1a5615688408a1b 0x12e2415c29f1055 0xabc26444b992ca 0x21063928cae8993)) (q (w 0x1a42427c2a7109d 0xa9c41d4691854e 0x21364a9884c9077 0x21c2437c97510dd) (w 0x257c43c487192d2 0x220e4c2888290f3 0x2222443c96d110d 0x25e4445488992b6))) (q (q (w 0x2236475888c9117 0x2252448c9711121 0x231444b489592ae 0x864878020912f) (w 0xf6a222c7290889 0x96457d4899983e 0x227600b8a609137 0x1e861c8838f0f41)) (q (w 0xef414e8037059d 0x6c00f8a04913f 0x130a450ca45002a 0x2812451c17302d2) (w 0xf2a454c17302d2 0x1aca459c45b02ba 0x234616f88c58e6a 0x22ec47bc8210795)))) (q (q (q (w 0x246e1ac8388921f 0x258e17e833105a1 0x16b42c784dd18f5 0x1904422498f8b52) (w 0xaf41de49a98c8e 0x275e39489c1872e 0x27b620a841b1225 0x116c1c680d11519)) (q (w 0x27c65428a5a81a3 0x34024fac2df0d5d 0x12dc258837b0702 0x27f623c84b493f3) (w 0x27e64fc8d4706f6 0x362504c6dd0f01 0xee2530c35906ca 0x32541cc8afb8082))) (q (q (w 0x11141ac831d183f 0xf061e084b70962 0x32561db8d57041d 0x2f762c5858917b9) (w 0x32be303811316c1 0x674535ca6b0b41 0x3406303811319f7 0xeb26aec62d0b8d)) (q (w 0x357e5a78adb16fa 0x1de43bb83351689 0x216642c8c7c968b 0xf0621d87290781) (w 0x307e1cc8c1f0775 0x31f61c0837b0639 0x82a6b0c14518f5 0x18c45b94d638c4e)))))) (q (q (q (q (q (w 0x159c2b784fc96e7 0x359e37887849acb 0x3002319c6330cd5 0x30063a986590b22) (w 0x35a62c9817b01fd 0x35ae09681c10736 0x26045228c7d11c1 0x59400687c89adb)) (q (w 0x35c631c84fc9adf 0x18c45b98ac90cd5 0xe541e54d738bee 0xf7a6bbc1451aeb) (w 0x19aa6bcc18308f6 0x35f62fb8d7b8c62 0x65a319c5f70c65 0x166a6bfc1070286))) (q (q (w 0x21ec56d8a9714be 0xf2a6c0c66b10fa 0xc3c4134d838dfa 0x17ec6bd44298852) (w 0x35ee19882ce8bf7 0x23364668275122d 0x3616237863d0f09 0x170432d86591141)) (q (w 0x362608187a49b0f 0x5400d801f10f1 0x363637d83c89b17 0x363e057809901b1) (w 0x1e0a2b7c56f0ce1 0x53c6b04d9188d2 0x364e0c189389ac3 0x365614682771181)))) (q (q (q (w 0x85a6cbc14b0795 0x2a5c5414d998fde 0x2a0e442887b1042 0x1814338466d8cda) (w 0x1afc3af8a469b37 0x20942124d9d8d72 0x367e35f875c884b 0x1d826d0c65b0b7d)) (q (w 0x368e207874d8e9a 0x36960bd81811409 0xd361a4834d0f01 0x369e25f84bb0b31) (w 0x36a635f86bb0f01 0xd241a38d8d0699 0x1f2e3e584fc868f 0xaac36183630865))) (q (q (w 0x363635c8d9e8d87 0x1d326cfc3230ec9 0x45c0ce474d8812 0x1ca421d8b4a9b57) (w 0x1ca421d8c989b5b 0x41c08186189b5f 0x2fa44118c7b10ea 0xefc38b87768207)) (q (w 0x1afc35d877e9b63 0x115c3a887829b67 0xd241a5821a9b6b 0xd2e3948db08693) (w 0x130a6d8c4030925 0xb8c1f24db7808a 0x41c075859a9b73 0x36ee31e866a81d7))))) (q (q (q (q (w 0x5400f801b10dd 0x367e1928d9e9b7b 0x29426dfc7d5032d 0xaa46db4a518e6e) (w 0xf9403585c69b6f 0x27964f28d8a9b83 0x125a6c5c6390f05 0x1f1c0b24dc388be)) (q (w 0x371e3a887809b8b 0x1e0a6e4c8370925 0x36d45974dcb9176 0x1f4441884929b6b) (w 0x373e663819c9b9b 0x3746313861f1141 0xf2a6e9c7550ef5 0x237e5348a9711be))) (q (q (w 0x29c26eac46d1015 0x2ee45d24dd797b2 0x326442082ce9773 0x1d246274dd98e4a) (w 0x37626edc63d189f 0x348e3ac8d230372 0x2112628cc510925 0x2fa26ecc6390c62)) (q (w 0x2c526eec6390c62 0x333467a8bfd06ce 0x18143354cf58502 0xab415483b89bbf) (w 0x378e6ee86689bc3 0x19ba6f2c4d90b8d 0x1aca6f3c19d07c6 0x234a6f4c5c70e32)))) (q (q (q (w 0x25a450a893f19ea 0xefc6ab82049bd7 0x20b453483ca9bdb 0x1b345db84989bdf) (w 0x117446f4bb78832 0x1ab41b182e89be3 0x1f444db4df38d66 0x37d656e85a0936f)) (q (w 0x2d7a286c6c50a19 0x166a6fbc4630c7a 0x37ee3358df995ba 0x131a57dcafb0775) (w 0x2b243bf4dfd8b26 0x1f9c0f44dff8cd6 0x380e05980de9c03 0x1b9a702c0af01b1))) (q (q (w 0xdbc6e14e078a9e 0x370e6d389ea86df 0x38260a5845b0795 0x382e169836d05fd) (w 0xf72706c63b0cdd 0x10543af4e0f85ae 0x16ee03485ba9c23 0x384e39785cd0e7d)) (q (w 0x37c0708033014d 0x32861328ca09c2b 0x2f270bc1310775 0x386611e823b06ca) (w 0x19e2568c78915a1 0x1cc456846798ce6 0x5c0434e1b8b9e 0x33b40d681b1027a)))))))) (q (q (q (q (q (q (q (w 0x387e5b2859e9c3b 0x13a2710c1770359 0x17042e1865300c2 0x172c0b88af09c47) (w 0x389e03e857e9c4b 0x16a2687c05f1a1d 0x19ac43d8e2994ce 0x18f43a48aa89c57)) (q (w 0x1d245f588b49553 0xd8c35582ea97d7 0x2cc11c4e2d80d6 0x1c843c5873e9c5f) (w 0x47c3038d809c63 0x5dc5ba85c29c67 0x12c45b787749c6b 0x376a5b7cc610882))) (q (q (w 0x154c2744ddb8c0a 0x1cbc2c985c30b82 0x6b402e81b29c6f 0x38ee0b881ac9c73) (w 0x30c253aca750ec9 0x21ec3334e3d95b6 0x390616783b69c7f 0x1aba424c2651091)) (q (w 0x19ba721c6ad019a 0x6a2722c2590c6e 0x31fa723c12f00fa 0xd9c6934e498d26) (w 0x392e1738c569a4f 0xe5c3988d450eb1 0x21ec37c8e289a8b 0x3182726c66f1136)))) (q (q (q (w 0x19aa216c42d18fa 0x1a4c7214c17982e 0x1b7c3bf4e4f8e5a 0x136c2a185489ca3) (w 0x150e54b8a670dbe 0x33322a4c7210e79 0x31f4256442d885a 0x11d45a64ccd8502)) (q (w 0x78c10b4e539932 0x27e614c89f89cab 0x126272bc1351a49 0x16aa6cfc4191b3e) (w 0x1d44674e5982a6 0x396e122828f0336 0x12dc25883f91699 0x1c8c349871e9cbb))) (q (q (w 0x1fb431e82169cbf 0xe341d64e61903e 0x399622e83ca9cc7 0x36fe1d68dbf1029) (w 0x3402733c78f0d0d 0x29ac0cb4d0184be 0x44c12f860714d7 0x184c12e8caa9cd3)) (q (w 0x281c4ea841b1cd7 0x39a44f98ad11cce 0x61c10f81c51232 0x5044df84bb031a) (w 0x17b42e080f513d6 0x39b62f785e90e5e 0x2ee622d841b1771 0x2ee2737c2971ccd))))) (q (q (q (q (w 0x2ee649d86130496 0x389e0d98e270d09 0x2ee448c812f0516 0x2b445038e6f13aa) (w 0x27ac2f685010a0e 0x11bc10b4e718bd2 0x29c431e88bb0fde 0x39ce0408bbc94e3)) (q (w 0x84412681871232 0x23d273ac2450972 0x7140b8891904be 0x39d607a8e751276) (w 0x1d42018ccd119d 0x1f5c3f3819503d2 0x97c30385a110be 0x73c11589190226))) (q (q (w 0x50407a8187038a 0x6d425d8a0112ca 0xe0c46741cf91ea 0x3336037807505fe) (w 0x85c0cd87d10fd5 0x52c237863d04a6 0x340448c81c51276 0x171c27480cd199a)) (q (w 0x27cc47a89eb039e 0x26fc25d85c90b9a 0x17b42f78507036a 0x29c20e7c98d0e5e) (w 0x5c44f9893b1cea 0x50447a8a071cde 0x73c2e08e6d1c62 0x17b42f781b5137e)))) (q (q (q (w 0x73e4c6872f0bd2 0x24ec538899d140d 0x17040a08e7502e2 0x17b42f781b50b9a) (w 0x1fae4df898d0e5e 0x61c73481c51231 0x23d425d814101ea 0xbfc41b8c92999b)) (q (w 0x34042d0806f10be 0x324e13581130c0e 0x269c503844714a9 0x12e40a5881714e2) (w 0x24640e281c91276 0x171c27480cd1926 0x23d413589eb199a 0x141c0da84bb0fd6))) (q (q (w 0x263439785ed0bde 0x26fc0e789d508ba 0x27cc2e48e6c839f 0x389473847eb839e) (w 0x3d425c87eb11ea 0x73c4f985c90b82 0x1cbc2f685ef137e 0x1fae3028da6839f)) (q (w 0x263425c844714a5 0x40408c81c9134e 0x9ac7348a7d1232 0x1fac5038e3113aa) (w 0x54c0c684bb0ba6 0x218c56d886b0fae 0x27bc25e84bf1cb2 0x4440cb4a538cc6)))))) (q (q (q (q (q (w 0x324e135819694e3 0x1e02529ca5313d5 0x281c3a4845d0dda 0x1a243c7878913aa) (w 0x12ec25e84f70ac2 0x33340c9859c999b 0x218c56d84bb048a 0x308445c8867182a)) (q (w 0x64e25e84bf1cb2 0x10e41c58e0913a9 0x12e415e8a55077a 0x24640e281c91276) (w 0x1c944c681970226 0x4046194ccd93d6 0x17b44f58193199a 0x1f5c41081530bd2))) (q (q (w 0x12f425f8e5910d6 0x4644f54ccd93e6 0x38242ce89ea9c13 0x2b6c5298ccd134e) (w 0x12fc25e8e5910c6 0x16ba529c9ef0976 0x38263248ccd950a 0x1682712c1131865)) (q (w 0x2a12718c1130c0e 0x1faa734c63508ba 0x281c4f58bf797ee 0x27bc25f84bd0a92) (w 0x12f45fb4549839e 0x12f40c74bf7897e 0x387c3da4e6d93d6 0x275450389ed0c26)))) (q (q (q (w 0x39b44f98e6f0f12 0x17a42f684bb097e 0x1ed64f589a71232 0x404099812f0e7e) (w 0x73c52988f513de 0x31743c04e1f937e 0x20bc45a88a50922 0xe3420a8851159e)) (q (w 0x11743a484c1097e 0x24ec698891898bb 0x389c13f828b1a63 0x39bc3c489d5140e) (w 0x9640ae82169c4f 0x181c48c81c51276 0x218c3f78adb0b32 0x2f2431a845d10d6))) (q (q (w 0x2fdc503878b13aa 0x387c39f8e2713e6 0x6d425d84bf097a 0x17a42f685010a0e) (w 0x294c47a89eb13de 0x393a70fc9bf039e 0x39c64fb8e6d8dba 0x22e44fd8e758f0a)) (q (w 0x18d422e8e779842 0x281c3c589d51792 0x173c4f9854917ee 0x27ac4f784bf097a) (w 0x26fc0e78a5311ea 0x2e0c65f89189cf3 0x1e2c70f89d50972 0x15245fb8a070e42))))) (q (q (q (q (w 0x17b42f884bf097a 0x73c4f589ef0bd2 0x34c450345499cf2 0x12e43c48b83039a) (w 0x27bc2f88e1f0e7e 0x27cc73789d513d6 0x73c52988f50a92 0x17b42f48e79137e)) (q (w 0x24ec08f80d08e7f 0x17c45c181cd1232 0x1a1a068c5e90bda 0x2ee408f827f0f6a) (w 0x27544d389eb1232 0x7362f685e91cde 0xa2c0978e270d0d 0x105406884b9039a))) (q (q (w 0x1c9439089a7140e 0x27cc73789d50e7e 0x23d44f58e790a92 0x140428389bf14a6) (w 0x73c4f785e90bda 0x353c3248d2e81a3 0x73625f84bd02ba 0x16622a4c27f0d0d)) (q (w 0x2b645d2473f95d6 0x71448c86130836 0x12ec25f81cd1276 0x12fc25e8e58839b) (w 0x15262e785488f6b 0x27cc3c487b511ea 0x1522529c4bd18be 0x18d465045498f12)))) (q (q (q (w 0x9740898a7c95b3 0x2b644f9854911ea 0x21ac53387d710f6 0x17b40e2891914a6) (w 0x173c3434a538bd2 0x9444f988f50f12 0x1fbc10b824504b2 0x57432485af10d6)) (q (w 0x7345038a531276 0x17b40da84bf097a 0x7364f5845d0bd2 0x12ec25f81130b39) (w 0x269c09a8a6494a7 0x24ec25c846f151a 0x294c48c81c50392 0x21ac431882115b6))) (q (q (w 0x369a529c9d50f6a 0x1e2c57a4a658c26 0x2ee62e78e6e95eb 0x11044d3818f1231) (w 0x281c3c5877715ea 0x2f244318adb0fd6 0x294c47a8bb913e6 0x1c440e689d513d6)) (q (w 0x73c4f780d10e02 0x17c44df84bf097a 0xeb2068c5e90bda 0x95c632418f96a6) (w 0x3460688a02839b 0x24ea0e7ce5913dd 0x12f455245ed8296 0x2cc60945f1897e))))))) (q (q (q (q (q (q (w 0x294e5008965012e 0x21aa552c2bf076d 0x194c5434af59b32 0x2ee60508a7e950f) (w 0x57425f84bd1c11 0x12f457a85ae97ef 0x33ac1d645af897e 0x304e3a48ace95eb)) (q (w 0x170a650c11f0759 0x11043bc4cbf8e66 0x34be13e81ac99d7 0xeda698c1c11231) (w 0x23dc4354d999cba 0x34c6698893a91ef 0x16be0ae86370b5d 0x12fc25e81411999))) (q (q (w 0x167c42b8492999b 0x12ec25f811f0826 0x167c57d89a68b3f 0x9941f9845d0b3f) (w 0x1c8448c81d90c0e 0x111c57d485793aa 0x1ff416a4da78e42 0x1d4420883471006)) (q (w 0x2b3c2498497181a 0x215441b8821152e 0x258425f859910be 0x130425d800913fe) (w 0x317a004c38d08ba 0x16644f7885514ce 0x12ec25f84bd0b9a 0x27bc31a8ccc868f)))) (q (q (q (w 0x1f41a381ab02e2 0x24ec47a88cf025e 0x91412c826b04da 0x11746d389a70012) (w 0x26321a3c85713aa 0x125c169836d05f6 0x674037845d185a 0xac441b88210fae)) (q (w 0x4642ce8b5510be 0x27fe25d84bf04d6 0x4bc10780330355 0xdd431e8b46999b) (w 0x9cc467893b0aee 0x12e42e68ccd050e 0x280c22e89ff11ea 0x359c3374b47937e))) (q (q (w 0x20dc43d88b9092e 0x18d44358a671842 0x398449d4ccd98be 0x2d1c0a081710796) (w 0x6d425e8ccd13de 0x11744ff88f5071a 0x25c4674b47937e 0x2d1c122826d041e)) (q (w 0x26fc4ff88f5025e 0x2c242494b478972 0x38ea584c45d18be 0x12f458489ef0b9a) (w 0x27ac4ff88f5025e 0x27bc2e681aa9613 0x299c46f8c5f0282 0x12f422e8491105a))))) (q (q (q (q (w 0x1f452980d906da 0x2c241368665119e 0xfcc0fc81f103b6 0x23d40978b470806) (w 0x17d46d389a713fe 0x27ac25c8857068e 0x26fc0688a0313aa 0x195c2938014868f)) (q (w 0x173c2a488578d1a 0x2d9c53148df8f12 0x294e25d84bf0232 0x148c01b8d5313ed) (w 0x195c11680150356 0x173c2a488df0d1a 0x7dc4d38a5311ea 0x76413c8625088e))) (q (q (w 0x280420183f303b6 0x215c343422d8f12 0x40469a83be8a93 0xf2c1c6859d134e) (w 0x21ac431882115b6 0x17244f781530f6a 0x9e446f88f50a92 0x1ddc3aa845d03b6)) (q (w 0x12fc50086250ef2 0x8b43c487210976 0x9740898a6a8a93 0x173c4f788f502a6) (w 0x167a42bc4bb0b92 0x1a2c2bc88cf04c2 0x17d442b865708ba 0x44c03a8cfa8b3f)))) (q (q (q (w 0x9fc14188f5119e 0x188400a859f048a 0x7541ff87770bea 0x8b42a4891903b2) (w 0x27ac1a389f30f12 0x3444df84bb1402 0x275425c8a030e42 0xd1e3c48b80845b)) (q (w 0x7642238a551319 0x344116869507fa 0x1c2c39e422d8972 0x12c41fc81db16de) (w 0x1c84500896503e6 0x2d122a4c4410f16 0x9dc63084b106b2 0x15243bb875503b6))) (q (q (w 0x1e2c3908a0112ca 0x280c11680d10882 0x167e2bc868a8a93 0x1e2c31582850961) (w 0xfe43bb87750a62 0x7640ea83f307fe 0x344116878b0a92 0x170a116ca030e42)) (q (w 0x29aa1ffc5c10aa6 0xeec4d345498976 0x52c123854891bf 0xa5c25845498226) (w 0x27ac315854911ea 0x72c0e3893b1232 0x14c42fa878b07f2 0x12dc1ac8b6c838f)))))) (q (q (w 0x152650089650962 0x7cc0eb82850c55 0x1dd40e385310a92 0x71e390878b0eee) (w 0x116c0a58a830cd5 0x196c4f9893b04d6 0x27ca0f9c62d0ca6 0x1ddc3c489eb13fe)) (q (w 0x24ec0a58a6a8a93 0x27cc08c81c104d6 0x17042e489eb0c56 0x3f425d85f503e6) (w 0x280400f872f01ea 0x1c841dd89a70a92 0x7ce4ea80fb01de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,27808430099405914495164448),(6,14794586003383372529668),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(72,25942836127355921462632720756362311845709443399697),(102,1121523314164293729),(103,92368640614409),(104,986388384355237955),(117,12544200348019135275027),(129,1382790497486574173689316830798016512346079236),(197,7896021713497137275014),(199,1535760461839351828),(201,41376785460678199742880341173704335385),(219,37782141979264944538116125),(220,105565935476894),(227,42041906585658910540767233687822032951),(230,1585320401456848913),(231,103371053152847998973567001),(249,23112782572402181999351509305681635751425349181465),(272,29319845686869884097691656),(278,9334872241651164692547),(334,1098977826827509908),(346,160531650748420),(357,810742502202318980),(358,1026919682631073957),(359,1026915284316102788),(360,1026919682631049348),(362,161631296610310),(372,819750800968704134),(373,1035923583082487942),(374,1035927981531652230),(375,67101286662870320377127054),(377,1724926491542208543),(391,14794766160564486242338),(397,6973162024077915111456),(411,19647332212727234408218646),(419,9335178538108174377117),(420,86441664311034065799340054),(421,77380587498732848476881044),(422,210014908588079),(439,11806208966990563106833),(465,837769598330101906),(468,1866130252360779871084523250941964),(475,103366241058964),(480,5192923326925279062997258722361504),(483,160950341023760704156727484438),(493,104465886920854),(497,2892057),(502,1270082716897075218),(503,126035017979635242799349786),(511,9076770979996205965462),(530,117268165960611931365933084),(532,2515281252579394438835855339831324),(534,77379886400846562447302801),(537,9335106447525834768546),(545,8633927506343123763357),(546,1153060604975915181),(550,9298023808193998979227),(551,1135011022027219100),(604,80273342496835),(609,887298196832829572),(610,896305396087570564),(611,950348591616016516),(612,124804368744580),(617,15302492357),(618,13691822212),(619,15302434948),(623,1468220762757849094),(627,141302277578817),(628,126457663250566),(632,1585320401322942496),(638,15053020595190753755202),(642,932334193106534532),(644,47153420190267051738824764),(645,986377388634980484),(646,15436906723),(652,14020088513049064480837),(656,126941195970631135958433804),(660,67707446749699107198189704),(673,1860038328989646927),(675,846776247359185044),(695,1585320401323008032),(715,119861130453138),(719,77379554490087314904318097),(727,240186664230083350807674347546),(732,1139536614974136484),(733,14966907031),(735,999917878962077846),(738,11363464594523139842073),(753,12581116359116990316576),(754,126941712488478997090025498),(758,711605578455261207),(760,1540278905813262367),(765,1585320401255530525),(793,12986944727088862855199),(814,1008928926440472731),(822,240188780772685948737334542358),(828,76473782561664169179316385),(840,27112792130),(842,100067639189659),(846,129757741613220),(849,2435168396455438237700),(865,1139542110049312935),(867,138555311210682),(875,138554371768524),(876,130307430383788),(877,138554371571884),(883,16040706222),(895,1927607717301207090),(927,1896066026362781764),(929,579423947990079194407487381654),(930,17181909208),(934,1711436584052072507),(940,1121500773102297238),(948,11363577184513824161817),(949,1531332180906229780),(956,1153060608667254972),(958,11363577188362316300313),(972,14351864145614343290884),(973,623969536944935862578318843929),(974,14499438098204019703812),(975,62870636653085369849487502),(976,2150098842092411620113824656441348),(977,14352044302795457003554),(978,14942159955973048942596),(979,15089733908562725355524),(980,623997044066210344282984095880),(981,15385147558008749203476),(982,810733700538114069),(983,418473304254869884976769581088),(984,9003042556543501901988),(985,3547445),(986,1540278905813262361),(989,3350799),(990,3481873),(992,3252501),(995,3252503),(997,10293760624173689438274),(1000,3449113),(1002,3514649),(1003,3547417),(1004,3219739),(1007,3318043),(1008,3350811),(1010,3514653),(1011,3547421),(1012,3383583),(1013,1531292599292960835),(1014,3514655),(1015,3547423),(1017,3318049),(1018,3350817),(1020,3252517),(1024,3350823),(1025,14499618255385133416482),(1026,14352044320389790793794),(1027,14610298719827390726178),(1028,14499618272979467206722),(1029,14905446625006743552034),(1030,15089914065743839068194),(1032,12950091770787864870978),(1033,66497856775238581375606917),(1035,3136194219649335025689),(1036,193520556818524),(1038,3449143),(1040,3547447),(1041,14794766178158820032578),(1045,80273342496803),(1051,3547457),(1052,3252551),(1053,26643030082),(1055,562996686222671901),(1056,1121499673590669445),(1058,14942340130748496445506),(1059,124826092304153396034289690),(1060,29319661241973536102719517),(1061,129661795582611912733114394),(1062,92368775725188),(1063,27381227586),(1064,1878068121400131634),(1065,1896082519909613618),(1067,5050877129914564654532571789975581),(1068,4612100396326377136148),(1070,4612100396326712680473),(1072,1121531562246447257),(1074,4612122915425703477313),(1076,209463475421276),(1078,1945622115810689074),(1079,125354124558468),(1080,80273342496852),(1083,7674552683927042113669),(1084,864771401797632064),(1088,1589806406750830624),(1089,1134987379439861884),(1091,963850593599782998),(1092,819735405523927094),(1093,126453636186244),(1094,684627416702812184),(1095,3481969),(1096,1008886589873487968),(1097,37783433354950489835978772),(1098,810728206269186100),(1099,657604719426961424),(1100,8634116662475879710870),(1101,549492486222389279),(1102,4564081965550534640428572447301767),(1103,73752887527039391577047177),(1104,136354073264332),(1105,7268841412844082880644),(1107,1711436586065240109),(1108,1116993323170717828),(1112,19647332235247982129479712),(1113,11437373174605322534943),(1122,1040455772025577638),(1126,7084274891259944075280),(1128,1040455772025577641),(1135,9002857882566674374708),(1147,1544768760739938326),(1159,1724912745834758166),(1165,864796143695265936),(1172,3579051186508106293273),(1176,689133764974657566),(1182,703187724824897537175839735820),(1189,113260906021007),(1201,68915413343130452315144324),(1223,983027757818548724375484547076),(1230,139104933036248),(1236,122407650373614628820762655),(1243,1265547233580154912),(1248,9002835366219214913669),(1255,864776896871931929),(1259,9334876759545986842757),(1266,981897982156210240),(1270,810733703222796349),(1272,3468379745758382317590),(1274,9076870067985174683817),(1276,633901773306294968571034615953),(1278,9445602261084499468448),(1279,29319587373924200963547161),(1282,136349240836228),(1284,210022760923198),(1297,1400667318371532822),(1316,309512818251412942844479176724),(1318,37782326356633689086378022),(1319,18740379517029239962648584),(1320,968378385771700374),(1322,846776247090651269),(1323,210015110283326),(1324,1720443783440949279),(1325,1540282755446382614),(1326,114860497212369227316109380),(1327,210013029818430),(1328,7047444454062500708488),(1329,11363577188362450542617),(1330,1531292598487506973),(1331,3383639),(1332,3383607),(1334,18740379584583234373206036),(1335,25691961310803128658108438),(1336,10330415389651731947542),(1337,3416445),(1338,37782916796576829731733536),(1339,37783433354953239219109968),(1340,37783433354953239219109920),(1341,130857387319462),(1342,10330568524683647590420),(1343,544759509646406076895413289100),(1344,2810137),(1345,1589822349669490710),(1346,1544786353395785750),(1347,68010194893611054185111712),(1348,1540282755446104086),(1349,1396149973036736534),(1350,11437373172956055117855),(1351,864796143829500051),(1352,1531274456680013844),(1353,26297272838398426908696601),(1354,9076897086833086128283),(1355,3383679),(1356,3137917),(1357,563001636642340924),(1358,4612100397426224365599),(1359,56826191963905616159858828),(1360,689133764974641182),(1361,47834460512287),(1362,1031427680908943508),(1363,12617964806318856790047),(1364,563003283292282909),(1365,36890498926227297430136111252773191822),(1366,227056533880894),(1367,1157564209166024768),(1368,1157562001754161216),(1369,9445872512251077689564),(1370,8633945526239057166495),(1371,7969862721992052097160),(1372,1031423831812915336),(1373,2810197),(1374,1116981224716894238),(1375,2531613),(1376,117661570228358),(1377,136905708208309),(1378,869283249036984350),(1379,2892119),(1380,3137889),(1381,1724931989905735712),(1382,1544781406935744532),(1383,1860053722890649650),(1384,1139547611433017560),(1385,3449141),(1386,210015110414430),(1387,1855536379099480096),(1388,12986944724889839869981),(1389,3416405),(1390,2892117),(1391,3579082729299630407712),(1392,194071185047614),(1393,3514721),(1394,1445708812874547232),(1395,1445708813008764960),(1396,2629941),(1397,3449173),(1398,1866192158128120523177374324523020),(1399,1535756613347213332),(1400,74357239914028594648834198),(1401,210014103650387),(1402,227806659927749087303335034900),(1403,1544788004810915872),(1404,563003285574426694),(1405,1098981675319574661),(1406,210015110414398),(1407,6863004042621361627298),(1408,19647258394216945212899348),(1409,136905573990615),(1410,1720442134173589559),(1411,1720443783441031223),(1413,4612077867332318527519),(1414,7121168378863580069916),(1415,118476722705714804257079302),(1416,12986944727088527310875),(1417,2629943),(1418,8633945525140149616802),(1419,57429843203460139597349006),(1420,1112523260997050516),(1421,70729281728435107755532450),(1422,1441187618577842208),(1423,67101249760377172994998414),(1424,76473782561661419192287373),(1425,3121495),(1426,11363577185613537116185),(1427,136905640345652),(1428,136905573990583),(1429,136905708208180),(1430,16980549716),(1431,2150158270771006118241827568320546),(1432,1153058410180911319),(1433,16980549684),(1434,9076622340864785694855),(1435,9187491977383724376245),(1436,1098981675319402643),(1437,9445872513898734166197),(1438,4612100397425888780319),(1439,6936768500367971418221),(1440,855784545856962695),(1441,9445872513898734067869),(1442,5192923329947815094563755007525026),(1444,756693258621624350),(1445,1098981675453816980),(1446,1053947328648847525),(1447,3416373),(1448,9445872513898734313660),(1449,2793781),(1450,25692699239113973116993556),(1451,1071983718196240553),(1452,1139511323186667668),(1453,855784546259771542),(1454,3137857),(1455,4058707070319363227680),(1456,29319845709414273399390228),(1457,1720442133703827487),(1458,3514709),(1460,725165861937872926),(1461,11342733448),(1464,8302007728899599098006),(1465,210013231210558),(1466,116010759012502),(1467,210013029646387),(1468,9335052421375286984858),(1469,138555177214076),(1470,1531270607113969684),(1471,1040428282288341127),(1473,9224371956933029240979),(1474,210022760693822),(1475,14094852755069543628822),(1476,3579060207451860369430),(1477,869290946692694152),(1478,7969862734086948462728),(1479,968374537145335958),(1480,118208439959606),(1481,9445872482559699689625),(1482,2398346975799809458208),(1483,3121461),(1484,37783433305389451108917273),(1485,1391681012522254396),(1486,1441187618913443872),(1487,2398346975800010735636),(1488,14020088513049399885853),(1489,77682671352606235182931997),(1490,208915598639164),(1491,1396151622304153638),(1492,1540278906014556182),(1493,1139547611433173185),(1494,9187334333253817720985),(1495,869298093920936096),(1496,563017029335293981),(1497,4990076947966394960892562672631956),(1498,37783433282889047305846804),(1499,4612100385330455486496),(1500,4462669916623847844076646281920645),(1501,4612235505416387600413),(1502,7969714102104837128325),(1503,1445673074249875464),(1504,554661822473859659052858130574),(1505,74357940935341591244529842),(1506,1400688211777126460),(1507,37783433305389451108974621),(1508,1540284404713799750),(1509,1589824000614875206),(1510,1387154318989631508),(1511,549702807101422341259813699608),(1512,5829855727766254919704),(1513,3449175),(1514,3137879),(1515,136905574113496),(1516,3137847),(1517,4501428926438655279142),(1518,2150145892881844370974053398265860),(1519,15200680126069894455316),(1520,76171329700797830322028740),(1521,1135037411916849288),(1522,8523404687681248616600),(1523,10330415389651463372805),(1524,14610298737421724516418),(1525,210564866080828),(1526,1589839396126556220),(1527,37783433305410893599178784),(1528,1855551774141546556),(1529,1387141674270367780),(1530,1121496924677243028),(1531,391850005381963807),(1532,136905640575000),(1533,27808430157955459302195208),(1534,633896029395861152452834492561),(1535,141304157175905),(1536,1139531116677685405),(1537,1139536614974398628),(1538,139104933036225),(1539,29319919505397767626555414),(1540,7121289989798958989471),(1541,6715317451105014849557),(1542,1396149973036736550),(1543,9335106447525364908189),(1544,8191210140077483212833),(1545,1860055372158091314),(1546,3481929),(1547,4501442454832206561312),(1548,549703412597448901392638066830),(1549,12544348967910376710164),(1550,4612122918174146879519),(1551,9003038032051945513128),(1552,3514711),(1553,37783433251362199170162708),(1554,4612068869479718101021),(1555,2810165),(1556,8633900483645847994530),(1557,1039994156971375248634809122881),(1558,1396151622304178214),(1559,76473634987712128990462130),(1560,12544222866021097578525),(1561,26297272838392927807021076),(1562,140754200477877),(1563,4612122897831168360479),(1564,193520556818464),(1565,140754200461543),(1566,1589806406750928928),(1567,1535780805556273184),(1568,1153058410315161816),(1569,9445602264932790042685),(1570,1540282755446382662),(1571,1391648023146627104),(1572,19647332235247982129446932),(1573,193520556802080),(1574,1585320401322909721),(1575,4612122919274463854624),(1576,37783433354935644885319712),(1577,62870636662092569238446216),(1578,12544348966810663755796),(1579,1121523316177813670),(1580,117659019255903),(1581,1711436586065297453),(1582,562986791423369269),(1583,1540284404713824326),(1584,77379886400854259230040221),(1585,11364045576467592421401),(1586,1585320401456857105),(1587,16712114260),(1588,63475173286816934754680979),(1589,9187586568371142574232),(1590,140754200477925),(1591,1153058409308127284),(1592,963857191877664901),(1593,37783433354950489835864084),(1594,4949474988139360190908788021829652),(1595,11400650838089163833364),(1596,1711436584052219964),(1597,14647012050793696116740),(1598,8633945523490613641361),(1599,1121526064957112516),(1600,1121530462735098049),(1601,140754200355045),(1602,9445602263833278390417),(1603,9187577554025062252696),(1604,67102393593621030745907350),(1605,119311374155873),(1606,117658348167263),(1607,15385147558010427047996),(1608,1261025489527668741),(1609,10330613566177009647636),(1610,564567155771003225575670390932),(1611,176480005619772),(1612,1098981675453816996),(1613,29319845718422572300247069),(1614,1121520016703365301),(1615,74357239914028594649227462),(1616,11363577188362316300317),(1617,2531609),(1618,70730683680981960566825122),(1619,140754468937959),(1620,66497856896837421320347788),(1621,4612100385331260874784),(1622,15384967400829044949012),(1623,29319587432472643843104793),(1624,1121526064957112389),(1625,3468402264857574031380),(1626,16712114228),(1627,1540314091997552710),(1628,136905641082966),(1629,27808430166941764950343700),(1630,1387155418031349785),(1631,8523368657784919343254),(1632,7121298999746992791697),(1633,1585328098240086108),(1634,8633945525139679756445),(1635,2629913),(1636,1445673074249875476),(1637,19647332181193240051105812),(1638,29319661241968038544654368),(1639,1121530463137751193),(1640,1107994922022486151),(1641,62870046267194771252543621),(1642,74962403673992326500507782),(1643,16040648878),(1644,1108016365720871078),(1645,7969745628951496278151),(1646,73752444805181622010978437),(1647,1720443782971187231),(1648,633896029395829624506663829661),(1649,77379554463065167451390111),(1650,118209782243481),(1651,77379554476576516559077533),(1652,9076870067985174544455),(1653,9445872506202152771741),(1654,972865490711134341),(1655,136905708314840),(1656,136904701681880),(1657,9445602264932722991264),(1658,77379886400857008009109649),(1659,841876607301413200737071677508),(1660,1130537659506532500),(1662,1108012517093335079),(1663,9076838520244908998831),(1664,3579051193653321211912),(1665,75564874335441879278280861),(1666,562997787881824287),(1667,609134509597110200597730304150),(1668,103366240837765),(1669,66497856896837421320347796),(1670,105014636109975),(1671,1108012517093875847),(1672,9003042556540749947013),(1673,124807187701924),(1674,9003074083389019955364),(1675,124806717800596),(1676,77379997225458082443272352),(1677,1040457422433992870),(1678,9076838516396282527879),(1679,9150296698026378043447),(1680,67102393539577835217404049),(1681,5050929126724450434674532252106902),(1682,1031423832416747653),(1683,1108016912255041711),(1684,1107986125795221654),(1685,1040435979809628310),(1686,963870386419851397),(1687,7969862721992052097172),(1688,698138760843608092),(1689,9445602261084432236694),(1691,1724930340168548374),(1692,4612077876679308206102),(1693,864788446912512165),(1694,4990076947966727011303534261092500),(1695,75566940623001154357469331),(1696,4612077878328240087065),(1697,633896030576466281221019943071),(1698,1121500773102297223),(1699,9335106449725394895010),(1700,12544348966810663952413),(1701,16644890851),(1702,562997787881807901),(1703,1720443782971269151),(1704,9261364533069014925476),(1706,1035927980457254935),(1707,125355601207437),(1708,140754199961781),(1709,9002880402216092672153),(1710,9076766473646993752159),(1711,15384967400829514850324),(1712,119988322814686348131360772),(1713,76472122102460217629556876),(1714,15053020599039849799746),(1716,7932901679850289528979),(1717,968373436358566035),(1718,1116998822943662096),(1719,1744450650320982405170890815881220),(1720,123314344747337198942650434),(1721,436899197338763296),(1722,1396149973036482579),(1723,1396149973036507155),(1724,9076766464300138512543),(1725,1026918033095172228),(1726,1585320401255964704),(1727,10330559504839942021139),(1728,29319919527918514005606420),(1729,1396161518378606614),(1730,1720435537305067551),(1731,614092616393416745269033427094),(1732,1002751380351690879196421210116),(1733,1720442134375030846),(1734,208915598762076),(1735,435807185773826451725500874887),(1736,1720442134173540383),(1737,7932964743439010234398),(1738,869283249304879120),(1739,11437260579116744433689),(1740,633896029395852145253445492884),(1741,12987070831176964505632),(1742,208924121587772),(1743,114859759342597481028755488),(1744,7969961827575153287318),(1745,1711436584052023325),(1746,1117010915759415428),(1748,25636462654),(1749,10330559504839539228677),(1750,1139516820879220884),(1751,1139516820879220900),(1752,1441255788969967648),(1753,25636462686),(1754,519969070832907477834538448757599385255970),(1755,108312969494662),(1756,74357461157846294518423702),(1757,1585320401322639391),(1758,1053967671761682636),(1759,18135842874288826065534996),(1760,4990022472863264925714901640593543),(1761,22817767491),(1762,119989060679943497728540678),(1763,210014103388219),(1764,1950094376940568608),(1765,237502699651134),(1766,1265547233580253216),(1767,1445673074249859080),(1768,1139547059999326365),(1769,9335151509363249086651),(1770,122105418774579839123161122),(1771,1400688210098970655),(1772,14942340134597927993410),(1773,4612122914324513816607),(1774,14610298741271156064322),(1775,12987070831177568526368),(1776,134153036538019),(1777,8032705744873831698109764559454240),(1778,9076798001593969721415),(1779,29319919473846178935898120),(1780,74357461301979076122427542),(1781,9445602259978812637200),(1782,40546078726349731936860903593536077972),(1783,1445689568937787414),(1784,1860038327513047062),(1785,74357461319984127709347974),(1786,1589821251701473300),(1787,4058720581117305683999),(1788,1589821251701587988),(1789,29319919527918515347783700),(1790,968389929234120836),(1791,4501501003276764282912),(1792,130869614444426742494085140),(1793,62870636662092569238446220),(1794,53198639737299335484866695),(1795,16040730798),(1797,92917859754023),(1798,12986944721041146249247),(1799,9076653868811560542377),(1800,14020088513050138124341),(1801,1153058410180829337),(1802,515044718053547161499015979150),(1803,9002857884217955819673),(1804,549707643026093256057979797638),(1805,1139547610023387289),(1806,534844504831993607548247916688),(1808,7969961814378463568020),(1809,609136020865042665328319053961),(1810,26297272838392927807053849),(1812,1860038328989663254),(1813,29319919527919614859411478),(1814,131404995559591),(1815,57430433512784046031290513),(1816,12544222866020157857817),(1817,29319919496380671626313757),(1818,74356907868122320588816537),(1819,75264118746180299598749830),(1820,972865490711117959),(1822,15385021453372368527389),(1823,1855536379099578448),(1824,68915708509051679579209860),(1825,9187586565073077551201),(1826,12986944724889504325663),(1827,5903665252851260727429),(1828,1121526065091354820),(1829,9187519006128649724039),(1830,240188780588218509647962955798),(1831,1121527164602982497),(1832,210014908956751),(1833,604185468453016533304583037105),(1834,5801001907481576369783034735730710),(1835,1031423832416821381),(1836,12617964804669589348377),(1837,84633109133023067693588502),(1839,75567051312475548071641266),(1841,1387141674270367764),(1842,1396151622304153622),(1843,75263934305763913476087968),(1844,12654903331561725681686),(1845,37782068102216657152483353),(1846,1121523316177100897),(1848,1121523308258140227),(1849,7969754636151019479173),(1850,115461603292130640086458430),(1851,12655587884204590391358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2637238,get4 s2637238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2637238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc47a85cd07fd 0x3d407e8a01003e 0x1b3c4fb41f38e5e 0x294e39085498ef6) (w 0x197c111c2230359 0x17342e08a530c42 0x1cbc07a80fd01de 0x2446f4a6b89fe)) (q (w 0x18844f989eb04d6 0x29ac47a8a530bea 0x3ec077872103e6 0x326c48c400993aa) (w 0x17d4310862713e6 0x1c842a484bf097a 0x12fc25e8ade83e7 0x294e1328d308a93))) (q (q (w 0x17d42a48a6b84b2 0x233c32b859e9613 0x91412582611276 0xeb455f81e8919f) (w 0x269c1c68413023e 0x24644f588cf0776 0x2c244f987890c4a 0x3bc07d81b50bea)) (q (w 0x294c66648cf8e42 0x1e244f589f317ee 0x1c8425e88cf0eee 0x30c44d348cf88ba) (w 0x218c56d83bb13d6 0x24644f98721097e 0x16bc49d81c11792 0x12fc25e89f314d6)))) (q (q (q (w 0x3bc07d845d036a 0x189442b89188b5f 0x1e243bb89eb0bea 0x7cc00f88cf0b5e) (w 0x71c4ea800913de 0xeb2004c7211402 0x47c0e3cacf101e 0x130425f838d0826)) (q (w 0x7ce39089eb11be 0x24640e08bf71275 0x117407780fb03e6 0x27bc2e4873a8b5f) (w 0x16be39087890b5e 0x17042e185530cbd 0x85c0a588f50b9a 0x1e0c4f788bb0fde))) (q (q (w 0x27cc49d863d17ee 0x7040f9891890af 0x16bc4f98a6b10ae 0x3f407781b508ba) (w 0x30120f9c0fb01ea 0x172457845af8e16 0x7cc2d789d490af 0x365a0f9c70b0e8e)) (q (w 0x208454645af871a 0x260f98008919f 0x6a463e8377010d 0x75c55a827d096a) (w 0x1e2c220843f1a8e 0x7ce1f98a0112ca 0x237e13d80830351 0x29ac2a4c6070a91))))) (q (q (q (q (w 0x24642e789f313d6 0x15244f54a538382 0x6b4122827f13e6 0x246407a80ef14a6) (w 0x1cb439d45498382 0x12fc08f8af494a7 0x15244ea4a8d8976 0x207c61085f08a93)) (q (w 0x111c4d3838d1166 0xfcc2a4893b03ae 0x1e2432f454993aa 0x154c39081c10e76) (w 0x1cbc2e685c10b86 0x75a2f8c0f501fa 0x17342e080ef0446 0x17c407a80fd0e5e))) (q (q (w 0x440f9854913de 0x241f980f501de 0x20bc56d8e3083e7 0x215c4f9845d0926) (w 0x12ec48c81d704ba 0x1fb440a42238e5e 0x52c1288a63042e 0x111c49d89a708b6)) (q (w 0x18b44f582230382 0x3d407e81b50b82 0x88e39783f30806 0x152622389ff134d) (w 0x38c43038e0110bd 0x29ac2a489190226 0x88c2e489f313d6 0x88e20181b50976)))) (q (q (q (w 0x269c2238a931231 0x1ed443587b314c6 0x27bc4f58403097a 0x357c43142238446) (w 0x44425d89eb0f6a 0x27ac3038a8c8a93 0x27bc397885713e6 0x75c4d3838d0a92)) (q (w 0x2754220843b1232 0xfcc0f988f50446 0x3f407a80090806 0x280c06889bf045a) (w 0x3466f784928013 0x7ce392840315f5 0x7cc25c80ef0775 0xe3420189a70e4a))) (q (q (w 0x1d2456787610716 0x215450384c1097e 0x1fac3028b65115a 0x3be4f58a0713e6) (w 0x26fa0f9c7250775 0x3be0048a0301de 0x2b0c111c72d13f5 0x281c62e822d934e)) (q (w 0x1e3c3a245498b9e 0x27523f6c5cf0be3 0x280c4df87ed0a92 0x21422a4c0ef0012) (w 0x17240e748b3871a 0x1cb461a89a6839f 0x218c42889fb071a 0x1d142e489ef0b4e)))))) (q (q (q (q (q (w 0x29ae26084bf097a 0x1d0439787b513dd 0x2a4e3968c40951b 0x73e25f84bd039d) (w 0x29aa2d7c46f0b5d 0xe3437f4a6b8f1e 0x2bc63a484c1097e 0x1d245838a6b13a9)) (q (w 0x1d02535cc211172 0xaf44c642238446 0x4040e083bd0972 0x29942ce893b1232) (w 0x17244f789eb0c92 0x12fc428838b0446 0x2b6c3a484c10976 0x2bc44d3872510c6))) (q (q (w 0x2a32111ca6b1842 0x281c11181cf0e4a 0x3bc2a488f50012 0x2752535c9bf1406) (w 0x29ac4d38c5d0be2 0x280c4df8223039e 0x23d40778009140e 0x46456640098a92)) (q (w 0x17244f789eb0f6a 0xeba077c4bb097e 0x1a42e041cf8f66 0x1cbc39e42238b7a) (w 0x27fc47a45498e42 0x1c8439787410b9a 0x1e2c4ea878913e6 0x105453145f18a92)))) (q (q (q (w 0x29ae5b28af093ff 0x1672546cc5d13a9 0x12ec25f811914d6 0x269c2f889ea94d7) (w 0x2b3634989f68be3 0x2b3435982e11319 0x244fd84e50e5e 0x311455d87ea959b)) (q (w 0x12f439089eb140e 0x2aee31a872d0e82 0x275462e8ac3134d 0x27cc3c4878f140e) (w 0x1a1a55dc72d1576 0x17d4316893b04f2 0x16646228aa71232 0x27cc5b28c2114ca))) (q (q (w 0x27ac5038af915e2 0x1cec3928721134e 0x12ec25f84bd1576 0x1cb456689ef137e) (w 0x173c07788f49277 0x281c553caf913e6 0x1c9439089a713d6 0x12f45534abb897a)) (q (w 0x27bc55d8c3a954f 0x24642238cf69577 0x3bc4d3859d0226 0x2b6c50384bb097e) (w 0x173c47a87b510c6 0x4642ce40ef93e6 0x39d257ac4bb097e 0x281c3c589d508ba))))) (q (q (q (q (w 0x2f2461088b915e2 0x27bc25f84bd0c6a 0x26fc566893b1576 0x26341708ab895e3) (w 0x2ae627b806f13ee 0x2f244338c150ae2 0x2bee25d84bf097a 0x2ae625d84bd1571)) (q (w 0x27bc5788afb134d 0x125a578c009159a 0x64c55c87810de2 0x269c41b8c151172) (w 0x117443588671842 0x27543da8749154e 0x19ec4f588f5140e 0x173c33b87890f1e))) (q (q (w 0x24ec55d8af113e6 0x26fc56689ef0012 0x17d46e1400993f6 0x24ee31a8b068f6b) (w 0x902553c07b05fd 0x280a054c4510152 0x2ad425640098012 0x2aee38a8b509573)) (q (w 0x1b62566c5d70445 0x34643bc4af18e4e 0x13941708d1a95f7 0xa4421c82089613) (w 0x9e42f68e5a968f 0x2d4612884928bdb 0x44c4d38b471231 0x167457a85f50202)))) (q (q (q (w 0x27ac25d84bf1b86 0x2d9e1a086da968f 0x2de25b6c6930d3d 0x63c2ce4b6f8c9e) (w 0x1e3c5468a069703 0x1c845984a8d8f12 0x2fde20c8c5a9663 0x54c62dc38d1cc9)) (q (w 0x326e3a28a0298bb 0x2b0a666c33f0db5 0x2a341164cf78e5a 0x8b65018c9b137e) (w 0x2ec2546c72313ed 0x64c5ce4bb18e92 0x396443588370cee 0x17244f784bd097e))) (q (q (w 0x1cf42e788f513d6 0x1cb457a89a70e4a 0x218c56d87b513f6 0x27bc25e84bf1cb2) (w 0x27ac2e788f50b92 0x4042f682090806 0x2d1c2ce87b513aa 0x12ec5038a651232)) (q (w 0x2b6c43587d70012 0x12f425f8e5910c6 0x23d44df85c913de 0x280c11689eb0b9e) (w 0x1d6c3c480ee8013 0x17244f789eb0012 0x26fc3318a03045a 0x2a3461d89fa8013))))))) (q (q (q (q (q (q (w 0x1dfc73889fa81df 0x12f42d38c211172 0x244f98635097e 0x3bc3c58a070e92) (w 0x12f473b85a68327 0x1174116c635097e 0x27544df800913e6 0x10541d541938326)) (q (w 0x1bc3d4898c8bdb 0x27ec4d384f70d26 0x27dc42d8a6b182a 0x27ac2e687eb11ea) (w 0x280425e8a8d0e82 0x244f989bf0976 0x1d6c0c989ef0e5e 0x2600489f30ae2))) (q (q (w 0x13543b88043076d 0xafc34f869b1806 0x2b2c3c247b58e42 0x1a4c3da85f08fd7) (w 0x281c4fd898d13ee 0x27bc07789bf0012 0x282472740098326 0x64e316866e81df)) (q (w 0x16f22f8c2650925 0x4c4104485b89d2 0xb8417e49198512 0x27561328c48937f) (w 0x1702004c0091405 0xb7c17e4a098b22 0x29ae3988cee94cb 0x1a7a546c0091406)))) (q (q (q (w 0x27ec4c686930582 0x5a425c8a030e46 0x8b225cc00902e6 0x27bc19d889908a2) (w 0x1734724869f13e6 0x2a3450087230b9e 0x280c34980090972 0xf82116c9f713f6)) (q (w 0x18471a44b985be 0x27da4f7c73700be 0x2a36004873119de 0xe40228a651319) (w 0xd9c18e4acb8012 0xaec1f083db073a 0x24500896505be 0x1354296869b131a))) (q (q (w 0x393c3498acb1146 0x27cc4fd89f70e46 0x25943988a8d0b9e 0xef2116c22d0012) (w 0x280a4b2c3970e56 0x4ac1de422d845a 0xb2a4f9c72b057e 0x72407f4a018672)) (q (w 0x72e0e584008393 0xf32546c2bf12c9 0x7c4384acb9512 0x285650a801b002a) (w 0x2d1e095813310e1 0x16fc2e084e51bf9 0x4bc4384b9d8e66 0x17346774c158252))))) (q (q (q (q (w 0x19945ed4c9b8e6e 0x11743a48b95149a 0x34661ae86e699f7 0x346e15f83990771) (w 0xf7258dc3771635 0x93461f4d318e6a 0x2b0269ac6071862 0x354e35786b10e66)) (q (w 0x147628e85db09f9 0x359e233846d165d 0x29e6302874914f1 0x23426cbc0450595) (w 0x1d246ff4da78d26 0x9ac5e84dc38c0a 0xc746078dd297a3 0x43409087a69ba7))) (q (q (w 0x323e3028c8e9bfb 0x5400d801f1119 0x3b41774905920a 0x186c2c88b6e85df) (w 0x54c54483ca96df 0xc72700ca6714d2 0x91c5384e0987e2 0x387e410885e94e3)) (q (w 0x389e01e803305ed 0x38ee020803505ed 0x2e823d0c7a10759 0x6b25d0c7490842) (w 0xcac3b24e5b8ba2 0x29cc5a7841f0756 0x117431a8b868ecb 0x398639689769cbb)))) (q (q (q (w 0x20844c1874910d9 0x54c2e983cd0f12 0xa9c15282a3031a 0x17b2732c5870b46) (w 0x296a2f6c2a1054a 0x2b3c71f4e6f9842 0x15c42c386350c0a 0xa942e6896b12ce)) (q (w 0x1bfa71fc749054e 0xa942c386351cde 0x30dc4ac4e6f854e 0x5c40bb892f1ce3) (w 0x254273ac2a50546 0x5a473bc82b0102 0xa941518c3712b2 0x59c73b4e7980ba))) (q (q (w 0x6cc02e8e79125e 0x6ca73cc289035a 0x9f40b3816d1cee 0x20ac2548cdc9cef) (w 0x5cc0b48b4b072e 0x39dc4978c3712b2 0x24345e389550546 0xa8415287491cf2)) (q (w 0x24bc3ac8e7099bb 0x33740d6827d0946 0x24345e389550e4a 0x260c3a48e3f1cf2) (w 0xa8c3c7878b12de 0x34f266ec2a1054a 0x1cc44be829f0e4a 0x105462385ec9ce3)))))) (q (q (q (q (q (w 0x30dc4ac8e7112aa 0xa94151825908c6 0x2f1c4864c4792ba 0x6b4738827312aa) (w 0x21425e3c2a1054a 0x25ac39785c10b0a 0x206c5ed862d0c6a 0x2f1c4ac8ba708ba)) (q (w 0x257415382a50546 0x2f1e623892f0e92 0x161c56788531855 0x25ac4b386350c0a) (w 0xa943a48bc70b9a 0x1f2a5e3c95d054e 0x180c2fb81610dbe 0x22dc3338b050efe))) (q (q (w 0x2b3c4298e6f10f6 0xa9c0058007054a 0x161c31a897b12c2 0x13ac2cc47cb9136) (w 0x118c5c28e4e90a7 0x20243e2816112e6 0x296c4bb88530c06 0x2a5c2a18ba718be)) (q (w 0x21ec4108adb14ce 0xa94151888510fa 0x25ec4b0800b000e 0x1f2c3a785870c6a) (w 0x25420b0c95d0ae2 0x24bc13688c311be 0x18d40b08e450cde 0x17344b589670ae2)))) (q (q (q (w 0x40466e895d031a 0xdd44408c6482c3 0xa1c49788c308c6 0x25523e2c24504e6) (w 0x104c22889590eb2 0x208424c8497174e 0x1f2e15282a3106e 0x24343e588851871)) (q (w 0x18d40d682450f8a 0x230c04189508f8b 0x4040d787c506ea 0x1c8458147c592ba) (w 0x1f2c3e2896a8f97 0x33745e3898302c2 0x33c44bb41618202 0x25bc2e789730f8b))) (q (q (w 0x6943e2416182c2 0x5dc4ac47c592e6 0x39744ae47cb92d6 0x22ec40f8c2119ba) (w 0xa9415183cd1042 0x173c13f81b29013 0x25644b5880912de 0x1f140a0816f02e2)) (q (w 0xa1c1ba88c29013 0x125c2498413121a 0x116c1e78a69105a 0x353a429c2450546) (w 0x260c2f6880f152e 0x1cc40bb896b133a 0x1f140d9885312b2 0x25740a08809125e))))) (q (q (q (q (w 0x15c472645ed99ba 0x220612c863710a7 0x17342e7896b12de 0x50466e895d0bda) (w 0x25aa2f6c809125e 0x96431e85cd10a6 0x7cc18d895890a7 0xa9415187110e62)) (q (w 0x25bc12c8853133a 0x50466e895d0f12 0x17b44aa8809125e 0xc6c73a89828637) (w 0x20dc6d881f290a7 0x353c4ac88bb072e 0x214c4b58463186e 0x33744ae82a50546))) (q (q (w 0x17b44aa8809125e 0x17b6122831b1306 0xdd41e38b0b0f95 0xa5448688c30836) (w 0x9142f6896f0516 0x33744ae82a50546 0x260c404892f0282 0x181471543c78636)) (q (w 0x259c31b82590b0e 0x17342e7896b12de 0xc6c4c183c70366 0x5043e28809125e) (w 0x40466e895d02c2 0xc6e3c58c3482c3 0x13642d643c78e62 0x20ac21988408bdb)))) (q (q (q (w 0x35141ee817905ae 0x2d8c228892f0eb2 0x2a5c2d486f914be 0xe5c4be829f14ce) (w 0x3b441547c58e62 0xb5c21988410776 0xa7c3ac8d4507ba 0x1cc4392839712fa)) (q (w 0x78c06184948f97 0x1e12056c0ad037a 0x19bc3e584510dda 0x30e31a87c510f6) (w 0x13f43ee87bb0159 0x144429e85dd1046 0x2c003866f0cd6 0x25ec4b0830d060e))) (q (q (w 0x1fbc571821b042e 0x96445d88b9106e 0x38ec4eb40ad8c7a 0xc1e02e82fe83c7) (w 0x1e244b780ad0185 0x2b639887250e7a 0x5a44b588e904a2 0x78c183882b02fa)) (q (w 0x4cc69240c38282 0x24bc061895083c7 0x12041af835912ba 0x114439884791a52) (w 0x12140568c1e8187 0x504228848904a2 0x5fc497817311d2 0x3b4415818512d6)))))))) (q (q (q (q (q (q (q (w 0x210439283970776 0xa7c4be80c30866 0x2b41e3895c815b 0x14341fd8d3e815b) (w 0xb7416f831d1056 0xe5c4be829f056e 0x2544183c7310e4a 0xeec39880ad07c2)) (q (w 0x30c21983b91082 0xe5c392829f12fa 0x2b415f8950815b 0xa7c06184330772) (w 0x2b6392839712fa 0x2b605687cb12a1 0x24340bf81351055 0x3b4128825d125e))) (q (q (w 0xc362c38d388187 0x5fc0c2892f12d6 0x260c09a89671056 0xf1e0768141015a) (w 0x315224acdcd032d 0x1f3c56d8a7318f2 0x259c309841b032e 0x40406183c7121a)) (q (w 0x30e0a080ad1306 0x30c4b98a8d12a1 0x19c72982fe8187 0x3b44158d4500ba) (w 0xe5c4be88410776 0x11e470743c78e4a 0x25441e38b150a1b 0x25f414f80c312ba)))) (q (q (q (w 0x25aa061c731072e 0x38c21e3c5c91a82 0x22b45758ae309e2 0x25bc278cba51156) (w 0x259c3098741078e 0x243412e84031306 0x25f458a844312ba 0x2b4392829f1a52)) (q (w 0xc1a14fc7310186 0x7ec06e4307857e 0xc1c4a841fb81c2 0xeec42083b907c2) (w 0x34a43928397053e 0x30e06187590e62 0x23a414fc73110c1 0x38fc3a043078186))) (q (q (w 0x30c47487310e4a 0xc1c4b780ad1306 0x30e0c28b34815b 0xbf2183c70701fd) (w 0x2d6a1e3c2bd006a 0xb8c66c45dd88f2 0x2b6056897e8f77 0x1f16303824d1b01)) (q (w 0x6c23e5caf30b51 0xa8c5d3480993de 0x1b643ba482b854a 0x398439e48418c42) (w 0x230e41083cc90a7 0x19c2497ce611869 0x9f4258497d848a 0x24be497897e933b))))) (q (q (q (q (w 0x275e38f86a50b8d 0x1ed2546c55d0dcd 0x24bc4b98af38d26 0x24be4bf895112ee) (w 0x1e02581c7251c25 0x1352585c45d17b2 0x1cbc5614b358a5a 0x9ac3028c4a96c7)) (q (w 0x2d8c2e688e912ce 0x207c571892f1306 0xa940568959174e 0x17243a04b638546) (w 0x1c945b1896f170b 0x1b2468a4b638e5e 0x2f1e3b0875d0806 0x2a94689810118e9))) (q (q (w 0x312c12f890d0872 0xafc5e388ad15c6 0x259c302897312a2 0x257439285cd11d2) (w 0x24bc4c1874916c6 0x243639787250e82 0x25744868c8112dd 0x259a486c72516c6)) (q (w 0x21843a088e91cca 0x256442989770e5a 0x24344b58725015a 0xa942c3885096c7) (w 0x39b44bb4bc7854e 0x18d43bf4c1f8efe 0x22ea61bc7491857 0x54c4b98c1f1186)))) (q (q (q (w 0xa8c3a08e3f11d2 0x1c940568959054a 0x18d449789830e92 0x2d8c4b7890d12d6) (w 0x6342e940ad9cc2 0x24363028a909187 0x2f1a056c0ad12fd 0x9f455c492f8e92)) (q (w 0x1cac2158d1a9573 0x2f1e12d819c96c7 0x1abc60fc5551581 0x5cc03d81a8988f) (w 0x31e638286ae98ab 0x30da640c2e11581 0x22d443e86351986 0x1fb44b789670c0a))) (q (q (w 0x20ac4ae8cc3925e 0x1c8c4b9482b92ce 0x25fa66ec73d19b3 0x24bc40d482b9056) (w 0xf72415c9671056 0xa94524492f873a 0x292605689550542 0x330e4bf8cc312cd)) (q (w 0x31b268ac5cf0e89 0x1cc466e4d3f8e62 0x3516415895912fe 0x25bc30281611491) (w 0x2b44aa84150b9e 0x35144b38cc312ba 0x25cc391874112fe 0x20ac4ac897f0e62)))))) (q (q (q (q (q (w 0x25544078cbc9057 0xa9c1528c13015a 0x259c41588e90b0e 0x369c3498c46854f) (w 0x25ca415c2df0e6a 0x15ba524c9771b4e 0x18d4333456f8c06 0x330e398873c9827)) (q (w 0x1c844294d458e42 0x214e153898312fe 0x32f41d7816111d1 0x2b44aa82a1054a) (w 0x256426c8a4882c3 0x29a45338c2d18be 0x25541518161101e 0x25bc4ae8951015a))) (q (q (w 0x25fc42987890f16 0x1dda0b0c2a71306 0x5844b342a18c4a 0x30b4594895882c3) (w 0xa9e1bc8c52854b 0x1862429c54d0d19 0x1cd43dd46198a22 0x25461ce8d028f77)) (q (w 0x39224acc3350db1 0x2d4c2cd4a498996 0x36c62e4874498a7 0x32f60568cbd12a9) (w 0xa926e6c60510b1 0x336405689550546 0x3772152c80f14d2 0x180c616863d1b8a)))) (q (q (q (w 0x15c462681970cde 0x25bc474826b0232 0xa8c15285c90b9a 0x25ec4b0800b000e) (w 0x5844b580ad12aa 0x1f544078a6912ce 0x3372003c81515c6 0x2e0b0896b0e5e)) (q (w 0x16842658e4912ed 0x1d042e688e90232 0x1d7436489730e46 0x260c4b787490c0a) (w 0x1cbc005878b0f1e 0x25544b3816112d6 0x22bc40a8b65015a 0x1e003895d0f66))) (q (q (w 0x1e0038cbd12cd 0x23a42e68cd90e81 0x5844b5872f000e 0x2e04081b2800f) (w 0x1352003c00712fd 0x188457d40ad808a 0x714363871e82c3 0x23d2151ca950d2a)) (q (w 0x1304348422d845a 0x1a46260883a854b 0x2d9a260c4c1109d 0x2bd4116483b8a6a) (w 0x23a63968e42909f 0x397a42bc72f10ad 0x1cdc06148f58e5a 0x246621c89188187))))) (q (q (q (q (w 0x346a28ec6b90a39 0x1c0458c49558e56 0x258639b8e3492bb 0xdba4b3c0171c6d) (w 0x141c44e436f84aa 0x25ae12c8df6913b 0x32ba4b7c78d13f1 0xdcc5db497384be)) (q (w 0x150e322854292ef 0x39324bdc73313ad 0x3c046497f8c6a 0x13fc2c0408b8116) (w 0x4409f408d8b06 0x1c3435a41398272 0xe6c4f9413f8d62 0x150e2b285428b03))) (q (q (w 0x36ba2b2c7311a45 0x180c27e4583856e 0x43c6c446b18bee 0x364c4de410f800e) (w 0x260e34888068d6b 0x1dfc196835307ce 0x22e46c6875d14ae 0x218c6108a7310a2)) (q (w 0x161c1ca815714b6 0xf9c40349d7800e 0x295c3bf832d06a6 0x29cc45c8d8d0eba) (w 0x57c2d588631842 0x1efc3e0879909ba 0x1f0600383c30012 0x295c19683e71ba9)))) (q (q (q (w 0x29cc45c8d8d0eba 0x27ce00388631842 0x36cc3ae832d100d 0x214456788b5114a) (w 0x1c1e283e708da 0x48c0ef884a93f3 0x21446c683a709fa 0x1e0c45a88b914e6)) (q (w 0x169c26d84c113f2 0x31ec3d287a713e6 0xf0c004815f02a6 0x6ea1d3c0070f82) (w 0x1b7c42285e503be 0x363452b877f07ce 0x27cc53988b90fbe 0x296c4318c2117a6))) (q (q (w 0xf0c00489d7074e 0x13342678d050b0e 0x1e9c2608ace83bf 0x295c26e8157078a) (w 0x299c54b85a70b52 0xe9e00383c30012 0x21543b081df0b35 0x161c26783a7114a)) (q (w 0xcb44c186fe83bf 0x1d841e283e708da 0x16a452b8db30eba 0x2d945338a97115a) (w 0x161c0ef859910aa 0x2d4c1d941df800e 0x4413c81da865b 0x355c167820d041e))))))) (q (q (q (q (q (q (w 0x1d4c30f8b42874f 0x29a45338aca878b 0x1f062ea86868bcb 0x1f7e0cb8a8114b5) (w 0x212e1f383e90791 0x16a24c1ca371b79 0xb7417e49d7828e 0x3c09e49f380f6)) (q (w 0x9cc0ec49f9802e 0x16620ecc2410486 0x29cc56d860f0a32 0x1e643df81229503) (w 0x4ac0d64123800e 0x98c4854acb82d6 0x95c45f4af59182 0x33ea57acaf5049a))) (q (q (w 0x1a1a57dc38d082a 0x57c091485390a6 0x1dea091c15302ae 0x1be47284b198c4a) (w 0xe346f7849096cf 0xcf47044bb788ba 0x2c7c103820906ca 0x1540b1433d847a)) (q (w 0x16fa0b1c3cb0792 0x8ea657c06700d6 0x19042d44cbd8506 0x19145974cd9829a) (w 0x1df266ec0070c7e 0x1444335477d871e 0x1c0484cfb8cde 0x1e6600387988123)))) (q (q (q (w 0x1e72006c0070019 0x1c5ee479d800e 0x1e9e00387a697bb 0x1e9263dc00718f5) (w 0x1c40547a5800e 0x2036003880c9017 0x1e8a403c007100d 0x1c40147a3800e)) (q (w 0xc3e003830e9007 0x35ba4c7c007131d 0x1c6da4d1b800e 0x2cbe0038b2e9a47) (w 0x40a214c0070851 0x1c6b04103800e 0x359e0038d669ac3 0x37f23d0c0070f41))) (q (q (w 0x118c5a84007800e 0x35be0948a0496a3 0x2ca43a0872d1395 0x240404188da9b13) (w 0x282c2e688f89b27 0x4a40978a049b6b 0x2ddc12c8c489b7b 0xb526e2c4630c7a)) (q (w 0x1e9a3ffc7a50ffe 0x42410b821900a2 0x86208dc11b03c2 0x1c0de821700a2) (w 0x21cc08d8619021a 0x14ec27e88050fc2 0x1aec335866f19f6 0x20d4571882d0fd2))))) (q (q (q (q (w 0x46e3d2880a80a3 0x14456d884f13d5 0x1d446e28493105e 0x96452b8b730f06) (w 0x14631e84630f0a 0x31220f0ca7b07c1 0x1a4c4fa42178232 0x186604182f68a77)) (q (w 0x1444facdc91175 0x6c2028c25908c6 0x2b425b9c2870106 0x17dc6fd4dc58b92) (w 0x54c3ef462f8c5e 0x37563d384fc9b93 0x37be17f803705f1 0x24726fbc247102d))) (q (q (w 0x172c3464dfd8222 0xcfc1074e09852e 0xaac65243418682 0x2e7427485be994b) (w 0xeb401686a29c1f 0x1e745874e358756 0x9440a687de961f 0xb8427286b29c6f)) (q (w 0xb5c6144e3f8e66 0x30a639883db07be 0x3752650c4131941 0x10c0d94e43899a) (w 0x12e2726c4d50072 0x1c6c20044b98e6a 0x54c1e54e518e26 0x2b434d4e53871a)))) (q (q (q (w 0x1b1436085030d32 0x1b0639a853a8a07 0x2b02362c63514ad 0x1ac3564e5d80c2) (w 0x18d40ef4e5f8d5e 0x3b40d94e618e92 0x1c1c2e34e658362 0x140e39185029cdf)) (q (w 0x2cba738c7d70331 0x5ac0d64e758d9a 0x39e63ea8a709cef 0x17926d8c78f1b61) (w 0x54c2d64e7b82a6 0xf9426c8cb69cfb 0x39fe02184d4996f 0x3a061e686fd1cb1))) (q (q (w 0x365e34d8d970d31 0x6a2741c69110a1 0x19c66d4e85825e 0x3a1e0bb81b099b7) (w 0x3a262cc802f0245 0x3a2e03480651831 0x125a746c5c91581 0x1702747c46304a2)) (q (w 0xe5c1ee45c196ea 0x29142818a369d23 0x1014208880c8a07 0x82c01d8208946f) (w 0x2ba65748490948b 0x2172749c70907b9 0x88c42d4e958c0a 0x216e13584968447)))))) (q (q (q (q (q (w 0x237e094816711bd 0xf6a74bc7f9100d 0x2dd42e34e9982ee 0x1c441dc4e9b8306) (w 0x1ac2744e9d8e02 0x3a861b98b2e9d3f 0x304a751c2d31859 0x5047144ea58ae2)) (q (w 0x3a9e1c583c89c53 0x243a6e7cdcf0931 0x3aa6542890f9512 0x3aae22e8153160e) (w 0x9fc0b88ced1739 0x39f631a8e7c9d5b 0x1e9a757c145032d 0x13a2758c14702a2))) (q (q (w 0xdcc2484eb38972 0x2cba75bc4191d6b 0x1347404eb996ce 0x1ff2740c153009e) (w 0xb541c98ebb9006 0x3aee75d82d49d7b 0x3afe23084571015 0x2a02760c47b0969)) (q (w 0x18946754ec38b0e 0xb4c1e74ceb8f1a 0x3b1e2fa8ea49d8b 0x31ea742c0811d09) (w 0x343e44ec982be 0xe426a47c982c6 0x209423687a29d97 0xe7c6344825884e)))) (q (q (q (w 0x3ace75985c69d9b 0x19142d3854115a9 0x208c43a86169d9f 0x36bc02081369047) (w 0x12343c241379b5a 0x21d622e8780891b 0x3b462d584ed0331 0x1672769c1c30471)) (q (w 0x209a768c5871da2 0x13f2213c427061e 0x209e25e8eb109b6 0x3b5609884391929) (w 0x375276bc13116b1 0x12da76cc4cf09b6 0x3b5276dc43b0f1a 0xb9c3594ed58512))) (q (q (w 0x11e4155831c9dbb 0x140c1ef83e108ea 0x17fc3088dd49dbf 0x133427e4dd5823a) (w 0x36463a88d909dc3 0x1e0c2a0874f09f9 0x1b843c245418f0a 0x3b96057806c9dc7)) (q (w 0x3b9e3a883e70f05 0x185c43984db1009 0x17f45f446178a2e 0x189449148058c1e) (w 0x117c40348739452 0x3b842cc445588aa 0x133426e8ed89dc3 0x3ba613f890a9db3))))) (q (q (q (q (w 0x3752500c03d1401 0x55c6ba4dd58216 0x3bae36882ca9aeb 0x2ad218ec5030639) (w 0x140c44c4ab58a06 0x2ece2818bb29133 0x1ea2630c50318c1 0x140c60747a98a06)) (q (w 0x110e2818442981f 0x2c525f0c50317c1 0x140c6624b158a06 0x1d0e2818742998b) (w 0x2d32670c50319c1 0x140c6a14b4d8a06 0x351e2818d469a87 0x34f2219c5030865))) (q (q (w 0x140c5fe4d3d8a06 0x56281801497fb 0x2d121e0c5030781 0x140c63e4b458a06) (w 0x6e281801a98fb 0x33d200fc503003d 0x140c6cc4cf58a06 0x10b6281842c9b33)) (q (w 0x2c6a4b7c50312dd 0x140c6e94b1b8a06 0xcf6281833c9ba7 0x30a255cc5031571) (w 0x140c6524c298a06 0x8b40738b0e8a07 0x32960b3888281cf 0x2b1447e828511cd)))) (q (q (q (w 0x356e3958d5a958b 0x1092776c4591015 0x37841e044258f46 0x22221e0c43b0e52) (w 0x220a3d1c015003e 0x9dc45f4eef803e 0x12b2466c8cd0502 0x3bce55a8ef19636)) (q (w 0x213277ac42f1635 0x12d2426c015003e 0x9f45864ef79636 0x2d8c3aa8840961b) (w 0xddc2228b1b168a 0x2106394843b1db6 0x12dc25884751635 0x351c58d89fc9df3))) (q (q (w 0x23c24fecef9085e 0x24d277dc9a30232 0x130277ec8e70232 0x6c7774eff901a) (w 0xc842484eef802a 0x202a190c3ab1c6a 0x26ba780c4050822 0x16aa781c8fd0232)) (q (w 0xaa41de4f0589ba 0x47c4774f07855a 0x23fa784c7ad11ca 0x1b62785c9b10232) (w 0x83c3bd80990136 0x7400988889e1b 0xc7404f88889e1f 0x83c10481c30382))))))))) (q (q (q (q (q (q (q (q (w 0x57c7824f0f9e1e 0x2da477489209e0b 0x9cc13d88be96d3 0x242c14388c09dd3) (w 0x2d244884ee99dd2 0x1cac15f8b6c9693 0x303c1bc80d89e23 0x25c103820f0452)) (q (w 0x3c5605980d89e27 0x3c3a5a0c1731681 0x24e2787c95b181e 0xc72586cb0d04e6) (w 0x82404c8f178386 0x2cba78ccc0f041e 0xafc64c4f1b88be 0x11fc18e4c998e56))) (q (q (w 0x3bd4760447f8902 0x3bc60e18ef09d83 0xedc38b82bf1e19 0x3bd639484470776) (w 0x2792073c12101cd 0x3b5c4c349e58c3e 0x232a786c9891222 0x302c47848cb8aee)) (q (w 0xcf60e0833c9817 0x239409681351119 0x3c7e1cf84b89e3b 0x1e8a426c01b1099) (w 0x104435147a38036 0x11d418e4f218062 0x3c961cb84b89e47 0x342e6078d0b0639)))) (q (q (q (w 0x2c82793c34f05a9 0x3bd415b80a30e2e 0x1ca41db820f0776 0xb7c6984b2194aa) (w 0x3bce0e18ef29deb 0xe0c0514f298412 0x3ca410284ad0a66 0x2102779cef3156a)) (q (w 0x3b0477c48418f1a 0x3b82760c78d050a 0x6a26eacdd50f4e 0xcf2770c07b02da) (w 0x42c6ea433d82ce 0xdf455a410b823a 0x26764ce84b7023b 0x10bc6a1cb1b1a85))) (q (q (w 0x1e344ce8dd5887e 0x11e623c8f229e53 0x21063948de11081 0x390a791c35105a9) (w 0x200416a4e43899e 0x41c08b87a69e57 0x3cbe37087809e5b 0x14ea19ec01d0679)) (q (w 0x14ee39a8da719ae 0x3c3e16d82e11e1d 0xc72798c32b0755 0x3bc2644c47f1912) (w 0xd342484ef1998a 0x48463d8804869b 0x3cce2ce8599021a 0xbe2413c8270b4d))))) (q (q (q (q (w 0xad279acdef05a2 0x3c8c3c24f37864e 0xddc6624f23981a 0x3be677c8ce11e73) (w 0x2fd44c04f3b8512 0x1aca79ec2a912ae 0x335c3574c47988e 0x24ac08989069e7f)) (q (w 0xa2c2e781ac9e83 0x242c56c89429e87 0x248408988fc9e8b 0x3d261b38cd69e8f) (w 0xe5c14e8edf1a79 0x3d362868b149e97 0x37e27a7c14d1a71 0x37e62c38ad90c0e))) (q (q (w 0x308e3a4841b1845 0x3d327a8ce430b39 0x2b1c6324f4d872e 0x9cc62a4ac794b6) (w 0xa863c482a09ea7 0x23427aace5d05fd 0xf6c53d8f499e92 0x3d5e39883e10e36)) (q (w 0x32ca179c2f31a9d 0x39b44d94f598c0e 0xaec2dc4f5b8efe 0x3d7e03a88e09ebb) (w 0x3d860b3816d1409 0x10e452a85471de5 0x15e42bd88a08a8f 0x18dc12c8e2a9de7)))) (q (q (q (w 0x70418383ba9ec7 0x2282183c39b025a 0x1ec5024f658cae 0x18d47348a5a9ecf) (w 0x1ac27b5c1531ed3 0x1b7c37083d11e56 0x3b42795c78516ee 0x2b6c3ea8f6d9842)) (q (w 0x363a7b7c81b103e 0x1b4418e4d8f80f2 0x344c2dc831c9ee3 0xc041ab843312aa) (w 0xa34256495585fa 0x39863028e609ee7 0x110c18e83991c2d 0x21bc0b389449eeb))) (q (q (w 0x3de659a869a9eef 0x3dee0988443076d 0x311a7bec5cf15a1 0x3dfe16d82fd00f6) (w 0x2a9a4dfc9bf1465 0x1c6c3578c4706ba 0x111c7ba8e1705b6 0x385e15b82a90e4a)) (q (w 0x3dd63c086dd0d5d 0x28ca7c0cadd1d49 0x3a9270bc5a31c2e 0x42c2d04bcb9796) (w 0x35cc0ab8adb1c86 0x11741328e2b10fa 0x1e2c4ef86351d4a 0x2f2c26d84dd0e7a)))))) (q (q (q (q (q (w 0x42e39285870c0e 0x28a40858e171245 0x1dc434d410b9efa 0x25525e5c3b71a2e) (w 0xbf24aac2bf16d6 0x3cb427e4e1785a6 0x39c6738886a9f07 0x33e61a3844719f1)) (q (w 0x1a7c34d80431669 0x1c3438883bd166b 0x1b0c1ae82f89f0b 0x345c1db88e90866) (w 0xedc1cc8afe9f0f 0x3e262218aff8776 0x39d26c7c37f1b1d 0xac470b4e758d96))) (q (q (w 0x1874311801e9c2f 0x258e4b182fe9f17 0x268c0a98f691349 0x3e3e1a887809f1b) (w 0x22827c8c5790145 0x26dc0cd4f93838a 0x125a7cac07506ea 0x19147214f9786e2)) (q (w 0x3e6e26a8be09f33 0x2cda7cac2671f29 0xa4477c4b378b9e 0xafc7c28c349df3) (w 0x320664086ae9f3b 0xafc5528d131669 0x3e763928f9c9f3f 0x1dd425886d11569)))) (q (q (q (w 0x3e8e1428dd51f43 0x136c5838bd51889 0x11841a64bd58c8a 0x3e960388198869b) (w 0x4fa652c16d1949 0xb7c7ab4fa78dba 0x3ea63758e109eaf 0x3eae0a98f6f1ca5)) (q (w 0x3eb641b87b30641 0x299c3ea8b651da1 0x298c768c80f102a 0x3ec616f8c469f5f) (w 0x1a47d9c7310d26 0x173c6784fb59b4e 0x30a623f8c289f6f 0x1a7a7d7c1531f5d))) (q (q (w 0x296a7dcc7010e1a 0x181431a8ba51646 0x3eee66884c49647 0x251a6fcc11f1bf1) (w 0x3ef60b781731f66 0xeb27dfc2731d09 0xd5c1764fc19da2 0x3f1616983cc9f87)) (q (w 0x2c927e3c1411ed1 0x3dbc76883cd1c2e 0x2cba70bc38d0232 0x17f45974fc98dbe) (w 0x1ba44494fcb8c1e 0x18142c38749186e 0x2b6c54b887d0cce 0x202a7e6c59b10aa))))) (q (q (q (q (w 0x161c7e64fcf8fe6 0x19c27e6c6350c0a 0x30fa7e8c2690aee 0x30fe618860704be) (w 0x24be58d84a1125d 0x169c26d8ed91e65 0x22dc2fe8adb17a6 0x2a740aa815b116a)) (q (w 0x55669c8d4f0c92 0x24ea22acc7b08a9 0x373a54ccba51532 0x2a76133807506ea) (w 0x178a68fcd1f13a1 0x238461885e38ae6 0x91414482931256 0x166c56e86669e67))) (q (q (w 0x217c10a88ce95bb 0x161c2cd8cb31976 0x3ec210ac14d0232 0x2d3c65048cf8e62) (w 0x3ebe08c8fae9f63 0x3f4e128845b14dd 0x3f560a986351965 0xb4279ccf3918c1)) (q (w 0x1cb46234fd79bde 0x28a43f688fe988f 0x3e9e26c8fa69fb3 0x39cc4318e3d1255) (w 0x161c0a08f6114b6 0x2a5c3fe8f229c7b 0x133c407879d14d2 0x11741c68b55075e)))) (q (q (q (w 0x3ec67d8881a9e47 0x1e1429e83551a45 0x30843f788b90436 0x3d8c52d851110d6) (w 0x35cc31a858712fe 0x35ba1aac46304b2 0x14461448e5b1d0a 0x348e1368375092d)) (q (w 0xeb41d784110569 0x3d8e2fb8ed89adf 0x16742cd86170b55 0x2d3c56d8c211942) (w 0x161c1e5881b103e 0x2cc18e4617871a 0xdfc1bc831c9fb7 0x23de47b8a5a9fbb))) (q (q (w 0x15dc1368ae71a45 0x1e3431a8a2e95cf 0x3c843b44fdf93ce 0x1f7a790c119075a) (w 0x30227f0c11904d6 0x94c470894d0706 0x2092604c24504d2 0x2a145928ee7064e)) (q (w 0x30e460489d11f5e 0x30843d9887b1172 0x110452d886b14ce 0x24ac3ad8fe113ce) (w 0x30e2412c587187e 0x2bda61ccadb10fa 0x13b475885a71aca 0x3b642d344ed8056))))))) (q (q (q (q (q (q (w 0x13b40ce87cd14ce 0x13b60a38a030b0e 0xa5c79486491299 0x2bde483898113ce) (w 0xd5261fcac10d6d 0x9cc4a680510822 0xd566fc892b1406 0x2532003c0070d61)) (q (w 0xe0c4ce88e1039a 0x24ac1448b930882 0x299c56d887b1862 0x26042c38a5b10c6) (w 0x20b43f482189d63 0x1f6c055836f037a 0x35cc3d28c7b1016 0x118c0ad8411080a))) (q (q (w 0x9cc470894d00a2 0x24ac5018245050e 0x2ae090810d1bf2 0x3bda10cc4531dd9) (w 0x267421f842f156a 0x117430b436f84fa 0x100c107442f8c7e 0x1354265803f1702)) (q (w 0x47c6298ca088a7 0x185e2fa86251256 0x2e4c22083771689 0x39560f28e5498a7) (w 0x38da055c0ab1cb5 0x167271bc94d0c92 0x161c3178c3909da 0x18d47f0826b0232)))) (q (q (q (w 0x21ac3d98a6289db 0x372452d88f70916 0x122e0a9838d0232 0x21ac3eb80750329) (w 0x6560a6811914b6 0x1f0261cc41d14c5 0xa14316818d0b46 0x11446214ee7945e)) (q (w 0x23847298a630706 0x217c12d88210f66 0x189465d859b1256 0x161c1428ee70bea) (w 0x96e0a98a2f0232 0x6342d182910f81 0x310e2fa862d145e 0x11ac5a78c391015))) (q (q (w 0x29bc3e789a908ca 0x24ac1238a710c22 0x96c4a682151886 0x109a10ac1531406) (w 0x178a12dc3e7064e 0x23844958c310c0e 0x9142c3828104ee 0xc9e31a898113fa)) (q (w 0x9141468ac711c1 0x109e31a898113fa 0x5342138f591255 0x46431a8327129a) (w 0x181c12f8cba864f 0x11961368c64884f 0x202c370837112d5 0x56c20884050f4a))))) (q (q (q (q (w 0x1c2cc415b80a2 0x59c0b68878800f 0x1f840de821c88d7 0x3cac358800500a6) (w 0x11bc6c886df07a2 0xbf2029c5f71b0a 0x217c15888211d46 0x3d420dec59d16aa)) (q (w 0x21ec56d8543109e 0x18bc2b8866f10fa 0x173c515421d8b0e 0x316a2f1cc3b0e8a) (w 0x3c140af886b1042 0x272c70d8a2a8c5f 0x133c3d384c08fc3 0x872260cb81038e))) (q (q (w 0x9ac3ef814702a2 0x21e631389e4909f 0x18d40ae8d371b09 0x47608e84b09353) (w 0x21ac3bb87b318c5 0x161c65985a90bea 0x47425b49e58232 0x29c61428dd5023b)) (q (w 0x2d1208ec2850239 0x1cb47be4ac786b2 0x2d164cc88ed132a 0xa8261ccc3b1455) (w 0x3d8c2ce4c438882 0x299c5b28bc90b36 0x318e2c3880f102a 0x8f2577caef0b35)))) (q (q (q (w 0x157460c4c65956a 0x315a65dc6e50ab2 0xd8c1b383691782 0x1cc44e54d378dce) (w 0x166a6c8c73d1876 0x2ad26eac5871f02 0x3a8e76d84b1088a 0x132438d871918d1)) (q (w 0x34de65d8d369db7 0x31fa60fcc1f1be5 0x70436885b91b6e 0x15742ac8b1f1912) (w 0x2c7e0b786930dca 0x1b9c560836318ad 0x47c3038dd49dcf 0x2c7e58f8ee69ddb))) (q (q (w 0x392c1ed848119ad 0x2c7e0b78b1f05ce 0x25e42208c7d0965 0x1d54228892511b6) (w 0x27c4213824504d2 0x161c0a98dc913ca 0x3eaa213c1190c6a 0x39c452d44b38232)) (q (w 0x13641698c5693cb 0x390e25d8e429ce3 0x251c6e482451f41 0x91c3ef4ef79396) (w 0x23da3efc14d0c92 0x310a794c64908de 0x1b744744c438e42 0x1dbc52485989e57)))))) (q (q (q (q (q (w 0x1b9418e4a498bea 0x157443b83889ea3 0x3b9c1808f7f0a9e 0x694235816d0582) (w 0x26a449c8b0d1a6e 0x245c33185a30786 0xe2672786dd0d26 0x26f47ab8173119d)) (q (w 0x277c3498f5d0712 0x168c4c58bd71dda 0x23cc4f087210b0e 0x2cd47c34389980a) (w 0x277c4f082bf0d26 0x11ae4af87211316 0x301423583891349 0x1c842d18c6a8713))) (q (q (w 0xe261c4818d0cc6 0x1c841c48aaf0e79 0x11ae65181988713 0x21de51587ed1201) (w 0x299c629887b1d8d 0x35547768a5b124a 0x26647ce836f1366 0x24044bc8a330c6a)) (q (w 0x1e2c398872d0e42 0xe2439688770712 0x4045518ef690ef 0x109c4d9843b0776) (w 0x1c4438587210c6a 0x25e439889cb0f16 0x37dc4d944278e5a 0x26647d18f9d128e)))) (q (q (q (w 0x109c5158c43124a 0x1c844e589791466 0x1e2c398872d0e16 0x1cb44f0838910ee) (w 0x2dc18e43898712 0x21de0ae8f28884f 0x24aa4afcd351255 0x2abe79982890c0e)) (q (w 0x6b243bc38d10ed 0x3754080887b1c52 0x1a7a586c5871d4a 0x2742602c6991dd6) (w 0x1c9c6024c6b93fa 0x25340ae8c6a980b 0x2abc4cf836f1d62 0x31ae4c085870c6a))) (q (q (w 0x2db2629c62518a5 0x395426583b10562 0x24ac08f8cb30b3a 0x1fbc3d98adb18a6) (w 0xe3452d886b10c6 0x25344e8815d08de 0xdbc4fe8af70e4e 0x28bc14b899f1472)) (q (w 0x2604483858718d6 0x1ec288436f8712 0xe3402945118362 0x14c45489d080a7) (w 0x308441087ef1172 0x38f452d894d10d6 0x2c3473985110282 0x2abc776899f1256))))) (q (q (q (q (w 0x1e347ef8a2f0ba2 0x8b42c385a306de 0xe2451f8389120e 0xdbe03386b280a7) (w 0x1a4c55282bf1669 0x26e421d899f1472 0xe2451f80531666 0x14461ce8d3080a7)) (q (w 0x1fbe5b58b1b05fd 0x3d7458d850305f1 0x2a963498b63057e 0x14a557c87d0ccd) (w 0x34ca029c3891486 0x24257bc27d02de 0x1eea048c1ed0126 0x3cfc359409386ba))) (q (q (w 0x290c31a8214961b 0x27940378e16842b 0x85608c8153042a 0x298a599c7271471) (w 0x1fdc5b5cb251e6e 0x31ae3038dfa98a7 0x85269acca30765 0x65210ac0530712)) (q (w 0x91455e88e10c92 0xc9c51789fd12de 0x26e44cf821513a2 0x65602983891302) (w 0x51c4e88c090439 0x267c412815302a2 0x464776892b0882 0x290c4dc8fdf145e)))) (q (q (q (w 0x6543c680530712 0x24c3728f5480a7 0x234429d86c105be 0x267c7cf8a38832b) (w 0xe24029843b0e52 0x782029c38913ce 0x254418e41e18e6a 0x8765ae8b76842b)) (q (w 0x4fa193c2d31f4d 0x13645d386dd05a6 0x2a5c5e48b770f0a 0x217c42a882114ce) (w 0x24021c4c45d0c6a 0x5447cc47e18fc2 0x3b642c385ab0b4e 0x25463228822904b))) (q (q (w 0x3c0255ec47f1131 0x1b847e44b778f4a 0x35563aa8f709813 0x1dec368847f0429) (w 0x1b3c3138772842b 0xe440a38fc09c2f 0x38a669b8e4e828f 0x272a72ac96b126d)) (q (w 0x3722758c6dd1c9e 0x3c60f4ec784d6 0x1ddc6aa8778983f 0x13546024d55981e) (w 0x3b62775c00f1db3 0x329c4cc4ef78022 0x2c7e1398b1e9e53 0x11fc18e839d1759)))))))) (q (q (q (q (q (q (q (w 0x213e31a884e9e67 0x3c2ce84cb1809 0x14e42a18ee710aa 0x265472785870b46) (w 0x26643498f290f12 0x3f1c7144c05932e 0x24cc5a48b1f1312 0x254c02984890b46)) (q (w 0x254e4ca8e4f1222 0x25ac58fc3711e01 0x3014422895300a2 0x265c4cc8e4f0dba) (w 0x17dc3018df9131a 0x265442788ed1baa 0x14c794899b0f12 0x9640ad897e909f))) (q (q (w 0x56c4a9899882b7 0x48408688ed132e 0x37e42b8884f0232 0x1e244cd898d132a) (w 0x3552427c0531e52 0x213c4c349538c4a 0x204e0978812909f 0x165a10ec21d1891)) (q (w 0x357a07ec0fd0bde 0x2ba41d645ef8996 0x267a4c6c38d08ba 0xda461f4ae9909e) (w 0x37125a4c0bb016e 0xe5c0f14c058e5e 0xa8639082a083c7 0x2f7261fc7271c2d)))) (q (q (q (w 0x163466c4bdd897e 0x37163998de899b3 0x17026f4c7371d35 0x8b458745c18e6e) (w 0x39e08c80e6961f 0x73270bcf071f11 0x378457f4e9b8c7a 0x35563938d5495ff)) (q (w 0x2eca4a9c72712a5 0x9644bf4bb39e0e 0x3ab632a8eac92ff 0x3e124cec27d1339) (w 0x1ae473a4ee78e02 0x3ca60a58fd29ceb 0x2d2279fc72b1f3d 0x3c1c69e436186c2))) (q (q (w 0x77e3a481de9693 0x2c8269ec2771de1 0x12f42a04b21888e 0x150616f8f0e897b) (w 0x3c4a10ac7270429 0x111c59c4ef18026 0x10ec4204f078e52 0x363e13a8d8e9083)) (q (w 0xcf2756c5cb1d59 0x9dc2a3433d8252 0x29c63c68a708a8f 0x12f23efc1130fbd) (w 0x303c10a44bd9b66 0x36ce13a8ef0842b 0x31aa778c45110b5 0x12f46224c6b84ca))))) (q (q (q (q (w 0x55c5338a970f4e 0x12444f8882d02be 0x33c44cb44bd88ba 0x3c4e2d185d31e1f) (w 0x18d47898c6b1e19 0x31ae0298587132a 0x31ac786c7891875 0x31ae4cc83a50e42)) (q (w 0x231c13d8e29132d 0x574476893315ce 0x18d47b48ec70282 0xf0c24485a3132a) (w 0x3c4e0298c6b08ba 0x1a2436785791099 0x111c31283c50ef2 0x315c5348ec4909b))) (q (q (w 0x389453e84d90f9a 0xa0c426891104ba 0x3e544cb862d118e 0x1e2422e815313e2) (w 0x14c55189331e26 0x3c4c3318b4518d6 0xc7253ec84f1332 0x85438987551eba)) (q (w 0x1afc35e886c842b 0x122c729842f1042 0x2422e8587071a 0x122e0a98f690786) (w 0x1af67ab81731f65 0x21b613380750339 0x9025a2c7890ba5 0x1a41b382a70cea)))) (q (q (q (w 0x311c62b86af1a1e 0x1a4c39682db0166 0x1c846c442a78506 0x174c3c48d908ceb) (w 0x63439085a30cea 0x1e2465389b298d7 0xf0c2458f8d135e 0x14c244875b18d6)) (q (w 0x5bc4bf894498d7 0x15c45198f570282 0x852687c9c91452 0x36264a38c290622) (w 0x21f452d8e450282 0x14c42a8adb14ce 0x3ef46c44e2592f2 0x317c533887b1c8a))) (q (q (w 0x17d4712859d09d6 0x15c46fc8dd5124a 0x25e402985870c6a 0x26cc3f085a30d7a) (w 0x19d42e98d0f0d7a 0x1f860298c6b0b46 0x5047748e29126d 0x21f452d84651c8a)) (q (w 0x168c42a8adb14ce 0x271c2b886350912 0x1bdc246866e9b13 0x3084447887b1172) (w 0x317c364886714ce 0x167426584eb1c92 0x18d42b889cb1b12 0x268c4e38df91d62)))))) (q (q (q (q (q (w 0x168c2e98d0f0fc2 0x123602986750b0e 0x1e242e78cc311e1 0x31ac3908675091a) (w 0x174c5eb8900891b 0x26fc43747e18e42 0x237c04182b110cf 0x55c46c8fbf1e46)) (q (w 0x2514491814102be 0x21dc6fc88f715ce 0x11742c389b1071a 0x1dac5b649bf8c6a) (w 0x35ba1c4c5870712 0x6f426787990fee 0xe2451e8d9318c6 0x57c0ab8f230562))) (q (q (w 0x161c1c688f715ce 0x1dae31a845d045a 0x2b640a08ee91c51 0x2f4c5718a5b08ca) (w 0x1e1449a88b71172 0x23de72786dd1352 0x18d44df876b1366 0x8b424485870b46)) (q (w 0x6f23b5c45d0786 0x300c26584d50072 0x390a0dec69316da 0x35d47828c450c7e) (w 0x203c5348a670a86 0xac45aa83af09d6 0x26bc515838d037a 0x1f843b58a29145a)))) (q (q (q (w 0x31ac39085870b46 0x29f4029848d08ba 0x178c6538900837b 0x6f43c486630e42) (w 0x69c5a241bd98d6 0x3e747738bcb0e82 0x12363908955057e 0x168c33a8d0f0ba5)) (q (w 0x4ac0d388668bc7 0x2f5c0858f870266 0x28d43908a330e5a 0x1f84085c9f712ea) (w 0x28a431a85e31d8e 0x1dae02985a3091a 0x1dac3c48c3b1465 0x168c53e81bd091a))) (q (q (w 0x34dc35741bd8e42 0x316c616814105a6 0x1dae349872d0912 0x1f863ba8959096d) (w 0x219e385871707c9 0x3e4a4acc6511ec9 0x2564120823d0176 0x12044338b190d9e)) (q (w 0x189413c821505ae 0x260420184131256 0x26e42768a2e8177 0x6f4521890700a6) (w 0x1d3c6138824842b 0xe2c2608b81075a 0x5fc05d83e5028e 0x3d74560847f0092))))) (q (q (q (q (w 0x369c36086930aaa 0x161c2d1873505be 0x290c02989811406 0x85451f81bd1472) (w 0x6f44838ae91372 0x14c3ad848a8177 0x14c05d8e36828f 0x26e4483814713a2)) (q (w 0x2ee0de8b33037a 0x28fc3498f5d1579 0x2ec4c0816f1472 0x28fa0a3c1bd15d2) (w 0x318c1d782b10712 0x290c5018f6902ae 0x28e43938053071a 0x27444dc8a2f037a))) (q (q (w 0x27c210ac1bd028e 0x114a1c4c45d085e 0x1c9c5b68c03166a 0x18fc4a8442f8d26) (w 0x2d545778f23099a 0x161c0ee842f0562 0xe240af8157071a 0x2cba217c75b00a6)) (q (w 0xdc43a787510a86 0x130440784cd06e6 0x104c6508b81131a 0x57c51f842f1256) (w 0x280c3ad838902ae 0x185c51c86631486 0x51c4e8838d00a6 0x2ec13f85871372)))) (q (q (q (w 0x2d020a3c1bd042a 0x14ec3728ac106ce 0x28e451f86c11b4e 0x26e42d1887713a2) (w 0x51c4a680bb15d2 0x348464440bb837a 0x300c765414788fe 0x28fc3498f1112aa)) (q (w 0x28e44cf8215857e 0x28e205dc1bd0176 0x87424941bd842a 0x8760898910842b) (w 0x38aa1c4c10116b2 0xe2447286350c0e 0xe260808b590b0e 0xe24132826b11c9))) (q (q (w 0x26221c4c1411e8e 0xe245a4442f9ed6 0x1c84080873116b2 0x14a1c4c0530912) (w 0x26541c488ed085e 0x39121c4c0bb109e 0x299c43d8f450ae2 0x161c2d18c8d0b52)) (q (w 0x2d240b781411dae 0x1c8439880530912 0x78c514442f8202 0x5a40b9842f1122) (w 0x14c42784891692 0x1cc439080bb0202 0x9ec463442f8712 0x5044cc8ae71c52))))))) (q (q (q (q (q (w 0x2a8c7b4845d1266 0x168c31a89971312 0x10bc4ca80530912 0x348a1c4c99f0712) (w 0x10be136857715ca 0xe9a03ec07d0355 0x1de41a587550676 0x18941a38447078a)) (q (w 0x9fc69643a78f12 0xa740d981af059e 0x2b44388889f077a 0x114e39085cf1c36) (w 0x114c10ec21d11d9 0x2ec08083a70b46 0x33e21d3c84f0712 0x356460544538e42))) (q (q (w 0x114e3c4810108a6 0x1a22240c5790d11 0x9e432b820f1f22 0x122e4828aa311ce) (w 0x24cc31682831099 0x3e5455189f1118e 0x1b3c245815308ba 0xd2c3bc82c50592)) (q (w 0x1e243128447078a 0x404229821d00a6 0xe9c42783890176 0x8761c487891a2a) (w 0xe264d1811f1229 0xe9e4d9811f1249 0xf021e2c6e116bd 0x8744cf43c1852e)))) (q (q (q (w 0x1f44740819a843b 0x20b44188a6914ce 0x122e08c8f8c88a7 0x3f72260cf0b0175) (w 0x13b61ee82ff073a 0x240445e82751c51 0x11747b4814115ce 0x2ca477d848b0c6a)) (q (w 0x1c842d184c10ba6 0x3c0c02984891e12 0x1bb45af45778176 0x4840ad84630dea) (w 0x8b448188ef021a 0x3bf431b805317a2 0x15de05d8f030aee 0x15dc2e98b290915))) (q (q (w 0x1c8405d85a31e06 0x2322245c0530912 0x3e545498935054e 0x254c22e89b31546) (w 0x330c77d81530982 0x8742d1811912ae 0x122c3c480530e42 0x12f2260c0bb1e12)) (q (w 0xdd43168f010a1e 0x22f412087a50e86 0xa9c1b3804900d2 0x1abc62386b306c2) (w 0x1cb43498a9305b6 0x21dc47382791202 0x3bec47f8953068a 0x23bc08681211986))))) (q (q (q (q (w 0x130411688eb1206 0x168c029848b0f12 0x2ec7848721043a 0x122e3908d90854f) (w 0x3a147708c691115 0x251c7b482730282 0x1c3c0808a2b074e 0x122c43b873d0e22)) (q (w 0xa9c39080bb1876 0x311a245c053043a 0x292413985411dc2 0x1a4c1c48d89126e) (w 0x4042c385a30d7a 0x47c029821d054e 0x3d721c4c48b0176 0x3d4c6148fbf1db6))) (q (q (w 0x272c4bc89471f7a 0x4042d18389074e 0xe2610e82a70176 0x271a0adc57102b5) (w 0xe240ad8a2b0d7a 0x8b410e85a30bc6 0x43402982a7031a 0x343a1c4c0bb0242)) (q (w 0xe2451e89cd0d7a 0x14c153821d0b46 0x230471488d88713 0x3ba40d480831b26) (w 0x18d47b48ae70282 0xf0c244818d0b46 0x292410443a788ba 0x140c56d8c0f0386)))) (q (w 0x3d74623881b05b6 0x250c349876b1dc2 0x2da451589211452 0x161c2d183a712e2) (w 0x14c43b83c3023e 0xe2405d8101043a 0x1c4c2a70916 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,462801633251024666592253287776828581388294),(4,1491011),(5,7969754636150751002757),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(40,436884902009806879),(41,139094060081216),(62,65287897906426778783719557),(69,92369178460297),(70,15034097808),(72,3166850113202627106908418604445470220431294481),(73,1040457420286337199),(84,8191075032088661450767),(85,1520403212788034564587890339444519184583681352083186049045),(86,13691822245),(93,139094060081172),(97,968374537145360519),(102,1121523314164293729),(103,92368640614409),(104,19647332235249081641074710),(115,25691666153878105062809606),(117,12544200348019135275027),(119,115461603292203209733185598),(126,14363025563),(129,168797668150216573936684183442075429158916),(133,42041886251244641789678029460061462583),(135,14942159953224739758086),(141,262463237744553761983627837444),(142,77379554359467529997664415),(145,215421516141055859897210675204),(155,76471679358095995268432018),(156,98966516727957),(159,130857387475110),(163,4503148070054836992469201363058833),(170,20771337584984557126073203829854609439),(173,2150175604651270268310768194830340),(176,77380587521266241387331744),(177,6288235297788053268561628361850898),(197,7896021713497137275014),(199,1535760461839351828),(201,1585389670891126816),(202,8523427210627657425065),(219,37782141979264944538116125),(220,105565935476894),(222,139104865394857),(227,36875853429412795251048468),(228,66196437058138960729112723),(229,75564874335441879278280851),(230,1585320401456848913),(231,1950087779065298964),(236,4503234731298638596562915014361230),(239,4612109407375734775863),(240,1071983717189468310),(241,1031424932129742981),(249,1121499673456427156),(253,62870636581021727692275848),(266,28412155116929533650141204),(267,210469454010749894714980565017),(268,14905446628856175190060),(270,139099495915605),(272,29319845686869884097691656),(273,74357424408491479600349390),(278,548888),(301,307041168638461097597651427356),(334,1098977826827509908),(335,1121520014555783321),(336,9335178538108174434461),(337,41875671944170399535920279178701938843),(338,3309667),(339,9335173996570496131157),(346,160531650748420),(357,810742502202318980),(358,1026919682631073957),(359,1026915284316102788),(360,1026919682631049348),(362,161631296610310),(372,819750800968704134),(373,1035923583082487942),(374,1035927981531652230),(375,8191075032088595030158),(377,4612077876679644028959),(387,6936791010669057196179),(390,4612077878328575647766),(391,1806001728584532012),(397,1139547611432755381),(398,102266259734690),(400,53175366976982292148548302433423605766),(403,127001042673703),(406,1535760461839237140),(411,19647332212727234408218646),(414,67103500276667713489936531),(416,8744747577974843482260),(419,9335178538108174377117),(420,86441664311034065799340054),(421,77380587498732848476881044),(422,14094753691269427855407),(426,41209333716120272113562636369250394134),(432,74357461319992923332534415),(439,9076838540037124710535),(452,76473745578079281073528885),(465,837769598330101906),(468,1866130252360779871084523250941964),(475,103366241058964),(480,633901773084934039686385827993),(482,3468280653921256857632),(483,815244452427899013),(493,104465886920854),(497,2892057),(502,1270082716897075218),(503,126035017979635242799349786),(511,9076770979996205965462),(530,262462633392378466706752110620),(531,6862963503626974257287),(532,307041168527758110209454997532),(534,9445602249538486378641),(535,436899745752399889),(537,1139514621721690274),(545,851279847053607069),(546,1153060604975915181),(550,9298023808193998979227),(551,1135011022027219100),(553,97019507005258390101475335),(554,2150098845719631791801134055735300),(562,1585320401457127441),(565,1391626030229389320),(572,869299743725289634),(575,860288145685758111),(576,77379554490089513927573649),(582,9335174023512692531369),(586,19647332235236435579551764),(601,3210116308882340356121),(604,1040432131183288470),(609,887298196832829572),(610,896305396087570564),(611,950348591616016516),(612,124804368744580),(617,15302492357),(618,13691822212),(619,15302434948),(623,1468220762757849094),(627,141302277578817),(628,126457663250566),(630,609123930057108320721227096200),(632,309514329667054472000648224793),(638,15053020595190753755202),(641,1040433780048076967),(642,932334193106534532),(644,47153420190267051738824764),(645,986377388634980484),(646,9076667379610442653865),(648,1040435980078080166),(652,14020088513049064480837),(654,15053034108739421585474),(656,126941195970631135958433804),(660,67707446749699107198189704),(669,1040457420286312617),(673,27716673615),(675,58337349278957948676317332),(676,140754468937943),(690,616563055420211393316076634262),(695,1585320400853245984),(704,1031423831812808851),(705,9334921796642577686697),(715,119861130453138),(719,77379554490087314904318097),(727,1396146124611641369),(732,1139536614974136484),(733,14966907031),(735,999917878962077846),(736,8191327264456335212694),(738,11363464594523139842073),(750,869295345141883030),(754,15237433991081509568534),(758,1540340480276619286),(759,15385471813333629181972),(760,11806353092076257116189),(765,1585320401255530525),(780,6494015113553259995281),(791,3210102799732725686279),(793,12986944727088862855199),(814,1008928926440472731),(822,240188780772685948737334542358),(826,139104932790326),(828,76473782561664169179316385),(840,3252323),(842,100067639189659),(846,129757741613220),(849,2435168396455438237700),(856,123314344747336099095494722),(858,7932964725840985636894),(862,75264155698214694632628377),(864,1071983720276615337),(865,1139542110049312935),(866,1720443783642538046),(867,138555311210682),(875,138554371768524),(876,130307430383788),(877,138554371571884),(883,16040706222),(895,1927607717301207090),(927,1896066026362781764),(930,17181909208),(934,1711436584052072507),(940,1121500773102297238),(946,15385147558008279416877),(948,11363577184513824161817),(956,1153060608667254972),(958,11363577188362718978073),(972,1751936540138848260),(973,623969536944935862578318843929),(974,1769950938648330244),(975,62870636653085369849487502),(976,51177427936563469212387987540404125700),(977,981897982156128310),(978,1823994134176776196),(979,1842008532686258180),(980,76171514145718916993065096),(981,15385147558008749203476),(982,810733700538114069),(983,418473304254869884976769581088),(984,9003042556543501901988),(985,3547445),(986,77682819084263437972709545),(989,1071983720276615343),(990,3481873),(992,633900261816965561004399526040),(994,29319919496380670149894164),(995,3252503),(996,421964425521710937570674693505602948218884),(997,14094852763866106617878),(1000,3449113),(1002,3514649),(1003,3547417),(1004,3219739),(1007,391859898906026009),(1008,5192923331761572794904767146459296),(1010,3514653),(1011,3547421),(1012,3383583),(1013,4058720597062372016160),(1014,136904298733721),(1015,869296994006646920),(1017,3318049),(1018,3350817),(1020,3252517),(1023,2435177404754204606468),(1024,3350823),(1025,1769972931565568044),(1026,119688268305299409180672066),(1027,1783483730447679532),(1028,65289927183388373549236359),(1029,1819512527466643500),(1030,1842030525603495980),(1032,12950091770787864870978),(1033,66497856775238581711151237),(1035,3136194219649335025689),(1036,193520556818524),(1038,3449143),(1040,3547447),(1041,2515281263158786803703400460992540),(1043,56826646987983072070398316851113418756),(1045,8523427204028507168902),(1051,3547457),(1052,3252551),(1053,16913375373),(1055,562996686222671901),(1056,9335065917328211648672),(1058,14942340130748496445506),(1059,124826092304153396034289690),(1060,29319661241973536102719517),(1061,1396149423549374502),(1064,1878068121400131634),(1065,9445746396616225054880),(1067,9187491976835109216406),(1068,4612100396326377136148),(1069,11806353092076257017881),(1070,4612100396326712680473),(1072,1121531562246447257),(1074,4612122915425703477313),(1075,1130507972356915350),(1076,209463475421276),(1078,1261043631469527057),(1079,125354124558468),(1080,80273342496852),(1081,1139536064882147356),(1082,1720442135247331383),(1083,391859900516835359),(1084,9335047910077265846336),(1088,436896996973076502),(1089,1134987379439861884),(1091,963850593599782998),(1092,819735405523927094),(1093,126453636186244),(1094,684627416702812184),(1095,3481969),(1096,1008886589873487968),(1097,37783433354950489835978772),(1098,810728206269186100),(1099,657604719426961424),(1100,1040435979809554582),(1101,549492486222389279),(1102,557135889458790364289495687303),(1104,136354073264332),(1105,7268841412844082880644),(1107,1711436586065240109),(1108,1116993323170717828),(1112,19647332235247982129479712),(1113,15385134050509878386741),(1121,123159866687513),(1122,1040455772025577638),(1125,819734303528853558),(1126,725166955476254736),(1127,75264155684703895750516870),(1128,1040455772025577641),(1135,6235715655576511996049),(1140,1121527164602957921),(1146,9224493560170953719986),(1147,839223379404272618642311738151217564644001844065078904838119380934708),(1154,981897982155882520),(1158,12544348973408069525524),(1159,115767265224433358701256726),(1164,8117436686676624883865),(1165,864796143695265936),(1172,3579051186508106293273),(1175,636375536251859229494211821730),(1176,689133764974657566),(1181,14093875475599671697463),(1182,703187724824897537175839735820),(1189,113260906021007),(1194,1139536611954204808),(1196,1117016417612955807),(1198,135802303979668),(1199,614065411171605322287152537631),(1200,7969961822626344386713),(1201,8412526038464355958916),(1202,1031424932129833108),(1203,9187514495383337353363),(1205,495449289687171103),(1207,9335065917328345809041),(1209,3579051200253008257049),(1211,563000535318634528),(1213,5071206587893929989214439466221718),(1214,1585355586030764112),(1215,3579060207452061687830),(1217,125358956986572),(1222,2398346975800010866708),(1223,119998505593084561080893444),(1230,77378373745318368619258009),(1236,4058720593214215479327),(1243,1265547233580154912),(1248,9002835366219214913669),(1255,864776896871931929),(1258,240180014953599021312559521812),(1259,12617996332616565071891),(1266,28412966877232324765974536),(1270,810733703222796349),(1271,7969961814377993674887),(1273,824251651548455047),(1274,1724914395572043808),(1276,98966516703367),(1278,77380587377132908953485472),(1279,93091900179186579986096153),(1280,98967322140813),(1282,136349240836228),(1284,9076798003793396162710),(1290,119860593524820),(1297,1400667318371532822),(1307,15089914069593136472110),(1314,8117414157133615939717),(1318,37782326356633689086378022),(1319,18740379517029239962648584),(1320,968378385771700374),(1321,1153058410180960472),(1322,846776247090651269),(1323,210015110283326),(1324,1720443783440949279),(1325,1540282755446382614),(1326,114860497212369227316109380),(1327,210013029818430),(1328,7047444454062500708488),(1329,11363577188362450542617),(1330,1040432130579267720),(1331,3383639),(1332,3383607),(1333,136904567357623),(1334,18740379584583234373206036),(1335,25691961310803128658108438),(1336,9335065917327406284959),(1337,3416445),(1338,37782916796576829731733536),(1339,37783433354953239219109968),(1340,4612172460519766794272),(1341,130857387319462),(1343,544759509646406076895413289100),(1344,15385147574503101579341),(1345,1589822349669490710),(1346,1544786353395785750),(1347,68010194893611054185111712),(1348,1540282755446104086),(1349,1396149973036736534),(1350,16040444047),(1351,864796143829500051),(1352,1531274456680013844),(1353,1153058409308528856),(1354,9076897086833086128283),(1355,3383679),(1356,37782510945686460199043127),(1357,563001636642340924),(1358,292766962805800977),(1359,56826191963905616159858828),(1360,689133764974641182),(1362,76473081517817778801025186),(1363,792726454291079303),(1364,563003283292282909),(1365,36890498926227297430136111252773191822),(1366,227056533880894),(1367,1873550777609060432),(1368,1157562001754161216),(1369,9445872512251077689564),(1370,869299742987010207),(1371,7969862721992052097160),(1372,58337607564905675761115289),(1373,1153060607593439420),(1374,8523220015354494574742),(1375,2531613),(1376,117661570228358),(1377,136905708208309),(1378,869283245211238424),(1379,633901773675207330947912835234),(1380,3137889),(1381,7969961813278951940243),(1382,614092616688596178394959511687),(1383,1860053722890649650),(1385,3449141),(1386,210015110414430),(1387,1855536379099480096),(1389,3416405),(1390,29319919527918515348176916),(1391,3579082729299630407712),(1392,194071185047614),(1393,3514721),(1395,436900845264027665),(1397,3449173),(1398,1866192158128120523177374324523020),(1400,1139545411805610156),(1401,77682819084264537685663913),(1402,711654512695975969),(1403,9445602261084432228505),(1404,563003285574426694),(1405,4612122903329062166566),(1406,210015110414398),(1407,9002857884217687482516),(1408,19647258394216945212899348),(1409,1153058408234393753),(1410,1720442134173589559),(1411,1720443783441031223),(1412,1040457422433755271),(1413,1400686561704026167),(1414,1108012517094178982),(1415,16321605477540953080250372),(1416,12986944727088527310875),(1417,2629943),(1418,869298644079460514),(1419,57429843203460139597349006),(1421,869296994543542434),(1422,1441187618577842208),(1423,14905446628856040955953),(1424,76472675473262179528188052),(1425,4612122915425703395350),(1426,11363577185613537116185),(1427,136905640345652),(1428,136905573990583),(1429,136905708208180),(1430,16980549716),(1431,262470492037476332793191841836),(1432,1153060609539711191),(1433,16980574453),(1434,1099004218327728277),(1435,9187491964738669551769),(1436,1098981675319402643),(1437,9445872513898734166197),(1438,4612100397425888780319),(1439,6936768500367971418221),(1441,9445872513898734067869),(1443,815235655193903188),(1445,1098981675453816980),(1446,105015844151461),(1447,3416373),(1448,1441187618913247257),(1449,2793781),(1451,1071983718196240553),(1453,855784546259771542),(1454,3137857),(1455,4058707070319363227680),(1456,29319845709414273399390228),(1457,1031430430090764457),(1458,3514709),(1459,210013029818447),(1461,93098061391701701283749892),(1462,1099005318040944804),(1463,1139534415481462938),(1464,8302007728899599098006),(1465,7969754634501483577489),(1466,116010759012502),(1467,2150098845719558045365482201071620),(1468,9335052421375286984858),(1469,138555177214076),(1470,1531270607113969684),(1471,1040428282288341127),(1473,9224371956933029240979),(1474,1121531563521876183),(1475,14094852755069543628822),(1476,3579060207451860369430),(1477,869290946692694152),(1478,7969862734086948462728),(1479,968374537145335958),(1480,118208439959606),(1481,9445872482559699689625),(1482,2398346975799809458208),(1483,3121461),(1484,37783433305389451108917273),(1485,1391681012522254396),(1486,69823657410009289765077124),(1487,2398346975800010735636),(1488,1711436584387518493),(1489,77682671352606235182931997),(1490,208915598639164),(1491,1396151622304153638),(1492,1540278906014556182),(1493,1139547611433173185),(1494,9187334333253817720985),(1495,869298093920936096),(1496,68725181423645),(1497,74357940741665912788271252),(1498,37783433282889047305846804),(1499,2398346975800010866710),(1500,4462669916623847844076646281920645),(1501,4612235505416387600413),(1502,7969714102104837128325),(1503,1445673074249875464),(1504,554661822473859659052858130574),(1505,74357940935341591244529842),(1506,1400688211777126460),(1507,10330307299411780313096),(1508,1540284404713799750),(1510,1387154318989631508),(1511,549702807101422341259813699608),(1512,711652310518341665),(1513,3449175),(1514,4612077878329515450423),(1515,136905574113496),(1516,3137847),(1517,4501428926438655279142),(1518,32039670540121858879045636),(1519,15200680126069894455316),(1520,9298258017367942070468),(1521,1135037411916849288),(1522,8523404687681248616600),(1523,10330415389651463372805),(1524,14610298737421724516418),(1525,210564866080828),(1526,1589839396126556220),(1527,37783433305410893599178784),(1528,1855551774141546556),(1529,1387141674270367780),(1530,1121496924677243028),(1531,1711436586065338413),(1532,136905640575000),(1533,27808430157955459302195208),(1534,77378373754332164943773841),(1535,141304157175905),(1536,1139531116677685405),(1537,1139536614974398628),(1538,139104932864215),(1539,29319919505397767626555414),(1540,33551602609415338357899308),(1542,1396149973036736550),(1543,1139514621251829917),(1544,8191210140077483212833),(1545,1585320401323090000),(1546,707149264137011284),(1547,4501442454832206561312),(1548,549703412597448901392638066830),(1549,12544348967910376710164),(1550,4612122918174146879519),(1551,609138741169542762573115752581),(1552,3514711),(1553,4612068869480053448724),(1554,4612068869479718101021),(1555,2810165),(1557,1720442135247593559),(1558,1396151622304178214),(1559,76473634987712128990462130),(1560,12544222866021097578525),(1561,26297272838392927807021076),(1562,140754200477877),(1563,1720443784515035223),(1564,1153058410180903008),(1565,140754200461543),(1566,1589806406750928928),(1567,9445872513899338244253),(1568,1153058410315161816),(1569,9335178538108174475421),(1570,1540282755446382662),(1571,9187519004480455884934),(1572,19647332235247982129446932),(1573,193520556802080),(1574,1585320401322909721),(1575,4612122919274463854624),(1576,37783433354935644885319712),(1577,117277168079804643483525124),(1578,6752269527285920596103),(1579,1121523316177813670),(1580,117659019255903),(1581,1396151622304178198),(1582,11437373174605322559513),(1584,9445602257235269116061),(1586,549703714459914880380212297878),(1587,16712114260),(1590,140754200477925),(1591,1153058409308127284),(1592,963857191877664901),(1593,37783433354950489835864084),(1594,4949474988139360190908788021829652),(1595,11400650838089163833364),(1596,1108020214481346726),(1597,1787965337157812228),(1598,869296994543485073),(1599,1121526064957112516),(1600,609138438938087858917432942761),(1601,140754200355045),(1602,9445602263833278390417),(1603,9187577554025062252696),(1605,119311374155873),(1606,117658348167263),(1607,15385147560759206117436),(1608,1261025489527668741),(1609,10330613566177009647636),(1610,564567155771003225575670390932),(1611,176480005619772),(1612,1031427681043259561),(1613,1121522215726538905),(1614,1121520016703365301),(1615,74357239914028594649227462),(1616,11363577191111095369757),(1617,2531609),(1618,9297875169613139968124),(1619,140754468937959),(1620,66497856896837421320347788),(1621,4612100385331260874784),(1622,15384967400829044949012),(1623,999917878961823879),(1624,1121526064957112389),(1625,3468402264857574031380),(1626,16712114228),(1627,6937193211099269804917620864696407),(1628,136905641082966),(1629,591805161882311353947127013526),(1630,68010268423848631332905102),(1631,8523368657784919343254),(1632,7121298999746992791697),(1633,140754200461495),(1634,869298643609600157),(1635,2629913),(1636,1445673074249875476),(1637,19647332181193240051105812),(1638,138554371571901),(1639,1121530463137751193),(1640,1107994922022486151),(1641,62870046267194771252543621),(1642,74962403673992326500507782),(1643,16040648878),(1644,1540281106178498585),(1645,972869339471618183),(1646,262472003526792244406432153644),(1647,1720443782971187231),(1648,77378373722804218773110941),(1649,77379554463065167451390111),(1650,118209782243481),(1651,77379554476576516559077533),(1652,9076870067985174544455),(1653,1139540463197888669),(1654,972865490711134341),(1655,136905708314840),(1656,136904701681880),(1657,9445602264932722991264),(1658,9445602259984048185489),(1659,136904701575349),(1661,1585320401457225760),(1662,1108012517093335079),(1663,9076838520244908998831),(1664,3579051193653321211912),(1665,75564874335441879278280861),(1666,562997787881824287),(1667,609134509597110200597730304150),(1668,103366240837765),(1669,5131994375935777747448446611333268),(1670,105014636109975),(1671,616563056600739948240105381942),(1672,9003042556540749947013),(1673,124807187701924),(1674,140754200305817),(1675,124806717800596),(1676,16040706225),(1677,212945636025492529259076435972),(1678,9076838516396282527879),(1679,9150404802561926946901),(1681,1441205211435089937),(1682,1031423832416747653),(1683,1108016912255041711),(1684,1107986125795221654),(1685,1040435979809628310),(1687,7969862721992052097172),(1688,1040435979809603750),(1689,9445602261084432236694),(1690,1265544484197007380),(1692,4612077876679308206102),(1693,864788446912512165),(1694,477902285560816616055923515547),(1695,140754200338615),(1696,4612077878328240087065),(1697,633893309312749000191349375135),(1698,140754468937911),(1699,1139516821281816738),(1700,12544348966810663952413),(1701,16644890851),(1702,562997787881807901),(1703,1720443782971269151),(1704,9261364533069014925476),(1705,8781690634858308878470),(1706,77380587539282836839481501),(1707,125355601207437),(1708,140754199961781),(1709,8449478080004806123673),(1710,9076766473646993752159),(1711,15384967400829514850324),(1712,14647012062339038109700),(1713,76472122102460217629556876),(1714,15053020599039849799746),(1715,262470492037476332793527459884),(1716,7932901679850289528979),(1717,968373436358566035),(1718,1116998822943662096),(1719,93098061301628609023344644),(1720,123314344747337198942650434),(1721,436899197338763296),(1723,1396149973036507155),(1724,9076766464300138512543),(1725,1026918033095172228),(1726,1585320401255964704),(1727,10330559504839942021139),(1728,29319919527918514005606420),(1729,1396161518378606614),(1730,1720435537305067551),(1731,614092616393416745269033427094),(1733,1720442134375030846),(1734,208915598762076),(1735,6383334645262242160775),(1736,140754200461366),(1738,869283249304879120),(1739,73753182891143742128226472),(1740,77378373745324965554774164),(1741,12987070831176964505632),(1742,208924121587772),(1743,114859759342597481028755488),(1744,7969961827575153287318),(1745,1711436584052023325),(1746,1117010915759415428),(1747,1040457421293019305),(1748,25636462654),(1749,10330559504839539228677),(1750,1139516820879220884),(1751,1139516820879220900),(1752,136904298913985),(1753,42041297915282561720822145164371886213),(1754,1121515609998917656),(1755,108312969494662),(1756,74357461157846294518423702),(1757,1585320401322639391),(1758,1116979029519540358),(1759,18135842874288826065534996),(1760,4990022472863264925714901640593543),(1761,4612181467719021535264),(1762,8523395679381877997718),(1763,210014103388219),(1764,28412966877248818111520788),(1765,237502699651134),(1766,4612122914324513988628),(1767,19647258394216945212882952),(1768,1139547059999326365),(1769,626471413061253001856599474333),(1771,1400688210098970655),(1772,14942340134597927993410),(1773,4612122914324513816607),(1774,14610298741271156064322),(1775,12987070831177568526368),(1776,134153036538019),(1777,8032705744873831698109764559454240),(1778,9076798001593969721415),(1779,29319919473846178935898120),(1780,8191322751510859006111),(1781,9445602259978812637200),(1782,40546078726349731936860903593536077972),(1783,96768366002309),(1784,1860038327513047062),(1785,74357461319984127709347974),(1786,1589821251701473300),(1787,3136194219649267900441),(1789,29319919527918515347783700),(1790,702607724915138581),(1791,4501501003276764282912),(1792,15237433991081979469849),(1793,62870636662092569238446220),(1794,53198639737299335484866695),(1795,16040730798),(1796,77379554481079565961142425),(1797,92917859754023),(1798,12986944721041146249247),(1799,549710667369995814319500083332),(1800,14020088513050138124341),(1801,1153058410180829337),(1802,515044718053547161499015979150),(1803,9002826355171669549204),(1804,549707643026093256057979797638),(1805,1139547610023387289),(1806,534844504831993607548247916688),(1807,2793783),(1808,7969961814378463568020),(1809,609136020865042665328319053961),(1811,792726454290980997),(1813,29319919527919614859411478),(1814,131404995559591),(1815,57430433512784046031290513),(1816,12544222866020157857817),(1817,29319919496380671626313757),(1818,762591013689665897835383635974),(1820,972865490711117959),(1821,792726454291046533),(1822,2765586436666003950586972980534771673983524917),(1823,1040455773166313607),(1824,68915708509051679579209860),(1825,32039855016569794759639046),(1827,5903665252851260727429),(1828,1121526065091354820),(1829,9187519006128649724039),(1830,972889682919817369),(1831,1121527164602982497),(1832,1022421581635739802),(1833,11437373172956055117849),(1834,55011954459042209354661936),(1835,1031423832416821381),(1836,12617964804669589348377),(1837,74961665921310322167300244),(1838,117661570228361),(1839,1108016365720846471),(1840,563003285574426679),(1841,1387141674270367764),(1842,972865490711109768),(1843,75263934305763913476087968),(1844,12654903331561725681686),(1845,37782068102216657152483353),(1846,1121523316177100897),(1847,9076901588234025877654),(1848,1121523316176773159),(1849,7969754636151019479173),(1850,37782953658532082238308398),(1851,7969961801733610045587),(1852,15827545123067422515222),(1853,15237433991081509568537),(1854,12618009843414642122777),(1855,13691822229),(1857,1878219305859563570),(1859,7969961814378463568008),(1860,462799306899207946952516221462738133770261),(1861,549705528586604144961552375943),(1862,9187491977934352736390),(1863,1441187618107940889),(1864,1107989974220185766),(1865,1108020211259728038),(1866,4612122914324849532953),(1867,1319612968828518444),(1868,968378385771577497),(1869,193520556302353),(1870,135802303979684),(1871,126457663250599),(1872,2150158270771006118245676664365102),(1873,5192923324203904674261184871137439),(1874,193520556802135),(1875,1396214294936739878),(1876,14130629346659406372886),(1877,4612109404625479065625),(1878,8523409190178344132761),(1879,10330424396850718212115),(1880,9187509973085032554550),(1881,40878264097695866861752284599723147398),(1882,1441187619047702573),(1883,1441220604597878829),(1884,63472786966907651287316372469731147820),(1885,3910970977696532979718),(1886,32038563591344653896835078),(1887,1819512527936544812),(1888,76472859994753809337565343),(1889,15385147574503235821645),(1892,119989097627488584571437060),(1894,63475357754257671850197139),(1895,14094852772111974023247),(1896,11400479697451006214164),(1897,57430876234641815261855886),(1898,68916889154720540321357977),(1900,76473007717336732327542916),(1902,9076838540037124972679),(1903,9076667379610442629270),(1904,6235720160275651002503),(1905,210013029646383),(1906,59847953106111429574983815),(1907,135805055443108),(1909,76473007717336732327542919),(1910,436896998315434013),(1911,1135026966690889852),(1912,11806776448033617215513),(1913,1117016417277452433),(1914,1040435979809603753),(1915,76473007717336732327542931),(1916,77379554359464781218594973),(1917,6715425574331791884309),(1918,6641539518845151330325),(1919,477435990219538476),(1920,14905446628856040955950),(1922,1540278906819895303),(1923,139100368904339),(1924,810733705034899477),(1925,1026919681288216597),(1926,1139547611298848993),(1927,136904701575336),(1928,1040457421158785193),(1930,53199193144132843315757192),(1931,6420241645857945133211),(1932,5131994375935408803559223275454609),(1933,17614096554156082120668585983861948447),(1934,6678405983748827086872),(1935,1040432130579153043),(1936,51177002013391246594504174506575282182),(1938,1040432131384615062),(1939,161632437460998),(1940,3136239256746529644569),(1941,1121523315975774305),(1942,15089819494548301324294),(1943,210014908694575),(1944,11363685274753373192237),(1945,75262384563062547856744601),(1946,8412526042313049579686),(1947,160532791599108),(1948,77378373749821968246628509),(1949,77378373722800370482389145),(1950,100616253898804),(1951,125906699329705),(1952,1116978479696093205),(1953,9187491944945446731924),(1956,8818584123004721488041),(1957,74357940741665912989597844),(1958,74356059200793093166407842),(1959,4612077876679308206105),(1960,8818584112559025389730),(1962,7896134314484145922214),(1963,1121523313090568342),(1965,945861454095721041457677320244),(1966,1139536614974136489),(1967,136349105725449),(1968,1116980129031184516),(1971,9150346253019401756804),(1972,3579060210200840953878),(1973,3579060210200840953881),(1974,1062255322732092060519150829588),(1975,11474266673745844420628),(1977,7121298999746992775313),(1978,115461492611737121161429054),(1979,8412404431376664789022),(1980,9003042556542964760708),(1981,6678505071188846551193),(1982,1139547611433017497),(1985,2150158272886700134584116373004294),(1989,1013431426018943123),(1991,1720442132025958439),(1994,292768062317445137),(1995,1441187619047596064),(1997,9298258017367942070404),(2002,1261021641035644935),(2004,114852565098908380782043185),(2005,26297272802364132197343252),(2006,8782446786113691199013428620574726),(2008,11474257655553352679453),(2010,75264155698214694632628375),(2011,1121523316178034841),(2012,135805055565988),(2013,74356280534697629862477956),(2015,6235715655576512020613),(2017,1035927981732978822),(2018,1396207697397170198),(2021,2535563671855448907461402672087084),(2022,563003285574426644),(2023,1301598570319036460),(2024,1585320401322582033),(2026,29319845718424220560728084),(2027,68915413338628502156787877),(2028,1121521664493617176),(2029,6862963503626974273679),(2030,837766848812695697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2637238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe9e4d986bd1361 0x11744d988f71361 0x26bc31a83a71346 0xa9c2c385a30712) (w 0xe260298489043a 0xa9c1c487891a29 0x28a47b588fe854f 0x168c2e986748713)) (q (w 0x14c2468388874f 0xe9c10e82a70b46 0xe2468780528713 0x87415385a3091a) (w 0xe242d1848d0216 0x1234514821d054e 0x42e10e82a70b46 0xd1c48081131249))) (q (q (w 0x2ec68a8c350e16 0xa9c08587891876 0x504055410b8e42 0x241c52181010b46) (w 0x2ae51786350232 0xa9e1b983711019 0xd544a68e3d1cb5 0x404055863502b6)) (q (w 0x17445178a031486 0x241c090810d0b46 0x14c05d89b90232 0x8740de810b043a) (w 0x20b419040ab8216 0x30b440d8a69169e 0x11741c687ff1e02 0x342c1a2862f0f4a)))) (q (q (q (w 0xc863728ac082b7 0x28e44e88c551055 0x56c4a64347947e 0x2604501858710ee) (w 0x3d743128121021a 0xd1c51c8a3f0d26 0x241c08f892b0516 0x87452180ab0232)) (q (w 0x14c2d180bb0202 0x8740de810b1372 0x1c6c1ef40538216 0x11443c240ab8e1a) (w 0x4fc38d86dd07ca 0x16a426c81410d66 0x1cd45338a971792 0x4845bb40bb8c6a))) (q (q (w 0x1c4c38287768217 0x6f61b3853a82b7 0x104475f83c51015 0x264210ecb1f080a) (w 0x1e2c61d434780a6 0x65a1c4c9d906ab 0xaac1f043a787c6 0x31f406f42ad855a)) (q (w 0xf8e02988f8878b 0x122e2498b1f092d 0xab455e448d9d7e 0x153407044bd8e6a) (w 0x12da260c0b50482 0x23422a0c4b1158e 0xb422bbc8cf00d2 0x174617c8def0676))))) (q (q (q (q (w 0x1f2a2f1c3590639 0x4fc5338a970dba 0x301c33784d910f6 0x1e2466146178c6a) (w 0x18de23182148c5f 0x3afa33ac33b05f1 0x1fc6d946bd86e6 0x4fc53d8cb68ddb)) (q (w 0x297c3bf84510dba 0x1cd431a80bb0df2 0x1aba05dca9714ce 0x131446846f59e92) (w 0xae4532470d8992 0x5fc0bc870d08fe 0x6f60de86c08e87 0x101e20384171015))) (q (q (w 0x105e24986bd0931 0x1af6205841d1015 0x123420b83031e01 0x105e02989c28607) (w 0x34c2246c38f0759 0x1b7422886b70e36 0x16b43e58a5f09b2 0x1cd45338a970b52)) (q (w 0x1b7467485a68d83 0x1f2a2d3c78514be 0x2a5c73e85e5064e 0xc9e31a815314ce) (w 0x8fa2f2c8211b95 0x153c2a6836b1e2e 0x1dae02989aa86d7 0x1dfe20883731319)))) (q (q (q (w 0x1c2c38987471ee9 0x209603483da8f97 0x285a190c3210d65 0x14c506482b80a6) (w 0x1e341488540909b 0xdb477845418882 0x1bc46982ff09da 0x1f3443d819b08ca)) (q (w 0x50431a826b105a 0xb7c7ab8a0d0176 0x270c4ec89690c5e 0x1c841aa872d00a6) (w 0x1e2c65344659056 0xe26390838889db 0x2e1a1a3c465068d 0x117462d8e6917b2))) (q (q (w 0x3c3450644658c6a 0x18be029882b0e42 0x18bc2328bab13b1 0x54c415872d0e42) (w 0xd1e3b58053068e 0x7a317c0710ffd 0x16342d4482b9706 0x1efc092484f8c7e)) (q (w 0xf8a092c22d0f32 0x9d478c43e3868e 0x227e1ba88c68f7f 0x1b245ec1691e3d) (w 0x231e27186b70aba 0x3d9a467c1b91235 0x153c35648eb8102 0x246e23c889891ef)))))) (q (q (q (q (q (w 0x12d425b835f1a8d 0x65c6518e6292a3 0x299c54483ac92a7 0x65c3e787cd169e) (w 0x394c73c881e92e3 0x197412049bf82ba 0x197605984c10472 0x121a4f8c2b70771)) (q (w 0x26fa243c3110626 0x34d40ce49bf88de 0x29f67e286b29493 0x46a4b8c14d12e1) (w 0x97c4804aa38726 0x182c3384abd924a 0x243c5c3456b8ad6 0x182e237815d150a))) (q (q (w 0x255a109c213161d 0x1924305490f9bc2 0x124c1b982188c17 0xd946a34a858932) (w 0xa4c07084b7096a 0x3e5a1b2c3830106 0x2b1e542840708b2 0x186444b4ad1908a)) (q (w 0x4c00c82a90556 0x55c7644013803a 0x13642d28a7c8033 0x186638986b682af) (w 0x15f429385230d31 0x1fbc23a85108a47 0x163e2c789d68a23 0x1e9234cc3831981)))) (q (q (q (w 0x3a42087c10f1922 0x224244bc2df0e6a 0xd7417d49d780f6 0x99413688be94fb) (w 0x2b662318ae6917f 0x16f2572c41518a1 0xa447334ae98e0e 0x9442318ae495df)) (q (w 0x2c3e3038a1295cb 0x266c51e8da71469 0x2c7e5e6859a9633 0xb7c0de85b707b5) (w 0x266c3918b29147a 0x2c665218b19146a 0x28825a0c119032d 0x26ca4e6c9cd1632))) (q (q (w 0x180409240ef81de 0x8b463d8be9100a 0x22bc7d48780824b 0x263440787b3152e) (w 0x18063a4838d075a 0xba228fc51f0129 0x1ae35786ad00d6 0x184c1d68b970ec5)) (q (w 0x292a174c421023e 0x3db23b1c0531a3e 0x352258cc7d516ca 0x33ca0c7c11f031e) (w 0x7c40e94b4586be 0x7c610f80f507e6 0x2d2628085070afd 0x186c34382830d06))))) (q (q (q (q (w 0xc6618c81d296ab 0x74c2df801709d1 0x88a5acc3f303e2 0x88e5ac87770e02) (w 0x1ddc3bc831315e1 0x282407a81f103a6 0x140428382230e66 0x2d5430d86870ea6)) (q (w 0x15fa111cb6f0b22 0x14042838223051e 0x88e30d86830d0e 0xcfc36c8a93143d) (w 0x289439087770ee6 0x186c3a985010446 0x3ec462d422380a6 0x2842341c9d1071a))) (q (q (w 0x2cb450b873b0e5a 0x12c0ce42238446 0xa0e14187c095e3 0x2d6a241c3670905) (w 0x7c624d8d4703e2 0xc4c0e980f51d65 0x1c2439380c30db2 0x1cdc0f887770ef2)) (q (w 0xc6600e831883e3 0x11c28581851b81 0x1ddc39384d3059a 0xfe41f983fd014a) (w 0x1d4c28081d30626 0x11e18c85910e6e 0x29623c8db90639 0x29421f8b330eed)))) (q (q (q (w 0x74407d85c709d2 0x22c023801701ea 0xa4409c831903e2 0x140428382850532) (w 0x1cdc5b7861b1676 0x172c2e485910ea6 0x11e3c6864f0446 0x186c344896f1691)) (q (w 0x17244c0878d0c9e 0x11c3c6864f0446 0x26ac02989ac808f 0x2963808e928117) (w 0x3ee51280531659 0x1e340238d451449 0x74e03a88d283a3 0x23e44d5811112e1))) (q (q (w 0x100c48e893f0c92 0x186c59d8b2d0eee 0xa14122878d0ea6 0x7460e88053052e) (w 0x1e344b689fd1325 0x28420e8c1d1008e 0x6341f181f180a6 0x1e343a9861b1676)) (q (w 0x386c47c42cd83a2 0x74402982cd142e 0x110407d877683a3 0x186c02381d11886) (w 0x12c2023c78d0ea6 0x36bc21d82c508f2 0xb3658d84ae83a3 0x285a18cc78d1a89))))))) (q (q (q (q (q (q (w 0xfce507878d1a7e 0x160c09b817d1dbd 0x75a09bc737072e 0x5f41ef80ff08ea) (w 0xff639b839f0b26 0x11d625c8c05147d 0x126e24d8b5b1a8d 0x126c33c8d070eed)) (q (w 0x11d438b87090e3a 0x11d63c689fd0e6e 0xb361ce83d50599 0xf5625784011635) (w 0x11e424f83d90ce9 0x7544fe877507aa 0xb340238ec11df2 0x389c1a1449b8f1a))) (q (q (w 0x134e2de84c50572 0x1c54339867d0eda 0x1de436885d08a17 0x12bc23c83d90a16) (w 0x1cdc24d87551636 0x126e0c2878d13fa 0x134a257c7270ba1 0x12bc3bc86730cfa)) (q (w 0xf5423c849f07b2 0xb3424d87030e0e 0xff40ea89fd0e6e 0x11c760878d1df2) (w 0xbfa166c475030a 0xb5c1eacdef010a 0x61416684a51a8e 0x25bc09b813908ea)))) (q (q (q (w 0x26043c68ef913fa 0x14c5124137980a 0xc661f98319059b 0x1e345984137826e) (w 0xfcc09b899e87e7 0xec05141378632 0x4f21fec20b0412 0x14c4b44475803e)) (q (w 0x5dc330449b92da 0x5846a38af71a66 0x1a1c429868d0afe 0x25bc14b80470f1a) (w 0xb344c84047826e 0x1e344fe80470b96 0x11e09b82971c36 0x11c24dcce50935))) (q (q (w 0x7441e04047826e 0xa5c3c6849b13fa 0x5dc70e41d1826e 0x25bc0e883190b96) (w 0x11c312849b13fa 0x11e3c68137052e 0x1a7c7dc87190b79 0x1fb44cf41378e4e)) (q (w 0xc663908e1283a3 0x29a1e0c6530b3d 0x2544530857b1c76 0x6cc21f8d4706ca) (w 0x12dc25a80131726 0x1e3406083830106 0x186c23a4013852e 0xa5c420857f1c12))))) (q (q (q (q (w 0xddc5c985cb0026 0x2aca009c78d03a2 0x1c4c35740a78e02 0xddc25a8367168a) (w 0x1dca1b2c2970f1a 0x29c711836518f2 0x4f40b58e650b26 0x4c3108e090a4e)) (q (w 0x2e4c5a285cb1082 0x1e341bb84b506ce 0x398a009c29703a2 0x21c440d811f169e) (w 0x8444a838d0796 0x38e40a0816b1112 0x172c0238013035a 0x12dc2018b931082))) (q (q (w 0x1e341bb84b508a2 0x2a009c29703a2 0xddc5a280131c76 0x7442e582970f1a) (w 0x8632782228027 0x172c0b089811a8d 0x228414b878d0632 0x1e3401083190026)) (q (w 0x1c0457440138b96 0x1f847268136814f 0x1a2c2a580a709fe 0x172c0098653052e) (w 0x10458d83fb0f1a 0x141425b84b10016 0x5ac0ba81d11a8e 0x1e34345854b0b7e)))) (q (q (q (w 0x172c0098653052e 0xddc5a282f6814f 0x29c040800b0082 0x5d40b589810a0a) (w 0x194c345854b0b7e 0x172c14b81d10026 0x197a009c78d0632 0x29e2df85c30bd6)) (q (w 0x4de31c86df0f09 0x45c0ce802b0b41 0x21f456d88850fae 0x66c013819682c3) (w 0x10642048cdc804f 0x35dc01387a68447 0x20b44188a690fa2 0x367c3a6880686cb))) (q (q (w 0x126e3cb877888eb 0xb0434f803905f5 0x12c0158bdc85f7 0x65c0ce85a10b36) (w 0x131426385bc893f 0x105e20b89c4894b 0x128c1138c9b0ac9 0x2d1c65782dd19b6)) (q (w 0xf843ac87251c26 0x3d2c398839702ee 0x25a45058db502ee 0x89e392818d0e62) (w 0x283a257c7311585 0xb9c5a344d39c9e 0xe5c0b783e11766 0x11e467f8b148a17)))))) (q (q (q (q (q (w 0x3d2c0a0897f13b2 0xe5c4b4829d03e6 0x2844285893f044e 0x28342b887310e4a) (w 0x34745a34227853e 0x12bc50882270342 0x134a113c731072e 0x12e44c8429f8dba)) (q (w 0x1c6c384869e895f 0x4f40218041141e 0x12bc1cf822703ba 0x2ec40783ae827b) (w 0x173c6da82b1141a 0xb9c5078cf1166a 0x63409e891d182a 0xe2c08082271356))) (q (q (w 0x2ee257871b0e12 0x21c40208a651321 0x2ec0b98169033e 0x282c0a088808177) (w 0x4f60b7893f02ee 0x185c25682e3070d 0xf412b847914ca 0x204c10788d3013e)) (q (w 0x16345f4419f92d2 0x299c2a185a9131e 0x3a9453b887b0d96 0x29ea257c5710e92) (w 0xb8c1ee871b0642 0x17d40cf849d198a 0x2aa42b8891d095e 0x2ca439e81a3034a)))) (q (q (q (w 0x1cc44b48a1313d6 0x24fc50581410176 0x8c0bb816f191a 0x27640b9816910e2) (w 0x26ac09e83891432 0x78205dcc67044e 0xc44171889906ce 0x67e7958ad4827b)) (q (w 0x2ee05d8f571321 0x173c113ccf1141d 0x2ee05d8a0d0643 0x28421c4c051127d) (w 0x331425840bb8176 0xe45f1449d8522 0x27cc040870c895f 0x134e45e82df05fa))) (q (q (w 0x11e2285c08113ad 0x29441cb8f4d13e2 0xabc1558b0c8acb 0x26044bc872d062a) (w 0xabe408864c8557 0xe3408681210f91 0x160e2c5859a862b 0x243a2cfc54b09d1)) (q (w 0x17464ab843b0e52 0x199a0c9cae30325 0x119c6e346179bea 0x18862368e748c37) (w 0x193626686cb14b9 0x197e1e58b1310b5 0x1a1a330cc271cb1 0x60c0a346738a4a))))) (q (q (q (q (w 0x1cbc2e485bc8ceb 0x172c0b88b708cf3 0x1a2e3978a048cfb 0x86238ac5fd0ec1) (w 0x18ba10cca850832 0x3cbc1e7819b004e 0xe545348a970fa2 0x197c41688310df6)) (q (w 0x2a8a1cac45d092e 0x9c6bb83cb00e2 0x18be3e8881d0336 0x1e92326c60f0c99) (w 0x1d7232fc107022e 0xd8c37347299cea 0x132439ec6b30d5a 0x1a2c1558505098a))) (q (q (w 0x2d3425b468b9116 0x1cb439e47778962 0xaac28284c50992 0x221a3bcca051116) (w 0x2df23e0c07b0102 0x2b6c5a78ca1023e 0x1f86082879c8f93 0x19862c3866114c5)) (q (w 0x2ed2408c11912e1 0x31dc1d886fb0dfa 0x63e210818e903b 0x362420c07916fd) (w 0xa34429c0e30aa2 0x222e20a88b09103 0x2ad40598cc50d31 0xdc01e82b901b2)))) (q (q (q (w 0xe7418e48958706 0x15642de490f9dbe 0x66a2dec7330d5a 0x37ca4a8c07100aa) (w 0x138464f436f86de 0x1cdc2b2496d8e66 0x25be34988c48acb 0x3d607680f50409)) (q (w 0x25c608884210765 0xcf22f4c5e903b5 0x1134107433d84e6 0x193c504444d840e) (w 0x263e3918b6c92ff 0x3b924ebc5cd1585 0x2bc5e0865d06ae 0x197621d8ccc86af))) (q (q (w 0x13124f5c7211665 0x31224f9c04101e2 0x27f61c6825d0222 0x49458385450f01) (w 0xb40848055152e 0x31240688615105a 0x2e5465584931116 0x11744fe8749071a)) (q (w 0x1954707402d8836 0x49631a8c4e8213 0x1b9c0668e5d1715 0x1564396873d0f2a) (w 0x39ec67e85ac8c2b 0x2c1a2d6c15314ce 0x188c5dc488b97d6 0x33c44d94a098a02)))))))) (q (q (q (q (q (q (q (w 0x29864d885cf14a3 0x3f2a01dc03b01c5 0x1dac4dd4a858dbe 0x17340b88b728ed7) (w 0x244c47789351192 0x994135825904da 0x65c03881029547 0x1f342b180270336)) (q (w 0x37c4337866b19f6 0x9e31e814b1506 0x38c2559ce4f1361 0x1f5c56d819d09ea) (w 0x181c625888510fa 0xd544d28aa31e12 0x26b44dd8b271366 0x26ac0c689130ed6))) (q (q (w 0x26b44d98ccf11de 0x782574cb270ed6 0x2bde2db813d19ae 0x114449a863d0fd5) (w 0x1b7425c8ef50306 0x2bdc468813f0e36 0x315c4d84b0785be 0x40a598c9b3165b)) (q (w 0x324c338856f026e 0x1cc3ea8ae31176 0x293c40f882100e2 0x11746b98571079e) (w 0x19bc2b78ddc949f 0xdcc1b884289667 0x208442d84931096 0x1cc27b4b3b906e)))) (q (q (q (w 0x20e46b08e4309be 0x221445d8b33026e 0x53c0a28b3b1086 0x15c44da89a7149e) (w 0x90a26fc45d1ae6 0x25ec1b383690d2a 0x22ec55987cb19ae 0x268c22e876b135a)) (q (w 0x2c9c4d98355134a 0x1cc6d548399376 0x35dc4a883710ffe 0x20dc41087d710b6) (w 0x16d42db85b11072 0x24d426f82d31662 0x268c22e8d73004e 0x26d44d389ab160e))) (q (q (w 0x26ec1aa89a51546 0x26b44d98ccf11de 0x7742b88b270ed6 0x45c4d5402795d2) (w 0xdc43ff8073033a 0x2cec42d8d7712a2 0x269c41b88210fae 0x333c4778aa3136a)) (q (w 0x1dac4d68ae903ba 0x9c59489a308ba 0x2c9c4d98355134a 0x5ec25244df9376) (w 0x342252cb9d0302 0x371c3c086fb0852 0x1b74559483988ba 0xe541b983711072))))) (q (q (q (q (w 0x2ccc25280231ac2 0x18b431e89351356 0x137c44288bb0cde 0x7740138b291346) (w 0x26d44d3895715d2 0xd544d28aa30e5e 0x26cc66788ef1376 0x15c4593876b135a)) (q (w 0x11744d14027930e 0xe563fc8ddc86ab 0x1cea045c08b1375 0x22c39785c9164e) (w 0x26ec01389af0f12 0x1cbc3c78c40804f 0xdf4168408b8b92 0x1a7c29684ae89bf))) (q (q (w 0x26ca257c2c10d36 0x1c642c984c71c7e 0x5ec11e44c792ae 0x21ec54b8f5a8e77) (w 0x1814333876b9362 0x20e62b880270e92 0x1dae01387490ed5 0x210e30285871bf5)) (q (w 0x25ee3028bed0ccd 0x1092527c2b1167d 0x2062212c46708da 0x1c143a0476b8ed6) (w 0x35e240cc72d11d2 0x20e44d54aa38e62 0x2ace52889b89073 0x26c2574c3111e69)))) (q (q (q (w 0x100c0924ab39566 0x2cc67548a56960f 0x3be013874901dd 0x131c34582a30e75) (w 0x97c2578e3f1226 0x312c3918693048a 0x23bc4c389b31362 0x22b439785cd15c6)) (q (w 0x3984316875d135a 0x1d6c4d588390c0a 0x11441e18ab30e92 0x269c73a846f126a) (w 0x119c4dc802708da 0x17e4318876a898f 0x39f2345c9b9004e 0x18144d544db89b6))) (q (q (w 0x2b5445c8ae30cce 0x9c36f85670c72 0x1a2c263473b9372 0x54c59844c78e76) (w 0xaec1a1468b8c6a 0x244c1c18ab50132 0x100c12f88c90d32 0x1d843388fd10d92)) (q (w 0x22e45398ae30eba 0x261c4d880ef116a 0x26b449a85cd11de 0x15c441c8e610c7a) (w 0x26ac302874912ae 0x26e426380271566 0x155c555824081df 0x171c0668e9f0a0e)))))) (q (q (q (q (q (w 0x11ec0c1871d07b6 0x18b431e89351546 0x3bc4d187311072 0x13fc39e40cd9372) (w 0x131e31a883881df 0x3364dc80cd135a 0x26bc4d9878f18dd 0xa8a066c9b9019a)) (q (w 0x137479640fd81fa 0x1dae1d080fe8e77 0x31ea41cc3a70ce1 0x1092464c07300e2) (w 0x1be443a442588ba 0x18f4129866e9557 0x1c741eb85c69567 0x2cce05085369663))) (q (q (w 0x199a33ac2750ce9 0xbf259dc6390ac6 0x1faa26fc2ff09be 0x186c5974b3f88de) (w 0x2d562728cbe968f 0x1cdc1cf817d07c1 0x31f46628ca896b3 0x14f45974b5b86f6)) (q (w 0x2da62b18e0c8a7b 0x47c5b6cbcd1861 0x21f456d88850f66 0x2dce1b386e696e3) (w 0xa2c008812f1411 0x2dde3498f5c9413 0x2df601f852f09a9 0x21c23f0c1150fc1)))) (q (q (q (w 0x2dfe076803500ba 0x178a55bc171156d 0x2fd2199c3f10666 0xf1e15e82df078e) (w 0xccc1db8b7f14c9 0xb7c44b896905f2 0xafc50745e39e4a 0x11dc76945e38bc6)) (q (w 0x247a44bc27518fa 0x25a64d688fb0222 0x311c007807b12c5 0x1cb461d8c350e0a) (w 0x52422a49638b9a 0xd9c1f244558286 0xf9639a82e30f76 0x1eee1cb83f10775))) (q (q (w 0x3cc3dd80f91a55 0x5f456040f98e56 0x2d2c0768d2a8f77 0x3e438f83f507f6) (w 0x1cac1cb86930e6a 0xcfc59a83be81f3 0xb8c18e82c50d36 0x7439583970d26)) (q (w 0x3b41f043f581f2 0x2dfe39a83f5072e 0xb1434d833f077d 0x1eec1f242c58e56) (w 0x15545bf82c5063a 0x3e41fa88c50d5e 0x1a4c39a8017003a 0x2cd4692401d872e))))) (q (q (q (q (w 0x231207cc72b0592 0x1a4c39a82e719a2 0x141439e43f5872e 0x1a4c39a83f5098a) (w 0xe5c34980f9003a 0x139476e401d8556 0x164461740f98e6a 0x1b1c28386e687eb)) (q (w 0x4b409a87788a0b 0x3a3c1288bbe8f77 0x23e402988fa918b 0x2644029899296ff) (w 0x289c41f891e9703 0x24425c3ca0b135a 0x2e2e4c889a1107e 0x3922166c2cd142d))) (q (q (w 0x1b1a297c5350a5e 0x88a29accd7062e 0x3b0c45c84911e5e 0x21ac4318c21106e) (w 0x1bbc43a42238e92 0x2e4e1ce8b4c90d7 0xf025cac60b127d 0x1e3475142998532)) (q (w 0x2f1a142c2850876 0xc1c43843c18222 0x4c452a8ee11542 0xf32183c21104e6) (w 0x170a550c3cb1e4e 0x30c39b84b909d2 0x1244192875e89d3 0xd4c56a43258832)))) (q (q (q (w 0xcb42ce4bab94ae 0x106c64b8490865b 0x288c1e74bb388ba 0x8fa511c58702a6) (w 0x1c8407d4bb58386 0xc663c5831881f7 0x275a197c32f0a3d 0xaa44f9451f8e5e)) (q (w 0x27ce1558aa493af 0x27c2409c2871025 0x9f477049f1886e 0x15063128540954b) (w 0x12922dec4e10b79 0x5cc40444a58e66 0x51e13a81469013 0xdaa5adc28d16b5))) (q (q (w 0x12ec790436b8aa2 0x24612480908977 0xc52124cd8d08e9 0xd6c05f4315845a) (w 0x26ea1adc0e301b6 0x113223ac9090232 0x3bd22a8c83b0682 0x9e477e483b88f2)) (q (w 0x543bc4bb99e12 0x2f1e0e281c1177f 0x1cac78882bf1ef1 0x18f459f4bc98d26) (w 0x1d2c2ed8760967f 0x353c5ae8b508bb7 0x66c0a78f2c9797 0x13f44648bcd833a))))))) (q (q (q (q (q (q (w 0x324a5f1c6391bba 0x1cc0388d610206 0x9ac5f484fd179a 0x40e30185f70c0a) (w 0x1c43d38f2d1d5d 0x38aa5f5cbcd00e6 0xf725f6c26b02a6 0x4cc0054bf588f2)) (q (w 0x14c6828a30980f 0x302e0c68ac5052e 0xf2a2e2c4210b89 0xeda1f3c3e907ce) (w 0x26410543e98266 0x11f455a8cc51843 0x11744fa8874984f 0x19cc67149f584ba))) (q (q (w 0x18408446738caa 0x172c13f8ced0362 0x287a084c1710cfa 0x70465e41f183e2) (w 0x28fc60281f084ff 0x814199823e9853 0x2902617c2ef0382 0x2dec620c5cf17ae)) (q (w 0x274c7ab8a409887 0x2684621890902a6 0x3dbc62d4c4f944e 0x2f2423ac9bb08ea) (w 0x2ac451d8693095e 0x29047ab8c3b13a6 0x24245bd89a10cc6 0x289c6278a191886)))) (q (q (q (w 0x2dec61d8a409377 0x2f2423a89d29887 0x28ec34984af0aee 0x26840c68a191482) (w 0x2ac44dd814116f6 0x11d65138c430cc6 0x2dec23a8c411211 0x11d43978b8488eb)) (q (w 0xdd458e447596f6 0x1b7443a49bb84ce 0x2b0439e4ab18d5e 0x71430e85f2970b) (w 0x2d8c58d82f89883 0x179c3144c4f857e 0x2eb262fc20b0476 0x2bdc72e4c63873e))) (q (q (w 0x2ca446887ef0aaa 0x1c2438d839d14f6 0x14ec51d4c6785be 0x1cc45208c670a1a) (w 0x31a623a8a4a8a77 0x2f02635c7951b21 0xd841b38ac100d2 0x3e6a1b0ccd70aaa)) (q (w 0x1cf46f984ff001e 0x11ec5d64bc18d26 0x13ac003859c975b 0x311452d815f0a86) (w 0x21f443d8adb14ce 0x14ec4e986350cde 0x28c42c38a07148e 0x1e4d08a4b18d2))))) (q (q (q (q (w 0x1a6c5be82bb0899 0x1a4c39185511c92 0x31a4003879482bf 0x28c42b88a4b1886) (w 0x3bb4518400798d2 0x2104520444d98d2 0x261446f88951106 0x26a2275c9a10706)) (q (w 0x274c5208a3b1cda 0x31a451885870a76 0x13ac4a789a11496 0x13ae4d083830602) (w 0x8ea2a8cf391339 0x1cf407e8ca50aba 0x1c8c257861506c2 0x28ec3968e4f0d26))) (q (q (w 0x26142a8853b1482 0x292c6348a310b46 0x20c27540fd9342 0x3f44a7825711c6) (w 0x31a451889a1048a 0x3f43ca8c4281fb 0xe946348a4b1212 0x1e226892d000e)) (q (w 0x3dbc61981571b91 0x29046788a3a81fb 0x292c63485a30ba6 0x230a003c007031a) (w 0x12bc5e4444d8b46 0x290451d84eb8d26 0x1c5258027164e 0x147c52540079342)))) (q (q (q (w 0x14ee50c8007144e 0x166c2c4858b1c85 0xe5c5c745518b42 0x230e089849e912b) (w 0x2b52288c2df0a21 0xe4c068494f99ba 0x54c22949858812 0x13c511812688a7)) (q (w 0x54c0cd8197009a 0x2ea2027c001000a 0x299c1e783cb00b2 0x1f0c02787cd14d2) (w 0x124c1b8841b061e 0x26142298eb7092e 0xdc475d404f82a6 0xf3c75b8059892e))) (q (q (w 0x1f343ea8a69106a 0x3344d28985136a 0x13bc0cd4127804e 0x54c4da804f024e) (w 0x9c06689a51346 0x299c5d483ca861f 0x20b402c445394d2 0x13c4c2830f08a6)) (q (w 0x10644d18153136a 0x16601380cd134a 0xdc4405865f1355 0x269c20c8059066e) (w 0x13c0938197130a 0x268c0a98027136a 0x13f202cc0cd134a 0x29cc365853f0bb6)))))) (q (q (q (q (q (w 0xd946288e0108a6 0x124c37d882d105e 0x26d4027805901a2 0x3344d28027134e) (w 0x3aea027c9a302a6 0x29a454b83cf1e5e 0xb8459640598e92 0x16ac093c4d91366)) (q (w 0x3aac4d585870446 0x268c0a989a7136a 0x3344d28027130e 0x3aac11185aa861f) (w 0x662111c1530b0e 0x193427784fd0e76 0x191431f89ab0446 0x54c4d389b51d56))) (q (q (w 0x269424780271346 0x1f34452804f019a 0x161c782404f90aa 0x13c53380591356) (w 0x54c4da84090832 0x3344d280271346 0x13747618f82809f 0xf3c511881b1ede)) (q (w 0x26cc3498c4705a6 0x26c43a485a3134e 0x18fc32289b502a6 0x3344d280271d56) (w 0x114c5f843379346 0xcdc18781270de6 0x13c4d181530e92 0x13e4d58027130e)))) (q (q (q (w 0x49e7ab8fb51361 0x23bc02789871366 0xd52027c5a314c2 0x1c8c06689a51652) (w 0x26940938354861f 0x26cc02785a3019a 0x3f2c394404f930e 0xcde7968b18824f)) (q (w 0xa8c45585850e7d 0x33342fa82050eba 0x132c5be84d10d92 0x2cd44c7869b02be) (w 0x1d6c13c84a50582 0x1c8c2e48b290e5e 0x2fdc02c43558d26 0x23144c28a7300e2))) (q (q (w 0x3a3c0a5882d105e 0x2eca02cc74904a2 0xd544d943658c26 0xd9432a891306ab) (w 0x26d44ab8059126a 0xc3c4d580270e92 0x298447780cd134a 0x17244c38b291346)) (q (w 0x166391804f135a 0x1d244ab865506a9 0x26b44c389ab004e 0x1d721aac0cd009e) (w 0x21d432586eb1f96 0x18bc45588b714b2 0x1d24128814b130a 0x39aa1b2c37306e2))))) (q (q (q (q (w 0x24d41aa891313da 0x2ca44d1805906ca 0x269c4da8723061e 0x298447780cd134a) (w 0x13c4d689ab0b92 0x1a72027c9b1004e 0x1cbc67740598a4e 0xd563eb8bea861f)) (q (w 0x1e9412482191f2d 0x66c08380711192 0x20dc3eb8a731926 0x866625888510fa) (w 0x26c2124c5330409 0x131c4d7436594a2 0xd942e689ad009e 0x123e2bb8f5686cb))) (q (q (w 0x377c43d8a97033d 0x269402789af04d6 0x67e01389ab019a 0x2f8a263cbeb09f9) (w 0x1f5c5718d770ade 0x21d445d88b91042 0x269c4da89a308ba 0x1d2406689a504d6)) (q (w 0x13c4d78631004e 0x13bc3ca8d3e89df 0x67c4d88e4f0dba 0x9c02789af0eb6) (w 0x9e4d588ef019a 0x201c1b8845910b5 0x25dc0b082191ac2 0x29cc3a68885106e)))) (q (q (q (w 0x13e1358c4b10fa 0xd9401386931361 0x39d2013c9b91366 0x52479640cd8dc2) (w 0x2fa4464819d0336 0x15bc5b48d7f09fa 0x4bc03e41498c66 0x67e384877a80fb)) (q (w 0x182433385130eb9 0x52612981488433 0x3cba1b2c14f1f49 0x7ca277cb2f1ace) (w 0x9a289c39b0256 0x2d8c013453f962a 0x10ee21d80268aef 0xfba28bc5170a31))) (q (q (w 0xfbe3a8839308ce 0x3c5228cc6071431 0x3dda2d5ccc516b6 0x21ba0b6c21102da) (w 0x70c0e0831d06ae 0x5b413a8975162e 0x24ec4e443578132 0x25d455a847f13be)) (q (w 0x194432b89828bb7 0x196c32c89828c13 0x18d454480d08cb3 0x157a068c26b1cd2) (w 0x227407040d581aa 0x18406a47098af2 0x19c1b580e080c3 0x3902033c86f00ba))))))))) (q (q (q (q (q (q (q (q (w 0x277c06ac4390a8e 0x32cc0808f0b17da 0x18142c3897502a6 0xdae0c680531476) (w 0x25d408080d51e15 0x32e065889681ab 0x9d40fc8e2f1989 0x32cc0a080cb095a)) (q (w 0x25d423f862d04ea 0x14c51d86050132 0x287450786091452 0x63406a809b0cb2) (w 0x196450e836b1392 0x18b404d86091452 0x32e04c8097141e 0x38ac0a087591471))) (q (q (w 0x277c1358e95004e 0xdac4e4847f0196 0x18b404b809912ea 0x14c51d86050b0e) (w 0x18245148659143a 0xd5a065ca0f0136 0x2cc1ed886f00be 0x11fc51c8f3318c6)) (q (w 0x1964304809912ea 0x32c47f816d0136 0x1dc43740d5812e 0x9d411c83570382) (w 0x5b404d86590c12 0x1de04b80cb11fe 0x21bc2f581290ed5 0x2bc1188983063a)))) (q (q (q (w 0x2644ba80b50166 0x32c47f816d0136 0x105409140cb812e 0x3544e4876114b6) (w 0x1d2431681dd13ee 0xbc45b8bd314e6 0x22d456d859b0b32 0x26406580770bb6)) (q (w 0x161c0298a3b0c0a 0x287450786091452 0x277a017c09b0cb2 0x32c03b802f156a) (w 0x260a017c09912ea 0x7140e08c7d00ce 0x9d411f8bb50482 0x2ad401780970136))) (q (q (w 0x340a033c9750132 0x331443787570742 0x2cc0578983063a 0x25d455a8067016a) (w 0x19e04b809b0132 0x2e0c1d082031a05 0x260c18e886f0eae 0x25d405a80b3015e)) (q (w 0xbc04b809b0132 0x1c247b48a2880ef 0x60402e89c9143a 0x5044c1886f02fe) (w 0x9040e281c1063a 0x25d403b823f176a 0x25c04d809904ea 0x19c4ef802f141e))))) (q (q (q (q (w 0x23fc7b58a1c80ef 0x1b4514816d0302 0x184070854b0af2 0xc74241835f06b2) (w 0x25d423f89c913be 0x2a0419b84fc80c3 0x1b743c088b51172 0x3aac2bc863f0abe)) (q (w 0x3dac51d8a290e92 0x23fc50e80530b0e 0x30640a0816d0302 0x14e403083171d16) (w 0x11444ef89f7146a 0x1244ba847f1392 0x1c6439e8a3280c3 0xbc1fd85f30e1e))) (q (q (w 0x3dac514861d038a 0x2724507806713be 0x25d404c807708fe 0x49a065c09b1306) (w 0x20d44568393064a 0x3567b78b190796 0x1b2c2cc8aeb0a41 0x390c63d84fd100a)) (q (w 0x35408381171e5a 0xd141ac80e10ac2 0x3aac32280cb063a 0x14c2c38a3b0e92) (w 0x17403488ff143a 0x8ec0a0816d0302 0x1844c185d9038a 0x9d44fb8a350092)))) (q (q (q (w 0x283c04b809b011e 0x114403389df005e 0x26403b847f1392 0x1864415406192ea) (w 0x120c07085791582 0x37b410184310666 0x25c04d8d0d0112 0x1bcc3af408981ee)) (q (w 0x13642298223114a 0x100c1af8367027e 0x1cb40448b391c2e 0x27dc4ba8a351466) (w 0x50404b886f08a2 0x1c940298a3b0e92 0x3dac5148a391e16 0x28744e488ff13be))) (q (q (w 0x1e041a880d48113 0x3dbc1e78b191172 0x3aac31f86450112 0x28740298a3b0e92) (w 0x5040b6817b11fe 0x21bc17781c10476 0x9d44fb8a3500c2 0x277c0178097141e)) (q (w 0x11fc4e4845100ce 0x1864ba809900ee 0xfdc07f81ff0be5 0xc74437859507f6) (w 0x2cc057822f1306 0x1dc0308233016a 0x26404d8097005e 0x3a5451d402f92ea)))))) (q (q (q (q (q (w 0x82c620861f1452 0xc744ef83f107f6 0xbc13a8975156a 0x2c92030c2370166) (w 0x29a45a78bdf149e 0x145c59740679036 0x1e046c585a106a2 0x1ecc54b8b65115e)) (q (w 0x1de3a4880f102a 0xd0c01886c918e5 0x1dc59282b10d46 0x19c1e58c0d029e) (w 0x1d241c68859081a 0x277c1c0847b1392 0x80451d8a291d2a 0x28d42fa861f1f16))) (q (q (w 0x1144072802f13ee 0x9c09488ff0202 0xc7c2ec8a0f025a 0x15147978b2e80ef) (w 0x2cba044ca570f02 0x209c52d408f86e2 0x215c50e808f0c8a 0x2f4c24880311472)) (q (w 0x22d445b88371abe 0xeb437e80891176 0x28a44fb8a350efa 0xc642e860f1d2a) (w 0x22bc3c08fa90921 0x2d3c3d98a97105e 0xc41d9408f901e 0x1d1c20189df011e)))) (q (q (q (w 0x20ac1058c271476 0x18418f807716f2 0x9d44ba89830bb2 0x2d422881c1005e) (w 0x283c0798101046e 0x4b4013812911fe 0xcfc26b85368063 0x15ec10583f1063a)) (q (w 0x2cec2a840619f16 0x53c40a8b6515c6 0x19c1588a8b164a 0x31f429889c90686) (w 0x11dc613847b198a 0x3a5430289df156a 0xbc13a8975146a 0x358a033c02708a2))) (q (q (w 0x28a40338a3b181e 0x283c47f803100c2 0x25d40808129025a 0x2d40e0802f04ea) (w 0x1b1450e40318166 0x2a3c4528d69152e 0x28ec5148451174a 0x331460785f51f16)) (q (w 0xc410282070806 0x9d44ba80b50166 0x260a018c1c1005e 0x179c06f85250a9a) (w 0x25d410282070666 0x317c0298a1c80c3 0x8ec01786090cb2 0x19a03bca0f04ea))))) (q (q (q (q (w 0x28a406f8a3b06b2 0x1dc31185250c4e 0x8ec03081010402 0x19e5078275005e) (w 0x182203bc26b1bcd 0x158403b8a290af6 0x277c06c80df00de 0x19c1058c270666)) (q (w 0x404094812d11fe 0xc411d862d00c2 0x704017827512ea 0x1862bc8f8a8063) (w 0x19e1358c3d1899 0x277a03bc47d1989 0x184514807701a2 0x81c50e840301be))) (q (q (w 0x3d447f8c2f1392 0x8d40bc80ed02f6 0xc40a0816d0466 0xbc13a897508a2) (w 0x100c06840318382 0x195c11f406188ba 0x1845148f8b016a 0x23fc4e48207143a)) (q (w 0x5b40bc80ed02f6 0x70401782750282 0x18b444540618062 0x27246318a38811f) (w 0x283c74a88ff011e 0x100c2fa8f8b1452 0x110c01380b5047a 0x8e40598c0f1476)))) (q (q (q (w 0x23e4ba82750382 0x28e44e4873107bd 0x28a432a8a1d1d56 0x3c450788ff1d2a) (w 0x28ec04782070252 0x2cc2218c0f004e 0x18411e82390c5a 0x704017827512ea)) (q (w 0x14944c140618062 0x3b42a682070bce 0xdec11f823901be 0x1844ef8cc50166) (w 0x704017827512ea 0x12b44ef40618062 0x23fc51d8a291d2a 0x297c5b38d66811f))) (q (q (w 0x23c1c18996815f 0x28a451d8e9513be 0x283c47f8f8b0c4e 0x9c09480b51306) (w 0x81411e82390bce 0x18407a820b153e 0xbc13a81c10062 0x2b6c3748aae805f)) (q (w 0xc6302859b1126 0x34c2030c3b7004d 0x2d52047c2df037a 0x1be45f740cb82ea) (w 0x21f456d84211862 0x1de2068c6050ce2 0x1c50c40d582ce 0x166a083ca2701e7))))))) (q (q (q (q (q (q (w 0xe0c18041238c0a 0x5b608c8dcc824f 0x5fe08c86051fa9 0xf020dec6391acd) (w 0xbb20fcc5c51946 0x18f46c041ff86be 0x80e6eb85ae8403 0x46a111c6351085)) (q (w 0x107c206835300ae 0x38ac0868121182e 0x2b7c3a481251b86 0x18142c386350446) (w 0x4963288c408237 0x88e2d78bd914b1 0x360a117ce390ef1 0x156c11c42319042))) (q (q (w 0x5f43bc4233847a 0x5a43bc4235830a 0x9c3d68dfc846f 0x17c02e83da85db) (w 0x7261cf81c885df 0xfa2192c53b1211 0x183448e42c38586 0x213450d43378c0a)) (q (w 0x200c414847286a7 0x2b6c48689c286af 0x1d247588c2b116a 0x1e2c3c789d3138e) (w 0xd6664189c50202 0xd7e34987231669 0x132c4e185870659 0x3a321b5c4150202)))) (q (q (q (w 0x173c39e813b002e 0x270c40e8605138e 0x33c4349872d0202 0xdac5f084ff004e) (w 0x1a4c39189d3082a 0xac41ac89bd138a 0xd7c15f80270082 0x2a5c61b4359882e)) (q (w 0x2de40c9881486bf 0x1c7c1c58695075e 0x1b3c3b3876f0f46 0x15743cf4193804e) (w 0xdae1888e070dce 0xc441bdc6e700d5 0xfee1d183f48783 0x2f9466b87a3062e))) (q (q (w 0x3b64008800f1be6 0x365a218c4170d26 0x1b3c229c6e70622 0x10c6349843109fe) (w 0x11de396878b18d9 0x17d43b78cb116c1 0x64c1d08f508907 0xb0444485930e3e)) (q (w 0x39244c787670562 0x26f477d826b12b6 0x15c44e188f108ee 0x320c2188e3f16ee) (w 0x33c433188e90b9a 0x105c349872d0e46 0xdb40e18e548327 0xe417e83010a06))))) (q (q (q (q (w 0x1a5c26a8e7f041a 0x2df45bb86cf0ee2 0x379c31e893689af 0x148c03780df04ea) (w 0xd741b482ff07aa 0x135c6e982db0dca 0x132c5be8973122a 0x2ddc71f84830326)) (q (w 0x3bec64184310ae2 0x198c4ad87230e5a 0x270c34988e90dba 0x23c423b89bd04d6) (w 0x64e67884170b9a 0x64c34987b51311 0x64e3968193186a 0x64c4e385c9082d))) (q (q (w 0xb246cb419399e2 0x2f8436d84d50d36 0xc441728ac109fe 0x1a4c03586af0d5a) (w 0x57c5d8891485cb 0x12bc1ac8bc9004e 0x1c8c3c786810cf6 0x17240c989d30d26)) (q (w 0x262467889c71386 0x25f40af44179906 0x1354647852b10fa 0x10c65e486050996) (w 0x14c453a824502bd 0x10c47248be10d92 0x9c4248415122a 0x27141ac8bc90ae2)))) (q (q (q (w 0x105c4e98605199e 0x1a4c3918193095e 0x3bea1acc9bd1386 0x1bc72e8bfb0b9a) (w 0xc5c16d84d90fde 0x181439686e70e7a 0x135427f84cb0ae2 0x274c20b88e91792)) (q (w 0x64c4e18cf1095e 0x23c223bc6930e46 0x274c4de83591d2a 0x12bc5e48027082e) (w 0x64c4e186930e46 0x19c42db8c1086b3 0xda45718937138a 0x22b4316863d0c6a))) (q (q (w 0x29dc373873d16e6 0x1d2436484ff0eba 0xd6423b8e4917c2 0x1cb44e186050ae2) (w 0x64c4e98cf10e46 0x2624349841711d2 0x135427f86e68327 0x31fc6cb80450622)) (q (w 0x173408343598e46 0x209472544179652 0x2ec47c447785ce 0x135e2988e488907) (w 0x198c28bc7951905 0x105c48445218912 0x14ae36d8d96882f 0x14de3498a8d11d1)))))) (q (q (q (q (q (w 0x3722a3c54f0af9 0x1a4c47485470a6e 0x2bdc24740dd8cc6 0x1a4c16f8a6b1b4e) (w 0x151e7168af68a6f 0x20cc44785710ded 0x22645e88451092e 0x3742d9889f097a)) (q (w 0x1d9c1c284bd91ea 0xfc34d85b90d92 0x1b743918db70072 0x3e4641848911d2) (w 0x443318cf10ba6 0x148429b801d1db2 0x34ec25e403f8d26 0x1b443b38a01006e))) (q (q (w 0xfc724898f0d92 0x13fc2ac8ed91662 0x151c359873d05c6 0x1cb46788c830ba6) (w 0x1a4c47486dd0cc6 0x7429b85210912 0x14dc5c0403f8326 0x1c8c01f8b290b9a)) (q (w 0x23d201fc1930a42 0x3e46db839f0b26 0x46448643858d26 0x153e29b898a897b) (w 0x64a2b0c5cd1651 0x2b0201fc03f0a9e 0xd9c62b847715ee 0x23a467882e30dca)))) (q (q (q (w 0x322c67844778d26 0x33c0ce454f831a 0x26442ce885f0fae 0x3741068af505da) (w 0x76c2c2833f066a 0x1c7c34d80110072 0x3e6c5be8e7f1546 0x14142a78b31070a)) (q (w 0x2f8431483130996 0x141c2ac86b30a56 0x11dc3738cd709fe 0x198c00e87230e5a) (w 0x320c3c5869311d2 0x23a067c03f0326 0x18f453b408f98ce 0x18143a485710d92))) (q (q (w 0x2a8c6da869b11ce 0x33c42d18561070a 0xc4c2828be1082e 0x23c37384ff0a56) (w 0x23a46938723003a 0x320c3c5872d0d26 0x165c0088f9a81bb 0xc4c282871f01ba)) (q (w 0x1b9c27f85070a56 0x23c00e872d1a4e 0x320c3c5869311d2 0x3c5c240dd8e46) (w 0x2f8419d82cb09fe 0x1c8c3968e49131e 0x323453c42cb8d26 0xf4c0d481d9048a))))) (q (q (q (q (w 0x15642ae86b307ae 0x1b243738cd70a0e 0xe4295869b0622 0x1cb426880450086) (w 0x1a4c474801d0e46 0xe7c0478c830f16 0x4f43734043873a 0x10c7cd88a309fe)) (q (w 0x198c00e85d30596 0x23a40478cf10556 0x320c3c584170d26 0x2cc2021c0dd0e46) (w 0x151c359873d0ab2 0x33c06e84830086 0x23a401f8cf1011e 0xfe0c986930e5a))) (q (q (w 0x10e641878f1329 0x82022c5c91329 0x33c2010c7890b92 0x134400a4045808a) (w 0x11601f8044811f 0x33e50d83e30f29 0x1b2406ec6fb1c21 0x1ecc456869b075a)) (q (w 0xcb442f8b650562 0x105408c85870b3a 0x4f45e5893e827b 0x2ec448b841511da) (w 0x19ec4c8824114fe 0xf5c1e98c830d02 0xc4c2cb86c70e3e 0x39fc5be852b0022)))) (q (q (q (w 0x155c2a984cb09aa 0x3a3416584ff0a0e 0x1ab400e80270e46 0x1a4c39686af05ce) (w 0x7663ca8c38827b 0x10c6788723027a 0xb9e23a8a30827b 0x2e2a196c5551d19)) (q (w 0x1a0433d824114fe 0xe2c1eb83d31906 0x44282859711ea 0x14ac7cd8e7f0626) (w 0x13fc28385590aba 0x1cb4359873d05c6 0x2df401386930e46 0x14aa171c01d0596))) (q (q (w 0x335c1888d970a5a 0x1a4c39182cb05c6 0x1c8c09e81d9003a 0x11402182e719e2) (w 0x1144c98193007e 0x4f42e78516827b 0x10e01f8cf10086 0x173c05d80531435)) (q (w 0x2ec1f189928177 0x740228cf10086 0x2b9201fc193007e 0x1f7c48b40438e92) (w 0x23cc4ec893913b6 0x64c29b803e808b 0x2ee570866a807f 0x1cb438286f50149)))))))) (q (q (q (q (q (q (w 0x16dc24740a585be 0xf741ed871b11a2 0x4f659482df0e5a 0x1ad20c9ccc910b5) (w 0x50408c81930402 0x27644b5893e83b3 0x91443988ff03b2 0xf402081dd040a)) (q (w 0x1dec53285f50c56 0x1e5403f83f90db2 0xccc46784850372 0x37bc013836d125e) (w 0x19e46f48235078e 0xb7c155872d0ac2 0x13fc36e84511986 0x1c4c5b985590a0e))) (q (q (w 0x234438d84b90e32 0x29409e836719ae 0x161c7a741d9807e 0x23fc165ca1d128a) (w 0xee4198847f13be 0x174c3c484750bc6 0xb7c155892f0666 0x234438d81d90e5a)) (q (w 0x2ca409e836719ae 0xb8e01f80a51986 0x8ac23f8c2111b1 0x35041658f951246) (w 0x105450e8a0f11fe 0x1c6c25c814108a2 0x11d409e82ab0666 0x330c33d86810f12)))) (q (q (q (w 0xb2e01380a51652 0x24bc2e982e313be 0x330c16f82ab0e5a 0xd9c66b88d11652) (w 0x76401f80a5027a 0xce425180de83b3 0xfc457f42e38372 0x3b4171831d05a2)) (q (w 0x174042870d02f2 0x7646f782f905fe 0x381c66182df0556 0x1c6c25c8b730aba) (w 0x4f41b38cd711a2 0x334a0ecc03f014a 0xbfc38688cf007a 0x68c0d281730a22))) (q (q (w 0x76426988bd02de 0x1574468871b0972 0xd9c5b98cd71c0e 0x4f459482df0556) (w 0x36c46741d9814a 0x3eec28882ff007a 0x22f40b781a3034a 0x68e16f82ab09a6)) (q (w 0xce647d89690325 0x1e5406783e317a2 0xdb409e84510596 0x29466182ab125e) (w 0x3d44ef872d05be 0xb4453280d701a6 0x233c0dc80ed1696 0x24bc0a08c710312))))) (q (q (q (q (w 0xccc39682df1986 0x34e052813d0556 0x33c1f188bf0671 0x8144ef82cb0f2a) (w 0xd403f8033053a 0x8943a1847f1f76 0xccc06981790456 0xb7c155836d125e)) (q (w 0x68c0a084511986 0x16dc560854b0aae 0x294594813d00d2 0xc3450740cf8e5a) (w 0x11d44ef8945143a 0x34e70a8f070f2a 0x1a0414d8f070f29 0xb8c41d82d101a6))) (q (q (w 0xbe41ea84c502f2 0x1cb40d180cf1bde 0x4f466182df0556 0x155c2a584ff0282) (w 0x29459485b71582 0x1abc0f08a7b00d2 0x1cb416f81d916ae 0x376418140a5807e)) (q (w 0xfc05289c8819f 0x34e2bd868c814b 0x265a06bc4191019 0xeb201fc0a5007e) (w 0x14c48f40a581ba 0xc41af40dd923a 0x161c25e811910aa 0x812018c7490c6a)))) (q (q (q (w 0x17bc45a40ed8bd2 0x6261288636827b 0x3baa0d1c01107f5 0x335c3738df309fe) (w 0xe43d441b98d26 0x30d45e48f110f6a 0xbe20ecc6930e5a 0x13aa0f0c2db06ee)) (q (w 0x2a5c55842258e72 0x2e9452688a505a6 0xc843ca422b8e92 0xa6e47c875b0912) (w 0x258c50682d315f5 0xa6c64187451a2a 0x30d214dc8f9007e 0x1cb4013886109ce))) (q (q (w 0x1faa14dc29b11f2 0xfc22e8571053e 0x111c183429d8c6a 0x346472782d08597) (w 0x21046c782fd09c6 0x21c4168c2e11dca 0x9c23281411f7e 0x234c165808311be)) (q (w 0x994136893f01ba 0x28346da829d04b2 0x1c847be8bd7199e 0x1cb414d88f91432) (w 0x3bc7cd429b807e 0x1a4c72784af06c2 0x283c077c72d0e46 0x23e43f68a0d0512)))))) (q (q (q (q (w 0xa7614d89d909da 0xb4c50785ed18ad 0x22dc4108bd307a2 0x29640ae846f1176) (w 0x282c31a829d127e 0x1fb450684ed1432 0xe3447c829b13b2 0x39da14ec03f004e)) (q (w 0x1c1471f8871182a 0xb2e2e68ccf1ce6 0xb6c1bb8aa710e1 0x10e470b8b3914aa) (w 0xb2c14e87250262 0xa6c4ec88f90512 0x30d41128a0e853b 0xb2e276872d19ee))) (q (q (w 0x229454b829f186d 0x282c16580271742 0x13b450c829d123a 0xa6c4ec87ed141a) (w 0x1734113429b91f2 0x23ea113c8f90536 0x13b4083803f1cc2 0x398401f429b844e)) (q (w 0x3bc50e429d844e 0x15c460e894104fa 0x41c3028663007e 0x13b4083829d09da) (w 0x286a077c29b044e 0x3f6214dc8fb0fda 0x1cb447e878f18da 0x1cf41b08c80853f)))) (q (w 0x341460584ff1286 0x1c8c34984af1f36 0x1cb414f87ed1fb2 0x89c2768107007e) (w 0x77c0ef0536 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,138546787311701),(4,1491011),(5,7969754636150751002757),(6,1805979735667294212),(9,1139534415212847257),(10,119860593524869),(12,14647106643980540108804),(13,119860593524871),(14,127008962437301),(15,119860593524883),(16,1139547610023682263),(19,1474612),(22,37782842865465004040388637),(23,8412431456273836417156),(24,4612122915425703338009),(29,62870636594532526574338181),(31,16711999542),(33,4612172442924828844057),(34,7896071241548032049216),(35,139103321989303),(39,2535563673064633013018261641945113),(40,436884902009806879),(41,16979255381),(44,1031439227391869092),(48,103365100077108),(51,3579082717203660242969),(53,74357719596934550942761128),(59,7121303503895436451997),(62,65287897924442826694860933),(68,63473172402019598830568598410757619756),(69,1121522216397889729),(70,15034097808),(71,1031444175261311109),(72,386578382959305066761281567924922548912145),(73,1040457420286337199),(82,940927521757171778295085572116),(83,609134207144267341509550129302),(84,8191075032088661450767),(85,124807321936022),(86,13691822245),(87,7748142940296344151283736873721900),(93,4058720597063177322528),(97,968374537145360519),(101,8523368657784918974599),(102,37783027531083367871692858),(103,6490633545776819385620021253677088),(104,37782510914157413711216669),(105,77379554481080115515359377),(106,716156463525970052),(107,123617277219031559224901678),(110,139102583488540),(115,25691666153878105062809606),(117,12544200348019135275027),(118,4482878044082744748514611005898892),(119,9187518997881976856600),(121,16912449623),(122,6936696433976968110220),(124,1040455773166428295),(125,16980549846),(126,334876235092621735177606916978189998931988),(129,46525130028078520911665808566995312665),(131,16913186940),(132,8302003220349753483417),(133,17613995112394178188941906138840055814),(135,1002816059063645395572853194758),(141,309517049934625066598818816032),(142,77379554359467529997664415),(145,12544348973407935283220),(146,9224385467181551575197),(147,869287647822094472),(155,210013231112254),(156,98966516727957),(158,14131093216321379672084),(159,130857387475110),(163,549700692145365843257385468049),(164,871594416375427377095166386201),(170,20771337584984557126073203829854609439),(171,6288156113455150677474847945580594),(173,1153060608063275196),(175,343046002763478438157158746653453903437972),(176,13023815693936053395461),(177,6288235297788053268561628361850898),(182,4612122914324513988633),(191,37782510923167361879416857),(196,28412155107918484628250644),(197,7896021713497137275014),(199,4612068869479248314397),(201,240180014953544966570481205268),(202,8523427210627657425065),(207,9335178530961013309619),(209,42041825443643514352223270475790712965),(219,37782141979264944538116125),(220,5132058768465042173514434253013160),(222,2150175607070007400802309477163052),(227,36875853429412795251048468),(228,66196437080656958865965203),(229,75564874335441879278280851),(230,1585320401456848913),(231,1950087779065298964),(232,123708011511961),(233,79170474549257),(236,1121523316177674409),(239,4612109407375734775863),(240,1040437628540100772),(241,1031424932129742981),(248,16980426966),(249,1121499673456427156),(252,37780887443024900887027720),(253,62870636581021727692275848),(255,1035932929870848134),(256,29319845709404375378812948),(257,4612122897831369629721),(265,155996766666115920032627212292),(266,28412155116929533650141204),(267,210469454010749894714980565017),(268,114860939934234693262360653),(270,122105418914195276265070624),(272,29319845686869884097691656),(273,4612109387032487518233),(274,636377351706840189066081116329),(275,1121523312150347800),(277,4990044759105381678589906843525170),(278,548888),(279,7969714099905478410372),(280,1950104272545177622),(281,7637807818416556556438),(282,118209782145156),(283,824242854582861956),(292,66800715545543184231907476),(301,307041168638461097597651427356),(319,557140118928181498678174949518),(321,5192910944804581875748040850210961),(322,9335065917328211591327),(332,77379554463065167384551569),(334,75264155427949782950928408),(336,9335178538108174434461),(337,41875671944170399535920279178701938843),(338,3309667),(339,1842030526073356337),(341,163),(342,135252212474006),(343,2150173131189928875084353894891550),(346,160531650748420),(353,846776247359053957),(354,8449626698792509481108),(358,16980574422),(359,1026915284316102788),(360,2776757228035155554357449721566414350811431009),(362,161631296610310),(370,5111776360372806041058845463593128),(371,138555176222816),(372,37783433354946639397535773),(373,1035923583082487942),(374,98966515687445),(375,104465886683271),(377,4612077876679644028959),(381,73752924623188422783451269),(385,14906410421716555046944),(391,136904567357655),(394,51509329334359951176778211917119528966),(396,1139547609352380569),(397,1139547611432755381),(398,102266259734690),(402,138550612819992),(403,15238050989730165088281),(406,9187555032727920631942),(407,1207024624592855044),(409,105016045478050),(411,85770296369245),(414,8191345248066774179987),(416,8744747577974843482260),(419,1139537711398051865),(420,86441664311034065799340054),(421,77380587498732848476881044),(422,14094753691269427855407),(425,139103255052384),(426,130881309792778158476623897),(427,262462633466165444101101944862),(428,616566381589736002355423674533),(429,515045321926098099812703469702),(432,4990064567660894356052554785489055),(434,1261038133911388167),(437,8818336395886077386897),(439,74357461319984127709347991),(445,74357461319988525755908264),(452,5829608022639924183093),(458,10810269462086988431426),(465,837769598330101906),(467,1589788262325731348),(468,1866130252360779871084523250941964),(475,103366241058964),(480,74357461319988525755900072),(482,515041393876433066745964642444),(490,6494015113552454615174),(493,104465886920854),(497,1139537711398584407),(498,8523427186985741443222),(499,1396149423549374486),(500,846776246755074181),(502,1270082716897075218),(503,1878034033922203674),(505,1139547610023649473),(506,76473634987712128990503090),(510,544755279439118145865691381904),(511,9076770979996205965462),(515,14905446628856040898589),(530,32038858784290777862602780),(531,6862963503626974257287),(532,307041168527758110209454997532),(534,9445602249538486378641),(535,436899745752399889),(536,1544941850216539603841002426369198717343475523472167927868),(537,1139514621721690274),(541,139101174472756),(545,851279847053607069),(546,1153060604975915181),(550,123159865647129),(551,1135011022027219100),(553,604186981196882199608177361064),(554,2150098845719631791801134525636612),(565,1391626030229389320),(572,869299743725289634),(575,860288145685758111),(576,77379554490089513927573649),(579,105015575683230),(581,122113314174702019548717088),(582,1387141674538803220),(586,19647332235236435579551764),(589,76473708738658527365038268),(590,77379554359468629844836509),(591,56497869158019043824780075127055523860),(594,69823657410009289765150852),(599,9298258017367941783685),(601,3210116308882340356121),(604,1040432131183288470),(605,6247192628587761709022691471802374),(608,512564606734553706001419346056),(609,887298196832829572),(611,46525130010744942251767831228198420505),(612,124804368744580),(618,13691822212),(619,9187519006130193408196),(621,12618009843415246102553),(623,68915892971987167645597828),(628,534855084482648918173072826518),(630,139104932913345),(631,63473111515171870472424841486235263020),(632,309514329667054472000648224793),(638,15053020595190753755202),(641,1040433780048076967),(644,47153420190267051738824764),(645,8264902537481343279200),(646,9076667379610442653865),(649,1121499673456222355),(652,1134975282328608797),(654,15053034108739421585474),(655,136903627546777),(656,9298280536465791000641),(657,9003042556544777068750),(660,67707446749699107198189704),(663,1121523316177870989),(666,1135045110847455431),(669,138550613057660),(670,2150158271677700482952799449350159),(671,869298643609600052),(672,9335151503314122981533),(673,27716673615),(676,140754468937943),(680,102762605791365006471888902),(688,1121530462063747225),(690,604179726055337331169753841814),(693,1585320400316006429),(695,1585320400853245984),(699,1031430430090666036),(704,1031423831812808851),(705,1531274456545263635),(711,1540282755445891091),(715,119861130453138),(719,126457864577158),(723,7748727293939270622022410609287230),(725,36557684857128993526488914619855372424),(726,1022612829911044034013405044761),(727,1396146124611641369),(733,14966907031),(734,8523413694331284504783),(735,999917878962077846),(736,8191327264456335212694),(738,11363757328498918924313),(744,139101174259764),(750,869295345141883030),(754,170982246170686),(756,995397782834733202),(760,11806353092076257116189),(765,1585320401255530525),(768,37781330218942909888503828),(773,5838921759),(778,349852148927503761762194933691601900609633),(779,29319919527918515213860884),(781,210014103363639),(784,309517956370694817696558039095),(791,69952773377026010453851045877095014422),(793,12986944727088862855199),(806,1711554783766814797),(814,1067465274826399925),(815,14942245541958624911366),(816,26297272838395678129823769),(822,240188780772685948737334542358),(825,77379554463065167250063519),(826,549710363957796167558068674705),(830,1013428126947205273),(833,74960115813791545119973398),(837,4612122915424159850521),(840,3252323),(842,100067639189659),(844,7121298999746523029649),(846,129757741613220),(849,2435168396455438237700),(856,123314344747336099095494722),(862,14905446626656480772125),(864,124830114095222513684111382),(865,1139542110049312935),(867,138555311210682),(875,138554371768524),(876,130307430383788),(877,138554371571884),(883,16040706222),(886,5131994374424140835061297017135237),(895,1927607717301207090),(906,14020088513048997437500),(926,1108012517094441158),(945,1116992773749923925),(946,15385147558008279416877),(948,11363577184513824161817),(955,9445602263833949544608),(956,9798992004),(959,292764215905984532),(972,1751936540138848260),(973,623969536944935862578318843929),(974,1769950938648330244),(975,62870636653085369849487502),(976,51177427936563469212387987540404125700),(978,1823994134176776196),(979,1842008532686258180),(981,15385147558008749203476),(983,418473304254869884976769581088),(984,9003042556543501901988),(985,3547445),(989,99516339626118),(990,3481873),(991,626464157218677831915835392145),(992,7895967656007152246870),(994,29319919496380670149894164),(995,3252503),(996,15384967400829850394653),(997,1720513061868322878),(1000,3449113),(1002,3514649),(1003,3547417),(1004,3219739),(1008,14499438108649850052614),(1010,3514653),(1011,3547421),(1012,3383583),(1013,4058720597062372016160),(1014,136904298733721),(1015,869296994006646920),(1017,3318049),(1018,3350817),(1020,3252517),(1023,2435177404754204606468),(1024,3350823),(1025,1769972931565568044),(1026,119688268305299409180672066),(1027,1783483730447679532),(1028,7969961814378463568007),(1029,1819512527466643500),(1030,1842030525603495980),(1032,232759024658444847513057091609),(1033,8117414155484079988869),(1035,3136194219649335025689),(1036,1121527164602876001),(1038,37782326446705681499455508),(1040,3547447),(1041,2515281263158786803703400460992540),(1051,3547457),(1052,29319845686869884097708052),(1055,562996686222671901),(1058,14942340130748496445506),(1059,124826092304153396034289690),(1061,1396149423549374502),(1063,188022595969046),(1064,1878068121400131634),(1065,7637744768020833730696),(1068,4612100396326377136148),(1070,4612100396326712680473),(1072,1121531562246447257),(1074,4612122915425703477313),(1075,1130507972356915350),(1076,209463475421276),(1077,1720442132227350577),(1078,1261043631469527057),(1079,125354124558468),(1082,1720442135247331383),(1083,391859900516835359),(1084,9335047910077265846336),(1088,62569032400989367489888392),(1089,1134987379439861884),(1091,963850593599782998),(1094,684627416702812184),(1096,1008886589873487968),(1097,37783433354950489835978772),(1098,968374537346662550),(1100,1040435979809554582),(1101,549492486222389279),(1103,92368640942129),(1104,136354073264332),(1107,1711436586065240109),(1108,1116993323170717828),(1112,19647332235247982129479712),(1113,15385134050509878386741),(1121,56497869158019043824780075127055556633),(1123,609136323133350497794323972231),(1124,1787965337627672585),(1125,819734303528853558),(1126,725166955476254736),(1127,864796143695151248),(1135,6235715655576511996049),(1140,1121527164602957921),(1141,1116985626589282441),(1146,9224493560170953719986),(1147,9076838540037863366854),(1154,981897982155882520),(1158,12544348973408069525524),(1159,74356059173766546995822742),(1164,8117436686676624883865),(1165,8523265057398753345686),(1172,3579051186508106293273),(1176,689133764974657566),(1181,14093875475599671697463),(1182,703187724824897537175839735820),(1189,113260906021007),(1191,63473172372309037777039007370652794924),(1192,1261029338288168967),(1193,18135916674775919785852948),(1194,1139536611954204808),(1196,1117016417612955807),(1198,135802303979668),(1199,614065411171605322287152537631),(1200,7969961822626344386713),(1202,1031424932129833108),(1203,9187514495383337353363),(1206,8523409190731657134287),(1207,1040457421293019302),(1208,11363757328497979400217),(1209,3579051200253008257049),(1213,37783433305411993446514748),(1215,9076811514592278274198),(1222,2398346975800010866708),(1223,1121523316177797284),(1230,77378373745318368619258009),(1243,1265547233580154912),(1245,1441187618577653777),(1247,3209981195944106106905),(1248,9002835366219214913669),(1254,7181353014),(1255,864776896871931929),(1258,240180014953599021312559521812),(1259,896314743211597958),(1266,28412966877232324765974536),(1269,2072821),(1271,7969961814377993674887),(1272,9002880402216092803241),(1273,9335092958717990576297),(1274,36876296074709370749034521),(1276,98966516703367),(1278,19647332235249081842376729),(1279,93091900179186579986096153),(1282,136349240836228),(1284,8301958157964865118341),(1290,119860593524820),(1307,15089914069593136472110),(1314,8117414157133615939717),(1316,18135842811238431282331656),(1321,1153058410180960472),(1322,846776247090651269),(1323,210015110283326),(1324,1720443783440949279),(1326,114860497212369227316109380),(1327,210013029818430),(1329,11363577188362450542617),(1331,3383639),(1332,3383607),(1333,136904567357623),(1334,18740379584583234373206036),(1335,25691961310803128658108438),(1336,9335065917327406284959),(1337,3416445),(1342,8818331890087829471368),(1343,544759509646406076895413289100),(1344,15385147574503101579341),(1345,1589822349669490710),(1346,2535576055185145854442073225543724),(1347,68010194893611054185111712),(1349,1396149973036736534),(1352,1531274456680013844),(1353,1153058409308528856),(1354,9076897086833086128283),(1355,3383679),(1356,37782510945686460199043127),(1357,563001636642340924),(1358,292766962805800977),(1360,11438305414230294315014),(1362,7121204408210355814535),(1363,792726454291079303),(1364,563003283292282909),(1365,1720435536365625399),(1366,227056533880894),(1369,1585320400517324825),(1370,869299742987010207),(1371,7969961819875954598024),(1372,58337607564905675761115289),(1373,1153060607593439420),(1374,1035913686403522593),(1375,2531613),(1376,117661570228358),(1377,136905708208309),(1378,869283245211238424),(1379,122113314174702019078783005),(1380,3137889),(1381,7969961813278951940243),(1382,614092616688596178394959511687),(1383,1860053722890649650),(1384,53171269989667405922270528087676682269),(1385,3449141),(1386,210015110414430),(1387,1855536379099480096),(1388,436900845263773713),(1389,3416405),(1390,29319919527918515348176916),(1393,3514721),(1395,436900845264027665),(1396,8412526042313250906278),(1397,3449173),(1398,1866192158128120523177374324523020),(1399,75263934305763913476087965),(1400,10330320810210863775751),(1401,77682819084264537685663913),(1404,563003285574426694),(1405,4612122903329062166566),(1406,210015110414398),(1407,9002857884217687482516),(1408,19647258394216945212899348),(1409,1153058408234393753),(1410,1720442134173589559),(1411,6973432263148120498208),(1412,1040457422433755271),(1413,1400686561704026167),(1414,1108012517094178982),(1415,58830382407709),(1416,12986944727088527310875),(1417,2629943),(1419,57429843203460139597349006),(1420,15827698275141298602004),(1421,869296994543542434),(1422,1441187618577842208),(1423,102770058275970783923052564),(1424,76472675473262179528188052),(1425,4612122915425703395350),(1426,11363577185613537116185),(1429,136905708208180),(1431,262470492037476332793191841836),(1433,71334740861516989099909253),(1434,1099004218327728277),(1435,9187491964738669551769),(1436,1098981675319402643),(1437,193520556802127),(1438,4612100397425888780319),(1439,4058720589364112654367),(1440,10330559516384881221654),(1441,9445872513898734067869),(1442,1153027619224346784),(1443,63472868126256626652379754119018430508),(1444,14698553488),(1445,1098981675453816980),(1446,105015844151461),(1447,3416373),(1448,1441187618913247257),(1449,2793781),(1452,118209782268051),(1454,3137857),(1455,4058707070319363227680),(1456,29319845709414273399390228),(1458,3514709),(1459,210013029818447),(1461,93098061391701701283749892),(1462,841892317581220102634742194196),(1463,1139534415481462938),(1464,13023838211936069525533),(1465,16040706239),(1466,116010759012502),(1467,1139537714687090857),(1468,9335052421375286984858),(1469,138555177214076),(1470,1613965),(1471,139102583455768),(1472,16980295848),(1473,9224371956933029240979),(1475,9298122882436387487794),(1476,3579060207451860369430),(1478,7969862734086948462728),(1480,118208439959606),(1481,860288146155643045),(1482,86867257753655),(1483,3121461),(1484,37783433305389451108917273),(1485,1391681012522254396),(1486,69823657410009289765077124),(1487,2398346975800010735636),(1488,1711436584387518493),(1489,77682671352606235182931997),(1490,208915598639164),(1491,1396151622304153638),(1493,210015110283311),(1494,9187347844052699832473),(1495,869298093920936096),(1496,68725181423645),(1498,67102393593621030745907342),(1499,2398346975800010866710),(1500,68008718906352535110664213),(1501,4612235505416387600413),(1502,7969714102104837128325),(1503,981897982155833478),(1504,623996137740789523634957238440),(1505,74357940935341591244529842),(1506,1400688211777126460),(1507,7600977380114030616710),(1508,1040457420152053892),(1509,4612077867333123825689),(1510,1012719580079057849254460727304),(1511,549702807101422341259813699608),(1512,711652310518341665),(1513,3449175),(1514,4612077878329515450423),(1515,136905574113496),(1517,4501428926438655279142),(1518,32039670540121858879045636),(1522,8523404687681248616600),(1523,10330415389651463372805),(1524,14610298737421724516418),(1525,123622995615119366364069913),(1527,37783433305410893599178784),(1529,1387141674270367780),(1530,74356059173768746019111074),(1531,1711436586065338413),(1532,136905640575000),(1533,27808430157955459302195208),(1534,77378373754332164943773841),(1535,141304157175905),(1536,1139531116677685405),(1537,1139536614974398628),(1538,139104932864215),(1539,7969808684294551576709),(1540,33551602609415338357899308),(1542,1396149973036736550),(1543,1139514621251829917),(1545,1585320401323090000),(1547,4501442454832206561312),(1549,12544348967910376710164),(1550,4612122918174146879519),(1551,609138741169542762573115752581),(1552,66497856833787026402918545),(1553,4612068869480053448724),(1554,4612068869479718101021),(1556,16980426977),(1558,1396151622304178214),(1560,12544222866021097578525),(1562,140754200477877),(1563,1720443784515035223),(1564,1153058410180903008),(1565,140754200461543),(1567,9445872513899338244253),(1571,9187519004480455884934),(1572,19647332235247982129446932),(1573,193520556802080),(1574,1585320401322909721),(1575,8449478080004202217634),(1577,117277168079804643483525124),(1578,6752269527285920596103),(1579,1121523316177813670),(1580,117659019255903),(1581,1396151622304178198),(1582,11437373174605322559513),(1584,9445602257235269116061),(1586,549703714459914880380212297878),(1589,9298280543612281815094),(1590,140754200477925),(1594,4949474988139360190908788021829652),(1597,1787965337157812228),(1601,140754200355045),(1602,9445602263833278390417),(1603,9187577554025062252696),(1606,117658348167263),(1609,10330613566177009647636),(1610,564567155771003225575670390932),(1612,1031427681043259561),(1614,1121520016703365301),(1616,11363577191111095369757),(1621,4612100385331260874784),(1622,15384967400829044949012),(1626,16712114228),(1628,136905641082966),(1629,591805161882311353947127013526),(1634,869298643609600157),(1635,2629913),(1637,19647332181193240051105812),(1638,138554371571901),(1639,1121530463137751193),(1642,74962403673992326500507782),(1643,16040648878),(1644,1540281106178498585),(1647,1720443782971187231),(1648,77378373722804218773110941),(1651,77379554476576516559077533),(1653,1139540463197888669),(1654,972865490711134341),(1655,136905708314840),(1656,136904701681880),(1658,9445602259984048185489),(1659,136904701575349),(1664,3579051193653321211912),(1665,75564874335441879278280861),(1668,103366240837765),(1672,9003042556540749947013),(1673,124807187701924),(1675,124806717800596),(1676,16040706225),(1677,212945636025492529259076435972),(1681,1441205211435089937),(1684,1107986125795221654),(1687,7969862721992052097172),(1692,4612077876679308206102),(1694,477902285560816616055923515547),(1696,4612077878328240087065),(1697,633893309312749000191349375135),(1699,1139516821281816738),(1701,16644890851),(1702,562997787881807901),(1704,9261364533069014925476),(1705,8781690634858308878470),(1706,77380587539282836839481501),(1707,125355601207437),(1708,140754199961781),(1709,8449478080004806123673),(1710,9076766473646993752159),(1712,14647012062339038109700),(1714,15053020599039849799746),(1715,262470492037476332793527459884),(1717,968373436358566035),(1718,1116998822943662096),(1719,93098061301628609023344644),(1720,123314344747337198942650434),(1721,436899197338763296),(1723,1396149973036507155),(1725,1026918033095172228),(1726,1585320401255964704),(1727,10330559504839942021139),(1728,29319919527918514005606420),(1730,1720435537305067551),(1731,614092616393416745269033427094),(1734,208915598762076),(1736,140754200461366),(1738,869283249304879120),(1739,73753182891143742128226472),(1740,77378373745324965554774164),(1741,12987070831176964505632),(1742,208924121587772),(1744,7969961827575153287318),(1745,1711436584052023325),(1746,1117010915759415428),(1748,25636462654),(1750,1139516820879220884),(1752,136904298913985),(1755,108312969494662),(1757,1585320401322639391),(1758,1116979029519540358),(1759,18135842874288826065534996),(1761,4612181467719021535264),(1762,8523395679381877997718),(1767,19647258394216945212882952),(1768,1139547059999326365),(1769,626471413061253001856599474333),(1772,14942340134597927993410),(1773,4612122914324513816607),(1774,14610298741271156064322),(1777,8032705744873831698109764559454240),(1778,9076798001593969721415),(1779,29319919473846178935898120),(1781,9445602259978812637200),(1783,96768366002309),(1784,1860038327513047062),(1787,3136194219649267900441),(1789,29319919527918515347783700),(1791,4501501003276764282912),(1793,62870636662092569238446220),(1794,53198639737299335484866695),(1797,92917859754023),(1800,14020088513050138124341),(1801,1153058410180829337),(1803,9002826355171669549204),(1804,549707643026093256057979797638),(1807,2793783),(1808,7969961814378463568020),(1816,12544222866020157857817),(1817,29319919496380671626313757),(1818,762591013689665897835383635974),(1820,972865490711117959),(1823,1040455773166313607),(1825,32039855016569794759639046),(1827,5903665252851260727429),(1828,1121526065091354820),(1831,1121527164602982497),(1832,1022421581635739802),(1833,11437373172956055117849),(1835,1031423832416821381),(1836,12617964804669589348377),(1838,117661570228361),(1839,1108016365720846471),(1840,563003285574426679),(1841,1387141674270367764),(1842,972865490711109768),(1847,9076901588234025877654),(1848,1121523316176773159),(1849,7969754636151019479173),(1850,37782953658532082238308398),(1857,1878219305859563570),(1859,7969961814378463568008),(1860,462799306899207946952516221462738133770261),(1863,1441187618107940889),(1866,4612122914324849532953),(1867,1319612968828518444),(1868,968378385771577497),(1869,193520556302353),(1870,135802303979684),(1871,126457663250599),(1872,2150158270771006118245676664365102),(1874,193520556802135),(1875,1396214294936739878),(1877,4612109404625479065625),(1878,8523409190178344132761),(1882,1441187619047702573),(1883,1441220604597878829),(1884,63472786966907651287316372469731147820),(1885,3910970977696532979718),(1886,32038563591344653896835078),(1887,1819512527936544812),(1889,15385147574503235821645),(1894,63475357754257671850197139),(1895,14094852772111974023247),(1896,11400479697451006214164),(1898,68916889154720540321357977),(1900,76473007717336732327542916),(1903,9076667379610442629270),(1905,210013029646383),(1906,59847953106111429574983815),(1907,135805055443108),(1911,1135026966690889852),(1913,1117016417277452433),(1915,76473007717336732327542931),(1919,477435990219538476),(1922,1540278906819895303),(1923,139100368904339),(1927,136904701575336),(1931,6420241645857945133211),(1933,17614096554156082120668585983861948447),(1934,6678405983748827086872),(1940,3136239256746529644569),(1943,210014908694575),(1944,11363685274753373192237),(1947,160532791599108),(1949,77378373722800370482389145),(1950,100616253898804),(1951,125906699329705),(1952,1116978479696093205),(1953,9187491944945446731924),(1958,74356059200793093166407842),(1962,7896134314484145922214),(1967,136349105725449),(1968,1116980129031184516),(1972,3579060210200840953878),(1973,3579060210200840953881),(1977,7121298999746992775313),(1979,8412404431376664789022),(1981,6678505071188846551193),(1991,1720442132025958439),(1994,292768062317445137),(1997,9298258017367942070404),(2005,26297272802364132197343252),(2006,8782446786113691199013428620574726),(2011,1121523316178034841),(2015,6235715655576512020613),(2017,1035927981732978822),(2022,563003285574426644),(2023,1301598570319036460),(2027,68915413338628502156787877),(2028,1121521664493617176),(2029,6862963503626974273679),(2030,837766848812695697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2637238 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6c3ca8c831451 0x3edc491429b81de 0x34e47bb429f91ca 0x33c47398e390282) (w 0x161c080828b1e86 0x21dc5dc815e8597 0x23fc349822b0bea 0x3bc39682cb05c7)) (q (w 0x105401f838d0eb6 0x9c08f829f0202 0x173c17142cb844e 0x1d6c077872d0596) (w 0x40420a803f071a 0x89c013811f053e 0x23ec7db8a1c853f 0xa7c22e86008597))) (q (q (w 0xb2c0138415007e 0x89447f429f8536 0xa7c67b8c3510c2 0xa7e14d875b0e5a) (w 0x173c165ccf113bd 0x3bc14d829f11e6 0x286c2e78bd68537 0xb9c390805316fe)) (q (w 0x8aa14dc2270536 0x1c1439689db082a 0xfc67b8027071a 0x2f5c39081070c0a) (w 0x2f5c39081071cc2 0xa6c0778227007e 0xa7614e829a8457 0x105401f826d1955)))) (q (q (q (w 0x287434984ae853f 0x10c426b42e38eb6 0x28743498f9b02be 0x1d6c1c68b8705c6) (w 0x105401f88590202 0x15c430289db004e 0xa7c46a82871972 0xfc013838d170e)) (q (w 0x57e4ed86050eb6 0x30d43ad82251439 0x89c14e815f0e5a 0x57e115829b01de) (w 0x28744aa85810f81 0x2e8c4ea429d80a6 0x382c616429f823e 0x221441b8821092e))) (q (q (w 0xc52171c45d0ce2 0x30b41d7805580aa 0x117441087b318b6 0x25c4984307871a) (w 0xc3614381a9040a 0x4bc2a88049110d 0x221459d830d0202 0x10d40e1830710be)) (q (w 0xbf417f82b11fba 0x14c4a080831442 0x8a47ee80d8862b 0x25c7df830d0386) (w 0xb846078887025e 0x250446f831505b6 0x20c14382e304b2 0x3742b8842f11aa))))) (q (q (q (q (w 0xa74013838d053e 0x276c01f845d0556 0x14c3908c3b01de 0x89c0af81070536) (w 0x6a4376893081b3 0xb4444342e38106 0x20c171812f0342 0x250446a82d191be)) (q (w 0xb8e122825904da 0xb464a0827305a1 0x58c001810d1add 0x29a45a787fb0f8e) (w 0x20b44178dd91bba 0xb4446a8d2315ce 0xe3414f80dd1442 0x24115829d004e))) (q (q (w 0x276c01f845d0786 0x14c3908c3b01de 0x180c2fa815f020e 0xe14d822701b2) (w 0x10140b1c4111811 0xb8c0018051167e 0x3642fa86030bee 0x9c1c6829f01ba)) (q (w 0x276c22e8571053a 0x1c840298c3b1442 0x24115815f020e 0x3bc113803f0786) (w 0x3a2448640038536 0x22d420a8adb1ed2 0xf0c004893b1532 0x77406cc6050b0e)))) (q (q (q (w 0x23ec07788f3007e 0x89c0018b7f1212 0x106c54c415f8536 0x2424302815f11ca) (w 0xc4798b7f11f6 0x89c01f80ef0536 0x147c0ec88fe8007 0x19943c240ef8006)) (q (w 0x8ae18388ba82bf 0x8e415882451161 0x24140bd81c11806 0x239c17d8c01111a) (w 0xd741b383690dca 0x100c607805105b6 0xa6e58486930556 0x1d1c3e5889b0455))) (q (q (w 0x1b3c601877b0562 0x2cfa115c69308ba 0x241460088e717a2 0x1b9c16d85710456) (w 0x117414d86dd0b46 0x57c181422b871a 0x29a4410882d1176 0x211462b82d3185a)) (q (w 0x1b74115853909c2 0x1c8422e88ff1c9e 0x180c2fb890911ca 0xf0c00486050c0e) (w 0x3bc0138003044e 0x57e2fa8903007e 0x2fe400185c917ad 0x12420afc15f11fa)))))) (q (q (q (q (q (w 0x229441b8a9710d6 0x1d2422e8ba5115e 0xfc0778027082a 0x15462d422b82be) (w 0x1445d288af1042 0xa6e20a845d15f6 0xe341e580550791 0x1d541d088f480ab)) (q (w 0xebc0ac810a853b 0x1ecc1838c5b0756 0xe341e180091042 0x22ec55585988217) (w 0x1b74085885f053f 0x140c18e86af068a 0x36dc0728593053a 0x300c72482b10996))) (q (q (w 0x168c01f872d0d9e 0x240c11380ef004e 0xc584869302be 0xaac115890916ee) (w 0x18b431e8bce85a3 0x1e1447e869501ee 0x241445d802107ea 0xda437286dd0216)) (q (w 0xc74357834506ce 0x3942c9829d0a06 0x1cb415882c1111a 0x9c2d182270786) (w 0x2c2434987211206 0xaac22e8b770006 0x4426a4021807e 0xc7453e86ae8217)))) (q (q (q (w 0x393c47e42e38a06 0x303c43a82a10dba 0x22ec2cc88e50df2 0x206c4108adb0f92) (w 0x1d5458682d3185a 0x223401c82e3062e 0x844c784cb0216 0x1a4c5848b7705a2)) (q (w 0x89c15580030e5a 0x57c01f80ef004e 0xa7a010c22b1212 0x30b440d882115b6) (w 0x8601088fe8217 0x335c68c86ab15d1 0x1244375887482bf 0x29cc41688bb1c22))) (q (q (w 0x30b440d8a691042 0x1d240af86af05a6 0x1cb439e8b7b082a 0x1c843828cf1004e) (w 0x1c1c2de803f08ba 0x842e68ccf0e0a 0x23fa010c00301de 0xa0412040ef99e2)) (q (w 0x16d4355836907aa 0x34645b988e70b6e 0x13fc60e873d0dce 0x2c2472784af1f36) (w 0x15c447f87230d26 0x23f4302803f0e5a 0x13b448482271b62 0xc077802111e6))))) (q (q (q (q (w 0x57e0af873c81df 0x33c428f872d1032 0x1c142e687070b7a 0x89e00180ef199e) (w 0x3bc2e680210595 0x33c41138fd90006 0xe00180ef0b9a 0x23b2010c1750ef1)) (q (w 0x173c59540ef8006 0x8ae0018994844f 0x3c3a010c0211739 0xc077822b0b9e) (w 0xa7e001898a8457 0x86010816b1739 0x283c2b886051839 0x113c0fb81ac8543))) (q (q (w 0x9f455c81710472 0xda415089450622 0x16f43738b731a32 0x1d0440c87050e0e) (w 0xc64115872d0a3e 0x17341558cf1007e 0xb2e0b88da083ef 0x10e45658d09045d)) (q (w 0x8be1448b8d0262 0x18f4237824d182d 0xc640fb89a085a3 0x2e0408341f78006) (w 0xa7c0fb800305c7 0x7dc0018992860f 0x7dc730899083ef 0xa7c1158003007e)))) (q (q (q (w 0x1b940dc41f7860e 0x6e601f83c30e5a 0x3ba00ac0151db1 0x8ac29081f783ee) (w 0xc1e3d8898e853f 0x10ba14fc75b053d 0x7cc013430d88ba 0xc14f899683e7)) (q (w 0xc563058944853f 0x2d7c62c85cd0595 0x32ec122827b113e 0x8ac0fb845d0912) (w 0x1a4c1b786dd01de 0x1554396803f0786 0x2cfa13dc003132e 0x15c413d893304b2))) (q (q (w 0x8ac0fb803f0006 0x393c4cb427b8dba 0x9ee115800304f6 0xb8a165c003132d) (w 0x114a171c003053e 0x1a4c391872d1586 0xce639184528643 0xc3ca86cf0641)) (q (w 0x393c0fb84890cc6 0x3bc2e68a930456 0xc8400a8eee8643 0xb2c34982e30a3e) (w 0x3bc14f800304f6 0xc5c77b83a2802b 0x141c39683f50dce 0x1a4c39180150a02))))))) (q (q (q (q (q (q (w 0xfc1e1822b1c9e 0x3bc171851f0006 0x2b472440038596 0xc3ca40158d36) (w 0xb2c17185cd1526 0x1224115866301de 0x189c53f400383ee 0x3be0e08242815b)) (q (w 0x37a0fbc41b1a81 0x8ae68c86e706d2 0x24e213dc41b13e9 0x9ac12989cf0382) (w 0x247c13d89da853f 0x139409f427b8e92 0xb8e67b80268597 0x1f3200dc01b177d))) (q (q (w 0x7c00d43219be2 0x7e14780d28037 0x1a4c1728c1f1f35 0x13e302804e81a7) (w 0x14d4363831700d5 0x3e6c1cd850111ea 0x1c945e086930ef2 0x1ae396803f0786)) (q (w 0x2fa41afc6df0fd5 0x39c472c43679bba 0x22dc4108bd3079e 0x54c22e88751176) (w 0x22ea1b7c03f0006 0x117443a836f0462 0x8c601f800302a6 0x112183c693060d)))) (q (q (q (w 0xed453f827b0462 0x90429a859711ea 0x14042978307002e 0x155403286dd16e6) (w 0xb94069832d00d2 0xb9c11287491782 0x1e24340867b0cee 0xf0c39685d31906)) (q (w 0x1c94001818d007e 0x2652022c2e3004e 0xb8c2e4802703b2 0x35745ed4045808a) (w 0xb8c2e48a2880cb 0x3cbc75e40d3808a 0x3adc1e783cb1e0a 0x20bc40d8863116a))) (q (q (w 0x2c62118c45d0e92 0x3cbc70b88b90202 0x21441c9880d068a 0x2fdc42284fd054a) (w 0x248c1188a731502 0x3aac0fb8bd50c7e 0xf0c004874908ba 0x54c51a80270e4a)) (q (w 0x14c003803f0006 0x277c50e89970b0e 0x11450780d3008a 0x1acc1b086ae808b) (w 0xb8c226800281a7 0x1a6c66683b68463 0x1ac1648b35060e 0x1ae5e085b109ca))))) (q (q (q (q (w 0x30e434981d90f16 0x1cb41188a1b1452 0xb8c392803f0786 0x30d20ecc027008a) (w 0x1140ec878f0e5a 0x1ac2e94045804e 0x63401f83c30e5a 0x198c17187250006)) (q (w 0x320c3c58693008a 0x1092035c997004e 0x370c3c186df1186 0x13f20ecc6050e92) (w 0x1b340ec86390c62 0x2a5c5f5864d0eba 0x21ec3eb8adb14e6 0x366c5f7888510fa))) (q (q (w 0x1d242b883c30012 0x6f405741d98c0a 0x2a5c2cd85890112 0x21ec211840f15b6) (w 0x366c5f784cd10fa 0x181412f811312e6 0x28ec49185710e92 0xfc1e18009146a)) (q (w 0x13b461d8225141e 0x9c39282e3008a 0x340c58d41bd8006 0x8c613b8ab5095a) (w 0x9ee51d82a11289 0x1c4c38d89f10462 0x2ce452a87791c7e 0x174c11281bd0872)))) (q (q (q (w 0x198c1718003031a 0x30ec27682ab008a 0x1ac01f80270e4a 0x1bbc30d842880d7) (w 0x20dc58e837106e6 0x40c6258067110a 0x4dc13583c30012 0x53c16a410388ba)) (q (w 0x2cbc40083e71096 0x15bc1b8837309fa 0x20d44428b1d0926 0x4dc08187d50fae) (w 0xf0c0048a69152e 0x40e135845d1ae6 0x2fac2b78d710cdd 0x15c408187cd10f6))) (q (q (w 0x244cd89911ae6 0xc22e826b0786 0x1d6c4c58045007e 0x262a081c06b03ba) (w 0x7644c841bd80d6 0x6f4135899b1342 0xfc00180450206 0xf0c004804e8207)) (q (w 0x132417082ca809f 0x18b455641bd91d2 0x1740ce8dc50f9a 0xb8427282ff00de) (w 0x1eec71f85d280bb 0x896223879483b3 0x1e542728f070ef1 0x37bc35982ff1cba)))))) (q (q (q (q (q (w 0x385c16d835d0dca 0x8941dd41d983b2 0x15740a0806c844b 0xdb417a8d191996) (w 0x111c1dc845d00ba 0x4043dd85d317fe 0x1c6c35386a5044a 0x63401f86dd03b2)) (q (w 0x1ac33182e30e4a 0x40c3968027186a 0x176001804504d6 0x4d409681bd0ba5) (w 0xb8c0138003031a 0x1c6c11280450cc6 0x198c392805d11d2 0x9c61a806b008a))) (q (q (w 0x1ac4ef81030e5a 0x1a4c0ec8e4e80bb 0xb8c3928003031a 0x30d403580450cc6) (w 0x174081872d004e 0x40e27a85a080bb 0x21f43eb8adb033a 0x1ac4e78c4b110a)) (q (w 0x244408980450c0e 0x44e4c8800300ba 0x19bc2fd863915a1 0x24416887b0ad6) (w 0x2c3c62641bd8786 0x6f62b8887b037a 0x7666268607141d 0x18bc203814f021d)))) (q (q (q (w 0xdc46d483c30012 0x1f5c58e85f106e6 0x764442887f106e 0x6f45348a971aee) (w 0x1744e7892308ba 0xfc001804500d6 0x1e54579806b13be 0x30d403580450cc6)) (q (w 0x116089872d004e 0x1e0202ec6df1ce9 0x22b445c875d0c42 0x186c3a483c30012) (w 0x1ae42a8a9716ca 0x43e36e861b007d 0xdcc1b886f1168d 0x15bc3388b1d026e))) (q (q (w 0x24135845d1afa 0x22d443e882f0786 0x6f600883a28227 0x27f20d1c1a31db1) (w 0xd1c50e41d98826 0x8960018045074a 0x320a00ac6930029 0xc0c685d30f12)) (q (w 0x1dbc6414225844a 0x1cf41b18f548543 0x315a152c6e71a32 0x3b642da86d10a06) (w 0x1c842808b79002a 0x1a5438e8693044a 0x1141d283a30022 0x2762165c03f0786))))) (q (q (q (q (w 0x91452481190712 0xbfc103824300de 0x100c22583690b6a 0x1cf43c58b770a06) (w 0xac43738d1916e6 0x14bc3b983390ef6 0xb2c00d86cf060e 0x1a541d180f701e2)) (q (w 0xe941e1872d0e2e 0x1c84001803f008a 0x3c67278693044a 0x2a5c3b4887513b1) (w 0xe343e787cd169e 0x24e449489d881ef 0x230403781fa8597 0x324c436819d0296))) (q (q (w 0x40409c82cb04d6 0xe940c680ff0486 0x25445098eba8273 0x2e9c3b48323080a) (w 0x20843d98b1d0926 0x117443a88bb106e 0x25cc48b41fb871a 0x276416585710382)) (q (w 0x3dc09c829f03f6 0x16d43bc88f50e8e 0xd141b485b10b6e 0x2dcc39e84ed1612) (w 0x132c04786e71a32 0xc1c72483390562 0x3c41fa801b0d9e 0xe94001803f0e5a)))) (q (q (q (w 0x148c72786dd008a 0x8942e486930e42 0x10742058e9681e3 0x5845b887b316d6) (w 0x245c4e78c4b110a 0x17d44f1887913b2 0x4e656d855081ef 0x6a089c9270226)) (q (w 0x44a0fdc61f0c4e 0x9ac53781d9029e 0x104c033411388ba 0x2ec31c8113123a) (w 0xd1407b826b08ba 0xfc2768b77063a 0x17d472786dd0556 0xc07881fb05da))) (q (q (w 0x23d2033c045074a 0x1b3c3b68ed9037a 0x1cf418885b11b2e 0xfc1e1872d0dce) (w 0x8943908045074a 0x393c07880670d26 0x250c077892080cf 0x16d479481d90ef2)) (q (w 0xda422e82fb0b6e 0x354c68c8b730e7a 0x2c2428189dd063a 0xfc39684ed16ee) (w 0xaac34987210006 0x8942e48067141a 0x68c00d4067808a 0x1b3c1e08d968177)))))))) (q (q (q (q (q (q (q (w 0xf0c39680670176 0x1c8402283a5007e 0xdea033c693044a 0x1a4c01f83c30e5a) (w 0x76449040bb862e 0x17cc4ee81fb08ba 0x1cf437385b51c9e 0xfc3968591152a)) (q (w 0x172439080450006 0x13b43aa83170d26 0xa72077c22500ce 0x392416084c30b26) (w 0x3bc00d86cf060e 0x1c8403380bb1612 0x1672033c2ab044a 0x277408c8c2d1c3e))) (q (q (w 0x9ac3d740bb941a 0x132c05d8039071a 0x164c3bc82c1131e 0x315c16985851612) (w 0x1ab40dc84ed007e 0xc0c685c917ca 0xe9411286930e5a 0x832077c067008a)) (q (w 0x25cc48b8c0f0386 0x3bc4ec82cb0ae2 0x1b441558363063a 0x1c8459a84ff002a) (w 0x263c26580bb16fa 0x2c242c987790582 0xfc62b82d30b0a 0x2f9435681b909da)))) (q (q (q (w 0x1cb4001818d0b92 0x1141d282250d26 0x13fc00a82a100ce 0x74a05dc0670e42) (w 0x66c08c82ed04ea 0x207c12287d5032e 0x5040c383cd047e 0xa7447a85c707ee)) (q (w 0x2c243aa80bb152a 0x6e42ac855d063a 0x1ab436882d306c6 0x13fc5f2801518ae) (w 0x1cb434982ab00ce 0xe341d2818d0786 0x1c84001803f008a 0x283c00ac2250b92))) (q (q (w 0x158c37187ea80cf 0x2ee6ee8be9100e 0x379c3ea8835019d 0x2ec6b088c917ce) (w 0x117413583c30012 0x2d8205dc571028a 0x15c405d8603099a 0x35cc2028411146a)) (q (w 0x9ac22e8c4914de 0x13b44ef8119071a 0xc022801500ce 0x1f540cc4067807e) (w 0x19c51440ef903e 0x5600a82250b92 0x2aca033c4051891 0x52c31e846f1506))))) (q (q (q (q (w 0x3aec1a28b0c81e3 0x1c845eb40f785a6 0x9740164015802a 0x44e1b48238805b) (w 0x286c4a186490445 0x1d245858c5a830f 0x29a40ab85ac8347 0xe343308a63101e)) (q (w 0x1f741f68b9882af 0x5140a78025001a 0x65c49e81e90296 0x20543ea87e5033a) (w 0x242e284210c1a 0x44401f838d0786 0x6e6001825f008a 0x13cc2668d611bc5))) (q (q (w 0x6740cb85a100e6 0x243ea8b6515c6 0x291c001803f0786 0x49c47141bd802a) (w 0xc03780751342 0x263c51d4127802a 0xac40938d010996 0x20546508b2513d2)) (q (w 0x6e450c8607037a 0x5401f838d04be 0x49e02280030222 0x1e3c33982991429) (w 0x24fc46985c912fe 0x6e64ec8a0d1416 0xc241f582d51819 0x1ff419781eb037e)))) (q (q (q (w 0x35843ce87b90fb6 0x1be42c482e9099e 0x6e4309818f0b42 0x5140a7824504ba) (w 0x6640ce81410296 0xf0c004872d03f2 0x203c53484210222 0x20545b287e50faa)) (q (w 0x5409382e70b8a 0xc01f8045071a 0xfac3ff8c0c8373 0x7a43ed81bf0612) (w 0x52c0a781911ac2 0x108408883c30012 0x20543f2880f14d2 0x1ffa0c8c38d0b8a))) (q (q (w 0xf34545804d069e 0x16242c5802b0322 0x24309818f0b42 0x203c53481110786) (w 0xe342e2881516ca 0x63e001803f008a 0x282c6d8802d13b1 0x6e40c78a0d1426)) (q (w 0x11400a812705ce 0x57a016c003007e 0x49e38287070b7a 0x33c40c7c0151475) (w 0x1b9c5b981128323 0x3e6c0e0817b09fe 0x5458484af1106 0x44e13b86930e46)))))) (q (q (q (q (q (w 0x16d45b982a30479 0x2f045f285b10b6e 0x1cb413b81130d26 0xc0c6803f0786) (w 0x1c8c00a8045074a 0x2864331803f0f36 0x6440228003002a 0x42a089c18f1c9e)) (q (w 0x3dc05d8e430c06 0x5140a784050c72 0x29bc6b982170fd6 0xe34396845d0efe) (w 0x9ac0228119007e 0x44c4f485710006 0x63c3498e4f0dba 0x54523892d1432))) (q (q (w 0x3de1d38d9a8177 0x177c085c4cd1acd 0x1e0409185a11676 0x2a5c5b28ae315aa) (w 0xac41d7880f102a 0x5b420f874918ea 0x1c8c3498e4f0dba 0xfc1c683c30012)) (q (w 0x3a544f186050232 0x3a544ef80450006 0x44e05d80450006 0x198c64180150f29) (w 0x44e0168113141e 0x265c5eb81271031 0x48e02283a50e5a 0x1d942d08d8d0215)))) (q (q (q (w 0xf0c00481190c0a 0x42e5398adb071a 0x24fc69e8277047d 0x18c40858127923a) (w 0x22ec3c08ad508a2 0x80c3a4881b1042 0x24fc69e82428217 0x1ae4403418f923a)) (q (w 0x18140b68893083e 0x8c6b0818f0232 0x171c2c285930ef2 0x504228846d08ce) (w 0xb4c08583cd181a 0x15642ae86e50d66 0x38fc0af853917ca 0xe940c683c30012))) (q (q (w 0x80c3a48663071a 0x2daa0afc6dd0556 0x6640c7c7cf169e 0x3aec3fc8001009a) (w 0x107c51a8119100e 0x11b4233812702da 0x5041e583cd08a2 0x15743728dc50216)) (q (w 0x80c1c685390ab2 0x782000c6dd0556 0x3464188804d9fae 0x1a9435380010dce) (w 0xc01f872d02be 0x48c05d8045074a 0xb6c1bb804c8003 0x2cec721404d8622))))) (q (q (q (q (w 0x6642d08d8d029e 0x2d9457188af0b12 0x20543d98acf0faa 0x4643028769101e) (w 0xe0c17c82b1141e 0x1de4037808501ca 0xe341d2818d09be 0x9044a240858e92)) (q (w 0xe0c25084ab017a 0x16d427280851bde 0x134101813f0b6e 0x14c41a04085874a) (w 0xc041a180350dae 0x386204fc2b9013e 0x7045ed817b0c5a 0x114404f886f005e))) (q (q (w 0x8c413b837d095a 0x1c4c155892304f6 0xe340b684030e36 0x5ec032402f8e92) (w 0x27c256877908a2 0x331413b823106fa 0xb84017891d127e 0xe3404282d30d52)) (q (w 0x13415582030e92 0x1c6438d8713074a 0x3314176402f8d1e 0x1bc01981990686) (w 0x19615582b90602 0x100c66282ed1cc5 0x87c7284085874a 0x140c55a8085095a)))) (q (q (q (w 0x207c5a787d500ca 0x5ec1e687791036 0xe9432d85c70282 0xb4c38c82ab071a) (w 0x8a42af406585c2 0x2c6c253808d1ca2 0x1942e383830942 0x2f9436b813f0cb6)) (q (w 0x23a438c802f09fe 0x198c0c6872d0002 0xe9402682ab0246 0xfc0228203128a) (w 0x600a80030176 0x30ec382815f11d1 0xc01f872d0002 0x265c09180bb008a))) (q (q (w 0x3654466890a8003 0x65c0ce814b00ea 0x1a6a017c489048a 0x1c8c02283a506b2) (w 0x73c45740658d26 0x1b2463a875d0562 0xfc1c680650e92 0x46472786930e46)) (q (w 0x19630280450006 0x34643ea802f0959 0xebc27f881516e6 0x12bc15884031f36) (w 0x1943a48c7502da 0xfc1c681190c0a 0xc02280bb002a 0x472786930e46))))))) (q (q (q (q (q (q (w 0x8ac2da8e1880cb 0x5ec0e085230e7a 0x24fc27f852f04ee 0x12bc10187791f36) (w 0x24744c88b0917ae 0xc01f872d00ca 0x2ec3318015008a 0x472786930e46)) (q (w 0x3212000c02d0226 0x36c451440658706 0x250c0e08c64810b 0x29a43ea85af005e) (w 0x16d41d7880f102a 0x1cf415882bb0b6e 0x22447cd84ff060e 0xaac5eb8921095e))) (q (q (w 0xe343968db11612 0x11408c8015007e 0x21434987230006 0x1e3c549402f932a) (w 0xbe042802f0b92 0x1e3c5294085941a 0x18b4111408d8b92 0x188c3398aef127e)) (q (w 0x234383896d142a 0xc01f829119ce 0x24743c785c9008a 0x54173802f010a) (w 0x105408c8600805f 0x277c507808588ba 0x541738003007e 0x2832046c02f008a)))) (q (q (q (w 0xc01f89dd010a 0xbc022801505ce 0xbc2e48cf0805f 0x60168001011a) (w 0x1e3c3968c6d143a 0x540428a26805b 0x282c0018045007e 0xb6000802d13b6)) (q (w 0x1c8c001818d190d 0x398a016c001005a 0x2872017c75f172e 0x2522000c001005a) (w 0x278c3c7811d0c16 0xfc0228403082a 0x25443ff402d8002 0x41441087d7079a))) (q (q (w 0xb46ce802f115e 0x1afc1858a2d1336 0x541c683c30012 0x4022803f02a6) (w 0xd3c75d408d8006 0x65c3e68a69079a 0xe34002810514da 0xc9c31a8ad6800b)) (q (w 0x15c40008003007e 0x2ee08c80fc813f 0x1cb44cb86931322 0x40a98045071a) (w 0x2ea05ec03f0006 0x200a05dc153071a 0x2a5c731810f083e 0x65c3e787cd169e))))) (q (q (q (q (w 0x12455087fd0fc2 0xb4c1a78c470d5e 0x243968e53079a 0x168c022838d0786) (w 0xfc001800102a6 0x2ad40c340e58d26 0xa3418084ad0576 0x248446b89dd0706)) (q (w 0x42d18003007e 0x3f602284150806 0x3f44ec878f18d9 0xaac022872d082a) (w 0xc1c36d869a81fb 0x38d45f9831f0562 0x1d4038810501fa 0x17140cd819700de))) (q (q (w 0x206c40f8b4f0faa 0x2439680bb01ca 0x54c00a838d0786 0x2f40018001007e) (w 0x1a4c3918045013e 0xb408a802e80df 0x1ae435f8a2d011a 0x2360018045007e)) (q (w 0x1144a98119141d 0xfc001800102a6 0x1e3c08e83148177 0x2ec201841513be) (w 0x2f4046806f1452 0x114155803f013e 0x55c509406f8002 0x4001872d005a)))) (q (q (q (w 0x2ed2016c045007e 0x18541b585030aba 0xe0c06982a508a2 0x252446e868b18da) (w 0x9a4727892713c6 0x28b412f826b04a6 0x28d44cd8693005a 0x54001803f0e5a)) (q (w 0x91415580010b46 0x2cbc5e984da805b 0x119c45b88a70bf2 0x229443d86670432) (w 0x18d4345846d186e 0xf0c0048749064e 0xb472786dd0ae2 0x1bc000803f008a))) (q (q (w 0x114434c408d8006 0x2364026868b198a 0x265c49189df128a 0x9ac1298269011a) (w 0xfc02283a504be 0xc000806f0556 0x1e3c662811c811b 0x13602283a5009a)) (q (w 0x31740d186eb1789 0x1d240a98415176e 0x248c41f8a0e813f 0x251404f89df009a) (w 0xfc022838d0c16 0x28a415580010006 0x3bfa026c08d132e 0x1bfc20f840d08da)))))) (q (q (q (q (q (w 0x161c58c81571f56 0x1d240a9838d0232 0x11401f872d13b2 0x23634980030002) (w 0x31b45eb878f0ba5 0x42d1818d0e5a 0x23205dc7230006 0xb402680bb013e)) (q (w 0x40378045007e 0x3cc00040038006 0x1d7a000c0150006 0x1a001c41f1e62) (w 0x266200ac0531836 0x188c00f402d8002 0x9d40b78e46803f 0x11621c8026807f))) (q (q (w 0x1363d287fb16d5 0x312a037c6f91bfd 0x46424f408d95c6 0x2ee0988026813f) (w 0x90205ec41510b1 0x9a069c24303de 0xe6c01340e58a3e 0x3f63818d5081e7)) (q (w 0x9a085c2b7004d 0xef4013410f8772 0x4761dd80268227 0x9a091c42b004d) (w 0xefc0134127886e 0x4ee1d2813a8263 0x9a09ac135004d 0x4ac013412d825a)))) (q (q (q (w 0x4ce09980268257 0x9a09fc72b004d 0xe5c0134157857a 0x5b61cc802682bf) (w 0x9a0bdc2bf004d 0x111c01341878592 0x68e5c680268323 0x9a0dccb43004d)) (q (w 0xe9434a41bd8886 0x74e6ac8026839f 0x9a0ecc445004d 0x335401341e18866) (w 0x7be694802683d7 0x9a0fccbfd004d 0x345c013420d9a26 0x87e6b580268433))) (q (q (w 0x9a0c5c18b004d 0x2d2c01342259b5a 0x8ae1a580268453 0x9a118c6c3004d) (w 0x33d401342399bd6 0x90e64a8026847f 0x9a13dcd99004d 0x2c0c01342999cae)) (q (w 0xa7e48c8026853b 0x9a150c965004d 0x257401342a38b02 0xade5658026854b) (w 0x9a15cc3a513f1 0x78c01342bd9d3a 0xafe76a802683c7 0x9a164cf4d004d))))) (q (q (q (q (w 0x3c7401342cb9ab6 0xb8e64c802685ab 0x9a172cb21004d 0x3b9c01342e99ef6) (w 0xbd64f9802685db 0x9a17dcaff004d 0x159401343079e7e 0xc2e1d283e28613)) (q (w 0x9a18ac65d004d 0xa140134317993a 0xb161628026850b 0x9a191cbc9004d) (w 0x7401343278f76 0xcb659b8026803b 0x9a197cc07004d 0x313c0134339912a))) (q (q (w 0xd1e29d80268683 0x9a1a5c3e9004d 0xc94013434f9382 0xb0e1618026864b) (w 0x9a1acc513004d 0xc6c013422f845e 0x167437e8768804f 0x284218dc02b0052)) (q (w 0xd8e50b83618002 0x28921b5cb951415 0x1514157436f8ec6 0xabe3a4878114ae) (w 0xf320cac6930329 0x450f40ef81de 0x3ee07d854086f7 0x25021c2c053127d)))) (q (q (q (w 0x1a7a1c4c93f00a6 0x102406b42198432 0x324054849681af 0x32629288a08153) (w 0x2965a78a730149 0x267a003c053000d 0x6562d18a3f032a 0x1a1c9c5871849)) (q (w 0x65451c43979a9a 0x7ac184419593a2 0x2604164815f0186 0x9346dd41eb8e6e) (w 0x15ec04e83c48593 0x2fc27488a1010e 0x172c4bf81b107fe 0xc442c98981052e))) (q (q (w 0x28141cf8edf0626 0x24aa04ec1770e6e 0x6b40808dbd0f8a 0x18f439b83df08a2) (w 0xe7c108809d145e 0x1f12184c177140a 0x1e7a1ccc63d023e 0x32618880bf0192)) (q (w 0x171c2a6855b0f3d 0x26410780c909c2 0x1cdc0d380870392 0x326502859302ee) (w 0x10f40648dbd0351 0xf7c22883991256 0xc24108809d145e 0x3b7c1888b5905d6))))))))) (q (q (q (q (q (q (q (q (w 0x5dc39b8a05073e 0x36f452f895e8193 0x21c43d81a9152e 0x3246b68381039a) (w 0xf7c2288edf0626 0x274517863d0e6e 0x5dc502839f0422 0x32425c8a3e8193)) (q (w 0x3260bb8a05073e 0x9141448e331255 0x274517863d0192 0x28141cf83df08a2) (w 0x2760bb82110e6e 0xb74475839d0fdd 0x27400b899f0186 0x10f4076820e802f))) (q (q (w 0x376c525409d8626 0xf6c5d784030882 0x95c04e8479121e 0x391c0d488e10066) (w 0x444c082111b7a 0x246c51f4033801e 0x292a061c981013b 0x3ae2064c43f1552)) (q (w 0x11a423884cd152e 0x360430b887b0b12 0x18f42b8866f1bf6 0x93430380c3063e) (w 0x28bc019892b023e 0x1cdc5018ced0b96 0x2aa019c01702ee 0x3f43ba86a10946)))) (q (q (q (w 0x28e44f582c70da2 0x21f456d85a10996 0x18f455486691496 0x24ac303811f048a) (w 0xa4c47085730512 0x24ac0648297145e 0x27414b8a2f0512 0x26040bb80170066)) (q (w 0x170c33b85c6802f 0x2d3c56d8b1e8067 0x274400b8a24813b 0x2f200bca43032a) (w 0x2892055c6050536 0x1d245f740c386f6 0x2b246c240c9882a 0x98c06840ed8cce))) (q (q (w 0x6561068b3481fb 0x1faa0e4c7971aa9 0x46443641cd8ae2 0xa6e2308ee2841b) (w 0xb1e4cc8001133d 0x13f202ac11900a9 0x1a175c6430c96 0x1242a841f783ee)) (q (w 0x164c0be85c68093 0x364003417d8e6e 0x35e06b82ea81b3 0xbae5bf83f3120d) (w 0xbac00987ed0599 0x2384312848085d7 0x914123824f1256 0xfcc50f4247902e))))) (q (q (q (q (w 0xb1a127c0530002 0x194c123894d14e2 0xd8c12782cd1302 0xfd2123c2eb0f1a) (w 0x2532127cb6f039e 0x33ac538892b1bee 0x1a4c12788a10d9e 0x241c4cf8a3f0e66)) (q (w 0x91c00983c3142e 0xfcc51c87270556 0xe244df80dc848f 0xdec53880fb16fe) (w 0x91c00087ed1332 0x37612382cd0556 0xdaa07dc64f1141 0x91e06e85d1050a))) (q (q (w 0x3741238317142d 0xa160ab8060848f 0x374175c317133d 0xc241838a388613) (w 0x37606e83170876 0x14c06e837b0599 0x3e3c60640dd848e 0x91e2368a69152e)) (q (w 0x2402183ce61000d 0xb8c16343098002 0xc5e3a5871485c7 0xd062bb85030681) (w 0xdae0a2814f0f31 0x292c1c0c60506c5 0x24b21ccc0010713 0x314a1cdc3370a32)))) (q (q (q (w 0x22141d0c36b0f66 0xf0c004867101ee 0x29cc52e40f78232 0xa5c00543a395b6) (w 0x10540aa400b8b96 0x1a445f441558b0e 0x29cc76188b3062e 0xc5e2c384150e92)) (q (w 0x9bc2b680c709ed 0x16943f88be91c86 0x3c1458280190c7e 0x22d4249849118b6) (w 0x20bc40d883d10c6 0x1054090810d062e 0x5543a48bbb0b0e 0x10543008bd51cc2))) (q (q (w 0x8cc4a58b168033 0x1bc6fd40c784e6 0x55608c8dbe80df 0xb1a119c4130429) (w 0xa74517426f8602 0x28a40c380610952 0xb1a18bc1330366 0x4600883170a16)) (q (w 0x30c00885cd145d 0x4400582c68023 0x1de2005c0c30266 0x462e58297056e) (w 0xada18bc04500c1 0x173414e83590952 0x2c0088891145e 0x1c64463400b8186)))))) (q (q (q (q (q (w 0x1c1438d811c8023 0x30c0728a2e853b 0xe960bd82c6856f 0x5d40d8807b05d5) (w 0x2c15b82970b96 0x2ec18b400b8186 0x4ac0798112856f 0x4ae09382c28227)) (q (w 0xa7a0c3c1870695 0x2ec022828904f6 0x17d433187910736 0xb9605d82e48587) (w 0xbae06180e51471 0xc5e676807b0ef1 0x14fa1a5c5cd061d 0x253413e899d168a))) (q (q (w 0x1d244e882fd05a2 0x1e440f588eb1256 0xa8c0bd82b70696 0x198c3ad82eb027e) (w 0x5ee061800b0556 0xc6451c82f5147d 0x5ee061817b068e 0x181c495828905c9)) (q (w 0x7ae2fa8319142e 0xb0c1cd85cd045d 0x2c061817b03d6 0x5b45a6400b933e) (w 0xadc16584b70962 0x5d4502417b8512 0x39400541eb82d6 0x1e440fc400b8186)))) (q (q (q (w 0x39621d827d1302 0x24ac131860d160d 0x10ec52580450016 0x8bc07288e0845f) (w 0x198c4c08127156a 0x1c0c38b811c81cb 0x8142f482be845f 0x9342b88b88856f)) (q (w 0x270c48e846f02ba 0x2c2d18353070a 0xd1c0058007044a 0x253452c89d0857f) (w 0x272c66f89468587 0x3a92161c2c30002 0xb0c45c8ae3066e 0x28aa161c00b0c6a))) (q (q (w 0xbae51782e58002 0x28e215fc2bf0586 0x57c11481f3027e 0x19405142bf857e) (w 0x81401e8d570a66 0x1ddc13d8313053e 0xf6144806102f6 0x2c6c3bc8baf154d)) (q (w 0x184154828505f6 0x5b41ac8cb50512 0x355c15b406583e6 0xa7a051c28900c2) (w 0x3e6c28081db0492 0x5b403280a3030e 0x1e4465a81f306b2 0xafc01e8289053a))))) (q (q (q (q (w 0x8945ca89c280cb 0x14e005806500a6 0x168c032c36f142d 0x8dc76f40a38016) (w 0x28c0bdc15f18aa 0x184152810b050a 0x14c01e878f052e 0x28c0af82ca830f)) (q (w 0x1e3c14b867b0486 0xb2c6ab403d807a 0xdc3bc818b01ea 0xf40d18e39035a) (w 0x18400585a3030e 0x12b201ec053052e 0x4fc6bd82cf090e 0x62c3bc811d02d2))) (q (q (w 0x38e40d981ad006e 0xa5c030800b0b46 0x141c0ea40f580a6 0xc741c3840106b6) (w 0x12c42568baf0cfe 0x1de4095847917ea 0xa5c0b981a502d2 0x141c05f411d82be)) (q (w 0x3fc33f80df03ae 0x17c3bc8777010e 0xf8401b83130662 0x4740d48edf03de) (w 0x8a4383813f1aae 0x3d42e780a302be 0x184154822f054a 0xde01e8053052e)))) (q (q (q (w 0x28a01ec1f30145 0xf40b687770f1e 0xdc085828502f6 0x1841528053052e) (w 0x2c6c07981ca806f 0x2a9455a8ab90ef2 0xaa4117810b050a 0xde163803700c2)) (q (w 0xf64a1860b138d 0x1d24646839b182d 0xf601e800a80a7 0xaac51c8341147d) (w 0x74401b81270f1e 0x1d8c4c08d4280bf 0x285c0058123024e 0x74402f87ed006e))) (q (q (w 0x100c284800a80bf 0x283421d8347008a 0x12d458d8994810f 0x2cf44a18ac5156a) (w 0x6344e389210c26 0x49c02284030016 0x17c04382ab0246 0x28e01b843b068e)) (q (w 0x18d44bd8e611195 0x2c04380a30e92 0x17c21d83470806 0x323454d4087806e) (w 0x250a051c5a30c0a 0x28c4e38921036e 0x8e412680528147 0x1144051803d123a))))))) (q (q (q (q (q (q (w 0x304149823f03f2 0x2c2d182ab010e 0x10ec1a380450806 0x28ba029c05f006e) (w 0x17c01e408781ca 0x24fc3a482d0807b 0x28e19b891d1386 0x40518e611395)) (q (w 0x10ec1a380450f22 0xf401b805300be 0xb4043403d8016 0x21e01b805f007a) (w 0x12a4697832f01a9 0xf4552803700a6 0x1de40ab83008147 0x283a05fc167034a))) (q (q (w 0x15c43bc897b0546 0x28c05f81a90102 0x1d2431a8087154a 0x10ec1a384030016) (w 0xdc02984a9094e 0x17c172803d807a 0xf602f803d145e 0x1c04398834f1151)) (q (w 0x14fc163850d0bba 0xf40af80371e7a 0xf603d82c6806f 0x28fc51c8323133d) (w 0x1aa029c0370266 0x224c0ef863f019a 0x184c2c38da31d9e 0x22b442a8a9714ce)))) (q (q (q (w 0x1c3a4801516ca 0x634116832d1396 0x44928a110202 0x2c01b80bb00a6) (w 0x251c0af8bac80bf 0x184c73082c91396 0x40400a8adb10fa 0x168c0f883471422)) (q (w 0x2c01b80bb124a 0x14c000805f1456 0x43f68a2a8017 0x25e479d8998802b) (w 0xde00089cb0002 0xdc029c0011249 0x1e0c02b8212806f 0x21ec5338a970b52))) (q (q (w 0x2be408d85711826 0x3f340868121147a 0x63411687490c6a 0x2c30285870002) (w 0x353401b878f05ca 0x5600a8e610016 0x20244b38ced0ef1 0xde2e6800102ee)) (q (w 0x5c455b8967062d 0x15e2e6800104fa 0x1734000816b12cd 0xd2c02b894480bf) (w 0xb600a80c3005a 0x24944e58289006d 0x15c40168aa9183a 0x30c000800b0c0a))))) (q (q (q (q (w 0x22c519402d802a 0x30c01680011456 0xc645204015802a 0x5400080070186) (w 0xbf4163401586c6 0x183412f8bee805b 0x15e2f28a8a806f 0x241a03dc5871845)) (q (w 0x241a043c94d04a2 0x2b2045c92b04ba 0x219400340a38a02 0x1f6143807c815b) (w 0x1a05dc1791d99 0x350400340bf9776 0x3360af8bf48183 0x243a018c031000d))) (q (q (w 0xaac01040d5855a 0x39609f82188043 0x29202ec6e100b9 0x1d241a640a5882a) (w 0x3d614085aa81e7 0xc6a07fc26b0325 0x12fc057410b822e 0x45e1be82c6815f)) (q (w 0xb1a08dc37f058d 0xe0c163411d86ee 0x48e1bc82c68243 0xb1a041c083058d) (w 0x1fc16340818102 0x1e603c82c680ff 0xb1a095c157058d 0xb64163415785ae)))) (q (q (q (w 0x5a616d82c682cf 0xb1a0bcc2e1058d 0xaec163417b85be 0x62e16082c6830f) (w 0xb1a0c9c2f1058d 0xbe416341a385ba 0x6de17b82c6834b 0x120e5c2ff058d)) (q (w 0x1ae40444005828a 0x4fc1d2869e8113 0x50e0a188c883a3 0x75639a817b0d65) (w 0x33120ebc17b07b5 0x2e441ed84ad02ae 0x76e1e1818308f6 0x4540cc8029075d))) (q (q (w 0x77e0c381b6822b 0x7c60408b590ef1 0x7ce32f85830f49 0x7e622c89b71799) (w 0x1f740df84f31621 0x36074804b001a 0xc1433485690129 0x146c5ee800d1bba)) (q (w 0x20545b28e311862 0x1e6463d8a630f6e 0x1f3c0ce804b1a36 0x3a408c8b71013a) (w 0x7b455f8a62801b 0x674025800d1a36 0x3a408c809d0f9e 0xea437e8aec801b)))))) (q (q (q (q (q (w 0x96014802b004a 0x1f8c5758ad316d9 0x674012800d03d2 0x3608c809d0f9e) (w 0x963f18ad316d5 0x35944b9851b06cd 0x1e9435e846d0f4e 0x201c2368d7318f6)) (q (w 0x1e1a014c40b083a 0x208454b8c0d06a2 0x178404f885f10aa 0x79c0df84fb09f2) (w 0x1f6c08c80250052 0x102c20e880708da 0x2540628668804b 0x19c2014c7b91bba))) (q (q (w 0x21f40f380290a2a 0x166c42f8adb0fce 0x67401286f907da 0x963ed841d0232) (w 0x1f3c5a786a3075d 0x35841b587f7004a 0x4640a2814f071a 0x451e4025883a)) (q (w 0x9400640299486 0x2782006c14b04be 0x560008901002a 0x14f2012c65301f5) (w 0x18cc665866f0692 0x159c78d402b8436 0x1f343f4866f0056 0x65c3eb88850c66)))) (q (q (q (w 0x1a444c402b84a6 0x1a60ea84791582 0x37a04ac1231c05 0x319202dc0e300b6) (w 0x5cc3bc409f8caa 0x169a062ce650362 0xf6c1f084510e36 0x1cd40bd86c10282)) (q (w 0x69206fca9714ce 0x4a43bc40e98316 0x3884676880901f7 0x5ce0bb8289029f) (w 0x6c20dfc4111d69 0x27bc07d41e78106 0x3ee0bb81b1035a 0xeba0f4c8f70d09))) (q (q (w 0x29a082c1050722 0x1ccc06584e50022 0x4cc09580608023 0x32e0bd81f0814f) (w 0x4ce1378fc30059 0xf6c1f08b930395 0x8160ab831c83e3 0x6622e8019000d)) (q (w 0x7040e184270ef1 0xa82109c23d0482 0x10342464219874a 0x8960bd896e8437) (w 0xb2114c0791c09 0xccc0d241f183e2 0x117c750422f87ba 0xe3c24a8b010c1e))))) (q (q (q (q (w 0x46405e86470c82 0x10540a6881102aa 0x55623583b2829b 0x49c29f81570199) (w 0x26408d8342819b 0x61c34d4127830e 0x1de211bc7270da2 0x9ba11cc03d0102)) (q (w 0xce211fc3350676 0x13f20c2c1a3030a 0x4ac0984243854e 0xf2c19387790716) (w 0x4ae10f81410302 0x36e04b807f01b5 0xfe041803f0189 0x38404d80b10035))) (q (q (w 0x15e400d405b80b6 0x115202dc05b0af6 0x2302058c37300e6 0x2ef2062c28f04f2) (w 0x1b4409340e18512 0xf6419981b6824f 0x9760908f728493 0xa4425a811d0939)) (q (w 0xd0c293857c84f7 0xa0604c80e310a6 0x5ec0bb80cb03e1 0x17020f8c69301f2) (w 0x182142c5cb02ee 0x1a7c59a852d199a 0x1a4c1d2813f0d36 0x43e0b6810e8527)))) (q (q (q (w 0x9d404c811b01c5 0x1b2426583a281c7 0x14b418a8060853b 0x4fc34d869f166a) (w 0x3b9214fc693074a 0x13940bc80790302 0xa8656687788303 0x1de2151c16d1785)) (q (w 0x14a2152c07900fe 0x14e400d42a7851a 0x232479b81048553 0x4160858ddd0ff2) (w 0x2732156c12f0ef1 0xade35f86bb10ea 0x351a15dc18704dd 0x11ec74c84ad02ae))) (q (q (w 0x70c06342bf8556 0x48408e8b0d063a 0x110411b8ab9156a 0x12b2063c2ab0d26) (w 0x96c1d742c18512 0xe3c033425b875a 0x379c0a1802a80cf 0xdc412188070c76)) (q (w 0x9ac2b886030bee 0x1f4457181488057 0xaa0a1c831106a 0x19c0a18497037e) (w 0x812015c11904d6 0xf7c1ed831f073a 0x52631c835e8287 0x251c46d85cd007d)))))))) (q (q (q (q (q (q (w 0xaa201fc0011202 0xc7c3bd8b2f0daa 0xe740ab831d181e 0x11841ef83db0e2e) (w 0x6fe155845108ae 0x1fac5af85670485 0x58e033821502c6 0x6fe0c18c01037d)) (q (w 0x35845a78adb0215 0x122c07f81f9105e 0x21145f48243165e 0x19c30185f70d62) (w 0x9ac10b84110232 0x18e40b140ff871a 0x46430185f701fe 0x15207fc45d04d6))) (q (q (w 0x117402884931626 0x42e38b819e80ab 0x20c40b287d115e1 0x312424984950722) (w 0x15602a8b9e82cb 0x22840c18867187d 0x253402a8c0113a2 0x734358863d146e)) (q (w 0x280c52185a30292 0x198c24487970ae2 0x219c61f88a080ab 0x27444a681831802) (w 0x2dcc02a845d08c6 0x1acc35784e10dba 0x17d43cb8d5502d2 0x28e434986630912)))) (q (q (q (w 0x1561558a3f0e66 0x14a20a4c2ab0391 0xda447089070106 0x9b413584e106ba) (w 0x15435986af048a 0x1ccc0a4834502d2 0x17d451c8a3f0d26 0x240202ac6630912)) (q (w 0x28f451980ff0696 0x272c00480ff8002 0x4140ce41498002 0x20c45a78adb0fa2) (w 0x1f1c0678165105e 0x17dc1b3802b02c6 0x4642b889cd0c06 0x118c0df89468057))) (q (q (w 0x17d44fd89010056 0xf0c4e686030bee 0x40a485610b46 0xae02a87210e5e) (w 0x407f803f1395 0x9b41358259045a 0xd8c02a802b048a 0x23241218dce8057)) (q (w 0xfe5f48391071e 0xac4958607142d 0x4303892480ab 0xae02a802b06c6) (w 0xe2202ac605142d 0x452040ff8056 0xac07f81058702 0x11440a18ebe8057))))) (q (q (q (q (w 0xe741ef40ff8556 0x50e155847f063a 0x3a3a0a4cc291455 0x40a44163998e) (w 0x49e22481268293 0xa943bc80410501 0x1efc10582290382 0x46c224831104ea)) (q (w 0x5220b2c2ab0132 0xac17241498056 0x1b3454b8088833f 0x2a1c74f4089905a) (w 0x40c185c10b7e 0x272a0dfc5c90caa 0x9e40df8901010a 0x19c04441bf8002))) (q (q (w 0x944231804316a2 0x27ec48089470232 0x10540008749037e 0x6cc0ba82ac8113) (w 0xa2c02f82390362 0x183c0cf85c90112 0xd8c0a482e70bfa 0x312202fc02b0bea)) (q (w 0x118c0c4864b007e 0xb9460282e6807f 0x22430989248113 0x17c000802b06c6) (w 0x2742044ca1700bf 0x20d44dd80a90306 0x2a63e987d50f7a 0x2c3439e85bb07c9)))) (q (q (q (w 0x5ec36786930216 0x9410a84031472 0x28bc2fa862d0ca6 0x1cdc23181190056) (w 0x42e02f881713a2 0x24c0c58d11036d 0x1a4c07c8b0d0ef2 0x24e0bd87370e4e)) (q (w 0x9fc3bc41499472 0x1de206dc0db1b4a 0xa3c429805b012e 0x17c51f405b854a) (w 0x9e432a80da82eb 0xa94071831c81b7 0x26c10581c10386 0x2cc05a8c0f0036))) (q (q (w 0x9e40c08ef301b6 0x2a206dc2ab1802 0x99c1ba820d0aea 0x9e406d88e11ebe) (w 0x1c1c01940a98caa 0x332c36c81411ba6 0x24c1b681230236 0x2284270817d00b6)) (q (w 0xa3c77986890e66 0x3c09d40338556 0x13fc15280a306b6 0x3bcc0198b590136) (w 0xa3c0bd8087120e 0x1d4c5c181488067 0x253440b89d10216 0x241c0ba80a9010e)))))) (q (w 0x2242fa802b145e 0x58c106405b80be 0x16c01988e106ea 0x118c40b810b13a2) (w 0x5d4054894d010e 0x4640158a2f0bea 0xce02f89070112 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040039),(1,114859316620756203868667949),(2,262460819782265593481352388627),(3,8322211925),(4,1491011),(5,12953264180),(6,1182071540368354799847419423767130289849163780),(8,38386002172895746663391643459847782535),(9,1139534415212847257),(10,16710631448),(11,74960521948416936574885919),(12,262469585601321002307013746712),(13,14631420108),(14,127008962437172),(15,9445746394416463192209),(16,8523395679932774555780),(18,1117016417613045964),(19,1139547611432755252),(20,107),(21,968327252440260661),(22,11141415048),(23,37783433354932895636430868),(24,436896998315434009),(25,76472490897725701029896245),(27,37783433305404295186980889),(29,62870636594532526574338181),(30,10268778631),(31,144294678931057046422012040531719410098196),(33,4612172442924828844057),(34,106115556941876),(35,139103321989303),(36,102763675765575525170003988),(38,6247192627680698409416501034532868),(39,37782843009596685596155929),(40,436884902009806879),(41,16711385116),(42,136347831246941),(43,4501428926438655303702),(44,1031439227391869092),(46,4612185977915450081338),(47,1121514510956896309),(48,103365100077108),(50,136353804632222),(51,2398355985198288732180),(52,571996610354788224737847115938),(53,103065538303612107117674551),(55,33249039131141550169653268),(59,7121303503895436451997),(60,9731907719),(61,4612077878328575631380),(62,7969700589106730508421),(63,9731907717),(64,10268778629),(65,10268844169),(66,4612068860133533720601),(67,1116979579207557153),(68,968325052813025333),(69,1116978479695929377),(70,235851754471456),(71,1031444175261311109),(72,386578382959305066761281567924922548912145),(73,9335092958719466987666),(74,7674633752569565028492),(78,15384998935372755279892),(79,4564074533375535764944663163912342),(82,15385147566805177770004),(83,103364361756724),(84,2821381866108131863568894400186741630202978329),(85,309514329445693545866456375320),(86,436896998315573313),(87,945818230016643573154752946220),(88,2150098845719631814319132662489097),(93,7748456757111532191891),(94,4612100396326712680468),(95,549486988999696413),(96,391859900852183065),(97,1753174),(98,1013398437380734992),(99,5132058766047116585166648552661142),(100,37782510945682611908288544),(101,8523364136589280223366),(102,9076667382909312974900),(103,6490633545776819385620021253677088),(104,37782510914157413711216669),(105,67102393467518591308046478),(106,9076667379610174193814),(107,2535563672459579721831645404577823),(108,3579060210200840953884),(110,139103321989175),(111,1860113651978715223),(112,7969862720892540354693),(113,7674624744820420255880),(114,1031432077814431796),(115,25691666153878105062809606),(116,125905893900421),(117,12544200348019135275027),(118,33249039131141549834297375),(119,16624574865259053319356424),(120,436893148011290649),(121,14094753692918695297071),(122,4462608014786254088084278891085960),(123,20771155055677524580056668563895951364),(124,1040455773166428295),(125,65289927183388373817696388),(126,37782510914157413711192081),(127,122110584403403014039674943),(129,1531274456545263625),(130,138555176001629),(131,16913186940),(132,8302003220349753483417),(135,1098981675722113076),(137,1098968479300739124),(138,93097618525725993520513029),(139,12953460909),(142,12953460911),(144,12953460881),(146,9224385467181551575197),(147,1139536611417235601),(149,51512534276979823355613136091435425844),(150,86321663205428),(152,9002857882567748780084),(153,1035927980860309638),(154,86321663090740),(155,210013231112254),(156,126034427818946618084982790),(158,14131093216321379672084),(159,16443547700),(161,9076622338665963839638),(163,549700692145365843257385468049),(166,20771337584984556535772883272572592153),(167,65289927183388373817696406),(170,18135842811234582790307848),(171,12282355879),(173,1153060608063275196),(175,12282388532),(176,13023815693936053395461),(178,76472823222857353628197009),(179,11745419399),(180,15503581351),(182,12550823988),(185,7969961819877565243545),(188,15503515783),(189,15503646887),(191,37782510923167361879416857),(192,1040449722094067847),(194,118209782014004),(195,15369347237),(197,15369281669),(199,88261952284873562974789636),(200,139100905775156),(201,11208532105),(202,9003042535650029117492),(209,12282290311),(210,11812520100),(219,96768164659336),(220,9445872513898733871156),(222,851275997957562420),(227,36875853429412795251048468),(229,11812520072),(231,100067571884085),(232,125909249589300),(233,140754199961652),(234,127008761233591),(235,127006345191574),(236,1153060604707446836),(237,64986884071754269598146717),(239,1031421083302281352),(240,1139514621251829812),(241,1031424930250530868),(243,972865490711134353),(244,40878446666621514653350485470360420512),(245,1117010915356762244),(247,1107986125392363572),(248,9076838541687533265049),(249,1002834193910409017964586123268),(251,391859901187727385),(253,139103053660317),(255,1035932929870848134),(256,29319845709404375378812948),(257,4612122897831369629721),(265,4503165401215386987793049950797956),(268,125906363514932),(269,1387177408666705940),(270,122105418914195276265070624),(271,968361341596360756),(272,29319845686869884097691656),(273,4612109387032487518233),(274,127008962560183),(275,1121531562246217780),(277,77380587498732847335899188),(278,548888),(279,74355911599816155940028578),(280,1139542110049198132),(281,28412155116925683950133268),(282,118209782145156),(283,139103590695085),(284,10268852361),(287,15906218120),(289,262470492037476332793661702193),(291,1860053720004730927),(292,57733181580107307937882248),(295,5132058769976014962597928430387253),(301,51177793118972747380072065183894437908),(302,869299194304897169),(311,11812503688),(317,9445746381771072880797),(321,5192910944804581875748040850210961),(322,8302034750496356745369),(329,138553969123380),(332,1031422181739896884),(333,210013029670959),(334,15385652018895737552981),(335,127008962519092),(336,5030646715912979893411508319830148),(337,74357940935341591244529716),(338,9799082121),(339,554659404400796448865003880584),(341,163),(343,63473172362402495258932434535149191198),(346,160531650748420),(347,210013902258241),(348,85771907293237),(349,125905893957768),(350,135802303840308),(351,626462646762474173368555004057),(352,7121298999746992775321),(354,8449626697142906290228),(358,16980574422),(362,5608481308422950846488),(369,125906699345972),(370,16711942240),(372,6420205617060791918644),(373,1835104),(374,135805055303732),(375,104465886683271),(377,4612077876679644028959),(385,14906410421716555046944),(387,53332153114679),(388,16711352344),(389,1139537709519003701),(390,436899745752342545),(391,136904567357655),(398,102266259734690),(400,1265563176700141590),(402,138546787024920),(409,105016045478050),(411,85770296369245),(414,8191345248066774179987),(421,136904567349401),(426,130881309792778158476623897),(427,262462633466165444101101944862),(432,2039892),(433,84),(434,1261038133911388167),(445,16711860310),(452,138555108892765),(457,4612077878328240283677),(458,10810269462086988431426),(459,47834460495901),(460,138553968042077),(464,1072081766130024073780506320900),(466,15369281588),(493,104465886920854),(498,8523427186985741443222),(503,1878034033922203674),(510,544755279439118145865691381904),(534,9445602249538486378641),(535,436899745752399889),(541,139101174472756),(572,869299743725289634),(575,860288145685758111),(589,76473708738658527365038268),(591,56497869158019043824780075127055523860),(594,69823657410009289765150852),(601,3210116308882340356121),(605,6247192628587761709022691471802374),(608,512564606734553706001419346056),(611,46525130010744942251767831228198420505),(618,13691822212),(631,63473111515171870472424841486235263020),(632,309514329667054472000648224793),(638,15053020595190753755202),(654,15053034108739421585474),(660,67707446749699107198189704),(673,27716673615),(676,140754468937943),(695,1585320400853245984),(711,1540282755445891091),(719,126457864577158),(727,1396146124611641369),(735,999917878962077846),(773,5838921759),(822,240188780772685948737334542358),(826,549710363957796167558068674705),(830,1013428126947205273),(833,74960115813791545119973398),(840,3252323),(846,129757741613220),(856,123314344747336099095494722),(877,138554371571884),(883,16040706222),(926,1108012517094441158),(956,9798992004),(974,1769950938648330244),(976,51177427936563469212387987540404125700),(978,1823994134176776196),(981,15385147558008749203476),(985,3547445),(997,1720513061868322878),(1000,3449113),(1002,3514649),(1003,3547417),(1004,3219739),(1011,3547421),(1013,4058720597062372016160),(1017,3318049),(1018,3350817),(1020,3252517),(1026,119688268305299409180672066),(1027,1783483730447679532),(1029,1819512527466643500),(1030,1842030525603495980),(1033,8117414155484079988869),(1038,37782326446705681499455508),(1040,3547447),(1041,2515281263158786803703400460992540),(1051,3547457),(1052,29319845686869884097708052),(1058,14942340130748496445506),(1059,124826092304153396034289690),(1063,188022595969046),(1070,4612100396326712680473),(1076,209463475421276),(1088,62569032400989367489888392),(1097,37783433354950489835978772),(1100,1040435979809554582),(1104,136354073264332),(1107,1711436586065240109),(1124,1787965337627672585),(1127,864796143695151248),(1172,3579051186508106293273),(1191,63473172372309037777039007370652794924),(1193,18135916674775919785852948),(1196,1117016417612955807),(1200,7969961822626344386713),(1208,11363757328497979400217),(1215,9076811514592278274198),(1222,2398346975800010866708),(1255,864776896871931929),(1259,896314743211597958),(1266,28412966877232324765974536),(1269,2072821),(1279,93091900179186579986096153),(1284,8301958157964865118341),(1314,8117414157133615939717),(1323,210015110283326),(1324,1720443783440949279),(1327,210013029818430),(1329,11363577188362450542617),(1331,3383639),(1332,3383607),(1333,136904567357623),(1334,18740379584583234373206036),(1337,3416445),(1346,2535576055185145854442073225543724),(1347,68010194893611054185111712),(1352,1531274456680013844),(1355,3383679),(1358,292766962805800977),(1370,869299742987010207),(1372,58337607564905675761115289),(1373,1153060607593439420),(1374,1035913686403522593),(1379,122113314174702019078783005),(1388,436900845263773713),(1389,3416405),(1390,29319919527918515348176916),(1393,3514721),(1397,3449173),(1406,210015110414398),(1410,1720442134173589559),(1414,1108012517094178982),(1420,15827698275141298602004),(1425,4612122915425703395350),(1426,11363577185613537116185),(1431,262470492037476332793191841836),(1433,71334740861516989099909253),(1434,1099004218327728277),(1439,4058720589364112654367),(1440,10330559516384881221654),(1444,14698553488),(1447,3416373),(1448,1441187618913247257),(1449,2793781),(1452,118209782268051),(1454,3137857),(1455,4058707070319363227680),(1456,29319845709414273399390228),(1458,3514709),(1459,210013029818447),(1461,93098061391701701283749892),(1463,1139534415481462938),(1464,13023838211936069525533),(1466,116010759012502),(1470,1613965),(1485,1391681012522254396),(1487,2398346975800010735636),(1488,1711436584387518493),(1490,208915598639164),(1491,1396151622304153638),(1493,210015110283311),(1496,68725181423645),(1499,2398346975800010866710),(1507,7600977380114030616710),(1509,4612077867333123825689),(1517,4501428926438655279142),(1523,10330415389651463372805),(1525,123622995615119366364069913),(1527,37783433305410893599178784),(1529,1387141674270367780),(1533,27808430157955459302195208),(1536,1139531116677685405),(1543,1139514621251829917),(1550,4612122918174146879519),(1552,66497856833787026402918545),(1567,9445872513899338244253),(1573,193520556802080),(1574,1585320401322909721),(1581,1396151622304178198),(1584,9445602257235269116061),(1589,9298280543612281815094),(1590,140754200477925),(1594,4949474988139360190908788021829652),(1609,10330613566177009647636),(1622,15384967400829044949012),(1634,869298643609600157),(1638,138554371571901),(1644,1540281106178498585),(1648,77378373722804218773110941),(1654,972865490711134341),(1655,136905708314840),(1664,3579051193653321211912),(1676,16040706225),(1692,4612077876679308206102),(1699,1139516821281816738),(1701,16644890851),(1712,14647012062339038109700),(1715,262470492037476332793527459884),(1726,1585320401255964704),(1727,10330559504839942021139),(1731,614092616393416745269033427094),(1736,140754200461366),(1741,12987070831176964505632),(1746,1117010915759415428),(1752,136904298913985),(1758,1116979029519540358),(1768,1139547059999326365),(1772,14942340134597927993410),(1778,9076798001593969721415),(1801,1153058410180829337),(1804,549707643026093256057979797638),(1825,32039855016569794759639046),(1839,1108016365720846471),(1841,1387141674270367764),(1847,9076901588234025877654),(1857,1878219305859563570),(1859,7969961814378463568008),(1866,4612122914324849532953),(1869,193520556302353),(1874,193520556802135),(1875,1396214294936739878),(1878,8523409190178344132761),(1896,11400479697451006214164),(1913,1117016417277452433),(1931,6420241645857945133211),(1940,3136239256746529644569),(1943,210014908694575),(1952,1116978479696093205),(1968,1116980129031184516),(1973,3579060210200840953881),(1994,292768062317445137),(1997,9298258017367942070404),(2006,8782446786113691199013428620574726),(2023,1301598570319036460),(2029,6862963503626974273679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2637238 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c0c3898b35040d 0x4940e28099030e 0x274477986750b22 0x2a7451c808511c2) (w 0x17d432a82790d12 0x22408c802b145e 0x1e4c5258415120e 0xaac244805f0066)) (q (w 0x17454b8afc80b7 0x10c5a88067105a 0x16c4a6808708c6 0xcc52584150bfa) (w 0x241c04481191406 0x2c40ce403380be 0x1f3c2498499032e 0x2a1c0844043905e))) (q (q (w 0xaac14585cb0cfa 0xa2c2e581e680b7 0x16c0128a0903d6 0xcc0158a2f0bea) (w 0x2964411406780be 0x1b7c54b8b050e9e 0x274424b8b5f105a 0x238412a837501f6)) (q (w 0x143c504846300ce 0x280c521862d004a 0x253414585cb03ba 0xac517803300b6) (w 0x28fa012c05f0bea 0x1fe415a40678042 0x2d3c1f78bf3100e 0x2edc1a2881b06e6)))) (q (q (q (w 0x5042018c0f18b6 0x19c011807d1026 0x2dbc74381b513a2 0x1a145218ef30106) (w 0xa2c34384890f26 0x53a033c2ab0b96 0x28242bf407d82ee 0x16fc5438a3f0042)) (q (w 0x20b45348c5b0282 0x238412a8375092e 0x16c4a6846300ce 0x27442fa80250d0a) (w 0x28bc2e5828b00fa 0x9602f80330056 0xce4958613142d 0x1a4c1cf83e51619))) (q (q (w 0x28e451f817b0126 0x2e7c4e881830e6e 0x253202dc92b0826 0x184c525805b007e) (w 0x290c50b85ff0c22 0x44404584131406 0x17c012892b120e 0x5040bb8682807f)) (q (w 0x19e14a81e680b7 0x118c125862d0465 0x285a042c655129a 0x5ec1424089823e) (w 0x104c5cf89d1147e 0x6b415c859e8137 0x2384779897f0e66 0x26c12282610d0a))))) (q (q (q (q (w 0x21450b805b0b7e 0x9449585f50112 0x17c517803f0b96 0x44f040258056) (w 0xac3c585488057 0x96a02fc025007f 0x1fac442846d0f66 0x7fa044c38d0cde)) (q (w 0x9740d2826f00f2 0x298c59284030562 0x107c59740798242 0xb9204dce630436) (w 0x253202fc05f020a 0x5ec5ac40a381e2 0x274451f80b18126 0x8c0c78bea81b7))) (q (q (w 0x376425286b10ff6 0xaac301862d0c72 0x22141aa86b081e3 0x3c4044866f0dbe) (w 0x280c5218025147e 0x253430381190eb6 0x12b2044c5711252 0x23840938121156a)) (q (w 0x11042eb808904d2 0x253401289e704ee 0x181c49589071252 0xaac02f8a2f142e) (w 0x17c51c805f01b6 0x17e02f8a2f0712 0x254c536841f1acd 0x36e6b0819a8113)))) (q (q (q (w 0x3082078c27703b5 0x274207dc43d051a 0x292a023c0dd008e 0x944f380470066) (w 0x1fe45b5403380be 0x9c403a80ee81bb 0x35843fa82d30112 0x138440284fd0d66)) (q (w 0x183c2fe81190a72 0x3e6a044c733071a 0x1ccc27f84e11cde 0x3ec70c40ef8d26) (w 0x1de40e0809f813e 0x3be077873d09ca 0x2d3c45d8f2f0135 0x11bc325881b1042))) (q (q (w 0x26e3a482230b5e 0x2d242bf808f00b1 0x71407a820a80b3 0x164779809700fe) (w 0x166155818b0522 0xc74201811d0959 0x1b24369802f156a 0x7145e3808f1666)) (q (w 0x27c155800f0386 0x1cf402c86850b6e 0x280c52186630112 0x4640ee8a4b0e92) (w 0x28fc3498733142e 0x279c0238291129a 0x8c00785f5004a 0x45c44c400f8556)))))) (q (q (q (q (q (w 0x8e078847b0306 0x27440078da501dd 0x28fc39986930046 0xa4402385f5129a) (w 0x241c019802513ce 0x3a2007c2ab00be 0x1abc27087791a32 0x5ec0ea80f916b2)) (q (w 0x8e51f87370d26 0xce04d802f93a2 0x4645018a43001e 0x241c50b860f0bfa) (w 0x944f380471496 0x2532007ca3900be 0x17f430786550066 0x11c5258a170232))) (q (q (w 0x944f38a431406 0x17c483800f1472 0xce3708a84801f 0xaac670811708f1) (w 0x17c6d8800e80b3 0x3e00780250056 0xae3998171018d 0x72c0d481791b79)) (q (w 0x204c041812103d6 0x73c104405f8512 0x1d1c2d88dbd0e3e 0x1b743c186ad1cbe) (w 0x95c43d8b3f152e 0x11bc02f88e11d36 0x2744015894d0c7a 0x110439981f10d26)))) (q (q (q (w 0x24ac39385710512 0x279c0078a170c0e 0x292c51f85f5004a 0xf42044ca39145e) (w 0x36f416981ad0282 0x208436e8e5f0d5e 0x3a6c12b8885167e 0x17c4a688e108de)) (q (w 0x28fc39986930056 0x5cc4e8838d0882 0x24ac14480890ae2 0x279c5258a170c0e) (w 0x28bc2fa800f004a 0xf40bc801080bf 0x460978dbd03d6 0x8e202fc05f1471))) (q (q (w 0x3c0d981ad02d6 0x28bc02a805e8113 0x7ac01e81b080ab 0x184c495812f1b7a) (w 0xa5c2e58089142e 0x3c02a80131496 0x5202ac02513ce 0x940078055031a)) (q (w 0x1f5c0068196801f 0x44412f888502c2 0x3c2d18a171896 0x24ac12f8a031486) (w 0x28e2006c907145e 0x3600689d10162 0x3c5d0808d1159 0x28bc0068a4b04be))))) (q (q (q (q (w 0x3651f89071256 0x9604b807f1101 0x9dc05a82411b4a 0x5841d040558242) (w 0x4643388839110a 0xa9c0e18fda80bf 0x129402a8a4500fe 0xaac55a812104ee)) (q (w 0x2a5c12d8a5e80ab 0x221443d82470f66 0xe3456e86670df2 0x23840b2805480ff) (w 0x280c2eb805f04d2 0x1fc3168a3f0882 0x464494894d0ae2 0x7743ad8907142e))) (q (q (w 0x290c5178489001a 0x4840124055801e 0x12946e8826911c2 0x18b42eb805500be) (w 0x24a44a6857100fe 0x12245018a43001e 0x464517875b03ba 0x28fc483800d142e)) (q (w 0x4740a140258556 0x1cdc0788183022e 0x27440118a3880ab 0x36a012c0250047) (w 0x1440388c917ce 0x103420f87d7048e 0x312c5f7888510f6 0x3da002c7490ae2)))) (q (q (q (w 0x1202fcd9b02c2 0x2382002ca031486 0x25340028269085a 0x3400782030f22) (w 0x241c51780251496 0x3402002c0230556 0x398a006c4cf00e6 0x3c5c1fe40239736)) (q (w 0x107c40340258556 0x1bf425d407f881a 0x166c0ce804b01d6 0x285c08c8b611682) (w 0x21f43eb87b315b6 0x3c2b88c4d110a 0x12e51789e704d6 0x12a044c4630401))) (q (q (w 0x24aa002c907000a 0x140238a4b1762 0x133c06e404b942e 0x2b6c12385a100fe) (w 0x8c3e787cd169e 0x7ca046c7490232 0x2d9440585a1099e 0x4644078815048e)) (q (w 0x9c43f987fa811f 0x46408a819716d6 0x91c7e74097871a 0x16840ce885504e2) (w 0x51402684cf00e6 0x4641b2808f012e 0x1c1c6f28bfa812f 0x1a4c0268c75099e))))))) (q (q (q (q (q (q (w 0x28fc0a081450e66 0x25c2ba80750332 0x28e433182110caa 0xd940478b250562) (w 0x8c206841f011a 0x11c52587490232 0x290c501800513ce 0x13650b8907001e)) (q (w 0x16bc32581391035 0xd94026894d0446 0x292c08c8a43011a 0x285c00289e7008e) (w 0xd0a026c00f120e 0x1340174075830e 0x279c02581dd1472 0x12e155831c805f))) (q (q (w 0x3182026c2ab1569 0xaac60740978556 0x27e15581bc8137 0x351a058c2ab1989) (w 0xaac0f040b58556 0x36e1558ab8818f 0x11fa06ec2ab1d59 0xaac17440e98556)) (q (w 0x3be155814681d7 0xcca078c2ab0ce9 0xaac03b40f58556 0x3de155821280ef) (w 0x9ea034c2ab00d1 0xaac12440f98556 0x33615580cc81f7 0x7ca082c2ab045d)))) (q (q (q (w 0xdcc1b887a116a6 0x27441783030932 0x1f3c0ce807100e6 0x290c0078a17013a) (w 0x241c088808b1406 0x22e017892b0826 0x2534054c0a9147d 0x189401789071e52)) (q (w 0x3c2084c0050116 0x23844a681270caa 0x3c04e8a9d0086 0xbc0028a031486) (w 0x241a021c9070232 0x1404586250152 0x390c6564005805e 0xad441786430c96))) (q (q (w 0x1e943fd8303043a 0x6746bf807100e6 0x1c7a04ec4110232 0x5ec2c2839f0f96) (w 0x28fc2cd80930d26 0x1f3c3e68adb152e 0x144a68463013a 0x4244e887370086)) (q (w 0xbc5018a43001e 0x285c48381190e4e 0x285c00280870116 0x285a002ca39005e) (w 0x14525804390ba 0x16483802f001e 0xca405783950569 0xbe1c683b103da))))) (q (q (q (q (w 0x102c057863909dd 0x1be42c4802f083a 0x1f9c56d8a970b36 0x221443e887b0f66) (w 0x2d8433884cf099a 0x36a017c11f0ae2 0x130429440878576 0x21c05a847d0166)) (q (w 0x2534041812102e2 0x914131824d11c2 0x290c00789d1005e 0x28bc49580051406) (w 0x45c08e80d4805f 0x5c4a6827d057e 0x141e1873702ee 0x28e44f38a17005e))) (q (q (w 0x2074158826e805f 0x20c08f800f0842 0x3f44708121000a 0x285c5178a4b0ae2) (w 0xbe017892b13ce 0x21e3388b71142d 0x22e4e881f11471 0x9940078571010d)) (q (w 0x28bc017892b0826 0x238409081b6805f 0x1041e8809105a6 0x285c0d98141023e) (w 0x192c010808119da 0x11bc52c8f2f0c5a 0x172c5018a43071a 0x208406e894d052e)))) (q (q (q (w 0x229454b88af0fce 0x108400787490ec2 0x4e00280131496 0x4c020c017142d) (w 0x279c51f80dd129a 0xec0104013800a 0x21404181ad1de6 0x914130836d11c2)) (q (w 0x16c5cf898d12fe 0x142e58a17023e 0x4c4e887330826 0x6bc4eb81b68043) (w 0x258411c88cf09ca 0x19c5ac83db07c2 0x840bb817b01ba 0x142e58a3f0e66))) (q (q (w 0x24ac01780130912 0x865d88a4a8027 0x12c2017c63d01d9 0x45c058803b809a) (w 0x16e3c88097023a 0x290c08080491b79 0x6b409482388093 0x8e407040678362)) (q (w 0xa24033816b03d6 0x2164f380050026 0x279c51f802b1471 0xa2402d80050026) (w 0xae002801313ce 0x1a4c34f81930d5d 0x166451c89eb0996 0x2a5c0248a5f0352)))))) (q (q (q (q (q (w 0x1b7436f8a4b15b6 0xbc60e887d10f6 0x18f400b866708de 0x1ccc007802b129a) (w 0x279c1448571147e 0x28bc0028a170026 0xb4c6a586b68057 0x1b74442882107a2)) (q (w 0xe34237802f0cce 0x16dc4a689d10c7a 0xac0a0817102ee 0x15c451f8733001e) (w 0xae0028085145e 0xbe07b81170581 0x2534470863d15b1 0x1ada024c273050e))) (q (q (w 0x7ec04d86e702b6 0x5e403680b9016e 0x1ccc0d38dbd09ca 0x238418689d080b7) (w 0x3c01e80830196 0x222036ca3f000a 0x40402d894d04b2 0x1e5c51f81a9142e)) (q (w 0x1400980490912 0x28bc015806d001e 0x292c055808a80b7 0x6342d18a1700b6) (w 0x28bc51f8733000a 0x604470405b8056 0x36f4008845d085e 0x1b403e81ab13a2)))) (q (q (q (w 0x14007805b0092 0x28bc0158a3f0026 0x116c31e866c8023 0x5dc4a689d104b2) (w 0xac008814102e2 0x28bc002800f0ae2 0x442e580848023 0x194c0f4402b800a)) (q (w 0x19a024c73309c2 0x1244508a0903d6 0x28e44f58693049e 0xa2c2e5807d0e66) (w 0x28fc00280130c4a 0x140088a3f01ba 0x3eb40ac83ca8093 0xe345d288af1042))) (q (q (w 0x280c007841508b6 0x1f406e894d13a2 0x4c1458a3f0b96 0x2f40868011000a) (w 0x285c00780491496 0x45c01d40058056 0x1ba008c09704ee 0x2d9a009c63d04a6)) (q (w 0x24042cd849f019e 0x1f5c56d8a97056e 0x221443e887b106e 0x27ec5b08671099a) (w 0x240408c826b0ae2 0xd8c00085a30057 0x45158005001e 0x1401f80050b92))))) (q (q (q (q (w 0x24940688a408077 0x140008571157a 0xfe00280011422 0x251c2c4805d0025) (w 0x29cc02a859b0eba 0x21f44e5840d15b6 0x15c4625805f17de 0x23a009c7490232)) (q (w 0xd9403c840d083e 0x1544e5808d0046 0x94c134894711b6 0x28f452087490026) (w 0x240408c800113c2 0xfc0008a1113f6 0x322009c005001e 0x23e450c826b0ae2))) (q (q (w 0x8c000802a8047 0x1400785a30026 0x17240008a2b0076 0xc3c519400f800a) (w 0x16407c40138002 0x3c00940238522 0x4519400f800a 0x3c002834b0027)) (q (w 0x28940188a16800b 0x3e2007c907000a 0x253a015c01100ee 0x22e440a80030066) (w 0x11b42338b19115a 0x285c25981190c1e 0x292c3a48a431406 0x54c1c68a2f008e)))) (q (q (q (w 0x3c4838005144a 0x1b94034400393ce 0x5ec58686af0622 0x28fc007c6930e6a) (w 0xc4e88a39000a 0xc2c51f400393ce 0xc60028a251496 0x2384141801f12b1)) (q (w 0x175454e8a2f1256 0x285c08c8e95017e 0x1d6c3c987490bea 0x10545e5894d0912) (w 0xc44838005144a 0x46454840038006 0x1d844558aeb142e 0xc4838005144a))) (q (q (w 0x274200fc0310e92 0x150c035800f801e 0x224c51c885500ba 0x285c08c85871522) (w 0x241c501801f081a 0x1d240018005144a 0x7e51f89e70062 0x1e740dd82b312e1)) (q (w 0x11cc1ab88290fb2 0x2eac1f5815302a2 0x213c66c858f14ae 0x1ecc5338a97108e) (w 0x290c50188af114a 0x28942c6863f0e92 0x3a0c03f403b800a 0x15c427846d10c6)))))))) (q (q (q (q (q (q (q (w 0x18fc3a4838d02a6 0x1d8451c800f0b1a 0xc4838a430076 0x28fc4f380310e92) (w 0x3e0028a25003e 0x241c01880030085 0x5fc0034003801e 0x7e1668a4a801f)) (q (w 0x3cc4064031800a 0x20d410d851d0656 0x2d3c3d580a5152e 0x5543e787cd0faa) (w 0x2e8201dc4150332 0x2c201fc60d10d2 0x4604b8011023a 0x145128b23142d))) (q (q (w 0x4449540438062 0x198c3c88635007e 0x279c0028a250eb6 0x57402040118062) (w 0x25340028a250006 0x4602189e70022 0x145128307142d 0x1e4402c84b08063)) (q (w 0x9140f2892b059a 0x37c43d8ea50cde 0x198c2018571147e 0xc44e88a250c6a) (w 0x46002801113ce 0xe6426e80e70179 0xb340038b23015a 0x145128031142e)))) (q (q (q (w 0xc651f801100a2 0x440188415003d 0x11c0104011800a 0x285c0088a2f13ce) (w 0x7d403a401f9256 0x8ec03b804d0942 0x12840ef402181a6 0x2dc058802f009a)) (q (w 0x8fc026402f80c6 0x68401780d30042 0x92010c12f1b7a 0x129c10780a1022e) (w 0x62c1378121023a 0x8e401081a91ec2 0xa5c33b867b067a 0x28bc4f380030056))) (q (q (w 0x20407040218022 0x279c14b80671ec2 0x960088a2f0006 0x7c01280211471) (w 0x285a00fc00500ca 0x28945218a030032 0x7c0028003031a 0x75c51f401f93a2)) (q (w 0x5c4a6847b02de 0x285c001801f0786 0x279c20a8392802f 0x289450b8007002e) (w 0x61c0164021800a 0x68c1ed80e91472 0x28bc14581a91b7a 0x7c001816f0022))))) (q (q (q (q (w 0x2dd40bd8a3e804b 0x9411c81a70176 0xa2c00f816f00ce 0xe0018011145e) (w 0x28fc51c84d90449 0x7c001894d05e6 0x1451280070b0e 0x5c4f380211256)) (q (w 0x2d7457e4003942e 0x141bd40118922 0xe5c1b140178006 0x7dc508401f802e) (w 0x7c02980028043 0xdec0038360803f 0x3e2012c003000a 0x29ac4e5402b8f1e))) (q (q (w 0x28ac5088a33001e 0x6342e980030002 0xc00a8017000a 0x122406c8c6a801f) (w 0x45088a330e46 0x1d6c00f81dd0006 0x30c1758025001e 0x9440a64005800a)) (q (w 0xbe1b08002801f 0x8c22884b31395 0x544f0878f0056 0xc00f80050002) (w 0x3b4200ac02f002e 0x4644e589ff02a6 0xc7c01980108047 0xec0a080ef01fe)))) (q (q (q (w 0xe3c1c882431192 0x20144228691038e 0x4642c384150c8a 0x1d2442e85fd0c1e) (w 0x229c14d87a08023 0x22e440a807100e6 0x105458c89e5115a 0x1a72015c7490232)) (q (w 0x114419f8783027a 0xa940e0823d0416 0x3bc0c3809901c6 0x1d24008802b0282) (w 0x29ac6c886770cfe 0x1c8c01183c30e62 0x251c51988db018a 0x27ec51e800f153a))) (q (q (w 0x17d408c84150002 0x7c001836310ba 0x5c0128015000a 0x272c0b78946801f) (w 0x161c11680191a72 0x19c0a08901147a 0x448085cf0516 0x5400b800f005e)) (q (w 0xc00f8025000a 0x1618380c28007 0x3e02580030545 0xc21d82bd004d) (w 0xb407a82ee8023 0x4ca00ac1a3034a 0x12a00bc7790102 0x7640b380c7021e)))))) (q (q (q (q (q (w 0xc01e826f005a 0xb40b480c68033 0x1de400b8081014e 0xc9400181130032) (w 0x12243cb83a5027e 0x2fba00cc0030cc6 0x1d242b8841b04ca 0x59c07583371256)) (q (w 0x44c00b803d005a 0x1d6c14983a5027e 0x5e48380190006 0x5c483800b13cd) (w 0x196c15040178006 0x1c2c36781350036 0x6e424d8abb0456 0xc10f8c010322))) (q (q (w 0x7e6be84c68033 0x324a011c19500c1 0x4040a5863d0642 0x64400c822b129a) (w 0x6342fa86051496 0x3dac51286630f2e 0x660018a1713ce 0x4fc34f829d0d35)) (q (w 0x28c4e840258006 0x882013c0170ae2 0x9ac50b85710206 0xae626887d15b6) (w 0x117461f812b1b0d 0x1c512813f0f2e 0x292c0c889e7142e 0x1c4438b871d0006)))) (q (q (q (w 0x208401581010262 0x9c00c8c4d110a 0x175c4e8813f0322 0x292c3318017031a) (w 0x6600189e7074a 0x22143d28837158d 0x20e46268071028a 0x3d04303800d0442)) (q (w 0x279c13580191256 0x285c00b818d0012 0x362b889d11486 0xc00cc29f147d) (w 0x644f3400d801a 0xc50b8a43009e 0x3600b89d1001a 0x94098881b1d4d))) (q (q (w 0x4fc59a8003027e 0x15bc00f40178006 0x20c441a87d115c6 0x4fc011401984d6) (w 0xd2c006401f8006 0xc1d2801e8047 0x30c0118900803f 0xd8c0068001000e)) (q (w 0x198c3ca8e128047 0x3409f80050912 0xc1b180230eb6 0x1600680011202) (w 0x34000800b13c1 0x341848003000a 0x2e00089ca800b 0x160028023801a))))) (q (q (q (q (w 0x62012c00706f5 0x20b454b82b7026e 0x100c135845d0926 0xa40278007003e) (w 0x3400480011422 0x245a003c023000a 0x6630289cf09e2 0x29044928749006d)) (q (w 0x278400880450ae2 0x41d2801f0806 0xc002800d000e 0x1e0018130800b) (w 0x57a006c003027d 0xc0b640118006 0x9e001809e8047 0x74a014c003044d))) (q (q (w 0xc063402b8006 0xbe00181ee805b 0xa62018c0030461 0xc0f140338006) (w 0xee00182d4806f 0xb1201ec00305d9 0xc00e403f8006 0x106001812c803b)) (q (w 0x742021c00301c9 0xc1d240458006 0x1260018112808f 0x862026c00305c5) (w 0xc0c2404f8006 0x14e00180cc80a3 0xa7a02ac0030525 0x172467740038006)))) (q (q (q (w 0x1417540578e5e 0x16e02b8a3e80b3 0x8c003405d80b2 0x3c00d40078096) (w 0x1ab435784e102d2 0x5a4003400f8e66 0xd740db40078062 0x8dc0078007161a)) (q (w 0x2cd439980571496 0x1a6c29684d50072 0x11402c800d008e 0x35a003c05d0d26) (w 0x22ec157875f1e5e 0x208430785fd14e6 0x2e9c00b8bdb1036 0x285c52189e708ba))) (q (q (w 0xfc586838b05a6 0x1d2436d8ccd0622 0x1b2429680070eb6 0x2cd4001869b008a) (w 0x15c02e86930e66 0x14004800d008e 0xb32001c5a300b2 0x28fa002c107004a)) (q (w 0x1e00182cd00aa 0x2545be81fd0085 0x251c49288db004e 0x54c023845d1f2a) (w 0xd8c06089e10c16 0x1a0433f890106f6 0x31b467780290f1e 0x400f803d0806))))))) (q (q (q (q (w 0xc02c8047000e 0x400589d08003 0xdc02487788003 0xe0008047001a) (w 0x4401980410ef1 0x1e52003c001009e 0xac0828157005a 0x2e01a80fa8013)) (q (w 0x36000801d147d 0x13402380110012 0x2600087370912 0x3e000801d1421) (w 0x400e805b0011 0x1600780050013 0x404061807b0075 0x140078009009e))) (q (q (w 0x11c02680150006 0x8449240058002 0x5400380050186 0x134023801d0012) (w 0x2c11a40058002 0x440ab802f07ba 0x644ee40098e6e 0xb44f489e700ae)) (q (w 0x1c47989d90012 0x1cdc02880530006 0x134201804f008e 0x245a004c0050002) (w 0xc00388f30182 0x1cc4029801513b6 0x14004800f001a 0x4023804d0806)))) (w 0x4a001ca390003 0x30002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h44 h52 h56 h58 h59 h63 h64 h92 h100 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u56 (R u52 (R u36 Z2653 36) 52) 56)
  have u50 := (R u56 (R u52 (R u36 Z2659 36) 52) 56)
  have u60 := (R u56 (R u52 (R u36 Z2664 36) 52) 56)
  have u20 := (R u56 (R u52 (R u36 Z2666 36) 52) 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2637238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z716,Z4092,Z716,Z716⟩,Z1496,Z2339⟩,⟨⟨Z181,Z3762,Z181,Z181⟩,Z811,Z1596,Z2480⟩,⟨⟨Z459,(R Z3933 u51 51),Z459,Z459⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1891 101),(R u121 Z2930 121)⟩,⟨⟨Z556,(R Z4012 u60 60),Z556,Z556⟩,Z1222,(R (R Z2062 u100 100) u120 120),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z753,Z4127,Z753,Z753⟩,Z1519,Z2369⟩,⟨⟨Z291,Z3866,Z291,Z291⟩,(R u21 (R u1 Z836 1) 21),Z1641,Z2592⟩,⟨⟨Z479,Z3952,Z479,Z479⟩,(R u21 Z1077 21),Z1931,(R u121 Z2973 121)⟩,⟨⟨Z595,(R Z4032 u20 20),Z595,Z595⟩,(R u121 Z1280 121),(R (R Z2143 u44 44) u58 58),Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z775,(R Z4152 u51 51),Z775,Z775⟩,Z1542,Z2395⟩,⟨⟨Z353,Z3897,Z353,Z353⟩,Z925,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z512,Z3971,Z512,Z512⟩,(R u85 Z1112 85),(R u37 Z1970 37),(R (R Z3102 u92 92) u116 116)⟩,⟨⟨Z645,Z4052,Z645,Z645⟩,(R Z1340 u92 92),Z2219,Z3415⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,Z791,(R u63 Z1562 63),(R Z2434 u127 127)⟩,⟨⟨Z404,(R Z3915 u60 60),Z404,Z404⟩,Z972,Z1808,(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z533,Z3989,Z533,Z533⟩,(R u85 Z1167 85),Z2011,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z678,(R Z4072 u51 51),Z678,Z678⟩,(R Z1391 u92 92),(R u37 Z2291 37),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3522,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z720,Z4100,Z720,Z720⟩,Z1504,Z2343⟩,⟨⟨(R Z191 u100 100),Z3773,(R Z191 u100 100),(R Z191 u100 100)⟩,Z815,Z1606,Z2485⟩,⟨⟨Z465,Z3938,Z465,Z465⟩,(R u21 Z1050 21),(R u101 Z1896 101),(R u121 Z2934 121)⟩,⟨⟨Z560,(R Z4018 u20 20),Z560,Z560⟩,(R Z1232 u120 120),(R u57 Z2070 57),Z3302⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3608,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z761,(R Z4133 u50 50),Z761,Z761⟩,Z1525,(R Z2376 u106 106)⟩,⟨⟨Z300,Z3875,Z300,Z300⟩,(R u85 (R u65 Z862 65) 85),Z1648,Z2636⟩,⟨⟨Z486,Z3956,Z486,Z486⟩,(R u21 Z1082 21),(R u101 Z1935 101),(R u121 Z2979 121)⟩,⟨⟨(R Z612 u92 92),Z4037,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1309 u28 28),(R (R Z2193 u44 44) u59 59),Z3328⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨Z779,Z4159,Z779,Z779⟩,Z1546,(R u63 Z2401 63)⟩,⟨⟨Z378,Z3901,Z378,Z378⟩,Z929,(R u101 (R u65 Z1704 65) 101),Z2753⟩,⟨⟨Z517,Z3975,Z517,Z517⟩,(R u21 Z1131 21),Z1983,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z651,(R Z4057 u50 50),Z651,Z651⟩,(R (R Z1363 u28 28) u59 59),Z2255,Z3427⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3722,(R u65 Z129 65),(R u65 Z129 65)⟩,Z795,(R u63 Z1569 63),(R Z2457 u44 44)⟩,⟨⟨(R u1 Z417 1),Z3920,(R u1 Z417 1),(R u1 Z417 1)⟩,Z983,(R Z1814 u100 100),(R u56 Z2862 56)⟩,⟨⟨Z541,(R Z3996 u106 106),Z541,Z541⟩,(R u85 Z1171 85),Z2020,Z3187⟩,⟨⟨Z694,Z4077,Z694,Z694⟩,(R u21 Z1452 21),(R u101 Z2311 101),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z724,(R (R Z4117 u51 51) u106 106),Z724,Z724⟩,Z1511,Z2347⟩,⟨⟨Z261,Z3830,Z261,Z261⟩,Z819,(R (R Z1628 u28 28) u64 64),(R (R Z2511 u50 50) u51 51)⟩,⟨⟨Z471,(R Z3943 u20 20),Z471,Z471⟩,(R u85 Z1060 85),(R u37 Z1907 37),(R u121 Z2938 121)⟩,⟨⟨Z570,(R (R Z4023 u20 20) u106 106),Z570,Z570⟩,(R u57 Z1245 57),(R u121 Z2102 121),(R (R Z3311 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z765,Z4139,Z765,Z765⟩,Z1532,(R u63 Z2385 63)⟩,⟨⟨Z333,Z3880,Z333,Z333⟩,Z883,(R Z1655 u92 92),(R Z2643 u116 116)⟩,⟨⟨Z497,Z3962,Z497,Z497⟩,(R u85 Z1103 85),(R u101 Z1939 101),(R u121 Z3029 121)⟩,⟨⟨(R Z616 u92 92),(R Z4042 u50 50),(R Z616 u92 92),(R Z616 u92 92)⟩,(R Z1313 u58 58),Z2198,Z3337⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3674,(R u1 Z99 1),(R u1 Z99 1)⟩,Z783,Z1553,Z2412⟩,⟨⟨Z389,Z3905,Z389,Z389⟩,Z934,Z1757,Z2797⟩,⟨⟨Z521,(R Z3981 u20 20),Z521,Z521⟩,(R u21 Z1142 21),(R u101 Z1988 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z663,(R Z4062 u60 60),Z663,Z663⟩,(R Z1367 u59 59),(R (R Z2270 u100 100) u106 106),Z3434⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3739,(R u36 Z150 36),(R u36 Z150 36)⟩,Z801,(R u63 Z1573 63),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u65 Z440 65),Z3924,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1018,(R u52 (R u36 Z1830 36) 52),(R u56 Z2869 56)⟩,⟨⟨Z545,Z4000,Z545,Z545⟩,(R u56 Z1191 56),(R u56 (R u36 Z2028 36) 56),Z3199⟩,⟨⟨Z700,Z4084,Z700,Z700⟩,(R u85 Z1475 85),(R u101 Z2322 101),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z748,(R Z4122 u106 106),Z748,Z748⟩,Z1515,Z2354⟩,⟨⟨Z287,Z3840,Z287,Z287⟩,Z823,(R (R Z1632 u28 28) u64 64),(R Z2588 u116 116)⟩,⟨⟨Z475,Z3947,Z475,Z475⟩,(R u85 Z1069 85),(R u37 Z1911 37),(R u121 Z2942 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4027 u20 20) u51 51),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u121 Z1268 121),(R (R Z2138 u44 44) u58 58),Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z771,(R (R Z4145 u50 50) u60 60),Z771,Z771⟩,Z1538,(R u63 Z2390 63)⟩,⟨⟨Z344,Z3885,Z344,Z344⟩,Z921,Z1659,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z508 u106 106),Z3966,(R Z508 u106 106),(R Z508 u106 106)⟩,(R u85 Z1108 85),Z1958,Z3090⟩,⟨⟨Z622,(R Z4047 u60 60),Z622,Z622⟩,(R Z1336 u92 92),Z2211,Z3375⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R u1 Z104 1),(R u1 Z104 1)⟩,Z787,Z1558,Z2421⟩,⟨⟨Z400,(R Z3910 u50 50),Z400,Z400⟩,Z968,Z1765,(R Z2802 u120 120)⟩,⟨⟨Z529,Z3985,Z529,Z529⟩,(R u85 Z1157 85),(R u101 Z1998 101),(R Z3155 u127 127)⟩,⟨⟨(R Z669 u69 69),(R Z4068 u106 106),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1384,Z2276,Z3443⟩⟩,⟨⟨⟨Z173,Z3756,Z173,Z173⟩,Z807,Z1584,Z2471⟩,⟨⟨(R u65 Z447 65),(R Z3929 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1037 u92 92) u116 116),(R u37 Z1875 37),(R u57 Z2924 57)⟩,⟨⟨Z550,(R Z4004 u51 51),Z550,Z550⟩,Z1214,Z2046,Z3208⟩,⟨⟨Z705,(R Z4088 u50 50),Z705,Z705⟩,(R u85 Z1487 85),Z2332,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z717,(R Z4097 u60 60),Z717,Z717⟩,Z1500,Z2340⟩,⟨⟨Z184,Z3763,Z184,Z184⟩,Z812,(R Z1601 u127 127),Z2482⟩,⟨⟨Z460,Z3934,Z460,Z460⟩,(R u21 Z1044 21),(R u101 Z1892 101),(R u121 Z2931 121)⟩,⟨⟨Z557,Z4013,Z557,Z557⟩,Z1225,(R (R Z2063 u100 100) u120 120),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨Z35,Z3591,Z35,Z35⟩,⟨Z754,Z4128,Z754,Z754⟩,Z1520,Z2370⟩,⟨⟨(R Z296 u69 69),Z3868,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 (R u1 Z842 1) 21),Z1642,(R Z2593 u116 116)⟩,⟨⟨Z480,(R Z3953 u50 50),Z480,Z480⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R u121 Z2974 121)⟩,⟨⟨Z598,Z4034,Z598,Z598⟩,Z1282,Z2170,Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3660,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z776,(R Z4156 u60 60),Z776,Z776⟩,Z1543,(R u63 Z2398 63)⟩,⟨⟨Z363,Z3898,Z363,Z363⟩,Z926,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z513,Z3972,Z513,Z513⟩,Z1128,(R u37 Z1971 37),(R (R Z3103 u92 92) u116 116)⟩,⟨⟨Z647,(R Z4054 u106 106),Z647,Z647⟩,Z1341,Z2220,Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,(R u65 Z126 65),(R u65 Z126 65)⟩,Z792,(R u63 Z1563 63),Z2435⟩,⟨⟨Z405,Z3916,Z405,Z405⟩,Z980,Z1810,(R u63 Z2826 63)⟩,⟨⟨Z534,Z3990,Z534,Z534⟩,(R u85 Z1168 85),(R u36 Z2016 36),(R Z3183 u58 58)⟩,⟨⟨Z681,Z4073,Z681,Z681⟩,(R Z1392 u92 92),(R u37 Z2296 37),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z721,(R Z4114 u106 106),Z721,Z721⟩,Z1506,Z2344⟩,⟨⟨(R Z192 u100 100),Z3774,(R Z192 u100 100),(R Z192 u100 100)⟩,Z816,Z1609,Z2486⟩,⟨⟨Z466,Z3940,Z466,Z466⟩,(R u21 Z1052 21),(R u101 Z1898 101),(R u121 Z2935 121)⟩,⟨⟨Z564,(R Z4019 u20 20),Z564,Z564⟩,Z1235,(R u57 Z2074 57),Z3303⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z762,(R Z4134 u51 51),Z762,Z762⟩,Z1527,(R Z2377 u106 106)⟩,⟨⟨Z308,Z3876,Z308,Z308⟩,(R u85 (R u65 Z868 65) 85),Z1652,Z2639⟩,⟨⟨Z488,(R Z3958 u60 60),Z488,Z488⟩,(R u21 Z1083 21),(R u101 Z1936 101),(R u121 Z2981 121)⟩,⟨⟨Z613,(R Z4039 u106 106),Z613,Z613⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),Z3331⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3666,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z780,(R Z4165 u60 60),Z780,Z780⟩,Z1547,(R u63 Z2402 63)⟩,⟨⟨Z382,Z3902,Z382,Z382⟩,Z930,Z1712,(R u56 Z2767 56)⟩,⟨⟨Z518,Z3976,Z518,Z518⟩,(R u21 Z1132 21),(R u101 Z1985 101),(R u57 Z3111 57)⟩,⟨⟨Z656,(R Z4058 u51 51),Z656,Z656⟩,(R (R Z1364 u28 28) u59 59),Z2256,Z3430⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,Z796,Z1570,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u1 Z421 1),Z3921,(R u1 Z421 1),(R u1 Z421 1)⟩,Z985,(R u52 (R u36 Z1821 36) 52),(R u56 Z2863 56)⟩,⟨⟨Z542,Z3997,Z542,Z542⟩,Z1180,(R u36 Z2022 36),Z3188⟩,⟨⟨Z696,(R Z4081 u106 106),Z696,Z696⟩,(R u21 Z1461 21),(R u101 Z2313 101),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z730,(R Z4118 u106 106),Z730,Z730⟩,Z1512,Z2348⟩,⟨⟨Z262,Z3833,Z262,Z262⟩,Z820,(R (R Z1629 u28 28) u64 64),(R u121 Z2516 121)⟩,⟨⟨Z472,Z3944,Z472,Z472⟩,(R u85 Z1062 85),(R u37 Z1908 37),(R u121 Z2939 121)⟩,⟨⟨Z576,(R Z4024 u20 20),Z576,Z576⟩,(R u57 Z1248 57),(R u121 Z2106 121),(R (R Z3312 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z767,(R (R Z4141 u50 50) u51 51),Z767,Z767⟩,Z1533,Z2386⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,Z900,Z1656,(R Z2644 u116 116)⟩,⟨⟨Z499,(R Z3963 u20 20),Z499,Z499⟩,(R u85 Z1104 85),(R u101 Z1940 101),(R u121 Z3039 121)⟩,⟨⟨(R Z617 u92 92),(R Z4043 u51 51),(R Z617 u92 92),(R Z617 u92 92)⟩,(R (R Z1314 u28 28) u58 58),Z2200,Z3339⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R u1 Z100 1),(R u1 Z100 1)⟩,Z784,Z1554,Z2413⟩,⟨⟨Z391,(R Z3907 u106 106),Z391,Z391⟩,Z936,(R (R Z1759 u100 100) u106 106),Z2798⟩,⟨⟨Z522,(R Z3982 u20 20),Z522,Z522⟩,(R u21 Z1144 21),(R u101 Z1995 101),(R u121 Z3137 121)⟩,⟨⟨(R Z665 u69 69),Z4063,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1378,(R (R Z2271 u100 100) u106 106),Z3436⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3742,(R u36 Z156 36),(R u36 Z156 36)⟩,Z804,Z1574,Z2465⟩,⟨⟨(R u65 Z441 65),Z3925,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1021,(R u36 Z1831 36),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨Z546,(R Z4001 u50 50),Z546,Z546⟩,(R u56 Z1197 56),(R u36 Z2029 36),Z3205⟩,⟨⟨Z701,Z4085,Z701,Z701⟩,(R u85 Z1481 85),Z2325,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z749,Z4124,Z749,Z749⟩,Z1516,Z2358⟩,⟨⟨Z288,Z3841,Z288,Z288⟩,Z826,Z1635,(R Z2589 u116 116)⟩,⟨⟨Z476,Z3948,Z476,Z476⟩,(R u85 Z1073 85),(R u37 Z1912 37),(R u121 Z2943 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4028 u20 20),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u121 Z1271 121),(R (R Z2140 u44 44) u58 58),Z3318⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z772,(R Z4146 u50 50),Z772,Z772⟩,Z1539,Z2391⟩,⟨⟨Z346,Z3886,Z346,Z346⟩,Z922,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z509 u106 106),Z3967,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R Z3099 u116 116)⟩,⟨⟨(R Z639 u5 5),Z4048,(R Z639 u5 5),(R Z639 u5 5)⟩,(R Z1337 u92 92),Z2214,Z3390⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3712,(R u65 Z115 65),(R u65 Z115 65)⟩,Z788,Z1559,Z2426⟩,⟨⟨Z401,(R Z3911 u51 51),Z401,Z401⟩,Z969,(R u36 Z1770 36),(R Z2803 u120 120)⟩,⟨⟨Z530,Z3986,Z530,Z530⟩,(R u85 Z1158 85),(R u101 Z1999 101),Z3158⟩,⟨⟨(R Z670 u69 69),Z4069,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1388 u92 92),(R u37 Z2278 37),Z3445⟩⟩,⟨⟨⟨Z175,Z3758,Z175,Z175⟩,Z808,Z1585,Z2473⟩,⟨⟨(R u65 Z449 65),Z3930,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1038 u116 116),(R u37 Z1879 37),(R u57 Z2925 57)⟩,⟨⟨Z551,Z4005,Z551,Z551⟩,Z1216,Z2052,Z3209⟩,⟨⟨Z708,(R Z4089 u51 51),Z708,Z708⟩,(R u85 Z1488 85),Z2333,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z718,(R Z4098 u60 60),Z718,Z718⟩,Z1501,Z2341⟩,⟨⟨(R Z189 u100 100),Z3764,(R Z189 u100 100),(R Z189 u100 100)⟩,Z813,(R Z1603 u127 127),Z2483⟩,⟨⟨Z462,Z3935,Z462,Z462⟩,(R u21 Z1046 21),(R u101 Z1894 101),(R u121 Z2932 121)⟩,⟨⟨Z558,Z4014,Z558,Z558⟩,(R Z1230 u120 120),Z2064,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3598,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z756,(R Z4130 u60 60),Z756,Z756⟩,Z1521,Z2371⟩,⟨⟨(R Z297 u69 69),Z3873,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 (R u1 Z847 1) 21),Z1646,Z2632⟩,⟨⟨Z481,(R Z3954 u51 51),Z481,Z481⟩,(R u21 Z1080 21),(R u101 Z1933 101),(R u121 Z2976 121)⟩,⟨⟨Z600,Z4035,Z600,Z600⟩,Z1288,Z2188,Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z777,(R Z4157 u60 60),Z777,Z777⟩,Z1544,(R u63 Z2399 63)⟩,⟨⟨Z366,Z3899,Z366,Z366⟩,Z927,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z515,(R Z3973 u50 50),Z515,Z515⟩,Z1129,(R u37 Z1972 37),(R (R Z3104 u92 92) u116 116)⟩,⟨⟨Z648,Z4055,Z648,Z648⟩,Z1353,Z2221,Z3424⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R u65 Z127 65),(R u65 Z127 65)⟩,Z793,Z1565,Z2439⟩,⟨⟨Z406,Z3918,Z406,Z406⟩,Z981,Z1811,Z2851⟩,⟨⟨Z538,Z3991,Z538,Z538⟩,(R u85 Z1169 85),(R u56 (R u36 Z2017 36) 56),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z687,Z4074,Z687,Z687⟩,Z1393,Z2299,Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3525,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z722,(R Z4115 u106 106),Z722,Z722⟩,Z1507,Z2345⟩,⟨⟨(R Z193 u100 100),Z3823,(R Z193 u100 100),(R Z193 u100 100)⟩,Z817,Z1614,Z2487⟩,⟨⟨Z469,Z3941,Z469,Z469⟩,(R u21 Z1053 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121)⟩,⟨⟨Z565,(R Z4020 u20 20),Z565,Z565⟩,(R u57 Z1239 57),(R u57 Z2076 57),Z3306⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z763,Z4135,Z763,Z763⟩,Z1529,Z2382⟩,⟨⟨(R Z323 u5 5),Z3878,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 (R u65 Z873 65) 85),(R Z1653 u92 92),(R Z2641 u116 116)⟩,⟨⟨Z491,Z3959,Z491,Z491⟩,(R u21 Z1085 21),(R u101 Z1937 101),(R u121 Z3027 121)⟩,⟨⟨(R Z614 u92 92),Z4040,(R Z614 u92 92),(R Z614 u92 92)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3333⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R u1 Z91 1),(R u1 Z91 1)⟩,Z781,Z1548,Z2404⟩,⟨⟨Z384,Z3903,Z384,Z384⟩,Z931,(R u36 Z1723 36),(R u56 Z2768 56)⟩,⟨⟨Z519,(R Z3978 u60 60),Z519,Z519⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R u57 Z3112 57)⟩,⟨⟨Z657,Z4059,Z657,Z657⟩,(R (R Z1365 u28 28) u59 59),Z2259,Z3432⟩⟩,⟨⟨⟨Z139,Z3733,Z139,Z139⟩,Z797,(R u63 Z1571 63),(R Z2459 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z3922 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,Z988,(R u36 Z1822 36),(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z543,Z3998,Z543,Z543⟩,Z1182,(R u36 Z2024 36),Z3192⟩,⟨⟨Z697,(R Z4082 u106 106),Z697,Z697⟩,(R u21 Z1467 21),(R u101 Z2317 101),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z734,(R Z4119 u106 106),Z734,Z734⟩,Z1513,Z2349⟩,⟨⟨(R Z270 u5 5),Z3835,(R Z270 u5 5),(R Z270 u5 5)⟩,Z821,(R Z1630 u64 64),Z2537⟩,⟨⟨Z473,Z3945,Z473,Z473⟩,(R u85 Z1065 85),(R u37 Z1909 37),(R u121 Z2940 121)⟩,⟨⟨(R Z587 u44 44),(R Z4025 u20 20),(R Z587 u44 44),(R Z587 u44 44)⟩,(R u57 Z1251 57),(R u121 Z2109 121),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z769,(R Z4142 u50 50),Z769,Z769⟩,Z1536,(R u63 Z2388 63)⟩,⟨⟨Z335,Z3882,Z335,Z335⟩,(R (R Z906 u20 20) u50 50),(R Z1657 u92 92),(R Z2645 u116 116)⟩,⟨⟨Z502,Z3964,Z502,Z502⟩,(R u85 Z1106 85),(R u101 Z1941 101),(R u121 Z3040 121)⟩,⟨⟨Z618,Z4044,Z618,Z618⟩,Z1322,Z2201,Z3341⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3707,(R u1 Z102 1),(R u1 Z102 1)⟩,Z785,Z1556,Z2415⟩,⟨⟨Z392,Z3908,Z392,Z392⟩,(R (R Z959 u20 20) u51 51),(R (R Z1760 u100 100) u106 106),Z2799⟩,⟨⟨Z525,Z3983,Z525,Z525⟩,(R u21 Z1145 21),(R u101 Z1996 101),(R u121 Z3138 121)⟩,⟨⟨(R Z666 u69 69),Z4065,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1379,(R (R Z2273 u100 100) u106 106),Z3437⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3746,(R u36 Z159 36),(R u36 Z159 36)⟩,Z805,Z1580,Z2466⟩,⟨⟨(R u65 Z443 65),Z3926,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1027,(R u52 (R u36 Z1834 36) 52),(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨Z547,(R Z4002 u50 50),Z547,Z547⟩,(R u56 Z1202 56),(R u56 (R u36 Z2030 36) 56),Z3206⟩,⟨⟨Z702,Z4086,Z702,Z702⟩,(R u85 Z1482 85),Z2329,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z750,(R Z4125 u50 50),Z750,Z750⟩,Z1517,Z2359⟩,⟨⟨Z289,Z3854,Z289,Z289⟩,Z829,Z1636,(R Z2590 u116 116)⟩,⟨⟨Z477,(R Z3950 u106 106),Z477,Z477⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),(R u121 Z2944 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4029 u20 20),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u121 Z1274 121),(R (R Z2141 u44 44) u58 58),Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z773,(R Z4148 u51 51),Z773,Z773⟩,Z1540,(R u63 Z2392 63)⟩,⟨⟨(R Z349 u69 69),Z3895,(R Z349 u69 69),(R Z349 u69 69)⟩,Z923,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z510 u106 106),Z3968,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u85 Z1110 85),(R u37 Z1962 37),(R (R Z3100 u92 92) u116 116)⟩,⟨⟨(R Z643 u5 5),Z4050,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1338 u92 92),Z2217,Z3395⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3713,(R u65 Z116 65),(R u65 Z116 65)⟩,Z789,(R u63 Z1560 63),(R Z2429 u127 127)⟩,⟨⟨Z402,Z3912,Z402,Z402⟩,Z970,(R u36 Z1774 36),Z2806⟩,⟨⟨Z531,Z3987,Z531,Z531⟩,(R u85 Z1159 85),(R u101 Z2000 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z671,Z4070,Z671,Z671⟩,(R Z1389 u92 92),(R u37 Z2285 37),Z3446⟩⟩,⟨⟨⟨Z178,Z3759,Z178,Z178⟩,Z809,Z1587,Z2474⟩,⟨⟨(R u65 Z450 65),Z3931,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1039 u92 92) u116 116),(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57)⟩,⟨⟨Z554,Z4006,Z554,Z554⟩,Z1219,(R (R Z2058 u100 100) u120 120),Z3210⟩,⟨⟨Z714,(R Z4090 u51 51),Z714,Z714⟩,(R u85 Z1490 85),Z2335,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3521,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z719,Z4099,Z719,Z719⟩,Z1503,Z2342⟩,⟨⟨(R Z190 u100 100),Z3769,(R Z190 u100 100),(R Z190 u100 100)⟩,Z814,(R Z1605 u127 127),Z2484⟩,⟨⟨Z463,(R Z3937 u60 60),Z463,Z463⟩,(R u21 Z1049 21),(R u101 Z1895 101),(R u121 Z2933 121)⟩,⟨⟨Z559,(R Z4017 u20 20),Z559,Z559⟩,(R Z1231 u120 120),(R u57 Z2067 57),(R u63 (R Z3237 u59 59) 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z760,Z4131,Z760,Z760⟩,Z1524,Z2375⟩,⟨⟨(R Z298 u69 69),Z3874,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 (R u1 Z849 1) 21),Z1647,Z2633⟩,⟨⟨Z484,Z3955,Z484,Z484⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R u121 Z2977 121)⟩,⟨⟨Z606,Z4036,Z606,Z606⟩,Z1294,(R (R Z2191 u44 44) u59 59),Z3327⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,⟨Z778,Z4158,Z778,Z778⟩,Z1545,Z2400⟩,⟨⟨Z370,(R Z3900 u20 20),Z370,Z370⟩,Z928,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z516,(R Z3974 u51 51),Z516,Z516⟩,(R u21 Z1130 21),(R u37 Z1974 37),Z3105⟩,⟨⟨Z650,Z4056,Z650,Z650⟩,(R Z1362 u28 28),Z2222,Z3425⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3721,(R u65 Z128 65),(R u65 Z128 65)⟩,Z794,(R u63 Z1566 63),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z408 1),Z3919,(R u1 Z408 1),(R u1 Z408 1)⟩,Z982,(R Z1813 u100 100),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z539,(R Z3995 u106 106),Z539,Z539⟩,(R u85 Z1170 85),(R u56 Z2019 56),Z3186⟩,⟨⟨Z693,(R Z4076 u60 60),Z693,Z693⟩,(R u21 Z1449 21),(R u101 Z2304 101),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z723,(R (R Z4116 u50 50) u106 106),Z723,Z723⟩,Z1510,Z2346⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,Z818,Z1620,Z2488⟩,⟨⟨Z470,Z3942,Z470,Z470⟩,(R u21 (R Z1059 u5 5) 21),Z1905,(R u121 Z2937 121)⟩,⟨⟨Z567,(R Z4021 u20 20),Z567,Z567⟩,(R u57 Z1242 57),(R u57 Z2080 57),Z3309⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z764,(R Z4138 u60 60),Z764,Z764⟩,Z1530,Z2383⟩,⟨⟨Z331,Z3879,Z331,Z331⟩,(R u85 (R u65 Z875 65) 85),(R Z1654 u92 92),(R Z2642 u116 116)⟩,⟨⟨Z496,Z3961,Z496,Z496⟩,(R u21 Z1086 21),(R u101 Z1938 101),(R u121 Z3028 121)⟩,⟨⟨(R Z615 u92 92),Z4041,(R Z615 u92 92),(R Z615 u92 92)⟩,(R (R Z1312 u28 28) u58 58),(R Z2196 u59 59),Z3335⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R u1 Z92 1),(R u1 Z92 1)⟩,Z782,Z1551,Z2409⟩,⟨⟨Z387,Z3904,Z387,Z387⟩,Z932,(R u36 Z1727 36),Z2796⟩,⟨⟨Z520,Z3979,Z520,Z520⟩,(R u21 Z1140 21),(R u101 Z1987 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z660,Z4060,Z660,Z660⟩,(R (R Z1366 u28 28) u59 59),Z2268,Z3433⟩⟩,⟨⟨⟨Z141,Z3737,Z141,Z141⟩,Z799,(R u63 Z1572 63),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z437 65),Z3923,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1016,(R u52 (R u36 Z1828 36) 52),(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z544,Z3999,Z544,Z544⟩,Z1190,(R u56 Z2025 56),Z3198⟩,⟨⟨Z698,Z4083,Z698,Z698⟩,Z1470,(R u101 Z2320 101),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z747,(R (R Z4121 u60 60) u106 106),Z747,Z747⟩,Z1514,Z2353⟩,⟨⟨Z284,Z3837,Z284,Z284⟩,Z822,(R (R Z1631 u28 28) u64 64),Z2586⟩,⟨⟨Z474,Z3946,Z474,Z474⟩,(R u85 Z1066 85),(R u37 Z1910 37),(R u121 Z2941 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4026 u20 20) u50 50),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u121 Z1265 121),(R Z2112 u106 106),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z770,(R Z4143 u50 50),Z770,Z770⟩,Z1537,Z2389⟩,⟨⟨Z343,Z3883,Z343,Z343⟩,Z920,(R Z1658 u92 92),Z2646⟩,⟨⟨(R Z507 u106 106),Z3965,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u85 Z1107 85),Z1957,(R u121 Z3041 121)⟩,⟨⟨Z621,Z4045,Z621,Z621⟩,(R Z1335 u92 92),Z2205,Z3372⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,(R u1 Z103 1),(R u1 Z103 1)⟩,Z786,(R u63 Z1557 63),Z2417⟩,⟨⟨Z396,Z3909,Z396,Z396⟩,Z967,(R (R Z1762 u100 100) u106 106),(R Z2800 u120 120)⟩,⟨⟨Z528,Z3984,Z528,Z528⟩,(R u85 Z1156 85),(R u101 Z1997 101),(R u121 Z3150 121)⟩,⟨⟨(R Z668 u69 69),Z4066,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1381,(R (R Z2275 u100 100) u106 106),Z3439⟩⟩,⟨⟨⟨Z172,Z3752,Z172,Z172⟩,Z806,Z1582,Z2467⟩,⟨⟨(R u65 Z446 65),Z3927,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1036 u92 92),(R (R u36 Z1840 36) u44 44),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z548,(R Z4003 u51 51),Z548,Z548⟩,Z1213,(R u56 Z2031 56),Z3207⟩,⟨⟨Z703,(R Z4087 u50 50),Z703,Z703⟩,(R u85 Z1484 85),Z2330,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z751,(R Z4126 u51 51),Z751,Z751⟩,Z1518,Z2365⟩,⟨⟨Z290,Z3861,Z290,Z290⟩,Z830,Z1640,(R Z2591 u116 116)⟩,⟨⟨Z478,Z3951,Z478,Z478⟩,Z1076,(R u37 Z1915 37),(R u121 Z2945 121)⟩,⟨⟨Z593,(R (R Z4031 u20 20) u60 60),Z593,Z593⟩,(R u121 Z1277 121),(R Z2142 u58 58),Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z774,(R (R Z4151 u51 51) u60 60),Z774,Z774⟩,Z1541,(R u63 Z2394 63)⟩,⟨⟨(R Z352 u69 69),Z3896,(R Z352 u69 69),(R Z352 u69 69)⟩,Z924,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z511 u106 106),(R Z3970 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,(R u85 Z1111 85),(R u37 Z1969 37),(R Z3101 u92 92)⟩,⟨⟨(R Z644 u5 5),Z4051,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1339,Z2218,Z3412⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R u65 Z117 65),(R u65 Z117 65)⟩,Z790,Z1561,(R Z2432 u127 127)⟩,⟨⟨Z403,Z3913,Z403,Z403⟩,Z971,(R Z1791 u51 51),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨Z532,Z3988,Z532,Z532⟩,(R u85 Z1166 85),Z2009,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z677,(R Z4071 u50 50),Z677,Z677⟩,(R Z1390 u92 92),(R u37 Z2287 37),Z3447⟩⟩,⟨⟨⟨Z179,Z3760,Z179,Z179⟩,Z810,Z1591,Z2478⟩,⟨⟨Z455,(R Z3932 u50 50),Z455,Z455⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1889 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z555,(R Z4011 u60 60),Z555,Z555⟩,Z1220,(R (R Z2060 u100 100) u120 120),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z715,Z4091,Z715,Z715⟩,(R u85 Z1493 85),Z2336,Z3505⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
