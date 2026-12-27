import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2751832 : Store4 := (node (node (node (node (node (lf 57349) (lf 33538661834773) (lf 69825498701911) (lf 3342701)) (node (lf 7674566190327676371080) (lf 4228341815) (lf 68726792429645) (lf 98967321215016)) (node (lf 118207768879239) (lf 114912455614601) (lf 141304224751841) (lf 2080894)) (node (lf 96218610196615) (lf 51132995510293) (lf 3522871) (lf 96218610196615))) (node (node (lf 13221798021) (lf 34638307680279) (lf 53332690051153) (lf 3539321)) (node (lf 15944596496389) (lf 175926021685296) (lf 1007667) (lf 116560447045686)) (node (lf 1286173) (lf 7315529805) (lf 3383707) (lf 1286173)) (node (lf 8560118009301034123400) (lf 14967038103) (lf 3227975) (lf 8560118009301034123400))) (node (node (lf 40133852209159) (lf 4228358203) (lf 59930162520133) (lf 98965710602256)) (node (lf 117108525670547) (lf 11953940565911115702276) (lf 3080313) (lf 138551887888456)) (node (lf 88521223381137) (lf 5302181903) (lf 3359007) (lf 88521223381137)) (node (lf 12684992677) (lf 68725718605853) (lf 3277139) (lf 12684992677))) (node (node (lf 110512261111943) (lf 4094074909) (lf 1892455) (lf 136349643374616)) (node (lf 1677910023) (lf 12027736546106405347334) (lf 1711436586065690716) (lf 139652339056726)) (node (lf 10773348927599370608644) (lf 12396644407632502292496) (lf 3309867) (lf 10773348927599370608644)) (node (lf 1450033) (lf 139103053766869) (lf 3408225) (lf 1450033)))) (node (node (node (lf 1204359) (lf 1387141674136125460) (lf 8523620447) (lf 3309935)) (node (lf 3422740499) (lf 516151) (lf 139104127590605) (lf 138549740404776)) (node (lf 1261021641035644936) (lf 1044945627757707400) (lf 3187075) (lf 1261021641035644936)) (node (lf 1384489) (lf 1531274456545656852) (lf 3375425) (lf 1384489))) (node (node (lf 4764803079) (lf 1396146124410372118) (lf 193520556802128) (lf 3342715)) (node (lf 46730922074117) (lf 21475344432) (lf 1666398938913718322) (lf 126456051843126)) (node (lf 51129237020685) (lf 7315628109) (lf 3244303) (lf 51129237020685)) (node (lf 483375) (lf 6241869851) (lf 3457353) (lf 483375))) (node (node (lf 40133852209157) (lf 4228341811) (lf 1603340847750594628) (lf 125353990062096)) (node (lf 117108525703317) (lf 117111478853765) (lf 3080313) (lf 125358553464916)) (node (lf 88521156264080) (lf 14027448519) (lf 3227941) (lf 88521156264080)) (node (lf 3288719399) (lf 68725987057741) (lf 3490133) (lf 3288719399))) (node (node (lf 110511187370117) (lf 8389107741) (lf 61029808136231) (lf 98966515908636)) (node (lf 47830433718279) (lf 118211393151111) (lf 140754468831452) (lf 138553498501216)) (node (lf 1026915284316102788) (lf 123709085556937) (lf 3211569) (lf 1026915284316102788)) (node (lf 3288702993) (lf 123709890928797) (lf 3162467) (lf 3288702993)))) (node (node (node (lf 2483101701) (lf 103916265447573) (lf 69825364418639) (lf 3391859)) (node (lf 10403111059) (lf 1040447) (lf 1957999) (lf 116560312827956)) (node (lf 6789122479188201341064) (lf 745551) (lf 3260675) (lf 6789122479188201341064)) (node (lf 1333091880732508196) (lf 14295793812) (lf 3522881) (lf 1333091880732508196))) (node (node (lf 4765048839) (lf 101717107974297) (lf 1153045214564942032) (lf 3359103)) (node (lf 46732801187861) (lf 55530505183301) (lf 2039991) (lf 139650191573046)) (node (lf 103914654638229) (lf 15906513101) (lf 3178773) (lf 103914654638229)) (node (lf 12483674284) (lf 14967087323) (lf 3244363) (lf 12483674284))) (node (node (lf 40134926082057) (lf 12685107355) (lf 1603340847750348836) (lf 98966247473176)) (node (lf 117108525670533) (lf 1630279) (lf 8389615675) (lf 138552693194836)) (node (lf 24741763391493) (lf 8781650092566125265038) (lf 3227943) (lf 24741763391493)) (node (lf 3154436111) (lf 51132995575837) (lf 3490135) (lf 3154436111))) (node (node (lf 110512261177481) (lf 95509714816837451367415836) (lf 1612349146650951718) (lf 117658213859356)) (node (lf 47832446984211) (lf 40136939708425) (lf 2089087) (lf 136354743648356)) (node (lf 30239321546759) (lf 1008921229322190992) (lf 3391797) (lf 30239321546759)) (node (lf 3691421747) (lf 139103053717661) (lf 3391845) (lf 3691421747)))) (node (node (node (lf 4630814725) (lf 101167217803412) (lf 140202833862875) (lf 3424633)) (node (lf 46730922074131) (lf 69823216672815) (lf 1648386740299874350) (lf 136351522422836)) (node (lf 828750302635278472) (lf 1794255) (lf 3416479) (lf 828750302635278472)) (node (lf 128104447385737) (lf 1540282755446358086) (lf 3293509) (lf 128104447385737))) (node (node (lf 13356032135) (lf 136901614280873) (lf 1153045214430625952) (lf 3506559)) (node (lf 83418980840616371454885892) (lf 55531042086981) (lf 1892567) (lf 125357748158536)) (node (lf 6375858199) (lf 6376005711) (lf 3473689) (lf 6375858199)) (node (lf 4094009381) (lf 68725987057755) (lf 3359055) (lf 4094009381))) (node (node (lf 84122371432583) (lf 8389107771) (lf 129757943210148) (lf 123155503644696)) (node (lf 1237015) (lf 56629748359175) (lf 13946306041455445753914) (lf 126458199326806)) (node (lf 55528088969221) (lf 53331750395977) (lf 3522857) (lf 55528088969221)) (node (lf 91277957943850287122137102) (lf 105181121531399715726917660) (lf 3277149) (lf 91277957943850287122137102))) (node (node (lf 3154255887) (lf 139100905971869) (lf 136904835899561) (lf 1277980)) (node (lf 47832446984199) (lf 1477224663142154248) (lf 1720444884026638398) (lf 138553901154406)) (node (lf 56628540137479) (lf 6107619411) (lf 3522869) (lf 56628540137479)) (node (lf 3691405331) (lf 53332690034775) (lf 3457383) (lf 3691405331))))) (node (node (node (node (lf 155653) (lf 29140480991253) (lf 6510338135) (lf 3211631)) (node (lf 7674638247921714299016) (lf 516155) (lf 68726792429613) (lf 100066832859176)) (node (lf 1253401) (lf 1044949476249747652) (lf 141304291885304) (lf 139654620758136)) (node (lf 100616656707719) (lf 1531274456545771588) (lf 3359035) (lf 100616656707719))) (node (node (lf 1105927) (lf 30239992635415) (lf 1585320401457348688) (lf 3187075)) (node (lf 29139004497941) (lf 175926021685296) (lf 811091) (lf 117659958689846)) (node (lf 33537051025429) (lf 6241755205) (lf 3178761) (lf 33537051025429)) (node (lf 8560118009301034107016) (lf 122060220711062) (lf 3293511) (lf 8560118009301034107016))) (node (node (lf 40134925950983) (lf 4094124083) (lf 59930162520101) (lf 100065222246416)) (node (lf 117110136283283) (lf 117111747322053) (lf 3080313) (lf 139651399532616)) (node (lf 123705863938201) (lf 7449862223) (lf 3522847) (lf 123705863938201)) (node (lf 15906218149) (lf 53332555767885) (lf 3391829) (lf 15906218149))) (node (node (lf 84122371432581) (lf 8389107765) (lf 61029808365639) (lf 138548666662936)) (node (lf 3691192343) (lf 118211393167559) (lf 1711436586065690684) (lf 125359358771296)) (node (lf 99517145063557) (lf 123709085573321) (lf 3326251) (lf 99517145063557)) (node (lf 3288719401) (lf 121510733455517) (lf 3440993) (lf 3288719401)))) (node (node (node (lf 9798992004) (lf 1387137825643986964) (lf 69825364451415) (lf 3342703)) (node (lf 82814444134824463330082835) (lf 8523341879) (lf 139104127590573) (lf 139649252048936)) (node (lf 153933305790472) (lf 1044949476249747592) (lf 3195139) (lf 153933305790472)) (node (lf 26940786663461) (lf 121510330671253) (lf 3408193) (lf 26940786663461))) (node (node (lf 1543626759) (lf 1396149973036613654) (lf 123710025212065) (lf 3391869)) (node (lf 46732801155093) (lf 21475328048) (lf 2089209) (lf 1490998)) (node (lf 10478164998020038606860) (lf 6241755149) (lf 3293455) (lf 10478164998020038606860)) (node (lf 163831125229612) (lf 6376087635) (lf 3490121) (lf 163831125229612))) (node (node (lf 40134925950981) (lf 8254906427) (lf 1603340847750594596) (lf 126453501706256)) (node (lf 99516071190661) (lf 125908377247941) (lf 140754200363192) (lf 126458065109076)) (node (lf 123156108116112) (lf 14966989007) (lf 3309861) (lf 123156108116112)) (node (lf 4228259887) (lf 53332555702301) (lf 3359063) (lf 4228259887))) (node (node (lf 110512261111941) (lf 33538661785629) (lf 1612349146651181126) (lf 100066027552796)) (node (lf 47832447000599) (lf 1035941177416278150) (lf 140754468700348) (lf 139653010145376)) (node (lf 1368103) (lf 123709085556881) (lf 3244337) (lf 1368103)) (node (lf 3288670225) (lf 139103322218653) (lf 3309923) (lf 3288670225)))) (node (node (node (lf 4630585349) (lf 103915996881045) (lf 6376054863) (lf 3252619)) (node (lf 1220629) (lf 4228341815) (lf 69826438291535) (lf 123157382692916)) (node (lf 720660063086346376) (lf 181425459019852) (lf 3293443) (lf 720660063086346376)) (node (lf 1333088032240467976) (lf 120960574849172) (lf 3547567) (lf 1333088032240467976))) (node (node (lf 10134560903) (lf 136901614297269) (lf 1013431976714698912) (lf 3383707)) (node (lf 46732801122309) (lf 55531042054213) (lf 2089191) (lf 116561655005256)) (node (lf 121508719763613) (lf 15906480325) (lf 3277077) (lf 121508719763613)) (node (lf 3288703013) (lf 122060556427418) (lf 3260747) (lf 3288703013))) (node (node (lf 79790579942186610048679940) (lf 1548349) (lf 130307766132933) (lf 100065759117336)) (node (lf 117110136348821) (lf 47834058006599) (lf 8523833435) (lf 139652204838996)) (node (lf 55528357437477) (lf 1712209) (lf 3309863) (lf 55528357437477)) (node (lf 7449468967) (lf 68725718556701) (lf 3359067) (lf 7449468967))) (node (node (lf 110512261243017) (lf 139100906021045) (lf 128108608659625) (lf 123155772080156)) (node (lf 3691175943) (lf 44535120453641) (lf 1720444884832075870) (lf 138553766936676)) (node (lf 56628540153895) (lf 5839167571) (lf 3424565) (lf 56628540153895)) (node (lf 3959857203) (lf 139103053652125) (lf 3457381) (lf 3959857203)))) (node (node (node (lf 10000343173) (lf 103366241058964) (lf 123710025162959) (lf 3449251)) (node (lf 29139004465171) (lf 8523341879) (lf 139654017630382) (lf 138550545711156)) (node (lf 828750302635262088) (lf 14631420108) (lf 3449251) (lf 828750302635262088)) (node (lf 6789194545579406164104) (lf 1540282755446358038) (lf 3342661) (lf 6789194545579406164104))) (node (node (lf 1122313) (lf 136901614280857) (lf 6913040483) (lf 3539327)) (node (lf 86321931657363) (lf 55531042021381) (lf 1892535) (lf 126457259802696)) (node (lf 1288063580033433614) (lf 7449747535) (lf 3522841) (lf 1288063580033433614)) (node (lf 7315234853) (lf 53332555816989) (lf 3178833) (lf 7315234853))) (node (node (lf 92918464454791) (lf 33539064504349) (lf 127558718357668) (lf 125354526933016)) (node (lf 1677910035) (lf 56630687948871) (lf 2072701) (lf 1753174)) (node (lf 55528894341157) (lf 53331750395921) (lf 3162411) (lf 55528894341157)) (node (lf 11879702695) (lf 105181121517887267174711324) (lf 3342685) (lf 11879702695))) (node (node (lf 9961593105863934074886) (lf 139100905906333) (lf 128108474212521) (lf 136349911810076)) (node (lf 100615582834835) (lf 1477224663142137864) (lf 1153061708313116862) (lf 139653412798566)) (node (lf 10846928735012546469894) (lf 5839151123) (lf 3359031) (lf 10846928735012546469894)) (node (lf 11289668611578937106450) (lf 69825498701915) (lf 3539303) (lf 11289668611578937106450))))) (node (node (node (node (lf 141838207991812) (lf 33538661720085) (lf 69825498701903) (lf 3244399)) (node (lf 1543675923) (lf 8523341883) (lf 1639370194458083372) (lf 123156577386536)) (node (lf 13745439023113) (lf 936859236700815496) (lf 141304291852512) (lf 139654889193596)) (node (lf 127005875314855) (lf 1531274456545771540) (lf 3195197) (lf 127005875314855))) (node (node (lf 1543577607) (lf 1396149973036711974) (lf 193520556818524) (lf 3219847)) (node (lf 46731190542357) (lf 21475344444) (lf 811059) (lf 123157516910646)) (node (lf 51129237069845) (lf 7315497029) (lf 3211529) (lf 51129237069845)) (node (lf 385069) (lf 6376104027) (lf 3342663) (lf 385069))) (node (node (lf 13745036271621) (lf 4094124059) (lf 55531981545509) (lf 109960827043856)) (node (lf 86321931657349) (lf 125907840344261) (lf 3080313) (lf 117661971955796)) (node (lf 123705863938193) (lf 7449731087) (lf 3178789) (lf 123705863938193)) (node (lf 15906349229) (lf 68725987057749) (lf 3424597) (lf 15906349229))) (node (node (lf 92918464454789) (lf 4094009373) (lf 61029808365607) (lf 139648178307096)) (node (lf 5838675991) (lf 113812943986823) (lf 1711436586065559612) (lf 126458870415456)) (node (lf 125906229469349) (lf 114912858284177) (lf 3391789) (lf 125906229469349)) (node (lf 3288719377) (lf 123709890928845) (lf 3490145) (lf 3288719377)))) (node (node (node (lf 1089541) (lf 1387141674136010772) (lf 6376087639) (lf 3482023)) (node (lf 10134659219) (lf 516143) (lf 130307430383788) (lf 100067638165556)) (node (lf 153933305774088) (lf 1044949476249731208) (lf 3227907) (lf 153933305774088)) (node (lf 26940786663433) (lf 14765695172) (lf 3440961) (lf 26940786663433))) (node (node (lf 2617434119) (lf 855785096552431766) (lf 141302345490593) (lf 3416479)) (node (lf 29139004465157) (lf 1613893) (lf 2040039) (lf 136351656640566)) (node (lf 88521223397525) (lf 7315496973) (lf 3522833) (lf 88521223397525)) (node (lf 1433773) (lf 8255168603) (lf 3162443) (lf 1433773))) (node (node (lf 22541666230281) (lf 94905178124558541550665754) (lf 1603336999258325028) (lf 1179664)) (node (lf 117108257235077) (lf 125908377182341) (lf 8523849851) (lf 1736788)) (node (lf 1351717) (lf 16040730831) (lf 3326245) (lf 1351717)) (node (lf 7449485359) (lf 68725987057693) (lf 3424599) (lf 7449485359))) (node (node (lf 92919001391241) (lf 68723570810925) (lf 1612349146651181094) (lf 109961632350236)) (node (lf 3691175955) (lf 1646665) (lf 139104060407996) (lf 126459138850916)) (node (lf 30239724216359) (lf 123709085524113) (lf 3227955) (lf 30239724216359)) (node (lf 11215841098488869093392) (lf 139103053717709) (lf 3342691) (lf 11215841098488869093392)))) (node (node (node (lf 2483200005) (lf 103366442524836) (lf 8523604055) (lf 3375481)) (node (lf 15944596496403) (lf 69823216705591) (lf 69826438291503) (lf 125356405981236)) (node (lf 828750302635278484) (lf 1695949) (lf 3326211) (lf 828750302635278484)) (node (lf 1333091880732508168) (lf 1761367) (lf 3178821) (lf 1333091880732508168))) (node (node (lf 13355786375) (lf 101717107875993) (lf 1153045214564941984) (lf 3408255)) (node (lf 83417800140907063963435012) (lf 46734143692805) (lf 2089175) (lf 117661166649416)) (node (lf 4228079639) (lf 1695823) (lf 3326229) (lf 4228079639)) (node (lf 4094042157) (lf 1810525) (lf 3293515) (lf 4094042157))) (node (node (lf 79791760533807327459983364) (lf 4094124085) (lf 130307497435301) (lf 109961363914776)) (node (lf 117110136283269) (lf 56630687899719) (lf 8523833403) (lf 123159664394326)) (node (lf 29139809902597) (lf 53331750412361) (lf 3326247) (lf 29139809902597)) (node (lf 4228243471) (lf 68725718491165) (lf 3178845) (lf 4228243471))) (node (node (lf 86321394720901) (lf 139100906021021) (lf 128108608430249) (lf 125354795368476)) (node (lf 5838659591) (lf 1477224663142154308) (lf 1720444884832075838) (lf 139653278580836)) (node (lf 56627600613383) (lf 6107603027) (lf 3473717) (lf 56627600613383)) (node (lf 3557187603) (lf 9298167940976811278492) (lf 3359079) (lf 3557187603)))) (node (node (node (lf 11074084997) (lf 846777897163456660) (lf 140202833862863) (lf 3473785)) (node (lf 46731190509587) (lf 8523341871) (lf 1007715) (lf 139650057355316)) (node (lf 10404369013426366930962) (lf 5436448837) (lf 3514795) (lf 10404369013426366930962)) (node (lf 8560081976655523119240) (lf 1540278906820018198) (lf 3162439) (lf 8560081976655523119240))) (node (node (lf 13745036271623) (lf 833265998702641304) (lf 194620404039779) (lf 83572547584016)) (node (lf 99516071190675) (lf 11953868503918762827780) (lf 1761463) (lf 1638472)) (node (lf 1288081174635429910) (lf 6375989319) (lf 3326235) (lf 1288081174635429910)) (node (lf 7315365933) (lf 68725718605909) (lf 3211601) (lf 7315365933))) (node (node (lf 92919001325703) (lf 68723570860085) (lf 129757741613220) (lf 126454038577176)) (node (lf 30238247673875) (lf 56630687883271) (lf 68727732019293) (lf 136353804124246)) (node (lf 55528894275589) (lf 53331750363153) (lf 3195179) (lf 55528894275589)) (node (lf 12819243183) (lf 123709890978005) (lf 3318163) (lf 12819243183))) (node (node (lf 113809185431687) (lf 851282596235411612) (lf 1117020816129425608) (lf 138548935098396)) (node (lf 118207768879251) (lf 114912455614661) (lf 141304359002361) (lf 2031736)) (node (lf 10847144907794660253702) (lf 12470404365078758055954) (lf 3424567) (lf 10847144907794660253702)) (node (lf 1482805) (lf 6510338139) (lf 3178861) (lf 1482805))))) (node (node (node (node (lf 1106053) (lf 1387141674136125476) (lf 6510338127) (lf 3285391)) (node (lf 3422724115) (lf 4228309039) (lf 1639378441399271468) (lf 1376296)) (node (lf 153933305790484) (lf 8560226109437932765320) (lf 3162371) (lf 153933305790484)) (node (lf 1035927981531652230) (lf 1531270608053633044) (lf 3350935) (lf 1035927981531652230))) (node (node (lf 2617319431) (lf 1396149973036711958) (lf 193520556818512) (lf 3309947)) (node (lf 29138736029701) (lf 175926021685296) (lf 679987) (lf 125356540198966)) (node (lf 51131384569883) (lf 5167947789) (lf 3326217) (lf 51131384569883)) (node (lf 483373) (lf 8255152219) (lf 3424585) (lf 483373))) (node (node (lf 22541666164741) (lf 8254890043) (lf 59930162274341) (lf 123154966773776)) (node (lf 99516339658901) (lf 125908377215173) (lf 3080313) (lf 123159530176596)) (node (lf 123705863905425) (lf 100949364644900102929432590) (lf 3195173) (lf 123705863905425)) (node (lf 1433647) (lf 53332555767837) (lf 3473749) (lf 1433647))) (node (node (lf 92919001325701) (lf 8389107757) (lf 56631493189671) (lf 92369446043676)) (node (lf 30238247673863) (lf 118210990497927) (lf 1711436585126035516) (lf 1835104)) (node (lf 125906229436549) (lf 123709085573265) (lf 3457327) (lf 125906229436549)) (node (lf 3288703017) (lf 139103322218709) (lf 3514795) (lf 3288703017)))) (node (node (node (lf 1409359877) (lf 103916265447589) (lf 8523604059) (lf 3359091)) (node (lf 10403094675) (lf 8523341871) (lf 138554371571884) (lf 109963242962996)) (node (lf 88520954912905) (lf 647245) (lf 3252619) (lf 88520954912905)) (node (lf 26940786647049) (lf 14765695124) (lf 3506497) (lf 26940786647049))) (node (node (lf 4764917767) (lf 101717107974313) (lf 123709890896033) (lf 3441021)) (node (lf 46731190509573) (lf 46734412161093) (lf 2040023) (lf 138550679928886)) (node (lf 103914654638235) (lf 14832771277) (lf 3490067) (lf 103914654638235)) (node (lf 1532077) (lf 104576584825608357357961242) (lf 3195211) (lf 1532077))) (node (node (lf 40133852274697) (lf 12819341499) (lf 13134568224772871192612) (lf 85772107743256)) (node (lf 117110136316053) (lf 954875284611965060) (lf 8389615707) (lf 136353669906516)) (node (lf 29140078370853) (lf 13893165199) (lf 3211559) (lf 29140078370853)) (node (lf 4228243495) (lf 68725718556749) (lf 3473751) (lf 4228243495))) (node (node (lf 110511187435657) (lf 68723570810909) (lf 1612345298024710182) (lf 116558702215196)) (node (lf 5838659603) (lf 44535120453701) (lf 1153060608667254972) (lf 1867876)) (node (lf 56628003282983) (lf 941365585509941392) (lf 3309875) (lf 56628003282983)) (node (lf 97318524493969) (lf 121510330736797) (lf 3375461) (lf 97318524493969)))) (node (node (node (lf 4630683653) (lf 103366442524820) (lf 123710025195735) (lf 3408249)) (node (lf 29138736029715) (lf 4228309039) (lf 1648378493358686254) (lf 1474612)) (node (lf 828746454143238280) (lf 1794253) (lf 3350935) (lf 828746454143238280)) (node (lf 1333091880732491784) (lf 52232641372183) (lf 3227973) (lf 1333091880732491784))) (node (node (lf 10134610055) (lf 101716973658265) (lf 9445746397716005126304) (lf 3441023)) (node (lf 83418980732527781374738436) (lf 55530236715013) (lf 2089143) (lf 123158724870216)) (node (lf 6375858203) (lf 5436465223) (lf 3375385) (lf 6375858203)) (node (lf 7315267629) (lf 53332555817045) (lf 3342667) (lf 7315267629))) (node (node (lf 79791760605864921497911300) (lf 4094124061) (lf 129757943210180) (lf 117657945423896)) (node (lf 6641530511650192507012) (lf 47833655336967) (lf 8255135803) (lf 125358687682646)) (node (lf 55528894308389) (lf 53331750412305) (lf 3424553) (lf 55528894308389)) (node (lf 7449600047) (lf 105180088500219139439820828) (lf 3244381) (lf 7449600047))) (node (node (lf 918828892453707908) (lf 139100905971885) (lf 136904835899593) (lf 126454307012636)) (node (lf 5838921751) (lf 1477220814650114056) (lf 1720444884831944766) (lf 1884262)) (node (lf 56628540203047) (lf 5704933395) (lf 3506485) (lf 56628540203047)) (node (lf 3959873587) (lf 1826911) (lf 3424615) (lf 3959873587)))) (node (node (node (lf 13221666949) (lf 1499191) (lf 1843297) (lf 3506553)) (node (lf 46732801122323) (lf 4228358193) (lf 1007699) (lf 109963377180726)) (node (lf 102265051635858) (lf 6241787981) (lf 3547567) (lf 102265051635858)) (node (lf 8560118005452542083208) (lf 1540282755446259734) (lf 3211591) (lf 8560118005452542083208))) (node (node (lf 22541666164743) (lf 1116994424628740264) (lf 1876069) (lf 85771570872336)) (node (lf 117108257235091) (lf 11953940561512800755716) (lf 2039929) (lf 136352864600136)) (node (lf 1288081174635429902) (lf 7449731143) (lf 3522845) (lf 1288081174635429902)) (node (lf 90673421238059478307602444) (lf 51133398294557) (lf 3293521) (lf 90673421238059478307602444))) (node (node (lf 110511187370119) (lf 4094074925) (lf 1062977070777794724) (lf 1245208)) (node (lf 47830433718291) (lf 12027664488512367419398) (lf 68726792364093) (lf 138552827412566)) (node (lf 10773348923201055662084) (lf 12396576851988690042896) (lf 3244331) (lf 10773348923201055662084)) (node (lf 16040468655) (lf 139103322218715) (lf 3375457) (lf 16040468655))) (node (node (lf 10035389090457605750796) (lf 1564735) (lf 1941613) (lf 139648446742556)) (node (lf 100615582834823) (lf 128107132035271) (lf 141304359002337) (lf 2064508)) (node (lf 10847144912193109417990) (lf 1744981) (lf 3506487) (lf 10847144912193109417990)) (node (lf 33538661834789) (lf 53332690001999) (lf 3309933) (lf 33538661834789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe62383c2890549 0xffc1cc470985aa 0x133427b470b85b6 0xe6a387c29b0e1b) (w 0x127c27b471186e6 0x1c5631685f08e27 0x14dc29085cb073d 0x100c1cf45378216)) (q (w 0x1c6605582088e2f 0x8a238dc6330b95 0x15ea38ec46f094a 0x18b4315457b8c66) (w 0x13842f0c5e10e3f 0x1c8624083c9084a 0x6ac14c816d0449 0x143c2a2855f02be))) (q (q (w 0x14283850d0a12 0x1c9607581068e47 0xc6c03b807d0105 0x4b4047811e80ef) (w 0x13dc250822680fb 0x147431b857f0107 0x4b62e685d10a36 0x2a393c4a70735)) (q (w 0x7c411347298182 0x18c2396c0f70e57 0x4b41cd472f8c66 0x1cc61b980f7082a) (w 0x1cce20d82e30745 0x1cd613080a30411 0x11aa38bc0e50e2d 0x18cc30a47378876)))) (q (q (q (w 0xe3a39cc4c50c62 0x18b42c5473b819e 0x1cf625587008b17 0x177a39fc6250b5d) (w 0x1d0e31887418c66 0x183c2544745884e 0x9dc275460f8a42 0x18342e7474789fe)) (q (w 0x18b42e145cf8bf2 0x1d063a085ca8bf3 0x15c23a4c5e70bc9 0x127c279474b8b16) (w 0xb0c1c6474d8732 0x1d4617383a28e9f 0x16223a9c28b09ed 0x13fc27547558c66))) (q (q (w 0x1d662bd85888eaf 0x1d6e33480cf0cdd 0x7560ea81d10449 0x82a161c2c30725) (w 0x33c367475d83e2 0x127422646998d32 0x1a7406786d28ebf 0x1a5c06786cc8ec3)) (q (w 0x131428e861e8ec7 0x17742da45e58bca 0x1d960d583130ac2 0x1d323b3c0c30015) (w 0x158a1a2c341068a 0x185a2b1c1ab0a2e 0x13143a6c5710c5a 0xe623b5c75d0ed3))))) (q (q (q (q (w 0x1294226476d8e26 0x1dc613c84ea8edf 0x1d6c06380c90d21 0x1d6e1f8838e8d23) (w 0x1dce1f183ef0635 0x1a0634082350d19 0x1a0411b82310d05 0x1dd631685708d03)) (q (w 0xe1c2f9860d0b8d 0x9e410b45c7889a 0x18c63aa86308eef 0x13ba216c42d09d5) (w 0x186c30c44ef88fe 0x1de626187558b1a 0x17e430b477b8552 0x1dfe26283870efb))) (q (q (w 0x105c3a8478186e6 0x17d631985f48ea3 0xe1a3c1c4d309ed 0x15840d54785894e) (w 0x1dc61f587708ac3 0xe6a3c3c77d0981 0x3f400547898e26 0x3ec005478b8202)) (q (w 0x1e3635880fb81fe 0x18ba3acc7590549 0x3543b3478f8c36 0xb0e1f782c281ab) (w 0x8921f7c06f0225 0x1d6411247678516 0x162c31547598516 0x46a3c8c2a50b17)))) (q (q (q (w 0x186c2c64793818a 0x1cfc30145578aae 0x17443b6458d8626 0x15fc28d851d0c6e) (w 0xa2c20082250afa 0x1db613482aa8e7f 0x18dc2e6c61b0b99 0x128425387530732)) (q (w 0xaa239fc4010e7e 0x186c2d347958522 0x178e17c85a78bc6 0x186c2be4797884e) (w 0x13dc112857d8c6e 0x1e6e309850c8f33 0x123a3cec0050abe 0x70e22b845b0386))) (q (q (w 0x9de13982770361 0xc4c002879b0b61 0x1e6e00c819288af 0x81a2f0c5e109c9) (w 0x184c2d8479f83e2 0x1e8e24e844a8f43 0x8923d2c4010731 0x7c411247a7894a)) (q (w 0x9d413d81b08f53 0x9d60ab844c8363 0x145213dc74309ed 0x128c22445158a2e) (w 0x14642e185f10706 0x17462f385d08a2f 0x177c21245f18afe 0x14861cc85cb0a42)))))) (q (q (q (q (q (w 0x1ea23d5c4cd09c1 0xdcc1cc47ad8516 0x1e463c884e48f5f 0x8243a5c74b0549) (w 0x17862f084248f63 0x16aa2f8c5f10451 0x147c29d45ab8bce 0x1ece02882f88a77)) (q (w 0x19a23dac2b30705 0x8e434b47b7814a 0x139424f83848473 0x146c28e862f0b92) (w 0x1228ec5730aee 0xe12286c50f0a1a 0x18bc253851b0b8a 0x98c28e84e50412))) (q (q (w 0x8ce11986968a1f 0x143a28dc04d0215 0x158c305450f8156 0x1a9c159869e8ae7) (w 0x171619284e08aef 0x15622e4c1e10551 0x147c2c045598a3e 0x147e28f85788b03)) (q (w 0xb3a2bcc79d0355 0x147410442cf8666 0x143c13180ab0942 0x157c0d5450f878a) (w 0x157e2d883128a3b 0x18ac1c1849f09c9 0x85a2d8c5190b86 0x18342d441c18382)))) (q (q (q (w 0x2ac3db45398a72 0x170e071822a8b53 0x1d9c317c4a109ed 0x142428380048f3b) (w 0x1426144822a8a0f 0x10923dbc0e5020d 0x17c41ce47b9878e 0x1eee073810a8be3)) (q (w 0x75c24b82850ae5 0xc6a2b9c4f309ee 0xa923dec3ed07c2 0xb3422d47bf8522) (w 0x1f06010800a859b 0x1f0e266828b0f21 0x4323e2c26309c5 0x128427247c7814e))) (q (q (w 0x15c431582090f93 0x68c34345198a32 0x14e629c810a8347 0x20211dc23b0d2d) (w 0xa6c398408180c6 0x18ae14487a88ae3 0x1cc6131874b040d 0x2023a5c29109ed)) (q (w 0x1cc08d407580ea 0x1f2e0f582aa8103 0xe4a3e6c4010e1d 0x98c15547cf855a) (w 0x17be31985ee8fa3 0x112a3a5c4150e95 0x1f5610587d3894a 0x1f5e24984950ec9))))) (q (q (q (q (w 0x1e4a3ecc4a308dd 0x18342f9479380d2 0x18663c786188be7 0x13343c7c4c109ca) (w 0x1f7638d86148fb7 0xdcc3efc4c10736 0x1f8e39c870c8fc3 0x1df6260877d0709)) (q (w 0xe7422685ef0b95 0x172e21d82d50566 0x122f7c0cf0721 0x59c10c45158a2a) (w 0x1f9e21d846c8fcb 0x19320e0c1c10431 0x164c2c847e983d6 0x1fae21d846e8b23))) (q (q (w 0x133427247ed85aa 0x17de30d85f68fdf 0x150a30dc3e7071d 0x133427a45438b26) (w 0x1fce266874a8fe3 0x19da3fac2910ef5 0x165a3fbc6f904d2 0x1e8615f83130f42)) (q (w 0x1d23fcc4150e19 0x3dc28440758282 0xd1620883448a13 0x12289c5130009) (w 0x1444002450b8a16 0x22e297808a800b 0x6aa288c55b0355 0x15940df41ab8aba)))) (q (q (q (w 0x7662b381d8837f 0x7ea297c56d03f5 0x160c12641fb8ade 0x156e2d68312849b) (w 0xc4a2aec5af0625 0x16d418945658b66 0xc4e2db83128acf 0xdf21a3c5b9068d)) (q (w 0x174c1d7437d8b82 0x15b62f6843c875f 0x10f22b7c5eb0879 0x1844254443d8bd2) (w 0x160e31484d88953 0x150226cc62709b1 0x18cc12645418c66 0xd1e3198346849b))) (q (q (w 0x6fa1d7c633075d 0x18b425441bf8c5a 0x76630681d88953 0x14fa045c5e70115) (w 0x164c296453f8b26 0x164e311859c8a5b 0x156a288c6230a21 0x188c21e455b8c46)) (q (w 0x151e3128546887b 0x142a2c2c6250b09 0x18940d5450b8c4a 0x1576312855c8357) (w 0x15422a4c6130a91 0x184c2cb45518c26 0x167630985a08b2f 0x12297c6130a5d))))))) (q (q (q (q (q (q (w 0x181c2b240058c0e 0x14ae2ee852a8acb 0x168a2ccc5dd0b31 0x17742df45a18bba) (w 0x144e2ee85128b47 0x15322b3c5dd0acd 0x161c29e454d8b0e 0x15562c385548a7b)) (q (w 0x14d2293c5870a4d 0x1c03b45358b0e 0x1de0ab87d4800f 0x1176273847f08b9) (w 0x11422c3c7790555 0x1dbc10345ad82ae 0x98c33e45af82ae 0x7cc2bc45b384c2))) (q (q (w 0x8240aa85b583ea 0x740b445b7841a 0x16ba00ec2190382 0x89a2d7c7750e2a) (w 0x89a2dcc28901ee 0xc6a2dfc63b0b02 0x13aa2e0c419083a 0x177624685d3838a)) (q (w 0x8222f3c29b0e59 0x17a60f884c30e9a 0xa922f5c1650431 0x181e26285ed8eaa) (w 0x9842c3460d8522 0x184e130860c8c23 0xdec311c2d70a19 0x159a312c39b073e)))) (q (q (q (w 0x1b0a313c413081a 0x16e2314c6f50566 0x1a5c355862d83e2 0x1d363bc87068c67) (w 0x86207fc0ff0015 0x9a4334475582c6 0x1774274466984c6 0x13a41c683330bbb)) (q (w 0x9a43a6476f87ce 0x8740a6844c8ef3 0xe241c180930946 0x8223eac5f90e2a) (w 0x1e163ba85f90f0a 0x1fee0b781750af1 0x1e0a3fec0dd0a19 0x28408647ff87f6))) (q (q (w 0x200e0b987e69003 0x1092402c1f70af1 0x7e411348078e86 0x1092405c0dd1013) (w 0x36c083480d87f6 0x129c113480f8132 0x1600285329023 0xaa2299c3bb1019)) (q (w 0xb94182480d8512 0x2056069838e9027 0x144a1f6c3ed0e9d 0xacc17d4817812a) (w 0x384085481980a2 0x39c3fe481b807e 0x6360c6810a81cf 0x1392041c72f0105))))) (q (q (q (q (w 0x73427a47fd89a2 0x73427c481d8396 0x15742de481f8396 0x20860f5835e8b7b) (w 0x208e2ad85fd090d 0x208a412c1b70642 0x5c2284823836e 0x20a60db8486904f)) (q (w 0x5c15e85150b35 0x20b6252846e9057 0x20be0e581c90455 0x145a418c1b509cd) (w 0x1ff2419c4810572 0x1405c483584b2 0x2e60a6821a800b 0x1f9a41bc02f08dd))) (q (q (w 0x43241cc1cd0392 0x187241dc0470152 0x131c225883d8be6 0xd0c235483f8876) (w 0xb441b4841867a 0x210e29d8620906f 0x15aa422c4c70216 0xc7415e456b8a1a)) (q (w 0x212621d8448908f 0x1142413c159104d 0xf6a425c3230652 0x14342ec8099012a) (w 0x1802426c55f0aca 0x13da427c8290ac6 0x1122428c28509aa 0x210c26448538652)))) (q (q (q (w 0x215e21d883690ab 0x1014213833b09e5 0x216e14282a490b3 0x137626e84430c1d) (w 0xa9242ec43b0c1d 0x1eea42fc2590506 0x6dc41847bb807e 0x56402381969063)) (q (w 0x218e14682a890c3 0x145e18e83210a2d 0x1212432c4d509e9 0x125a433c5670bfe) (w 0x203c2bc48698c16 0x15e2435c83b1036 0x96442d486d84ce 0x78c0f3856090b7))) (q (q (w 0x21c613c821a90df 0xa3c154487381a6 0x109c2d382fa90eb 0x21de2c8885a8b4f) (w 0x21e62c4872f09ed 0x10a243dc5910549 0x21e415245e38bc6 0x21f6428876490f3)) (q (w 0xe0a43fc123075d 0x15ec041488186ea 0x220e16883a28107 0x201c386488581b2) (w 0x203c41d850c900f 0x13342f0481b9036 0x17ee2c085fa910f 0x1e461e682690f21)))))) (q (q (q (q (q (w 0x222620283fb0acd 0x10a23cec72f0f39 0xf34212488b86b6 0x1f5412985b0911b) (w 0x1f56171831a8b63 0x1e46266828b0f21 0x223e2c4857b044d 0x20a2c5c58b0555)) (q (w 0x30c1c840838516 0x10943a184f29123 0x224e26684f28e87 0x161a0f2c1e510c5) (w 0x1794212486384ce 0x225e2f28428912b 0x112244cc8390551 0x109a44dc2b10902))) (q (q (w 0xc416f48419082 0xa1c0bb8224913b 0x39c0bc8228913f 0x22862b0851d0a26) (w 0x228e19d833708d5 0x180c24c48419082 0x229630b84c48c07 0x229e15d80a90711)) (q (w 0x1212454c49f0f1d 0xa92455c5110bfa 0x36411648ad8516 0x22c61b9877c915f) (w 0xe4a215c42b0859 0x114c2ee442d87ce 0xacc2d888a488a7 0x22ce24f839a8b63)))) (q (q (q (w 0x1d0621287410735 0x18e06280630235 0x46a45ac0f70e21 0xafa45bc1150066) (w 0x5a245cc5070b2a 0xcfc17048bb8382 0x1f663ec8708917b 0x130245fc403084d)) (q (w 0x9ec21248c18c2a 0x37c074851484f7 0x157c18986251187 0xd161a28346918b) (w 0xe321a3c5cf08dd 0x10ec22545cf858e 0xfe41bc8740918f 0x20c415548c98772))) (q (q (w 0x1ce427a483184ce 0x5dc40248cb899a 0x201611582271016 0xeae1d283ab0709) (w 0x1312466c0eb0739 0x15ec30a48cf8fba 0x89c469c4c511a3 0x235e0f8820891ab)) (q (w 0x23661c6801f071d 0x4b246dc5f90705 0x1ee246ec4010516 0xb241c947b98802) (w 0x233c1ce48df81a2 0x238e13182a491c3 0x239620d83630865 0x236e26288db0c2d))))) (q (q (q (q (w 0x1132473c0b10411 0xe4241ec4c7107a 0xb1c22f48e9858e 0x15d42f9844c91d7) (w 0x17ce44782a48aeb 0x13d2447c1eb0551 0xccc24648ed8516 0x23c603d813e91df)) (q (w 0x89a174c2e90745 0x1cfa479c1f10516 0x5cc284473f82e6 0x235625088d491eb) (w 0x13aa47bc0c90eb5 0x234c39648f9825e 0xda4162830491a7 0x23f60f5877a91f7))) (q (q (w 0x1ce43a948ff8512 0xb1c1c94901899a 0xc6a482c0cf1207 0xba23a8c7330ea2) (w 0x1d42174c41b0202 0x17c08082e711f6 0x241e20b83b291f7 0xeca484c28b0545)) (q (w 0xd3427d490b8832 0x3ac479434d8696 0x7160e2848e89f7 0x72247c26309cd) (w 0x3241c7401d80e6 0x131412985ec921b 0x17c1a583048bdb 0x1092487c1010746)))) (q (q (q (w 0xa2c30349118806 0x245613082a49227 0x161a48bc0bf11d1 0xed444a491984c6) (w 0xf9c27f84e89237 0x247e0678218923b 0x24860b280bd0431 0xa8a00ec01d022d)) (q (w 0x168c2a9424b8496 0x8bc2f5492386c2 0x249e3938228924b 0xc4a494c37311c1) (w 0x5ea495c329074a 0x24b6235846f03a6 0x24be04f80b30a29 0xc6a483c3df120d))) (q (q (w 0x89a1b1c36306d2 0x16d410449318e4e 0xdcc07287de8b6b 0x1d3e1f2874e8fbf) (w 0x9b410381bb09cd 0xe72499c71f0eea 0x160438d82290062 0x24d607c86210c2a)) (q (w 0x233c1cd87390e25 0x41a467c4150522 0xdcc2e5485590aa 0xf3413485e08b97) (w 0x24e61348606926f 0x1d5611780cb0ea9 0x210e26288430219 0x1832467c0e5119d)))))))) (q (q (q (q (q (q (q (w 0xf9c39d493b84a6 0x24fe19282f4927b 0x13ca1bec56506f9 0x138a4a0c4cd0802) (w 0xbbc2114943890a 0x13be12984ee928b 0x81a3e7c0930f9d 0x1cc08947698ed2)) (q (w 0xd2e1a58438928f 0x1e924a4c31f07b5 0x1e9642c8337093e 0x2482441c88308dd) (w 0xf3c4194921846e 0x1dbe27f876e9067 0xc4a28bc31f0a2d 0x9d24a5c3b70786))) (q (q (w 0x28440b42758876 0x9e41f884ea8143 0x18163028498902f 0x88428a856d0c1d) (w 0x1c3416b82d501e2 0x1c6c39783990736 0x21a62b188688443 0x249e2bd871b124d)) (q (w 0x25361c3892f1295 0xb541bd80df0739 0x15d62ba820a929f 0x7340e587a708d9) (w 0x254616a846a8f4f 0x3ac08449538876 0x42c042882a92ab 0x37c1cd4957821a)))) (q (q (q (w 0x256e16d845692b3 0x8a24aec2d50739 0xe0a0fcc0f103f2 0x1c7c2fc83cf0b8a) (w 0x139400b886c92bf 0x1c7c2fc83850706 0x141c29880b490db 0x1ebc19c82f892c3)) (q (w 0x6cc0b047af85a6 0x130c493861492c7 0x22ec48f496581d6 0x100c37048bb819e) (w 0x6ec24349678812 0x25a6251844d0892 0x25821a5c34b0869 0x25ae07580f101f2))) (q (q (w 0xe8a4b6c26709c9 0x8aa4b7c033006a 0x13ca4b8c29b01ee 0xe6a4b9c4d30816) (w 0x13d24bac0e5081a 0x1694170497791aa 0xa405489798a2a 0x2334407810b020e)) (q (w 0x188430a853b0e36 0x25ee0728373098e 0xc6a38cc1f30e31 0x13a21b3c36b06ce) (w 0x42a1b5c5dd0916 0xc7c212497d81ca 0xd543b2497f884e 0x1740c181a09303))))) (q (q (q (q (w 0x261624986f69307 0x1ec24c3c0d90735 0x262614884090c5e 0x25244c5c5650bb1) (w 0x4fc0158514931b 0x2b4092809b027a 0x4f4015813e815b 0x252404f892f023a)) (q (w 0x156c29e85d5015a 0x109c4bf833b0626 0x1d242c48541084a 0x1c3427c82a50b1e) (w 0x102427b84d50ffe 0x18ea015c9890522 0x2b6148802b10f6 0x15c08ec5070a45))) (q (q (w 0x57c289854a827b 0x14742a8817a8a47 0x14f620884f882f7 0x21ba2a0c33708ad) (w 0x163e15282ab0502 0xf5e2ad85d507ad 0x81c10480150a45 0x104416983988a47)) (q (w 0xb5c497856c90f7 0x8bc10a494985aa 0x263e04289609313 0x26461ff83f90abd) (w 0x17ca24bc1cd092d 0x98447349938512 0x2656157845691cf 0x265e16480cd0725)))) (q (q (q (w 0x26660f880eb044d 0x266e2af859d05c1 0x267608c808d0235 0x170a4cfc1730f51) (w 0x2ac08445c382e6 0x25960b989649343 0x268e11484a71199 0x8624d2c0f10735)) (q (w 0x23c00549a78462 0x23741cf408f803e 0x8c445d49a98802 0x18542c0879c9177) (w 0x26ae262879d8c42 0x160407588111199 0x204630a871b0c42 0x1fac4d6c3970455))) (q (q (w 0x6e40de844a935f 0x1cbc38987089363 0x20b43b347138e36 0x17d4310858102e6) (w 0xb543ec482d8c2a 0x47608e80548fb3 0x13824d9c1b90b0d 0x25924dac4cf077a)) (q (w 0x18842c08173135e 0x26aa4b2c6150bea 0x1fec0c849af87ee 0x22be13f88ae936f) (w 0x20b43ce85811359 0x26b60b9828b0c42 0x1f6638d85f50fb1 0x138a01cc03905d5)))))) (q (q (q (q (q (w 0x33c10b49b9899a 0x1c9c2df84f89377 0x1004075828b11ba 0x1c9c2348798937b) (w 0x26f420088dd1352 0x1f5a3ccc0eb0516 0x128c4a849a98772 0x18dc2e685f70e12)) (q (w 0x16fa2fbc4011282 0x1c3c09685bf8e4e 0x81a4a8c0eb1283 0x155c0cb49bd82ae) (w 0x25c45045578556 0x7cc10349bf814e 0x101424984f29383 0x270e42b851289e7))) (q (q (w 0x220615983bd1101 0xb541bc840b0731 0x271e2348192938b 0x11321b0c5bd06c1) (w 0x1faa2dec1590576 0x11324e4c17505ba 0x1042b549cb802a 0x21922b5c1ed0092)) (q (w 0x14417d49cd850a 0x27461b68432939f 0x274e26783a509c1 0x2756268825d09c5) (w 0x3ac01480271345 0x275e01885149347 0x276614782850ac1 0x105407b80831181)))) (q (q (q (w 0x23061b9895e8107 0x11b24edc33f0625 0xcec3b249dd893a 0x3dc39385b893bf) (w 0xf2444547278806 0xa8c0c587a89117 0x73c0eb846c93c3 0xfc074810893c7)) (q (w 0x279e018819493cb 0x27624f4c2e10052 0x263a4f5c58704ca 0x1f841cc89ed805e) (w 0x131c30a871b06e6 0x3c0ac819693df 0x27ce072885493e3 0x73c12081b90ac1))) (q (q (w 0x161c0ca81970a26 0x27d608280e90ef6 0x26ce0c889b302c1 0x230c28a82dd0739) (w 0x654012892893ef 0x18842ac817505ba 0x276429e4175898e 0x27e615f87a10b32)) (q (w 0x7ec12482430545 0xe0c495844883f7 0xcf41d6855f0572 0xdcc4fa8711073a) (w 0x1c542fc86210ab2 0x131c30a871b0c2e 0x7ec30780990152 0xdcc4fb85130a1a))))) (q (q (q (q (w 0x185438d86210b22 0x5d404c80a9098e 0x214c1c141758876 0xcfc24c42438572) (w 0x20fc0c587e70fd6 0x20e4300860b1052 0xc4c20588508893 0x62c3f384930ac2)) (q (w 0x18042248829107e 0x78c0f389f70a26 0x924152440b9392 0x158426882590c1e) (w 0x26405483730a26 0x6440a987d68493 0xcfc44941538fce 0x15942ec83d88c17))) (q (q (w 0x176618883d88acb 0x79c0f182490815 0x10ec4e4824302ea 0x18842c881fd06e6) (w 0x1c6c30b87150bf2 0x131c30a872f0bea 0x5d64f980990152 0x14541ce803f13cd)) (q (w 0x9c4150440b9186 0xcf44f44271839e 0x27d41b98711073a 0x15641b9840b0b4a) (w 0x131c30a871b0c42 0x42a414c0990152 0x214e0748839807e 0x1274221825909c5)))) (q (q (q (w 0x5fc124851d0326 0x3a4286850b0a9e 0x79c04c80a9020a 0xef441a410583c6) (w 0x1e3a124c55f0a3a 0x2132221c3bd099e 0x1ed416b8517074a 0x185c2fc83731032)) (q (w 0xcf4054861f0b56 0x64c13c80b89257 0xfc01886790dfe 0xe7419e892b12f2) (w 0x18842ac837301ca 0x24c26386150e36 0x2943ef80990152 0x27d205cc9f302ea))) (q (q (w 0x15642c88615020a 0x264054871f0c42 0xc4a082c4c70c2e 0xdcc414840b1102) (w 0x1c6c2fc86210ab2 0x20cc04c80a90c2a 0x1432414c4c70c2e 0x78c12488399072)) (q (w 0xe7419e882903ce 0xdcc05c8833020a 0x185c38f86210a76 0x2a426386150e36) (w 0x27cc0ba87df0132 0xcdc1db855e8173 0x109c1cc897f084a 0x145c44b410586e6))))))) (q (q (q (q (q (q (w 0x4141ff89911296 0x1c6c07488c30a1a 0xb6c4ba831282eb 0x27dc12180e5073a) (w 0x1c542fc83730876 0x131c30a871b0c2e 0xc4c44082e08493 0x233c34548298b4a)) (q (w 0x9e613c83eb0eae 0x138a414c5151051 0xa44be48818906 0x9e434488331052) (w 0x394388839d067a 0x14ec1b986850492 0x1c6c30b85f90c42 0x26405484c70c2a))) (q (q (w 0x2e44f980a50cce 0xc4c15c83828173 0xffc1fc85151296 0x42c388839d0052) (w 0x2a404c80b902ea 0x188429d837313e6 0x185438d86170bf2 0x2e6263861f0e92)) (q (w 0x266c0b981f908ad 0xc8c15982bb1346 0xe141c389550756 0x17e4310853b0b02) (w 0xdcc466833d0c2e 0x185438d80eb0e22 0xa2c3024175898e 0x2594401850d050e)))) (q (q (q (w 0x92630a85f51392 0x206449585171051 0x16ac30b85f912f2 0x264054833d0c3e) (w 0x2a404c82490f76 0xcf4310853b02ea 0x3ac3888373119a 0x5d626386150e36)) (q (w 0x25b4124c2871009 0x9e40fb868910da 0xe941d686850c1e 0x90c28683131322) (w 0x1c5421d82dd13ee 0xdcc466833d0e3e 0x26405480eb0e22 0x1c6c39280a50cce))) (q (q (w 0x14ec30b85f90c2a 0x5d426386210b02 0x9e434445178172 0x252c18986851066) (w 0x14544bc87b5074a 0x1c441b988cd067a 0x199c04c80a901d6 0x185438d8725014a)) (q (w 0x188429d86170bf2 0x145c05c8175098e 0x5d416b897a82eb 0x2334388833d0a2e) (w 0x185438d80b901d6 0x5fa05cc373098e 0x5d60c981970392 0xe7413cc0310325))))) (q (q (q (q (w 0xf6228bc0e9007e 0x13444a146058baa 0xef42ad87650bfa 0x134626884e28bfb) (w 0x5840ca81a502fd 0xc4a0b0c17512c6 0x230c45c87b30672 0x18121cbc39701be)) (q (w 0xe5a2fec55b0bfa 0x27941c283231076 0x1f7c1d586210a76 0xe1c05c861f0b56) (w 0x131c30b85f906e6 0x258c28b439790aa 0xeae2a6840b0a2a 0xa0c15282450275))) (q (q (w 0x1ee0f1886f00f6 0x119c09dc4d90c1d 0x1dec4d981fb0482 0x25e42a5807b0b0e) (w 0xfc02685290a26 0xc7c4e7897d1036 0x14ec2c88313079e 0xe7430f85ab0a86)) (q (w 0x1c6c05480990756 0x131c31085590c2a 0x9161c0837303fa 0x1eec02885c312f1) (w 0x1054122897d0512 0xcf429d8581074a 0x26407287df073a 0x185438d83970152)))) (q (q (q (w 0xdcc05c84c70c42 0x153c2a58160848b 0x160a205c50b0a26 0x119c3fd860f1062) (w 0x1dec4d981fb0482 0x150c2c8807b0b0e 0x14a402689750e3e 0x15641d586171036)) (q (w 0xfc4bc85130a96 0xdcc30a871b073a 0x1440fe80990152 0x131c310853b12fa) (w 0x14401f897911ea 0x2e4122841512fa 0x2a4310853b0b02 0xe7419e83970132))) (q (q (w 0x131c30a871b01ca 0x652026c7df06e6 0x22e203dc19312c6 0x1a1a05cc01305e2) (w 0x12dc37d404d809a 0x27ac3bd42458976 0xeae428839790de 0x13e228bc0b90219)) (q (w 0xcfc3b2452988d2 0xb6c3b245c39126 0x1ece05586968d0b 0x1eca3ddc2530e0d) (w 0x412026c9f3009a 0xcdc21347b38a1a 0x8323fdc94b0fbf 0x276a401c25f02b6)))))) (q (q (q (q (q (w 0x276427b84f9074e 0x200c46188058a26 0x37c19180ab0576 0x75c2e1481981d2) (w 0x1d2a2e1c8930fc6 0x185440dc3a70e5e 0x159c1d54829898e 0x220613388809077)) (q (w 0x18162ad883b0c09 0x181419f82910a79 0x22442e82e08a7b 0xc4c2af85150b3a) (w 0x1cbc44984cd067e 0x1cbc414853d005e 0x1c6c1cc83850646 0xacc15d87e10c2a))) (q (q (w 0x131c30b85f9070e 0x13fc3b8453d86e6 0x199432786630b3b 0x7ea302c6510cb2) (w 0x22428985150892 0x7ee2fa843b0c1e 0x5fc0d481a504e1 0x5d402a81eb0322)) (q (w 0x16142aa8527088a 0x2242cf85a50c1e 0xbc0fd897905c2 0x6a6026865e834b) (w 0x126441f818b0fcd 0x12dc355418b9046 0xa82138c70103f7 0x22d4138444990de)))) (q (q (q (w 0x185438d853d0a4f 0x12dc375453d898e 0xb84231860e8b0b 0x1cbc18883a712e6) (w 0x118c1d583d888c7 0x16642cb85930bae 0x22e415f80890b2a 0xe6401783230e5e)) (q (w 0x15440b045938e36 0x16962ad855f0a8a 0xb4c17882d51036 0xe6401783230b26) (w 0x1ebc2af45938e36 0x143405c88b9074e 0x15642c980f10ea6 0x187c2d5872f0c42))) (q (q (w 0x1c6c1cc802f0646 0x1f841b984c70c2a 0xb5411081608b27 0x153426687a105e2) (w 0x266a110c3130aaa 0xad40098019138e 0xef4449833f0442 0x31c11887768443)) (q (w 0x183c111807a8a9b 0x15142aa816080f7 0x1a120b0c43d0ada 0x1474297817f08c6) (w 0x13e221ec1ab0a9e 0x10f414589ad117a 0x21440f3886f0b42 0x640cb81930392))))) (q (q (q (q (w 0x164c00182b50026 0xc8c39786210ab2 0x185438d8399005e 0x8843f08373098e) (w 0xc8c39786210ab2 0x185438d8399005e 0xe3f08373098e 0x58430783a70b49)) (q (w 0x1ea044c40b0112 0x1ee2b6854b074e 0x131c30a871b0a4d 0x9642fe40038006) (w 0x22e20b0c3bd0eca 0x2e416a81730f36 0xad416984568443 0xe140018386887b))) (q (q (w 0xdcc26386170bf2 0x144c03d40038a7a 0xdcc15a843d0a2a 0xbc07882210172) (w 0x1454402407b8646 0x78c3ef87648443 0x5bc3b2446390a2 0x79c231452785b6)) (q (w 0x149c4d8858688c7 0x18842ac843b02a6 0x18542fa86170e2a 0x266a0a9c3b7098e) (w 0x118c0a9852f8fbe 0x187c3a4872f10a2 0x185438d8399005e 0xedc3f08373098e)))) (q (q (q (w 0x62a0a9c2b30646 0x78c2b3899b0c12 0x19fc2a686b08317 0x14f619b88be88c7) (w 0x91c125418b8316 0x14f42b381a509b2 0x62e01785f50316 0x16440c580f10f65)) (q (w 0x187c3a486210ab2 0x1c6c1cc802f0646 0x1f841b984c70c2a 0xaec1e383c5076e) (w 0x54e02681530566 0xb4c178807b0111 0x1c6c1b98709056a 0x65a03dc02f0646))) (q (q (w 0x4c00c88bf1042 0xc8c2ad87a10b76 0x62e29e8089876e 0x62a0d2c4b30ded) (w 0x18842ac815300f6 0x1c6c1cc861f0e92 0x1f841b984c70c2a 0x17e41c283870006)) (q (w 0xe1b984c70c2e 0x2bc1df83d108ad 0x3c00a819680f7 0x5d4148852882a7) (w 0x78c0f3851d0aa2 0x3c00a81530326 0x1674335418b805e 0x118c25b824b8d4a))))))))) (q (q (q (q (q (q (q (q (w 0x1c1222bc4db0c0a 0x58226cc6af096e 0x91416d84670b7a 0xd8417d4161879e) (w 0x584355436185a6 0x78c0f3845709b2 0x3c00a81530326 0x1c54310855913de)) (q (w 0x1c6c1cc86170e3e 0x5861b984c70c2a 0x21bc0ca807f00a9 0x4fc146828302fe) (w 0xcdc1a082d305b6 0x144c292854f00f6 0x2bc09481250a16 0x150c2ac808502c2))) (q (q (w 0xe6401786210a5a 0xdcc26386150e36 0x118c33240558fc2 0xc4a03fc4d903f6) (w 0x97c1064125855e 0xa7c3174129829e 0x64105820d032e 0x74c28e41618026)) (q (w 0x13e4102825f0322 0x144c43782910546 0xd06059809f0a1a 0x4a419181610441) (w 0x97c4844161870e 0x1434289851d10de 0x263c28983aa8443 0x2144042802f0316)))) (q (q (q (w 0x15640268003116a 0x1c6c1cc872f0c42 0x1f841b984c70c2a 0x53c0da820c8317) (w 0xeac40f851c8757 0xcfc26983128757 0x2e222bc4f909ee 0x8340cb84a51362)) (q (w 0xa7428e814f0416 0x2e642883ab08ae 0x78c14f856308ad 0x134c19f8564853b) (w 0x6521d5c4f709f2 0xafc17882d502fe 0x276428e85990aa2 0x239c14e83ab051e))) (q (q (w 0x10f414a8782853b 0x55c0a788b90e46 0x16040f880f10eba 0xbc39786210a3e) (w 0x1f8430a871b0732 0xdcc1c283870646 0xa5626386170bf2 0x183a15fc8510681)) (q (w 0xabc21e894909a6 0xd0604f83730566 0x21443d6816d0441 0xbc31085810b22) (w 0x1f841b9871b0732 0x2cc26386150e5e 0x102a110c18b013e 0x121a159c0170566))))) (q (q (q (q (w 0x55c03b820d037a 0x1d740aa82948817 0x147c2ac80b8852b 0xc8c39787150c42) (w 0x185c2fc8385070e 0xe6401785150a1a 0xdcc26386150e36 0xb540ba40b98fc2)) (q (w 0x7d405c446385e2 0x147c0ab82bb0416 0x17e41b983870c42 0xa7226cc4c70c2e) (w 0xe64017855910a2 0xe1c19187e10e36 0x185c2fc8373070a 0x147c10486150e5e))) (q (q (w 0x170a14ec4c70c42 0x82414e83bd04ba 0x55c0a780b903ea 0xe64310851f02aa) (w 0xe141c383230e36 0x1cbc30b85f906e6 0x58214ec4c70c2a 0xa740b0c20b03ea)) (q (w 0x1cbc310851f0ab2 0x185438d8399005e 0x17e41b983850fc2 0xafa14ec4c70c2e) (w 0x15642c8829d005e 0xdcc38d83990c42 0x131c30a872f0fc2 0x188428f8294853b)))) (q (q (q (w 0x62c14e8221098e 0x149c2a881748443 0x1e8214ac1930a3a 0x13da14ec70b0e12) (w 0x13e2120c4d50482 0x207c0ca89d903a6 0x266c2b3876505e2 0x90612083c3076e)) (q (w 0x90419f82d313f1 0x2e40fa8209053a 0x147c2ac8155029e 0x1c6c1cc802f0c42) (w 0xf0c1db83870fc2 0x17e41b9838509b2 0x130430a872f0c2e 0x147c2ac838502c2))) (q (q (w 0x1cbc30b85f90c42 0x185438d8399005e 0x2e63f083730982 0x2e449787fb0849) (w 0xe64017861f0e92 0xdcc26086150e36 0x2e6110818b0fc2 0x1474437828d0545)) (q (w 0x183c0f981ff02c3 0xb5421e856f074e 0x55c28685131172 0xbc191837302aa) (w 0x118c08e81968317 0x14742a7886f03ca 0xbc286850b0a26 0xc441d488f083ff)))))) (q (q (q (q (q (w 0x7ac14f82950a56 0x64c0cb81c910de 0x8340f981ff0026 0xc8c094818b0416) (w 0x150c2ac8591005e 0xe141c386210a3e 0x1c6c1cc86170bf2 0x1f841b984c70c2a)) (q (w 0xb542b3856e8317 0x159c09d422185a6 0x62a09dc2d30442 0x13400187e101de) (w 0x144c28681608317 0x584141824c82c3 0x2cc04f83a70752 0x9061028203029e))) (q (q (w 0x183c12a83a70b05 0xef42af4295840e 0x6fc0b0429d879e 0x144c0f9820110de) (w 0x6fe12e89c082c3 0xa7e141828d0a39 0x1e40e8811d0329 0x95c091851d027e)) (q (w 0x1e6286829f0542 0x47616a82f10565 0xa8c18f818f05f5 0x814120829f07b2) (w 0x24bc2ed80b1029e 0xa340bf41238702 0x80443781910546 0x48c14a813f83e6)))) (q (q (q (w 0x252416a892f06e6 0x81414f82a48247 0x2cc0bfc50d029e 0x17620c7c02f010a) (w 0x8042c34195861e 0x6460c884670c1e 0xa7c12a81f30499 0xea40c881e710de)) (q (w 0x746289850d074e 0x97c12a886f136d 0xcac1948161040e 0x25e428981d107b2) (w 0xdcc091818f032a 0x15642c886150c2e 0x187c2d586210a3e 0x144c28680b10982))) (q (q (w 0x142c2a7892f0bb6 0x48e042802f0166 0x121415184d110dd 0x4fc103418f853e) (w 0xc4c16d818f029e 0x48c1318443079e 0x188428f85590b22 0x143426086170e3e)) (q (w 0x153c49786010a26 0x21401780b30a16 0x98c12f84868247 0x55c2d685af1096) (w 0x185c38a83810246 0xbc49786010982 0xa7c26b84488247 0x80c102860f087a))))) (q (q (q (q (w 0x25241578463029e 0x153c289850d06e6 0x5fa0a7c0b30a16 0x9540ff417f810a) (w 0x584103818f84be 0x22e4192832702fe 0xbc04280b3029e 0x4fc4378190829f)) (q (w 0x63c10384a103e6 0x48c1c1814f02ae 0x15642c8861506e6 0x185c2fc86210a3e) (w 0x142c2a785130982 0x134042802f0166 0x1c6c1cc818b0172 0x1f841b984c10c2a))) (q (q (w 0x7ac18f89228247 0x540a982fb02ea 0xe0c03d89ef001e 0xdcc16982d5023a) (w 0x21bc12b82a4823b 0x144c2868079053e 0x79c132858680f3 0x164404289ef00f2)) (q (w 0xbc31085430ab2 0x130430a871b0732 0xfba03cc7e106e6 0x19443478641028e) (w 0xe0c0f580550d26 0x47403c801702a6 0x36404980b9009a 0x18842ac818b010a)))) (q (q (q (w 0x187c2d586170bf2 0x185438d8399005e 0x48c3f083730982 0x1e6092838280ab) (w 0x15408ec0f70fc1 0x110c267887e80ab 0x109a091c3d306e6 0xbc1b9894d05de)) (q (w 0x25141c1412585a6 0x187c3a48373024a 0x1f841cc86170bf2 0xdcc26386150e36) (w 0x15643ef8088824b 0xe6430f87490c42 0xdcc26386150e36 0x1d240824089824a))) (q (q (w 0x214059850d0c3e 0x185438d8399005e 0x4163f08373098e 0xbc04280b30f65) (w 0x1f8409fc3730732 0x187c3a486150e36 0x17e41b98089070e 0x108a044c4c70c2e)) (q (w 0x21405988b9063a 0x1d2404483850706 0xbc30b85f90c3e 0x131c30a871b0732) (w 0x15409287e106e6 0x183c123858e8113 0xb4c09d82210ace 0x1fc11181730a5e))))))) (q (q (q (q (q (q (w 0x1d240c983990d2e 0x542c885590e36 0x185430f8001001e 0x13143f089ef0c42) (w 0xedc05c804d06e6 0x1541e383c50786 0x27b203fc0890006 0x1c6c1c18399002e)) (q (w 0x1f8430b86150bf2 0x2252044c3730982 0x102a03fc05500fe 0xaec0fa85150c02) (w 0xe1c10583c3078a 0xbc0828157070a 0x185438d83990fc2 0x15438a86210a3e))) (q (q (w 0xdcc26386170bf2 0x1f7c41140b980fe 0xf1c4f789f1104e 0x15402683b70786) (w 0x156405c800300fe 0x1d2430b87150c42 0x185438d83990c3e 0x152082c373098e)) (q (w 0x1502082c105112a 0x22421182bb0246 0x4141e288330706 0x1c6c3a48399005e) (w 0x185430f80850bf2 0xdcc26387e10c2e 0xc03f8055009a 0x13fc37340038172)))) (q (q (q (w 0xabc16b843c809b 0xe7407a892e80ab 0xdcc15780550626 0x1fe209840d013e) (w 0x3d41ce802904f1 0x9c420a80028113 0x22e078808a8173 0x18840f885810b71)) (q (w 0x1fc3d04105898e 0x10c17b41238166 0x27403d404385ae 0x3c6078880880f7) (w 0x1c02092c00f05f5 0x16042848173034a 0x2e420a84c70c42 0xc7c09240038006))) (q (q (w 0xe0c480028173 0x1d92092c2870ac1 0x1ec1c3413b8526 0x13a41b4848c829f) (w 0x54e27f87470862 0x194a0b0c5850d49 0x12dc380417f896e 0xae44fb83128317)) (q (w 0x229c1c283830132 0x1c6c3da897b06e6 0x131c30b86150bf2 0x2ac3be418f86e6) (w 0x64e34e86650323 0x24bc0e8c1f11269 0x80606c811483ff 0x59410e825308b9))))) (q (q (q (q (w 0x63e206818e8407 0x88634680ab0ca5 0x14320ffc37303fd 0x264073810b1346) (w 0x160411081ff0ca2 0x185438d86210a76 0x88e418856081cf 0xc744c880e70625)) (q (w 0x225c00b83f907fe 0x17e41b983831162 0x88a073c4c10c2e 0x20dc4964223906a) (w 0x161c0e582a48483 0x123c35742238446 0xa41ce42478d1a 0x264461810b0a2a))) (q (q (w 0x80c353424d86e6 0x11ec22d42038d5e 0x9e637986c102ca 0x6a214ac4a1040d) (w 0xc4a150c231045e 0x14ec44b824d063a 0x5c30a871b0c42 0x130430b85f90706)) (q (w 0x198a159c8b106e6 0xa2407880b50ef2 0xc4c29a824d0ca6 0x17e41c180170826) (w 0x18842c0853b0c2e 0x130430a871b03fa 0x25e215fc8b106e6 0x268c178886d0492)))) (q (q (q (w 0x25b441a85f90706 0x42c1b9839d0e3e 0xafe20682be8493 0x1de429a80f10169) (w 0x1912178c3130512 0x144c111430f80da 0x2144b580f904d2 0x16440fe833d073a)) (q (w 0x185438d871f0c42 0x185c2fc8383002e 0x88e45883730982 0xc428882870455) (w 0x2d605a89610a62 0x110423385630ad9 0x3c40fc84a9050e 0x25ac1ce80b5010e))) (q (q (w 0x274c221896d04d2 0x88c043c2f1075a 0x16040fe88350d56 0x185438d871f0c42) (w 0x185c2fc8383002e 0x40c45883730982 0x3c44eb839c816b 0xc4c14480f70a12)) (q (w 0x88e209840d03f3 0x160415f80b50d5e 0x5c30a871b0c42 0x130430b85f90706) (w 0x16e205ac8b106e6 0x9e4178c8c10942 0xab438f80930406 0x17e41c182af0572)))))) (q (q (q (q (q (w 0xbc4341420386e6 0xc05a82030d12 0x130430b86210b02 0xeb412440b59162) (w 0x104c04341f983f2 0xafc0818681010f 0x18842c081fd0006 0xe0c00b86150e36)) (q (w 0x2d445883730bf2 0x130430b871f106a 0x594129821a816b 0xbc435384e70d06) (w 0xc05a82b9064a 0x18842c088b10126 0x185c2fc83830e3e 0x2d637f83730982))) (q (q (w 0x117c23584730d51 0x48c353833d0686 0x1274103814d088e 0x11fc27284430942) (w 0x1a0c346824704c6 0x1c7c310851f0006 0xe1430a85f50e36 0x185c2fc8383055a)) (q (w 0x48e1b980b50982 0x24cc10384470a45 0x7440f8848f04c6 0x1c7c310851f013e) (w 0x185c2fc8383070a 0x3ac0fc420386e6 0x5c32884130132 0xdcc2fc83850706)))) (q (q (q (w 0x26408180868133 0x160400181230406 0x185438d86210a76 0x17e41c28383002e) (w 0x185c38f883506e6 0x91a043c0b50982 0x1604043832505e2 0x17e41c1871f0c42)) (q (w 0xdcc05a84c10c2e 0x148c0d982a2810f 0x119c0be4099840e 0x95412f85608247) (w 0x1abc316869a82fb 0x13043108581010e 0x9341894087816a 0x7e60018686816b))) (q (q (w 0x21e38084b7010d 0x80e32c80ab0d25 0x88a123c0931161 0x1c6c1c182b9002e) (w 0xe1431085810c2a 0xdcc26386170bf2 0xfe415942498ca6 0xcf40c7424d87fe)) (q (w 0x21c125818f919a 0xe1405286150e36 0xdcc26386170bf2 0x1ac213cc249049a) (w 0x185438d8279031e 0x63e1248373098e 0x19cc124c16510e1 0x1dc433c42798dc6))))) (q (q (q (q (w 0xe14049827909fe 0xdcc26386170bf2 0xe14052824d010e 0xdcc26386170bf2) (w 0x1bd4124867e849b 0xe1404980a5049a 0x197c26386170bf2 0x6a40438373031e)) (q (w 0x92625b8664831f 0x2943bb84b70cfd 0x185c2fc83850126 0x63c1508249098e) (w 0x88a0c7c08706e6 0x188430a85810e36 0xdcc3418249898e 0xb44470424d8006))) (q (q (w 0x45c21780d9060a 0x15dc039808102a6 0xab41b981610d62 0x24c1248161846e) (w 0x100c04383f706e6 0x10fc15c82bb049a 0x1132124c8b1031e 0x92446d424d8876)) (q (w 0x91c2f5424986e6 0xc34186810d4e 0x8dc2f5427983fa 0xafe129874c8567) (w 0x24c0fc8237042e 0x131c30b85f9070a 0x63c1b9824904f2 0xc25b868a8493)))) (q (q (q (w 0xe0c00e862884f3 0xa841b989250f0e 0x1d5425b878d048e 0x63c124821f04f2) (w 0x193c0588650803b 0x2ac32d418f8b52 0x1eec3ab42478d2a 0xfac11086210b22)) (q (w 0x64c0738203031e 0x131c30b85f9070a 0x39e0438373003a 0x19ac0a183eb0869) (w 0x1a3435280b109fe 0x185c2fc838507ee 0x39c1b9801d098e 0x1a5a043c403010e))) (q (q (w 0x1604043862d003a 0x1ac2043c4c70c42 0x1a7431085810c5a 0x21e043801d098e) (w 0xfac073c1b109d5 0x6c625b8086831f 0x50c040807f0d85 0x2c433f89670dd6)) (q (w 0x1c6c1c283830126 0x131c30b86150bf2 0x1a2c0c9869d046a 0xe5400e80870362) (w 0x2d200ec00306e6 0x1854054853b0e36 0xe9426389f30c42 0x194c03fc413003a)))))))) (q (q (q (q (q (q (q (w 0x2a44d18514810f 0x3dc392810b101e 0x18542c0853b0e36 0x21c32f84c70c42) (w 0xe941e784130626 0x1fa043c6ff003a 0x21c329824b07a2 0xafc275407f803a)) (q (w 0x741da8403009a 0x2a615f8756809b 0x100c043804d00fd 0x7941338560809b) (w 0x16441e786270c0e 0x1b9a03fc4c70c42 0x96430340878806 0x51c31f828900fe))) (q (q (w 0xd8205ac3d30286 0xe9415a8781001e 0x187c2d5801d079e 0x1af40c9c929098e) (w 0x16e411181f700fe 0x188430a85810e36 0x31c0408289098e 0x7e411b80f706e6)) (q (w 0xf3c35580b50806 0x6c600e804d010e 0x18fc0c989d10cd9 0x16e411181f700fe) (w 0x188430a85810e36 0x2d40d88289098e 0xf4c1e786ab01ee 0x741da83f706e6)))) (q (q (q (w 0x1fe043804d0806 0x5342e581530d3d 0x2d62f582190d4e 0x66c18d81dd0699) (w 0x54e48581810662 0x84c03e800b0862 0x43e05e80cb021e 0x3d421d807b0b8d)) (q (w 0x2d43538161029a 0x104c1b985eb0432 0x1aa412580030d06 0xfdc00e83b50966) (w 0x10dc02e8152816b 0x84c087800b023e 0x9dc05a80bd0196 0x1d5c09084e904e6))) (q (q (w 0x1a04357824b09fe 0xed41fb80030d06 0x21c0268403003a 0x2a434440b580fe) (w 0x2a600e83b50006 0x5dc3b282650e99 0x2bc1c380551336 0x88c1ce803103ee)) (q (w 0x1c6c28485b901e2 0x185c30a85810bf2 0xf4414484c70c42 0xdcc0a18679021f) (w 0x3dc209801d074a 0xbec15986b882a7 0x24c00782430102 0xe7401884a512c2))))) (q (q (q (q (w 0x14242dc80f1070e 0x17e438a871b0b56 0x185c30a861f0b02 0xc8c14484c70c42) (w 0x40c1b98565063e 0x54c087823701ee 0x1fc05a80f70152 0xdcc0268413010e)) (q (w 0x12dc201801d074a 0x1fe0398116809b 0x42a026c04d0d2d 0x9b409d403d807a) (w 0x7fc39685e9052e 0xc4c26086210b02 0x2a62a2815e8103 0xf3c1d284130101))) (q (q (w 0x20602681fb003a 0x160c2a781230c1d 0x2cc04f81ff0a16 0xa5c1498323070e) (w 0x1cb42b28229073a 0xc040841301ee 0x21c20f801d074a 0x16040f8837303a2)) (q (w 0x1c6c30b85f90c42 0x1340fd84c30c2a 0x183c222815e8103 0x145428385830a8a) (w 0x96c093826b0116 0x1d7410483870032 0x17e404080b107a6 0x185c30a861f0a3e)))) (q (q (q (w 0x130c0e881f10c42 0xc1b9804d03f6 0x262200ec01d074a 0x74380404d82ca) (w 0x1f8407b81fa803b 0x2494371401d803a 0x248400540818d26 0x17403680670c92)) (q (w 0xb4c02a814e810f 0x1b92045c3bf06e6 0x9542b040b58976 0x7a414f410f8a46) (w 0x18fa091c587054a 0xaaa093c143028e 0x5f4091413b8366 0x74380414f83ca))) (q (q (w 0x1ec28a8078803b 0x265203cc0af013a 0x105400e407b856a 0x1a0449d8216813b) (w 0x266c13287d6815f 0x13e402a82a5067e 0xefc191829101de 0x31c45883870cce)) (q (w 0xbc08e80af0126 0x27442887e10732 0x164400183730352 0x1c6c30b85f90c42) (w 0x7426086150e5e 0x2be25d865c80ab 0x1fca0a9c07f0d71 0x7426086150e5e)))))) (q (q (q (q (q (w 0x64e18f82fa82c3 0xe0c4c780b90755 0xa44269807b00f2 0x1cbc30b85f90e96) (w 0xe64017861f0b56 0x21ec3f0808502c2 0x130430a871b06e6 0x1e604e8103003a)) (q (w 0xd743a5875f010d 0x45c00780150b4e 0x1ee444a898f0702 0x1cbc30b871500f2) (w 0xbc06c861f0e92 0x40c04e87e10732 0x1c6c1b98055046e 0x1e600e84c10c2a))) (q (q (w 0xeaa040c0810d49 0x1fcc14880ef0116 0xbbc213802f0117 0x1e445883870646) (w 0x1d2439786170bf2 0x1c6c1b983990c3e 0x2743f084c10c2a 0x1cbc0454079803a)) (q (w 0x185438d8399005e 0xdcc1c383230fc2 0x22c426086170bf2 0xbbc45f801d0126) (w 0x17e403c8093070e 0xe6430f87490c2e 0x185438d8373013a 0x1fc34f40798982)))) (q (q (q (w 0x22e11b8153124a 0xc4c28a80171395 0x13e419f808b0486 0x1d2c148849d09a6) (w 0x1cbc30b87150bf2 0xe6401780d900aa 0x130430a871b06e6 0x2743f0808500f2)) (q (w 0x145422b40b9803a 0x22c15d829101de 0xe6401780d90e5e 0xe1c191871b06e6) (w 0x185c2fc80b91162 0x1f84260861506e6 0x1e402a801d013a 0x2c23d89828117))) (q (q (w 0x46205cc6b70dc6 0x51c3264153846e 0x1a92043c08702a6 0x7840f480870172) (w 0xaec3eb8265054e 0x115c19f85151336 0x3bc26984f90756 0x16443f9874b0522)) (q (w 0x36439788510c42 0x1c6c1b98399005e 0x743f084c10c2a 0x19e2043c323046e) (w 0x22c41c380870f72 0x24c06380bd0196 0x185c2fc80790116 0x27402a861f0e92))))) (q (q (q (q (w 0x15600e84c106e6 0x7403cc8cf0cbd 0x1a5c04e811d00aa 0x13d424b82a280ab) (w 0x7f4101877e810f 0x2e640e82a28117 0xc7c08882fb061d 0x53c22b8053024e)) (q (w 0x18842c881030522 0x187c2d586150e5e 0x1454292807f0982 0xbc28585130a1a) (w 0x24c04f80b10166 0x17e438d83870732 0x1f8430b861501b2 0x7400183730982))) (q (q (w 0x47611a809d00aa 0x19cc0a0814f0c8d 0x144c28685150ff6 0x2c4059802f022a) (w 0xe1c1cc8093013e 0x16442fc871b0e92 0x185c30a861f01b2 0xdcc26087e10c42)) (q (w 0x47411a809d00aa 0x115c0298192823b 0x251c34f8291029e 0x143428a81430a4a) (w 0xbc335850b0a26 0x24c04f80b10166 0x1cbc2d583870732 0x3642c885f90e36)))) (q (q (q (w 0x188430b86150c3e 0xc1b984c10fc2 0x40c04e8055003a 0x4fc1c34127823a) (w 0x187c2fc871b0e92 0x13043f086170c2a 0xdcc08e81270d4a 0x43a08ec09d00aa)) (q (w 0x264170825f092a 0x14c18f824305f6 0x128424e84f908ae 0x6543a58291029e) (w 0x1454292859f0baa 0x142c28385130a1a 0x27c05880b3005e 0x16ac1c383990156))) (q (q (w 0x17e438a871b0e5e 0x185430f85910a3e 0x13043f086210c2e 0x15400e800306e6) (w 0xe20f8161013a 0x2cc01785150ff5 0x1d241c38399013e 0x185430f85f90e36)) (q (w 0xdcc26087e10c2e 0x22a029c09d00aa 0xdcc08e80530006 0xa441d5400380aa) (w 0x107c029c3230c26 0xdcc38d83990e5e 0x15400e84c10c2a 0x22e0018161013a))))))) (q (q (q (q (q (w 0xe6439780530039 0xdcc26086150e36 0x145a029c055013a 0xc8c1c0881901be) (w 0x22fc0294099805e 0xe64177861f0e92 0xdcc26086150e36 0x14e0018161013a)) (q (w 0x37e4ec87d709f1 0x159c06f825f0055 0x1d2a015c3230aca 0xb6c01540df89a6) (w 0x61421386e48057 0xcfc27c827f045a 0x37c015899b066e 0x8d419188510c26))) (q (q (w 0xe64029802f01b2 0x187c38d872f0e92 0xdcc26087e10c2a 0x58404e8055003a) (w 0x2ba029c08b0006 0xb5405a83b7118a 0xad41b9839910f6 0x26432c40af8646)) (q (w 0xedc015852e8133 0xc8c42886130132 0x1c441b98399005e 0x188428f853b02c2) (w 0x2bc30f87490e5e 0x15426086150e36 0x274001808b00a6 0xeba001c6ab003a)))) (q (q (q (w 0x1ec22b84a1026a 0xe0c157887b0682 0xbc497872f013e 0xdcc1c2871b0732) (w 0x4440a7830e8057 0x144c015866d0286 0x1fc1cc802f0a1a 0x185406c85910e36)) (q (w 0x7426087e10c42 0x27c0498235013a 0x1e1c1c280b30162 0x14e02a800306e6) (w 0x191c2868513029d 0x19cc1cc8141005e 0x2cc2c8871b022a 0x364049809f0162))) (q (q (w 0x22c444a86210c2a 0xdcc02a84c10fc2 0xc04e823500a6 0x91c23d830680a7) (w 0x18f415c836d00e2 0x7f4148814f08ae 0x1962038c2d1055a 0xac32a8071112a)) (q (w 0xbc497850d0a26 0x1c6c39783830732 0x27c05985910bf2 0x22c431086170c2a) (w 0x27400e84c10fc2 0xdcc02a80030322 0x50c4a3405380a6 0x1c444a86a480e3))))) (q (w 0x17e4335802b0d3e 0x185406c80930162 0x13043f088b10c2e 0x14c329809d003a) (w 0xdcc02a80030322 0x383f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66526292647990),(2,25389360799403214108672004),(3,4422080338314117699579800034803847),(14,69277353435221),(28,1035941177416278183),(30,1261021641035620359),(33,12101455965657785245703),(38,1031427681043259561),(42,66526292647988),(49,6789122481387425898629),(58,7674552683927042113669),(59,107605761626495690282967060),(60,83571407528023),(61,27203967239142594794635270),(62,102265387180181),(64,67706081564503874487107636),(65,69827109249079),(67,7748786737422446591969367220011068),(68,103374078441400680801665031),(71,108312298430598),(80,1823973793681547270),(84,14315123785353289572356),(86,69825498415157),(92,115464222261428487344062511),(106,117110136283270),(115,1153060607593136285),(120,1396163717401862163),(125,100615582834820),(127,824242854582960260),(130,66526292402229),(145,1783601382419824657),(146,1819488887966720044),(148,1387137825308483604),(150,12655038443398636167190),(157,175925887344677),(158,21762140573662811898560516),(186,732949363068065805943653335046),(189,17531416839961858464342022),(190,222105442885678),(191,140197933531160),(197,1499262),(198,10330397380201695879190),(199,1153060607928680605),(209,8560118009300698333224),(210,2089062),(213,216057927548972),(223,1387177408666705956),(224,101167217877140),(225,1135034664815788228),(226,138554371571901),(234,1396146124410445839),(236,128452426897000134244352014),(253,2089014),(256,828750302635261975),(281,136901614297140),(284,136901614182452),(285,136901614051380),(288,886453927976544622506294968343),(290,12281954406),(294,1603338098971279396),(312,1032246),(314,13134545706772720951337),(315,139100905971886),(317,4686022487209388245054),(330,1387176309222187044),(334,1783494178157273166),(335,26575626284),(351,12684566583),(353,959379434061930644),(358,1044961021926867077),(359,1067469673342738564),(372,1013428127551135879),(393,224306412503116),(418,68629144009654251201440942259461283910),(419,1544791303614152742),(421,1153045214430617760),(422,1153061706366836926),(433,123709689569481),(435,123709689569425),(437,1153060607593382061),(446,27204004159657838140555282),(459,14905541235234339889181),(491,29017651170518961356374044),(502,139102516781257),(533,1139534415749677217),(534,1139534415078654100),(553,77380587575318783771377861),(583,1711436585126035509),(622,1022576255403432186992226877477),(631,1153060607592603709),(633,14093884496543895789647),(637,11437553330685045284889),(643,213856219611140),(645,216055242866692),(646,218254266122244),(647,563003285439946777),(648,213858904293420),(649,222652312633348),(650,224851335888900),(652,15385147558008749203476),(653,1261030437330010129),(654,217707194990636),(655,3547445),(656,3579091739247999860806),(665,1585336894333083677),(667,3468379737509561810952),(668,180871340670984),(669,3547417),(671,3547421),(675,3219749),(676,3252517),(678,1139511323186667673),(680,3252519),(683,270242368673054728),(684,3547433),(685,213861052039244),(686,216060075294796),(687,217709342736460),(688,222105241501740),(689,224854020571180),(691,222657145061452),(693,1480737233094692327419541605974025),(696,69824827531319),(697,115457101795687044351639596),(698,30528992813381748808515604),(700,2140029502323630850052),(701,3383607),(702,3137847),(704,3547447),(707,8120664112),(709,25568968752),(710,201766424133708),(711,1819630175345106985),(712,3547457),(715,3252549),(716,3318085),(720,3318087),(721,3318097),(725,3514697),(727,15385039458423552778281),(728,455616642962588512646844817481),(729,138548934582325),(730,762589200042650530362150666244),(731,762589200042650530363560067078),(732,170430141227058),(735,115767265224433358701256726),(736,140202833862860),(738,14020088513049064480837),(740,21476286526),(742,3449175),(743,125908847075529),(744,3514711),(745,1153060608734363821),(750,1153060608130384076),(752,4612235510914550038588),(753,3579082725450735730696),(754,2891897),(755,1396185709312139317),(756,544968543952085012),(758,12684566590),(759,117111143178393),(760,26297162157928486757777430),(761,279256165937201174),(762,3383655),(763,38388006954235494054682697),(764,3416405),(765,2941239),(769,1765480330611507246),(771,8120680508),(773,14093884498192559104071),(774,8523817020),(776,66524010643485),(777,69827108970525),(780,3121529),(781,139103322153108),(785,14647106647829904506884),(786,119998505593084561550655492),(787,222657480679500),(789,170427993727014),(792,3137857),(793,170436517593175),(820,98966516506685),(840,689132662241525788),(844,9150274193224595308596),(899,21475328055),(900,12618036868861838114889),(902,1720444885033271358),(903,1720444885033271351),(905,124826276812127629019258942),(906,3416421),(907,1540284404713701401),(908,11363577188362718978073),(909,3383639),(910,108210298300744259275636758),(911,3416445),(912,4612235513113774637133),(914,1261055728110739476),(915,1540401503373287479),(916,959353042293014660),(917,1396149973036736534),(919,3383679),(920,562984041838952484),(921,1013428127551529110),(922,1387137825643929625),(923,1612349146651205702),(924,3137657),(925,120960574726297),(926,2039934),(927,38387195238940657773371433),(928,3579091739247999860758),(929,4686022494356415168604),(930,210562987049040),(932,3514721),(933,210015244730455),(934,8120664119),(935,123709353992393),(936,8302003219252859027591),(939,1148557008301686972),(940,571990141716283430),(941,139102516387988),(942,1387138925356941332),(944,9371635122109512581172),(945,84122639433780),(946,3320765255823988736044),(947,1396185707164614694),(948,544968543817842724),(949,544965795038658580),(950,175930249445405),(951,1148557008503054549),(953,121510330744989),(954,3416373),(956,68727597359133),(957,8120680496),(962,15384967400829514850324),(964,115465033918152339079282710),(965,118207768879236),(967,563017031751532604),(968,572025878662799389),(969,7416419867934143488133),(970,21475876912),(971,3579091732649990471688),(972,38387896242242555199545369),(974,13909417040410885677094),(975,1387141674270367780),(977,1603349094557589540),(978,945892588104301574292467490895),(979,108210298300736012535848998),(980,1396149973036736550),(981,1711437685778645084),(982,1396185707164639270),(984,279256165802983444),(987,153937466564628),(990,139103053717710),(991,21475876924),(992,108312969494662),(993,572025878327296055),(994,1711436586065690677),(995,1261037034399662085),(996,1711436584052031539),(997,175925887311889),(998,14093884498192760496183),(999,120960573808661),(1000,175930249486384),(1001,1603340847750209572),(1002,981902929958609095),(1003,38387490413869084560539692),(1004,15237474527328594370598),(1005,572025880273715260),(1006,3088727),(1009,572025880273731646),(1010,1031425481885515909),(1012,9664077865),(1013,1612345298226036774),(1014,13208332683068834390054),(1015,1711437685778513980),(1016,1720444885033402430),(1017,210015244755031),(1018,8523817008),(1019,1135033560404377661),(1020,1720444885033214014),(1022,1711436584052031547),(1023,1720444883154198590),(1024,1261023840260128773),(1025,1387164214124453908),(1027,4686035998008270356542),(1029,1396149973036507155),(1030,21475287088),(1032,13909236883231651323929),(1033,7674777890300112208007),(1034,120960574726301),(1035,1153060607123431581),(1038,1720444884831576111),(1039,1720444882952527919),(1041,4575283472122610548785),(1042,4575283472122811891761),(1043,13134568224769045602309),(1045,25390246441303524251942918),(1046,13909417045359224873001),(1047,1396146124343336982),(1048,1711543788650594349),(1049,1878069770868924493),(1050,208915598639163),(1051,1612345298024325127),(1052,119996217958094553032572932),(1054,544991086826258468),(1055,544994935452770340),(1056,13209454080476299665487),(1057,66522131365896),(1058,66522131382280),(1059,11953868506667541897220),(1060,1603340847884836932),(1061,1603336998922854436),(1062,2515249074903823188992562502352900),(1063,37480722140567033904218156),(1064,210015244501051),(1065,1261055727171215367),(1066,66522131382292),(1067,1612345298225651719),(1068,14094897809210108289103),(1069,175930384293947),(1071,21475860539),(1072,10920927381589449711621),(1073,68727597301805),(1074,1720444884026376251),(1075,4021840617514677665836),(1076,4095636594410358423596),(1077,84627943580750642961260569),(1079,222105241526313),(1081,1139527815861141661),(1082,175930383663151),(1083,238052791263291),(1084,572024229194088508),(1086,945824576877196547209141010476),(1088,1711436586065633325),(1089,108207052178234428346875942),(1090,122060219670551),(1091,4686035998008270356540),(1092,1824027674583752780),(1093,1585335794821341201),(1094,1585335794821480477),(1095,175926021529617),(1096,117111143178387),(1097,1720444885033402462),(1099,66526963794000),(1100,13209309965288424849455),(1101,13134644785966536564809),(1102,12027664488512367419431),(1103,1396172513025081391),(1104,51509674068472335329081600336944316420),(1105,1612345298024800335),(1106,3407993),(1108,563016480049487932),(1109,4021840609816753848364),(1110,175930383761463),(1111,828762947890700311),(1113,1540298698834763798),(1115,828750302635262087),(1117,68916630855267512113897604),(1119,193520556761168),(1121,1842020078028251140),(1122,6936816844380297962602180143947780),(1123,1603340847884836900),(1124,563003285842878486),(1125,572025880273862718),(1126,12617964804669589348377),(1127,69827109249049),(1128,3088695),(1129,544983387828838453),(1130,554009278781251606),(1131,1387141674270367764),(1132,14765695109),(1134,12655038445049581330454),(1135,990909029500035205),(1137,175930249560117),(1138,8302025743298712903840),(1140,125908377215124),(1141,8707908163812835532964),(1142,1720444884832075831),(1143,130307430326444),(1145,1396185707164639254),(1147,139102516387993),(1148,9445872497402100031643),(1149,8449622213886123122823),(1150,66524614565905),(1151,66524144803857),(1152,572025880273731639),(1153,1031445275242733716),(1154,8449599694788474871961),(1155,1139534415481462938),(1156,1441221703773904944),(1157,1148541614803345562),(1158,120960574529689),(1159,64987400661665223802036359),(1160,193520556802135),(1161,69827109027895),(1162,175926021627933),(1163,1031441426146336915),(1164,68727597342768),(1165,121504155836510),(1166,1148557009039925461),(1167,959367887847719065),(1170,1031424932129874068),(1171,15237433991081509568534),(1174,886453927976544622506294968326),(1176,103374594981762692249214998),(1177,15385147558008279416877),(1179,563017030140936221),(1180,68727597416477),(1182,1139534415078531225),(1183,12101555048698482335814),(1184,38388006882169101574660118),(1187,7416352313939464470676),(1191,12618036865012607426579),(1192,38388006882169101574660121),(1193,13208364209366677250121),(1195,693271812246254257468029861894),(1196,12617996332616565071891),(1197,255042852133805447216663412740),(1198,12618036865013211799574),(1199,15385147574503101579341),(1204,110025384225213620800815172),(1207,122060220211335),(1208,1396185709312139302),(1210,1540281106178916377),(1211,115457101791187840623108118),(1212,30830486416546749686530052),(1214,153937466564616),(1215,193520556818509),(1216,240187571441019956135555612716),(1218,126452360929359),(1219,1540314091997552722),(1221,191870819483724),(1222,307037240588872628475169177628),(1224,1783478785128718412),(1225,32989040230422),(1227,990909029500002437),(1228,11437373172956055117849),(1230,828750302635253896),(1231,11437445230550093045801),(1232,10330559516384411435016),(1234,12617996332616565317651),(1235,824258248618221716),(1236,2576175538225075449395465706487852),(1237,4686017981958345646118),(1238,13909417045360365723689),(1239,8227819880551750754342),(1240,1603336999258267693),(1242,1711436585126027349),(1244,1711437685778645052),(1245,959370087072440473),(1246,11363649245956354228265),(1247,51509674068472335439780080278497861653),(1249,122416947568664268477972484),(1250,12618144960200965808201),(1252,13208332683068834127879),(1254,210015244632123),(1257,1711436585126060123),(1258,1711436585125765173),(1260,222109872152620),(1262,1612356293946564646),(1263,33551012273072582468943916),(1264,792375319181330021054232731685),(1265,1612345298024652847),(1273,66526292156436),(1275,1012738319093439253095324467204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751832,get4 s2751832 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751832 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82c10481b902bd 0x14e18f82f48057 0x7431085810bcd 0xe00180550986) (w 0x13f4275401d8dfa 0x1c61a388cc80ab 0xb3a03fc50d1321 0x7e22d8459003e)) (q (w 0xa3c386408b8432 0x116416281c48133 0x27e14780b8813b 0x2be07480410211) (w 0x1e12058c4b10d55 0x98c05640b58032 0x2e60ed8186815b 0xa7a06fc34f0609))) (q (q (w 0x56c3b2410f8a1a 0x49e16e895a823b 0x49209ac1790af1 0x160447941258502) (w 0x53e145899e827f 0x1da0a9c51f0419 0x1cfa03bc20d09de 0xd5c213415b85aa)) (q (w 0x616289817c82c3 0x61e24483f309d1 0x9f20c8c3310bb9 0x6442744193849e) (w 0x6560db884e8323 0x1e9a0d4c37912e9 0x28c4f941b182ee 0xccc22984ca8373)))) (q (q (q (w 0x14041f384e9071a 0x76e38d872683a3 0x1cf425885710d55 0x17ec237401d803a) (w 0x1c425285f083bb 0x2cc0c2407181d6 0x197c03986bc83cb 0x1dd438a807683d3)) (q (w 0x74366407782ae 0x8340ae85b483f3 0x12ec35541ff9006 0x84e060875a8407) (w 0x13a2110c0511085 0x95443742238ba6 0x90e147877a845b 0x144a123c15502e9))) (q (q (w 0x1054459424982aa 0x9942b0424b8e96 0x7cc104424f84ae 0x131409f862084af) (w 0x97c09d820c827f 0x8a4018839e8277 0x233c37e425b81f2 0x10416b853684d7)) (q (w 0x9e62ca82c084e7 0x92a139c0e904e5 0x160431d857f0ba2 0x1a5c10180eb11e6) (w 0x1604319424b84e2 0x9fe37e84c50c42 0x92e256824b043e 0xa4e1da85e51221))))) (q (q (q (q (w 0x2da14bc25104f9 0x189205bc5070a62 0x197a07ac50d01ea 0xdec4d2424b8496) (w 0x9fe25d827e8543 0x832153c7d31379 0x9fa157c5af0f9e 0x7d4415427f895a)) (q (w 0xf841c642b3841a 0x160438d8930856b 0xae626386210c2a 0xbe20edc57b03b5) (w 0x128c0ee42c58a72 0x1c425385f10452 0x776028897c80e3 0x22ec2168021123d))) (q (q (w 0x1c2167c0cf0462 0x23dc14b407181d6 0xf9c3ab890b0e76 0x5cc16a8070852f) (w 0xd3439d819280e3 0x10741a584310286 0xb46049861a8327 0x64e14b81930635)) (q (w 0x88e1f382230eae 0x64206bc08d01ad 0xf9c275429787ce 0x16e4253895c85af) (w 0xaf2170c0f705bb 0x22428942bd864a 0x7cc0fa801710de 0x26f42d7820d094e)))) (q (q (q (w 0x98430882ef82ae 0x188428f85590c2e 0xbc626286150e36 0xd64183c3cb0851) (w 0xaa60f182a8861f 0xc462998567072d 0xde426987090ae5 0xbec4128196864f)) (q (w 0x144c0ac804b08a2 0x10e2b382b10086 0x13a4129847f054d 0x1e220acc15709d6) (w 0xa6c07b812d0b7e 0x20fc420811c825b 0x1d2430a85f50876 0xaa208ec4c50c3e))) (q (q (w 0xbbc34b4197851e 0x185c343829b8dde 0x185438d851f0ab2 0x132431085910556) (w 0xa841aa8042854f 0xfb435586bd0b1e 0x177437784db096e 0x1a1c38086790776)) (q (w 0x1c542ac8425084e 0x16ac30a871b0c2e 0x18842c8861f0e92 0x94c15388170992) (w 0x56434b40438806 0xa4c02141598dde 0xc4440b86788087 0x25fc3d286870536)))))) (q (q (q (q (q (w 0x164430b82ab084e 0x1d24310851f0ab2 0x1004428871b0c3e 0x10c26486150e5e) (w 0xed4488404384a6 0x132430f874909d6 0x81a021c0430527 0xa840f8825b0492)) (q (w 0x1c6c15281fb024a 0x79c2c885810a3e 0x13142c386210c2a 0xd5414187648493) (w 0x1094213897f0776 0x13240f3861f0e92 0x71c35e85870c0e 0x205c13b89050cf2))) (q (q (w 0x94c02182490d2e 0x1c04201891b0d0e 0x249c0c682aa8087 0x188430a85910a76) (w 0x1a1c0fd84c501d6 0x94c38080430cbe 0xc9c1af40438806 0x27643d285a30ace)) (q (w 0x1d24152842712fe 0x7ac2c8871b0e5e 0x188430a861f03ce 0x94c20084c50b0e) (w 0x1b9c14980430d0e 0x189407780f48087 0x3d64c583da81df 0x55c4de82b30b5d)))) (q (q (q (w 0x71e02388c2831b 0x2154085803f1099 0x11c400403f9186 0x7ee02387c683d7) (w 0x1a5a124c0f50849 0x1a1c178825b8e76 0x187c3a48425076a 0x243433c4293898a)) (q (w 0xa4c14dc67907e2 0xfc18942938806 0x18044238968807f 0xe641cf88c30b36) (w 0xd7a150c33706aa 0x10a428d810b00a2 0xc4c01f85bb1186 0x1d24310853b0ab6))) (q (q (w 0xa8401fc4c50c3e 0x188429d865f03d6 0x185438d86170e2a 0x131430f874912fe) (w 0x136c21284270776 0x131430f8749003a 0xa8614986870806 0x21840868823104d)) (q (w 0x156429d803f008e 0x131430b87150c42 0xc8418e8450807f 0x6a412442a78852) (w 0x1c6c00e84db0cbe 0xa4c30f87490c2a 0x1c5a124c4c50542 0x197c21382a9866e))))) (q (q (q (q (w 0xac44bf82488563 0x187c3a486150e36 0x197a124c293098a 0x1a1c1ff8293007e) (w 0xfe26d824907f2 0x5340ab88730d2d 0x92442582a68493 0x1d24150803f0cf2)) (q (w 0x131430b861f0e2a 0x79c155403f8d0e 0xfc377424984ca 0x9960648392807f) (w 0x128c235816f0931 0x1c6c38482d50fb2 0x1d8c4d3416f8bea 0x5d40a681550d2e))) (q (q (w 0x3bc000804b02de 0x159c2af85530c12 0x7427886ab0d0e 0xd5428284030e36) (w 0x76c48888bf0776 0x18842ac841f097e 0x187c3a4830f0c2a 0x9041cf41558992)) (q (w 0x5be38482d50946 0x55620f81550085 0x5d61fc83bb0849 0x173a0aac1550d79) (w 0x187c3a48425076a 0x4ec0f185b68483 0x24c01182610c22 0x24141c9800b0d2e)))) (q (q (q (w 0xa4e48b82c7132e 0x554120c4030481 0x6920aac03f0992 0xd544c683790e12) (w 0x136c212842712fe 0x1d2430a871b003a 0x132420186bd0c3e 0x10c25f850502aa)) (q (w 0x132401f8241083e 0xd540f588c4807f 0x14ec35e86870cbe 0x5d430a871b0c42) (w 0x187c3a4897f084e 0x49c4bc40438992 0x25f404a83370052 0x188429d89f30e2e))) (q (q (w 0x1d240ba86150e36 0x1a1c32f81eb0c3e 0x25fc21386210a76 0xbb4264861f0e92) (w 0x10e201803f0086 0x197c15481a91319 0x10c01f801d09b6 0x109430a871b12fe)) (q (w 0x132430f8749084e 0x76c30a403f8806 0x261c08840438992 0x3d4064814106f2) (w 0x12ec37b40f58cf2 0x157c2a8816f0223 0x8d403680f502ea 0xd541ae86ab0c9a))))))) (q (q (q (q (q (q (w 0xfc0c4801d09b6 0x25fc30a85f50e36 0x187c3a48425084e 0x44207ac0430992) (w 0x1bbc3558195023a 0x184415281cb0506 0x1324310859104c2 0x25fc26d817504b6)) (q (w 0x1d2421283b50086 0x45a088c4c90c3e 0x8d44cb80c901f6 0x1aac0f486bd0cf2) (w 0x10941da811d8206 0x444264861f0e92 0x44601f804301ea 0xb1c0aac47b0619))) (q (q (w 0x5be08181e90d7a 0x556163807302a9 0xfc213835302dd 0x444264861f0e92) (w 0x1d8c49240f581ea 0x180a088c6ab0d2e 0x254c3f6855d03a6 0xbd400982c082df)) (q (w 0x100c07a401385f2 0x109c179839e81eb 0x21320bac30f1322 0x25fc1cf83370776) (w 0xc1a0cac427084a 0x15c0ca899106b6 0x1434285852502ea 0x197a02bc00f012a)))) (q (q (q (w 0xb6c4c6409581ea 0x1c6c0dc81a90e2e 0x7426d84c70c2a 0x109c212897f012a) (w 0x5d6264861f0e92 0xa402b837b0009 0x41c1cd839f001e 0x187c3a480e50216)) (q (w 0x188429d86150e36 0x740c480578992 0x25401f817509b6 0x100c07a824b0dee) (w 0x3d40fe805681eb 0x136c00e803f0312 0xc6a01fc403012a 0xad4184834907da))) (q (q (w 0x15e163807302aa 0x1d2c20a849f0e11 0x1adc04ac72f0e36 0x55601f86e681eb) (w 0x1c54310851f02b1 0xf9c34384c30c2e 0x14ec0ee415982aa 0x1af40bac4c90c42)) (q (w 0x564343893d0cbe 0x1224111415982aa 0x2543804195923a 0x132430a8195034b) (w 0x1a1a0cac6bd0cbe 0x1324310853b03ba 0x1af40aa8159032a 0x13240d2861482b3))))) (q (q (q (q (w 0x1af40aa815909fe 0xc940c641598dee 0x55c13a8261118e 0x1dc45241958e2a) (w 0x74377865f0ec6 0x5541f3861b0126 0x99433c40778d0e 0x1a5c13a8195055a)) (q (w 0x17d435589c9059e 0x18544d6851f0e2a 0x1c0426186210c2e 0xbb400e86ef0cbe) (w 0x1a1c03b84ff07ce 0x1eda03bc15902aa 0x188429d861b0126 0x55403b81958992))) (q (q (w 0x164428f829280ef 0x99433c84c30c42 0x19920d2c2c70cbe 0xf9c0d241b98ec2) (w 0x1dc481809313e6 0x564343815507ce 0x20c38040778dee 0x1c020acc1550ede)) (q (w 0x4720d2c1550ede 0x47604a825b0c26 0x197c1f384c10c2a 0x55403b8159034a) (w 0x6961bd895882b3 0x1d5a0e9c28904e1 0x55438083e70bda 0x5660ac88cf03a6)))) (q (q (q (w 0x64a02bc47b00ad 0x12241f3875709fe 0x5fc0c9c91d0916 0x564144870102ff) (w 0x234c0bf41d382aa 0x5640aa81d30e02 0x196402b80f482ff 0x5fc0ac8077007e)) (q (w 0x47202bc4c30c2a 0xf9c26186150106 0x197c03b805702fe 0x87415f808080af) (w 0x1a4c0b280cf046e 0x56402b843f0cb2 0x186a01fc03f00ee 0x20c08840818372))) (q (q (w 0x15c00e81930102 0x197c03b8159007e 0x1c6c07582dc807f 0x1854310858104e2) (w 0x173c35e40578992 0x233c0aa83e700ae 0x9fc37b803f02b2 0x1de130874c807f)) (q (w 0xfe0aa893d007d 0x55401f81950cbd 0x20604280b6807f 0x22ca041c03f0df9) (w 0x1004075879911ba 0x3d61428764810b 0x130a088c4150259 0x1c7c3e2411d8c32)))))) (q (q (q (q (q (w 0x1ce4449412d8c2e 0x56614884f882ab 0x157c14e83c1016d 0x128c1cc417f8a1a) (w 0x47a0c9c8a30672 0x2460488251025e 0x12bc36d419589d6 0x4bc48386da8373)) (q (w 0xdb40a4801d09d6 0x74e1ef84350862 0x1f413e820f022d 0x6441b5825108b6) (w 0xbf417f830109d6 0xc5c48381950746 0xf7c21a81430862 0x64600e81d30db6))) (q (q (w 0x65635180e310a9 0x10c41b681490869 0xe8c00482ea83a7 0x13ac1288091023e) (w 0xc640a3836e8123 0xf7c21a8431062e 0x23e448341db8322 0x1b820f4c3df086a)) (q (w 0x13ac25b82530f7e 0x2940ca86210b22 0x7432b86710982 0x24625c8090814b) (w 0xdbc0a280a5120e 0xc5c18c819103b6 0x2961ef84350862 0xf7c21a83190121)))) (q (q (q (w 0x7436d81e9120e 0x13ac09781488123 0xdb40dc86dd120e 0xf7c21884350122) (w 0xdba048c0a5003a 0xc6404881470322 0xf7c2188435062e 0xecc128807c8123)) (q (w 0x13ac36683df0c36 0x1f604883df086a 0x3e085800f020d 0x2460f382670aad) (w 0x29641888350a39 0x11ba097c3b90625 0x215c08580270052 0x1314468882e828f))) (q (q (w 0x9c2bc41918ef6 0x8ac007810b03ee 0x202c29d8191044e 0x65626286210b02) (w 0x76e351801d0d41 0x94c1348691042d 0xfc36341e983fa 0x98c3b441eb803a)) (q (w 0x7060e08696841f 0x25da029c32300a5 0x98c30342238516 0x99619e87648483) (w 0x9f608a8947047d 0x9fe236889d08d5 0x422149c3e91029 0xef4272429d804e))))) (q (q (q (q (w 0xa9e1f4838c8543 0xaa61bc89d30731 0xe4203ec4ff00f9 0xf4c2d840cd819a) (w 0xace04b850a8563 0x1607889990009 0x3c621d89e31131 0x1dd438f87c91379)) (q (w 0xd641e48428856b 0xb3e21d883c857f 0x6f60de81b70b0d 0x159c3b281250321) (w 0x3a401e81ec824b 0x15840d585130ad2 0xf615582a50396 0xb020c8c3e91205))) (q (q (w 0xb2406642c1863a 0xb761f1838e819b 0x98433f88f70e09 0x30c1c742ef84c6) (w 0x7c405187b085e3 0x1c3c1a184f485e7 0x26c016872f02fe 0x17cc1ea8589002a)) (q (w 0x1f0c15287310f62 0xbcc26681f10eb2 0xe3a0bfc2690516 0xc641fa42f387d2) (w 0x100444342f5862a 0xbf62be897085f7 0x1d2180c0c50225 0x1d6034836501be)))) (q (q (q (w 0x143206fc40112a1 0x1d32020c0490082 0x10240ac43078cd2 0xe3404783b282b3) (w 0xc460da8194811f 0x223a0a2c1450865 0x29c15943158516 0x64e19b81928567)) (q (w 0x1f1c05380110ed5 0xc6601f86fe862f 0x43e06d80e1021d 0x14ec155810b03ce) (w 0x131c30386210b22 0x36c070850c863b 0x1b4c0018702864b 0x59c166800a864f))) (q (q (w 0xfc36d41678016 0xcae00e86da859b 0x139c0e583210ec9 0x20c441a82ab054a) (w 0x21c194858c8663 0xe9426687db09c6 0x18842c884cd09ca 0x185439786170e3e)) (q (w 0x232c3f183430986 0x3c0188004810f 0x3ac40887250456 0x16310853b0b02) (w 0x109421383b91301 0x6dc27140eb92fe 0x24fa151c2670546 0x1c7c02987ab0642)))))))) (q (q (q (q (q (q (q (w 0x130430f85ab0c2e 0x1f620c807c80a7 0x632199c50105ad 0x14418e418d8eea) (w 0x6561338194863b 0xcfe26783a509c9 0x1efa1a0c01d0d91 0xe3a1a3c7f30c62)) (q (w 0xfc365434d8182 0xcf4305434f803a 0xcec19c889286a7 0x73c0eb84708677) (w 0xbe416082f683af 0x1a603483008583 0x1c7217cc3e911bd 0x188430a85810bea))) (q (q (w 0xd5e1ee85ce8603 0xd6e2c0859113c1 0x23f21aec3dd0e75 0xddc03d435f8522) (w 0x1ee1c4838506ea 0xc2a18ac5910629 0x71c086430b85ca 0x26c44dc41c7820e)) (q (w 0xd8638f87150906 0x9ea1b4c4010131 0x18ea1b5c2910812 0x21dc31d4315862a) (w 0x22021b6c87d0eca 0xdce13381e70b16 0xda21bac631032d 0x2421bbc1970c62)))) (q (q (q (w 0xc543e6409182a2 0xd54169879682a3 0x148218ac36d05a7 0xb121b6c3f906f2) (w 0x145402082730842 0x12144da42c59186 0x109a1bcc6010626 0x2774270437b86aa)) (q (w 0x1dec24281c9039a 0x20c43b2828d01e2 0xe062b385ff10be 0x10a20c9c1930625) (w 0x16441c043318662 0x17d430b871f0c42 0x49a1c0c4c90c2a 0x1f744ae4127801e))) (q (q (w 0xc8427043838982 0x49a190c3c90846 0x100c38b80e5034a 0xe162b18378824f) (w 0x2402143c2870a21 0x221411543898802 0x16041458173105a 0x38c0ca422b8c42)) (q (w 0xfa40a241958e0e 0x18543978222828b 0x6d44ef4223898e 0x1ffc428897f084e) (w 0x1d243df8159103e 0x185430f85910e5e 0x566148877b0c42 0x17120dac33d08d5))))) (q (q (q (q (w 0x16440ca43238646 0x22820cac4c50c42 0x3cc05b40dd81ba 0x1ec42f9801501da) (w 0xcf614481f10e62 0x1e7a1a0c03f0681 0x247a1adc51f06b6 0x34439443978462)) (q (w 0x9d6156827481a3 0x10043a0849f04f5 0x5dc0d881d884f7 0x5de14c81d5092a) (w 0x4d20d8c03f03f1 0x7c43958229039e 0xa40938978826b 0x1c5c213897f066e))) (q (q (w 0x185438d84031192 0x3c085861f0e92 0x237a0e7c6210a76 0x6c437f41d58ee6) (w 0xc4c4c8816083b3 0x47608e89b882c3 0xa66171841b06a1 0x19ba1a8c0030da5)) (q (w 0x8321cdc6710006 0x9b44dc81bb8376 0x6e00d800a873b 0x1b521a7c34f0db1) (w 0xd0436b41eb83d6 0xe7e1e489a88683 0x1f121d2c2550e31 0x98c1a343a78942)))) (q (q (q (w 0x25c31182c48753 0x2bc0ff42c5814e 0x8f60fe823c815f 0x8221d5c2670ac5) (w 0x1dd415743a7874e 0xed415a42af82ae 0xee418a42af855e 0x133417d83770e42)) (q (w 0x78c07543158802 0x100c42f82ab03ce 0xc4c16281c681d7 0x25fc1dc83550abe) (w 0x86a0e3c425084e 0x98c19e40c38186 0x82c07981e4858b 0x160428f88f3040e))) (q (q (w 0xa5c21c41e583e2 0x1e8c3e2420b87ce 0x42e020810a852f 0x177213cc55b04f1) (w 0xd3219ec5cf07da 0x13ec36d434d87d2 0xd5c1b1830c86ef 0xd8c18543ad858e)) (q (w 0xa04143430b8636 0xaec0ae8574850f 0x131407281ce82bb 0x131430a871b034a) (w 0x2860508560839f 0x56215dc2e3121d 0x100c0e741598812 0xa4e1498696839f)))))) (q (q (q (q (q (w 0x1a5a0cac2890329 0xee41b640d381a6 0xdb61ff837a85c7 0x1782063c0c70d2d) (w 0x4ea1d7c4cf0772 0x6cc14a43b78146 0x97c0de82ab0f8a 0x85610a8696837b)) (q (w 0x1a5a10cc2190d2d 0x33c34b4217842e 0x86e10d8696819f 0x1a5a10ec21d0d2d) (w 0x32c34b40bd817a 0x84610886968197 0x1a5a11bc2370d2d 0x8bc34b416382c6))) (q (q (w 0x8c61188696845f 0x8fa0b2c1650d2d 0x17bc34b423f83fa 0x9de13b8696852b) (w 0x1a5a1ddc7e50d2d 0x24f434b40d581aa 0xefe48f8696877b 0x1a5a1e0c54d0d2d)) (q (w 0x22c34b404d809a 0x7a60f486968117 0x35a125c1fd0495 0x7f413e40d783fa) (w 0xf0e4dd869684fb 0x1a5a178c2f10d2d 0x59c34b43c79122 0x7f60fe830682cf)))) (q (q (q (w 0x1a5a183c35d0d2d 0xe5c34b42b18562 0x30e061869686bb 0xe5e36784ad0d95) (w 0x185c05980b50419 0x1b6205ac6210a3e 0x1bf21cbc397003a 0xd40b343cb8956)) (q (w 0x59e1e38303061a 0xe9a181c2590755 0x18321d5c7750e3e 0x12e437b43c784c6) (w 0xf4e309866a87a3 0x35c399808f0635 0x74a047c74f11b2 0x94447784ed0a06))) (q (q (w 0x52206bc11f035e 0x126c0d681df000e 0xc6c1b188e50532 0xcc01b80d70766) (w 0xe3400587510742 0x173c25784b511b2 0x1e3a783d108c2 0x1ccc18d8417011d)) (q (w 0x1d3c00482f1011a 0x4043a84007800e 0x1d3c4cb80bf0016 0x1aac09f87008013) (w 0x1d3c3a880d90dfa 0x1c14984af096a 0x237c00584bd0012 0xe3c00480070182))))) (q (q (q (q (w 0x262d985e8800f 0xab4061814d059d 0x13342728253027e 0x1bbc26186170e3e) (w 0x1bf435587010dfe 0x23447483910dee 0x12d439984b901b2 0xed425e831b095e)) (q (w 0x1c1f283dd07ce 0xc144b7801a8067 0x88c380401b8716 0x124425a86fd0d56) (w 0xb2400580370532 0x36425e801b0722 0x1f5425787330836 0xf941ee831b06c6))) (q (q (w 0x8a2003c033000e 0x17ca00dc17101e6 0x1d92019c1f104c2 0xa1c054403790b2) (w 0x65c12480f4811b 0x564262408f854a 0x2fe063811a8153 0x1ba2060c0c911d1)) (q (w 0x30e13185b307d2 0x1bf206bc32f07e9 0xf3428c40f588ee 0x185c33c811f84de) (w 0x4fe37f86e70986 0xcbc1b882cd05e9 0x19c408f86de8293 0x1ef409f411f8daa)))) (q (q (q (w 0x4fe0a4830505ca 0xf941b188130635 0x17c2e782c706ae 0x52606689170016) (w 0x1b9a0b8c3651025 0x5c43de811f1222 0x130c30b861f0e92 0x17c1da8093027e)) (q (w 0x1ef41d880d6823f 0xb9c15d83a3060a 0xa5408f805f0202 0x245c005814911d2) (w 0xb1c06085cf019a 0xd243de81c28183 0x173c19782c705fe 0x35c07a830881af))) (q (q (w 0x245c00580c100be 0xc3206bc2c7019a 0x17c06080d701ea 0x33416389170016) (w 0x3061f381ea80bf 0xda066c1a9024d 0xf241dc81b710b6 0x1fbc3e2809f0b0e)) (q (w 0x18842c884cd04c6 0x187c3a486150e5e 0xee42124037898a 0x3dc019409f87f6) (w 0xc40bd40338512 0x35e12a82568063 0x273207ac1b30f3d 0x47e43388ab0686))))))) (q (q (q (q (q (q (w 0x6ac24e859f04fd 0x2772093c86509ea 0x1caa09fc81d0392 0xe02016c7a9005a) (w 0x1bfa0a4c3fd080e 0x10441a241718fa2 0x1cbc38d833b0926 0x136026868682f7)) (q (w 0x1cd20d4c4cf0541 0x7437041ad83e2 0xc35141af8da6 0x164419841b78d42) (w 0x1d2430b871f0c42 0x257c1c241c38c3e 0x5960b286868393 0x85a0e9c0bd0431))) (q (q (w 0x17434341df817a 0x1a9c02f869e80bb 0x8a606482f28447 0x9020cfc19f0d0d) (w 0x55c14b42418512 0x9461a188688493 0xa941db81cb0b69 0x188401285910a3e)) (q (w 0x131442188550b0e 0x202012c0a304c2 0xfc0ed4081802a 0xcfc1d741db8d46) (w 0x216404f887c84ff 0xa1e1a78396813f 0xb4a0f4c26303d1 0x4840fe429387fe)))) (q (q (q (w 0x2ce059815c83fb 0xeaa09fc1cd027d 0xb6c0bd415d84c6 0x51e21d814682f7) (w 0x1a1a0e6c4790d0d 0x11d4343429788f6 0x7be0f786868533 0x1a1a036c06d0d0d)) (q (w 0x19c343407380e6 0x196032868680cf 0x1a1a02dc05b0d0d 0x58c343406180c2) (w 0x8d611a868682c7 0x1a1a117c22f0d0d 0x1ac34341818302 0x6660cc868680d7))) (q (q (w 0x1a1a0c1c1830d0d 0x8e43434237846e 0x66e0cd86868473 0x1a1a0d0c1a10d0d) (w 0x6240b4419d833a 0x8f60c4823c82d3 0xa920c4c189047d 0x109211fc77b0622)) (q (w 0x128409641498292 0xf0a096c20f098a 0x186401b420f8462 0x129c0444037898a) (w 0x5820c6c207031a 0x15a405281ed0792 0x25c159850d0a2a 0x98c13f81ff014e))))) (q (q (q (q (w 0x70a052c8e30396 0xce430b871f067e 0x58630f87490852 0x26820e1c8cf0dbd) (w 0x54a0ffc857004e 0x9442186210022 0x960518261098a 0x3fe4ce80ff0231)) (q (w 0xe54125803f050d 0x4025824682a7 0x1aca000c55101de 0x540af404b807e) (w 0x9740f981bf0412 0x422077c5470356 0x1b1a014c029005e 0xbe04980ab11d2))) (q (q (w 0x52a123c16306b9 0x1b608b811500da 0x1e720a5c0ed0309 0xeea0c2c22b07ee) (w 0x58c10e424b8196 0x59410c41638196 0x46e033811a84c3 0x2e60d180b9033d)) (q (w 0x5e00c80170eb9 0x2a00cc25d04ad 0x174033819903a6 0x1c2409c86068333) (w 0x131430a871b0706 0xa3c24a87f08273 0x1064a780408347 0x1cdc44989e304c9)))) (q (q (q (w 0x133421d87d709ea 0x6840b2847c84af 0x38c11f41a18336 0x132431085910512) (w 0x99609d80dc847f 0x23604689c30269 0x4d600184b50db5 0x9633180250cf9)) (q (w 0x1aaa13fc7790cf1 0x4d43664287897a 0x3cc0bc8300826b 0x22ac0ae40f385b2) (w 0x57c096415d8032 0x217c14f88ab0a92 0x185c38f851f037a 0x29c26286210b22))) (q (q (w 0x15a40f6888b02ba 0x161c15281cb01de 0x147c0de861f0e92 0x18842c886170e3e) (w 0x3fa077c263098a 0x50c03982350f26 0x244418f80cc81ff 0x1c6c310853b117e)) (q (w 0x130c30f87490c2a 0x51c16f892c819b 0x50c05f412d8876 0x5760398237017f) (w 0x57e3bd822d0c0d 0x5b4395814b06b5 0x160400d862b0512 0xa7c0af401b83e2)))))) (q (q (q (q (q (w 0x147c28685130276 0x36c07080470b22 0x132442a88430c42 0x19ac03186428297) (w 0x9743fe40638312 0x5b60f3886282bf 0x19e20bcc1570319 0x994083407780ee)) (q (w 0x15aa083c1f1113e 0x194005404f809e 0x5f42da405b80b6 0x38406d80490a26) (w 0x164409d88551086 0x12626486210a3e 0x9a444683cd02c1 0x41a032c61f0e92))) (q (q (w 0x36e18b88d704aa 0xbac01c80350341 0x69c43389d4806b 0x43c02788448073) (w 0x1240de80a7012e 0x72c2c8851f0e3e 0x246430386210c2e 0x20e2027c263098a)) (q (w 0x29c04b853b064a 0x52c31081e7053e 0x38626485870c0e 0x41e26481590e01) (w 0x12bc37e414b896a 0x164428f813a82b3 0x7c407189928277 0x58625a86c281c7)))) (q (q (q (w 0x6361aa874509e5 0xa920d0c0670f15 0x12d4380410f821e 0x8b610f823c834f) (w 0x1d0a085c10b1321 0xcc355423590d2 0x12c433c81590db6 0x56436d40338dfa)) (q (w 0x9761a3873c847b 0x73407381ef0339 0x15412980e281cf 0x12b437b80850e02) (w 0x1bfc1f880b10dfe 0x1b9c019801d0d9a 0x15637e81590db6 0x1b3402a88f70cbd))) (q (q (w 0x1b6c00e80330dfe 0x4c4105405582b2 0x16c07340e385ae 0x61c153836f08aa) (w 0x604274834b0872 0x38c199818f0262 0x84c28083eb067a 0x2c202dc61b01a2)) (q (w 0xcc0e8805b045a 0x40c02a86fd0dfe 0x56436d801d0d9a 0x186c064865e80b7) (w 0x15402d86cd0dfe 0xcc0ac86db003a 0x1ac030800a8067 0xf241ac85e280ab))))) (q (q (q (q (w 0x1b6c131825c80b7 0xce01986fd02b2 0x632030c3cb0e01 0x8c005406b880a) (w 0x38e054803281a3 0xca073c6e70e02 0x42c13941318296 0x2bc052809701d2)) (q (w 0x238c0de80ef0396 0x164415f817104c6 0x1c7c310851f0a76 0x131430f87490c2e) (w 0x1bfc07384b50db6 0x12d436d81530066 0x1be2052c03301ce 0x25c03f40af869e))) (q (q (w 0x88415f8853038e 0x1d24310853b03f6 0x1bfc01984c70c3e 0x12d405286db02a6) (w 0x1b6a03fc03301ce 0x12d409a80a58632 0xb02074c03301ce 0x5bc2cb80410f8e)) (q (w 0xafc1b682e30abe 0x17d438d86210a76 0x187c3a485ab0c2a 0x1b6c16a80330982) (w 0xdfc25a84f101d2 0xcc03f80e7026a 0x11b203fc65f0dce 0xbda018c46b0062)))) (q (q (q (w 0x39e13c855f0c46 0x1b32074c2210065 0x24c055810b8c36 0x13e02786fe8297) (w 0xcc1e886db0362 0x1314310853b03ba 0x5be01983d10db6 0x52c3ca813f0091)) (q (w 0x1cbc2fa86210b22 0x12d438084c10c2a 0xcc0b7807f0db6 0x232a024c033009e) (w 0xe743eb876503ae 0x1c6c0bd89c500a6 0xcc00c82d50bea 0x57c4998256809f))) (q (q (w 0x27dc1eb80e7094e 0xc4c05380a30082 0x2714029804f0abe 0x1c7c310851f02f6) (w 0x16ac39785f50c2e 0x1c6c4a782d50c3e 0x15c01984c10c2a 0x1240d880030dfe)) (q (w 0xcc0b7807f083e 0x1fc0a582208083 0xc72024c0410066 0x1bfc13180e9014e) (w 0x197c01980410092 0x1a8c25a86b08083 0x1bec25a86d88093 0x1c1425a86de809f))))))))) (q (q (q (q (q (q (q (q (w 0x15e1be84dc80a7 0x1fe36a84b50dd5 0xe2051c1f1137d 0x27540af83b900ae) (w 0x90a01cc1f3037e 0x227c06e4057827e 0x76c35740dd83e2 0x9b40dd83a681cf)) (q (w 0x22241bd856681d3 0xca0a5c30f0a66 0x3d4484416f9226 0xaa40c940f584be) (w 0x1c7c00188ab0026 0x18542fa871b0c2e 0xcc263861f0b56 0x4e2b1859b05aa))) (q (q (w 0x5c633f875b0da5 0x1aec37688e90d95 0x1bd425a86d682f7 0x63625c86da830f) (w 0x69c36d418f8dee 0x67600386cc8327 0xcc0c781530dfd 0x6ee11f803282a7)) (q (w 0xe94094819710d5 0xa9412a80dc8253 0x37614588f301ea 0x36c04980ab02e1) (w 0x16440d6831701ba 0x188428f853b0b02 0x5c601984b5098a 0x4b621d88410259)))) (q (q (q (w 0x5c407184bd0091 0x3720b8c153072a 0x14ec2c08591062e 0xcc26286210a3e) (w 0x97c12a80a281bb 0x28a0d6c1f1113e 0xa943cf81b30502 0x164406d81ad0b0e)) (q (w 0x7c444f851f0a76 0xcc26286210b02 0x36e16680328147 0x36c0d6c135035d) (w 0x36e019817101c6 0x2ac01481ff0fd5 0x6be309803282e3 0x49c27c849d0369))) (q (q (w 0x1e52093c28b11da 0x116086804503da 0xc4496849305bd 0x14ec2c880448063) (w 0x147c06b81ab0ad2 0x11601984c30c42 0xa441b829d08dd 0xac25281f50a26)) (q (w 0x15842888545008a 0x35c30a85f50a76 0xcc26186210a3e 0xcc26186210276) (w 0x15842d080308057 0x1b8a018c1ab0a9e 0x24c08586b7005e 0x9c3f5402f8056))))) (q (q (q (q (w 0x188429d80290212 0xc442b86150bea 0x188428f80d71006 0x130c30a83950bea) (w 0x112a013c43b0066 0x8142cc824d057a 0x1efc014c43b02fa 0x16440178027014e)) (q (w 0x130c30b87150c42 0x54c06d80dd0066 0x17d402b40278082 0xcc26186150e5e) (w 0xc64018030805f 0x6ec015843b02e2 0xbc01380ab074a 0x147c29d8041072a))) (q (q (w 0x130c30a85f50c42 0xdda013c03302a6 0xcc26186210b02 0x15e14b83ac808b) (w 0x188428f80d70061 0xcc26186150bea 0x1b5c16880318876 0x154005802300ae)) (q (w 0x1b14338821305f2 0x7ac02286b5035e 0x8e01988cf0066 0x1644011813f10e9) (w 0x185439785f50c42 0xc2011c0330986 0xae017802b02e2 0x8c00180ab0376)))) (q (q (q (w 0x185429d85f5004e 0x36c01984c30c42 0x1a92011c04102a6 0x12f434f4027897a) (w 0x16040a78027033a 0x9e01984c30c42 0x14ec2c8851f0251 0x130c31080270156)) (q (w 0x12c35a40278066 0x9c46786da805f 0x54c06d80230066 0x1c36940238082) (w 0x9e25a86c30dd6 0xd8c218874f0b81 0x304370807d09fe 0x6b40f5802f007e))) (q (q (w 0x1c02017c033004e 0x8c017837f026a 0x8e019804101b6 0x1ba436080070385) (w 0x38c02086d10066 0x2ac015402f8046 0x18542fa86210a76 0x740dd8033098a)) (q (w 0x164429d851f0252 0xbc05584c50c42 0xae02081530066 0x8c01580cd00a5) (w 0x4f2017c03302a6 0x3c4014850d0246 0x25c02b86f3028e 0x25f43db800f0076)))))) (q (q (q (q (q (w 0x1b0401786e901ca 0x1c1409a801d0082 0x1c54310853b0b22 0x131430a85f50c2e) (w 0x54c011802b00a6 0x9d4379400f8066 0x1edc04989030726 0xbc374802507d2)) (q (w 0x185c29d8715001e 0x1c1409a84c50c42 0x8c360802b00a6 0x3e019804102a6) (w 0x1ad2011c033006e 0x12d4338402582c2 0x63402740298cfe 0x4d436940238046))) (q (q (w 0x1040e780228057 0x23aa011c033001e 0x210401c402f852e 0x11fc01781870876) (w 0x275404b83c9029a 0x147c00c815f037e 0x17d430b871f0c42 0x131430f87490c2a)) (q (w 0x3ba00cc0330056 0x6ac2d0854f025a 0x2b401280190ac2 0x161c0de80a30396) (w 0x104131850f11c6 0x147c29d8591001e 0x17d430b871f0c42 0x131430f87490c2a)))) (q (q (q (w 0x4ba00cc0330046 0x147c07440238792 0xbe30b871f0c42 0xcc02081cf0031) (w 0x12044244019801e 0x6f401e40318646 0x14ec2c8826310be 0x185c38f86210a3e)) (q (w 0x25c0538033098a 0x1314310853b0f6e 0xca01bc00f0066 0xee0078039878e) (w 0x10401d80270db5 0xf605580370032 0x43a003c0070db5 0x188401780b50b22))) (q (q (w 0x98c01984c510aa 0x1fc00381350da6 0xdc01e803b004a 0x3c01980410032) (w 0xcc13180e0800f 0x5e2003c007001e 0x156412482b50652 0x1c7c38a86210a3e)) (q (w 0x131430a871b0c2e 0x197a007c2630066 0xea437f4007800e 0x1b34019818f007e) (w 0x66019818f0006 0x6600c84b30e01 0xcc04980c90011 0x6437b4009800e))))) (q (q (q (q (w 0x204104401988c2 0xbe0038103040e 0xba01bc3890dfd 0xca01dc1f101f2) (w 0x89a01ec193020a 0x7f414480f3005e 0x188428f858103e2 0x10613180330986)) (q (w 0x22a40de83d50025 0x245409c885f0396 0x147c2c882630c22 0x130c30b871f0c42) (w 0xf435540138066 0xc64019403d8316 0x1141d4803c808b 0x98c01d403d8db6))) (q (q (w 0x6dc00188f302fe 0x160425f8135064e 0xf426286210a3e 0x764019403b8066) (w 0x4d41a8403b8076 0xea4022c033007a 0xcc05480448097 0x131404a8614809f)) (q (w 0x6405780450d66 0xcc01e804b003a 0x3fc309839a80af 0x1bfc02781eb00ae) (w 0xec01e80330096 0xee36d8045000e 0xdfc08180650589 0xec1ca8049000e)))) (q (q (q (w 0x6cc0468560807b 0xa9404d82ab0502 0xf402988f70052 0x227c30a85f50b22) (w 0x542c086fb03e2 0x1c177879f11ae 0x12d426186210a3e 0xec1ca80490032)) (q (w 0x10402940158066 0x5403f80270c36 0x235c04986fb06fe 0xe54024800705de) (w 0x12d426186210a3e 0x5601980190076 0xa6c003401981c6 0x24061838e804f))) (q (q (w 0x23cc016802f004e 0x16040f8828b035e 0xcc26186210a3e 0x23dc1e9400986fe) (w 0x6401c80090d5e 0x2600a8033000e 0x5607181a70075 0x23ec28980b30ddd)) (q (w 0x2ec2f4800b02fa 0x50c13e80690126 0x7c40198007097e 0x119436686e700ee) (w 0x1cbc00482ed024e 0x5dc28f859101ea 0xe5400a818f03e2 0xb430e86150bea))))))) (q (q (q (q (q (q (w 0x3b43d680d90516 0x130c310858111e6 0x23b200ac0330076 0xe1c17b849f08d2) (w 0x81428980170022 0x147c0b786bd02fa 0x187c2d586170bf2 0x794145802d0f5a)) (q (w 0x5dc39788f301da 0x17d41ca818f03e2 0x187431085810c2a 0x1b34019803b0986) (w 0x64c3558009002a 0x19e2004c03b072a 0x12f40044011835e 0x6c02440098076))) (q (q (w 0x5e07186e6802b 0x5c25a81310dd5 0x23cc1af8062802f 0xcc00484bf000e) (w 0x1604005800d002a 0x22dc31080d901fa 0x12fc0c484c3022a 0x48401983950012)) (q (w 0x12f400380170286 0x1fa43fa8032801b 0x12fc0c4811900b2 0x2400581010286) (w 0x1c05d80c50066 0x69c25e8017001a 0x361ca81930022 0x16042dc80118db6)))) (q (q (q (w 0x7c401984c30c42 0x904019800d01ce 0x22405b400d8066 0x83425381f5056e) (w 0x40c0ab89bd0b5e 0x147c2ac8617000e 0x130c30a871b0c42 0x1aaa00ac0330012)) (q (w 0x1d40ea400d801a 0x1bc08980fb0592 0xcc18c8010802f 0x17c00786488033) (w 0x1f2c001800705da 0x130c310859104c6 0x6e01980090022 0x1d2400d80eb0c89))) (q (q (w 0x164413187cb0c3e 0x130c37380190c42 0x6e01980090022 0x1c013c05f0d79) (w 0x1d24310859101d6 0x1b9c00c82630c3e 0xcc00480110986 0x3c00b86b8805b)) (q (w 0x44001800d0012 0x1c0a080c90066 0x18842c8802d01d6 0x64131861f0e92) (w 0x2400884c30dce 0x19b200bc01b0066 0x187c3a4805f01d6 0x5c310859104c6))))) (q (q (q (q (w 0x130c00386e70032 0x6e01980090022 0xc0048015001d 0x3e13180330022) (w 0x3c00b801b0ce9 0x19e400382290032 0xabc01386ee801f 0x130c30b801904de)) (q (w 0x1c00780330012 0x4ac196848e800f 0x4313813707aa 0xa340f3886f0a3a) (w 0x4c49c86110506 0x14fc2ac800d043e 0x1c30a871b0c42 0x1c7c007826f055e))) (q (q (w 0x4400484c30c2e 0xc36680190066 0x1322000c0330022 0x1e1458173030a) (w 0x26aa004c66b0cee 0x5ec14581730812 0x4067837f0446 0x52c127808e801b)) (q (w 0x16443a481970a66 0x225c310861f06b2 0x23dc004800d0992 0x96c3de8335076a) (w 0x862004c0010dfe 0x33c0b2800d846e 0x24380400f8002 0xef421f86e7096a)))) (q (q (q (w 0x437f84b9001e 0x294004c159097a 0x4e08880b08023 0x4436d80610dfa) (w 0x60c45740098012 0x24c06a82a510aa 0x8bc026826104a6 0x4626486210b22)) (q (w 0x8fc004c0090cbd 0x56400ac0a5050e 0x5600a86fc802f 0x186c0e882110665) (w 0x21405840198002 0x6437384ad0dee 0x5400b86db0012 0x2600a873d0dfe))) (q (q (w 0x59432f80cf0019 0x8ac37b400d8002 0x130c3f183f70972 0x1b6c37e80090516) (w 0x9a41a3400d801a 0x36088800c802b 0x5e00680430325 0x19e41fb83670289)) (q (w 0xa2447f82b90c9a 0xc1c00dc0f70ef2 0x64c00b86e70012 0x1bf4000800d001e) (w 0x12006c23f0cbe 0x1bf2002c7790512 0x642006c6ab001a 0x1c02007c00101a6)))))) (q (q (q (q (q (w 0x96c25b83b50fb6 0x197c000820f04a6 0x4200bc009001a 0x12f436d40118002) (w 0x22016c00d004f 0xbe00b802d039e 0xbc35e800f0dcd 0x1edc42f80a0801f)) (q (w 0x164433c876d03c6 0x5b4310853b10a6 0x3c00880090986 0x5d40168017001a) (w 0x5c0068011005a 0x1b6c257800d8dfa 0x116416581c4801f 0x8e40e6821508b6))) (q (q (w 0x3400484db02ca 0x5cc4b840118002 0x5041008940802f 0x5c32e864b0476) (w 0x54414584ad01a6 0x1f3431d85810802 0x1e4433640178002 0x1fdc456402d82b6)) (q (w 0x18ec2c88017005a 0x5e25684db0f9a 0x2400b805f0cbd 0xd5c1b14017801a) (w 0x34163847702ce 0x5433c402d8002 0x1b9c32f802f8452 0x24008800f002e)))) (q (q (q (w 0x1af401686e6802f 0x1bdc00480df00e2 0x5c145800d095a 0x32004c011001e) (w 0x2762004c0090e7a 0x230c18188790122 0x14dc24a85670626 0x17dc03582e300b6)) (q (w 0x133416a80510802 0x2600486aa801f 0x2600484b10019 0x3600580670171) (w 0x8aa008c1350df9 0x5e1458173135e 0x1bf40048135020d 0x2f4068807a805b))) (q (q (w 0xce00080930196 0x7e201cc181033d 0x12bc195403b8012 0x1b3201ec0090d9a) (w 0xf401640418012 0x7e00f821c805b 0x7a022c09d08b5 0x2a00fc0010012)) (q (w 0x12e00081010496 0x862026c0010429 0x410b404f8002 0x15e000821a80a7) (w 0x96a02cc00101a5 0x434c405b8002 0x186000876280bf 0x702031c0010529))))) (q (q (q (q (w 0x413b40658002 0x1a600083be80cf 0x22a035c0010781 0x41e1406f8002) (w 0x1d600082b080e3 0xc1a03bc00106b9 0x4118407b8002 0x206000823280fb)) (q (w 0x33a044c001018d 0x411c408b8002 0x23e0008164811b 0x77a048c001046d) (w 0x40e940938002 0x25e0008198812b 0x57204dc00102c5 0x405f409d8002))) (q (q (w 0x28e00082468143 0x32000c0010069 0x24404a829711f6 0x17401c4035811e) (w 0x25400f800d00ce 0x66a006c08f0122 0x7e145816b0b92 0x12c25283f71105)) (q (w 0xa2c00f82251356 0x16440478091012a 0x18542fa86210b02 0xd40068097098e) (w 0x1b9c37e865f0122 0x1184016803d0db6 0x36020801d0dfe 0x3436d800702b1)))) (q (q (q (w 0x740c98041003a 0xbf43fc40078082 0x129c0fb81c8801b 0x1d9c0d183530546) (w 0x13340b9882d0516 0x1c7c31085810b22 0x130c30a872f0c2e 0x4740d4811e803f)) (q (w 0x185c38f83790606 0xe626186150e5e 0xe41e78033009d 0x1c7c24a89850546) (w 0x1f8c46585910bf2 0x133414586210c2e 0x1bf435e81930986 0x10fc1ca84af006a))) (q (q (w 0x23c01686e708c2 0x114026402d8122 0x23c00481cd00de 0xb436d40338122) (w 0x10401986fd0006 0xb632f800709b6 0x10fc09a801f0e01 0x3436d40098012)) (q (w 0x1bf439e828b095e 0x1c01681730012 0x99c12840078082 0x21c3f188cb04b2) (w 0x1bf4001818c8013 0x10400386f7095a 0x1b6a003c159047e 0x1e35580070076)))))))) (q (q (q (q (q (q (w 0x1b82006c02b0d9d 0x45200fc6dd026a 0x2240a180a10342 0x10400e80268057) (w 0x2a43734007800e 0x24403640278dfa 0x3f43e08068805b 0x18c045802d0202)) (q (w 0x4cc02940338122 0x4cc08d4035822a 0x40407e80530016 0x24402d808b006a) (w 0x1c37740338066 0x9e0dc8026806b 0x9c37e81b1006d 0x1bfc0d886fc806f))) (q (q (w 0x28c07d802c8073 0x1b3c02f86ad00d6 0x1bfc00e81d90cc2 0x1092016c037004e) (w 0xa141b08749073e 0x1f8c0aa86170c3e 0x1bbc200843b0982 0x80c37b403b800e)) (q (w 0x9c01686fd0076 0xb6013826b006e 0x1c4c08b80730d79 0x109413d85df01b2) (w 0x184145805b076a 0x12b420086f70cbe 0xe54016832b011a 0x21437b4037804e)))) (q (q (q (w 0xb42568027006e 0x9c1ca832b0d9a 0x1bfa016c02d0162 0x1b3a01bc0270106) (w 0x9c00e80370152 0xda40b6809e803b 0x1d2419086150e5e 0x185c38f84cd0c3e)) (q (w 0xde0138401098a 0xbec01083b50725 0x1dc03281e902d2 0x17c08886ad00fa) (w 0xdfc01380370cc2 0x8600e802d000e 0x11c2518957089d 0xcdc0a6850d0732))) (q (q (w 0x147442981a5084e 0x17343a4876500ae 0x96426f853b0e2a 0x18dc31c83b904a6) (w 0x201c43c863b0c6a 0x1004390837f0e1a 0x16414884cd06e6 0x100437889370cf6)) (q (w 0xee00382ed099a 0x8d201ec3750131 0xa4c12c83030046 0x1afc028800f062a) (w 0x1bc41b9803d0076 0x9c2668401006e 0x740168021000e 0x1b3c1e2836a801f))))) (q (q (q (q (w 0x7400784cd006e 0x4c013400f805a 0xd04379400f801e 0x1b9a009c0070de2) (w 0xb9c000400f801e 0x17408c842b0746 0x24c00582e90202 0x1d340f082530136)) (q (w 0x18842c884bf101a 0x12e400780910986 0xf42000c6ff0cbe 0x1b6c00084c3002e) (w 0x1d92000c6db050e 0xd0c20780090062 0x1fd446587e3103a 0x185439787150522))) (q (q (w 0x2204310859110b6 0x133426186170e3e 0x8fc11e8001006a 0x611e86db050e) (w 0xbc01c40098222 0x3c37e80030d9a 0x437e80790002 0x3e0078019002f)) (q (w 0x94c33c805900a5 0x1bfc0008347002a 0x243558081001e 0x600081f9002e) (w 0x19d2004c4c30cc1 0x10c37182290ef2 0x1c0c386f5026a 0x1bd425a80130002)))) (q (q (q (w 0x196c00080070de2 0x12d40098195000e 0x1c37886a70dea 0x12d4332400f8002) (w 0x404880138cae 0x5e0008192802b 0xcc33240198072 0x195a00ec0010dc2)) (q (w 0x5400e84b500e2 0x4e0008012803b 0x72010c09100e1 0x124144860704a6) (w 0x52200ec001083e 0x7400683c51066 0x187c3a486170032 0x76000800f0986))) (q (q (w 0x274011c7790051 0x8a013c0010026 0xa2011c0010452 0x3400f80750056) (w 0x1fc01380250046 0x640098049003a 0x1bf40008015001e 0x3c0ca8018801f)) (q (w 0x3e37e80010092 0x10c373809d0cbd 0x10c3734013801e 0x4c32a8229002b) (w 0x40078003001a 0x1c6c310858105c2 0x9fc00784c30c2a 0x12006c6ab0032)))))) (q (q (q (q (w 0x3435584c30006 0xe37e800f0032 0xe00180010315 0x2a002c0010e01) (w 0xb0c17c80550616 0xa6402c834d05ba 0x10c373865d0c9e 0x2c04e80148017)) (q (w 0x1bfc13f81350006 0x1bfa005c135007e 0x2c090803f04fe 0x1400b86ab026a) (w 0x3602180168017 0x1e3c271848107ad 0x235438f8413081a 0x3dc14486170572))) (q (q (w 0x8433a82530982 0xdfc00686e70452 0x4d400b803f0dfe 0x492007c007000a) (w 0x104c20688811136 0xae446a84a503ee 0x1bfc07b82890b72 0x1c09a865b007e)) (q (w 0x185c2c087150e3e 0x3c32a80090c42 0x1aac0058005002e 0x5c01f86ff0ef2) (w 0x8fc3558005026a 0x912003c6fd0d56 0xe00080070006 0xe00184ab0009)))) (q (q (w 0x1b9a003c1950071 0x438083cb001a 0x2400082708013 0x1bf400d80388013) (w 0x197c00b807b0956 0xe00180010e02 0xc25f80070325 0x1bf425b80010d56)) (q (w 0x2438086cd0956 0x441bf80018002 0x419584af000a 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h56 h58 h59 h64 h79 h108 h120 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2751832 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1294,Z2388,Z3817⟩,⟨Z401,(R u32 Z1554 32),Z2770,Z4017⟩,⟨Z547,Z1851,Z3302,(R (R Z4164 u56 56) u120 120)⟩,⟨Z968,Z2135,Z3579,Z968⟩⟩,⟨⟨(R u65 Z71 65),Z1353,Z2437,Z3864⟩,⟨Z470,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u57 Z2925 57),Z4054⟩,⟨Z671,(R u37 Z1908 37),Z3341,Z671⟩,⟨Z1040,(R u123 Z2215 123),Z3645,Z1040⟩⟩,⟨⟨Z150,(R u21 Z1449 21),Z2547,Z3901⟩,⟨Z492,(R Z1737 u33 33),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4112⟩,⟨Z814,(R u37 Z1971 37),Z3460,Z814⟩,⟨(R u85 Z1107 85),Z2339,Z3703,(R u85 Z1107 85)⟩⟩,⟨⟨Z177,(R u32 Z1512 32),Z2594,Z3937⟩,⟨(R u15 Z517 15),(R Z1788 u33 33),(R (R Z3179 u58 58) u64 64),Z4132⟩,⟨(R Z908 u17 17),(R Z2035 u56 56),Z3524,(R Z908 u17 17)⟩,⟨Z1182,Z2361,Z3759,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1311 u28 28) u58 58),(R u15 Z2392 15),Z3824⟩,⟨(R u1 Z420 1),(R u32 (R u15 Z1559 15) 32),Z2796,Z4032⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1868 u108 108),Z3318,(R (R Z589 u28 28) u44 44)⟩,⟨Z989,(R (R Z2143 u44 44) u58 58),Z3614,Z989⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1365 u28 28) u59 59),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3872⟩,⟨Z474,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4058⟩,⟨Z689,(R u37 Z1913 37),Z3385,Z689⟩,⟨(R u21 Z1050 21),(R u37 Z2285 37),Z3656,(R u21 Z1050 21)⟩⟩,⟨⟨Z156,(R u21 Z1458 21),(R (R Z2562 u52 52) u58 58),Z3910⟩,⟨Z498,Z1753,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4116⟩,⟨(R (R Z824 u79 79) u96 96),(R u101 Z1985 101),Z3491,(R (R Z824 u79 79) u96 96)⟩,⟨(R u21 Z1130 21),Z2343,Z3713,(R u21 Z1130 21)⟩⟩,⟨⟨Z182,(R u32 Z1516 32),Z2613,Z3944⟩,⟨Z521,Z1809,(R (R Z3205 u122 122) u125 125),Z4139⟩,⟨(R Z932 u81 81),Z2048,Z3546,(R Z932 u81 81)⟩,⟨(R u32 Z1196 32),Z2368,Z3765,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1326,Z2399,Z3835⟩,⟨(R u65 Z443 65),(R u32 (R u15 Z1563 15) 32),Z2806,Z4039⟩,⟨Z612,(R u37 Z1879 37),Z3323,Z612⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3619,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z104 1),Z1423,(R Z2482 u108 108),Z3880⟩,⟨Z478,Z1724,(R u123 (R u121 Z3029 121) 123),Z4064⟩,⟨Z709,(R u101 Z1934 101),Z3412,Z709⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2304 101),Z3665,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z161,(R u85 Z1481 85),(R (R Z2567 u52 52) u58 58),Z3923⟩,⟨Z503,Z1765,(R u57 Z3112 57),Z4122⟩,⟨Z895,Z2009,Z3501,Z895⟩,⟨(R u21 Z1141 21),Z2347,Z3722,(R u21 Z1141 21)⟩⟩,⟨⟨Z186,Z1525,(R (R Z2619 u52 52) u59 59),Z3951⟩,⟨Z528,Z1822,Z3211,Z4145⟩,⟨Z944,(R Z2061 u120 120),Z3564,Z944⟩,⟨(R u57 Z1239 57),Z2374,Z3776,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1338 u89 89) u122 122),Z2411,Z3860⟩,⟨Z463,Z1571,(R (R Z2830 u53 53) u56 56),Z4047⟩,⟨(R Z616 u108 108),(R u101 Z1895 101),Z3331,(R Z616 u108 108)⟩,⟨Z1031,(R (R Z2191 u44 44) u59 59),Z3639,Z1031⟩⟩,⟨⟨(R u65 Z130 65),Z1435,(R Z2487 u108 108),Z3885⟩,⟨Z484,Z1729,(R u123 (R u121 Z3039 121) 123),Z4106⟩,⟨(R u15 Z743 15),(R u37 Z1960 37),Z3436,(R u15 Z743 15)⟩,⟨(R u21 Z1081 21),Z2332,Z3680,(R u21 Z1081 21)⟩⟩,⟨⟨Z172,(R u32 Z1504 32),(R (R Z2589 u113 113) u122 122),Z3931⟩,⟨Z512,Z1775,(R Z3129 u53 53),Z4126⟩,⟨Z899,Z2022,Z3515,Z899⟩,⟨Z1154,Z2353,Z3746,Z1154⟩⟩,⟨⟨(R u15 Z308 15),Z1545,Z2688,(R (R Z3957 u56 56) u120 120)⟩,⟨Z532,(R (R Z1843 u44 44) u52 52),(R (R Z3236 u59 59) u64 64),Z4152⟩,⟨Z956,(R u57 Z2076 57),Z3570,Z956⟩,⟨(R u57 Z1251 57),Z2383,Z3789,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1296,(R u15 Z2389 15),Z3820⟩,⟨Z402,(R u32 (R u15 Z1556 15) 32),Z2771,Z4018⟩,⟨Z565,(R Z1865 u108 108),(R (R Z3312 u96 96) u120 120),Z4166⟩,⟨Z970,(R (R Z2138 u44 44) u58 58),Z3589,Z970⟩⟩,⟨⟨Z88,Z1355,(R (R Z2456 u44 44) u64 64),Z3866⟩,⟨Z471,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u57 Z2926 57),Z4055⟩,⟨Z677,(R u37 Z1910 37),Z3351,Z677⟩,⟨Z1041,(R (R Z2218 u105 105) u108 108),Z3649,Z1041⟩⟩,⟨⟨Z151,(R u21 Z1452 21),Z2548,Z3902⟩,⟨Z495,Z1749,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4113⟩,⟨Z816,(R u37 Z1972 37),Z3467,Z816⟩,⟨(R u85 Z1109 85),Z2340,Z3708,(R u85 Z1109 85)⟩⟩,⟨⟨Z178,(R u32 Z1513 32),Z2606,Z3938⟩,⟨(R u15 Z518 15),Z1796,(R (R Z3180 u58 58) u64 64),Z4133⟩,⟨Z923,Z2042,Z3525,Z923⟩,⟨(R u32 Z1187 32),Z2362,Z3760,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1312 u28 28) u58 58),Z2394,Z3825⟩,⟨Z429,(R u32 Z1560 32),Z2797,Z4033⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1869 u108 108),Z3319,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z990,Z2161,Z3615,Z990⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1366 u28 28) u59 59),Z2465,Z3874⟩,⟨Z475,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u123 (R u121 Z3026 121) 123),(R (R Z4061 u56 56) u120 120)⟩,⟨(R Z695 u16 16),(R u37 Z1914 37),Z3388,(R Z695 u16 16)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2287 37),Z3658,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z157,(R u21 Z1462 21),(R (R Z2563 u52 52) u58 58),Z3911⟩,⟨Z499,Z1755,(R (R Z3104 u108 108) u122 122),Z4117⟩,⟨(R (R Z827 u79 79) u96 96),(R u101 Z1986 101),Z3495,(R (R Z827 u79 79) u96 96)⟩,⟨(R u21 Z1131 21),Z2344,Z3716,(R u21 Z1131 21)⟩⟩,⟨⟨Z183,Z1517,(R (R Z2615 u52 52) u59 59),Z3945⟩,⟨Z522,(R Z1814 u97 97),(R (R Z3207 u122 122) u125 125),Z4140⟩,⟨Z936,Z2052,Z3547,Z936⟩,⟨(R u32 Z1199 32),Z2371,Z3773,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1331,(R u15 Z2400 15),Z3854⟩,⟨Z459,(R u15 Z1565 15),Z2823,Z4041⟩,⟨(R Z613 u108 108),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3325,(R Z613 u108 108)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2169 u108 108) u122 122),Z3620,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z116 65),Z1424,(R Z2483 u108 108),Z3881⟩,⟨Z479,Z1726,(R u123 (R u121 Z3036 121) 123),Z4103⟩,⟨Z713,(R u101 Z1937 101),Z3417,Z713⟩,⟨(R u21 Z1077 21),(R (R Z2325 u105 105) u125 125),Z3666,(R u21 Z1077 21)⟩⟩,⟨⟨Z162,Z1500,Z2579,Z3924⟩,⟨Z504,Z1770,(R u57 Z3117 57),Z4123⟩,⟨Z896,Z2011,Z3505,Z896⟩,⟨(R u21 Z1142 21),Z2348,Z3733,(R u21 Z1142 21)⟩⟩,⟨⟨Z187,Z1533,Z2677,Z3952⟩,⟨(R u15 Z529 15),Z1825,(R (R Z3232 u59 59) u64 64),Z4146⟩,⟨Z945,(R u57 Z2067 57),Z3566,Z945⟩,⟨(R u57 Z1242 57),Z2375,Z3780,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1339 u89 89) u122 122),Z2413,Z3861⟩,⟨Z465,(R u15 Z1572 15),(R (R Z2854 u117 117) u120 120),Z4048⟩,⟨(R Z617 u108 108),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3333,(R Z617 u108 108)⟩,⟨Z1036,(R (R Z2193 u44 44) u59 59),Z3641,Z1036⟩⟩,⟨⟨Z141,Z1436,(R u57 Z2490 57),Z3886⟩,⟨Z486,Z1732,(R u123 (R u121 Z3040 121) 123),Z4107⟩,⟨(R (R u15 Z745 15) u16 16),(R u37 Z1961 37),Z3439,(R (R u15 Z745 15) u16 16)⟩,⟨(R u21 Z1083 21),Z2333,Z3689,(R u21 Z1083 21)⟩⟩,⟨⟨Z173,Z1506,(R (R Z2591 u113 113) u122 122),Z3932⟩,⟨(R u15 Z513 15),Z1782,Z3158,(R (R Z4129 u56 56) u120 120)⟩,⟨Z901,Z2026,Z3517,Z901⟩,⟨(R u85 Z1156 85),Z2354,Z3749,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z323 u5 5),Z1546,Z2689,Z3958⟩,⟨Z541,(R (R Z1844 u44 44) u52 52),(R Z3261 u125 125),Z4153⟩,⟨(R Z957 u17 17),(R u57 Z2080 57),Z3572,(R Z957 u17 17)⟩,⟨(R Z1256 u17 17),Z2385,Z3792,(R Z1256 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1305,Z2390,Z3821⟩,⟨(R u1 Z408 1),(R u32 Z1557 32),(R (R Z2776 u53 53) u56 56),Z4025⟩,⟨Z567,(R Z1866 u108 108),(R (R Z3315 u96 96) u120 120),Z4167⟩,⟨Z971,(R (R Z2140 u44 44) u58 58),Z3599,Z971⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1363 u28 28) u59 59),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3868⟩,⟨Z472,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u57 Z2927 57),Z4056⟩,⟨Z678,(R u37 Z1911 37),Z3352,Z678⟩,⟨(R u21 Z1044 21),(R u37 Z2278 37),Z3651,(R u21 Z1044 21)⟩⟩,⟨⟨Z152,(R u21 Z1455 21),Z2551,Z3906⟩,⟨Z496,Z1750,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4114⟩,⟨Z818,(R u37 Z1974 37),Z3488,Z818⟩,⟨(R u85 Z1111 85),Z2341,Z3710,(R u85 Z1111 85)⟩⟩,⟨⟨Z179,(R u32 Z1514 32),Z2607,Z3939⟩,⟨(R u15 Z519 15),Z1798,(R (R Z3181 u58 58) u64 64),Z4134⟩,⟨Z924,Z2044,Z3528,Z924⟩,⟨(R u32 Z1190 32),Z2366,Z3762,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1314 u28 28) u58 58),(R u15 Z2395 15),Z3830⟩,⟨(R u65 Z434 65),(R u32 (R u15 Z1561 15) 32),(R (R Z2802 u117 117) u120 120),Z4034⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z1870 u108 108),Z3321,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z995,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3616,Z995⟩⟩,⟨⟨(R u1 Z102 1),(R Z1388 u89 89),Z2471,Z3875⟩,⟨Z476,Z1712,(R u123 (R u121 Z3027 121) 123),Z4062⟩,⟨Z698,(R u37 Z1915 37),Z3399,Z698⟩,⟨(R u85 Z1060 85),(R u37 Z2290 37),Z3661,(R u85 Z1060 85)⟩⟩,⟨⟨Z158,Z1470,(R (R Z2565 u52 52) u58 58),(R (R Z3914 u56 56) u120 120)⟩,⟨Z500,Z1758,(R u57 Z3106 57),(R (R Z4120 u56 56) u120 120)⟩,⟨Z883,(R u101 Z1987 101),Z3496,Z883⟩,⟨(R u21 Z1133 21),Z2345,Z3719,(R u21 Z1133 21)⟩⟩,⟨⟨Z184,Z1518,(R (R Z2616 u52 52) u59 59),Z3949⟩,⟨(R u15 Z524 15),Z1818,(R (R Z3209 u122 122) u125 125),Z4141⟩,⟨Z941,Z2055,Z3557,Z941⟩,⟨(R Z1205 u56 56),Z2372,Z3774,(R Z1205 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1336 u89 89) u122 122),(R u15 Z2401 15),Z3858⟩,⟨Z460,Z1566,Z2824,Z4042⟩,⟨(R Z614 u108 108),(R u101 Z1889 101),Z3327,(R Z614 u108 108)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2170,Z3632,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z118 65),Z1428,(R Z2484 u108 108),Z3882⟩,⟨Z480,Z1727,(R u123 (R u121 Z3037 121) 123),Z4104⟩,⟨(R u15 Z736 15),Z1958,Z3420,(R u15 Z736 15)⟩,⟨(R u21 Z1078 21),Z2329,Z3668,(R u21 Z1078 21)⟩⟩,⟨⟨Z163,(R u32 Z1501 32),Z2586,Z3928⟩,⟨Z505,Z1773,(R u57 Z3118 57),Z4124⟩,⟨Z897,Z2016,Z3506,Z897⟩,⟨(R u21 Z1143 21),Z2349,Z3742,(R u21 Z1143 21)⟩⟩,⟨⟨Z284,Z1536,Z2683,Z3953⟩,⟨(R u15 Z530 15),(R (R Z1839 u44 44) u52 52),(R (R Z3233 u59 59) u64 64),Z4147⟩,⟨Z946,(R u57 Z2070 57),Z3568,Z946⟩,⟨(R u57 Z1245 57),Z2379,Z3784,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1340 u122 122),Z2416,Z3862⟩,⟨Z466,(R u15 Z1573 15),(R u57 Z2923 57),Z4049⟩,⟨(R Z643 u5 5),(R u37 Z1906 37),Z3337,(R Z643 u5 5)⟩,⟨Z1038,(R (R Z2194 u44 44) u59 59),Z3642,Z1038⟩⟩,⟨⟨Z146,(R Z1441 u96 96),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3895⟩,⟨Z488,(R Z1734 u33 33),(R u123 (R u121 Z3041 121) 123),(R (R Z4110 u56 56) u120 120)⟩,⟨(R (R u15 Z747 15) u16 16),(R u37 Z1969 37),Z3449,(R (R u15 Z747 15) u16 16)⟩,⟨(R u21 Z1085 21),Z2335,Z3690,(R u21 Z1085 21)⟩⟩,⟨⟨Z175,Z1507,(R (R Z2592 u113 113) u122 122),Z3933⟩,⟨Z515,Z1785,Z3166,Z4130⟩,⟨Z903,Z2029,Z3519,Z903⟩,⟨(R u85 Z1157 85),Z2356,Z3756,(R u85 Z1157 85)⟩⟩,⟨⟨Z333,(R Z1547 u96 96),(R Z2694 u120 120),Z3959⟩,⟨Z542,Z1845,Z3291,(R (R Z4162 u56 56) u120 120)⟩,⟨(R Z959 u17 17),(R Z2086 u33 33),Z3575,(R Z959 u17 17)⟩,⟨Z1288,(R u15 Z2386 15),Z3810,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1310 u28 28) u58 58),(R u15 Z2391 15),Z3823⟩,⟨(R u1 Z414 1),(R u32 Z1558 32),(R (R Z2777 u53 53) u56 56),(R (R Z4030 u56 56) u120 120)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1867,Z3317,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R Z988 u81 81),(R (R Z2141 u44 44) u58 58),Z3613,(R Z988 u81 81)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1364 u28 28) u59 59),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3871⟩,⟨Z473,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u57 Z2928 57),Z4057⟩,⟨Z681,(R u37 Z1912 37),Z3359,Z681⟩,⟨(R u21 Z1046 21),(R u37 Z2284 37),Z3654,(R u21 Z1046 21)⟩⟩,⟨⟨Z155,(R u21 Z1456 21),Z2560,Z3909⟩,⟨Z497,Z1752,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4115⟩,⟨Z821,Z1983,Z3489,Z821⟩,⟨Z1129,Z2342,Z3712,Z1129⟩⟩,⟨⟨Z181,(R u32 Z1515 32),Z2610,Z3943⟩,⟨Z520,Z1800,(R (R Z3184 u58 58) u64 64),(R (R Z4137 u56 56) u120 120)⟩,⟨Z929,Z2046,Z3540,Z929⟩,⟨(R u32 Z1193 32),Z2367,Z3763,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1325,(R u15 Z2398 15),Z3833⟩,⟨(R u65 Z437 65),(R u32 Z1562 32),(R (R Z2803 u117 117) u120 120),Z4038⟩,⟨Z602,(R u37 Z1873 37),Z3322,Z602⟩,⟨Z1001,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3618,Z1001⟩⟩,⟨⟨(R u1 Z103 1),Z1422,Z2476,Z3876⟩,⟨Z477,Z1723,(R u123 (R u121 Z3028 121) 123),Z4063⟩,⟨Z700,(R u101 Z1933 101),Z3408,Z700⟩,⟨(R u85 Z1062 85),Z2299,Z3663,(R u85 Z1062 85)⟩⟩,⟨⟨Z159,(R u85 Z1475 85),(R Z2566 u58 58),Z3918⟩,⟨Z501,(R Z1760 u97 97),(R u57 Z3111 57),Z4121⟩,⟨Z894,(R u101 Z1997 101),Z3500,Z894⟩,⟨(R u21 Z1140 21),Z2346,Z3721,(R u21 Z1140 21)⟩⟩,⟨⟨Z185,Z1519,(R (R Z2618 u52 52) u59 59),Z3950⟩,⟨(R u15 Z525 15),Z1819,(R Z3210 u122 122),(R (R Z4144 u56 56) u120 120)⟩,⟨Z943,(R Z2060 u120 120),Z3560,Z943⟩,⟨Z1214,Z2373,Z3775,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1337 u89 89) u122 122),Z2409,Z3859⟩,⟨Z462,(R u15 Z1570 15),(R (R Z2829 u53 53) u56 56),(R (R Z4046 u56 56) u120 120)⟩,⟨(R Z615 u108 108),(R u101 Z1891 101),Z3328,(R Z615 u108 108)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2188,Z3635,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z125 65),Z1434,Z2485,Z3883⟩,⟨Z481,Z1728,(R u123 (R u121 Z3038 121) 123),Z4105⟩,⟨(R u15 Z740 15),(R u37 Z1959 37),Z3432,(R u15 Z740 15)⟩,⟨(R u21 Z1080 21),Z2330,Z3670,(R u21 Z1080 21)⟩⟩,⟨⟨Z164,(R u32 Z1503 32),(R (R Z2588 u113 113) u122 122),Z3930⟩,⟨Z506,Z1774,(R u57 Z3124 57),Z4125⟩,⟨Z898,Z2020,Z3510,Z898⟩,⟨(R u21 Z1144 21),Z2351,Z3745,(R u21 Z1144 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1544,Z2687,Z3954⟩,⟨(R u15 Z531 15),(R (R Z1842 u44 44) u52 52),(R (R Z3234 u59 59) u64 64),(R (R Z4150 u56 56) u120 120)⟩,⟨Z954,(R u57 Z2074 57),Z3569,Z954⟩,⟨(R u57 Z1248 57),Z2382,Z3787,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1341,Z2435,Z3863⟩,⟨Z469,(R u32 Z1608 32),(R u57 Z2924 57),Z4053⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1907 37),Z3339,(R (R Z665 u69 69) u79 79)⟩,⟨Z1039,(R (R Z2195 u44 44) u59 59),Z3644,Z1039⟩⟩,⟨⟨Z149,(R Z1442 u96 96),Z2541,Z3896⟩,⟨Z489,(R Z1735 u33 33),Z3052,Z4111⟩,⟨(R (R u15 Z748 15) u16 16),(R u37 Z1970 37),Z3458,(R (R u15 Z748 15) u16 16)⟩,⟨Z1102,Z2336,Z3694,Z1102⟩⟩,⟨⟨Z176,(R u32 Z1511 32),(R Z2593 u122 122),(R (R Z3936 u56 56) u120 120)⟩,⟨Z516,(R Z1787 u33 33),Z3178,Z4131⟩,⟨(R Z906 u17 17),(R Z2034 u56 56),Z3521,(R Z906 u17 17)⟩,⟨(R u85 Z1159 85),Z2358,Z3758,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z377 u16 16),Z1553,Z2753,Z3960⟩,⟨Z546,Z1850,Z3293,(R (R Z4163 u56 56) u120 120)⟩,⟨(R Z962 u17 17),Z2117,Z3578,(R Z962 u17 17)⟩,⟨Z1293,Z2387,Z3816,Z1293⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
