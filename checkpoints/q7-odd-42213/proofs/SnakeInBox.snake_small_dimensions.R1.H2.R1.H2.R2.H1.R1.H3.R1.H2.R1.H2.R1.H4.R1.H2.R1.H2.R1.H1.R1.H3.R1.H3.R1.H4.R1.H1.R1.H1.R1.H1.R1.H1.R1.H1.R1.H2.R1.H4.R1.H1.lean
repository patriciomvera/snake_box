import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2743073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1490998) (lf 57349) (lf 57349)) (lf 12684992653) (lf 7583965263) (lf 132507192107241)) (node (lf 112710479126669) (lf 32988906012708) (lf 136354476007638) (lf 2072701)) (node (lf 2214780937) (lf 68723570745373) (lf 53332690051105) (lf 3178765)) (node (lf 25841275035655) (lf 56630687883271) (lf 136904835915945) (lf 3195211))) (node (node (node (lf 9463472261) (lf 136350717116456) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 123709085556881) (lf 679987)) (node (lf 7674638256168252850312) (lf 30239992635415) (lf 1810525) (lf 2089087)) (node (lf 51129505521685) (lf 139100905971885) (lf 9445746396616225063072) (lf 3293467)) (node (lf 127004935774343) (lf 745549) (lf 68726792429645) (lf 3293535))) (node (node (node (lf 9597689991) (lf 131953610063926) (lf 9597689991) (lf 9597689991)) (lf 11215841098488869093392) (lf 14698569875) (lf 16712130743)) (node (lf 1220629) (lf 12416639157) (lf 16980386013) (lf 9408965512754617893054)) (node (lf 6509830161) (lf 12819341497) (lf 130307766132901) (lf 3162411)) (node (lf 101716705222823) (lf 14832771277) (lf 1957999) (lf 3309935))) (node (node (node (lf 1140924421) (lf 139653010145376) (lf 1140924421) (lf 1140924421)) (lf 3959857203) (lf 51682885648406) (lf 1121531562716496056)) (node (lf 810733704834072708) (lf 8254906427) (lf 69825364451415) (lf 17249050849)) (node (lf 10773348923201055662084) (lf 1153025970560958624) (lf 60480052314150) (lf 3309885)) (node (lf 1532079) (lf 7449862223) (lf 132507191861423) (lf 138548129792016)))) (node (node (node (node (lf 1106053) (lf 1884262) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 7583965261) (lf 132507057856721)) (node (lf 918828892453707908) (lf 101716973740181) (lf 8255152219) (lf 68727664902236)) (node (lf 1476558856) (lf 12685107357) (lf 53332622934048) (lf 3211535)) (node (lf 56627600613383) (lf 127007486173319) (lf 136905372803241) (lf 3342667))) (node (node (node (lf 11074117765) (lf 117659824472116) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 1080987069898670224) (lf 2023635)) (node (lf 3422724115) (lf 30239925518358) (lf 68725987057741) (lf 69827176415294)) (node (lf 88521223397525) (lf 69823216705591) (lf 15504023779) (lf 3277089)) (node (lf 819750800968704134) (lf 1794253) (lf 13429788191944442740780) (lf 3228003))) (node (node (node (lf 10134610055) (lf 123159664394326) (lf 10134610055) (lf 10134610055)) (lf 11879702673) (lf 14832836757) (lf 16577781975)) (node (lf 1946329093) (lf 16711622839) (lf 139103322218653) (lf 17249067261)) (node (lf 15100813469) (lf 12819243169) (lf 1062977070778040484) (lf 3309867)) (node (lf 6789194545579406164104) (lf 15906480325) (lf 69826572574799) (lf 3219847))) (node (node (node (lf 139273) (lf 138553766936676) (lf 139273) (lf 139273)) (lf 11289668611578937106450) (lf 122610110881943) (lf 8389615707)) (node (lf 3691175943) (lf 16845873339) (lf 12913288357382577635406) (lf 17248952545)) (node (lf 125905692598437) (lf 6778560517) (lf 131407143297191) (lf 3326271)) (node (lf 4094042157) (lf 14966989007) (lf 140203773255855) (lf 98966515908636)))) (node (node (node (node (lf 1089541) (lf 2080894) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 6510223377) (lf 9445818464107209818288)) (node (lf 113261375774854) (lf 103915996881045) (lf 6376087579) (lf 68726725247036)) (node (lf 1270064574820999186) (lf 139100906021021) (lf 123710025179297) (lf 3277077)) (node (lf 10846928735012546469894) (lf 126458200121478) (lf 1117024664621465768) (lf 3277139))) (node (node (node (lf 13221798021) (lf 131953475846196) (lf 13221798021) (lf 13221798021)) (lf 8781505959783715618958) (lf 5839151123) (lf 2056371)) (node (lf 10134659219) (lf 101717107859607) (lf 12839366271999406604316) (lf 141304358756543)) (node (lf 8117414157133615939732) (lf 12819325111) (lf 59930162520101) (lf 3195173)) (node (lf 26940786663461) (lf 5436448837) (lf 139104396091597) (lf 3244397))) (node (node (node (lf 13355901063) (lf 136353804124246) (lf 13355901063) (lf 13355901063)) (lf 11879686289) (lf 120960776290452) (lf 2039929)) (node (lf 10182836931262867980292) (lf 136901614280873) (lf 139103053652125) (lf 141304358904033)) (node (lf 29140078370853) (lf 12685025441) (lf 1892455) (lf 3244337)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 13503521126143398363182) (lf 98965710602256))) (node (node (node (lf 92918464454789) (lf 138553901154406) (lf 92918464454789) (lf 92918464454789)) (lf 12550856883) (lf 9076798002144061571222) (lf 8255135803)) (node (lf 47832446984199) (lf 9224227824150620029082) (lf 140202833862871) (lf 3195139)) (node (lf 125906229502117) (lf 125358017388676) (lf 9076843046387410583718) (lf 3293509)) (node (lf 7315234853) (lf 16040714439) (lf 1974385) (lf 125354795368476)))) (node (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 132506252353743) (lf 1007699)) (node (lf 6493974569610265067656) (lf 846776247694688404) (lf 16846151899) (lf 1153060609606910140)) (node (lf 119859250954395) (lf 12684992669) (lf 8302034753247350751392) (lf 3293463)) (node (lf 96218610196615) (lf 4698177544) (lf 62129722662989) (lf 3277149))) (node (node (node (lf 1543626759) (lf 117659958689846) (lf 1543626759) (lf 1543626759)) (lf 62125695688721) (lf 1794259) (lf 1126035161941164210)) (node (lf 10403111059) (lf 9076653869361651925142) (lf 123709890977949) (lf 9445881521099734106302)) (node (lf 1318945) (lf 17114325167) (lf 59380406698020) (lf 3211559)) (node (lf 26391030841380) (lf 7315497029) (lf 139104127590573) (lf 3211631))) (node (node (node (lf 1140924423) (lf 126458870415456) (lf 1140924423) (lf 1140924423)) (lf 16174686353) (lf 1761367) (lf 141303956054201)) (node (lf 99516339626117) (lf 4094124083) (lf 69825498701915) (lf 141304224751841)) (node (lf 55528894308389) (lf 855787295642878112) (lf 61029808136231) (lf 3227955)) (node (lf 483375) (lf 7449747535) (lf 132507192058063) (lf 125353990062096))) (node (node (node (lf 9887797121271134814221) (lf 139654083887216) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 33538661834789) (lf 15101272279) (lf 17114816731)) (node (lf 100065692762246) (lf 68723570860061) (lf 1008928926708973774) (lf 3293443)) (node (lf 1026919682362613892) (lf 6912925767) (lf 136904835916005) (lf 3227975)) (node (lf 15906250925) (lf 16040714383) (lf 62129789829168) (lf 138548935098396))))) (node (node (node (node (node (lf 155653) (lf 1753174) (lf 155653) (lf 155653)) (lf 15906349229) (lf 62128917192783) (lf 132507192107185)) (node (lf 112710479093893) (lf 32988906012692) (lf 1794139) (lf 68727732019293)) (node (lf 2214764553) (lf 11658617006051033448476) (lf 53332689952801) (lf 3195149)) (node (lf 56628003282983) (lf 12027736550504854511622) (lf 136905372803301) (lf 3244363))) (node (node (node (lf 10000343173) (lf 138549740404776) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 132505178579089) (lf 67076786634802)) (node (lf 7674638256168252833928) (lf 34638307581975) (lf 68725987057755) (lf 69826438225983)) (node (lf 51129237020685) (lf 139100905971869) (lf 1859683) (lf 3178785)) (node (lf 127005875364007) (lf 745551) (lf 68726792429613) (lf 3318163))) (node (node (node (lf 10134560903) (lf 136351656640566) (lf 10134560903) (lf 10134560903)) (lf 11216124826914795126800) (lf 14564352149) (lf 17114783975)) (node (lf 1946329107) (lf 101717107974313) (lf 15101304989) (lf 141304359002361)) (node (lf 1297089471455658000) (lf 12819341489) (lf 128108474179749) (lf 3195179)) (node (lf 101716168319113) (lf 15906513101) (lf 69826572574823) (lf 3342703))) (node (node (node (lf 2751537157) (lf 126459138850916) (lf 2751537157) (lf 2751537157)) (lf 3557187603) (lf 47834259308566) (lf 1153058409375531192)) (node (lf 1237015) (lf 4501284810151336230938) (lf 69825364418639) (lf 141303956250849)) (node (lf 10773348927599370608644) (lf 1153024871049330848) (lf 131407277777095) (lf 3211583)) (node (lf 12483674284) (lf 7449731087) (lf 140203773452495) (lf 139647641436176)))) (node (node (node (node (lf 1204357) (lf 1966192) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 5436448785) (lf 141303419314385)) (node (lf 1216014783430647814) (lf 103915996995749) (lf 6241869851) (lf 68727664902204)) (node (lf 2147663880) (lf 16980091067) (lf 53332622835744) (lf 3178773)) (node (lf 30239724199943) (lf 127008023044231) (lf 1117024664621465828) (lf 3178833))) (node (node (node (lf 13221601413) (lf 123157382692916) (lf 13221601413) (lf 13221601413)) (lf 12819226767) (lf 1080987069898653840) (lf 2023603)) (node (lf 5570207763) (lf 34088551759894) (lf 53332555702301) (lf 69826371108926)) (node (lf 103914654638229) (lf 69823216672815) (lf 15436906723) (lf 3293473)) (node (lf 1035923583082487942) (lf 1794255) (lf 139104396091621) (lf 3309923))) (node (node (node (lf 11208351879) (lf 125358687682646) (lf 11208351879) (lf 11208351879)) (lf 16174686383) (lf 14564237461) (lf 16577781943)) (node (lf 3557007381) (lf 136901614297257) (lf 16980353229) (lf 141304358969585)) (node (lf 15100813457) (lf 17248542897) (lf 1044961022799544484) (lf 3326251)) (node (lf 8560118009301034123428) (lf 13758931085) (lf 69826572574767) (lf 85771570872336))) (node (node (node (lf 2751602697) (lf 139653278580836) (lf 2751602697) (lf 2751602697)) (lf 12282405043) (lf 119311441649815) (lf 8389615675)) (node (lf 5838659591) (lf 16845889723) (lf 123710025195735) (lf 9482770506747171700960)) (node (lf 99517145063557) (lf 1459221259950268420) (lf 9076870068535266394310) (lf 3350935)) (node (lf 3288702989) (lf 16040730831) (lf 1080995317645164718) (lf 100066027552796)))) (node (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 3154436111) (lf 7583965201) (lf 9445818464106941382832)) (node (lf 26940249612297) (lf 846777897163571364) (lf 14967087323) (lf 141304224768237)) (node (lf 1270064576834273307) (lf 12685058221) (lf 123709890896033) (lf 3162391)) (node (lf 10847144907794660253702) (lf 5436399625) (lf 1117024664621449384) (lf 3342675))) (node (node (node (lf 1543577607) (lf 136351522422836) (lf 1543577607) (lf 1543577607)) (lf 1450033) (lf 6107586579) (lf 1859795)) (node (lf 10403094675) (lf 100617327796375) (lf 12839492372788972978204) (lf 140204578824415)) (node (lf 8117414157133615939724) (lf 17114325179) (lf 55531981545509) (lf 3227941)) (node (lf 22542605918217) (lf 6241787981) (lf 139104396091565) (lf 3309933))) (node (node (node (lf 13356032135) (lf 138552827412566) (lf 13356032135) (lf 13356032135)) (lf 16174686381) (lf 118761350267028) (lf 136905775325369)) (node (lf 99516339626131) (lf 16711622825) (lf 9298167940976811278492) (lf 17249067249)) (node (lf 24741763391493) (lf 17248526513) (lf 61029808365639) (lf 3260721)) (node (lf 8560118009301034107016) (lf 1695823) (lf 13503584177088541343790) (lf 100065222246416))) (node (node (node (lf 79174032212100) (lf 139653412798566) (lf 79174032212100) (lf 79174032212100)) (lf 12282388627) (lf 9076770979996205891734) (lf 17114833147)) (node (lf 10256777044238822162438) (lf 1548349) (lf 140202833862863) (lf 3227907)) (node (lf 125906229436549) (lf 1630279) (lf 9076870068535266164902) (lf 3342661)) (node (lf 7315365933) (lf 13893165199) (lf 62129856946257) (lf 126454307012636)))) (node (node (node (node (lf 4630683653) (lf 125355600674856) (lf 4630683653) (lf 4630683653)) (lf 4058562945784431820814) (lf 123709085573265) (lf 1007667)) (node (lf 7674566190327676371080) (lf 846777897163456660) (lf 14967070875) (lf 1153060609606779068)) (node (lf 119859250946194) (lf 16980091053) (lf 9445746397716005191840) (lf 3326231)) (node (lf 127005338443943) (lf 5369282568) (lf 62129722662957) (lf 3293533))) (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 26941055115281) (lf 1728659) (lf 17114800375)) (node (lf 12013723795) (lf 9076626847213796245654) (lf 16980353243) (lf 9445881521099733975230)) (node (lf 2214830097) (lf 140200551866551) (lf 55531914428452) (lf 3227943)) (node (lf 22542538801160) (lf 7315628109) (lf 1080994217999302828) (lf 3244399))) (node (node (node (lf 2751537159) (lf 131956428636256) (lf 2751537159) (lf 2751537159)) (lf 8855234388183685070992) (lf 52232641470535) (lf 1153058410315186392)) (node (lf 10537312389) (lf 4094124059) (lf 53332690001999) (lf 17249050873)) (node (lf 55528088969221) (lf 1153025970829459632) (lf 60480052543558) (lf 3178813)) (node (lf 163831125229612) (lf 6375989319) (lf 132507192058031) (lf 126453501706256))) (node (node (node (lf 9887797121271134789636) (lf 138555109113976) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 33538661834773) (lf 16711885015) (lf 17114816699)) (node (lf 117657878806662) (lf 33538661785629) (lf 1144037465621479630) (lf 3318163)) (node (lf 1026919682631049348) (lf 5839052807) (lf 128108608659625) (lf 3293511)) (node (lf 12684992677) (lf 8781650092566125265038) (lf 508967238280806448) (lf 139648446742556))))) (node (node (node (node (node (lf 155655) (lf 1835104) (lf 155655) (lf 155655)) (lf 15906218125) (lf 53331750412305) (lf 132507192074417)) (node (lf 112711552966797) (lf 29140413874196) (lf 6376104027) (lf 68727731888189)) (node (lf 17593662603272) (lf 11658900734477227884572) (lf 53332555735073) (lf 3244301)) (node (lf 30239321546759) (lf 127008023109831) (lf 132506789388457) (lf 3260747))) (node (node (node (lf 11074084997) (lf 139649252048936) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 132506252353681) (lf 2056439)) (node (lf 1204243) (lf 34088551858214) (lf 53332555816989) (lf 69827176546398)) (node (lf 51131384569877) (lf 139100905906333) (lf 6913040483) (lf 3211553)) (node (lf 127005338427527) (lf 181425459019852) (lf 13429734148748914294828) (lf 3162467))) (node (node (node (lf 11208302727) (lf 138550679928886) (lf 11208302727) (lf 11208302727)) (lf 11879702697) (lf 14161584277) (lf 17114783959)) (node (lf 3556941843) (lf 136901614297269) (lf 139103322218701) (lf 141304359002353)) (node (lf 10805813393) (lf 12819341473) (lf 130307497435301) (lf 3244331)) (node (lf 128104447385737) (lf 14027432077) (lf 62129856897103) (lf 3252619))) (node (node (node (lf 73733) (lf 131956697071716) (lf 73733) (lf 73733)) (lf 3959873587) (lf 51682885550102) (lf 2056315)) (node (lf 3691175955) (lf 12819341499) (lf 12913153249393756520526) (lf 17249018097)) (node (lf 99517413531813) (lf 1613893) (lf 128108608413863) (lf 3277119)) (node (lf 1417261) (lf 4058707078566841466894) (lf 140203773452463) (lf 1277980)))) (node (node (node (node (lf 1204359) (lf 2031736) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 62128917192781) (lf 9445818464107210014928)) (node (lf 96216999387271) (lf 103916265447573) (lf 6376087635) (lf 68727664771132)) (node (lf 2147647496) (lf 103916399665309) (lf 53332488618016) (lf 3195157)) (node (lf 56628540203047) (lf 117661570228358) (lf 1080992019110461608) (lf 3162451))) (node (node (node (lf 11074183301) (lf 125356405981236) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 1728595) (lf 2056419)) (node (lf 5570224147) (lf 101717107957927) (lf 68725987057693) (lf 141304358887647)) (node (lf 6936696433977169445004) (lf 1432179320012849198) (lf 1876069) (lf 3326241)) (node (lf 1035927981531652230) (lf 14631420108) (lf 132507057823949) (lf 3178861))) (node (node (node (lf 13355835527) (lf 126458199326806) (lf 13355835527) (lf 13355835527)) (lf 11879686313) (lf 14832672917) (lf 16577650871)) (node (lf 3556941829) (lf 12416622761) (lf 14832738461) (lf 141304358969569)) (node (lf 123156108116112) (lf 17248542881) (lf 1062975421309026468) (lf 3178801)) (node (lf 8560081976655523119240) (lf 15906611405) (lf 69826438291535) (lf 1179664))) (node (node (node (lf 335881) (lf 131956831289446) (lf 335881) (lf 335881)) (lf 12550840499) (lf 9076798002144061571270) (lf 8523833435)) (node (lf 5838921751) (lf 12550824091) (lf 140202833862875) (lf 3162371)) (node (lf 125906229469349) (lf 15369609413) (lf 9076870068535266394278) (lf 3178821)) (node (lf 7315267629) (lf 14027448463) (lf 1144046262788145326) (lf 117658213859356)))) (node (node (node (node (lf 2483101701) (lf 100066832859176) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 62128917192721) (lf 9445818463007429755056)) (node (lf 44533509529617) (lf 846777897163571348) (lf 16846135515) (lf 139104127525053)) (node (lf 120407060603027) (lf 12685058205) (lf 123709622460577) (lf 3227927)) (node (lf 10847144912193109417990) (lf 5369282628) (lf 1941613) (lf 3178845))) (node (node (node (lf 2617319431) (lf 138550545711156) (lf 2617319431) (lf 2617319431)) (lf 26941189333009) (lf 1522266157846519826) (lf 1859763)) (node (lf 12013707411) (lf 7010591510958326464662) (lf 15101305051) (lf 140204578824383)) (node (lf 8117414155484147122316) (lf 12819292335) (lf 59930162274341) (lf 3309861)) (node (lf 26940786663433) (lf 7315529805) (lf 132507057627309) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 139652339056726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653521) (lf 120960373522580) (lf 141303956185305)) (node (lf 10537312403) (lf 1116994424628740264) (lf 1826911) (lf 17249067233)) (node (lf 55528357437477) (lf 17248493745) (lf 61029808365607) (lf 3309873)) (node (lf 385069) (lf 5436465223) (lf 13503584176538181550126) (lf 117657408552976))) (node (node (node (lf 92368171745412) (lf 136355548954736) (lf 92368171745412) (lf 92368171745412)) (lf 837769598330101906) (lf 9076798002144061472918) (lf 16980599003)) (node (lf 118209782145171) (lf 33539064504349) (lf 140202699612375) (lf 3252619)) (node (lf 810742502202318980) (lf 5839118407) (lf 9076870067985174806694) (lf 3162439)) (node (lf 11879686309) (lf 16040845519) (lf 62129722499121) (lf 131951865233436)))) (node (node (node (node (lf 4630814725) (lf 126455112319016) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 132505178595473) (lf 811091)) (node (lf 7674638247921714299016) (lf 1499191) (lf 16846119067) (lf 1139548160517701820)) (node (lf 1286173) (lf 16980091037) (lf 9445746397716005126304) (lf 3195163)) (node (lf 100616656707719) (lf 5369266184) (lf 68727060930637) (lf 3342685))) (node (node (node (lf 4764917767) (lf 125356540198966) (lf 4764917767) (lf 4764917767)) (lf 62125695672361) (lf 14698602707) (lf 16712130791)) (node (lf 12013756563) (lf 9076653869361651826838) (lf 14832853149) (lf 9445881521099197104318)) (node (lf 6509830173) (lf 140200551833775) (lf 59380406452260) (lf 3309863)) (node (lf 26391030841352) (lf 6241755149) (lf 1135039063399170220) (lf 3260783))) (node (node (node (lf 73735) (lf 136354475212896) (lf 73735) (lf 73735)) (lf 1466419) (lf 52232641372183) (lf 1153058410315186360)) (node (lf 12147990677) (lf 8254890043) (lf 69825498701911) (lf 141304224686305)) (node (lf 55528894341157) (lf 1153025970829459616) (lf 60480052543526) (lf 3244349)) (node (lf 1433773) (lf 7449731143) (lf 140203907735759) (lf 131951059927056))) (node (node (node (lf 86321394720901) (lf 139654620758136) (lf 86321394720901) (lf 86321394720901)) (lf 29140480991253) (lf 136904298930391) (lf 16846119099)) (node (lf 2214780949) (lf 68723570810925) (lf 1843297) (lf 3326211)) (node (lf 1368103) (lf 6912794631) (lf 136905372803303) (lf 3342663)) (node (lf 11611185293) (lf 1712209) (lf 62129789599792) (lf 1376296))))) (node (node (node (node (node (lf 141838207991812) (lf 1867876) (lf 141838207991812) (lf 141838207991812)) (lf 8707709976289488437388) (lf 6510223437) (lf 141303419347177)) (node (lf 918828891648401540) (lf 32988905898004) (lf 6241869907) (lf 68726792364093)) (node (lf 2147663892) (lf 12685107381) (lf 53332622934096) (lf 3260685)) (node (lf 56628540153895) (lf 118211393151111) (lf 136904835899561) (lf 3293515))) (node (node (node (lf 13221568645) (lf 100067638165556) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 1080987069898670284) (lf 2023651)) (node (lf 1543675923) (lf 34088551858198) (lf 68725718605853) (lf 69827176546366)) (node (lf 3394471143134332141580) (lf 1564735) (lf 194620404039779) (lf 3244321)) (node (lf 127005875298439) (lf 1695949) (lf 13429788193594314162220) (lf 3195235))) (node (node (node (lf 13355786375) (lf 139650191573046) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 14832836805) (lf 17114783927)) (node (lf 29139004465171) (lf 12416639145) (lf 123709890863261) (lf 141304359002337)) (node (lf 123705863938193) (lf 12819308705) (lf 1062977070778040516) (lf 3260715)) (node (lf 128105521160329) (lf 14832738501) (lf 62129856897071) (lf 3187075))) (node (node (node (lf 2751602697) (lf 136354743648356) (lf 2751602697) (lf 2751602697)) (lf 3691405331) (lf 122610110881991) (lf 8523849851)) (node (lf 5838659603) (lf 12685107355) (lf 12913288357932669026382) (lf 17249018081)) (node (lf 95119098552453) (lf 6778626117) (lf 127008828350631) (lf 3309887)) (node (lf 3288703013) (lf 14027448519) (lf 131407143362735) (lf 92369446043676)))) (node (node (node (node (lf 9798992004) (lf 2064508) (lf 9798992004) (lf 9798992004)) (lf 7449485359) (lf 7584096337) (lf 9445818464107210014896)) (node (lf 113811198713999) (lf 101716973625493) (lf 8255168603) (lf 563017030879117372)) (node (lf 50031738724379) (lf 139100906021045) (lf 123710025212065) (lf 3227925)) (node (lf 56628540137479) (lf 126457663250566) (lf 1117020816129425576) (lf 3227987))) (node (node (node (lf 13221666949) (lf 126455917625396) (lf 13221666949) (lf 13221666949)) (lf 16040452239) (lf 6107619411) (lf 2056403)) (node (lf 3025491222364862709779) (lf 105015777091751) (lf 68725718491165) (lf 141304358887615)) (node (lf 8117288054694580748428) (lf 1432213954964701230) (lf 59930162520133) (lf 3178789)) (node (lf 1384489) (lf 1679437) (lf 132507057823917) (lf 3195245))) (node (node (node (lf 11208417415) (lf 131955757547606) (lf 11208417415) (lf 11208417415)) (lf 132503030833321) (lf 120960776290500) (lf 9372063017957162926262)) (node (lf 29139004465157) (lf 16711622837) (lf 16980353181) (lf 17249067257)) (node (lf 1351717) (lf 12685090977) (lf 1062977070777794724) (lf 3211569)) (node (lf 8560118005452542083208) (lf 14832738445) (lf 69826438291503) (lf 92368640737296))) (node (node (node (lf 92918464454791) (lf 136354877866086) (lf 92918464454791) (lf 92918464454791)) (lf 12148170899) (lf 8191327264458147414166) (lf 8523833403)) (node (lf 47832446984211) (lf 16845856923) (lf 123710025162959) (lf 3187075)) (node (lf 125905424130181) (lf 15369543813) (lf 8781695141208057757862) (lf 3227973)) (node (lf 4094009381) (lf 14966972615) (lf 1144045712428351662) (lf 123155772080156)))) (node (node (node (node (lf 4630585349) (lf 117659019165736) (lf 4630585349) (lf 4630585349)) (lf 4228243471) (lf 101553901350691461298487312) (lf 1007715)) (node (lf 2951623176328392572936) (lf 828761849185206420) (lf 14832853147) (lf 1153060609606910172)) (node (lf 102265051635858) (lf 16980091061) (lf 9445746397716005191888) (lf 3277079)) (node (lf 100617059377319) (lf 43985163288584) (lf 68727060930661) (lf 3195229))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 62125695688745) (lf 1761491) (lf 1728691)) (node (lf 14161191059) (lf 9076653869361651925158) (lf 139103322218715) (lf 9445881521099734106334)) (node (lf 8117414157133615890572) (lf 17114325175) (lf 59380406698052) (lf 3326245)) (node (lf 26940786647049) (lf 6241755205) (lf 139104127590605) (lf 3162479))) (node (node (node (lf 1122313) (lf 125359358771296) (lf 1122313) (lf 1122313)) (lf 16174686377) (lf 120960776175764) (lf 141303956185273)) (node (lf 12147925139) (lf 4228358203) (lf 53332690034775) (lf 141304224751857)) (node (lf 29139809902597) (lf 17248493729) (lf 56631493189671) (lf 3326257)) (node (lf 483373) (lf 6376005711) (lf 140203907735783) (lf 123154966773776))) (node (node (node (lf 9887797121270329483268) (lf 138554572243056) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1482805) (lf 9076798001593970114710) (lf 16980598971)) (node (lf 118209782145159) (lf 68723570860085) (lf 140202699579599) (lf 3260675)) (node (lf 1026915284316102788) (lf 6912860231) (lf 132506789404901) (lf 3211591)) (node (lf 12685025453) (lf 14966972559) (lf 62129789829200) (lf 136349911810076)))) (node (node (node (node (lf 2508919334607006007301) (lf 131952670539816) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12819243183) (lf 132506252353741) (lf 811059)) (node (lf 7674638256168252850316) (lf 34638307680279) (lf 9224371956933029675162) (lf 1153060608667254972)) (node (lf 33537319477269) (lf 103915996946589) (lf 9445746397715736690848) (lf 3244315)) (node (lf 127005875314855) (lf 647245) (lf 68727060930605) (lf 3211615))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 62125695639569) (lf 14430134419) (lf 16712130775)) (node (lf 7748434236364146507923) (lf 9076653868811560468630) (lf 15101305037) (lf 9445881518900173848766)) (node (lf 53328528777233) (lf 1144019321196298414) (lf 130307766132933) (lf 3326247)) (node (lf 26391030824968) (lf 14027432133) (lf 1135037413527748780) (lf 3285391))) (node (node (node (lf 2751537159) (lf 138553498501216) (lf 2751537159) (lf 2751537159)) (lf 3691421747) (lf 51682885648454) (lf 1153058410315055288)) (node (lf 12147925125) (lf 4228341811) (lf 69825498701903) (lf 17249050865)) (node (lf 55528894275589) (lf 1153025970829394080) (lf 56631426072614) (lf 3277117)) (node (lf 1532077) (lf 5302181903) (lf 140203907735727) (lf 136349106503696))) (node (node (node (lf 95118293082253) (lf 139654889193596) (lf 95118293082253) (lf 95118293082253)) (lf 33538661720085) (lf 16711950553) (lf 1144052860663316666)) (node (lf 1543675913) (lf 68723570810909) (lf 53332690051153) (lf 3350935)) (node (lf 30239724216359) (lf 56630687948871) (lf 132506789404841) (lf 3162443)) (node (lf 15906218149) (lf 6510223439) (lf 62129655382064) (lf 1474612))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaf2440c37908bd 0xae215ac2b50c56 0x5ac14d42bd84d6 0x199c354488381b2) (w 0xccc19c81e2910b 0x222630c86a8910f 0x11b2445c3cb010d 0x1192446c64509ee)) (q (w 0x5fc152488f86f2 0x1d140b081db0656 0x1bcc37786f50e5e 0x15b2448c0070dda) (w 0x1a9a449c62b0c6a 0x18bc35b48958b86 0xbc1b848978c52 0x1a5c22784510b56))) (q (q (w 0x45a44cc4390cea 0x46a059c1290166 0x45e097813705ce 0xa9a094c0690215) (w 0x1884230489b8c36 0x227e06a800e913b 0x22862278451005e 0x228e34b862f08a1)) (q (w 0x1a5a452c25f054d 0x19241c748a78ce6 0x1a32454c46f08e2 0x18a423a48ab8cce) (w 0x32c141446f88de 0x22b636188a688eb 0x22be36d86e710bd 0x156a458c6250d2d)))) (q (q (q (w 0x1b2434d48b38a4a 0x1b6c43f48b58ce6 0x1f243c048b78d9e 0x22ee339869a9173) (w 0x21f245ec3171169 0x22fe45b887b0d92 0x117c460c6190d49 0x231633986989187)) (q (w 0x1c7245dc6c71175 0x5940f1471d8f92 0x23263158294918f 0xa92465c24d03c5) (w 0xd8a109c2170426 0x97c142421784ae 0x233e2d5869e919b 0x1a6237dc6fb0e31))) (q (q (w 0x1e8c3c347198c62 0x23460ed83a50e92 0xa52469c63f0cbd 0x235e06b88d584de) (w 0x230a46cc0d7001d 0xd6a1efc3df07c6 0xc5c34d43e384ae 0x76c37f874a9187)) (q (w 0x236e21b84508e97 0xd6a46ec6470571 0x237e18b8165110e 0x1a6a470c61f0a75) (w 0x19dc0f148e38646 0x1c563e2871491cb 0xeb2473c4cf08a1 0x23ae25e88e9899a))))) (q (q (q (q (w 0x78a38dc6ff0e35 0x16c434f48ed83ea 0x192c2b944d189a2 0x65c15a48ef833e) (w 0xcee19d81e291e3 0x23ce31d86c30cb9 0xd8a47ac5950d3d 0x1aa247bc2570dbe)) (q (w 0x131428b48f98cda 0x1d263a481da91f7 0x1aaa47ec63b0cbd 0xf1c1d648ff8b86) (w 0x45424f49018926 0x5940e944418882 0x193415d4903849a 0x6a40f08274920b))) (q (q (w 0x1a32483c2d3059e 0x2282484c4ad05fe 0x97c14148a191d6 0x236606f88d89217) (w 0x11c2486c4a10d19 0x2404228490f886e 0xa02454c8a908a6 0x19f431c490182b2)) (q (w 0x244630d868c8cfb 0xa92489c2cf0cc1 0x137422f4915864e 0x2466207850a922f) (w 0x2c4007491b89ba 0x2ec05a88a8923b 0xab621b82ad120e 0x22a61d288b90f71)))) (q (q (q (w 0x10dc45049078ba2 0xa9248fc053071a 0x19cc35b492184be 0x24963e286f29247) (w 0x16f2493c0070e8a 0x24a62a3854b03fe 0x6e2495c32103c5 0x128422a492d82b2)) (q (w 0x24ae187892a925f 0xe9400389250f05 0x24c64638296924b 0x17fa499c36f1251) (w 0x103c1ca49358b2e 0x24e612f8280926f 0x1a2a49dc6170a71 0x9ac14b493d85e6))) (q (q (w 0x250613681e2927f 0xc46188832503c5 0x1bf2192c6750881 0x9bc05f44418dfe) (w 0x1c043e3877e817f 0x18e237ec07b074a 0x34c46a46ff84e2 0xc9c33286a881a7)) (q (w 0x250e13881e291ab 0xd7a4a2c33106b9 0x103c286494785e6 0x184c0fc860c9293) (w 0x252e16981a88c1b 0xfbc35f8225055e 0xabe029865d071a 0xabc4a6c47b0cb5)))))) (q (q (q (q (q (w 0xabe2b485650c7a 0x70610e81c10351 0x252a4a7c67b03c5 0x103c1cd494b8592) (w 0x213c4a9c06d12a3 0x8740cd8613102e 0xdcc1c683e71296 0x252e2b2856900a6)) (q (w 0x254a4aac06d0735 0x3b4232495786e6 0x25644ab881492b3 0xaa24adc37309ba) (w 0x211c076895d84be 0x255c409495b92b6 0x13744ac495b92b6 0x21e44b0c84112bf))) (q (q (w 0x256c1c683e70c26 0xb2416781a9043a 0x15a4029817d06e6 0x2534169894b0aca) (w 0xabe15785650c7a 0x19724a5c0e30215 0xabe2b2863d055e 0x1bce37a86f3000d)) (q (w 0x1bd6112821d06b5 0x258e112821d06bd 0x42a4b2c3fd0c25 0x10f433e496780ce) (w 0x25a603683988cfb 0x41a4b5c74b0f85 0xee4344496d81c6 0x68c4a182b892df)))) (q (q (q (w 0x25ce135829292e3 0x220c4bac26f001d 0x66c0f14883852a 0x25e612a835892ef) (w 0x24fa493c92703b5 0x1d140ed493f858a 0x25ee30f82a48e8b 0xe924bec6170a6d)) (q (w 0xc1c0f147838f06 0xc7c18681e292ff 0x25d2186c2d11106 0xc7e14d829502d6) (w 0x220e31882e91261 0xa52498c6310531 0x7ec14a4975805a 0x1b6c169865c9303))) (q (q (w 0x2f605e82749307 0x25ca4c2c25d0531 0x1a43e74987858a 0xb1415e47cf80da) (w 0x262e30d86a89313 0x1bb637786ed000d 0x1192377c0ed08c5 0xc340d4498d81c6)) (q (w 0x263e074810a861b 0x21024c8c6730d71 0x334086499381da 0x265e032810c932b) (w 0x266630983e70719 0x256449184dd10f1 0xdcc420838d07de 0x213a4cdc4591332))))) (q (q (q (q (w 0x205a4ccc99b1332 0x11ec4cc895b12a6 0x8944c8865b06e6 0xb3c16481c10352) (w 0x5f431e865d1306 0x7062b4856500a6 0x3044adc4a108a1 0x70636d81c09307)) (q (w 0x9bc22a8027001d 0x7dc14b81d30c6e 0x266646c831f02ca 0x18e40b5843b001d) (w 0x26644a088d9052e 0xe9c1d5830d09a6 0x1984441847b071a 0x67c0cd82d1063e))) (q (q (w 0x23642b385650c7a 0x13f43fe830d80a6 0x1884154431f8382 0x2506076888388c6) (w 0x25a24ccc36f0a95 0x11541b2899b86e6 0xa5c31b831509a6 0xeac1d388d909fa)) (q (w 0xdcc48b499d871a 0x1b0421688111006 0xa2c1c683ef0c72 0xc7c11282cf133a) (w 0x14c2b485670382 0x1b3c33f428b8c7a 0x18f4167865d0516 0xeac0f081c10aca)))) (q (q (q (w 0x244a145c053071a 0x159431e828b08f6 0x1b944ab880a8517 0xc7c14582cf0dea) (w 0xc7e036810a8517 0x24fc14a81fb12fd 0xa2c0d482c504d6 0x14c27e88d9061a)) (q (w 0x5640dd428b8382 0x1f9c4a987f4861b 0xdcc16986e51142 0x254c43b48a180a6) (w 0x242416986e51046 0x10dc23d83731142 0x199415686389047 0x11ec21b86611046))) (q (q (w 0x1594029863d070a 0xe320e0c1c10ace 0x257c40142ad80a6 0x24da0e0c3730382) (w 0x704400456786ca 0x208e03f809e8383 0x242450c9110505 0x11ec48f4227844e)) (q (w 0x1b3c42342ad855a 0x250442a491f8382 0x32c17f8282933b 0x26724d0c25f133f) (w 0x26843fd82ad070a 0x1b3c45b817d06e6 0x141a0e0c1c1123e 0x254c3fe42ad89ba))))))) (q (q (q (q (q (q (w 0x242245bc80b06e6 0x1b9445b49098cce 0x115a45bc1c1033e 0x1b4086491f86de) (w 0x268e03687fc933b 0x269614180c108a9 0x20924d3c06d0619 0x18e24d4c81709ba)) (q (w 0x20c24d5c43b04e6 0x22dc40986e512a6 0x1ffa45bc28b06e6 0xa2c45b819f0382) (w 0xf1421341c1855e 0x18e2145c0a10132 0x1a2a157c2ef05da 0x1e7a45bc59f05fa))) (q (q (w 0x13a445cc3a51172 0x25fe189897e89d3 0x1a924d6c4ad0a0d 0x250442449af8b96) (w 0x196c1b9847f1076 0x18f42b281c102fa 0xb242b2863d129a 0x26c62b2863d0cba)) (q (w 0x19724d9c63d0cb5 0x11fc32d49b5858a 0x26e603681bc936f 0x21824ddc36508ad) (w 0x26f64d881c10dce 0x114a4dfc5950a91 0x1b3c4de49c1886e 0x187c29c49b19362)))) (q (q (q (w 0x183a4e1c285137b 0x19824e2c6130786 0x11fc32f49c788f6 0x272e30e855a9393) (w 0x9244bf49cd88c6 0xa4a4e7c36106ba 0x189431586990a82 0x221a4e8c6630cbe)) (q (w 0x274e1ae836304a2 0xa4a469c47d11a5 0x7e434c863103ea 0x275e209839a93ab) (w 0x27224ecc5c30d49 0x14a42b849db8dce 0x3ea4eec63d0af2 0x4da4efc00b0012))) (q (q (w 0x17940f149e180fe 0x88c0fb825a93c7 0x234a4f2c36106ba 0x13bc23649e78dce) (w 0x9ac4ba898693d3 0x27ae23c89c092eb 0x3a4f6c43708e5 0x38c08249ef81ea)) (q (w 0xcdc27886ba820b 0xc640f149f18c9a 0x14942ae49f38612 0x9b40bb829293eb) (w 0x5241b149f783be 0x14402982ba93f3 0x27f60a7829a93f7 0x23424ffc3f10bd9))))) (q (q (q (q (w 0x157a500c5cd0b9e 0x14a42b64a038c3a 0x281e0c38560940b 0xd82504c5c313e9) (w 0xcd44f94a0b8496 0x2512506c36106c6 0x94c12581e313e6 0x185c2ad4945941a)) (q (w 0x28462608520941f 0x147a509c6670d49 0x146a50ac41909de 0x1a2a25cc4eb0972) (w 0xdcc2ba4a178b2e 0xaea50dc5c11433 0xaea50ec4730aca 0x128422b4a1f81c6))) (q (q (w 0x18f42bc86609443 0x2896209839c9447 0x8741b04a2780d6 0x28ae31882949453) (w 0xcc419a825303c5 0x118a516c35d06c6 0x130434d4a2f9406 0xcc40f14a318dc2)) (q (w 0x28d6260869e9467 0x28de3238337056d 0xa6a487c479121d 0x27c251cc023004a) (w 0x16ac34c49f18daa 0x28f61bc884e9477 0x15c2476c21f11d9 0x9b44764a3f808e)))) (q (q (q (w 0x29061b182950536 0x1ae2521c5c31425 0x18d41494a458c5a 0x29261b2839c948f) (w 0x1ae2525c635052d 0x11040034a4d8446 0x293e33386888883 0x14a42bb86490ae1)) (q (w 0x294e035839c94a3 0xada52ac24b12fd 0xaea514c3351452 0xcd44bf4a57834e) (w 0x296e1b1836114b3 0x158252ec37908c5 0xcf419d4a5f86f2 0x29860b982968677))) (q (q (w 0x1ae4531c229056d 0x29963238673067a 0x9ac15e82250575 0x104c2e185fc94cf) (w 0x26064c0829694d3 0x29ae0be83270569 0x27f2536c5c30bf1 0x104c2ff49fd85e6)) (q (w 0x29c619d82bc94df 0x157a539c029026d 0x29de1bc8a758a4a 0x1a7253cc6650d31) (w 0x29c253dc5950cca 0x191c15e4a718c8e 0x29944954a7d866e 0x253c35c4a7f84d6)))))) (q (q (q (q (q (w 0x21b411f87da9503 0x11402580989507 0x2a1e02782b6950b 0x253a544c4c108a1) (w 0xc2c0f14a8b8446 0x88c4c84a8d8636 0x18c435c4a8f951a 0x2a4e294856a9523)) (q (w 0x1a9a54ac53f0d2d 0x177c4a74a978cce 0x28b254cc6bf0d76 0xd8a52aca5b14aa) (w 0x153252dc31304a6 0xd7254dc6970c5a 0x1afa520c3171482 0x5da35ec6bd0c4a))) (q (q (w 0x222a014c02903fa 0x12c11346bf8056 0x89e32089888097 0x2f2445c63f1299) (w 0x19044da40bd85da 0x253631f89c685db 0x240a4c4c2c114f9 0xb144ba4903859a)) (q (w 0x26d619089d492eb 0xf7a4b8c64b12e1 0xd4c54743df89c6 0x1be637c8006938f) (w 0x1a378c6f1000d 0x1d040ed40078dee 0x1d063a181da8def 0x9a20edc74703b5)))) (q (q (q (w 0x1dfc1d242698eb2 0x1d1e3c083a48e87 0xe923acc7850749 0x1e241d2477f8f0e) (w 0x1e063c78434874b 0x10d23c2c7910869 0x1e3421a47878f26 0x1e263d48526886b)) (q (w 0x149a3c6c7a70a4d 0x1e94293478f8f56 0x1c4e3e387128a4f 0x1eda3bac7c70ee9) (w 0x1f1c37b47918f8e 0x1d0e3e387428def 0x149a21ac7c70869 0x1f2438145278f8e))) (q (q (w 0x1c363e4870c8e07 0x1e5a398c7c90e61 0x1f243d747938f92 0x1bc63e486f08f2f) (w 0x1d1a3a0c7c90e81 0x1f243c647478f92 0x1c3e3e2870e8f1b 0x1cea399c7c50e65)) (q (w 0x1f143b7473b8f8a 0x1de63e287788edf 0x1e02134c7c504d1 0x1f143c447818f8a) (w 0x1e963df87bc8f13 0x1d4a383c7bf0e0d 0x1efc00347538f7e 0x76e3df81da800f))))) (q (q (q (q (w 0x1c823acc7bf0eb1 0x1e8c39547218f46 0x1dc63d187708e57 0x1e6a3bdc7a30ef5) (w 0x1e8c3d0479b8f46 0x1be63d186f88f43 0x1da23bfc7a30efd 0x1dac39b47698ed6)) (q (w 0x1cfe3b5873e8e6f 0x1d5a396c76b0e59 0x25c415a47578ed6 0x1e8e1d488988ed7) (w 0x237a3d3c343138d 0x5644e147a9859a 0x1a442ca854c8f57 0x115c22984a10c66))) (q (q (w 0x1ede0ac853c8f5f 0x1ef60ac88e10501 0x1efe1318261124d 0x1f16143828302ae) (w 0x15c23e3c9bd0501 0x22660cf87c98c96 0x16ec46fc2030d35 0x115c1e4862f12e3)) (q (w 0x26f626088a308a2 0x23424e1c33b11b9 0x14e429d81ed0772 0x27561bc882e938f) (w 0x10c453ec37b0de5 0x20ba547c46108ca 0x1a5a54ec8310b86 0x106428b497192e2)))) (q (q (q (w 0x25c2550c4f3153f 0x2a2a551c44f0792 0xce41b04a8b83ee 0x28ca3d3ca8d0f4e) (w 0xd8c1ae824904a2 0x2a9619a83609467 0x2a9e5198a8d0492 0xd72554c36508a9)) (q (w 0x186c48047a78f4e 0x17043534aab942e 0x2abe0168292955b 0x78c4fbc9f704da) (w 0xd8c1ae89b5043e 0x185c3444a419482 0x103c1ce4ab18a72 0x2ad60ff85ba9567))) (q (q (w 0x1a6c1498ab7879a 0x2ae6312862b0d32 0x1a7c34d81f911c9 0x18fc23d865e91cb) (w 0x60c0c489269577 0x2afe33986ba957b 0x5da520c3171481 0xa4c14a802d03fe)) (q (w 0x2b0634f869b0c62 0x27de13689f70529 0x946128824903c5 0xd62561c0e50de5) (w 0x61c2ae4ac5864e 0x23e2563c5250b86 0x10341d248f989b2 0x18c434e4ac98806)))))))) (q (q (q (q (q (q (q (w 0x1fc04082990b76 0x17da565c1370052 0x18bc2394acd8b32 0x2b46064810c959f) (w 0x6f2569c18713e9 0x249256ac10b0546 0x135435b4ad781ca 0x12842fc85090b82)) (q (w 0x19cc462869b0b2a 0x199434d4ad98c8a 0x2b6e28386a90942 0x1c5e07980070e2d) (w 0x1ecc2d44add8076 0x16c2204adf8efe 0xa9a571c06315c3 0x1d2c220826501ca))) (q (q (w 0x56c0aa818502fe 0xa9a572c1bf037a 0x2b92573c0e504ce 0x2002571cae715c6) (w 0x4e41ae8ae58582 0x2bae26c850895d3 0x188a576c645157d 0xcdc4084aef8a66)) (q (w 0xb044b94af19002 0x2bd627a83ac95e7 0x1a6a57bc621054d 0x81435f4af98cee) (w 0x1a7409b84551596 0xa6257dc4cf01ba 0x133c06e81370052 0x133c06e8aca95fb)))) (q (q (q (w 0x50457fc7e50f9a 0x6bc2f88139027a 0x2bf43188afa9603 0x2bf6003871095f7) (w 0x2b9c00c80d101d2 0x2b54086810b037e 0x2baa581c27700da 0x1b456a4aeb894a)) (q (w 0x2b24571880695ab 0x1102582c81111f2 0x6e40df818500c6 0xe945718adf03e2) (w 0x142c25284ab07c2 0x2c142ff85fd0a1a 0x2c0c3408ad515ce 0x30c0648adc95ab))) (q (q (w 0x2b76086810b037a 0x1e5425981af1346 0xeec1f084850e86 0x143428585ff0bfa) (w 0x2c0456a840f0d02 0x2b543648ad895ab 0xc41b84ad59602 0x115431883c90532)) (q (w 0x133c06e869b0d3e 0x30c0834ad9886e 0x61c2af4b0181ca 0x2c1603681be9607) (w 0x114256acad51005 0x2c262678b0781ba 0xeb2585c3cd0d35 0x1a6c1e68b0d8976))))) (q (q (q (q (w 0x1142587c673118a 0x30c37c4b1181be 0x14942e1855a9627 0x2c5e29a85fe962b) (w 0x1b4207839d037e 0x2b5618b8ad49633 0x29ee2fb8a7b0d49 0xaa258dc61b0549)) (q (w 0x1b2455f4b1d830a 0x2c862ca85f6963f 0x2b0a591c13d0fc9 0x2c961548ac381d2) (w 0xa7c13380d10211 0x1c3c0dd815b164a 0x4e409e8afe853f 0x2b5411f85f1035e))) (q (q (w 0x2b56060892e8e1f 0xe74086850d06ca 0x10dc593c06d081e 0x1f32387c70f1006) (w 0x3dc0074b29828a 0x1c3e18b870e9657 0x285a596c5970a6d 0x1d6c1814b2f8cce)) (q (w 0x2cce16e8b318dee 0x19a416e874b1591 0x2cd634886890a1a 0xd8c1ac83370dd5) (w 0x1d1414f82a4966f 0x19ac29c81b70362 0x1d9259cc61b0c2e 0xb5c197c32f03b6)))) (q (q (q (w 0x2cf606084509677 0x2cce3488b330d11 0xd9429e81b70739 0x10dc59180dd08aa) (w 0xc9c1af4b3f8b2e 0xf2c01583709683 0x2d0e06e813708aa 0x2ccc2508505167d)) (q (w 0x8dc11e8597027a 0x10dc593880f04ee 0x1a3433484e8964f 0x17d42864b3f9156) (w 0x2c9c4034b35966a 0x9943114b278e1e 0x2d1e335868c968b 0x19143604b4985f2))) (q (q (w 0x2c9c58c88069697 0x2cd409e8b32964f 0xa6431b8b42966b 0xc540a281370052) (w 0x128425687ed01ba 0x8dc11e87d5166a 0x165c0d78277047e 0x212c4298b191096)) (q (w 0x1572387c70f164e 0x27ba58cc5c70306 0x83c35349ef81ee 0x83c3554b27841a) (w 0x1b244624b35841a 0x16cc4438aec969b 0x4325a7c6df169a 0xec0dd4b518182)))))) (q (q (q (q (q (w 0x1d3a5a9c05b0216 0x1e5e12185a70f2e 0x169a5aac1ed076a 0x2b625abc7430f5a) (w 0xc5c57f8ad98dbe 0x10dc57d4aff8fca 0x6bc591831715b2 0x7b45ab4ad98272)) (q (w 0x82c58d8b2695f7 0xfc1c14b1b841a 0x79c4e381bb0a4a 0x1ddc58d824303ae) (w 0xf6c26c87470e9e 0x2d6e2e886a496b3 0x90c5aec6f70e99 0x2d8600d853c96bf))) (q (q (w 0x1e2a56ccad9101d 0xca4152478b8e86 0x2d960f685a696c7 0xa525b1c26516c5) (w 0xaa25b3c26b0582 0x4325b4c10b036a 0x268c5a84b6b8036 0xda44b449a396ce)) (q (w 0x3a41d28b590882 0x1b4086810b014e 0x200420384d907ae 0x10440d783171346) (w 0x211c5a7884096b3 0xc5c26a81af1346 0x6ec0ad84409347 0x2d542d3820b0f6a)))) (q (q (q (w 0x53c4c24b4f83da 0x49a4c2c5390c46 0x82c12181eb03d2 0x1c4406885330376) (w 0xda437880070e9e 0xe0c220877c83d7 0x14f44b4815b16db 0x123c4c2852503d6)) (q (w 0x2d3c274848d0922 0x42c06080a701d2 0xf5c13b806d021a 0x10444d18407062e) (w 0x7ae284850d16b2 0x2d4c079871b0749 0xb7c13487448e37 0x268e1b486f084d3))) (q (q (w 0x7ae56c870f03d5 0x2a6256cc5d10d4d 0xb0419b835b0626 0x7ac4074b4f8da6) (w 0x2d663ab83a483d7 0x2c9c0f485a10486 0x22ac26c84df0d12 0x2b941ac4b6f8cce)) (q (w 0x2dce5788b71862a 0xaaa5bac1391646 0x1bca5bbc20d0416 0x40407e80e9003e) (w 0xa9c03c852f0a62 0x1d4416c87030c46 0x90c5af8ae70e9e 0x6ea5bcc1ed1676))))) (q (q (q (q (w 0x404074800702b6 0xc0c57382ab0ebe 0x2de40ec820d0416 0x13a459f8669091a) (w 0xa9259fc1ed0b42 0x2ce40d88b7b841a 0x1a2455881e90c36 0x2b9c21a4b398d22)) (q (w 0x19ac3468b791676 0x7b41218b5f0e9a 0x1bcc3ae4b7d8b42 0x6ec346815b0606) (w 0xa9408080e90c36 0x8341058ae70556 0xe8c5be875d83b2 0x2dd459c81ed167e))) (q (q (w 0x9dc09e814116de 0x14943114b398466 0x10445b74b3f8ba2 0x1a425b7c50d0e1e) (w 0xe0a5bec5a303d2 0xda4079896915a6 0x42c05380d10002 0x1e442e9806d021a)) (q (w 0x2d2438687130eea 0x90c5af874f0e9a 0x2dfe28683d716fa 0x14d438b803d12d1) (w 0x42c0dd80a702b6 0xe0c4b44b81821a 0x3a456984410efa 0x2e04072815b0a6a)))) (q (q (q (w 0x1a24036810b0376 0x14341eb84e90cd2 0xec44be868889d3 0x82c2744b818b42) (w 0x2e0413b8b7f041e 0x1d52274cb390a1a 0x14c43114b7f8ee2 0x2bf657e80d09707)) (q (w 0x14345b7841109d1 0x13a60f5870f1672 0x221459a82d716bd 0x2df43ae4b399156) (w 0x6144d1853a8ebb 0x187421982a50362 0x1a345bc87471676 0x1d3c335826507fe))) (q (q (w 0x1d741218b3316be 0x2e040a0813d16fa 0x141c0a08b3916ea 0x7ac5be84e90a12) (w 0x7ae119870f04ee 0x14e2274c03d0abd 0x25fc14d475d8a4a 0xf842ad49a38582)) (q (w 0x18c5b54b3987b6 0x2dbe18b8b6696d7 0x203a274c03b09d1 0x2d5429c4aff95fe) (w 0x2da45bb81b70c3e 0x175c3094b798216 0x2e16292853696fb 0x6545c3c06d0375))))))) (q (q (q (q (q (q (w 0x2d860ad8b609713 0x25ca5c5c3ff0f05 0x268a5c6c2c1062e 0xd6a4d1c10d0182) (w 0x1b7c4204b8f866e 0x12ac0684b91908a 0x90c3a7870d0e8e 0x42c0868209014e)) (q (w 0x79c0db815b1346 0x2d5a386c277029e 0x271c29c81d70776 0xedc1dd853c938f) (w 0x1e6406184b29727 0x2e563c187590de6 0x75c5cbc32d0d4d 0x1f0459382430ba2))) (q (q (w 0x1dfc30b87650eae 0x1d7429c8759074a 0x14043868b9315f6 0x1bf2386c4df090a) (w 0xe404b83bd0246 0x1bf6053815b0e2e 0x29c37e8b930e35 0x19c11d810b021a)) (q (w 0x13fc24284df0e1a 0x2ac21a423b8a02 0xe8c25946fd890e 0x188c29285d1073e) (w 0xe7e3c881090dfa 0x38c15ec2c10579 0x1a9419382df073e 0x1d3433787930d52)))) (q (q (q (w 0x6dc1218b5f0e9e 0xe7e59a864d03ce 0xada386c1ed0f2d 0x9ac326871b8582) (w 0x1e4c0be8b868f27 0x14e430b86a9064e 0x5041cf8b930e1a 0xe7e59a870f027a)) (q (w 0x1a9413483d9167d 0x29c3c886fd0d52 0x42c086874d0cde 0x79c0db824316be) (w 0x2e22134cb3504ee 0xf642e887c30e7e 0x1d7429c86170d4a 0x2cd45aa826916a6))) (q (q (w 0xb0453342698a16 0x42c071864d1346 0x185c4e3479780ce 0xafc19388f90d52) (w 0x1e5c0a781bb02fa 0x19c202810b01c6 0x2cd41cf850b04d2 0x2e44326826b0476)) (q (w 0x1bc23cbc70f03d6 0x1d3c4d1c0e901ca 0x6dc0ad82430216 0x2b5c5b449c783ce) (w 0x14e429e861f16d6 0x2b5e5a98b9315f6 0x25c1de812300f5 0x1bb438487010116))))) (q (q (q (q (w 0x43407480e50de2 0x6dc0ad89c70216 0x121426f8ad703ce 0xaaa045c50109fe) (w 0x1d440d881b7053e 0x1d3c4d181e70486 0x48e0f3815b0486 0x1f043bd83830735)) (q (w 0xf741cd429f8ba2 0xaa40da8185053e 0x40415181ba853f 0x185c35486a5053e) (w 0x1c343ae85390c3e 0x50428281231726 0x1742091cb1b027a 0x1bcc35287bb07b2))) (q (q (w 0x2d4c072861716d6 0x2de43ae85390a7a 0xa7e58d8b55138e 0x22c091850b0822) (w 0x1c3c13b87971636 0xc9c57443bd83d6 0xe7c422831715b6 0xef438782770246)) (q (w 0x48e0f585010a0a 0x22a11dc23b1001 0x9a2045c23b1636 0x1a6a11dc50b053e) (w 0xc5c134c2990c62 0x142c208823a853f 0x48c0f5870f0116 0x48e3a587b48117)))) (q (q (q (w 0x1b7c43c423b96ca 0x268c154439f8d92 0x2d7c12182650e9e 0x21dc369887e877b) (w 0x6d4084439f873e 0xeec29b41b58552 0x1c262eb86bc8e03 0x203c18b88b51021)) (q (w 0x22e0f5808b0942 0x1152386c52509d1 0x2b4084477b886e 0x14c431184350dfa) (w 0x2d7c16f82d70d16 0x140412188850e9a 0x199c59384a30282 0x10145ad42df83ce))) (q (q (w 0x1ec121809709fe 0x1c443c887070ea6 0x34401c870d0e16 0x42c08680a715fa) (w 0x79c0db815b05be 0x199c59384ad0952 0x22141938b708073 0x8cc09c85011646)) (q (w 0x1cf437d80f280f7 0x2dac29d8525032a 0x25e08680a715fa 0x199c59381bb0216) (w 0xf6435242df96a6 0x1a2a202c4df0a16 0x221227fc5a303d2 0x140403d8b5f0652)))))) (q (q (q (q (q (w 0x1ee3338b270282 0xb7c0c382a315b1 0x90c03381bb0216 0x1d0c3a3874d0f72) (w 0x9dc01c807b080a 0x2c9c25684a30952 0x2aa201cc66709fe 0xe7203dc43701ba)) (q (w 0x1d7c181868b0a6a 0xa9407480070c36 0x7641068b7715ce 0x5042828b75077a) (w 0x12b401c823304ee 0x56c0d881b703ce 0xc0e3418b8285bf 0xe6a1dec97d0d15))) (q (q (w 0xf43a1853187fe 0x29c0688afd0e16 0x9dc16f810b021a 0x6dc25684a30952) (w 0x29c57e40d182b6 0xb7e018800e836f 0x9dc341c1b71339 0x90c39d87508e0f)) (q (w 0x82c29281ed032a 0x2dac0dd853b0a7a 0x6ea383c70700c6 0x1c1c0338235012e) (w 0x2dd45a9831f04ee 0x1c7408840978466 0x2d7c12182e30e9e 0xa8c30b81ed0d0e)))) (q (q (q (w 0x14ec29e820b0542 0x1a0c0318b6b0376 0x10441ce468381ca 0x4340db8b6b0e0f) (w 0x2d4c18f868300ce 0x19e25684a304ee 0x13fe2d1893b09fd 0x1bc403c8369003d)) (q (w 0x82c121874f0e06 0x3f407280e90376 0x14bc1ce401f8202 0x40c59d86230d16) (w 0x1d340da82a70dfa 0x2d7c121866b04ca 0x141427f801f16ee 0x34404b80670282))) (q (q (w 0x22c25484ad0072 0x5da00fc70f03d6 0x16c4c740398b66 0x7e00f880680cf) (w 0x6ea03cc0e3063d 0x18c0df408b8032 0x6cc154409782b6 0x43401d81b681a3)) (q (w 0x25c0d9c1bd0216 0xaf20dac06d04ee 0x5f40de41eb8c9a 0x19344a5826b057e) (w 0x25fc5a88b668d07 0x20040368683066a 0xffc1c14683803e 0x1dec1b2839d0732))))) (q (q (q (q (w 0x4340de80c1030e 0x2c04378877700da 0x1a0c0338097036a 0x11520dac4a1003e) (w 0xe72341c43701ba 0x14140368b2300f6 0x1aa203dc1b50942 0x14c23b41b5864e)) (q (w 0x124403b81268e07 0x1bcc22083a50e0a 0x55420383ff0822 0x1434284803b014e) (w 0x43404b81bf037a 0x14f203bc06d0216 0x2cec3464127829e 0x1d1c3a08ae30ce2))) (q (q (w 0xffc1c187770efa 0x14d42d08399073a 0x61c0bf81851666 0x6fc0aa81bd027a) (w 0x9643e9449180da 0x2dcc57887931082 0x4e413b84911646 0x1b40de817d0282)) (q (w 0x174416b896a8923 0x1a9435482190ab2 0xe641ce850307fe 0x22ac33386890a6a) (w 0x6fc0aa81bd0922 0x1eec2e8449180da 0x1c1633786a68ce3 0x2d243a4817f15b9)))) (q (q (q (w 0x12344c2470b837a 0xe943a282f305ba 0x101c28483d700ee 0x6fc0aa80c10a1a) (w 0x43405386f30882 0x1b40de810b0076 0xe0c4b48533012e 0x1ddc56e818702fe)) (q (w 0x1be438585a70de2 0x1bb43d6850907ae 0x42c01d810d014e 0x14342038097037a) (w 0x6cc03681bf02aa 0x1c3c13b809700da 0x1f9203bc07b003e 0xf1c26941b3899e))) (q (q (w 0x177449145a788a6 0x1c462d988c48e17 0x124457f471d8642 0x1dc09c813d0282) (w 0x7c38781af00f6 0x1dfc3d985a4803f 0x1ee3e185d080ef 0x15b200fc01f100d)) (q (w 0x2a62248c5db0346 0x191c19b8b4f04a6 0x7c401470f8da6 0x1d4e19a835a803f) (w 0xffc28547918582 0x1e5e036839c8f27 0x18b436047c186ca 0x26164f7847092fb))))))))) (q (q (q (q (q (q (q (q (w 0x6ea4d1c43708ed 0x221c54c49c782fa 0x221c5404ad78da6 0x2a0636982530496) (w 0x113a56cc3850ae9 0xda41cc4adb8c5e 0x2b8e292853a95bb 0x2ba618a80dd16cd)) (q (w 0xeb24e3c14f138d 0x61c0dd4aff8996 0x2cfe13282a69603 0x11ba5a7c5c10d49) (w 0x8a40f14b5386e6 0x18b433b85710ad6 0x2d5634f869b0b66 0x114422983c706e1))) (q (q (w 0x2d9600580d716b7 0x5da5b4c6770d31 0x2dae162897312ea 0x24ac5b8c5b30d31) (w 0x14407c4b7383c6 0x14225bac47108da 0x12b42844b798942 0x1adc316856c9707)) (q (w 0x2e1e2be86cb0bae 0x70435b862d0ad5 0x1b2c2be8b870bae 0x137c26c877e970f) (w 0x137c26c87829713 0x2e4e203839c9723 0x2e6621b847b08a1 0x142a5cdc6c31189)))) (q (q (q (w 0x92c0f14b9d89aa 0x10442854b9f84a6 0x1c7638e88869743 0x11da5d1c631052d) (w 0x1f925d2c0e306e6 0xc5414d4ba781ba 0x2eae12c83629753 0x6a25d6c6690d11)) (q (w 0x2ebe2b8856b0452 0x17aa557caaf0529 0x2bb44918bb1845a 0x2ece5858b9a95db) (w 0x14e44fa81b10bf1 0x2ed621f800e8363 0x229a5dbc081026d 0x2daa5dcc5b10996))) (q (q (w 0x261a5ddc2c514fe 0x29fc5dd869903fe 0x2eee16286c30ce6 0x2a025dec44d0531) (w 0xe414946058c0a 0x18943158699155e 0x14942e181b08073 0x2efe1f585ec8363)) (q (w 0x42a383c0690e0d 0x168429b4bc180ba 0xf241b84bc386ce 0xffc1bb8394978b) (w 0x2f261b98396978f 0x1eca5e5cb390a15 0x15c0e64bcd8ee2 0x2f460c782a8979f))))) (q (q (q (q (w 0x1d243a286f91586 0xf641ea855a97a7 0x174a5e5cbcb17ab 0xbcc1de4bd78f72) (w 0x2f6e27a846c97b3 0x1a842b589b10ad9 0xfc41c749b18c76 0xeb25efc56317bb)) (q (w 0x2f8e25f8be1896a 0x2e408d4be5889e 0x2e0e09e8b8297cf 0x11525d0c1411741) (w 0x840444be98a8a 0xad2010c09f0142 0x170c2fb4beb81c6 0x2fbe36688fc97db))) (q (q (w 0x26425f8c5970bf1 0x1b7434b4bf38c8e 0x2fde260845697eb 0x1e9a5fcc5ab0d2d) (w 0x2a923d3c3370c8e 0x28b41858a8d173e 0x2fee29f8970945b 0x22aa52bc64b14ad)) (q (w 0x175c5404bfd8942 0xbcc4864bff8c86 0x28fe0228a3e921b 0x2d3247ec6cf11f9) (w 0x177c546835b0c06 0x1b243d346039322 0x300636489908f4f 0x197a516c6df1459)))) (q (q (q (w 0xfbc1c74c038db6 0x156a602c47308e2 0xd72603c5c506ee 0x302e52d8c09910e) (w 0x5da01cc0391571 0x5da606c0310a86 0x2202607c2971302 0xad40be8a039406)) (q (w 0x2214447832701c6 0x5c42a44c1186f2 0x18f432e4c138b5e 0x305e2cb8a4e982b) (w 0x18f460cc57d0cb9 0x15ac0e0856c9837 0x307e2948548983b 0x151a610c5830cb9))) (q (q (w 0x298a611c5790a52 0x69c4ee4a63845a 0x19045438226984b 0x1b5c6104a8784d6) (w 0x30a638e8602984f 0x1794548ca91146d 0x13c0d54c2b8346 0xc7426788b4985b)) (q (w 0x15e42948c1c985f 0x3b42304c318c7a 0x18f42bc865c9867 0x30de36d8aba986b) (w 0x30e607380eb0881 0x30ee3c183a5151e 0xf9261ec1f906b5 0x17241ba83df87be)))))) (q (q (q (q (q (w 0x16ac4588c2687cb 0x51412883629163 0x2cb62928b2c987f 0x8ac0bb8a390139) (w 0x28e61b2844e8457 0x2afa620c3790735 0x1b3c35d4c438c76 0x311e23c88da988b)) (q (w 0x2fba624c0691449 0xcc44764c4b88fe 0x1a44eb48ed92e6 0x2a9e0a58aa693af) (w 0x27b2626c0d914c1 0x135c2844c4f81ee 0xb3410b4c518946 0x314e2948638842f))) (q (q (w 0x114262ac47b08e1 0x1432017c44f005e 0x9bc16f4c57827a 0x41a16fc29b052a) (w 0x316e09e8c598196 0xc5416fc2df08a9 0x1b6c4614c5d81ba 0x190c2eb86b698bf)) (q (w 0x318e16e8b4498c3 0x1af2041c083022d 0x319e2ee8c6589e6 0x11ca571c15915c5) (w 0x7fc0ba4c698c92 0x31b618e869e98d7 0x1a72637c31d0d35 0xc6c34c4c71899e)))) (q (q (q (w 0xc9c1534c738ce6 0x31ce2dc8c7298eb 0x147a23ac25f08e9 0xfbc2394c778836) (w 0x18fc62a4c7988e2 0x31ee23f8a8898ab 0x310a63ec2cf0529 0xf1c2294c438d86)) (q (w 0x169c2284c7f88a2 0x3206261851a8b4f 0x320e31e857d0cb5 0x11b24d9c5791365) (w 0x1442384c85886e 0x126c08d4c8788da 0x321a645c2af1913 0x323631f843708f6))) (q (q (w 0x11ca647c5ab0a91 0x14fc32d4c91809e 0x2fde4518bf70c52 0x324e2d585b106e1) (w 0x1aea64ac3fd0729 0x45a5d8c6b71762 0x18bc6434c978102 0x130c2284c998c4a)) (q (w 0x3276261851c9937 0x2da264fc43b08a1 0x8142de4b698b56 0x328e37088c29943) (w 0x32961f483eb0d79 0x113c653c62f0d2d 0x16f2654c3bf0786 0x10f46434cab8406))))) (q (q (q (q (w 0x32be2c08660995b 0x1432654c3c11951 0x2040514cb18942 0x32d6167865c9967) (w 0x11b265bc5e10c1d 0x32943084cb9871e 0x32ee19382be994b 0x151a65ec43d08e1)) (q (w 0x32fe319854b18d6 0x233a660c3fd0a39 0x1b1434b4cc38dba 0x174a662c6730b56) (w 0x1b5c32e4cc7842a 0x332e260844e9993 0x333626086c7114d 0x13ea667c19f0575))) (q (q (w 0x30f44624cd18752 0x33262be8cc8987b 0x1c2a669c6b109f5 0x1cec0ca44f389e6) (w 0x112e225854a8e17 0x2ed266ac89d0551 0x192423784710716 0x335e11185ec976b)) (q (w 0x33660b6826d0525 0xada465c2451195 0x190c2b54cdb8c96 0xeec24283a499bb) (w 0x338632586fe99bf 0x338e2eb86430ae5 0x3396194832b11a1 0x7ec673c03102e9)))) (q (q (q (w 0x33ae2a48ce98a8e 0x16ac46786970c5a 0x8540c84ced8dae 0x2262677c55b0abe) (w 0xedc1ca4cf18a52 0x33ce2ce84090d12 0x142a67ac75f0609 0x1a7a67bc39b0202)) (q (w 0x2fa67cc31d0dbe 0x2fca67dc43b01ae 0x22741534bf38676 0x78a67fc0ed19fb) (w 0x1a6c34b820305ca 0x2d414482749a03 0x642208cde8513 0xa0434682830d16))) (q (q (w 0x1efe3df828299bf 0x2f6e322843d17b5 0x33c2681c2fd0d19 0x2c740b04cf18af6) (w 0x1d1437c873301e2 0x7c43484d058e92 0x8bc1fc85ea9a0f 0xbf468382809a13)) (q (w 0x342e3188a289a0f 0x3c4154803f08c5 0x28dc02789889a1b 0x67405c80fa9a1f) (w 0x118205cc2b705e2 0x68c50242f189aa 0x68c19a82b6940b 0x165429c4d118c96))))))) (q (q (q (q (q (q (w 0x230646084609a27 0x1a6268ac637052d 0x264268bc4c50b76 0xe5268cc5d70c86) (w 0x1d643c24d1b8772 0x347e365865c9a3b 0x2aea690c62f08ed 0x13744ec4d238d9e)) (q (w 0x13743524d258cce 0x1b3c65a4d278cce 0xb341838cd89a53 0x34ae09d810c99b3) (w 0x282a4d6c40f1359 0x302c52d897f110e 0x15b41f8838c9417 0x3352696c8991817))) (q (q (w 0x175c4d84d2f81da 0x34ce13882b69a63 0x34d632082cb0cc1 0x16ea47ac2f311e9) (w 0x256269bc3d1040a 0x18bc22a495986f2 0x34ee2ef8a8c9a73 0x142269ec3e90a41)) (q (w 0xecc2594d3f89ba 0xf5430c89169a83 0x192c5024d43880a 0x191c19b8c00940b) (w 0x119450d88c09a8b 0xad415b80e30c6a 0x306250dc4dd0c96 0x15f46984c198d96)))) (q (q (q (w 0x16c420f86149a63 0x10dc23c8a889a8f 0x134618e84d09a93 0x32826a5c3cb06e1) (w 0xb145434ca187a2 0x315621b8c54950f 0x3462639c6c918e5 0x18ec6944d198d8a)) (q (w 0x30663218c189a53 0x2a82268c6df09a1 0x190c5c34aa18da2 0x307631e8c1c970f) (w 0x313a622c63b1889 0x1b5c4584c4f8c9a 0x1e8e25d87a29163 0x1ea25d9c6731765))) (q (q (w 0xb0452a47a98d92 0x2bb63228aec94ab 0x1c72505c6d31415 0x192c615471d8da6) (w 0x2a9e3708aa69857 0x13fa50ec64b1439 0x138c1f244ff83ce 0x30a63698c2887cb)) (q (w 0x10a2301c6c90c05 0x15ca214c42b074e 0x2d92215c56f0c4e 0x1b0c5d9456f8876) (w 0x2d9619e8c2a8ae7 0x2e025d9c58319d9 0x10041f24b818766 0x30ae0ac88cc87cb))))) (q (q (q (q (w 0x2d7a676c1651719 0x2c4a6a6c2f705fa 0x18bc5f44b138192 0x2fa634d869f04d2) (w 0x353e06e8323099e 0x18bc22a80311789 0xc8c47182690d3e 0x4da471c4cf01ba)) (q (w 0x354e34f8d519a6e 0xb5c05384e9124d 0x6e41428281041a 0x61c12f89210552) (w 0x6e40f482809aab 0x35560c3825f1aaa 0x97c6aa80130509 0x355629281870376))) (q (q (w 0x1eec3a2859b0ba5 0x35660af82849aaf 0x356e0c4805b0375 0x357632082cb0cb9) (w 0x357e09a800b0235 0xdc46b0c3c90d3d 0x35960c38a769ac7 0x118a4b2c5c112c9)) (q (w 0xde46b3c43101ce 0xb5c16c82a49ad3 0x8344bd855c9ad7 0x150c1b8497b841e) (w 0xde42ad45438062 0x2aa26b7c5251adb 0x35c622f8395085a 0x1a7a6b9c0ed0211)))) (q (q (q (w 0x139a6bac5b30642 0x14da273c7470f3e 0x1e7e30e83670b32 0xe520b1c1e702c5) (w 0x13744084d7786f2 0x12b43484d799006 0x223c4384d7b8b2e 0x165c49d8a169afb)) (q (w 0x35fe2cb853c9277 0x4fe3e6813f0fc9 0x278e32189e30ae9 0x248a69ecd3d0a35) (w 0x12342834d818d86 0x8542fe4d83890e 0x11e46654d858416 0x1e1624687849b0f))) (q (q (w 0x3626027805308dd 0x362e021804708dd 0x14e41dc859b11a1 0x13843524d8d8a76) (w 0x226c3534d8f8cda 0x138427188d09137 0x106e20d83ac9b23 0xecc2844d938842)) (q (w 0x124c27c4d958a16 0x36662c38d349b2f 0x21b26cdc63d107d 0x64a6cec5c90b9a) (w 0x1e626cfc6f90e7a 0x35066a087998eb2 0x157a27dc49309f5 0x224c15d4da186fa)))))) (q (q (q (q (q (w 0x369608d81349b47 0x369e0b086f90e69 0x357432e863b108d 0x1d1439d81909b53) (w 0x360631d8d809b57 0x27e26d6c40f0bf9 0x187c2ae49f993e6 0xcac4904daf8552)) (q (w 0x3d42384db1831a 0x35826d9c43f0c9a 0x56414243c7878e 0x34ee69d8c009ac3) (w 0x36d60e880250395 0x4da6dbc13b0fc9 0x12c26dcc2050406 0x122c6ddc7430f2a))) (q (q (w 0xa0c00c8da68917 0x7e41af4da78502 0xf5c2fb4dbd8406 0x25ca6dfc5c90d4a) (w 0x135c3c14dc18586 0x65c4a14dc389b6 0x1b026e2c2b51386 0x192c6674dc78676)) (q (w 0x22563338894999f 0xa9a6e4c17d1431 0x6fa6e5c25f01da 0x11c1c64dcd82b2) (w 0x374606088cc9b9f 0x35ca6e9c5770ad9 0x61c1524dd580da 0x170c5f84dd784be)))) (q (q (q (w 0x376e0c381bc9bb3 0x18fc64684371971 0x377e2cf88d09bbb 0x3b46f0c18712b9) (w 0x379630f8d6c9bc7 0x379e367863b0d71 0xae26f4c1871a5d 0xada6f5c2b7185a)) (q (w 0x30b613582bd185a 0x14826f6c6a30555 0x190c35c4def8296 0x37ce1b9842a9be3) (w 0x37d615f83731319 0x151a6fbc64b0aea 0x188a673c54919ce 0xdbc2a64df98862))) (q (q (w 0x3be07784609bf7 0x1462600c6431801 0x1bba6fec4d50986 0x38060768dff95ee) (w 0xba6c3c4371b0d 0x14e2701c4c1086e 0x26da702c1ef03e6 0x22244404e078d9a)) (q (w 0x9841318abc9c13 0x280e1bc8a029c17 0x28be1c080f1145d 0xa4a706c7330e89) (w 0xc9c5f54e0f8c56 0x32460298c9097d7 0x2342708c053071d 0x5643ae4e138b8e))))) (q (q (q (q (w 0x1a2a70bc5971c2b 0x33dc2324e198cce 0x255267bc40f06f2 0x1cf270dc40f06f2) (w 0x280270eccef0df2 0x53c1434e1f8946 0x388e09e810c9c43 0x35b258ac3791629)) (q (w 0xab2712c8810c3a 0x188444042ad881e 0x56c1b4853a9c4f 0x38ae20485fe9c53) (w 0xe6a026c04d071d 0xc9c6e54e2d80d2 0x3340628bd29c5f 0x38ce56187449c63))) (q (q (w 0x141a71ac02d02e9 0x3940834e378946 0x304626e8c109c73 0x24923c3c4410f0d) (w 0x9841404e3b818a 0x35366a68b5f1c7b 0x2d7a71fc7790705 0x17343524b6396c6)) (q (w 0x6c0db4e4189be 0x11043b9836a9c87 0x391e27f89269c8b 0x117a724c4e11249) (w 0x392e1bc842f09c2 0x105a726c2630e2d 0xe0453a44178f16 0xedc286478b8312)))) (q (q (q (w 0x1432727c407073a 0x1c0620383670e02 0x1bca728c2110379 0x1a22729c745030a) (w 0x114272ac669090a 0xbdc3454e578902 0x396e4688e598cd6 0x17da72ec1e911a1)) (q (w 0xe5272fc5fd03da 0xd44414e6186ce 0x1ce2731c0ed006e 0xecc2fb4e658e82) (w 0x64a733c59d0d12 0x16742fb4e659cca 0x39ae2098d849cd3 0x132637084c918d9))) (q (q (w 0xaaa48fc0db123d 0x10943084e6d82fa 0x39c625082ac9cdf 0x2764739c6170ab9) (w 0x4fc2854e758b86 0x182e30580a09cef 0x28ba73cc2190bf9 0x8642ae4a2f831e)) (q (w 0x7cc2ff4e7b8422 0x39fe20785069cfb 0x3a0602d80eb0211 0x3a0e1f083d70bf9) (w 0x30e4220838108c5 0x122624486229d0b 0x2e52743c3dd1425 0x192c15e4e89890a)))))))) (q (q (q (q (q (q (q (w 0x6fc10581949d17 0x1b845604e8d8376 0x19943524e8f862e 0x19ac3454e918d3a) (w 0x3a5639f8e8c9d27 0x6f274bc1491009 0x1d7a0b1c1bb02c6 0xafa3afc30503b6)) (q (w 0xd7c31288e512c6 0xd8a4b1c6e10d36 0x1d1274cc3170dc2 0xb74311470b8e16) (w 0x39d453588fe9d37 0x3a760d3857094d7 0x3a7e198833503c5 0x16540934ea18572))) (q (q (w 0x22a093c69f04d2 0x640df408b8026 0x1ce474642698026 0xf541ee85f69d47) (w 0x3a9e33683a49d4b 0x15d2754c1ed037d 0x5444484eab8bb6 0x1aa2448c15904be)) (q (w 0x17ea756c66f05ae 0x17ee11b81bd042a 0x15dc2eb852919b9 0x3ac63bf878e9d5f) (w 0x1faa759c647057d 0x8dc3a24eb5863a 0xbdc71e4eb7847a 0xe9439f81949c7b)))) (q (q (q (w 0x1fea75cc37506f2 0x33144184ebb863a 0x20d641b882d106a 0x233c1798e211535) (w 0x19d41d64a9b8b56 0xe941dc85fe9c43 0xee456f4ebd9592 0x191c19b8b1e9d7f)) (q (w 0x1b2437088609d83 0x54417d82869d87 0x3b1e13184409d8b 0x374a764c5d71be1) (w 0x374e32185290bae 0x3b2e32383370d75 0x3b2a766c7710e69 0x3b3e41b88270ce6))) (q (q (w 0x3b3a768c62d0a8d 0x151a767c8370d92 0x16e40ba4ed38aee 0x3b4e2948ed29dab) (w 0x17dc2ea82370bfd 0x2d163358b449daf 0x191c19b8a291bd5 0x1ba452a4a2984d6)) (q (w 0x3b6e11983589db3 0x27f655889fd0d21 0x3b7610a8211152d 0x354a76fcce509cd) (w 0x36e42dd4ee1863a 0x3b8e09b869d07a2 0x3b9636a86d310b5 0x3b9e18a8149042d))))) (q (q (q (q (w 0x34324fec59713f9 0xc4c4434d0d84be 0x3bae1b083631dd3 0x914126897f1811) (w 0x3a5c3f24c099dd6 0xd8c12688869dd7 0x16bc2a44eed86ba 0xe6a0b4c58502d2)) (q (w 0xcc1cd405980b2 0x1ea413688ca9ddf 0x1ea618b829b052a 0xd821f1c71d07c5) (w 0xc2c778c8871196 0x3bce3648eed0636 0xf8e18b86c907c5 0x239466c86771a2d))) (q (q (w 0x85c12289b51196 0x232a10bc3171d32 0x26d61b1835d0662 0xc2c54688cb1549) (w 0x9c405c4aa5936a 0x2e63238dc503c6 0xa0266cc4e919dd 0x37163468d178c36)) (q (w 0x1af274cc37b08c5 0x3c474c4ef58b82 0xc2418c8ef09d33 0x78a776c6d51dda) (w 0x3702778c247049e 0x14946774dc182da 0x91412680b899df 0x33ba05cc33706b6)))) (q (q (q (w 0xfd427c4cef8e72 0x184277bcabf1322 0x33c442b4ef98bbe 0x2bc446e4efb90b2) (w 0x171c2fe4efd81c6 0x3bfe10881928b8f 0x85a780c19f19b5 0x2dbc42f42178dc2)) (q (w 0x28ac4614f039076 0x1ba47734a2b862e 0x7442c2817a9dcf 0x442204f058392) (w 0x3c1e2e586a68023 0x15d2784c3b30739 0x106428e4f0b8a46 0x1ba44a24f0d8dba))) (q (q (w 0x3c462e585f89e1f 0x3b42789ca8d06b9 0x3b465fc85850b56 0x3c566da817b0395) (w 0xa1414181ef02c1 0xece1d983949e2f 0x26d4506824513e5 0x16046058570936b)) (q (w 0x3c664ff856c9817 0x3a8278dc33d1a01 0x2cc278ec26b1302 0x3c8610c8f1f83e6) (w 0x78c1278dcf03a1 0x226411689ff07e2 0x18d415a85811126 0x373e32082bb04e2)))))) (q (q (q (q (q (w 0x15b2791c5811829 0x10841d64f258bb6 0x3c9e07681068843 0x2fe2794c5e10c21) (w 0x16e40f14f2b8dba 0x3cbe0a283589e5b 0x3cc62a483c90b79 0x3c42799c6f31b85)) (q (w 0x18f46574f35964e 0xa6c13688c6995f 0x189432e48c7852a 0x377a62fc6db18be) (w 0xc743f44ddf8b3a 0x3ce610a86a69e6f 0x26d279dcd851b3d 0x17408449b58292))) (q (q (w 0x10aa79fc0eb1e7b 0x178c1c64f418b82 0x3d161bd89249e87 0x224a605c19f1815) (w 0x67c66782b50d5e 0x19827a4c5811e8f 0x84459d4f4b8b0e 0x3d3e6e58f4d8552)) (q (w 0x34ca091c1230b49 0x14821a5c8cb0696 0xb1c4da4f51883e 0x302e3208c0a936b) (w 0x19727a9c5810cc5 0x5247764f558b0e 0x3d5e775835c9ddb 0x3d66193813906b9)))) (q (q (q (w 0x3d027adc18f124d 0x38340b04f4186e6 0x1b8426e885c9c1b 0xeb27aec681117e) (w 0x23927afc4b7098a 0x7bc3af4f61848a 0x2e27b2c2d71ec7 0xe6a05cc2c70ce6)) (q (w 0xe044e64f678822 0x55c4484f6981d6 0x3dae10f88e49123 0x29ae23080e314d5) (w 0x197460a8641107d 0x31ce6398886982b 0xc7445a4f6d8d76 0x221c2f286b89edf))) (q (q (w 0xc6c18e87f3151a 0xfd455f4f718ce6 0x259a7b9c6730d72 0x1cec75b49678282) (w 0xe27bace8d037e 0xe636d82cf062e 0x37ae15b86f51bd5 0x1f127bbc2290569)) (q (w 0x180c2c64f799d8a 0xa1c47a87aa8c07 0x3dee11485ea91eb 0xcea7bec5b3110d) (w 0x23127bfcd190b66 0x152a7c0cd191efa 0x183a76ac5471daa 0x2ffc2eb8d191efa))))) (q (q (q (q (w 0x3e0e02785709efb 0x7427c2c24506b5 0x17946004f879196 0x2afc2498ef69803) (w 0x3e263218c73116a 0x336a78ccf190ae1 0x9ac0cf8ced1d3e 0x221c6004f8b859a)) (q (w 0x30b2600ca8d0636 0x9ac323833714ca 0x33b474f4a658582 0x3e360218072985b) (w 0x20027b0cf6106bd 0x4e45a04f8f81da 0xb1c0cb8f149683 0x3e461048f789e2b))) (q (q (w 0x78a7c9cb69173d 0x18b433b8c1d0bb6 0x17641d64f958b66 0x3e662d981e29f2f) (w 0x2fca6d1c64b1b45 0x33ac51d4f9b8c02 0x1b5c2d586250c4e 0x5f47a04ceb8b06)) (q (w 0x3e6e2d98f9a9e83 0x5644238d5510e5 0x307e2bb8c1e9aab 0x25c27cec5eb1321) (w 0x19dc7964f9f9c42 0x3e8602d810a9e5b 0x1a7a7d1c3c312e1 0x3cb6188869b1e5a)))) (q (q (q (w 0x1a5a7cecf731f39 0x7ec2a64fa39f46 0x3e9602f895083f7 0xa02709c5c51c25) (w 0x17c0de4fa782a2 0x380e23c8e0280bf 0x351a279c6c709e5 0xb343d44d478dba)) (q (w 0xf8e16683e28f53 0x124262fc2cf18bd 0x7b411d44918c96 0xd0e1a188ec8477) (w 0x3772476c6471b8d 0xb346044dc788f6 0x85e16682169813 0x3d226eec1491e1d))) (q (q (w 0xb1c5524f0f8596 0x3d263648f70954b 0x3e527b8c6d31ef9 0x181c7cd4f7d8afa) (w 0x28a61608a288c0f 0x25ea1a5c3550695 0xa7477e4355831a 0x2e636480b892f7)) (q (w 0x2f1275cc37b1d71 0x11542a282df0012 0xa54318869d0c6e 0xc8c06e829b099e) (w 0x14fc017837085bf 0x18a422783c90cc6 0x1894260869708fe 0x238a77ec6d91392))))))) (q (q (q (q (q (q (w 0xb041a148e39a9e 0x25ee350897a8687 0x3e62664c63d1991 0x353e34d869f0cee) (w 0x1a408643118622 0x189431882be9f2b 0x3e6e0f985f89f33 0x25ca462cb0b1189)) (q (w 0x1752585c92b02ca 0x55c142496b92d6 0x2b2e1918aca9f53 0x26c2187c30f13ed) (w 0x26c629485790bc6 0x307a7d5c6d71905 0x1aaa674c52919d2 0x18d42e082bf064e))) (q (q (w 0xdcc07185710856 0x1374325891708c2 0x24ac57c81e29f5b 0x2be6316869a9257) (w 0x8ea7d7c99d1031 0x56447a423b84c2 0xa127d8c4c111eb 0x3ac2304fb384c6)) (q (w 0x3ede36c89b69f6b 0x15dc2d58ce91985 0x2bfe25d8afe9f73 0x3dca7ddc2c91805) (w 0x6cc47a4fbd866e 0x267409e86db100e 0xb2441d4fbf8ffe 0x22bc31e865d136e)))) (q (q (q (w 0xb2477e4fc18d02 0x3f1642d88411f87 0x3ebe1648efd1f5d 0x3ebc41e8fb11075) (w 0xb2477e88049f5f 0x34f46548f9e9f63 0x20ec23f84c10a42 0x22bc7d781391f62)) (q (w 0x3f0c4154f9f8d02 0x3f042be8f9f104e 0x3b044d44f9f9f7e 0x16dc1d64faf89aa) (w 0x1a7c2f386751f63 0x3ad42678f2d0d36 0x1b4086813d0fd6 0x30c436d865d0592))) (q (q (w 0x1ff47cf85791f82 0x133c6364f9f8c7a 0x3efe60088b498db 0x115a7cfcf9f1019) (w 0xdbc4cc802d805a 0xd7c12488e49f8f 0x19cc46f88a69f93 0x3f2e7df881091bf)) (q (w 0xe4c61d842f122d 0x1ff27e6c06507fe 0x3e445464fcf933a 0xd7a7c8c2f31d6a) (w 0x3f4618e83110496 0xc747e488d50d35 0x3f2c3e687e509ba 0x4f40a081390366))))) (q (q (q (q (w 0x350c28541b39f9e 0x3ebc48c881e91ab 0x6cc22c86df133a 0x3ab47ba4faf9002) (w 0xedc1b54f75850e 0xafa7e5c2ad1566 0x1dcc7e54fcf84ba 0x3dd40ab81591872)) (q (w 0x4227bac4dd0202 0x20447ba8fcb80da 0x1b2474087ff1016 0x3ebc0d985510dbe) (w 0x68c7e741b38ffa 0xc6c54682831d3e 0x78a7bac64b05e6 0x86437b4faf8346))) (q (q (w 0xc144c58e910eb6 0xa142ca859b1d5a 0x1a040ac87ab050e 0x3f3e0ab8e8c9d23) (w 0x3f4e03e80db026d 0x1a6c47281a31f31 0x6cc4024f9986be 0x3e667ba8f989fab)) (q (w 0x16542dc87ab100d 0xcc454681e3146a 0x13040718f99066a 0xcc63ff8fcb0dc2) (w 0x3e660f881e70bfd 0x432198c3310ff9 0xcc409c814b0f9e 0x3dac1b143319faa)))) (q (q (q (w 0x3e3c08347cf86ba 0x3e443e781391ed7 0x20ec74084c10dc2 0xcc440a882705aa) (w 0x6ce0d98f9f0ca2 0x67c1658f0f1b9d 0x302c02888988663 0x7fc0bd4c0b8b02)) (q (w 0x7326e7c1cb1b6a 0x87c0f141cd99ae 0x3df67be869a843f 0x34b60cf864b1a59) (w 0x72a7c8c4090bed 0xd2474f869903fe 0xb1c66782b50c62 0x3c8a1a4caa5033e))) (q (q (w 0x2de27cfc2d30db6 0x224c6fa4b7989ba 0x1a9419385c10856 0x13747d686191112) (w 0xfc40e64df58c96 0x224c1428899029e 0x7360cf825d0c6a 0x14ec29c83b91b21)) (q (w 0x187c13c898b1e0e 0x28fc69642798c36 0x7363258635039a 0xa1c142826104f1) (w 0xe942cc8f9084f3 0xbec3a4453b9b1e 0x5743df4d2d85ea 0x14ec2e58d2d050e)))))) (q (q (q (q (q (w 0x3ac0738c390df2 0x35641b488e08a77 0x1e7c3c148e182be 0x3e462308a8f085e) (w 0x1f327d6c3bf06e1 0x2a9409c810d00d2 0x3f5616386e1154e 0x3bec42d82791d85)) (q (w 0x3a7c1b98d7903ca 0x22741ac8463064e 0xa1c14282f30c42 0x3bcc1a581c9029e) (w 0x42409c8057154a 0x9e61638459020e 0x7940038ead19e9 0xf9429d8d790506))) (q (q (w 0x97419b8e9f11c2 0x202c4038af1100a 0x39c0758ccf056a 0x1a0422c827901c6) (w 0xb1c0cf864b0aa2 0x15ec2bf87ff1faa 0x38c7ba834884f3 0xd265528139020e)) (q (w 0x42229dc6e10ffe 0x74402b81cd143e 0xd2436f86c90696 0x736163819f0c96) (w 0x20da1a4cc010171 0x11640e6882b1bea 0x9e41a4853b033e 0x6ce40081b308b2)))) (q (q (q (w 0x336a0e6c2610505 0x170419385750c6a 0x1194460888906e6 0x117a13cc64b08c2) (w 0x1aac44485c11432 0x17046f98e008693 0x3b473680ed1136 0x226e2188d9e8a77)) (q (w 0x398c0f782d71cc9 0xaa46b9890b0422 0x3b412f88cd1b96 0x287e7a088c09433) (w 0x286267ac95f19aa 0x3b412f88cd01a2 0x6cc2a88d730ffe 0x1184195889a81a3))) (q (q (w 0x6ce0768cff19aa 0x226e26e80ed19e9 0x3efa67ac2d31e45 0x37d64128df38982) (w 0xaa4736c03f08c9 0x148c60e4ef381e2 0xc443f54efb8a72 0x351a791c19f0336)) (q (w 0x15b42ec83ad1de2 0x189431686770cea 0xfc41d64ef18afe 0x25dc1b685710ada) (w 0x18bc33b867508aa 0x3dd62bd85290c4a 0x18c43328b4f1bed 0x6d633281b50c5a))))) (q (q (q (q (w 0x3dd25a7c42d08c1 0x106c0434f758982 0x28d42dc851d026e 0x5643e3441b8982) (w 0x3f561b683ac8f8f 0x3d127ebc1a30621 0x3d161ce839b06ce 0x230454783dd0ce1)) (q (w 0x14415a467188ca 0x3f6e7758aa49fb3 0x1a6c6a985b91ee9 0x133c7bac4c90292) (w 0x3f6c3f5883b1d6a 0x115420487c09fbb 0x2a3c216842f0f06 0xfd42b54fdf88c2))) (q (q (w 0xdbc29f841b07de 0x12040a48d531faa 0x19d422a88e7078e 0x31b434d8af90c5e) (w 0x11643f2831d099e 0x5243e7441b8c96 0x3ad416a84cf1fc3 0x106c7f1c7eb1076)) (q (w 0x34406580c11fba 0x1a6c7918ef08837 0x1fac41d8eb5099e 0x33047a24ef19fb6) (w 0x135427084e31dd6 0x3a8e3788ea29983 0x82c660867101d6 0x1b40ac830d037e)))) (q (q (q (w 0x1fbc2608fb90fe2 0x33062f885510fce 0x135424081491e19 0x388431781b511ce) (w 0x133c7eb84d10d36 0x33422c8cc1063a 0x32c20d8ef1018a 0x3bc47f180d10182)) (q (w 0x106e06880cb0836 0x1a6c317848111cd 0x12847ef4cc1899e 0x24641f282ad01fa) (w 0x3302778c4dd0182 0x106c27e87e5063a 0x34406580c108b2 0x1afc74f8fc88837))) (q (q (w 0x1afe18e81371b72 0x330620d86e11009 0x36e2786c0cb0fc9 0x286c6388e9f069a) (w 0x13740cf82c7036a 0xe720dac4cf063a 0x103c1b28a1b8206 0x30424084571232)) (q (w 0x133c26e8459103e 0x3bc60668ef09b73 0x3040da8db91016 0x2d3a0dac6df0dc2) (w 0x120448c88e701fa 0x6d442080c108b2 0x137436f86e11e1a 0x2d3e3b6836a836b)))))))))) (q (q (q (q (q (q (w 0x106c06881b51981 0x2acc24089ba836b 0xec41cc441b80da 0x33060758fa09377) (w 0x1ffa5e0c0eb1781 0x1afc69c41b5836a 0x1b840a484c90d36 0x2222264c4cf063a)) (q (w 0x19c446084610432 0x11541b283968d7f 0x1b84260851d07fa 0x119409c84d5100a) (w 0xfc216810b12be 0x6bc6cf8d0d006a 0xcac12f80ed0552 0x5446824db99b96))) (q (q (w 0xc7414087e702b2 0x3d5a682c25f05e6 0x3c3640284fd0dc2 0x3bcc0d98ef10d7d) (w 0xb546828f0d09ba 0xc9c19583291b72 0xa7407680c11b96 0x31406680cb04be)) (q (w 0xc743708f749a0b 0xfc4af4ef3899e 0x13740768cd50366 0xc743708fe09e1b) (w 0x6d42a88d049e47 0x39b40d941b581a2 0x1ffa0d9c0ed19aa 0xcc46ae41b5836a)))) (q (q (q (w 0x3e7c0da43318b02 0x11fc4d989bc9cdb 0x133c7ef4f458db2 0x1f5c1b28a269eaf) (w 0x1f3c317814508aa 0xb2418e84cf0d36 0x3f1441d87ef1032 0x1f9a7bacf450db6)) (q (w 0x4e447284cf063e 0x68c5468f1306b6 0xc9c36d82c904f2 0x239626e84611112) (w 0x23943f58f571029 0x1374460846507ba 0x222410c86711eea 0x13742a884611182))) (q (q (w 0x246c40546719eea 0x33433880fd11cb 0x19c606080cb1eea 0x133c789cf7d19f1) (w 0xb247e087eb1d6a 0x1b6c3388cc90afa 0x39b406880cb036a 0x6d47a288048ce3)) (q (w 0x3c32664c0d10182 0x39b60668551035e 0xf9426e80ed1fbd 0x354a7abce710fce) (w 0x226c51385791652 0xc7436d85511e1a 0x1a6c317845506ca 0x3047ab84cf063a))))) (q (q (q (q (w 0x1b6c73680cd0196 0x3b406685510d7e 0x3440da8cc909ba 0xf9c7104cc98ce2) (w 0x92c34d8b550c26 0xc442ed84d1063a 0x1b5c31e87ef099e 0x2d567d5847f0afa)) (q (w 0x1b5c267831d1e25 0x15f444d8b549aa7 0x34406581b51992 0x3eac7a241b58ce2) (w 0x4f448d467188fe 0x6d60da87fe96ab 0x33263fd8df30fdd 0x30bc43084c9108d))) (q (q (w 0xb547914df39992 0x30bc26788611de6 0x37ce6f9829d1992 0x1f920dac1b51021) (w 0xea427c4e6d985e 0x39b40da4ef3874e 0x1ffc068c0d10196 0x1662098058836b)) (q (w 0x1384786c42f08c1 0x3be21880ee9e27 0x36542858aeb1715 0xcac0bf89209717) (w 0x2c760788b1c9e8b 0x1a5c42b85950f8d 0x3045544f5797f2 0x1ef647a87bd1eeb)))) (q (q (q (w 0x1ea7bec0c108ad 0x3a7c3b5407b8e96 0x3ee61b88cca9f43 0x3ef27e0c25f1201) (w 0x10e42274fbd8c8e 0x32c7934fc58976 0x30066008f809fb7 0x3e0614e8f8f18b5)) (q (w 0x3f7e6178fdd8fca 0x3bdc69d84bb1169 0x116457888010c8e 0x2e127f0c6a109fa) (w 0x13e27f1c59506ca 0x1af425d8695194a 0x32967ef8fe08d2b 0x3f96227802f1789))) (q (q (w 0x33a62d5857719d1 0x3f9e3148637056d 0x3de27f4c61d08bd 0x3c9a7f5c0cb01d6) (w 0x3e047f04fed827a 0x32943fa4fe19016 0x1eda7f0cc2f1fc2 0x11642404f759eea)) (q (w 0x101c7304fef89fa 0x3fc60a7875c9cc3 0x20d44538fe3089d 0x177c69d86950c52) (w 0x20bc5cf81e3110e 0x1a0418b831b0616 0x37a43fe46959802 0x300440487ff07c6)))))) (q (q (q (q (w 0x1af42e08ad2906b 0x201c1f1871d0ffa 0x20d426a87ff1012 0x13f434a8a3b1802) (w 0x20021f1c67308b2 0x221c77b48358c8e 0x12ec2d983e3106a 0x3fbc34a88b5169a)) (q (w 0xd6a1f1c4fd08b2 0x3aaa34ac257059a 0x35d457c892b0c4a 0x259a41ac3171186) (w 0x5941494eab81da 0x2ef42a64fe3859a 0x7740ef833e977b 0xc6c4438d3a867f))) (q (q (w 0x221c27c8a989a77 0x2e6c45a85b30976 0x2f1227cc63b1a76 0x9d422a8a998016) (w 0x7dc30842898512 0x1f9a7f7c3e90b66 0x3e043f94ff39f02 0x3f767ee88009f03)) (q (w 0x3ec02180890139 0xad40a6827313be 0x3bcc16487a7146e 0xb4c7aa40899886) (w 0x109c0448fdc9eab 0x3e7468482290446 0x3bcc25d8fbf11be 0x310c6f38ef71ee6)))) (q (q (q (w 0x30bc33984fd08b2 0x10543ec40898c76 0x30bc19b8fdc8447 0x37a47f940898112) (w 0x115405a82749887 0x3f9434b4de78c72 0xc746218f809def 0x201a621c4591af2)) (q (w 0x165440487fd1c2a 0x189462186991f03 0x310e32088010c7a 0x3e76036813d0215) (w 0x1ff47f2c0ed0fca 0x354c7c08cf89fe7 0x29da7c0cff3099e 0x26727f9c2b702fa))) (q (q (w 0x1f947fac0cb027a 0xb246f54ff78ffa 0x16cc31888011d3e 0x354c18e8cf90d36) (w 0x310c7c08ff7099e 0x133c1648fdc9887 0x310c5d98ceb184e 0x310e0658d609767)) (q (w 0x2d7a675c6411b35 0x133c6374cf98416 0x22c4223854698df 0x194c77b48b18b56) (w 0x329c6250c52 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(8,224859053506566),(15,1026920227353051177),(16,515044718053547161499015979150),(20,125355601207437),(22,990910678431998085),(23,120960776290437),(28,9335174033409236705448),(37,13825794191),(38,126457663250575),(44,62127104729095),(47,26391030841351),(51,30239321489415),(59,33853944789827131569438764),(60,10133774368),(61,33854018585804027250196524),(65,544759511306622050728527675525),(68,633902378470289162910393098293),(69,22542538678277),(75,55528558764037),(89,102265387180181),(92,9408979005957958197417),(94,100067639189659),(95,7748447747163028619411),(104,1139537711398051893),(105,846777897163399315),(119,51682885427219),(130,83015275544584),(139,66498963579883003948712076),(145,33853944789819433645621292),(147,633901772789619494721535385668),(148,2147663889),(159,85771571437601),(177,88255274414892394825711620),(180,1085493419445690537),(216,4685981960860659916841),(217,38387158331941710465400836),(218,139103724535895),(219,1918587497101152796676),(224,1121523314164293729),(230,32989308690452),(237,220455974060076),(245,968378385771700374),(253,8707894651363545030829),(265,30239925592079),(267,1139534412930949280),(271,105015844151468),(273,8412363878087015538769),(275,1121500773102297238),(277,20828717869472982687118714755260691850276870693004),(285,307042983687456028572718080046),(296,12483698833),(308,26391030702085),(316,571983915489803958286568579094),(324,4807495643222028572967662907719859),(325,594278926303732231058777817224),(335,9445872497403442266260),(342,572019281593335895),(343,1108009767241474203),(346,855785096552431766),(350,1107989974220185750),(367,139100570427549),(374,1153058409375260853),(376,122601385639958),(385,37782953708079925550268453),(390,454892702174330888),(391,9335079424828760301736),(392,9445872508950931685533),(399,2751725590),(402,9335052421375286550675),(407,567488191557648428),(408,9187518997881305768086),(413,140200551833772),(415,139650796011693),(417,105015642857649),(420,609136323133165828765366542398),(421,9482734440012236267686),(426,56628540219439),(463,141295700902000),(466,224306412503116),(473,51132458647620),(478,563009333827764284),(483,1153060606586691772),(495,38387453479846891496267846),(497,42540468506038861279996617246051590196),(498,69826572378191),(514,572024229395554336),(523,33853465129440271045066768),(525,614085967448978279707653709865),(528,1013429776953229457),(532,131956429430928),(533,1071984270166769830),(538,1751949738842415122),(544,224851335888900),(549,8560320698775277699221),(567,999917878962077846),(570,32989040255005),(580,441403896880578610),(581,3542193739803633352731),(584,8892375605650314944687),(604,77379554476576516559077533),(612,1139534413065068692),(616,139104395829405),(627,4649011904371877331020),(628,56631425687559),(633,9408979023553701355727),(636,633902378470289163468672778446),(637,1144037465621504206),(639,68726255132717),(659,213861857525859),(664,53331616120840),(669,8560329651539981877303),(673,128106796458149),(691,108309479432262),(695,125358822563987),(697,1148557009912176828),(723,76170591758970140002320532),(739,508963388110798895),(765,4169450593401734242312),(769,5172640920948589485516962303246504),(770,1148553161084838065),(771,9408979020804653916343),(773,636374026570292702559656329352),(774,9445818464106941382829),(809,77380587629369676418220217),(824,1139547610426384532),(830,9076816018191838306482),(833,990910128676315293),(842,9445818437715709305001),(862,1153061708313116862),(863,38387527302855832113430532),(886,213856219611140),(887,47834259308599),(888,216055242866692),(889,218254266122244),(890,1153024871049322663),(891,213858904293420),(892,222652312633348),(893,3318039),(894,1751951388109856789),(895,9224480046622017282231),(896,454917444944371744),(897,74357129229057801099329671),(898,69826370846779),(899,6510116881),(900,9445881516150925017278),(901,30829748465705265861550086),(902,56631627014151),(903,1148550411030290613),(904,9445881522748665594029),(905,3186967),(906,3252503),(907,3173083187703512612868),(908,1153060608666992819),(909,9076653868811761893542),(910,1148557009375191221),(912,3318043),(917,3318049),(918,3350817),(920,3219749),(921,3252517),(923,3350821),(925,3252519),(927,3350823),(928,216057927548972),(929,213861052039244),(930,217707194990636),(931,216060075294796),(932,222105241501740),(933,224854020571180),(937,9445579743636588200111),(939,3350833),(940,220458121805900),(942,59380540940324),(943,4575067281746162974748),(948,3350847),(949,8523251547150365327510),(951,3252549),(952,3318085),(954,3187015),(956,3252551),(957,120960709066900),(959,222657145061452),(960,1787978535861379090),(961,217709342736460),(962,1801492083522560018),(963,3320801288466613714948),(964,218259904036963),(965,463926292795170823),(966,216060880781411),(967,222108194734179),(968,9445579743086698168495),(969,53332622827552),(971,5369266217),(972,191870819483724),(973,3318109),(975,62129185644621),(976,3318111),(977,1153060609002791128),(978,3285359),(979,1148557005549920416),(980,1148557005348479124),(981,486444288650321940),(983,69218973049173059629457468),(987,486444289657053225),(990,633901772789718529926966452265),(991,18135842856281024290144260),(992,13221101609),(994,18135842856281025699545094),(995,486444289120182313),(996,8560329705973257527462),(999,9445872497403912192160),(1041,62870636653085369849487502),(1050,633901773564576422045146325158),(1088,56631157776466),(1089,391851654179504150),(1090,69827377741886),(1091,17114325164),(1092,69825297276990),(1093,140754200363223),(1094,9408812373322977894598),(1095,56631157776406),(1096,314454301432251563378183651334),(1097,1071984270166614182),(1098,572025879736934462),(1099,1153061708313116883),(1100,8560329705973257527465),(1101,8560329651540653170743),(1102,51682885394454),(1103,86321663099012),(1104,563000534983155732),(1105,9445872506202152960148),(1106,34088551882774),(1107,1153061709319864540),(1108,201766424133708),(1109,69827377725500),(1110,1148557009912430812),(1111,141303955292256),(1112,626472924403049034315885912248),(1113,60480052568134),(1114,140204712886460),(1115,563017031214342189),(1116,192970331111500),(1117,1148557008301686972),(1118,140204712886453),(1119,141295700902008),(1120,572017632124526614),(1121,1153060609606779061),(1122,9445881522749269713084),(1123,6936804533563708219540),(1124,1112492474403037332),(1125,12483698857),(1126,30240126828564),(1127,9445872508951536042172),(1128,3320765255823988736044),(1129,1153058408905760952),(1130,4685909895568966672416),(1131,103366442524819),(1132,12147925126),(1133,120960776331412),(1134,9408695262688423854230),(1135,1153061709319733421),(1136,55528894136325),(1137,140754468380829),(1138,1080933736067555360),(1139,1139529467074683028),(1140,121510666289309),(1141,14832746653),(1142,9408965508355497320620),(1143,8781695141206178586793),(1144,7010591510958125162646),(1145,1148557009912398008),(1146,77380587498685011130130452),(1147,9335137972173671833760),(1148,69825498669118),(1149,77380587521269540660576461),(1150,140204444418232),(1151,572019281996005438),(1152,454896551270432809),(1153,1044934630963486856),(1154,7932928714643804045462),(1155,33854018585810625662386222),(1156,572025878662783005),(1157,32989040254996),(1158,121508719468666),(1159,1108009218291196054),(1160,68725651243059),(1161,1121531562716496053),(1162,105007051849766),(1163,572010484829143110),(1164,62128917299232),(1165,572019281593294880),(1166,83023128215684),(1167,1031445275443699845),(1168,34088551882790),(1169,9445881522749001547998),(1170,3320765255821304053764),(1171,2140029502323630850052),(1172,76171182117838041390874820),(1173,9445872497403442348204),(1174,454892702644117542),(1175,115461875466333),(1176,1130506872711053460),(1177,76171182117838041390874757),(1178,563012082606932016),(1179,62128917102660),(1180,32989040255012),(1181,563012082606768164),(1182,103912238432364),(1183,1121496924677243028),(1184,47833453879334),(1185,100617327853740),(1186,9445818434416838705309),(1187,1153025970023956541),(1188,62128917282848),(1189,10133700616),(1190,136904768676024),(1191,140204578291884),(1192,62128917102600),(1193,62128917102633),(1194,5369282601),(1195,109408991060009),(1196,56631157776439),(1197,118761349873757),(1198,30240126844950),(1199,572010484829044791),(1200,72542264363739312596639814),(1201,5132006769239481726712320626000022),(1202,9445818460804647608401),(1203,53329065590801),(1204,4698177577),(1205,38085258954455229361668140),(1206,10133700628),(1207,563017029805252677),(1208,77380587633869427754893516),(1209,846777897297813668),(1210,1121499673590669445),(1211,1040433780048076967),(1212,7010609525905987731601),(1213,1148519072331612183),(1214,9408947493957323702462),(1215,12685058222),(1216,828761849185280148),(1217,118761349423125),(1218,74357129233564152391721092),(1219,1121499673590669476),(1220,140200014946454),(1221,69825297104947),(1222,83019436843078),(1223,30238717313031),(1224,9445881522749001547966),(1225,1080963973643952151),(1226,29139205685253),(1227,2147647493),(1228,1044961022799282309),(1229,13355221033),(1230,2751725588),(1231,68723033915421),(1232,68723168157725),(1233,1108007568553853078),(1234,8117513256110117003314),(1235,55528894308390),(1236,9371909852130196578344),(1237,1126035161940942995),(1238,563012082338611229),(1239,572024230469419055),(1240,1148554809681158351),(1241,1153058409308528856),(1242,1153045211947278493),(1243,1153058410315186401),(1244,3221561382),(1245,44535388880904),(1246,77380587588826834210062484),(1247,1044961022799282285),(1248,118761685811348),(1249,9408668240540568223894),(1250,9445818464106941358256),(1251,91820294217736),(1252,1153058410315129016),(1253,60480052420678),(1254,495452589698629654),(1255,9445588750835708592273),(1256,633901773859715317825550090421),(1257,9445881487010712256657),(1258,1035926876180766772),(1259,7583875089),(1260,572024230469492830),(1261,136905708282040),(1262,1121523316177813670),(1263,14362534021),(1264,66497856833787026402869393),(1265,77077544414117043620905126),(1266,633897844481691030827545395344),(1267,136904298913976),(1268,74357239914028594649227462),(1269,123709488136340),(1270,1108004270018969750),(1271,118209782145156),(1272,1148555359034204343),(1273,12685000861),(1274,60480052568102),(1275,8412562077158187901096),(1276,9445746376822331130013),(1277,9076694401758298259591),(1278,55617266090229096805867612),(1279,1144046262788087982),(1280,38387490413869084560539692),(1281,56631157776422),(1282,8781695141208258961583),(1283,495452588557656105),(1284,572019281996062758),(1285,1148550408480137376),(1286,9445561728687853011101),(1287,67627347927110),(1288,9445872500154570506400),(1289,69827377872990),(1290,77380144799408473029337248),(1291,563017031214735420),(1292,3763527634444456624148),(1293,43985028784149),(1294,4726373431238916359465472586301590),(1295,574473998380395573308752715798),(1296,118760410349661),(1297,1121523316177961144),(1298,62126970511368),(1299,62126970707985),(1300,77380661330742390809755808),(1301,9445872497403643732116),(1302,1139543209225412768),(1303,56630687752199),(1304,139104999973052),(1305,9445579743636588069009),(1306,1153060608667295932),(1307,1148519072331612326),(1308,120960776290373),(1309,9445872513900143747260),(1310,1080981565830127687),(1311,9076843046387410083975),(1312,77380587534759446472622240),(1313,572025879736934494),(1314,9445881518900173889726),(1315,1022420481855627428),(1316,13221101576),(1317,1022418282630906004),(1318,77380661420849018577494191),(1319,69827377856604),(1320,8892371100950437871782),(1321,43985028849681),(1322,1153054008040399008),(1323,8523224525002509566087),(1324,105016045527221),(1325,9445818434416704594080),(1326,56630687973398),(1327,60480052453414),(1328,8449437547608159715461),(1329,9076874545743393079471),(1330,77380661434351020896854184),(1331,9076626847213997645974),(1332,572019281995628561),(1333,455617247499249268558897274962),(1334,572019282331623472),(1335,62129655119889),(1336,9408668240540769550486),(1337,66497856797758229383905413),(1338,56631627399206),(1339,56631627538470),(1340,1153060608666992763),(1341,626464157735029014700822872144),(1342,1787976885586771972),(1343,77380661434328480975610037),(1344,1148553161084879025),(1345,8855473062466562695209),(1346,6494006103054195196039),(1347,1121500773102297223),(1348,1139534415280095380),(1349,1148555909729329329),(1350,16980091054),(1351,1787980734951243780),(1352,633902378211985178800606863526),(1353,9076870068535266418886),(1354,77380587633865579531305157),(1355,69827377872958),(1356,130307430326419),(1357,633901773564567414845756317716),(1358,8855473082259450224692),(1359,77380144799411771899838671),(1360,9408924968811891458255),(1361,5192923331761425261497770068082898),(1362,1153060605110067360),(1363,1139534413132390545),(1364,120960373129285),(1365,4612194980714644938793),(1366,131400163344446),(1367,846777897163571333),(1368,563009333827960868),(1369,62128917086216),(1370,1080994217999302821),(1371,1080994217999442085),(1372,633901773785977887723682726069),(1373,140754200223928),(1374,31131979875570177766735876),(1375,9445881522749001416894),(1376,633901773084911518939671339176),(1377,218256749289476),(1378,846777896827879487),(1379,4685981958111746252841),(1380,1837530776884428881),(1381,42041703709569996394174902972007481489),(1382,508967237811044429),(1383,9261373529272213880982),(1384,17594132267013),(1385,495452590638030889),(1386,115461875015701),(1387,1148553161084747948),(1388,74357719596934553157623974),(1389,138003475005636),(1390,55530034888709),(1391,37480722248671019093557292),(1392,1841994788790935556),(1393,463926291520200745),(1394,12416622646),(1395,4161200147),(1396,12282405021),(1397,572010485097168925),(1398,633902378470248625024578281678),(1399,4501460462632102674469),(1400,12818825270),(1401,103366375415972),(1402,1148540514956067020),(1403,45633893752854),(1404,1153060608063275196),(1405,37480832969667857997201457),(1406,1918587496001439842308),(1407,16980353230),(1408,463901000940683272),(1409,463924642386993193),(1410,3221561380),(1411,990910679371653277),(1412,1139529467074879645),(1413,76471347316702669704634537),(1414,139103053660364),(1415,1153061709319618748),(1416,990910679371653253),(1417,222653050953734),(1418,572019281996062807),(1419,4169419068205819101221),(1420,508963389318750249),(1421,69822679752751),(1422,391843407506776071),(1423,1148557009710989502),(1424,130299712094288),(1425,10469777441),(1426,1787959291991605252),(1427,69827176046639),(1428,10805813264),(1429,968374535333232772),(1430,563012082741321796),(1431,572025879736918076),(1432,2250764014361342476316),(1433,37782916774036839080493084),(1434,69825296998447),(1435,5111781310923520660451726948958368),(1436,56631426277455),(1437,567488191758975020),(1438,120960776290325),(1439,34088820334614),(1440,1153024870511534113),(1441,68916889231285583149793437),(1442,563003834994483255),(1443,68725651243067),(1444,68725651234845),(1445,9408965508355497582782),(1446,140204713017532),(1447,1747451636101980164),(1448,9999482888),(1449,999917878961684551),(1450,572019281593294877),(1451,37480832969667857997201452),(1452,167681563672652),(1453,1026939476390346884),(1454,167679415926828),(1455,4132331908230449299472),(1456,486444287844851717),(1457,314470621930798349222781698064),(1458,9445881510650212442287),(1459,103366375415956),(1460,9445872508951535780027),(1461,75264044833085625088704680),(1462,30830781591473526803578884),(1463,139100503318676),(1464,9445872513900143411373),(1465,77380587633869974691815598),(1466,74357129233564152391712914),(1467,30239858483222),(1468,995365343147515936),(1469,247725470584791078),(1470,77380661380308928101482672),(1471,2662705),(1472,68726255394893),(1473,68725987065885),(1474,59380540940356),(1475,9408961006405741690977),(1476,1824027674583752780),(1477,14610393316863263375389),(1478,139100503318692),(1479,9445881487010712445104),(1480,1783495277937418316),(1481,53331481886728),(1482,307037240588845604124800106500),(1483,96114288681857373186736174),(1484,136903963369620),(1485,1148557009912430780),(1486,122602056712224),(1487,16174760113),(1488,6510329873),(1489,1130504673687797908),(1490,9076798001593969074199),(1491,12147925020),(1492,828761848245624980),(1493,9445818436615929069713),(1494,68726725247067),(1495,609136625549358428175966994566),(1496,633902378359595187678180262094),(1497,42540448223629559860024322122297565237),(1498,8523395679932774531204),(1499,66498484090639526938181777),(1500,1153061709319905485),(1501,77078356174455570743861416),(1502,584376917884796147473245946020),(1503,1144046262788169902),(1504,5838733319),(1505,68726255534157),(1506,130307430326404),(1507,56631359037508),(1508,109406776229896),(1509,463924644199129120),(1510,2990405),(1511,8560081976655523119113),(1512,463901001544548359),(1513,255033179546539802133392408580),(1514,56631426162767),(1515,14462814868921438027822),(1516,851249056298344516),(1517,1148538315999994054),(1518,131407076188294),(1519,131407277514886),(1520,123709890871500),(1521,15101305038),(1522,1013428677508710596),(1523,119859250946199),(1524,77380587539282837779161236),(1525,828762947890700311),(1526,572019282331623504),(1527,1148554809278398648),(1528,563012083211083824),(1529,9445881522748464226476),(1530,9335178533710866424028),(1531,5192923331458787924176897320837268),(1532,9445872513900143747292),(1533,5192923331761425261500518847054021),(1534,121504558719036),(1535,140203907670193),(1536,1153061709319905511),(1537,1139547611432943800),(1538,74357424381469331744276614),(1539,62129319985231),(1540,1153061704487477408),(1541,75264155684703895750516887),(1542,1049447026616762533),(1543,68915560935102388437680260),(1544,55617339782629798798172247),(1545,8892375604550803300525),(1546,9445854489602203369526),(1547,572025879736918108),(1548,1148554810352263352),(1549,1153058409979633848),(1550,9187550532977523703905),(1551,1085497268072390820),(1552,9445854497302611009720),(1553,1121526065091354820),(1554,9187519006128649724039),(1555,9335174032860353700024),(1556,9408979023553701019829),(1557,454893802491289620),(1558,1139515721367593129),(1559,17114833053),(1560,1121527164602982497),(1561,51682885648439),(1562,1153058409308528824),(1563,139104932782264),(1564,224855966539780),(1565,3468393257657849970692),(1566,77380661434329030999867565),(1567,9445579744736166781073),(1568,56630687957000),(1569,454892702778335261),(1570,1148555360644874430),(1571,123709823836308),(1572,7583858705),(1573,140204444491960),(1574,8449437547608159789189),(1575,972895730301067399),(1576,563003285842878496),(1577,9224480049372071608498),(1578,136904097587350),(1579,53332488618013),(1580,29139205857302),(1581,53329870954518),(1582,8117513249521168261254),(1583,1139547610493452469),(1584,9445881521099398504670),(1585,441397847553171511),(1586,9445881514501254799550),(1587,9445881516150522241214),(1588,8523368657784919343254),(1589,1067452079008948356),(1590,140754468831389),(1591,140754468946077),(1592,1139548160517439645),(1593,140204712960191),(1594,105007051849750),(1595,77379554490087314904318097),(1596,9076770979996205965462),(1597,1139547610023608468),(1598,1121499673456427156),(1599,118761350340756),(1600,9445746397715736297629),(1601,1153058409979633880),(1602,1108007568621101254),(1603,9076798002144061571207),(1604,122608030015634),(1605,9076816020390525755538),(1606,136904097587335),(1607,9335137996365948010660),(1608,9076770979996205637767),(1609,1139543212782297220),(1610,14026326084),(1611,544759511306622050728527675537),(1612,1130525566757953671),(1613,1013428677508309140),(1614,9445746397715199426717),(1615,120960775782547),(1616,138554573168781),(1617,1139548159779504309),(1618,77380661434357062438674485),(1619,1153060608667254995),(1620,1153060607324987597),(1621,1135039063399170237),(1622,9076798003793396162695),(1623,1121523315305283753),(1624,121502545084448),(1625,62871706577752443885592712),(1626,1153058410315186357),(1627,77380144848956864486310063),(1628,609136020754362200886062203014),(1629,9076622340864584368191),(1630,9076798003793396162710),(1631,70126147096801536703266948),(1632,47831507533831),(1633,9335137994716412084412),(1634,1148557009375502556),(1635,13503584177088541343783),(1636,9335092918581319172124),(1637,1139534415280095428),(1638,140204713017569),(1639,8523224525002509721750),(1640,1144037465621381325),(1641,9482635382813418438847),(1642,423386197419933718),(1643,1144046262788145329),(1644,88859848212345678522023959),(1645,8523251547150365376678),(1646,9408911461862038323398),(1647,2535603286540910613948541442342918),(1648,9224412492627606724791),(1649,9408924972660920205478),(1650,38386715538020300621275180),(1651,71335183677961894102401192),(1652,76473450461726243993059496),(1653,136905774383158),(1654,1139511323186798761),(1655,118478530806414892184436742),(1656,1040457421293019305),(1657,563017031214538822),(1658,140754200354985),(1659,508963389252026455),(1660,4132331908230315040784),(1661,99516138307731),(1662,423386197889835030),(1663,51682885484599),(1664,9445872513898734149806),(1665,563017029805056045),(1666,5132063702389705980943034067886101),(1667,563000534513369133),(1668,131957436235919),(1669,77380513828847945061359776),(1670,391858251249393671),(1671,9408668240540769599623),(1672,1040432681274720431),(1673,130298906689572),(1674,950360688592978068),(1675,67623992074276),(1676,1148557009375518910),(1677,59928753053766),(1678,3320801288470640820242),(1679,9408961009155191931064),(1680,9261373532570748764310),(1681,140204444410040),(1682,4686036006804967399511),(1683,572025879535558743),(1684,140204444549301),(1685,15944260919304),(1686,1819487788119474205),(1687,51682885427238),(1688,1148554810352263394),(1689,9076653871010986516646),(1690,1121523865061089449),(1691,131957302001805),(1692,138003474841748),(1693,1148557009711145149),(1694,9445746396616225054880),(1695,572010485164728352),(1696,37480131907819716311875612),(1697,4685909891720273322016),(1698,140204713033911),(1699,9335137996365679403184),(1700,139103322169492),(1701,125357547167876),(1702,309518861699869851828346978320),(1703,9445872508950931800238),(1704,594282856124500891624589729940),(1706,76775275867527267179995177),(1707,980486596373007170792585642030),(1708,454892702778163205),(1709,56627600588807),(1710,1153058409375260841),(1711,544759510679549845812714504325),(1712,454892702778335252),(1713,77380587534779238755827844),(1714,463926292795285545),(1715,5839044627),(1716,6912925715),(1717,33539064520742),(1718,60480052543575),(1719,60480052568151),(1720,8117233976859939176518),(1721,47832446959624),(1722,9445872508950931742893),(1723,56630687957060),(1724,139652338819167),(1725,4612194980717128024093),(1726,9298194909239939096598),(1727,563012082606833700),(1728,1148557009912447198),(1729,53332421533776),(1730,62127776063527),(1731,139103322169540),(1732,999917878961823879),(1733,999917878961578119),(1734,279804977871408416812245041188),(1735,69826371084375),(1736,38386900045993434027507756),(1737,123709689569425),(1738,53332622811168),(1739,1008928926910300366),(1740,1121522215793647785),(1742,1080990362929848399),(1743,30829305680793252013326340),(1744,56631425810439),(1745,71939646596753318401589398),(1746,544759510679549845812714553484),(1747,247606143699950350403966746630),(1748,77380439978821254500040758),(1749,17531416839961858464342022),(1750,62129789739056),(1751,495452587550883862),(1752,572013781216305199),(1753,999917878961954963),(1754,8560118009301034123397),(1755,10469253137),(1756,42040263460389620399657505657727369220),(1757,3542193746400837730332),(1758,1153051809486839968),(1759,572024230469533775),(1760,1031427681043259561),(1761,1783478785128718412),(1762,563000534983155748),(1763,1121522765952377038),(1764,9076870067985173766183),(1765,47832917008437),(1766,454892702644117512),(1767,586853704731351957705168593062),(1768,81917307691044),(1769,1148550411634647206),(1770,47832447131668),(1771,463904850171043881),(1772,4686036006804967432240),(1773,463901001410486280),(1774,1085491217603944605),(1775,37783101318059662709833774),(1776,463901001746030614),(1777,463918594066391081),(1778,60480052453427),(1779,5071211535724672334564730135298228),(1780,463922444504588329),(1782,4685972946511357853718),(1783,9445746396616225063057),(1784,9445881521099197178046),(1785,5132063720527430549244114079842332),(1786,9335092956517289148456),(1787,4827785482278566801817606686490711),(1788,549493036447842323),(1789,1062975421308764293),(1790,8302007725048758247519),(1791,391851654649405462),(1792,47833453936695),(1793,139103322169477),(1794,55531914371117),(1795,1148554810687815905),(1796,572013783833829438),(1797,31131795439656287464644612),(1798,30225285519868054475153412),(1799,1112492474403037348),(1800,126457663250599),(1801,34156250045217882449068076),(1802,486445391383273513),(1803,4612194981816908029993),(1804,69827377856572),(1805,508963389251969065),(1806,255045269358156281734655688708),(1807,2576175538225075449395465706487852),(1808,139105066926284),(1809,53328260268040),(1810,60480052510807),(1811,56631157776435),(1812,55531914207237),(1813,62129655357488),(1814,5369282577),(1815,105009199374389),(1816,255033179546553315131432206357),(1817,2140070035821533782020),(1818,810742502202318997),(1819,563003286044237904),(1820,30238717411347),(1821,27203708975707365268570116),(1822,68723436593188),(1823,14647174208971610841094),(1824,572024229798355023),(1825,2545884884747247853574),(1826,3689691126247949647876),(1827,309515537338333352333466976260),(1828,314465485176787228646323568644),(1829,69825901322327),(1830,25993897608793307228454916),(1831,53331481591816),(1832,283753167957860360),(1833,143617668984422448746939432964),(1834,68726725271643),(1835,9150593987837110665364),(1836,68726724976693),(1837,309517654139239919536151314476),(1838,27203708975711765798461486),(1839,62129789599789),(1840,55531847393350),(1841,47832446869511),(1842,30829748429675369062522886),(1843,563017031214809165),(1844,563012083210911821),(1845,62125561405457),(1846,17114832924),(1847,77380144857966263972266129),(1848,995365344221339735),(1849,67627347927078),(1850,572019281996005414),(1851,702640713217327184),(1852,508950742586228783),(1853,56631426015279),(1854,508950742452011053),(1855,62128917299292),(1856,47831507435527),(1857,62128782958640),(1858,15089900570890291265540),(1859,572025878461669447),(1860,307037845162435875881644769284),(1861,1040435979809628310),(1862,88859811120683203371794438),(1863,76472970819353781642633384),(1864,344402312907281286623813553490683056324628),(1865,68726724984891),(1866,123616428434603792144596998),(1867,10805813344),(1868,47834259185671),(1869,441397847553171506),(1870,74357498236005667501957255),(1871,12819292332),(1872,9076626847213796294806),(1873,252556090025577527100190015492),(1874,62129655373895),(1875,1837538475210555468),(1876,490917101146767368),(1877,436896996302069777),(1878,69825297096763),(1879,1148550411634647238),(1880,3763586205431351590988),(1881,9408695262138332397718),(1882,1139514621787815964),(1883,1783487578738401321),(1884,27204041017110589860069415),(1885,1144053406257627164),(1886,123314603001751481291939888),(1887,37480722248671019093499948),(1888,140204712902839),(1889,141304223744096),(1890,238715522013962260),(1891,1842001388075270148),(1892,9445881521099398504638),(1893,1153061709118423223),(1894,2662693),(1895,9335052399378812026932),(1896,77380587593330983257538729),(1897,1085497268072390852),(1898,626467786025566774630070681732),(1899,906210194089666827543739220009),(1900,1085491217536819360),(1901,855787295642746929),(1902,69827377356839),(1903,237713202851774116047855476780),(1904,633901773527669423096294776980),(1905,5132068672287477190466749028606100),(1906,141304357847136),(1907,1085491217402503325),(1908,140200551882933),(1909,10805313564),(1910,1148541612387016861),(1911,43985162919943),(1912,38387564173822130823438357),(1913,123160269340877),(1914,1153061707239112815),(1916,77380661380311125580972207),(1917,616566079210716088431220105252),(1918,139104932864184),(1919,10847144917140509089798),(1920,8523251547150365376681),(1921,8264956577926615924790),(1922,4888516330822665503396764843049092),(1923,572024230469156911),(1924,51132458631176),(1925,9076870067983295496291),(1926,51683154124822),(1927,77682892871240829436764310),(1928,572019282331172911),(1929,69825095983126),(1930,574473093752453557095543177385),(1931,88255274419400942389723140),(1932,628947897750361596845895303334),(1933,77380661434362018496241847),(1934,9076626847213997441172),(1935,4021664959535279095836),(1936,33551713168274343802077212),(1937,1139534415548317853),(1938,74357830281905344559308966),(1939,47832447057940),(1940,77380144848943670346776751),(1941,9335178533710396661980),(1942,9445872502353861918877),(1943,7010609525906457469073),(1944,623994323909329235073576566948),(1945,29319956398883712532529156),(1946,572024230469533743),(1947,1139514621653581852),(1948,572024227046481959),(1949,279805279438555332391464910852),(1950,1476558855),(1951,5838635015),(1952,1044962114592628775),(1953,9408915964910768808070),(1954,571987392802971689),(1955,636378257774015576790543966358),(1956,9408979023550210687004),(1957,9187586560124268249257),(1958,38083487882363923601915926),(1959,311987186287242951571613777942),(1960,77380144799410672119685280),(1961,9445854489054595711145),(1962,1153058410315161769),(1963,42540427933789897493993193161370279977),(1964,1153024871048405025),(1965,255033179546521786635035754500),(1966,9482766000939929952343),(1967,139103322218702),(1968,77380587498733948458311840),(1969,4575067281746162917404),(1970,4575076290594685100060),(1971,53331011706888),(1972,60480052453383),(1973,100061396860948),(1974,77380661434362020241383646),(1975,140204712886429),(1976,1148557009375527143),(1977,9445881522749001294014),(1978,66498668197759851270840341),(1979,8818399452329718177942),(1980,18135842856279375626797062),(1981,1080995317645164711),(1982,120960776175637),(1983,9408979020804653899959),(1985,74357498236005667501695111),(1986,9445588753034933297321),(1987,8560127020898335375496),(1988,633902378470208092078310342844),(1989,1139537711600148649),(1990,83022792695940),(1991,12214525975),(1992,34155881069802362478182404),(1993,9445872508951535780017),(1994,2147647505),(1995,1085498917339742412),(1996,62127776047141),(1997,508967235126427693),(1998,53329065648150),(1999,139104932913321),(2000,1040432681274671254),(2001,77380587633869427754893521),(2002,508960088904769543),(2003,270245118056177705),(2004,238718270792957957),(2005,1139547611097522392),(2006,125358352932996),(2007,1040433780786299047),(2008,1139541013222342862),(2009,29139474219027),(2010,51682885648391),(2011,1139547611433074913),(2012,76472970819351584364396676),(2013,1139547611432943799),(2014,1153061709319626935),(2015,140204712976604),(2016,454896551404675113),(2017,139104932864183),(2018,139102919524548),(2019,8560320698775479451781),(2020,77380587498733948458238097),(2021,2751643668),(2022,38386973864500975115010057),(2023,727939572700690847966047551493),(2024,77380587593326033441652893),(2025,8117414157133615865989),(2026,125908712800453),(2027,633901773564576422044139577501),(2028,7342659926432953974919),(2029,391843407708028957),(2031,9408978941629748928565),(2032,77380661434286143938682933),(2033,846776247694762153),(2034,702614874022666281),(2035,950363987329343654),(2036,54432134520902),(2037,26296350424623101465829399),(2038,436896996301971476),(2039,633901773564607948892409405613),(2040,90716957892709),(2041,609123930094064865856539369559),(2042,53329871052829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743073,get4 s2743073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fe476886751fa9 0x197c4e880389aa7 0x1a626cdc317059e 0x8ac0a64deb956a) (w 0x1a645b985b30c12 0x31f414d86310052 0x32d45cf844906b6 0x290401c830f1582)) (q (w 0xc5c1678d9b11c6 0x309c31388b08073 0xb3c6cd80390b06 0xa6c3188dea8073) (w 0x2b04265844918fa 0x8ae6cd8317059e 0x206442b8e1510b1 0x13243fd430f9056))) (q (q (w 0x3de2304c0c10196 0x1a6610480cb1d02 0x29063de862f1ead 0x11543dbc3650f6d) (w 0x1a7c5b9c62f0b2a 0x30452082f30d36 0x3cfc3df4a4191ea 0x187c6898bf4984f)) (q (w 0x13043de89010c5e 0x2dcc34d4d1382b2 0x30468982f3146a 0x1fc25b9c4c111ea) (w 0xbcc18e8a8d0d32 0x37ae20f83ac9a27 0xd3c2908d3d0f46 0x25944aa47a38982)))) (q (q (q (w 0x163c41789d51ade 0x201a4b2c82d1026 0x2a6a768c7fd16e6 0x184254dc4550182) (w 0x38d422a4ef787ea 0x17845464e358a9a 0xc2c5cf84190c22 0x2a345cf8f289e7f)) (q (w 0x3fbc4914f298616 0x3d5e2ee864717e6 0x37a27bcc4ed18c1 0x20ec2ee86bd09aa) (w 0x12ec5328859075a 0x206445e871d1802 0x2abc0bb471d9772 0xc5c1358b8d0582))) (q (q (w 0xa7c606845494cb 0x49a6f4c8c30c5e 0x230c31783171552 0x3046ea8800824f) (w 0x35d453287fd024e 0x2a346a74aa98982 0x372c5a081069a9f 0x32dc5464b4181da)) (q (w 0xce46324cb784ae 0x15fc0cd842a9f03 0x9d41c686390c9e 0x14dc00580090a46) (w 0x30422a836506e2 0x1a6c2ca82f30506 0xea433a843917ea 0x1842215c1e10982))))) (q (q (q (q (w 0x10ac1d685b1083e 0xa246e7442b84ae 0x10e45fa86390c02 0x36e2144c4c10cea) (w 0x372c062832917a6 0xa04060815f02ba 0x16c451a82f30506 0x14ac3278289075a)) (q (w 0x97c21585db0452 0x8240f0825708b2 0xa7435084c11a9e 0xa2609d812882bf) (w 0x57e3ff815f100d 0xa1c0ae88e1184d 0x277c7c68f048857 0x2a9c74f819711e2))) (q (q (w 0x18060ee8257058e 0x353c300815f1001 0xaa20afc4590982 0x14dc30f85251b3e) (w 0x30c731845506ca 0x41c08580c10192 0xbc7dc464f81da 0x32c3f34c278982)) (q (w 0x344a6dcc90b1bc6 0x1fca6e7c7fd1c2a 0x5644034f8d9992 0x3e3406582870ffa) (w 0x33342ca86a11b9e 0x130461788bb05e6 0x373e26088bd0ffe 0x242c6dc80cb1f19)))) (q (q (q (w 0x22ec17986a11002 0x36e67608c2f0982 0x27547c6c1871281 0x204c7678fbf105e) (w 0x3ec427686a11b72 0x36e626088bd199a 0x61c7dcc3791281 0x1fd40a48ee09fbb)) (q (w 0x219447a80c10196 0x37cc2648d549dc3 0x23d406080cb0ff6 0x20da6aac4c104ee) (w 0xbcc54687fb0d32 0x130434d8c6f1946 0x37ce2f48f808d33 0x3e0626088bb151a))) (q (q (w 0x42409c80e312c5 0xe242ba4963821a 0x4227f7c5e7034a 0x20dc10480cb1fd6) (w 0xc7418b8a8d0ff6 0x3d640854feb85e6 0xa740768dcb05aa 0x3a7c30489629eb3)) (q (w 0x18c441b8f59108e 0x1b47f58a350b72 0x182641284c10d32 0x20c234cc58b1e29) (w 0x297223ac7f508ea 0x115466487f3085a 0x3b448580c10196 0x301c217892492c7)))))) (q (q (q (q (q (w 0x14dc00e8a5d1ad2 0x20bc292875d145e 0x11d44b1882d1f7e 0x165461786a101da) (w 0xebc45e88bb05e6 0x19cc26089710792 0x10ac4034475999a 0x237c34c442b8196)) (q (w 0xc2c4658a8d117a 0x14de2608fbf1176 0x82429b842b0fd5 0x22ec1798c2f151a) (w 0x14dc41384750982 0x10ae26088bd08ea 0x232c0be8bcf0731 0xd9429f854506f2))) (q (q (w 0x115466487f30552 0x97c14180c10196 0x17044e6447581da 0x221c41789d50d7a) (w 0x1a8407684751f7e 0x11d645e8c2f11be 0x1af414185c11bc9 0x3efc44380cb107e)) (q (w 0x1a8423a8ecf0fd6 0x3b0445e8c2f11be 0x10ac7d8843909da 0x333445d82f30616) (w 0x32c3fd44758982 0x14de179831d0506 0x230c0b686310525 0x1fea2a2c317059a)))) (q (q (q (w 0x2d047b080cb0292 0x10b41788abe8d33 0xc9c06084550c52 0xbc60768dcb1216) (w 0x38044e683271de9 0x2c407048bb81da 0x3f8c2dd8a3492c7 0x13044b88631062e)) (q (w 0x2afe1608e8e945f 0x42a5a0c0cb11e9 0xb2432f4bcf81da 0x133c3f74cc98c82) (w 0x3b3e3178c269bcb 0x1e8c51a869b0b62 0xd3c29047a38982 0x3d6634d8fa31e2b))) (q (q (w 0x113c6548f15078d 0x1e8c7ac862f184e 0x18bc66547a38982 0x28d434d8bc51e2b) (w 0x3d66260828d01be 0x3d8623f87a31df9 0x31ea7d1c6251f6d 0x2fde23f84c117ee)) (q (w 0x2a5633a8a951f89 0x28d434d853f1e29 0x329c6654c7b8982 0x329e2608fd51f62) (w 0x130434d8c7b1f45 0xb1c5c74c7b88fe 0xd9c7028b56971f 0x56457189010eba))))) (q (q (q (q (w 0x3040844b578a4a 0x95c69d8b8e9997 0x35d44954b8f8c8e 0x3e8e26a84649e2b) (w 0x1d2245dc0ed1176 0x329440c4fb78652 0x300465288589f8b 0x85459c8d569803)) (q (w 0x1bcc6b78a771102 0x188405482610036 0x2d341798901050e 0x1e2c57185390b2a) (w 0x2a6350852502b2 0x30040548ca510ad 0x1c7441540a99f8a 0x17c432880a907c6))) (q (q (w 0x17345ab40a98d42 0x22046b78621085e 0x1ff440886810e3b 0x20ae2f884591af2) (w 0x2022600c1b51039 0x20ae4158277036a 0x13841d28ec716ad 0x1e2c38e83b906d2)) (q (w 0xf4c42c830f15c6 0x290457f8861036a 0x17c4340882b1032 0x218a054c2770152) (w 0x2a4403430f836a 0x1ffc4718fe48153 0x1c7609e87f287a7 0xf4e05483d30ff9)))) (q (q (q (w 0x2dbc036813d16a1 0x1ffc47188010fca 0x201405483d30ffa 0xf4e255850c8153) (w 0x19441f144ab880e 0x133c59143e38be2 0x20ae0608f6a8f17 0xbc2520c3171581)) (q (w 0x329440842f186ca 0x2d441f1883696a3 0x204413b83e296a3 0x107473b43e396a2) (w 0x3f546368f2907fa 0x19d431785ab1536 0xf8c26e8bf9119e 0x18444ea8c949537))) (q (q (w 0x33a471a8b9f06ca 0x233c2d583170636 0x2fe433b862f0c5a 0x199435285c11536) (w 0x27561f184dd17f2 0x184254dcf2915fd 0x199435285c11f26 0x13742d58a9b1476)) (q (w 0x2754250850707fa 0x201405483e309ba 0xbcc3e38d128153 0xf8e3fe87ff0b2a) (w 0x21ac41287bd106d 0x207c4ec8c008f8f 0x2a6e0da8a9c93ab 0x2a6c17987bd1a25))))))) (q (q (q (q (q (q (w 0x1f1c26e86a513aa 0x229c34b862f0cca 0x2a418b82f307c6 0x944047802087c7) (w 0x221c2f486bc8043 0x36322f4c31b151a 0x2a3430f82610412 0x20dc43c81591202)) (q (w 0xbcc1d685e910d6 0x135426e84db09ae 0xa1c07e889c8f7b 0x2a323e3c1591202) (w 0x8618d830b0042 0xff441884150fa2 0x21940108222882b 0xff41d684150f8e))) (q (q (w 0x1ef428485070272 0x132c3fe831705e6 0xf8c25084cf0976 0x3dd447a40218152) (w 0xb047f688468447 0x49c56087fb0182 0x18bc111883711c6 0x1a7c34d886b0b2a)) (q (w 0x2c8c28443e3916a 0x202a20ac4cf0942 0x2c8c250850d081e 0xf8e3fe83e3099e) (w 0x137443289d9061d 0x2a6a187c69b0cca 0x1a7c2ca830f0446 0x199426e86a50c5e)))) (q (q (q (w 0x3fb440042238d36 0x395c06082c10fca 0x18bc11188e31582 0x1ff432884590d36) (w 0x88e054802107c6 0x1fd2187cdbd0b75 0x6d438e85c3027a 0x137420a82228f7b)) (q (w 0x86054802107c6 0x1af2111c0a91015 0xf8e2fb85c118e6 0x33c06384411591) (w 0x200412f890b163a 0x3b2c26b82f307c6 0x36ba063c4d50ce6 0x1af42e08a0708ba))) (q (q (w 0x31c3ff40cf830e 0x35e44538595062e 0x190c3f940c788b2 0x3cda1f1c31d1e92) (w 0x378c75a4415862e 0x10543398ecb07c6 0x246426a80c71d76 0x31e01087fd0446)) (q (w 0x142426a85e90759 0x132c22c85091af2 0x31e06384a10976 0x1ffa111c31d1645) (w 0x88c06343e3862e 0x19cc3c5869a818f 0x31cc06788088447 0x135422c88011f12))))) (q (q (q (q (w 0x128428484d51d96 0x31c3fe86730d36 0x31c11140218042 0x103c52440218042) (w 0x860108810818f 0x23fc4ec82e10659 0x88e48c880a819f 0x230430d80fd0505)) (q (w 0xbcc26e87bd0d4a 0xc5c3ff8317063a 0xb86054802111ca 0x10564ec861914d5) (w 0x17a64ec86191101 0x26723c5c91b103d 0x18bc3288481167a 0x116428484a10d36))) (q (q (w 0x264c08547c789ba 0x1b44ce80c116de 0xb843e3878a8fa3 0x151a3c5c0a90042) (w 0x2b6c34d47c78b2a 0x5047e487da91cb 0x19944ec86a9064e 0x33a48dc1390d36)) (q (w 0x61c067cac90ed2 0x39d447f8d8f0422 0x133c283871d0f7a 0x13740da891b0942) (w 0x3c7f783ac8f7b 0x2c8a48dc0d701be 0x202c3fe87bd11c6 0x1e2c17080210152)))) (q (q (q (w 0x189433a891a8043 0x14a434d8be91256 0x86010880485c3 0x31c23c5c0c11ba9) (w 0x4dc6a880291262 0xd5e16f80dd06ae 0x1ef67e68ad11875 0x12ca1e9c40d07a5)) (q (w 0x350c3de47998f32 0x4f45758d950a16 0x1b7c01047bd89ba 0x35e2498c4fd1237) (w 0x3b8a4c9c4590d92 0x1ef41cf49d5899e 0x29ae0318c388f7b 0x1ef43648b551021))) (q (q (w 0x16c5ca4a9b8d02 0x16e61c81070216 0x16c568c06315a1 0x18e031899480b7) (w 0x41c08580c315c1 0xf4c1d28ad11872 0x135c340839f027a 0x22ca56dc4dd09b6)) (q (w 0x2cf62e28ae186fe 0x2042565c0dd1595 0x13f40108b518d92 0x25c57d853c96af) (w 0x25e61d836902b6 0x2b820adc4cf1595 0x56c0da886d1b3a 0x235409c81410fba)))))) (q (q (q (q (q (w 0x2b8c1dc875c9597 0x6d4418886d02b2 0x4e40a087dd02b6 0x1ff454d87f51b2a) (w 0x56e49884fd0042 0x1564311823b1259 0x21b40ac85250eba 0x210457481b51062)) (q (w 0x245c230821901da 0x10bc33688f91b1e 0x1fd4565815b012e 0x843fe8a9b0d02) (w 0x25e4988b5709fa 0x56e18e84cf06ad 0x25c34087990559 0x13f40108a9b16ae))) (q (q (w 0x19bc37b87948477 0x1a942598237047a 0x100c2e485070bfa 0x1ff454d86810476) (w 0x25c5ab84fd0042 0xc747788e908477 0x6d454e87f3099e 0xd5e33689d91b1e)) (q (w 0x56c3f98e8b0fd5 0xc9c07180ed06ae 0x19b447c846113b2 0x2a6c5ab8097085e) (w 0x13f401087fd1262 0x141c1db879686af 0x25c1ab823b081a 0x60c06740978ffa)))) (q (q (q (w 0x378c73a8d8f14f6 0x6d441688630b86 0x133c18e815b10d6 0x25c43287f10d92) (w 0x843fe89311536 0x13f4010899309fa 0x1a9410c85d0812f 0x56e30c8889019f)) (q (w 0x1294201805b0749 0x1a04284850b0f7a 0x1f440da405b95b6 0x10bc207888110da) (w 0x14245a888d51a82 0x1ff4498805b0a16 0x264c34084fd0042 0x365202dc4fd0042))) (q (q (w 0x13f4010805b1326 0x153c294859080b7 0xd942ca814f0a9a 0x1ac52985ff037e) (w 0x1bcc393406b847e 0x10b451c83988477 0x30ca1abc88106f2 0x2c244208403885a)) (q (w 0xd5c43681b515d2 0x13743fa806d099e 0x1a0440f839f0f7a 0x1b7c22c86510902) (w 0x20521abc4fd0042 0x6d45748b090806 0x4f467b87e7103a 0x6d2201c4591352))))) (q (q (q (q (w 0x33dc20d887301ba 0x128427e84590ff6 0x113a259c40f0a0e 0x1284207842d0f82) (w 0x247c06e8cbe8f7b 0x1faa3e8c7f30b22 0x1f440da80dd057a 0x1e6431488f9064e)) (q (w 0x3b41b283b7089e 0x118407187970836 0x12cc1f285e90f7a 0x1b7c34085070942) (w 0x843648403081e 0x13f422c86510902 0x1174665841a8967 0x1fec0368953099e))) (q (q (w 0x100c09e84b309ba 0x25c01086c906ae 0x1164328848100b6 0x3364232402189fa) (w 0x16e44083790c3a 0x25e1d28c390215 0x2b221abc13906c1 0x100e2858509094a)) (q (w 0x1e0a20dc4070749 0x1864217873b1c82 0x3e42252c88100b6 0x8545eb44b386ea) (w 0x1ef66b78a770e8e 0xe6c1ca801706d5 0x20b676088008fa3 0x135441648899af2)))) (q (q (q (w 0x247e316857491ab 0x22ea498c13d1cd9 0x314220499386f2 0xe4c2324a39819a) (w 0x1bcc2558dc30a16 0x1fa2529c0130186 0x398c52987a9185e 0x3b4083810b0182)) (q (w 0x1d1c00d8b928f53 0x64c03287391ae6 0xfc1bc83751b3e 0x3f7c49887a88fd3) (w 0x10bc3f447a98042 0x3bc23284610422 0x840d78cff19aa 0x1ea422c8d7901da))) (q (q (w 0x187422d855a81df 0x1ea616182de8ab7 0x1fa648c86c91fc1 0x1b245c789191061) (w 0x3bc01087e9104e 0x6bc25288108fd3 0x12966ca80ef0042 0x1fa60da88090fd2)) (q (w 0xdc529843115f9 0x41c23084650026 0x3bc41640138216 0x1fa422c8d7909aa) (w 0x9dc7c780128fd3 0x2c2c538482d8fd2 0x20b432382c314ce 0x1fa413b801301c6)))))))) (q (q (q (q (q (q (q (w 0x1b7c34a40138042 0x129234ac317185a 0x135444440138026 0x11640778013094b) (w 0x20b60b68b8c8027 0x222600a80170a79 0x21b2529c0ef1001 0x840098f8b0d2a)) (q (w 0x129452989190fd2 0x24c4009c0ef08b2 0x4e451687f4894b 0xc7447b880a8fd3) (w 0x8409c82c70fd2 0x1fa65298013027a 0x23de18e84150ff5 0x25e63f18af112f1))) (q (q (w 0x1fa416388f7082a 0x4e40778021094a 0x294c0098141027a 0xc741638978882b) (w 0x4e426e89310ff6 0x129420a8808894b 0x4f40778021036a 0x3be52980130282)) (q (w 0x294c07787a90fc9 0x4e0108013027a 0x861e183bf0a8d 0x353c1258ed112c9) (w 0x194436f80a90982 0x184c2f08e2081df 0x351c3178c270a2a 0x10641d643c38496)))) (q (q (q (w 0xd7c1168613082b 0x92c33a8d470786 0x3c5426083171186 0x1b7c05484c101de) (w 0x1b74554883c8153 0x19442c780a881df 0x12967ee88088153 0xc6c79f8fd51c69)) (q (w 0x19d431686dd146a 0x2a42d58bf50c5e 0x28d418b891b0982 0x246c05485ab0dba) (w 0x14561bc89688153 0x20120fdc1fb1c69 0x2c5441247a98026 0x207c009881b1b9e))) (q (q (w 0x20c677088308fd3 0x20de41b8d5510d5 0x20c441b8b15100d 0x130400986511b9e) (w 0x1fcc264883e9063 0x355406080cb1a0a 0x20bc4318dcf11ea 0x2a400986511062)) (q (w 0x20c63fe87a90982 0x20de0098f811b71 0x6241d280111da9 0xf946b685610a46) (w 0x35a44aa83650762 0x170c6c783790a2a 0x194441b86091016 0x2a42c888311012))))) (q (q (q (q (w 0x1b843fe87a90ca2 0x6c441e40118f52 0x1fa47ee88471082 0x165445e8ac10582) (w 0x1ea42608317146a 0xa3c3e746098152 0x26741b281390a96 0x30418b8af90a2a)) (q (w 0x16443048be90ffa 0x4426083170ca2 0x20fa054c0a90f52 0x218c16081270f16) (w 0x130440e83171582 0x3a7c15e46098f52 0x3754084883f01c6 0x18245f485b90182))) (q (q (w 0x1894054881d00da 0x130418b8ca3146a 0x1ea437080110f52 0x2a60608d608023) (w 0x165417982f11709 0xbc62608ccd116a 0xc9c17885370d31 0xbc6260825f1b96)) (q (w 0xbc44088b8f1001 0xa2477542f184ae 0xfdc047851d0f9a 0x5f42f084190462) (w 0xaa41938d4f02be 0x194412f80ed1b96 0x9dc12b84c10026 0x353c3008800811f)))) (q (q (q (w 0x23c13b84c108b2 0x2e3c45d883c811f 0x23c178886b06f2 0x4e42ca864e811f) (w 0x85c3f28a350c5e 0x82477383171946 0x13040d78d4f0ffe 0x209a0afc011011e)) (q (w 0x1a5440042318c02 0x353c22c815f0462 0x1ea42608011011e 0x202a047c8070dbe) (w 0x1b842158811162a 0x201c00986510f52 0x2972047c08f0022 0x79c536415f95ee))) (q (q (w 0xbc60328adc8463 0x11921fbc01b0731 0x38721c0c0eb0702 0x354a215c3791ad2) (w 0x16142608cc3196e 0x3e0423a451d8b56 0xa8c2b044758ca2 0x1b7c28e4537939a)) (q (w 0x151637085448a3b 0x4c761851d08e9 0x2732009c7a91022 0x372c23ac88f0d46) (w 0xe6a304c37901da 0x1d1c378840900ca 0x1a9c10881910e72 0x363c6b685610c2e)))))) (q (q (q (q (q (w 0x202c2e183e51ed2 0xde46b480130c12 0x4e3d4851d035e 0x64607684751c01) (w 0x1ea426085450ffd 0x46008808f0026 0x12cc23240139012 0x11d60da8012811f)) (q (w 0x12ce34e8ab50531 0x4c7b8812710d5 0x1ea436e84750982 0x92c1e1835e824f) (w 0x1b7426083171946 0x4c093853b064e 0x1ea426086dd1e2a 0x1b746ba8de908ea))) (q (q (w 0x49e23a87a90982 0x49c077ca6501dd 0x1ea426086dd1aea 0x375440d412788ea) (w 0x3bc3d486dd1552 0x130423a86dd1aea 0x3be09380c10f52 0x18bc2dd83c708a9)) (q (w 0xa7c651869f03fe 0x49e26086e1062e 0xa7e07787a908ea 0xf0e0608dd51be9) (w 0x1a8c2b6817d19a9 0x8cc1d385f919ae 0xc9c09c835f061e 0xf0c076853b1e4e)))) (q (q (q (w 0x1a7c57c86250b2a 0xc5c45e8ca31016 0x1ea426080130dc2 0x11d406086510b26) (w 0x3a3a077c0ef053e 0x11d426080ef15ca 0x265c37c40ef8f52 0x78478a429f9626)) (q (w 0x36d40238072861f 0x95c7c388350296 0xc3c4bb82cd042e 0x4c2bf86dd1aea) (w 0x3bc23a87a90982 0x49c09c882a861f 0x1ea40098f8b042e 0x3be18780ef08ea))) (q (q (w 0x1a7c2db85b905c1 0x11d426086e1062e 0x4e00980ef0f52 0x17a2077c1731bf5) (w 0x22fc43788751eba 0x49e36d86df0d02 0xb864398e1510d5 0x26a440f85e91049)) (q (w 0xc3e22c8819103a 0x3b46178c5b0fcd 0xf0c5d9830e8787 0x4c09388191042) (w 0x3f7440943c3894a 0x20321e1c3c3105e 0x3dcc27c44758026 0x18ec350845915e2))))) (q (q (q (q (w 0x4c09384750112 0x180c32e40898786 0x20ec31d83370592 0x4c093808910ba) (w 0x13742f440898786 0x1476420884709f3 0x151632082c90cb9 0x11d45d9858d0a3a)) (q (w 0x2241e18013024e 0x163460a451d900a 0x216441f8bb30592 0x49c044851d10de) (w 0x2263ff83c30026 0x21d21e1cb7310cd 0x219c28ec87d162a 0x3bf4329865a8c07))) (q (q (w 0x3d84410460988fe 0xf0a30bc6dd0026 0x3d821e1c6dd0026 0x22430b83c30dba) (w 0x130430484748787 0x1b6436386028c13 0x4c1e1858d0c12 0x1b647b043c38112)) (q (w 0x4c1e1886f0c07 0x180c41943c38112 0x22600980890786 0xf0e044803908e9) (w 0x360452e85c10ab5 0x156e076846509aa 0xc3e1bc830f102a 0x3e3441d89531081)))) (q (q (q (w 0x163423a82ed061e 0x49c1bc80890786 0x1c745e7430f8026 0x38c35f43c391c6) (w 0x43406080c91e3a 0xb145dd887309ba 0x17c41e18ceb107e 0x238c3f988590e3a)) (q (w 0x2074009886f00da 0xbb45e7883e8787 0x1c7403683c30b1a 0x4c437808911c6) (w 0x49c187881d10b2 0x2afc42141278026 0x4c410886f1fba 0xc3e04481270982))) (q (q (w 0x224187847f1b35 0x14744374089824e 0x1b6436e86c710ce 0x22600981270112) (w 0x12ca093c06d179d 0x18bc31b8c710792 0xc8c32c8b0908ae 0xc3e26780dd05be)) (q (w 0xe636b80390369 0xe436d822b0369 0x6d201cc08908ea 0x11fc77e86711eb2) (w 0x11d401c80890db2 0x19bc19486a88073 0x8ae1f885ea8113 0x36a2191c4f1121d))))))) (q (q (q (q (q (q (w 0xf0e2c082cb1e1e 0x2982259c2c911f9 0x181c2dd451d81be 0x2e6c2b9854103fe) (w 0x15061768a7f130e 0x15ce21b847908d9 0x279a2ddc5d91525 0x33437946038592)) (q (w 0x18260bf8e528c0f 0x169230bc1210d21 0xf5c7f4464f8772 0x27ec1c6465397aa) (w 0x15c415d85d908d6 0x182459246598ada 0x19c612f80c5019a 0x2ca34cc18d13e9))) (q (q (w 0x10e4544849f05ce 0x19d434d84b70cea 0xe6a059c4b70a36 0x3932173c10b174a) (w 0xa0c019806504be 0x1a7a019c107021a 0x2ca24fc5b30636 0x1c7637084eb08f2)) (q (w 0x3e523c5c4ed1d95 0x20a43f687d50196 0x19d438e84b71186 0x1ea60a581390dc2) (w 0x4c3f4cefd1019 0xd3c34d47a98f52 0x1b8433a84b70f52 0x1c7638e88028f53)))) (q (q (q (w 0x1f7c43a823314d1 0x3a7c5538a2d06c2 0x1b8477e886f10fa 0x1f7c164880c8fbf) (w 0x1a6c18d87a90f16 0x19d425b88c3036a 0x1c74009871d0dc2 0x6d6370867518de)) (q (w 0x353a25bc47f1019 0x130437086950c02 0x1c767e184748c03 0x28c23d4c8cb06b5) (w 0x96c37a82b70c4a 0x5c474f835b1f26 0x2e3413583170dc2 0x3a3a3efc2c1154e))) (q (q (w 0x1f7e16087df0982 0xc6c6c38bc51469 0x1b8432680f51d42 0x1fb2409c2730016) (w 0x130479188159682 0x204c41488171096 0x204e3ef871d0dc2 0x11e470180e11511)) (q (w 0x2054425481d886e 0x3c8c40e8829102e 0x1c7437088130982 0x11e43d148138fbe) (w 0x13243f648158dc2 0x212c47a80c10196 0x130440a8829102e 0x82c0df44c98dc2))))) (q (q (q (q (w 0xc360ac806d061a 0x1c743ef84c91025 0x329c27789848993 0x193421b84791c06) (w 0x204e09c810c8fbf 0x1b840da87df1005 0x3162264c71d0992 0x2a34478881581c6)) (q (w 0x1fb41638821868a 0x1b845528139136a 0x1ea2412c82d1052 0x1a6c2dc86771d3e) (w 0x1b843ef8825146a 0x1324163871d036a 0x205466747a98982 0xc9c35385c3109a))) (q (q (w 0x199433b88cb06b6 0x2e434d88550c62 0x26d43f684c1058e 0x213c3708aa50272) (w 0x208438e84c90c02 0x26d43f682c71052 0x13243708aa50272 0x3e1449540b98e3a)) (q (w 0x2e418b8ced185a 0x130426482c70dc2 0x1a541e38a2e8173 0xeb2300c6e1062e) (w 0xae42778345078e 0x207413980f51b66 0x361c30089b5154a 0x1ea405c864d08f2)))) (q (q (q (w 0x132416381b50dc2 0x36d403981d08173 0x13261f88610836b 0x15d2300c6f5056d) (w 0xeb237ac5291f5e 0x13bc63b471d87ce 0x2ce27580b28f53 0x1f7e34b8625159d)) (q (w 0x1aaa40ac00901f1 0xe4240ec4df0b92 0xe1466e482188d6 0x14c6e948258bc6) (w 0xbf47d340539d5e 0x20ae31b8c7e904f 0x20b60b98a4b1331 0x157a417c4a30749))) (q (q (w 0x1c340858035006e 0x1c3606e8c46806b 0x10863d484211421 0x16a2035c41300d5) (w 0x2b322d4c74b0f6a 0x15e42a5440d881a 0x1dac1168da28f53 0x377a418c1dd0346)) (q (w 0x17da419c66b0cd2 0x27cc1ae48359c26 0x2c407d48378292 0x232e3728cc89177) (w 0x23c6166897f118d 0x2bd247ac01f102d 0x7b40dc48f789ee 0x307a0aac1550eba)))))) (q (q (q (q (q (w 0x121422f491b8b56 0xedc1d9492b885e 0x22e645c84e48767 0x14d422b84a10d21) (w 0x1b1451d493186ca 0xf6c46849658ce6 0x63c1be856092f3 0x265e1c78476930b)) (q (w 0x1aec35e862f0bba 0xf9c1c749a98c8a 0x22545f589cc936b 0xbfc55549f58b86) (w 0x40c524877a9423 0x2d741204a2f8182 0x292607c84769463 0x2eb2525c3290e09))) (q (q (w 0x3e42384a538946 0x13ac25a851a94cb 0x1c36261870c94cf 0x1be421784e11f69) (w 0x33406580c50962 0xcdc35e479b8f36 0x19141c78a6507e2 0x17b2532c6d509e2)) (q (w 0x29a62b8856b0452 0xd724f3c2cf13cd 0x29c635e83611516 0x113a510c0c11441) (w 0x57468b4a7b8986 0x197a53fc8b705fa 0x2a4e1678a8b8dce 0x2a6e17f80cb1141)))) (q (q (q (w 0x234254ec5c31ad9 0x129c17c83011e6a 0x395422f4aa5895e 0x135c2834aa7885e) (w 0x13bc6434aa9881e 0x2afe2758c86956b 0xeb2231c61908c5 0x14a41c28639093a)) (q (w 0x9ac1608a609593 0x33ec21d82ae94c3 0x3a0c2e48a129597 0x377c180868a959b) (w 0x10946f74acf8e96 0xb046874adb8dd2 0x2a9450b4add84d6 0x165c3338a4f1b7e))) (q (q (w 0x2a9606286f0942f 0x114a570cfdd108d 0x150e14d8c7f0a86 0x26f623f8bf71379) (w 0x18bc1e48bfb0cb5 0x114422b88a30c52 0x129c25788d09147 0x10aa571c2f90602)) (q (w 0x1432215c06500ba 0x16ea572c4070952 0x18dc2a145bb870a 0x2bd623f8cc88a87) (w 0xbfc1434af78dce 0xc40164afb8196 0x28c1f68098805b 0x1b946104031828a))))) (q (q (q (q (w 0x151a1f6c6410592 0x9244f945ad8b5a 0x2c2626d84648493 0xd8a4a1c9431d41) (w 0x4340df81390466 0x12d425f871c9617 0x3f5238ec51b0a3e 0x2ed4239849307de)) (q (w 0x11b21f7c649086e 0x2c56324856b07ea 0x2c961f883f508dd 0x42a580c06d1601) (w 0x181a5a0c05d0076 0x1b41734607818a 0x2eba5abc4d516a3 0xe144f44b5d9f06))) (q (q (w 0x12d422849e98c92 0x12fc7a844b5886e 0x263e02e898e96e7 0x46a5c7c3271149) (w 0x2e4e09b8497892e 0x3345cac2f70c11 0x233449c8827018a 0x185a5cdc25f0552)) (q (w 0x167c3484617823e 0xec41b543018602 0x1e8e37087a2975f 0x1ea25d9c4eb1979) (w 0x12f422847a98a52 0x2ed6372888a897b 0x2eee21d80d708a1 0x2f3e0f481e7050d)))) (q (q (q (w 0x134a5eac6d116f9 0xd8a5ebc3a70756 0x165c6ec8233127a 0x131c041493d8cce) (w 0x8bc04840838752 0xea64f286b8845f 0x3dca263c4bf0759 0x27fc6d149e598e6)) (q (w 0x382418c46b1062 0x258c5ad40e18012 0x2eae0a28baa97d3 0x3d4a5f5c4191bd5) (w 0x79c3ae4bf585a6 0x3b5a5fdc59b14da 0x291460e48a99152 0x9943044a458c76))) (q (q (w 0x1b942c1865a9803 0x30763728c82982b 0x17fa616c40f0bed 0x13744424c33847a) (w 0x28341248a32988f 0x18e424e867e8493 0x2a347c94a0d855e 0x126431c4c598496)) (q (w 0x2d605880b508e2 0x12541f780bb0c71 0x10dc05a845108a6 0x16ea05ac5290c92) (w 0x32b41c743ef8c92 0xfe4117449997b6 0x19402e86f2845f 0x3abc029838c8b77))))))))) (q (q (q (q (q (q (q (q (w 0xa9c39c8efe97b7 0x1b4c6304c718552 0xf9c44b888c98e7 0x11ec642489787d6) (w 0x13ac6e34c778c7e 0x13a45e84c838756 0x316636f8c5897a3 0x3db24f2c64513c9)) (q (w 0x2792642c6c90c8a 0xacc23b49e58d92 0xe9c66842b38c6e 0xfbe2bb83ee992b) (w 0xe52067c0cf0d51 0x137c1ff86a507ba 0x2ee63628bb89947 0xe541ce80370705))) (q (q (w 0x1a247908a12994b 0x199c44288ab05ae 0x12340558d1c995b 0x32de3228ad68157) (w 0x191465b8d3b0e21 0xe2c6344cbd8dbe 0x32fe36f8fd098d3 0x193413980f50575)) (q (w 0x333636f8d4e9997 0x334612c86e91cdd 0xdc266bcb9d08e1 0x36c44f4cd9992a) (w 0x323448e8c54913f 0x14f60f7853c923b 0x1a9a646c13d1959 0x32342844cad9cf6)))) (q (q (q (w 0x864756832c991b 0x1d9c33386a91426 0x1ba45b947678efe 0x337609c810696e7) (w 0x4a2070c00d01c1 0x2e445c541298282 0x2ec633c8bb09717 0x42a674c36f0ef5)) (q (w 0x1b4c3844ceb8b76 0x33b600581168e13 0x1aec680822d1245 0x24745cc4d018ce6) (w 0x341621b847b005e 0x34020a3c1470a31 0x16ec3c145198d8a 0x344e11685ec9a1f))) (q (q (w 0xada552c0cd1549 0x345e32386c10c62 0x87a329c3d50ca5 0x233210fc2e503ee) (w 0x265400ac0cd002a 0x350606587ec9a77 0x2f345d748299052 0x740f885350c9e)) (q (w 0xa5415880be979b 0x8b415f40bf84d6 0xac632581a3140a 0xfc4502c0f50719) (w 0x343e4856d057e 0x9ac21d863905d6 0x2fa6a1c64b0a52 0xabc1748d4301ae))))) (q (q (q (q (w 0x14a4325843b0c72 0x35c14c40bf84d6 0x5c42a48203055f 0x9ac29481a303c6) (w 0x16bc689443b817e 0x78c14786b50a92 0xac415f82bb0c72 0x2fc13580b1016e)) (q (w 0x10ec2b687c907e2 0xa6205bc64b0a52 0x350e0b885490406 0x350c0f18a050561) (w 0x1f242b683f1016e 0x192c00680bf0876 0xeb205bc26b0a52 0x18e421c8fd50b5a))) (q (q (w 0xe3402882bf05d6 0x304c0f1826b0ad2 0x176432585290922 0x69c0b9800e817f) (w 0x10ee4cc800e85d7 0x15c4175c1a705d6 0x192c29480b7017e 0x3c0b9843a817f)) (q (w 0x14a4175856c8877 0x152a175c64b016e 0x18e40b88d43088a 0xafc4ff86b50676) (w 0x69c3e480510562 0x2dc13585290876 0xbac05f82eb0c96 0x14a405b843a817f)))) (q (q (q (w 0x192c1c58e9c816f 0x14a405f80b70563 0x27ec07d82ba816f 0x2fe135864b0582) (w 0x2fc46b8a5919b5 0x2dc2b2826b0582 0x12541e683ac816f 0x46205fcce901de)) (q (w 0x12741b68455099a 0x3d467d8acb1592 0x236431c80bf001e 0x2dc1c58385086e) (w 0x2de13585290c96 0xc1c4bf8a630de9 0x192c1608b671302 0x2fe06b80b704d6))) (q (q (w 0x3be33f83ab0bd9 0x3a7c4bf817115e5 0x69c2ba822d0233 0x1c6c05b85290c96) (w 0x2de32581a704d6 0x2dc00780df14c1 0x3dc52b40b7817e 0xafe7ea8546817f)) (q (w 0x3f543d48c6b1845 0x111616b8f1e85d7 0x1bca24ac0cb1a55 0x3a622a3cad11982) (w 0x331c45945658c42 0x1c34402456994ea 0x191419145ad8ffe 0x16941b483948647)))))) (q (q (q (q (q (w 0xe563bf83e507b2 0xecc52783b51a35 0xf6477786f28bb3 0x10bc21888d1072a) (w 0x1ed4509846508be 0x1d243a587451b22 0x221410c8a12872b 0x1bd63648fbc8d6b)) (q (w 0x4238dc6d51be5 0x19047dd40118aa2 0x208602888208f93 0x31ea502c6d917ed) (w 0x37c4164a598db2 0x1c463628710905b 0x2afa3c5c6790f15 0x11fc53d443d887a))) (q (q (w 0x1b6636c89bc94c3 0x225a25ac4790969 0xcd408c489789ee 0x26f63628f568233) (w 0x150225dc4bb1529 0x2c04145418d86 0x298e1c28b148107 0x3eca53ac3751611)) (q (w 0x192c32c4a7b818a 0x10ae036842a8cb3 0x1aa1c8ca650721 0x884048406b835e) (w 0x3c0204dc0a30136 0x3de2110ce9f058e 0x34ca532c6d10cf2 0x8742b64a958676)))) (q (q (q (w 0x876321862d129e 0x33a55fceb10c45 0x3a9c3e183a509c2 0x38640f889389593) (w 0x12c45274acb85fa 0xe943338ddf159e 0x32d23cac7430f2a 0x12143464acf8dca)) (q (w 0x3d44cb4b098cd2 0xada4cbc64d001a 0x6e258ac2c11d3e 0xb5c15341b996f6) (w 0x13c46434b7b85b2 0x1b7451a4bf78c8a 0x31ae06a8c9e946b 0x32ba4a2c2c91289))) (q (q (w 0x193441f4c7b85a2 0x32d633a8c6e993f 0x22aa663c3db1d0d 0x284a67dc11f0242) (w 0x78a1ebc3d907ae 0x5a631a827102d2 0x1582008c0110ff1 0xe621ecc2110432)) (q (w 0x147a68dc39b175e 0xf0428f4d2b912e 0x143c228451f8a36 0x197e167865e9a67) (w 0x33226a1c4390759 0x29a2664c47f115e 0x15644604a69871a 0x74448189769a9f))))) (q (q (q (q (w 0x67c32c4903859a 0xea4685825a8cb3 0xcdc1b0835d03ee 0x1b2c2eb8a4483ef) (w 0xea63698b7c84b7 0x1104201cdc30805 0x24124bbcafd0de6 0x2c4c71c490584d6)) (q (w 0x2df62678682948b 0x43261ec31b1879 0x16fa535c10714d6 0x3862102c20507a2) (w 0x1ad21e8c5a31c0a 0x26ec1cd4d0b89ba 0x1ee43dd87470b76 0xd946bf45d38ba6))) (q (q (w 0x354637189b69377 0xe726a9c61d1c51 0x14c25c0c3671702 0x187c581453186ea) (w 0x355e4d88bda9aab 0xa741e1846b19e1 0x2f0422043c38d42 0x17ac4a786c09783)) (q (w 0x293c222868c8bd7 0x1cac0a144458cce 0x1e2e36a878a9adf 0x103c62bc4ad18ad) (w 0x78c4a78ce09aeb 0x141c1da8688929f 0x9240fb4ce18952 0x6fa0fbc6d51dda)))) (q (q (q (w 0x30ca00bc017003a 0x36366728d7f8b3e 0x6b2049c0930481 0xdcc2b941ad808a) (w 0x36760748f3c9b37 0x2ec20a3c4c3028d 0x7b45184bb18756 0x34ba0f6c5f70bfa)) (q (w 0x132518c0ed1bda 0x27dc5cf404d87e6 0x27de12b831718b2 0x6e2560c8cf1581) (w 0x25fc3ff41b982fe 0x36ce6a0890a9b53 0x25ba6dccd3918dd 0x4c407496f876e))) (q (q (w 0x10f455a83ac9b7b 0x2ad67278b8a887b 0x304e29485771825 0x1aea533c47914cd) (w 0xb8a6e7c6430cf2 0x99633782650652 0xc7a2b2c5651639 0x2ad44ce80c91586)) (q (w 0xa6a55ac06d027a 0x23ea225ca470896 0xba40f148fb8dba 0x37664b788d085d3) (w 0xf844688f0700ed 0x3a6f4c8850d4e 0x99c6004ded98d2 0x1b6c4e88ab884cf))))))) (q (q (q (q (q (q (w 0x257a4e8cc03062e 0x13d45d84ab98ab2 0x6fc4138d4c9803 0x3fc0dd496792ce) (w 0x3940748891119a 0x61c4908de10652 0x37460a78dd09a9b 0x173c0c683550435)) (q (w 0x2b0a0c6c32b0426 0xbdc5a342139a76 0x1a346838b3a8437 0x5645cd4def8a02) (w 0x32060a48c809737 0xa9c5bd82111ec5 0x1edc22b4df38552 0x1b023dbc4a10d0e))) (q (q (w 0x8447ad491f923e 0x37d612f88a50552 0x2d3445e8ab70535 0x2e0c3fa4ab7862e) (w 0xbfc25689109bf7 0x4c43b4911933e 0x385616087fe9c27 0x24126fcc2631bf1)) (q (w 0xbfc70c4e1d8582 0x38d62ca8cd09c43 0xad252aca550ffd 0x1ffa71cc0450086) (w 0xe44236470f8e1e 0xc645c9812c8723 0x5e00b8abc9727 0x2b02726cae90ffd)))) (q (q (q (w 0x1b7c1608695062e 0x2f140158d5e8583 0x36e433b86750b56 0x115454c8da4862f) (w 0x4d4317849d05de 0x12760f8828685df 0x213234ac2fd1c32 0x4c4244a998026)) (q (w 0x357e2548e1e9583 0x36963a087630659 0x1b3c2f64db9910a 0x3cc43d44e1f8dca) (w 0x394e0ba85790a52 0x395e1c58b5d18d1 0x196271dc0cd1c75 0x15e424882cb02d2))) (q (q (w 0x3f6461241698a52 0xf346114491834e 0x14a47e3893306de 0x3146d346598af2) (w 0x302c1984da78506 0x19e44d882ea8663 0x14a431e89ab01de 0x2dc72981df03ba)) (q (w 0xbae2de8ce681df 0x20c2213c3eb084d 0x366467883310786 0x15e429482cb033e) (w 0x5a60b48d988787 0x309449980ef001d 0x14a470f89ff074e 0x30d436786db0af2))))) (q (q (q (q (w 0x12441c640ef8592 0x68c2f3822d13ba 0xb24511847b01de 0xe9c0048a6881df) (w 0x1ea449481ff02ea 0x15e4294863d1846 0x77c33f89aa82eb 0xe34175800f0756)) (q (w 0x15ac1b6836f034e 0x18f407781750ada 0xfb405b85790a52 0xb2461a86cf0db6) (w 0x3be1648579129a 0x20020bac4ed1b9d 0x5a41e140ef81de 0xcc2077c80101de))) (q (q (w 0x5a631a889908d6 0x18f47a386af056e 0x357469a819f0596 0x5a415a41a38b02) (w 0x67c165863d056e 0xd2a0b4c5811a6a 0x16046ae819f0c7a 0x7f41a6809e85d7)) (q (w 0x5ec17288c68663 0x3c058833103c6 0x72c0e8804300e6 0x35740cf82eb1b6a) (w 0x333c68983f9177e 0x8b44ff88990c6a 0x160407781a302d2 0xcc411040b18596)))) (q (q (q (w 0xb2c17581cb036a 0xf9c0b48d5d033e 0x34d4235838d07e6 0x368c44980510b02) (w 0xb2c0cf80b111de 0x33d2058c8010b02 0x3145e041698d9e 0x3043db417b819a)) (q (w 0x68e0ac8ab10f56 0x23420dac3c5084d 0x68c5554221935e 0x18f416489da8347) (w 0x5240fb422d9002 0x68e2cb81a283ef 0xe940bdc17b14d5 0x142c6ca84a307fe))) (q (q (w 0x27bc6f642e58a12 0xbac1398a1c85d7 0x186c34542eb93de 0x335a1a5c2830663) (w 0xb24400407980f2 0xf1605887fc8787 0xbc15a849319a5 0x11cc63c82eb0382)) (q (w 0x10dc55d894d18aa 0xcdc61e41c18c7a 0xfce0ac8ab085d7 0x8b4400847b0381) (w 0x7c3ff41c18786 0x25d4688897e87f3 0xfc38543ff84d6 0xe6c4d381bf0416)))))) (q (q (q (q (q (w 0x15440ac840f00da 0x109e55582f705fa 0x202c1e28c37101e 0x7044f783ff0ffe) (w 0x3bc40388010786 0xf1607788068383 0x203a213c4271015 0x11ce13b846b81a2)) (q (w 0x31bc6368d3705dd 0x20a4177c31d099e 0x214c36d8fcb0182 0x7041e2842708e6) (w 0xbba248c0ef04ee 0x30442988290db6 0x11ae13b846b0927 0x3e8436d831b1615))) (q (q (w 0x38c235847310a6 0x5641e188010922 0x7041e2842700da 0xf943bf41c181de) (w 0x141c3a484a90946 0xc6e2078667135e 0x70605881c10ff9 0x10c0248099027d)) (q (w 0x3c01481f514ae 0x25fc06b8b6b130e 0xffc6888ae9181e 0x295a014c13904d6) (w 0x35c036800f020a 0xa41ff8c0f0182 0x7043ff87fd04d6 0x200405880ef0786)))) (q (q (q (w 0x2c624b812c8053 0xa611680291009 0x34c42eb862d1be1 0x4165a08ea281df) (w 0x200401482c91835 0x706475802e825b 0xa601486e50259 0x2b3a096c6e717e9)) (q (w 0xaba116c63d0afa 0x135c78642af84de 0xf161678ba88787 0xffe0cd82450395) (w 0x56412f81b912cd 0x1e5a0dcc0ed00da 0xb4c65744278bea 0x10dc23d844e88d7))) (q (q (w 0xf1606e83c488e7 0x1ea41b68cab0895 0x12460b685290a92 0x119224bc1691021) (w 0x396a078c0f106f6 0x172c2e4867f916e 0x141c25184a91a4e 0x165c26e8667081e)) (q (w 0x1c2e37389b68d5f 0x1eae15382670555 0xe23dbc5e318c9 0xbf45ca48298af2) (w 0x3ba44e748318502 0x137418d489393a6 0x3742a18c7c8637 0x38c63c4543862a))))) (q (q (q (q (w 0x1b6c1678a409133 0x23be0ee8e52918f 0x24ea25ec4390979 0xef62cb83bd1262) (w 0x24a628584850f31 0x31e2498c6c31a01 0x3b4401493381f2 0x25d64b4881892cf)) (q (w 0x37c01682cf1a29 0xb65dd800f1622 0x32524d5c63d0cbd 0x11cc2ba83710d5a) (w 0x18f421b8c771922 0x26b43f345758012 0x30cc18d46ad903e 0xc7c09e87f10b2e))) (q (q (w 0xca426e8dfb081e 0x3b426e86ad110a 0x203c40888f50637 0x31ec01488c711fa) (w 0x1ab632b85790afa 0x231e5ad8637181d 0x1ab440c8dd51091 0x195c46380c10052)) (q (w 0x31ec01680090af2 0x15d446380dd0d5b 0x2463d89ab0cae 0x32522bac579005a) (w 0x3743568c770d9e 0x18cc227837116b6 0x15e401680090aea 0x244a2bac63d0cbe)))) (q (q (q (w 0xa3c3d446338c7a 0x15d4489428f88ae 0x3f5414745758c7a 0x1bbc47a428f9446) (w 0x10e4147836512ea 0xdcc016838b0712 0xa463d842d0aea 0xe26356865e851f)) (q (w 0xb42ba838b0c7a 0x18cc147845701ba 0x18f41c48632851f 0x37401685750716) (w 0x1ffa016c28f08a2 0xb4545828f859e 0x2a4a016c7ff0c7a 0xb3c2a143898c7a))) (q (q (w 0x201418d80288873 0x288c4e88c7b101e 0x10e447e8811045a 0xc6e31e82cf0cc2) (w 0x216c21ccc1710ad 0x288c408880f0942 0xb3c11689d111fa 0x305c40f45438712)) (q (w 0xc6c2a1801f1036 0x23f44078a231022 0x31ec167822d13a2 0x1ffc01683890942) (w 0xb633688b8803f 0xc6e1c28b5d1649 0xe262f184f71245 0x7a2a1c93b10ad)))))))) (q (q (q (q (q (q (q (w 0x1ffc11682cf0922 0x35c0d0800e8923 0x291c4788f1901be 0x20121ffc3ff12fe) (w 0x200a2bac01f08fe 0x240a319c01f08f6 0x7841228635147e 0x34c4788c7d001e)) (q (w 0xffc0b5831501ba 0xb3c116858102d2 0x170477d46578c7a 0x197e2ba85971a4e) (w 0x1ab609e84ad1a7d 0x195c32f87a98fea 0x5a41ff814f092e 0x8b42ba86330b02))) (q (q (w 0x5a631e87ff059e 0xffe43b8b550ff1 0x5a432fc6ad0fe1 0x125c248865707fe) (w 0x1ffc11685811f3e 0x20420b4c5750c66 0x18cc3ff8d291136 0x207a1ffc0290aea)) (q (w 0x8b44a48491863e 0x15d4319802901da 0x1f9232bc7ff02d2 0x20a4463c80f1aea) (w 0x5a42ba863307fe 0x8b43f2813d0922 0x15d4319802901da 0x24ba116c7ff02d2)))) (q (q (q (w 0x4e40fa8657181a 0x18dc63a835d06b6 0x3741e28c7d04ba 0xffc32a822d062a) (w 0xb3c31980ed02d2 0x7e00f87ff0052 0x1ffa0b4c4d71c6d 0x34a43ff40dd81ba)) (q (w 0x8b62e48dde83eb 0x7c13b80d11005 0xd760328994859f 0x2f12167c47b059d) (w 0x228c63688e501b6 0xb3c7d586db063a 0xffe29683c5899e 0x97c3fa8c43103d))) (q (q (w 0x3efa248c029003e 0x1e43fe457595fe 0x18f421b8491081e 0xb3c2358b231f56) (w 0x124c4ce88168923 0x344340846b0922 0xb3c7d5801f04ee 0xffe1ff8b230a5a)) (q (w 0x1fba210c14b0841 0xf143d188191886 0x97c31e846b1806 0x14b4167801f0052) (w 0x1e8c42b43ff87fe 0x18f460186db1366 0x4f403c4491859e 0x206c21b840f0fe2))))) (q (q (q (q (w 0x26cc4258865078a 0x34431e846b0db6 0xb3c7d5801f04ee 0x222068c3ff0922) (w 0x12b43f642cf9722 0xffe0668d60878b 0x124612f88310551 0x124e00f89a10051)) (q (w 0x97c068899f101d 0x702319c01f0052 0x18f400580091266 0x10dc23d8029053a) (w 0x1956068880e8383 0x2d605a88e918d5 0x207c0e080a916b5 0x7c12f87f510ca))) (q (q (w 0x11ac60e84370052 0x35843fe465788f6 0xa45ad80c104be 0x205e21b847b003e) (w 0x70425083f30fcd 0x7c2cb8817005e 0x201c32a843708f6 0xfce23d846b0cae)) (q (w 0x196418d88ef1c3d 0x14a42bc8c311366 0x9dc014829d0c7a 0x11ac60e80d1003e) (w 0x1f9218dc3f308f6 0x4e408680691652 0xc6e319831a87e7 0x195e23e86e71365)))) (q (q (q (w 0x395c53180b5001d 0x11ec21b81c108d6 0x14a42bc86570fde 0x2d6014829d0c7a) (w 0x11ac5ad80a91031 0x215c23d84370382 0xa400f825f0fde 0x3eb429040a9816a)) (q (w 0x10dc2618a610382 0x1f94373814908fa 0x338a054c0b50152 0xc6c05440b582fa) (w 0x31c2054c8030c66 0x42c083805d154a 0x49c0e0c0ed04be 0x7c01480a90aa2))) (q (q (w 0x4b623f812c824f 0x20642bc863d0e15 0x11ae09688568637 0x5fc3a286711ba9) (w 0x18ce12f80ed0552 0x289c2ff83b906d5 0x195e0a1823f0826 0x14c42ea8e690f05)) (q (w 0x2d142178657081e 0x1c943dc878f0eda 0x2a9437986f90dda 0x97c6e58b1d0652) (w 0x375406680c500da 0x1d0c5a745d583b2 0x209c2ea86328caf 0xa42a8825f133e)))))) (q (q (q (q (q (w 0x49e093801f0152 0x15e444d84970ff9 0x201c0548029024e 0x49c235881a8bab) (w 0x1b9c402446b8baa 0x11ac18d863d1eaa 0x125a093c1270baa 0xc6e054801f0d5e)) (q (w 0x1ff418d812d1009 0x16043fe412d824e 0xbdc06286088637 0x269c41383ff1ac2) (w 0x97c093812d1556 0x1242093c01f0052 0x35841ff8159018a 0x344093880e825b))) (q (q (w 0x97c4138632824f 0x11ae31e8d5087ff 0x209c48586710e89 0x226c402458184be) (w 0x11ac40880290152 0x202a235c1271016 0x11ae093846b0afa 0x15e418d812d10c9)) (q (w 0x3b400f825f0afa 0x2a432a81270052 0xc6e093880a825b 0x4cc3f381b90fe1) (w 0xeb41028d970936 0x184c4e2860f07d2 0x1b2c5408341068e 0x30642eb8b8704b6)))) (q (q (q (w 0x124c24b831b1aae 0xa400f863d09fa 0x1954093845901a2 0x4b4054846b0d42) (w 0x1b2c71780ee81a3 0x2a42358029003e 0x7c703885a803f 0x49c31e812d01a2)) (q (w 0xb443ff401f88d6 0x2a61698efc8053 0x1bca068c3150ffd 0x2052077c6230866) (w 0x3f5422741278016 0x11f438e8c76825b 0x18ec2768bb08373 0x16743e84205803e))) (q (q (w 0xc4c149425b8b2e 0x1b3c4e942d182e2 0x2bfc7ea8472862b 0x22341f889228637) (w 0x32ca1f4c64509ee 0x39e2235c14504b2 0x2abc3ff449396ee 0x126e3178452892f)) (q (w 0x13b603280cd0211 0x15e650b8dbb182d 0x399c271832b0f29 0x363c5098a971496) (w 0x2cd42fe457d8cce 0x11c4da45d58b96 0x13403f88230132 0x18f6060877a8c67))))) (q (q (q (q (w 0x1ffa32ac66b1bf1 0x107c47d46598e1a 0x1abe6b48d0e8ce3 0x1ffa365c4db0f25) (w 0x13d424c4227844e 0x9bc3ff44998756 0x11946b38e4884df 0x2c9c2fe470b8bb2)) (q (w 0x2cbc6d3470d8b96 0x199c45b82f704c2 0x2bc4cf81128fcf 0x138422d8263018a) (w 0x1d2454786f30e42 0xe4c38687e70e8a 0x17433388b70e16 0x1b7c24f411387ca))) (q (q (w 0x6461bc8190893f 0xe72385c1f114d9 0x1ffa390c96f0812 0x9dc13a416582ca) (w 0xa4e14987fe84eb 0x1ffa14bc2970ffd 0xb143ff4295852a 0xc1e18387fe858b)) (q (w 0x1ffa189c3130ffd 0xa6c3ff42998532 0x36606c87fe8537 0x1ffa06bc0d70ffd) (w 0x37c3ff428d851a 0xb3616687fe81bf 0x1ffa0b5c16b0ffd 0x9ac3ff42c38586)))) (q (q (q (w 0x9b613687fe84d7 0x1ffa0b6c16d0ffd 0x5cc3ff417182e2 0xb5613b82d482e7) (w 0x1ffa0bcc27702f1 0xc843ff42918522 0x20564b987fe8643 0x1ffa40bc9870ffd)) (q (w 0x9dc05e4819927e 0xbb617687fe817b 0x1ffa40dca5b0ffd 0x26043ff481f9312) (w 0xaf615e87fe9047 0x1ffa0f5c1eb0ffd 0x2e343ff482996de 0x1a0e34187fe9063))) (q (q (w 0x1ffa3c8c7910ffd 0x2d0c3ff488d95e6 0x228e5b387fe9137 0x1ffa2b7c56f0ffd) (w 0x23643ff48bd917a 0x23a661487fe91b3 0x1ffa477ca870ffd 0x2e9c3ff48f19416)) (q (w 0x230e46187fe91eb 0x1ffa1a1c3430ffd 0x31743ff48fb989a 0x238e47187fe9207) (w 0x1ffa489ce0f0ffd 0x3c0c3ff492f93fa 0x24fe51487fe9267 0x1ffa4b9c2771e09))))))) (q (q (q (q (q (q (w 0x30243ff49759b82 0x85e10b87fe92ff 0x1ffa4c0ced90ffd 0x23243ff49879456) (w 0x262662f87fe9193 0x1ffa069c0d30ffd 0x9dc6f342df85be 0x26ae5de87fe932b)) (q (w 0x1ffa0fdc27703f5 0x15043ff482d905a 0x258e13b89628a83 0x1ffa187c30f0ffd) (w 0x279c3ff49ad9776 0x235e46b87fe935f 0x1ffa4d8c27717d1 0x2dc3ff49b395ba))) (q (q (w 0x46608c87fe816f 0x38221dc43b0ffd 0x14743ff40e184ee 0x147658a87fe84ef) (w 0x1ffa482c9050ffd 0x2df43ff49b59746 0x112e22587fe936f 0x1ffa157c2af0ffd)) (q (w 0xb043ff49cf93ee 0x274660987fe8583 0x1ffa4edcab70ffd 0x224c3ff49dd9c3a) (w 0x279e58387fe9127 0x22e2168c2d10ffd 0x199c353888507c2 0xf5c663839a8fff)))) (q (q (q (w 0x27f6561810893ef 0x27fe2f8865100d5 0x1252505c151050d 0x33ec0854a1d80d2) (w 0x289e72c8bd29447 0x97c1548f451c65 0x224619488909453 0x28a2515c0cd1f51)) (q (w 0x55c0a889210652 0x2906179890a9453 0x165c6df8e550af1 0x2c9c72e4a478cce) (w 0x36fc2fc8e5505ae 0x399c5098a971c32 0x9b431c4a578cce 0xbcc49d4a5b8cf6))) (q (q (w 0x11e421b812c94d3 0x268e32289a2825b 0x21b2535c4ef17c5 0x21c44398863182e) (w 0x335450f846494db 0x61c5188dae943f 0x14ec3518a1e9463 0x349c2be4a1f81da)) (q (w 0xa966aa82a48afb 0xd3635b834d0d81 0x1ada540cce5152d 0x2a1e322867909ea) (w 0x28d47018c931b0d 0x1bcc6ca8782946b 0x2002545c0cd01fa 0xcac40788050172))))) (q (q (q (q (w 0x2abe2788d2a9527 0x281a152c1870549 0xa9615283271dea 0xbaa558c1df1725) (w 0x54475442eb8d92 0x2b3e2ca8c1e956f 0xd6a56ec3bb0b49 0xa5a574c6d30496)) (q (w 0x87c3074af384ba 0x30bc4294b079322 0x85410c89209617 0x2c4611b85fd0433) (w 0x2b7258ac26d13c5 0x75c71e8e5902b2 0xa0c198884495bb 0xbfc42243319216))) (q (q (w 0xf042694b1d8fd6 0x187c58c87be8783 0xa1c141815102ae 0x171e11b85c69633) (w 0x259e7c789671071 0x4fe6db813f0fad 0x6ca0d2c1a51e49 0x3b4697895f1a9e)) (q (w 0x2c9606681b389ba 0x25f2518c0ed1461 0x27bc0f5497d8c4e 0xdfc4e5845e966b) (w 0x230222fc4db0b8a 0x170c46044db89ba 0x1ac478d48c189ba 0xb142a046b18ce6)))) (q (q (q (w 0x272e3688c668a83 0x1da423080ed0659 0x1da64838ac9085e 0x3f4a564c4cd176d) (w 0x2d0e267831d028a 0x2d165d084d505cd 0x3292498c63b1261 0x36147394b4f8eee)) (q (w 0x39ca5aac5c30e1a 0x320a105cb270416 0x5cc14c4b5d803e 0x10fc07a847696cf) (w 0x62c5984b6b8c9a 0x62e0748b7b0556 0x2dbe490803b1149 0x1e0a5a7c747169d))) (q (q (w 0x7cc29e4b779946 0x2df61798db28a7b 0x2e1e14e896719b9 0x13bc5c6c967020d) (w 0x130469e8139053a 0x258c2374b938dc2 0x145c1f38b871c06 0x130469e81491726)) (q (w 0x1fda237c0c10dc2 0x33740658d410026 0x1a6c4b3834f1dfa 0x11bc228862f086e) (w 0x130414e8d3d0292 0x12de25b846f8dc2 0x12dc5c3c0131005 0x162237c46f08f2)))))) (q (q (q (w 0x123c27244b7807e 0x7ea5c9c6a70d56 0x18b431786751faa 0xe42d58cc31e56) (w 0x7ee23788030982 0x2a60fd80a91019 0x351c3088bdf0fbd 0x3844b18ca90b62)) (q (w 0x2a2418e824b075a 0x11e451a8ccd0166 0x1b847af8e03086e 0x2a32054c0a908de) (w 0x351c308858f0bb6 0x1a7c20f852106a2 0x7ee26286e10b62 0x13165338b730759))) (q (q (w 0x25ca2c7c6e108f2 0x78c03986110452 0x309c0fd8fad178a 0xc741a7835101c2) (w 0x2cc6538adb0616 0x11e451a858f1512 0x200c6c38e03086e 0x19442608013093e)) (w 0x2a623786e10152 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(8,5755942663878540451868),(9,16979533911),(10,30240126607365),(11,255036504203215198506912636946),(15,2040039),(16,1044961022799651021),(20,136901614182452),(22,38387933104204405648506956),(23,120960776290437),(24,7637744766371566289032),(25,387342556859727892),(26,463926293533294599),(28,139103523110999),(37,13825794191),(38,15436669071),(41,1148550411634647175),(44,62127104729095),(45,10847149437785720930344),(47,26391030841351),(49,29139809861637),(51,30239321489415),(53,9150666050372171538449),(59,33853944789827131569438764),(60,609131789255712046174341242912),(61,33854018585804027250196524),(65,8301958159064376705157),(68,69825297080375),(69,22542538678277),(71,4169419075903608242180),(73,91880170278820815613206537),(75,27204041026120536417173508),(77,62871743399174749788635270),(84,1139543211975827509),(85,3505268729207736336405),(88,547226323740569426758552666252),(89,9445872500154771898583),(90,9408924972660920205351),(91,127008962437172),(92,16980385975),(94,100067571884085),(95,8523364137141049639047),(99,108309479432200),(103,110621398517234025747955790),(104,12684861492),(105,846777895552704564),(107,10000425012),(108,86321663090740),(110,10537312308),(111,10000310324),(112,85771907293237),(119,119990389043708725337047044),(120,51682885427207),(130,2068939489489641863547187101761540),(137,2576175538828947865204897301471236),(139,66498963579883003948712076),(140,125906900672564),(145,33853944789819433645621292),(147,12215050373),(148,6509740049),(150,8449622216636043550926),(159,123155772473377),(163,8302034751047790207121),(170,463926289976598566),(173,110621398472192531379150926),(175,463918594536169494),(177,88255274414892394825711620),(178,95119098552372),(180,563003285842878544),(181,92919806599220),(182,125905424130100),(184,125905692565556),(185,125905155432500),(186,9445881510652964200638),(188,1026913085091250229),(189,1842020079907446816),(197,18740600954530314533961735),(198,572013781216280623),(200,69825901289527),(209,7969556451925133008937),(210,74357830281905344559308935),(214,1035927981531652233),(216,4685981960860659916841),(217,4685909891718528172036),(218,1080995317242536077),(219,1918587497101152796676),(220,9445854485756463734944),(224,3763527634444456624160),(230,32989308690452),(237,220455974060076),(245,968378385771446324),(246,34156213048129349400985616),(250,140204444549172),(251,77078097879504492963487901),(258,9445881520549575532763),(261,572017632728195119),(265,1787959292192882711),(267,1139534412125569076),(268,61026586763311),(269,68725651234869),(270,77078282337941882249027756),(271,12819341489),(272,2576168111188970573994360398364716),(273,131947905663008),(275,1121500773102043188),(277,1080995317645107374),(278,314474553079813667132507897902),(279,16040190086),(280,4685981960860659458085),(285,158880638222340),(292,9445561728686779244689),(296,12483698833),(301,11954053171846933250118),(306,571990141984759834),(307,2029371555881054167044),(308,26391030702085),(309,12282388532),(310,12550823988),(311,12013690932),(314,837769598262722613),(315,1031425481684066356),(316,571983915489803958286568579094),(324,1946337297),(325,594278926303732231058777817224),(326,103916265185332),(327,16711622708),(328,103914923008052),(329,846777896962129972),(330,846777896961998900),(331,828760198978109492),(332,846774597487591476),(333,846777896022474804),(335,1823975443217399814),(338,77380661294669605875671081),(342,572019281593335895),(343,103365100068916),(344,8560329705974398378119),(345,74357129229051205103542439),(346,855785096552431766),(350,1107989974219931700),(351,8707908163813708087502),(352,1139543211641331764),(353,101717107875892),(354,136901614297140),(358,12416524340),(359,14610393316862055637047),(360,1031425481684394036),(362,1116994424628641845),(367,139100570230836),(368,76775276074692850508800041),(370,37782510954693658648322080),(371,74357129229057795259891720),(372,138001394286764),(373,1148557005549920429),(374,1153058409375260724),(375,9445872508401712603284),(376,6778568709),(384,563012082002665501),(385,37782953708079925550268453),(387,12685107252),(390,55528894357545),(391,77682819084269485420683316),(392,9445872508950931685533),(393,12684992564),(394,9408960977265528930449),(395,5192923332063693609885174586384532),(397,9335174023512961245390),(399,2751725590),(400,139100905906228),(401,140202833797270),(402,9335052421375286550675),(407,567488191557648428),(408,9297978727659450310676),(413,140200551833772),(415,139650796011693),(417,105015642824756),(420,609136323133165828765366542398),(421,563009331076177940),(422,9408965512754617893025),(426,56628540219439),(427,1153025970560958497),(430,3557031941),(448,56631157776391),(452,77380661434359820211380431),(456,42374132407927120099688654873073696902),(458,2576175537620022149189554646925356),(463,141295700902000),(466,224306412503116),(468,9408924972660920287408),(473,6241755206),(478,7969660041314437996604),(480,9298167940976811319452),(481,53332421566486),(482,7895909093815544946774),(483,1153060606586691772),(488,572025878931587117),(489,508960089374457885),(491,69827377635407),(492,56629546967087),(495,38387453479846891496267846),(497,16980090932),(498,69826572378191),(500,77380661434343326463181007),(502,136905372770487),(503,1085494519158989007),(505,10804756500),(507,38484316323845),(508,1026874047126208553),(511,4612077863484497764393),(513,1010278759882413210262051225629),(514,572024229395554336),(518,508967237811183693),(522,1085491219885859020),(523,33853465129440271045066768),(525,1837521980321570894),(528,77380587521267341637378193),(531,508966685840384041),(532,131956429430928),(533,463924643527835657),(538,1751949738842415122),(540,68917036431404764574253148),(541,8560320698770512724020),(542,74357239914028594649202823),(544,224851335888900),(546,38388006873148707509223452),(549,70126147123818736689381428),(559,508963389251969103),(561,67625804152854),(565,8892267504960976068744),(567,1139534414674845749),(569,136903963369668),(570,16980574295),(580,441403896880578610),(581,3542193739803633352731),(584,309501634506904309066553769988),(585,4169324483266855952406),(586,29139004432392),(587,846777896961876020),(588,9408947489558740271319),(589,138003206406292),(590,490925348289355796),(591,139104395952301),(594,126449676116009),(597,53331481591837),(601,140204444418231),(602,123709756727444),(603,62125024354311),(604,77379554476576516559077533),(605,9445872504553489522904),(606,120411020042388),(610,77380144799408473029329056),(611,123709890969806),(612,77380144848943670346965168),(616,139104395829405),(621,572017632325853206),(627,4649011904371877331020),(628,56631425687559),(630,3556950021),(633,9408979023553701355727),(636,572019281996030039),(637,1144037465621504206),(639,68726255132717),(650,56630687858729),(652,9408979023553701331164),(654,9076622340864987152436),(655,9445746397715736666272),(659,213861857525859),(664,53332153065480),(667,4058747614811174461495),(669,8560329651539981877303),(670,55529901105197),(672,1148557009911996468),(673,68917036422390967108599844),(674,140754200363191),(675,14647106630235101306898),(685,77078356174386844823765047),(690,47832447131655),(691,108309479432262),(692,110621361578704934185582662),(695,125358822285364),(697,1108009218291196102),(698,140204712976590),(700,314474553079768623989408776268),(702,4686036006805437079607),(704,37781145733485025370161193),(723,76170591758970140002320532),(724,37480722248663321169739820),(726,118208036864052),(733,26642366473),(739,508963388110790697),(745,311994743918447590107106361362),(746,572019281391910959),(748,69827377602630),(756,572019281996005463),(757,5172623587974540044265836049186988),(765,4169450593401734242312),(768,633899656062630526349523435695),(769,136904298913975),(770,1148553161084838065),(771,218256615055366),(772,17531453724441157293981700),(773,636374026570292702559656329352),(774,9445818464106941382829),(779,563009329264042005),(793,69520577224711166858862737),(798,120960709066773),(807,13429734148748914237484),(809,56630687965263),(810,4612127419023585878035),(811,3689754181594427990020),(812,123709487816756),(815,68914527674210739202826327),(824,9335137992517187469517),(830,9076816018191838306482),(831,2535603291982183741980529763196974),(833,990910128676118580),(842,572025875709927444),(844,495452590638030895),(854,572025878663061533),(855,3800434650984621899785),(856,9408979010907908071607),(858,69827377741871),(862,1153061708313116862),(863,38387527302855832113430532),(869,53332153065504),(876,1139547611030364308),(886,213856219611140),(887,47834259308599),(888,216055242866692),(889,218254266122244),(890,140204712779959),(891,213858904293420),(892,222652312633348),(893,3318039),(894,1751951388109856789),(895,9224480046622017282231),(896,454917444944371744),(897,74357129229057801099329671),(898,69826370846779),(899,6510116881),(900,1148550411634589886),(901,4685981958108189401125),(902,572024230469304367),(903,1148550411030290484),(904,1148557009375166637),(905,3186967),(906,3252503),(907,3173083187703512612868),(908,1153060608666992819),(909,140202833731759),(910,9445746397715736617120),(912,563017031214538760),(917,3318049),(918,3350817),(920,3219749),(921,3252517),(923,3350821),(925,3252519),(927,3350823),(928,216057927548972),(929,213861052039244),(930,217707194990636),(931,216060075294796),(932,222105241501740),(933,224854020571180),(937,9445579743636588200111),(939,3350833),(940,220458121805900),(942,59380540940324),(943,4575067281746162974748),(947,314474552378742799696000426038),(948,172882053839377762447931434243574162997294),(949,8523251547150365327510),(951,3252549),(952,3318085),(954,3187015),(956,3252551),(957,120960709066900),(959,222657145061452),(960,1787978535861379090),(961,217709342736460),(962,1801492083522560018),(963,3320801288466613714948),(964,218259904036963),(965,140202833830071),(966,216060880781411),(967,222108194734179),(968,9445579743086362615860),(969,53332622827552),(970,2576175538829280073252304631316526),(971,5369266217),(972,4575211414528572620828),(973,1002769818758124531896023425045),(975,62129185644621),(976,3318111),(977,1139536065151566009),(978,3285359),(979,1148557005549920416),(980,72541305133054627532251223),(981,2287643987311497232388),(983,69218973049173059629457468),(987,9445881510652964102334),(990,311994743623349231121865490508),(991,18135842856281024290144260),(992,13221101609),(994,18135842856281025699545094),(995,1044961022799544429),(996,139104932790455),(999,9445872497403912192160),(1000,1459221260218761286),(1011,38388006967722100727808006),(1012,139103321915512),(1023,38388006891177951707627582),(1033,10804690952),(1034,846777897297674292),(1035,1121499673590530100),(1036,1121496923536261172),(1037,9445818434416167616564),(1038,572019281593229374),(1039,140200014692404),(1040,126458401448087),(1041,828760199582089268),(1042,9408884439714182652111),(1043,562979093835259945),(1044,139100503048244),(1045,118761014583444),(1046,1044961019980455988),(1047,15053106167432971141196),(1048,139100503179316),(1049,4612240023311276949550),(1050,279807093676060184251115978796),(1051,9445746380121402884253),(1088,56631157776466),(1089,391851654179504150),(1090,69827377741886),(1091,17114325164),(1092,59380405968901),(1093,140754200363223),(1094,103366375276596),(1095,56631157776406),(1096,314455812589526081664652034054),(1097,9445881484810078265396),(1098,572025879736934462),(1099,9445881502405955821775),(1100,9076770979996205965335),(1101,68916889231285581740482612),(1102,51682885394454),(1103,10537312390),(1104,563000534983155732),(1105,103366375145524),(1106,34088551882774),(1107,1153061709319864540),(1108,2555863417153749640113457493278761),(1109,69827377725500),(1110,1148557009912430812),(1111,141303955292256),(1112,626472924403049034315885912248),(1113,60480052568134),(1114,140204712886460),(1115,563017031214342189),(1116,3542202753600629358668),(1117,117657878831238),(1118,140204712886324),(1119,141295700902008),(1120,4685981958111478079510),(1121,1153060609606778932),(1122,9445881522749269713084),(1123,138548935008353),(1124,1112492474402766900),(1125,136905372663991),(1126,30240126828564),(1127,9445872508951536042172),(1128,3320765255823988736044),(1129,1153058408905760952),(1130,140204711862326),(1131,103366442246196),(1132,10000318516),(1133,120960776331412),(1134,9408695262688423854230),(1135,1153061709319733421),(1136,55528894136325),(1137,140754468184116),(1138,9445872497405791338684),(1139,1139529467074683028),(1140,9408979023553701019700),(1141,14832746653),(1142,9408965508355497320620),(1143,1121500773101920308),(1144,1148550408479965236),(1145,1148557009912398008),(1146,9999646748),(1147,140202699579596),(1148,69825498669118),(1149,8449437545957482864692),(1150,140204444418232),(1151,572019281996005438),(1152,454896551270432809),(1153,8117513249519557460020),(1154,7932928714642998607924),(1155,33854018585810625662386222),(1156,572025878662783005),(1157,32989040254996),(1158,121508719468666),(1159,1108009218291196054),(1160,68725986730013),(1161,1112492474402897972),(1162,105007051849766),(1163,572010484829143110),(1164,62128917299232),(1165,1139543212379906212),(1166,1121518367435563140),(1167,631423777755140872551546732710),(1168,34088551882790),(1169,9445881522749001547998),(1170,3320765255821304053764),(1171,2140029502323630850052),(1172,307038449625354691498689691676),(1173,51133398310982),(1174,454892702644117542),(1175,55616048501530842670792756),(1176,1148557009912316124),(1177,8264807945942893772852),(1178,563012082606932016),(1179,62128917102660),(1180,32989040255012),(1181,563012082606768164),(1182,633880916605347103157181538405),(1183,77380661330742389937274932),(1184,47833453879334),(1185,9076626847213527859350),(1186,9445854494549939060893),(1187,1153025970023956541),(1188,62128917282848),(1189,10133700616),(1190,136904768676024),(1191,77077544414123640489361580),(1192,62128917102600),(1193,62128917102633),(1194,5369282601),(1195,109408991060009),(1196,56631157776439),(1197,118761349873757),(1198,30240126844950),(1199,572010484829044791),(1200,72542264363739312596639814),(1201,702644564997996597),(1202,1148557009375502524),(1203,14362787863),(1204,4698177577),(1205,38085258954455229361668140),(1206,10133700628),(1207,68727664648261),(1208,77380587633869427754893516),(1210,1031427681043161140),(1211,18777313049618029261631753796550967300),(1212,28715308972093318854197292),(1213,1148519072331612183),(1214,1148548762098712766),(1215,1153061703682097204),(1216,1085491217536647220),(1217,118761349423125),(1218,60480052191239),(1219,9445872497403643461684),(1220,1139547610493452340),(1221,69825297104947),(1222,83019436843078),(1223,3691249671),(1224,9445881522749001547966),(1225,1153061699252314167),(1226,5071211535724672334564730135298101),(1227,69521425950599287018021011),(1228,1044961022799282309),(1229,13355221033),(1230,2751725588),(1231,68723033915421),(1232,68723168157725),(1233,1148539965200187542),(1234,8117513256110117003314),(1235,55528894308390),(1236,5192928280801130306443336580513926),(1237,584376917884796147473044504628),(1238,120960775774260),(1239,136904298913844),(1240,68916741657315399273840693),(1241,140200014569524),(1242,1130504672546816052),(1243,1139528916379344948),(1244,3221561382),(1245,887277853652852772),(1246,9408979020802640289975),(1247,1044961022799282285),(1248,118761685811348),(1249,9408668240540568223894),(1250,9445818464106941358256),(1251,91820294217736),(1252,1153058410315129016),(1253,1148550411231813822),(1254,495452589698629654),(1255,1139543209225363508),(1256,1085494519158644788),(1257,9445881487010712256657),(1258,626473226597592412882832957588),(1259,7583875089),(1260,572024230469492830),(1261,77078356133923174164365364),(1262,968374536339898420),(1263,14362534021),(1264,66497856833787026402869393),(1265,77077544414117043620905126),(1266,1148557008570081487),(1267,990910679371456564),(1268,8523409190731657134287),(1269,123709488136340),(1270,1108004270018969750),(1271,118209782145156),(1272,1148555359034204343),(1273,12685000861),(1274,3732416503301393357200823033716806),(1275,69827377618952),(1276,9445746376822331130013),(1277,9076694401758298259591),(1278,1787959289978093572),(1279,1031390842704961553),(1280,38387490413869084560539692),(1281,56631157776422),(1282,1139547610292166804),(1283,495452588557656105),(1284,572019281996062758),(1285,270245117720600596),(1286,76776087812551869449257115),(1287,67627347927110),(1288,4612194980714175078429),(1289,69827377872990),(1290,77380144799408473029337248),(1291,572025879736918045),(1292,3763527634444456624148),(1293,43985028784149),(1294,3557007377),(1295,8560329651541592694839),(1296,118760409899029),(1297,4686035960620042592264),(1298,62126970511368),(1299,20771378189408777672915886486692446212),(1300,4685720721841541398565),(1301,29140413915141),(1302,1139543209225412768),(1303,990910120890474517),(1304,572013783363805225),(1305,9445579743636588069009),(1306,1139543211977138364),(1307,1148519072331612326),(1308,224853684822022),(1309,9445872513900143747260),(1310,1080981565830127687),(1311,9076843046387410083975),(1312,103907540246548),(1313,572025879736934494),(1314,14942110415278374543366),(1315,38388006967745193358123084),(1316,609133602644441523650286469254),(1317,69826370822199),(1318,77380661420849018577494191),(1319,69827377856604),(1320,8892371100950437871782),(1321,68726725288027),(1322,1153054008040226868),(1323,572025879736991852),(1324,1139547610292166844),(1325,9408947487359112798260),(1326,56630687973398),(1327,60480052453414),(1328,1121520016367845533),(1329,70126220951342823417462991),(1330,1148550411634614491),(1332,851249056633888804),(1333,123710025212119),(1334,76776087785532471915626588),(1335,62129655119889),(1336,77380661425339424065388704),(1337,66497856797758229383905413),(1338,53332153065494),(1339,56631627538470),(1340,1153060608666992763),(1341,3557064723),(1342,1787976885586771972),(1343,563012082606710829),(1344,314474552969038610054706028588),(1345,8855473062466562695209),(1346,6494006103054195196039),(1347,1153061708313092311),(1348,1139534415280095380),(1349,1967626491485306554722645574828038),(1350,16980091054),(1351,1787980734951243780),(1352,633902378211985178800606863526),(1353,572025328839942191),(1354,77078097640791172657283238),(1355,69827377872958),(1356,1139537163924217958),(1357,68725651185693),(1358,572019281996038231),(1359,77380144799411771899838671),(1360,9408924968811891458255),(1361,5192923331761425261497770068082898),(1362,216057591799814),(1363,563009333156831302),(1364,508960090381574231),(1365,4612194980714644938793),(1366,131400163344446),(1367,77380661308242536896782496),(1368,6383294111765480226956),(1369,62128917086216),(1370,572010482681323549),(1371,490921499461754888),(1372,38387490413872933589409831),(1373,140754200223928),(1374,31131979875570177766735876),(1375,302088200883787143912926838834),(1376,1139533865389334624),(1377,218256749289476),(1378,846777896827879487),(1379,4685981958111746252841),(1380,7564011834922329342097),(1381,572025875844210733),(1382,572025879736737840),(1383,1085494519158571117),(1384,22542136090629),(1385,495452590638030889),(1386,115461875015701),(1387,1148553161084747948),(1388,74357719596934553157623974),(1389,1085491220020134033),(1390,110016861775403971802210345),(1391,37480722248671019093557292),(1392,9371765713852779126825),(1393,4612104896077780860957),(1394,68725986926624),(1395,4161200147),(1396,9408924949568290226351),(1397,572010485097168925),(1398,633902378470248625024578281678),(1399,4501460462632102674469),(1400,12818825270),(1401,828752501322186803),(1402,140754200305847),(1403,16711950519),(1404,1153060608063275196),(1405,68723033800733),(1406,1918587496001439842308),(1407,16980353230),(1408,56628540153892),(1409,463924642386993193),(1410,3221561380),(1411,5192928284428498146678623201722557),(1412,68725852823612),(1413,1148535563260756054),(1414,139103053660364),(1415,1153061709319618748),(1416,4169324478868675223593),(1417,222653050953734),(1418,631419243840446817494164095028),(1419,4169419068205819101221),(1420,34155954703637575805075462),(1421,69822679752751),(1422,9297978754047796494389),(1423,1148557009710989502),(1424,130299712094288),(1425,10469777441),(1426,38386973832958183658029077),(1427,69827176046639),(1428,10805813264),(1429,968374535333232772),(1430,563012082741321796),(1431,572025879736918076),(1432,2250764014361342476316),(1433,37782916774036839080493084),(1434,968378385771298868),(1435,5111781310923520660451726948958368),(1436,56631426277455),(1437,567488191758975020),(1438,508963389520404559),(1439,34088820334614),(1440,2617507847),(1441,139098758193285),(1442,609131486839280785672988925960),(1443,68725651243067),(1444,68725651234845),(1445,9408965508355497582782),(1446,140204713017532),(1447,30830929201459865328386116),(1448,74357129229057795259965472),(1449,999917878961684551),(1450,572019281995890735),(1451,74356870952059543270793248),(1452,167681563672652),(1453,1026939476390346884),(1454,136904298946775),(1455,4132331908230449299472),(1456,486444287844851717),(1457,314470621930798349222781698064),(1458,9445881510650212442287),(1459,8449455560355388366900),(1460,9445872508951535780027),(1461,999917328065290387),(1462,30830781591473526803578884),(1463,34088551882759),(1464,9445872513900143411373),(1466,74357129233564152391712914),(1467,119688342164335497415589956),(1468,995365343147515936),(1469,33539064520726),(1470,7896057729644939894837),(1471,2662705),(1472,68726255362056),(1473,68725987065885),(1474,59380540940356),(1475,16980295801),(1476,1824027674583752780),(1477,14610393316862055415837),(1478,117659958247444),(1479,105007051874326),(1480,1783495277937418316),(1481,105785695184723516353790014),(1483,96114288681857373186736174),(1484,136903963369620),(1485,4612140912229879193622),(1486,122602056712224),(1487,16174760113),(1488,6510329873),(1490,9076798001593969074199),(1493,9445818436615929045137),(1494,68726725247067),(1495,1459221260285812740),(1497,9076811514592278274198),(1498,136905372795095),(1500,140204713058509),(1505,68726255534157),(1506,130307430326404),(1507,56631359037508),(1508,109406776229896),(1509,463924644199129120),(1510,504463087085592613),(1511,29140346839060),(1512,463924641380319239),(1513,255033179546539802133392408580),(1514,77077913376038260135559344),(1515,1135030266232430748),(1516,851249056298344516),(1517,9408924972111030304974),(1518,131407076188294),(1520,123709890871500),(1522,1013428677508710596),(1523,119859250946199),(1525,132506252427473),(1526,572019282331623504),(1527,1148554809278398648),(1528,563012083211083824),(1529,9445881522748464226476),(1531,9408852906269715611783),(1532,9445872513900143747292),(1533,572019281996062765),(1534,121504558719036),(1535,140203907670193),(1536,77380661402831324217827543),(1537,1139547611432943800),(1538,74357424381469331744276614),(1539,62129319985231),(1544,55617339782629798798172247),(1546,1121531563320582360),(1547,572025879736918108),(1552,9445854497302611009720),(1557,454893802491289620),(1558,62129789829217),(1559,17114833053),(1563,139104932782264),(1564,224855966539780),(1565,3468393257657849970692),(1567,9445579744736166781073),(1568,56630687957000),(1570,1148555360644874430),(1571,572025878663061566),(1572,7583858705),(1573,140204444491960),(1575,972895730301067399),(1576,563003285842878496),(1577,9224480049372071608498),(1579,68725986951197),(1580,139104396026033),(1581,53329870954518),(1584,9445881521099398504670),(1585,441397847553171511),(1588,8523368657784918950023),(1589,120960775856275),(1590,140754468831389),(1591,140754468946077),(1593,1148555360108077278),(1599,118761350340756),(1600,1153045214564909213),(1602,9408979025751919280343),(1603,9076798002144061571207),(1604,122608030015634),(1605,9076816020390525755538),(1606,4686035998008270356532),(1607,9335137996365948010660),(1611,544759511306622050728527675537),(1612,1130525566757953671),(1613,1013428677508309140),(1614,9445746397715199426717),(1615,1112515566226948150),(1616,138554573168781),(1617,572024229395554372),(1618,12027736550504988786756),(1619,77380587539285588571783374),(1621,1135039063399170237),(1622,4686022494356817854511),(1624,121502545084448),(1626,140754468692125),(1627,1148550411030552748),(1628,609136020754362200886062203014),(1629,9076622340864584368191),(1630,1148557009375445207),(1631,9335137989766260457629),(1632,47831507533831),(1634,1148557009375502556),(1635,69827377619015),(1636,1121520014555316320),(1637,968375087236694163),(1638,139104395952302),(1640,1085498367919530129),(1642,423386197419933718),(1644,9371972933319761895556),(1645,8523251547150365376678),(1647,2535603286540910613948541442342918),(1648,563017030140936269),(1650,38386715538020300621275180),(1652,1031445275376517253),(1653,218255205777426),(1654,66498963579883003948662917),(1655,118478530806414892184436742),(1657,563017031214538822),(1659,508963389252026455),(1660,4132331908230315040784),(1661,572025874367619093),(1662,423386197889835030),(1663,51682885484599),(1664,9445881522749001416924),(1665,563017029805056045),(1666,136904097628375),(1667,563000534513369133),(1668,131957436235919),(1669,572025878663061551),(1670,391858251249393671),(1672,1040432681274720431),(1675,77077802650515278864507046),(1676,1148557009375518910),(1677,1459221259547115524),(1678,3320801288470640820242),(1679,9408961009155191931064),(1680,9261373532570748764310),(1681,140204444410040),(1682,4686036006804967399511),(1683,572025879535558743),(1686,1819487788119474205),(1687,51682885427238),(1689,8302039254647551828116),(1692,138003474841748),(1693,30240126795781),(1694,9445746396616225054880),(1695,572010485164728352),(1696,963856087936049173),(1697,14161658060),(1698,140204713033911),(1700,139103322169492),(1701,125357547167876),(1702,572013781216305193),(1705,55530907574277),(1708,454892702778163205),(1709,56627600588807),(1711,314474553005990655443782287404),(1712,454892702778335252),(1713,77380587534779238755827844),(1714,463926292795285545),(1716,6912925715),(1717,33539064520742),(1718,60480052543575),(1719,1824010627858006032),(1720,8117233976859939176518),(1721,47832446959624),(1722,68727060832285),(1723,56630687957060),(1724,139652338819167),(1725,4612194980717128024093),(1726,9298194909239939096598),(1727,563012081197359145),(1728,1148557009912447198),(1729,53332421533776),(1730,62127776063527),(1731,139103322169540),(1732,999917878961823879),(1733,999917878961578119),(1734,21104030014087648602418576122127507497),(1736,38386900045993434027507756),(1737,123709689569425),(1741,1108009218291195975),(1742,3691151367),(1743,30829305680793252013326340),(1744,56631425810439),(1746,283758665985802284),(1747,30225359338372845508296710),(1748,12685000756),(1749,17531416839961858464342022),(1750,62129789739056),(1752,572013781216305199),(1756,38388006882153158119112748),(1757,3542193746400837730332),(1758,8322490455),(1759,572024230469533775),(1761,1783478785128718412),(1762,563000534983155748),(1763,1121522765952377038),(1764,9076870067985173766183),(1765,47832917008437),(1766,454892702644117512),(1768,90719708962869),(1769,1148550411634647206),(1770,47832447131668),(1771,463904850171043881),(1772,309521885379608566890307633196),(1773,463901001410486280),(1774,1085491217603944605),(1775,37783101318059662709833774),(1776,463901001746030614),(1777,463918594066391081),(1778,1139533865858891804),(1780,21104030036376312445122396702735024172),(1781,1085491219885859022),(1783,20937876536899570998961526360452218913),(1785,37478951158555966760517654),(1786,255033179546553311831286497284),(1787,4827785482278566801817606686490711),(1790,8302007725048758247519),(1791,391851654649405462),(1792,47833453936695),(1793,139103322169477),(1794,55531914371117),(1796,572013783833829438),(1797,31131795439656287464644612),(1798,30225285519868054475153412),(1800,126457663250599),(1801,1080932088410931287),(1802,12416639028),(1803,4612194981816908029993),(1804,69827377856572),(1805,508963389251969065),(1808,572025879400980509),(1809,53328260268040),(1810,60480052510807),(1811,56631157776435),(1812,55531914207237),(1813,62129655357488),(1814,5369282577),(1816,255033179546553315131432206357),(1818,1085498367180677229),(1819,563003286044237904),(1820,855785096552194183),(1821,3320765255823652986886),(1822,68723436593188),(1823,14647174208971610841094),(1824,572024229798355023),(1825,2545884884747247853574),(1826,3689691126247949647876),(1827,309515537338333352333466976260),(1829,69825901322327),(1830,12282208308),(1831,53331481591816),(1832,283753167957860360),(1834,68726725271643),(1836,68726724976693),(1839,62129789599789),(1840,55531847393350),(1841,47832446869511),(1842,30829748429675369062522886),(1843,563017031214809165),(1845,62125561405457),(1846,17114832924),(1848,995365344221339735),(1853,56631426015279),(1854,508950742452011053),(1855,62128917299292),(1856,47831507435527),(1857,62128782958640),(1858,15089900570890291265540),(1860,307037845162435875881644769284),(1862,88859811120683203371794438),(1865,68726724984891),(1866,123616428434603792144596998),(1867,10805813344),(1869,441397847553171506),(1871,12819292332),(1872,9076626847213796294806),(1873,252556090025577527100190015492),(1874,62129655373895),(1877,436896996302069777),(1878,69825297096763),(1879,1148550411634647238),(1881,9408695262138332397718),(1882,1139514621787815964),(1883,1783487578738401321),(1884,27204041017110589860069415),(1886,123314603001751481291939888),(1887,37480722248671019093499948),(1888,140204712902839),(1890,238715522013962260),(1892,9445881521099398504638),(1893,1153061709118423223),(1894,2662693),(1895,9335183030162929942732),(1897,1085497268072390852),(1901,855787295642746929),(1902,69827377356839),(1903,237713202851774116047855476780),(1906,141304357847136),(1909,10805313564),(1913,123160269340877),(1915,77380144848951916751347888),(1916,77380661380311125580972207),(1918,139104932864184),(1919,10847144917140509089798),(1923,572024230469156911),(1924,51132458631176),(1925,9076870067983295496291),(1928,572019282331172911),(1929,69825095983126),(1931,88255274419400942389723140),(1932,628947897750361596845895303334),(1938,74357830281905344559308966),(1939,47832447057940),(1942,9445872502353861918877),(1943,7010609525906457469073),(1945,29319956398883712532529156),(1946,572024230469533743),(1948,572024227046481959),(1949,279805279438555332391464910852),(1952,1044962114592628775),(1953,9408915964910768808070),(1954,571987392802971689),(1957,9187586560124268249257),(1958,38083487882363923601915926),(1959,311987186287242951571613777942),(1967,139103322218702),(1969,4575067281746162917404),(1970,4575076290594685100060),(1971,53331011706888),(1972,60480052453383),(1975,140204712886429),(1977,9445881522749001294014),(1979,8818399452329718177942),(1981,1080995317645164711),(1982,120960776175637),(1983,9408979020804653899959),(1991,12214525975),(1994,2147647505),(1995,1085498917339742412),(1996,62127776047141),(1997,508967235126427693),(1998,53329065648150),(2001,122601385541654),(2002,508960088904769543),(2006,125358352932996),(2008,1139541013222342862),(2011,14905541203348301398060),(2012,56630687752230),(2016,454896551404675113),(2021,2751643668),(2023,727939572700690847966047551493),(2025,8117414157133615865989),(2026,125908712800453),(2027,633901773564576422044139577501),(2029,391843407708028957),(2030,56630687752233),(2035,950363987329343654),(2038,436896996301971476),(2040,90716957892709),(2041,609123930094064865856539369559),(2042,53329871052829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3041d68a41078d 0x10dc23c8a890166 0x200c23786e11b0e 0x8a640681fb8026) (w 0x3041698dd50ff9 0x200c11486d91dfa 0x1e8c3f442298152 0x8a423c80b3194e)) (q (w 0x7ee23786e103f6 0x4e44c380c11719 0x130414e8217059a 0x203210bc6e103f6) (w 0x200c009803914b2 0xe60fd83e3042e 0xf1c4d6843d001d 0xe46c38e0308f2))) (q (q (w 0x130446186250c5e 0xe60fd83e30dc2 0x239a10bc5c107f5 0xf1c76742298c5e) (w 0xd4626088e50d36 0xf1e1958f391241 0x1ff4038806f001d 0xfee08d813280e3)) (q (w 0xf5c2e684e307bd 0x10f64c1868c87bf 0x3682237c9750ff9 0x98c0ab8b19157a) (w 0xa0c143861f04c2 0x39407486ec8b1f 0xcac5658fb68b63 0x15b47a185708db3)))) (q (q (q (w 0x1fa601e87168fbf 0x12ac0328ac31715 0x20e2461c10d020e 0x22b24b9c0390172) (w 0x22b657f85c11642 0x89e47788bb044d 0x276a45dcaad0c21 0x74c3fe48e991d2)) (q (w 0x23be068829a83a7 0x2cd24bac3e30529 0xf345a649838232 0xa524c3c3e3117a) (w 0x5b43fe49ad8c6a 0x1ba4125836282db 0x276e13782968497 0xa520f5ce9f03d5))) (q (q (w 0x29341ad4a418c62 0x1152526c88703c6 0x1ff24ddc4a11376 0xf5c6b84a679e96) (w 0x25fc49f4aad89c6 0x29c4622493f8daa 0x2a8c34b497f8d9e 0x10f621e890a8d2f)) (q (w 0x184a0e7c1cf0ff9 0x175c5ed8bff07ce 0x29c62bb86d31d5e 0x13dc412862d18e5) (w 0x5f44414aa3875a 0x3b42b5856d06e6 0x2d61b980b48ad7 0x25f41938e010556))))) (q (q (q (q (w 0x190c2eb80ed0ad6 0x1c1616b87049107 0xd7a103c253040d 0x1ea4bec6d3110e) (w 0x2a4c783407b87c2 0x103c2cb8bec9633 0x2d362ce8bec9643 0x2e125b9c0130fd9)) (q (w 0x2ab25c2c5a112de 0x2cb44394aad86ea 0x2cb643f887910d6 0x23125c6c6591005) (w 0x4c41c48c58ce6 0x44e0328112972b 0x291c2ec8b8108ba 0x10dc23c8390948f))) (q (q (w 0x32ea1c8c64509e2 0xb343fe4ba38c9a 0x8163668204859b 0xaca5d3c01f1b8d) (w 0x191460042b38c56 0xe2632183889753 0x11aa24cc6450931 0xce4574446b8846)) (q (w 0xc3e18788e295d3 0x3212124c1450491 0x1b944a24bb18ce6 0x1476135851c928b) (w 0x1a6221fc43f132d 0x2cc21046998b9e 0x82e107820a8843 0x1f7a116c5cb0459)))) (q (q (q (w 0x1b1458347df8c86 0xdfe1bf83de932f 0x290201ac5250069 0xba6318882305d2) (w 0x1ff21efc5890ff9 0x93c3fe424d849a 0x59e0b387fc849f 0x1ff20b2c1650ff9)) (q (w 0x9543fe4245848a 0x95e12b87fc84ab 0x1ff22c3c5870ff9 0x15ec3fe45858b0a) (w 0x15fe2bf87fc8af7 0x1ff2165c2cb0ff9 0xb1c3fe42d385a6 0x91e12387fc858f))) (q (q (w 0x1ff2037c06f0ff9 0xb0c3fe416b82d6 0x71e0e387fc8587 0x1ff20cbc1970ff9) (w 0x66c3fe41998332 0x6860d087fc8337 0x1ff20cfc19f0ff9 0x7143fe416f82de)) (q (w 0x70e0e187fc838b 0x1ff20cec19d0ff9 0x72c3fe40298052 0x7260e487fc8397) (w 0x6a20e8c1d10ff9 0x6bc0d541a9835e 0x5de0d781768357 0x164a0bcc1af02f1)))))) (q (q (q (q (q (w 0x6bc2c84589835e 0x16360d7858c8b23 0xb5203ac1af00e9 0x341fd41af835e) (w 0x1ae2f8806a85ab 0x386215ec1190579 0x152a1fdc2fd156e 0x95c0e8459382da)) (q (w 0x2c1e0cf85708ffb 0x32b25dbcdd10a95 0x191c5484bbb8b9e 0x371456a82869523) (w 0x128430d89a495ab 0x15342ca86910d16 0x6a22a6cad5029e 0x16142c941a9844a))) (q (q (w 0x1a2e3258b06844b 0x391a4d2c3df1769 0xc346e68e3d0076 0x2b560368159134e) (w 0x2c1e0cf82c70569 0x2e6e61580fd1735 0x6fc0dd84ff19f1 0x2ed61638360837f)) (q (w 0x3ac44e4bbd84ae 0x19723dfc2830f7e 0x227637283df05a6 0x1f0a5dfc63b1a3d) (w 0x1ef42b4842f1d0a 0x1da22b4cd6906f2 0x257c670808907ba 0x13746238d0b1a4e)))) (q (q (q (w 0x1c940a143dd8cce 0x2c1411e80ce8ed3 0xde46728eff02a6 0x119467f8a8f0c32) (w 0x1cec23080f119aa 0x3c4c3a387b90f06 0x13b46cf415381da 0x3a11ec03f06f2)) (q (w 0x9601281c31996 0xd6a0e1c2c70ff9 0x91c0f14619859a 0xb1c51b424f849e) (w 0xb1c15b47bd833e 0xe34028876a8ffb 0xe363458e9f058e 0x346a04dc0750135))) (q (q (w 0x10043e8476b8ee6 0x16ec22087830ee6 0x2b123e8c06500ba 0x97413682a704a2) (w 0x28c020809e84a3 0x30ec22d8d1a8083 0x1dbc0368a2b157e 0x37447740a38f06)) (q (w 0x1bbc2ab895c88b7 0x1d2477c61d01da 0x167471540758046 0x1e743a684b10482) (w 0x2042258c74b0dee 0xbdc66f479d8daa 0x3da473383950c3e 0xde454e88b714ae))))) (q (q (q (q (w 0x199c1bf85c31486 0xe56407880b1ad2 0x15ec4058a47100d 0x18d413c8f19101e) (w 0x192c15a8cdb01c6 0x2a5c1bc83d8946f 0x291e37086e9072a 0x1e7440785c31006)) (q (w 0x291a547c8090dc2 0x213c43683950b9e 0x1b84374880f151e 0x1f143f3479d8f3a) (w 0x291e17b8001019a 0x36ec3c7842f0c45 0x1efc4cf859d0f36 0x39644558a47165e))) (q (q (w 0x22146d282f704c2 0x1e3e33388b70d6a 0x1c8422e806d0225 0x582089c6670bb2) (w 0x98471e8a470146 0x199c45b83951b22 0x1a8422c8d790af2 0x203c08983a50e6e)) (q (w 0x13841f285f10026 0x1e740cf8a368147 0xb1c0a5825506c2 0x84420989b90f9a) (w 0x3c1c3868801064e 0x28c10483c7164e 0x1a8422c8d79100a 0x4c40786670be2)))) (q (q (q (w 0x30ec52388d08147 0x12c2089c667116e 0x388472c806d00d2 0x167467087210d12) (w 0x199c45b83e50226 0x22dc6d241138d6a 0x1e3c2f98e36872b 0xe840a983951cb2)) (q (w 0x284c35a88850226 0x199c1f280a30bd2 0xd22051c013101e 0xad415d83270c6a) (w 0x192c0cf827901c6 0xa0c00c81608227 0x1d0417b82611c7a 0x3dc15a41538e62))) (q (q (w 0xec7514279833a 0x238408482631c16 0x269c03681591ac2 0xdc01e81088693) (w 0xe5619b8bb4806f 0x348a1f2c14f14d1 0xdb422b44b185a6 0x24545a54579899a)) (q (w 0x281c58185c10c3e 0x5bc4cc478f830e 0x2cd20b7c57b0a52 0xa3c47e479d866e) (w 0x114448682948f7f 0x232c2c6894c91fb 0x722486c01f0592 0x10dc60249158332))))))) (q (q (q (q (q (q (w 0x10c02389ec940f 0xad40cb81e2946f 0x270e4e1833b04e2 0x8dc5f882151259) (w 0x7400d88cc925b 0x29fc72c832e94d3 0xbdc0e64a8f8b2e 0x35fc4b585f6839b)) (q (w 0x2cd63b7836a958b 0x2a525daccf31dbd 0xf7c5df4a958c8e 0x2f066b485ba977f) (w 0x22cc5098e7b12f1 0x199c2928a010d4e 0xe0626e83809167 0x11da1f3c3e70991))) (q (q (w 0x13c0d544c99dee 0x2e7c1298a951286 0xcdc1ad8ae904ae 0x94e7ea877a8357) (w 0xc4c6d481970a39 0x6ae16381aa9287 0x221a4bcc38f1345 0xb1c13c4a9582ca)) (q (w 0x5940e94279866e 0x1160cc804503c6 0x169e27a84690b4d 0x225e2ee88970c25) (w 0x18c418981650525 0x177427b834d196e 0x2ba616688f10c8a 0x2a462ef81971521)))) (q (q (q (w 0xb3430c8a950535 0x31b42678316952b 0x32c3fd8c6f063a 0xf9c26443178182) (w 0x15fc0cd8f2487cf 0x13d47d888a68993 0x2f7e4f28bb115fe 0x270c57f84690d2d)) (q (w 0x19cc37a8ec105d6 0x11a61638bdf086e 0x1a6c1e4830b1329 0x19cc45e8971114e) (w 0xe261c485748617 0x34022bac4ef153d 0x5b42a746979ebe 0x2fdc65c454f8b0a))) (q (q (w 0x15a2453c64509e2 0x2f0c178839b0ca6 0x25c629283790856 0x175c5ea860d0439) (w 0x265612681e2843b 0xd324e1c14b1125 0x236438e871b05d2 0x15cc4538bf707e2)) (q (w 0x13c4322843708f2 0x1af41f888a685d3 0x13c421b84790ae6 0x114463f8be0869b) (w 0x5d41d6471b91b2 0x144441541758f6e 0x93407d836101c2 0x9c40f186bb13e2))))) (q (q (q (q (w 0x7dc15a863104e6 0xb1c0cf87bd16ca 0x1c7619b81750c86 0x20ae43889a10fe5) (w 0x72a039c19900e5 0x271420a4045808a 0x29942bf82570752 0x16d430843a98bae)) (q (w 0x6bc1464415883e 0x113c288836106be 0x107c30883c908aa 0x19ec1d68b9f097e) (w 0x1c2476487b70c5e 0xd7e1d485d714ca 0x107e23c8a150989 0x18842178a2b1875))) (q (q (w 0x59474f44c59102 0x95c4a18619111a 0x2840da80988a23 0x170468485fd0466) (w 0x2860b288148133 0xb0c0ce80f71209 0xb0c19080a0836b 0xc860f48e7c8143)) (q (w 0x7240e8816d0b15 0x32645ee846c8b17 0x191435d86bd0c5e 0x121e243848888db) (w 0x36aa244c17d14bd 0xb1c0fb4815842a 0x1860308a2483ef 0x5653480151565)))) (q (q (q (w 0x128c25486871069 0xe6c4b786ae8d0f 0xde4207845f1aee 0x84e10981068d5f) (w 0xeb241ac523137d 0x1b244f28ba9118a 0x241612a8f2e918b 0x11ba462c3e31189)) (q (w 0x285632389bf9286 0x5241b08245106d 0x73417e8e0c906f 0xf4a512c90b119a) (w 0x20946f54a9f827a 0x13c4630862d043a 0x3cea10eca650da2 0x1a2a412c015081e))) (q (q (w 0x253a345c7bd0c6a 0x2d947f3863505d6 0xcdc163819f0f7a 0x1443ef42eb8d92) (w 0x67c19b82b50d16 0x1a2e3de8635058e 0x175c3698a871545 0x1ef431889f08fbf)) (q (w 0x91c0cd81d093e3 0x15ac41d42478afe 0x1f7a543c529016e 0x1b4c2eb857f138a) (w 0x1b1c34b47df84ae 0x370c48c469789e2 0xf2465546c795ca 0xcf47bb88ec938b)))))) (q (q (q (q (q (w 0x8ac159433d83ba 0x8ae15a88dd1696 0x8aa02fc18900bd 0x348435d422b867a) (w 0xa9419380e306e6 0xa963228dd71bc2 0x8aa159c37d1f49 0xc8459d422b8c62)) (q (w 0x385447d879c867b 0x23b640087e504d6 0x36606c8a730531 0xeb247dc9e90759) (w 0x19f228fc51f155e 0x16247a0467d84da 0x27fc4dc89550bfa 0x8fe328823f0826))) (q (q (w 0x3dc4f788d916cd 0x1cbc0b1458984d6 0x22e04585b101fe 0x24b42cb8ea50cfd) (w 0x36140b48eb8925b 0x19543764169881e 0xdac3b686f70a4e 0x26e40dd823702ae)) (q (w 0x35fc0368169134e 0x5a61bd8379081e 0x39642fdc5fb1589 0x14c41bc81690b3a) (w 0x103c03689530f2e 0x20cc2188abe82d3 0x14c40bf82670772 0x24d42ff826915fa)))) (q (q (q (w 0x15944dc87971afe 0xf0c2078dd500da 0x30c2a3426781da 0x10c619b884484d3) (w 0x14e6e980530351 0x1a220d4c25f104d 0x1d120f9c68d03e6 0x87c34f454793fa)) (q (w 0x2fcc26083ad082a 0x1b442798d191efe 0x105653285d70c8e 0x11b423880e3171d) (w 0x268a238c4370c8a 0x13ce1b983931296 0x11da32ac5970fa1 0xfda344ce11009e))) (q (q (w 0x43417381b709e6 0x6de21b86450216 0x1a1a173c6c915d9 0x345a1fbc90b039a) (w 0x26604c89f3032e 0x113c24d80db09a5 0x18c415c882113de 0xfc449b8b4b06ca)) (q (w 0xe9c21b864506e6 0x221c2f543a78756 0x162a1d5c24d048a 0x113e1c78e11008e) (w 0x11dc34480430b15 0x10a410b449b889e 0x162c11982551b5a 0x11dc02780490086))))) (q (q (q (q (w 0x10dc3228651070e 0x1b54174404f859a 0x250c24b879c842f 0xb9c407423384d6) (w 0x2ca414587cc85d3 0x2014207839b00d2 0x1341c7804706e6 0x20044d087e4808f)) (q (w 0xe1e0348f66809b 0x369a023c0470099 0xcf40c789391f32 0x97c2078809151e) (w 0xa2a026c95d0422 0x2012021c0490086 0x200445286a1009a 0xba4023847701c6))) (q (q (w 0x202c32284370756 0x11dc05d8274808f 0x14ac19983f10c72 0x27943648b1f1246) (w 0x12621b86450ce6 0x2522023c047101e 0x40407f8bcf07ee 0xdcc12d839b0bfe)) (q (w 0x38c2d884770eda 0x5420784370c8a 0x2ec02688a48177 0x200440286a11012) (w 0x2bc2023c80b008e 0x11e436a846d08e2 0x203a023c6a1008e 0x1c404c404d9d82)))) (q (q (q (w 0x1f9459487cd166e 0x201420789110252 0xeac4bc80e3009a 0xcdc3228651087e) (w 0x11c7608279058e 0xc603e80308133 0xc205dc04d008d 0x4a43e6825500e2)) (q (w 0x2dac23b800f01c6 0x191448883a70fca 0x9e41638337086e 0x2ec04c80471d82) (w 0x191411582b88063 0x202c01888048133 0x9e404c80f50722 0xc60238337058e))) (q (q (w 0x3404474844907d1 0x191446286c905ce 0xc4166880f086e 0x5b449d8806808f) (w 0x235c14b82f3029e 0x292204cc0d704de 0x19441d5844f0936 0x2ee16684370c8a)) (q (w 0xc4c0c7c8871695 0x11dc14d89b507e2 0x3c07c80df02d6 0x191404c80bb009e) (w 0xc41668217086e 0x5b42a14047808e 0x235c14b82f3029e 0x2012027c0d704de)))))))) (q (q (q (q (q (q (q (w 0xc41668217008e 0xb343228232808f 0x2ec023880a8177 0x316c3fc40318062) (w 0x24845b78824808f 0x1b241c440bb95ce 0x2dbc0f28e6481f3 0x1b0419388871242)) (q (w 0x39642fb85c10432 0x3f545db877a83cb 0x24c1cd42178af6 0xf84752874f1232) (w 0x17dc10c896b0e82 0x103c2cb89351cb2 0xafc1e682168127 0x5f448f422b8af6))) (q (q (w 0x38c452895d064e 0x19142f1838508ee 0x3e44074233886e 0x902145c03104eb) (w 0x369c3a780e90252 0x17f4106833d02a6 0x1b042cf85970b82 0x103c12f86a103ca)) (q (w 0x201a074c0bb064e 0x18b401888eb042e 0x8ac3f841e58cf2 0x22dc1d6809303ca) (w 0x3a431686650cf2 0x154411986450d42 0x202c14589110062 0x1a5a074c8051002)))) (q (q (q (w 0x129c32a41e58c8a 0x228419882630766 0x2c74065899f0212 0x211436a8c810fd6) (w 0xdcc19180e31082 0x27a40f286450ae6 0x3a4018843708f2 0x2f941df851683cb)) (q (w 0xc9c36a8175097e 0x11e44f481e5114a 0xc8c0718031086e 0x9cc00740e981d2) (w 0x27bc23b8eb30716 0xe620f2c19f0c8a 0x15c0e442178b76 0x8ce494850c8457))) (q (q (w 0x1dec475813f0215 0x15c0388023004e 0x253c12681670392 0x18d42f185e501c6) (w 0x7946658d17056a 0x10dc19b82c70f7a 0x27c40748031033e 0x2c52011c03101d2)) (q (w 0xa544d681a10716 0x374475890302ca 0xb3421b845b01a2 0x29042f1818e804f) (w 0x34406e802702ca 0x8c166803108b6 0xc407c88c6804f 0x9e4058805004e))))) (q (q (q (q (w 0x11e45fb89e90e35 0xc40118027086e 0x1f3459486328047 0x9e1b98257070e) (w 0x2141038dd10269 0xeb45f384cd0b6a 0x1aec35e86790bba 0x11dc07188a5064e)) (q (w 0x10dc18c8801004e 0x191456b81df0da6 0x24443f240278046 0x32f4013880f0063) (w 0x8a013c8050046 0x9e01380e98fbe 0x72209fcac312b9 0x1adc03785dd0d12))) (q (q (w 0x53406f8631001e 0x235c54a845b0526 0xb3418981651036 0x191412b86d315ae) (w 0x3a40138023086e 0x3a6522829e804f 0x26a418c80e3008d 0x10c456b82790356)) (q (w 0x17c432286a1073e 0x11e14e8023197a 0x5360eb80771cb1 0xcdc163831906b5) (w 0x1f9412b86d315ae 0x8c32280471222 0x8c3ef8805004e 0x9e01180270e1e)))) (q (q (q (w 0x225c2c281271361 0x1adc261867b049e 0x10dc45385dd1542 0x1b4432284790646) (w 0x49e2bf821c808f 0x1b441a68337008d 0x229c57481270c8a 0x8c0138479024e)) (q (w 0x2e943c74023886e 0x216433986451bc2 0xb9a013c85f1076 0x2e944a940478092) (w 0x211443888771bc2 0x10dc3228027008e 0x86c3a440278046 0x28bc06284a10df2))) (q (q (w 0x11dc07184ed0212 0xdcc6bf8b510b8e 0x254c159840f00da 0x11e21b8841107e) (w 0x28bc024c4a10435 0x38c4528109065e 0xdcc5a88b1108ee 0x1a844a9840f00da)) (q (w 0x8c0d484370c8a 0x1ec456e821a824f 0x394561835517a6 0x61c6f0806d037a) (w 0x6a4515812710da 0x8c322804704be 0x49c13a8027100a 0x9e402880b1002)))))) (q (q (q (q (q (w 0x7840584047809a 0xdbc2a6894f05e6 0x13621b852919d2 0x1be467480490e91) (w 0xacc2e380c5100e 0x13b4084889f1c2e 0x3dc4f787e51012 0x254c1b9847701c6)) (q (w 0x10dc2078d7f00da 0xfc75140498c8a 0x1344038159134e 0x227c03e80c51562) (w 0x1f943e684ed0212 0x11dc07180f713de 0xdcc09c814116d6 0x103c036895316a2))) (q (q (w 0x154414e84370c8a 0x9c02389110092 0x9e402880b0046 0x11e0138cbd101d) (w 0x8c40082a51011 0xd7456a40498da6 0x201c4528ae71736 0x1c2419380531002)) (q (w 0x9c02380230092 0x4cc06088128093 0xc642668085026a 0x1b40ef87e50236) (w 0x17741d6843f1222 0x3b2c38486bd0cf2 0x11c3698ad7066e 0x12401380230c8a)))) (q (q (q (w 0x2ec44074027900a 0x9c011845907f2 0x12613b89ee808f 0x23b2026c493065d) (w 0xfe4420840f18ae 0xcba042c02308b2 0x1eac2498b3b168e 0x4243bd801b0942)) (q (w 0xd9423b80e311ea 0x2acc62b8d7f06e6 0x1914350840f12a6 0x2c6011806d086e) (w 0x6dc4b48ad11c89 0x393c03384f301ca 0x10dc3228b51063e 0x11641fc852d00da))) (q (q (w 0x2c440540678046 0x11e0138047010a 0x5043f2807f0f99 0x81c4008067027a) (w 0x2b5c18981710b5e 0x8c322845907f2 0x1e72023c047004e 0x11641fc8e1504ee)) (q (w 0x9c023826b0046 0x1b541af4027900a 0x42406089ea808f 0x8c4b4806d06ca) (w 0x15cc1b9832301c6 0xc2a011c645004e 0x1b2407c8bdf0a56 0x10dc3228bb90996))))) (q (q (q (q (w 0x13dc27a83ad101e 0x1b2423440278046 0x13dc27a83ad1772 0x9e013880f0046) (w 0x20240498c53100d 0xbf434380bd0cf6 0x242c0e6813305aa 0x45c04680c113e6)) (q (w 0x340378a8500aa 0x15612a840f0d42 0x29fc0498209144d 0x201c4f980a50b2e) (w 0x1a841298ac9022e 0x5409c88eb04be 0x88c3e680811016 0x13544008ba1004e))) (q (q (w 0x8c27b84f5075a 0x1541c5880880cf 0x73402182fd0d0e 0x19c060889f1216) (w 0x103c12a80810a0e 0x88c09c880b0f9a 0xeb421b864511d6 0x2e8401384f709ea)) (q (w 0x8c26a84f11002 0x200412f899f0fca 0x8c2788805004e 0xce40e383608087) (w 0x27c11780910c26 0x13c440240558082 0x15423540678046 0x1b4c12b8b290102)))) (q (q (q (w 0x2e843f287cd0846 0x135402180671222 0x8c27b84f5075a 0x65c6654043804e) (w 0x204482811713e6 0x45c0258cca80ab 0x9540408145013e 0x2e8428587dd07fa)) (q (w 0x24643fa88eb113e 0x13dc27a83ad09aa 0x12e13c82c70046 0x1f34475889f00a9) (w 0x12c09c81410fca 0x24441638279066e 0x8c27b84f5075a 0x13c44028043004e))) (q (q (w 0x27cc018404b8046 0x1b4c1ad80671522 0x12c163833704ae 0x325a018c0270086) (w 0x1f943e680dd11d6 0x4e409e81410132 0xeb426a880b1232 0x9c01184f709ea)) (q (w 0x36a2021c031059a 0x1dec54a83c91df2 0x128425683f30182 0x4e4285850907fa) (w 0x10c12b86d311e2 0x13d41d6802709aa 0xc4166802309ee 0x9e01184f1100a))))))) (q (q (q (q (q (q (w 0x103c6bf86870b1d 0x30bc3fa4031839a 0x267448c80cb10ee 0x4f4736880e8087) (w 0x322c09940438086 0x2024294854d05e6 0x94c51780d50062 0x24b2018c40f086e)) (q (w 0xc44038aab0d0a 0x2ca428383650946 0x2464559808111d6 0x1f343f2840f12a6) (w 0x2e8402189111016 0xebc26a864500da 0x8c27b84f5075a 0x23ac3414031804e))) (q (q (w 0x3f544078b830fca 0x1164018898707f2 0x13dc27a83ad09aa 0x203a018c0270046) (w 0x13dc27a83ad1772 0x2b5440340438046 0x31425082530086 0xc7c03185090182)) (q (w 0x13d427b84d5133a 0x10e01380310046 0x10404d807519d9 0x9642358081099a) (w 0x4f43e687e50846 0xfe2025c3ad0272 0x10c06084a104a6 0x2e84025899d0a12)))) (q (q (q (w 0x13dc26a84590062 0x2014013802309ea 0x2462011c02309e2 0x3d8c48540279712) (w 0x24243f24031919a 0x3b6c2fe4043901e 0xcac10c86aa8097 0xc9c351804a80ab)) (q (w 0x19e2e180ba8097 0x19a03aca4b0652 0x2c6c0f640678d46 0x19e03a80670bfa) (w 0x1d7a042c1971519 0x2e8c4c540918e0a 0xddc507409384ba 0x36b204cce410b9a))) (q (q (w 0xa12058c5cb046e 0x328a06ac2831eca 0x55c03b877106d6 0x2b7471e89010f66) (w 0x75c1308e5905ee 0x3e625184a90cce 0xeb208dc4e901e5 0x183c31685e10042)) (q (w 0x2a943bb40218c2a 0x38450341278706 0x15ec2a440e192c6 0x59e2c3865c8267) (w 0x63e4358c2b108d 0x11ec5cc802f01c1 0x38631f801f086e 0x4ac20f41a18942))))) (q (q (q (q (w 0x4ae6a48a350dba 0x19c405985750759 0x5047ca40b38dba 0x1f6420880788353) (w 0x198a03cc63f1ac2 0x6ae37283df05a6 0x865fc85ab0041 0x61c12f8a290509)) (q (w 0xb2419a8600836f 0x18c433b85b903c6 0x71e36d869b0d3e 0x6de40481b71001) (w 0x11cc1b2899b189d 0x11ec2508b99113e 0x2e64060801f036e 0x33620dbc4a101c2))) (q (q (w 0xbc0db82d314ce 0x10dc682847308f6 0x6de350863f0942 0x242c0e682fd11a1) (w 0x79617e8a0a83c3 0x31b42ca853f05c1 0x11cc070888b185e 0x3dbc3f5421d803e)) (q (w 0x128410e4223908e 0x2aea10ec681117e 0x1a0445f821d05a6 0x93e2598810843b) (w 0x25f412e813900f1 0x1acc4f98639040e 0x63c30286110bbe 0xdc47d683cb08d6)))) (q (q (q (w 0x14ac0bc888b178a 0x11cc00f8c150dca 0x3c127863f146e 0x3040708c6b005e) (w 0x11ec2508d051732 0x23dc4084079886e 0x3862398d0506da 0x63c367858d1115)) (q (w 0x304127807901c2 0x7c250847b1732 0x18c47bd86b880f3 0x1af2070c8dd056a) (w 0xdf471d41799a12 0x299c596418f86ee 0x11ec25883650356 0xb4c31f801f08e6))) (q (q (w 0x6dc10e84a100f2 0x1d4a03cc80d100a 0x3a0dbc245058e 0x82103c89f19d2) (w 0x741b540218cea 0x16ec561810a843b 0xc24644812e849f 0x2c0a28fd300fa)) (q (w 0x334142400b81b6 0x210a03ec36b043a 0x4b206dc0390172 0x3772096c4eb09de) (w 0xb4c4e4412f858e 0x203212cc63f0dce 0xefc23941a18342 0x34f429084b9075a)))))) (q (q (q (q (q (w 0x11f437381a10292 0x1e603c84a1101a 0x45a0d0c6e9083d 0x2141ad400d801a) (w 0x1d12042c2c7056a 0x6f208bc2f705fa 0xfc1cd427596be 0x27c1178cd084f3)) (q (w 0x3a7c10082030082 0x10940a58a3306c2 0x29ac09640418dd2 0x4b4059409f921e) (w 0x377a059c4790982 0x82c0de420185ee 0x3d3457341838306 0x11ec406420381ca))) (q (q (w 0xa2e00f8a6c845f 0x203c4088b21100d 0x18fc1698a671806 0x300c533828b1016) (w 0x8bc03c863f05a6 0x12c4406428b901a 0x255c4f6428b8516 0x1f04229429f8c7e)) (q (w 0xa7c07181090182 0x202c21b840f00da 0x8bc406828b053f 0x20341698c368517) (w 0x18fc1698a66854b 0x96421c88608567 0x216a159c80f0566 0xa9425882b304b2)))) (q (q (q (w 0x203403c822f0516 0xaa444c831a84b3 0x196c12f81870976 0x18fc3e486db1076) (w 0xa9600f8859086e 0x380c260812d1239 0xa9621b82a51512 0x1b9c0dc89a11dd5)) (q (w 0x13bc263812c8373 0x6e640681b90567 0x6e43018a9b0fd5 0x2d741598d050986) (w 0x1e4152880f100a 0x964406828b045e 0x215c60b88ae8373 0x196c373885b10c2))) (q (q (w 0x18fc03c81b90b1a 0x7c12c828b045e 0xa2c4024079901a 0x234c1a3851e8373) (w 0x126427886cd08da 0x8bc03c81b9003e 0x1f2441e4079901a 0x269403c41b990d2)) (q (w 0x6b40e9422f901a 0x7c40441ad8396 0x201c0c389a684b3 0x1e4406858304b2) (w 0x2434400428b845e 0x20342c1822f08f6 0x1b94445828b00f2 0x44a03cc80d00f2))))) (q (q (q (q (w 0x2f4506422f858e 0x170c24489f48517 0x179c1c642a586f2 0x67c78c856d03ba) (w 0x776294857b0c96 0x2bea159c0cb1f95 0xace1598c3902ae 0xae625384af074a)) (q (w 0x137425184a90441 0x138c50942218cce 0xacc0a142bf8b92 0x73419642b382f6) (w 0x221461d80cd1216 0xb563ac87650d6a 0x138444286b51b49 0x14046758dc285c3))) (q (q (w 0x28e453a83a485cf 0xba6076890b01e2 0xbf4076825f1e9d 0x4ce29481328613) (w 0x15ec2b6430b8b2a 0xc4218dc529033e 0x1b7c18e84cf036e 0xc8e7b98b0e836f)) (q (w 0xcbe443834113c1 0x21e2db85b9010d 0x5bc0158d3913a9 0x177457f402b826e) (w 0x1b1433985190d6e 0x14ac37f81e28663 0x350c2ef8cc511be 0x34647b9899115fe)))) (q (q (q (w 0x2ee436286730c8e 0x1c444de8afe8667 0xcc4199833b0d62 0x93444343318c8e) (w 0x36e06d887a8667 0x74c2a4824d0b79 0x1fcc27c87fa866b 0x13e440543418fea)) (q (w 0x1e4401834784b2 0xd364028811101a 0x2e742078cb11261 0x3f6c4204355881e) (w 0x1e4406880306aa 0x1bd44568d4486ab 0xd7e14e88d486bb 0xd54406840f06b9))) (q (q (w 0x2634070435d869a 0xcdc16486f506be 0x1b0c401863b003e 0xd541ae886d147a) (w 0x1e4406834d003e 0x156a1aac7e5027a 0xd7600f885906f2 0xb2437a896d01c1)) (q (w 0x1b0c31d801f066e 0x4e43d340e1901a 0xd7441d82c901c2 0x200c1aa87ef0196) (w 0x3861a6880d00f2 0x21da1a6cd75101d 0x1f94070834d1222 0x1bcc20140e1900a))))))))) (q (q (q (q (q (q (q (q (w 0xf4c07580e71872 0xd5603c8802869b 0x211a1aec2d31df9 0x135465385e9040a) (w 0x29641a7851b1a7a 0x7c0fd87a3107e 0x11fc77e84c1115e 0x38427e880f06aa)) (q (w 0xe44204205901a 0x816070880f040a 0x81610289a11001 0x8121a7c4fd1991) (w 0x816070880d15ee 0x7ee0fd80b90fd5 0x161c3f88eeb1279 0xb4c5f786630ff6))) (q (q (w 0x1b9c00f87f309fa 0x2bdc3f58fdd08fe 0x7ec3fc801f0fe6 0x1fd440680790fda) (w 0x1f3a070c20501c2 0x22bc18e84cf1d2e 0x204440184f9101e 0x203a0fdc25905a6)) (q (w 0x203407081fb185e 0x96440641fb80f2 0x20ec27c8222840b 0x163432e42239fba) (w 0x189411182c9038e 0xc7426786db18de 0x384407811d003e 0x20340fd80791006)))) (q (q (q (w 0x1e8a0e3c80b040a 0x11fc1a78eb514b2 0x47401c880f1dfa 0x20340e3880f01c2) (w 0x19fc100890a823b 0x103c5a684d909be 0x71e52186671b62 0x63c5f6876f04b5)) (q (w 0x103c5a684d91722 0x20120e3c1c71486 0x4741aa82051a4a 0xc5419c89f2823b) (w 0x13546bc87cd12fe 0xb4c1bc8e2d1652 0x38412c8079081e 0x92203cc355101a))) (q (q (w 0x200440887cd0d9e 0x1e44ac89190282 0x3841aa811d04b2 0x202c402880d05a6) (w 0x22dc0c787c480f3 0x103c2e3866709b2 0x386c102411d86fa 0x1e6402807906aa)) (q (w 0x142c628817b0835 0x1e603c880a83f7 0x3eb2100c5870cc5 0x27243148a61005e) (w 0x52437382d30a42 0xb4c10084c308fe 0x38403c847f0dce 0x378c10240e1901a))))) (q (q (q (q (w 0x2002070c0e106aa 0x384406807915ee 0xde44af880480f3 0x1904165865c81c3) (w 0xb4c5df88108403 0x3352111c80d00f2 0x92626e84db1572 0x20041aa80e10409)) (q (w 0x203403c83df0402 0x1e440686e50446 0x80623f81aa81c3 0x3860708079101a) (w 0x2c32010c02117f1 0x18ec6c08d010bba 0x3f7440042239772 0x9661aa80e1040a))) (q (q (w 0x18c474f834516e1 0x29dc0be82bb056a 0x4e408580e3100e 0x190416483ed145a) (w 0xd54070806d04b2 0x81403c880d0dae 0x199c72081fa84b7 0x1f920fdc4dd101e)) (q (w 0x7ec09c813d128a 0x38412c8079101a 0x7ee102825b06aa 0x96412dcaf71009) (w 0x201a0fdc80d03f6 0x2e7c1ab42bb87da 0xadc07182710216 0x1b941648af1056a)))) (q (q (q (w 0x29dc0be8641053a 0x96403681fb0576 0x384102880d00f2 0x30e43b5407986aa) (w 0x7ee10a855e81c3 0x272c2ee860d0675 0x189c4588662840b 0xc9410342159842)) (q (w 0xe141c5846704a6 0x15ec294819b0ae2 0x133c79688090c92 0x1fc20cdc80f0fca) (w 0x32c0cd886905de 0xa0c32884810182 0x1f920cdc07904be 0x2522103c43711ce))) (q (q (w 0x81c43b8ab30206 0x270422883650942 0x31ba103c0c1086e 0x3046a088530452) (w 0x11446f2885e8453 0x10dc06080cb040e 0x97c141819b0452 0x19c51789188337)) (q (w 0x21b44398707081e 0x10dc060845506ca 0x4c40a28086840f 0x1a4c31c80bd026a) (w 0x19242bd85290a92 0xc742678ce9040e 0x1bac060829d0fca 0x32c21b80790ca2)))))) (q (q (q (q (q (w 0x31240334087900a 0x28bc22a891906ca 0x215c3f8840f099e 0x32c043886510d6) (w 0x1e432886eb0182 0x53c12f8283086e 0x3862033c8031272 0x53c3fd882b0616)) (q (w 0x81a043c6811272 0x97c141887317fa 0x32846558134817b 0x152c2a4844706da) (w 0x19242bd85290516 0x2f442c4135886e 0x53c14e8087026a 0x97c14180c11272))) (q (q (w 0x268432884810d02 0xcac706413580f2 0x1d405d8acb028b 0x81e432886b10ae) (w 0xa0c49c8019026a 0x14a4531413584be 0x10dc05e82598af6 0x2b2c02e8da6817b)) (q (w 0x2f442788551566 0x24e40a787af06ca 0x2f612f82830182 0x212442c843704b1) (w 0x21c25e8fd5017a 0x97c14180c10f5e 0x24e40a781351342 0x66c10380670336)))) (q (q (q (w 0x24e4141801900ce 0x39c442f406784be 0x10f4228887710fe 0xfc6868463085a) (w 0x120415482111b3e 0x116400980ed1b96 0x64328852d00ce 0xa0c06280c11272)) (q (w 0x215a043c07904be 0x64033886b0366 0x21c12f82831272 0x1bcc13c82a880cf) (w 0xcac3a28ac30b76 0x97c03a840f0176 0x644058811017b 0x97c14180c51272))) (q (q (w 0x11546a58136826b 0x1e045bb402b8056 0x12a425183030a6a 0x97c4558e190cce) (w 0x57409a419b9272 0xaa09ac0671272 0xc74015c4cf086e 0x2cbc775885f1582)) (q (w 0x216c43088590fde 0x32c0438067026a 0x1e412f82830182 0x5403a814480cf) (w 0x230a043c80b0176 0x7bc0434135827a 0x2f2043c25f050a 0x314066840f0642))))) (q (q (q (q (w 0x21e04380bd9016 0x346a0a2cb251431 0x16ec15481b3807e 0x1d143b786f31586) (w 0x20140438810840f 0x7640c98d6a810f 0x1d6c37883050e72 0x7bc6f985b101ca)) (q (w 0x4fe732813e8327 0x199c17b83c7022e 0x7bc09a819303b3 0x97c6ce82851ab2) (w 0x2f604380bd04b3 0xcf410c820d1b59 0x2f443c840f0176 0x4fe09f8744817b))) (q (q (w 0x3a0c78885991171 0x2c6402a8b1b091e 0x97c0c982f5027e 0x35640f781d903de) (w 0x97c50c8d9d050a 0xae0158ac080ab 0x263c15484b70285 0x76c09f8ac30e52)) (q (w 0x199c17b83c7022e 0x3bac015885f1596 0x30406680cb0fde 0x216c430885900aa) (w 0x97c043852d017a 0x9a015c2f300f2 0xac03340278956 0x170c72f8bd28057)))) (q (q (q (w 0x640c6840f00ea 0x97c14180c51272 0x444561871e80ab 0xca417184d9114a) (w 0x24e400c866f0112 0x97c14180c50196 0x15602a880a80cf 0xc840f68a1d0ebd)) (q (w 0x71c20780750b86 0x4d203ac25f031a 0x17645c440878196 0x2b0c7278b90817b) (w 0x15403a880a8223 0x7c411840559022 0xa0c00c80c517a6 0x3ba03ac25f1272))) (q (q (w 0x23446ac85250cda 0x100420485f90b52 0xc450e81ed0482 0x1bdc3a68745130a) (w 0x170c525825f031a 0x165c03e8c4881df 0x199c52b81431cce 0x1dbc10980ef1342)) (q (w 0x292c3a4872b0e8a 0x181c12f818d0b86 0x261412f818d0e8a 0x3e6a077c5c31496) (w 0x1d4077819383d2 0x21842e1818d1496 0xac12f805510b6 0xe6c01b80f28057))))))) (q (q (q (q (q (q (w 0x262c2dd84dd0212 0x1c54207828304c6 0x1d61208ebc80ab 0x16ec7278ab30282) (w 0x20743bf8055018a 0x1bdc6d2874d11f2 0x1563a287490e96 0x14d409482410bfd)) (q (w 0x1d3c2078ca50e2e 0x21c20e3c6f10eee 0x4c26e8845045e 0x71c6d341d980f2) (w 0xa0c06282810032 0x188c6c1843483e3 0x8360b0872f0a4e 0x188c1208d8316b1))) (q (q (w 0xd9c29a85330bfe 0x2acc1cd803d0252 0x31410681f100ba 0x98414082830032) (w 0x7c620780550cde 0x8662e484df0d49 0x76471b84a905a9 0x8640f884dd055a)) (q (w 0x7c620780550cde 0x11046d3840d0749 0xa0c06282810032 0x2acc29a8ebe8033) (w 0x199c140801900ba 0x30b426c84df0c36 0x7c42e585d50e1a 0xecc4a441f1881e)))) (q (q (q (w 0x23e41cd83a50206 0x1d8c3bb832d0706 0x86620786f10882 0x1fc43f5864b0635) (w 0x133c517422f8fe6 0x212a13cc80f0463 0x9e4426883903ba 0x14e20eec0cb045e)) (q (w 0xf408581dd0b36 0x76410c805d0736 0x186c30f80cd116e 0x3e6453d8281050e) (w 0x75472f85c10b92 0x75620781f103ae 0x1d243af813d004d 0xe0c3ba872e804f))) (q (q (w 0x8cc03283b302c2 0x7c6207810d1292 0x866032801d1565 0x1d440a080751949) (w 0x1cdc39981f10eea 0x8340b080050e5e 0x8642e485cb081e 0x1d5c3be4005850a)) (q (w 0x39842ff83830482 0x103c7ca82330b32 0x2bba03ac5c90b96 0x7c60848ab3015a) (w 0x1de41208b171949 0x1e7c3bf87830eaa 0x5040f88101015e 0x172c20781c700ea))))) (q (q (q (q (w 0x1d614282190b92 0xde02e80370735 0xb6c47c80750009 0x19bc16b82f505b2) (w 0x75419081d9004e 0x162e5840f006e 0x23e46238dd91949 0xbdc08b8da50ef2)) (q (w 0x172c2e480050cce 0x1620781d50642 0xee439787751949 0x2d3a01bcadf02c2) (w 0x86401b840d0a6a 0x136426f861b050a 0x76401385d50e1a 0x1c14616840f0642))) (q (q (w 0x2a5c3868da4806f 0x1c1401b80758cce 0x103c0ea8321000a 0x17fc3a88240800b) (w 0x393c1dd80690b76 0xde20789490466 0x188c120852f0bfd 0xd9c3bf80ab0eaa)) (q (w 0x40c0a081dd1566 0xb5c75688f9006e 0xc840ec80270cde 0x9ec06280cb081e) (w 0x172c2e081d5000a 0x1c8446840378b92 0x45c6d285bb11f2 0x172401b866705ee)))) (q (q (q (w 0x103c0ea83210b96 0x329201bc005018a 0x137c5c487750772 0xc142ea875b0ec2) (w 0x103c19081d9004e 0xdc616870500ea 0x75419080050196 0x2044015880b081e)) (q (w 0xde02e839a800b 0x136400c407586fa 0x19bc13089d91c82 0x170c72f8b5500aa) (w 0x225200cc40f00ea 0x6438280271b4a 0x103c2e18b551cbe 0xac00288111016))) (q (q (w 0x44448c4005900a 0xc200cc06d063e 0x1822015c0890462 0xca435180c51cbe) (w 0x38c15482a70212 0x1b426a843708ee 0x97c4a98373081e 0x18f40184055802a)) (q (w 0x15473f80890942 0x2acc1b287f30c92 0x15655a80b100da 0x12c5b78ae716d9) (w 0xc74015804b89be 0x2c4207895300aa 0x5400c8139156a 0xc2015c0790026)))))) (q (q (q (q (q (w 0x39fc04484a11efa 0x12043f6831d0096 0x254c32880130056 0x103c0368ab306ca) (w 0x6409c8ab50162 0x144078079002a 0x12e03385808057 0x2e6c0258b35022d)) (q (w 0x6401586670e42 0x2c40368ab3002a 0x2d5c48c4019800a 0x64400402b881e) (w 0x1e40028651035e 0x136426f87988033 0x24644a48e4f0196 0x2c8c025c06d133a))) (q (q (w 0xc84756802680ab 0x69c26a80930506 0x1dec4f7889f08ee 0x10dc26782311686) (w 0xd944a98373081e 0x12c058806d1566 0x15440487cd0c9a 0x4c401804b0282)) (q (w 0x64002880f00f2 0x12e5238656804f 0x22142518da5125a 0x35fc0588ab31cfe) (w 0x199c0368721081e 0x234202ac953198e 0x15426c892d0096 0x199c6bf8721198e)))) (q (q (q (w 0x254c00c829d004e 0x2c40368ab3081e 0xf6c3cc4019800a 0x252472780cb090a) (w 0x254c036899d1232 0x6600c8810804f 0x202a025c03d024d 0x19b43cc40198032)) (q (w 0x254c1bb89d91cfe 0x30b41dc8027027a 0x9e0368ab30b86 0x2b7c13087051201) (w 0xee401384d911a2 0x2acc2e18c2d1cbe 0xddc036840f0b8e 0x472013c81112a6))) (q (q (w 0x290c5a68da505ae 0x171c4a98d4d112a 0x9c408840f1afe 0x1640580050032) (w 0x25a43cb83d50095 0x1fbc267877b06ca 0x267408580c10196 0x1e4560801300da)) (q (w 0x1600288048033 0x37a46d282371ca1 0x2a6c71081cd094e 0x22dc0658a111342) (w 0x9e03686670e42 0x1dc437c81b30375 0x86c346874904fe 0x8dc7288f068097))))) (q (q (q (q (w 0x246426a8b1e80ab 0xc9c0118a990c86 0x1fb2049c0790176 0x2e54049813d185e) (w 0x24e03c80230026 0x124c412823d006d 0x286407680c50552 0x2114429825f0176)) (q (w 0x1e420780230126 0x8c1758a98806f 0xd3201bc079006e 0x32c62d810d00ca) (w 0x1401b880e8127 0x4a422e8386806f 0x31417388028157 0x24644a48967020e))) (q (q (w 0x14011803715ca 0x341c02640af80f2 0x103c12f80bb01da 0xc24174404d8436) (w 0x140473f84a30952 0x2bc4018801009a 0x1e400280230d42 0x8c401404d806e)) (q (w 0x278a058c079015f 0x345c2b180bb8632 0x1a2c31a8271120a 0x67c19b87bd058e) (w 0x2ac40487e50f9a 0x8c48c84d50162 0x1e401b8911000a 0x14405d40ab809a)))) (q (q (q (w 0x9c4139890501f6 0xb1c583819f0c6a 0x1f943e683370f7a 0x13405581411012) (w 0x1401180371222 0x118c6f7403780f2 0x367c11e80f11682 0xaa406680c50422)) (q (w 0x97c50c80ed1b96 0xde01b880a809b 0x1fe2028ca9910e1 0x8c5c340ab96e6) (w 0x2c6002880f00f2 0x97c2c08203040d 0x734510821a8177 0x2c4400a80ba81e3))) (q (q (w 0x20e200ac40f1afe 0x200a00ac01502d2 0x3c400a829d02d2 0x2acc1b280b10346) (w 0x1401184810d42 0x1e401b806d0ca2 0xb940628f32802b 0x18c4ce8ae51982)) (q (w 0xdec0ab8e94806f 0x128c1cd8c3b074a 0x14c428085050952 0x202a058c03700da) (w 0x2df445a4015802a 0x214c03c8023185e 0x252425080231072 0xecc11940bb80f2)))))))) (q (q (q (q (q (q (w 0x103c1bc845f0126 0x3b0405d40939292 0x246426a809310a6 0x1e400a80050046) (w 0x2ac6de8b0a8127 0x140118093027a 0x384c427409380f2 0x1e400280230126)) (q (w 0x1b1c08084628127 0xe6c26b8bc10d5e 0x202c1bc840f19ee 0x1401180931006) (w 0x13b2002c079002a 0x139a00ac00301e6 0x11942008409085e 0x84411e839b0dde))) (q (q (w 0x372c062810312ba 0x50a049ca1901da 0x10044aa40ab8476 0xae454d40bb86ea) (w 0x16002880481e7 0x301c21788b71769 0x23bc377888f08c6 0x40e1bc80ed1b96)) (q (w 0x974310897b14b9 0x4762518aa88223 0x327a093c039101d 0x10843e941698c92) (w 0x6ce23c86e10172 0x361c0d983651891 0x14093880f038f 0x7664b9885283ab)))) (q (q (q (w 0x27b20eac00503aa 0x4244b480e306e6 0x35246c380c106ca 0x776324806d08f2) (w 0x7c606582ff0065 0x34ec1e387e7027d 0x80e33388b7131e 0x1f943e684bf0015)) (q (w 0x31a405283ad001e 0x38c38b890f1766 0x434083805d00ca 0x11e421b89e91f2a) (w 0x165c6fe822e8017 0x3c442f68a1307fa 0x82459385cb0e1a 0x326c3f240a58cce))) (q (q (w 0x5a4404800b0182 0x7c421b84790406 0x1840a1400b9022 0x1d2409f872b14d2) (w 0x2b2c4d081cd1b3a 0x35ba030c667078e 0x367c36c803f00b2 0x31407e895d054e)) (q (w 0x199c1e38061019a 0x13f440889a104be 0x2c9c74188b880b3 0x1ffc1168da51426) (w 0x2a6c0e6859d094e 0x18633380cb1c42 0x50c26a8d9b13ad 0x1d246d2872b110a))))) (q (q (q (q (w 0x31243b441f189fa 0x3c4597836502a6 0x18405281f105ee 0x5a409c8667116e) (w 0x2c02c880913d2 0x204423c843709fa 0x367417e813e8017 0x2c40140599216)) (q (w 0x1fca005c1d5000a 0x236c26184bf11f6 0x32c23c8437096a 0x151a052c99d0182) (w 0x61444840f1839a 0x3f44ae82a70922 0x97c51580f1018a 0x3144ad804a81e3))) (q (q (w 0x1b427681090182 0x4b4403413f886e 0x38c48787e50986 0x22dc0788169027e) (w 0x1b4333802700aa 0x1423c81a3014a 0x200c40881d50016 0x3046a4880e8017)) (q (w 0x102401688fe804f 0x2d545498b190802 0x2f3c3858286805b 0x130c0968146814b) (w 0x35243fc88690fc2 0x104c05280c10196 0x397c5fd819307fa 0x203a096c4790b86)))) (q (q (q (w 0x2874077813f8366 0x3694353414789fa 0x244141861b04c2 0xb40a385c301de) (w 0x200c096802709fa 0x292013c00b000a 0x2e442340a58326 0x51e43f812d8072)) (q (w 0xf62013c005004e 0x3bc6d28b550726 0x22dc44a81cd021a 0x1f441cd41698cce) (w 0x290c45c818f07ae 0x295c2cb86671cce 0x42a0c9c0c50b86 0xf641be83930e2e))) (q (q (w 0x2c2417b8da516aa 0x33406280ef0326 0x22dc521889502d2 0x540b041698cce) (w 0x1c8c3988713002b 0xdf40a182850e4a 0x39ec1ec84130c3e 0x3bc6d2806116aa)) (q (w 0x165c33388b7112a 0x7340b485c314ae 0x104c1be80aa8347 0xbdc6d28b5507b2) (w 0x33406281931612 0x5a407781a300c2 0x22545218667116e 0x1401384fd1022)))))) (q (q (q (q (w 0x6242b040278016 0x287409f406186fa 0x2443e240ab83b2 0x2962e180a481df) (w 0x1846a680ab01dd 0x29427e802d0b86 0x1866a481d8805b 0x51c01680c1101e)) (q (w 0xb6013800b000a 0x12a052c1cd1b49 0x3340628193090a 0x199c45b8055014a) (w 0x1b444a8a431a9a 0x9c01688111c2e 0x2e005800509fa 0x26a013c6d50e39))) (q (q (w 0x2bc005400d801a 0x191c0fb400b80f2 0x1cec7e786f2805b 0x4c0c8887e8137) (w 0x2ae1228994814b 0x28e03c80a31021 0x3adc0a18e6b1371 0x1c9c05d80f30e8a)) (q (w 0x3a0408480e70136 0x26e4ce81e51baa 0xe62051c0a30015 0x39e32b878314fa) (w 0x24c0e040ef8e42 0xdd4200839a8127 0x17ea079cb811b76 0x39c33584090b3a)))) (q (q (q (w 0x3be05d806d01de 0x2a09fc485011d 0x1f4a0a3c0791b7a 0x1f6a0b4c7eb143a) (w 0x9c0c4c7f3143a 0xb4400402782d2 0x13f404980268327 0x24c0c940278d42)) (q (w 0x9e35084fd004e 0x9541ca80931001 0x13f436a80270296 0x2c05180050d42) (w 0x1b40e6809a804f 0x27fc6e688628127 0x1b403c87db1506 0x26c11f87cc8137))) (q (q (w 0x118204dc079004e 0x3bc2178b0912ce 0x6bc4e982f31556 0x1e435084590ca2) (w 0x13f404980c5019a 0x32077c14b0daa 0x12fc3f280810106 0xcdc6c981750f6e)) (w 0x52c40480ef0f16 0x32c06086d50136 0x28c0a380270126 0x3600284fd0016)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16107962421),(3,220453289377796),(5,131948979339317),(6,131948979470389),(8,5755942663878540451868),(9,16979533911),(10,48522460603633246280051659475993796614),(11,255036504203215198506912636946),(12,76472822691390259286319136),(15,2040039),(16,633901773564580930594052374703),(17,17114521721),(18,64986515060305552884154408),(20,136901613223976),(21,74356870952069440016293920),(22,9408920465209780576296),(23,120960776290437),(24,37478840478093174374629396),(25,387342556859727892),(26,56631627087879),(27,4612122915423555756064),(28,16980385847),(32,8892344054611514359953),(33,1134992876527951925),(34,574460400068223070638363279400),(35,77078171670987688715468982),(36,69218936101652164055851060),(37,1393962649320437424546685318499555689692725252),(38,311998672595351474469339570216),(39,554652753611458405849723469864),(40,1035945570361876582),(41,77077913371533558714646569),(42,4686022496002326732808),(44,2535553757755926785545788618604548),(45,10847149437785720930344),(47,56628070391815),(48,1139534410715988054),(49,29139809861637),(51,4685909876875389755445),(53,1117018609252900881),(55,79723788034088),(56,80274080735272),(57,6457112606110146134056),(58,6912868359),(59,33853944789827131569438764),(60,983093),(61,33854018585813373099032620),(62,11953940561512599298098),(66,77380587363622110541037608),(67,572010482681421853),(68,69825297080375),(69,30225174866423560580292629),(71,4169419075903608242180),(72,38387970060724253468491804),(75,27204041026120536417173508),(76,69825901371471),(79,1108011417515778198),(80,1139511322648936488),(81,139654083780661),(82,9371504502325612568631),(84,1139543211975827509),(85,12483698728),(87,17113751638),(88,309515841008832474666114654249),(89,1139543212245655767),(90,9408924972660919164967),(91,127008962437172),(92,16980385975),(93,62128246087721),(94,14942434725583399936070),(95,8523364137141049639047),(99,108309479432200),(103,110621398517234025747955790),(104,12684861492),(105,846777895552704564),(106,37479024936525062947962900),(107,10000425012),(108,66497856856305024539598900),(109,136354542354552),(110,10537312308),(111,10000310324),(112,3689740666393942097924),(115,247615211898102175515302494212),(116,1823988087802535942),(120,2576175521298269070672764925648904),(121,2535581005434256437951321715474440),(124,314474553042857119792132169769),(129,37783101291041364084449333),(130,2068939489489641863547187101761540),(136,9408668240535534362675),(137,69822255308792517060386856),(139,1783494176009527342),(140,125906900672564),(141,84024144933895957916082194),(142,563012082338586711),(145,33853944789819433645621292),(147,15100510263),(148,6509740049),(149,1139543211977138333),(150,139654957113470),(151,1085491217536622632),(153,1062976521021718568),(154,572010482681225236),(159,34155881065300962478047236),(162,38387158345452509347618856),(163,131949717758005),(166,309518863434048459936100737077),(169,118781573913544846685339688),(170,463926289976598566),(173,110621398472192531379150926),(175,463918594536169494),(177,88255274414892394825711620),(178,95118829191208),(179,9445854497301805334568),(180,819740903752515637),(181,90718635196456),(182,125905154768936),(183,127008962027560),(184,125905692565556),(185,125905155432500),(186,9445881510652964077758),(187,1026915284114505769),(188,77380661375804228358357135),(189,1842020079907446816),(193,572013780679335944),(196,1035913685866692661),(197,18740600954530314533961735),(198,572013781216280623),(199,3800434644936837996565),(200,69825901289527),(203,100617059360808),(204,96218475716648),(205,2576175535202539489872269002842130),(206,100616522227752),(207,127005875298344),(208,132506252402848),(210,74357830281905344559308935),(212,6509723665),(213,136905372663848),(214,574473698252265859756737200168),(215,1116994424627699753),(216,4685981960860659916841),(218,968374534258720808),(219,1139543209158090792),(220,9187505488177975296054),(223,309518863470797812551794163720),(225,8892375579258008961064),(226,128104178720808),(227,1139534415212191798),(228,6789194543930004275240),(229,8560118009300832780328),(230,68723436593172),(231,8560118003803140194344),(232,8560118009300832550952),(233,8560118009300698333224),(236,123709420437590),(237,220455974060076),(238,1139537714418999337),(240,309512213530320777191709065236),(242,562979093499682836),(245,968374536742551604),(246,34156213048129349400985616),(249,68727664771117),(250,140204444549172),(253,499956190064197679),(256,136905372737576),(258,633902378027490735708811419831),(261,69825900978223),(262,1360484308933389308519641613150380963592814596),(265,1787959292192882708),(266,77380587629366378151846072),(267,218257756291090),(269,68725651234869),(270,1459221259950268453),(271,12819341489),(272,2576175538829316980256198869073964),(273,9445881522749202899166),(274,8892362092100639424552),(275,9187442423493500772404),(276,77379222412614605457498133),(277,6789194543930003488777),(281,37480279436734660312563740),(286,215423027224516386889220145170),(290,11879702568),(291,8892371076208741384232),(292,4685936918815998140438),(293,8892344056810604716192),(294,11879686184),(295,1787959290783481860),(296,465521071963660290350790377494),(297,8449599697538193670292),(298,11879456808),(299,16174686248),(300,2576118589960732249786884045471764),(301,16711606368),(306,571990141984759834),(307,20771479598993610828204317588674912284),(308,14647106630235101306901),(309,12282388532),(310,12550823988),(311,12013690932),(314,277316099921608229407858753544),(315,1031425481684066356),(324,1946337297),(326,103916265185332),(327,16711622708),(328,103914923008052),(329,846777896962129972),(330,846777896961998900),(331,828760198978109492),(332,846774597487591476),(333,846777896022474804),(335,9187559531379610624041),(338,55617339782629799469310039),(343,103365100068916),(344,8560329705974398378119),(345,1012721999406571729991990845456),(350,1108011414696673332),(351,572025879736803407),(352,1139543211641331764),(353,101717106917416),(354,136901614297140),(355,12416639016),(358,12415565864),(359,14610393316862055637047),(360,1031425481684394036),(361,16711622696),(367,139100570230836),(368,38388006868658302424105004),(374,1153058409375260724),(376,6778568709),(384,563012082002665501),(385,37782953708079925550268453),(387,12685107252),(389,1040457419010711592),(390,55528894357545),(391,9335174029560945811508),(392,9445872508950931685533),(393,12684992564),(395,77380624540868916965449749),(399,2751725590),(401,9445881522749001154748),(407,631415918003112234862741979281),(408,140204713058487),(409,140200551784488),(410,41875550220003123967808211619362701352),(415,139650796011693),(416,76775645018598015891071004),(417,105015642824756),(419,1121528257134207063),(420,3726485526409218695188),(421,563009331076177940),(424,9445872501804441993404),(430,139104932864040),(447,572025879065714767),(448,572013784035155975),(458,9445881484261396316200),(463,141295700902000),(466,224306412503116),(468,9445881516150925041704),(478,7969660041314437996604),(480,9298167940976811319452),(481,53332421566486),(482,7895909093815544946774),(483,572024226576769071),(488,572025878931587117),(491,69827377635407),(492,56629546967087),(494,38388006963242143553609783),(495,136905372803112),(497,16980090932),(498,851271047671849061),(499,42540285934638239735802494555430191254),(503,1085494519158989007),(508,1026874047126208553),(509,4686035973815725793288),(511,4612077863484497764393),(514,572024229395554336),(522,9408979020804251197623),(523,33853465129440271045066768),(527,1153054010859249824),(531,508966685840384041),(533,463924643527835657),(541,8560320698770512724020),(546,38388006873148707509223452),(549,70126147123818736689381428),(557,101166076895284),(561,67625804152854),(567,1031427681042202664),(569,136903963369668),(570,16980574295),(579,53882311630898),(581,3542193739803633352731),(586,29139004432392),(587,846777896961876020),(590,490925348289355796),(591,139104395952301),(594,126449676116009),(597,53331481591837),(602,123709756727444),(606,120411020042388),(610,31133308234818612279812137),(612,9076883578784056729640),(616,139104395829405),(627,4649011904371877331020),(628,56631425687559),(630,3556950021),(637,1144037465621504206),(639,68726255132717),(648,9445840983751056064552),(650,56630687858729),(654,1107986125191168052),(659,213861857525859),(667,4058747614811174461495),(669,8560329651539981877303),(670,55529901105197),(672,1148557009911996468),(674,140754200363191),(679,8892393618947298459688),(690,47832447131655),(691,108309479432262),(692,311994743623349229471994052612),(693,74357719601440902301278263),(695,125358822285364),(700,1031443075682246804),(701,128108608659496),(702,4686036006805437079607),(703,132506789404712),(706,132506789388328),(707,136904835899432),(708,8449577163045234466868),(710,1080992019110461481),(712,1117024664621465641),(713,8560320698773867495464),(723,5172638438419049904430585555902612),(726,118208036864052),(733,26642366473),(745,311994743918447590107106361362),(748,69827377602630),(756,572019281996005463),(772,17531453724441157293981700),(773,636374026570292702559656329352),(779,563009329264042005),(780,9445588753034395418664),(807,13429734148748914237484),(809,56630687965263),(811,3689754181594427990020),(812,123709487816756),(815,68914527674210739202826327),(830,9076816018191838306356),(837,9408884439713377083432),(842,572025875709927444),(844,572013784303329327),(854,572025878663061533),(858,69827377741871),(862,1153061708313116862),(863,38387527302855832113430532),(869,53332153065504),(876,14905541237433698803765),(886,213856219611140),(887,47834259308599),(889,218254266122244),(892,222652312633348),(893,3318039),(894,1751951388109856789),(896,454917444944371744),(897,74357129229057801099329671),(899,6510116881),(900,1148550411634589886),(902,572024230469304367),(903,1148550411030290484),(907,3173083187703512612868),(908,1153060608666992819),(912,563017031214538760),(917,3318049),(918,3350817),(921,3252517),(927,3350823),(928,216057927548972),(929,213861052039244),(930,217707194990636),(931,216060075294796),(932,222105241501740),(933,224854020571180),(939,3350833),(942,59380540940324),(943,4575067281746162974748),(947,314474552378742799696000426038),(952,3318085),(959,222657145061452),(960,1787978535861379090),(961,217709342736460),(962,1801492083522560018),(963,3320801288466613714948),(964,218259904036963),(966,216060880781411),(968,9445579743086362615860),(969,53332622827552),(970,2576175538829280073252304631316526),(971,5369266217),(973,1002769818758124531896023425045),(976,3318111),(978,3285359),(980,72541305133054627532251223),(987,9445881510652964102334),(991,140204444418100),(994,18135842856281025699545094),(995,1044961022799544429),(1012,3173159765939943784452),(1022,9076653868811560468520),(1034,33549831559837081724575750),(1035,1121499673590530100),(1036,1121496923536261172),(1039,140200014692404),(1041,828760199582089268),(1044,139100503048244),(1046,1044961019980455988),(1047,15053106167432971141196),(1048,139100503179316),(1050,1044961018638082147),(1051,9445746380121402744872),(1088,56631157776466),(1089,77077913376038259933241399),(1090,69827377741886),(1091,17114325164),(1092,59380405968901),(1094,103366375276596),(1095,56631157776406),(1097,9445881484810078265396),(1098,572025879736934462),(1101,68916889231285581740482612),(1102,136905708412968),(1103,10537312390),(1104,563000534983155732),(1105,103366375145524),(1106,34088551882774),(1108,2555863417153749640113457493278761),(1109,69827377725500),(1113,314474552710833739215743172652),(1115,563017031214342189),(1116,3542202753600629358668),(1117,633898146602546530435076145214),(1118,140204712886324),(1119,141295700902008),(1120,4685981958111478079510),(1124,1112492474402766900),(1125,136905372663991),(1126,30240126828564),(1127,9445872508951536042172),(1128,3320765255823988736044),(1131,103366442246196),(1132,10000318516),(1136,55528894136325),(1137,140754468184116),(1138,9445872497405791338684),(1140,77078356160944771928588340),(1141,14832746653),(1143,463925193283657781),(1145,1148557009912398008),(1148,69825498669118),(1150,534853572366017588019130744884),(1152,454896551270432809),(1155,33854018585810625662386222),(1157,32989040254996),(1161,1112492474402897972),(1162,55617081744406991669878824),(1163,572010484829143110),(1164,62128917299232),(1165,1139543212379906212),(1170,3320765255821304053764),(1171,2140029502323630850052),(1173,51133398310982),(1175,55616048501530842670792756),(1177,8264807945942893772852),(1178,563012082606932016),(1180,32989040255012),(1183,9408875429213506895924),(1184,47833453879334),(1185,1107989424463314984),(1187,1153025970023956541),(1188,62128917282848),(1190,136904768676024),(1192,62128917102600),(1193,62128917102633),(1194,5369282601),(1198,30240126844950),(1199,572010484829044791),(1200,72542264363739312596639814),(1202,1148557009375502524),(1203,14362787863),(1204,4698177577),(1205,38085258954455229361668140),(1207,68727664648261),(1208,38085775508339036284182582),(1210,1139511872741081140),(1211,18777313049618029261631753796550967300),(1213,1148519072331612183),(1214,9408924948467973193888),(1216,1085491217536647220),(1217,1031442524449833012),(1218,60480052191239),(1220,1139547610493452340),(1223,3691249671),(1225,1153061699252314167),(1227,631425893670518148126872502461),(1228,1044961022799282309),(1230,2751725588),(1231,68723033915421),(1232,68723168157725),(1235,55528894308390),(1237,584376917884796147473044504628),(1239,136904298913844),(1241,140200014569524),(1242,1130504672546816052),(1243,1139528916379344948),(1244,3221561382),(1245,63474066329025932306391076),(1247,1108011414695870504),(1248,118761685811348),(1249,9445881507351677247540),(1250,1135039063399112893),(1251,91820294217736),(1252,1153058410315129016),(1254,495452589698629654),(1255,1139543209225363508),(1256,1085494519158644788),(1259,7583875089),(1261,828752501322965044),(1262,968374536339898420),(1263,14362534021),(1267,990910679371456564),(1275,69827377618952),(1276,9445746376822331130013),(1277,9076694401758298259591),(1280,38387490413869084560539692),(1281,56631157776422),(1282,1139547610292166804),(1284,572019281996062758),(1289,69827377872990),(1290,1148543811342204968),(1291,572025879736918045),(1292,3763527634444456624148),(1293,43985028784149),(1294,3557007377),(1295,8560329651541592694839),(1297,4686035960620042592264),(1298,309515234996215998633901981700),(1301,29140413915141),(1302,1139543209225412768),(1304,572013783363805225),(1308,224853684822022),(1309,9445872513900143747260),(1310,1080981565830127687),(1311,9076843046387410083975),(1312,1130506872912248884),(1313,572025879736934494),(1317,69826370822199),(1318,633902378359595159087924838572),(1319,69827377856604),(1320,8892371100950437871782),(1321,68726725288027),(1322,1153054008040226868),(1323,572025879736991852),(1324,1139547610292166844),(1325,9408947487359112798260),(1326,56630687973398),(1327,60480052453414),(1332,37936842579973),(1335,62129655119889),(1336,1148550411634647254),(1339,56631627538470),(1340,1153060608666992763),(1341,3557064723),(1344,314474552969038610054706028588),(1347,4990062092083231730159888158613556),(1349,1967626491485306554722645574828038),(1350,16980091054),(1355,69827377872958),(1358,572019281996038231),(1359,62128917159965),(1362,216057591799814),(1363,563009333156831302),(1366,8117233995004431229007),(1368,6383294111765480226956),(1369,62128917086216),(1370,572010482681323549),(1371,490921499461754888),(1373,140754200223928),(1374,31131979875570177766735876),(1377,218256749289476),(1379,4685981958111746252841),(1380,7564011834922329342097),(1381,572025875844210733),(1382,572025879736737840),(1383,1085494519158571117),(1384,22542136090629),(1385,495452590638030889),(1386,37782658343973372821651460),(1388,74357719596934553157623974),(1389,1085491220020134033),(1390,110016861775403971802210345),(1392,9371765713852779126825),(1393,4612104896077780860957),(1394,68725986926624),(1395,4161200147),(1397,572010485097168925),(1400,12818825270),(1401,828752501322186803),(1402,140754200305847),(1403,16711950519),(1404,1153060608063275196),(1405,68723033800733),(1407,16980353230),(1408,56628540153892),(1409,463924642386993193),(1410,3221561380),(1412,68725852823612),(1417,222653050953734),(1425,10469777441),(1427,69827176046639),(1428,10805813264),(1429,968374535333232772),(1431,572025879736918076),(1432,2250764014361342476316),(1433,37782916774036839080493084),(1436,56631426277455),(1438,508963389520404559),(1439,34088820334614),(1440,2617507847),(1442,609131486839280785672988925960),(1444,68725651234845),(1448,74357129229057795259965472),(1449,999917878961684551),(1453,1026939476390346884),(1455,4132331908230449299472),(1456,486444287844851717),(1457,314470621930798349222781698064),(1460,9445872508951535780027),(1466,74357129233564152391712914),(1468,995365343147515936),(1469,33539064520726),(1471,2662705),(1472,68726255362056),(1473,68725987065885),(1474,563017030543646797),(1475,16980295801),(1476,1824027674583752780),(1477,14610393316862055415837),(1478,123705594921012),(1480,1783495277937418316),(1481,105785695184723516353790014),(1482,1139528365683712054),(1483,96114288681857373186736174),(1488,6510329873),(1491,136904097587406),(1493,9445818436615929045137),(1494,68726725247067),(1495,1459221260285812740),(1501,572024229798363183),(1502,9445818437715373588520),(1503,1148554810351878184),(1504,218259971039241),(1505,68726255534157),(1507,56631359037508),(1508,109406776229896),(1509,463924644199129120),(1510,504463087085592613),(1511,29140346839060),(1512,463924641380319239),(1513,255033179546539802133392408580),(1515,1135030266232430748),(1516,851249056298344516),(1517,9408924972111030304974),(1525,132506252427473),(1535,140203907670193),(1544,55617339782629798798172247),(1546,1121531563320582360),(1547,572025879736918108),(1557,454893802491289620),(1559,17114833053),(1563,139104932782264),(1567,9445579744736166781073),(1568,56630687957000),(1570,1148555360644874430),(1571,572025878663061566),(1572,7583858705),(1573,140204444491960),(1579,68725986951197),(1580,139104396026033),(1581,53329870954518),(1584,9445881521099398504670),(1585,441397847553171511),(1599,118761350340756),(1603,9076798002144061571207),(1606,4686035998008270356532),(1607,9335137996365948010660),(1614,9445746397715199426717),(1621,1135039063399170237),(1626,140754468692125),(1631,9335137989766260457629),(1634,1148557009375502556),(1638,139104395952302),(1644,9371972933319761895556),(1647,2535603286540910613948541442342918),(1648,563017030140936269),(1650,38386715538020300621275180),(1655,118478530806414892184436742),(1657,563017031214538822),(1661,572025874367619093),(1662,423386197889835030),(1665,563017029805056045),(1666,136904097628375),(1667,563000534513369133),(1669,572025878663061551),(1672,1040432681274720431),(1677,1459221259547115524),(1678,3320801288470640820242),(1681,140204444410040),(1683,572025879535558743),(1686,1819487788119474205),(1687,51682885427238),(1689,8302039254647551828116),(1692,138003474841748),(1693,30240126795781),(1695,572010485164728352),(1702,572013781216305193),(1705,55530907574277),(1708,454892702778163205),(1709,56627600588807),(1711,314474553005990655443782287404),(1713,77380587534779238755827844),(1714,463926292795285545),(1716,6912925715),(1718,60480052543575),(1721,47832446959624),(1722,68727060832285),(1725,4612194980717128024093),(1726,9298194909239939096598),(1727,563012081197359145),(1732,999917878961823879),(1733,999917878961578119),(1734,21104030014087648602418576122127507497),(1736,38386900045993434027507756),(1746,283758665985802284),(1748,12685000756),(1756,38388006882153158119112748),(1757,3542193746400837730332),(1758,8322490455),(1759,572024230469533775),(1761,1783478785128718412),(1764,9076870067985173766183),(1765,47832917008437),(1766,454892702644117512),(1770,47832447131668),(1773,463901001410486280),(1785,37478951158555966760517654),(1786,255033179546553311831286497284),(1787,4827785482278566801817606686490711),(1791,391851654649405462),(1794,55531914371117),(1796,572013783833829438),(1801,1080932088410931287),(1802,12416639028),(1804,69827377856572),(1809,53328260268040),(1810,60480052510807),(1811,56631157776435),(1812,55531914207237),(1816,255033179546553315131432206357),(1818,1085498367180677229),(1820,855785096552194183),(1822,68723436593188),(1823,14647174208971610841094),(1824,572024229798355023),(1825,2545884884747247853574),(1829,69825901322327),(1830,12282208308),(1831,53331481591816),(1834,68726725271643),(1836,68726724976693),(1841,47832446869511),(1842,30829748429675369062522886),(1843,563017031214809165),(1853,56631426015279),(1856,47831507435527),(1858,15089900570890291265540),(1860,307037845162435875881644769284),(1862,88859811120683203371794438),(1865,68726724984891),(1869,441397847553171506),(1871,12819292332),(1872,9076626847213796294806),(1877,436896996302069777),(1878,69825297096763),(1890,238715522013962260),(1892,9445881521099398504638),(1894,2662693),(1897,1085497268072390852),(1902,69827377356839),(1903,237713202851774116047855476780),(1906,141304357847136),(1909,10805313564),(1913,123160269340877),(1918,139104932864184),(1924,51132458631176),(1925,9076870067983295496291),(1929,69825095983126),(1931,88255274419400942389723140),(1939,47832447057940),(1946,572024230469533743),(1954,571987392802971689),(1991,12214525975),(1995,1085498917339742412),(1998,53329065648150),(2001,122601385541654),(2012,56630687752230),(2016,454896551404675113),(2026,125908712800453),(2027,633901773564576422044139577501),(2030,56630687752233),(2038,436896996301971476),(2040,90716957892709),(2041,609123930094064865856539369559),(2042,53329871052829)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4088899f0f95 0x2002013c7d3058e 0x2c0a3800d0206 0x9541ca800509fa) (w 0x28c36a80270296 0x1427e81470206 0x2c006837913ae 0xb607f80e0804f)) (q (w 0x17d410d801714bd 0x2a9c49588b70be6 0x102426284e70cd2 0x9c28a80bb12aa) (w 0x51c00683791ad2 0x13f400580a30d42 0x2e44204005800a 0x14405400b8072))) (q (q (w 0x367a280f0800b 0x3694442807b152d 0x50c2058396802f 0x1ed456e402792de) (w 0x15941ff8a390436 0x60466f407b9baa 0x2c140de827f04fa 0x1b435a8b2709c6)) (q (w 0x1eca040c667018a 0x396456e83bb0f36 0x1ec036804b002e 0x20433380c5019a) (w 0x38f46c886be8097 0x12c0ac8ad51702 0x334036808107f6 0xf6454b404b818a)))) (q (q (q (w 0x176434a8a0111a2 0x7341bc837f1c96 0x86c68388b28103 0x3a146dd80e70c42) (w 0xe9406680cb1782 0x392c2ec80810f06 0x20e6b4837906fe 0x246c4028259100d)) (q (w 0x242c466814f101e 0x5042088b448127 0xc4457c84c88137 0x1f9432484cf063a) (w 0x32c40786df1006 0x200400288090126 0x28e054880e8127 0x24a054c03910a5))) (q (q (w 0x5a2070c0050146 0x11e409584c115b6 0x38441c884501cf 0x2042049c0050126) (w 0x200c03c80e18046 0x2fa049c09301df 0x72c01282b10c6a 0x15fc12b82c70386)) (q (w 0x1fa41cc4025833e 0x9440440f18216 0x43207fc093000a 0x1b7c02b81390452) (w 0x214c16381c3145a 0x1440cf80050afe 0x24c32880ff0902 0x3fc0ec405180f2))))) (q (q (q (q (w 0x8c426405180a2 0xedc5e4409390e6 0x2b0c26a8b9108ee 0x4a45d0850d01c6) (w 0x3fe03481410822 0x40e43f802310a5 0x1fe40208a1d0fc1 0x44612b812f058e)) (q (w 0x14603c8dbd00a1 0x25a40be837314a1 0x3b4c0a783650376 0x4ae03685ab1236) (w 0x1f343f2831d1755 0x10dc7fa80ff0dbe 0x3fe400825f1456 0x3f45bd81e9124d))) (q (q (w 0x37340c28a7b019a 0x564615830d1f82 0x6442b883b134e 0x1432881af01fe) (w 0x3fe028807900da 0x3f5c1d685db15b1 0x134418e8ccd15f2 0x1fc426786df196a)) (q (w 0x18c08241478c92 0x56453d89a700da 0x32fc24f8e9e80c7 0x4e43f28105899e) (w 0x14095814700c6 0xd22031cff5053a 0x1fba0a3c0cb1d8a 0x215c09c8147020a)))) (q (q (q (w 0x3fc14e80630032 0x14400286490256 0x76200cc8031012 0x144404801903ba) (w 0xe7c18b4019901e 0x211a07fc5f11856 0x218443580ff00c6 0x24c00280230256)) (q (w 0x1e402880190206 0x105441c40639006 0x18c0ee80a910aa 0x1e400c80930206) (w 0x1afa00cc051000a 0x36f400c405189da 0x5f46fb401980f2 0x13543168631134e))) (q (q (w 0x174426c8a8080c7 0x199c5728405019e 0x314282820c8153 0x242c49c88ab019a) (w 0x3fe565825f0cce 0x1e043c283a302b5 0xc0628058820b 0x76c3c48623020a)) (q (w 0x2a407f82f7022e 0x2b2c12f81530f72 0x84a001c667078e 0x263c3dc87bb154a) (w 0x199c1e38acb0152 0x3f412c819a80b3 0xf5c06740a981ca 0x1f0c2ec839b1712)))))) (q (q (q (q (q (w 0x39943a5805d007e 0x22944ae83290db2 0x2b2c00180590152 0x17c44028667078e) (w 0xc0a001c0050032 0x168c70c403f9a3a 0xc40040a985fa 0x202401288028007)) (q (w 0x162001c0050006 0x3603683fb001a 0x5641868e3d002d 0x200202cc06d07f6) (w 0x6400285f1001a 0x6f2006c8050006 0x33e3338b271dba 0xfec00b80f90435))) (q (q (w 0x2b3a072c06d019e 0x215c71e8e59029e 0x33c1fd8059002e 0x17c4072885900da) (w 0xa74072880481f3 0x3400285f10032 0x3bac20f40038006 0x200c27e86e9001b)) (q (w 0xc00c80051342 0x5240a5816881cb 0x39441c86e9083e 0x622072c003000a) (w 0x4bc16380250082 0xc002880304ae 0x1bf4311400381ca 0x86c56e87ad0a4e)))) (q (q (q (w 0x16400b8261039a 0x1b406783fb0cce 0xc00c80050be2 0x9a001c0e5053a) (w 0x138c76f872b00ba 0x1b6437c8b41047a 0x314789895d00a2 0x3b46e583c7019a)) (q (w 0x5144d08a191596 0x142f888010cce 0x5a012c0030032 0x44a00bc695039a) (w 0xb1c402880909ba 0x1f92013c0250006 0x67c0e5814f15f6 0xb1c02081890afe))) (q (q (w 0x940138257025e 0x3e2012c0050032 0x5a013c5f100f6 0x1ec03680cf0096) (w 0x64012802709fa 0xe00285f10006 0x26a00bc0e11005 0xc077402580d2)) (q (w 0x21240118860804f 0x200402688048083 0x15fc369868b0752 0x6400288091022) (w 0x12e01384590006 0x201a026c159037d 0x50410d804d14e2 0x201403680370162))))) (q (q (q (q (w 0x1ec22c88091022 0x12c2f88003004e 0x3b2201bc0050032 0x2bc4384880700c6) (w 0x175c368880114e2 0x1ec01b88091022 0xc00c80050be2 0xe013804b08b2)) (q (w 0xfac57f80210bdd 0x16142d5860f0c2a 0xc410982ce8033 0x2e4424385088043) (w 0x31451c86f3074a 0x34ec5e587010042 0x14945e88087031a 0x1e1c631402184be))) (q (q (w 0xa0c4708ae711f2 0x21c12f803101aa 0x5747028938804f 0x3f4452832917a6) (w 0x2f4401380cd018a 0x97c0c685250042 0x1b7c12b8019100e 0x1544002880f100a)) (q (w 0x29e200cc6a10006 0xc9c74f86a70b66 0xbec17a80851402 0x2bac01980e305e6) (w 0x32c09e8c5b0956 0x203c40087e50dbe 0x86001800504ae 0x8440781b71001)))) (q (q (q (w 0x664028019000a 0x8600280b901cd 0x84013c1111089 0x6440180050146) (w 0xbdc033401981de 0xc612f8e308043 0x2f0c31184331165 0x13b46fa8a250a4a)) (q (w 0x63456586670062 0x48c527403384be 0x35641ce84070a0a 0xcc561810114d2) (w 0x6343a280310426 0x860108acb04be 0x293c5098553090d 0x102c3bf81231caa))) (q (q (w 0x35641cc839d06ee 0x2b0c080814314d2 0x1d14019872b0426 0x97c0c681cd0e92) (w 0x122a019c9a11596 0x292c13283bb0b9a 0xc417b8e590436 0x2b2c4d080210066)) (q (w 0x10a010c25f031a 0x1d400a40319652 0x2e2452784070b42 0x1ccc54b88851abe) (w 0x1d243a28da50df6 0x42200ac695039a 0x1d1437d85bb0236 0xa1430f8bbb0e92))))))) (q (q (q (q (q (q (w 0xb1c400403394f6 0xc9c14182f306b2 0x173c5dd8a970c3e 0x1a040188033002a) (w 0x17c401082570cce 0x1a540e681a9000a 0x2f200ac0190006 0x369437c888506fa)) (q (w 0x25bc50d40318e92 0x63a019c40715ca 0x2a5c50983d909b2 0xde33380330b9e) (w 0x86c251803f0299 0xfe1308e3d1cb2 0x63c3c18657042d 0x39040548d030946))) (q (q (w 0x199c01980c5019a 0x390401b803f0062 0x199c01980c5019a 0x6401080150063) (w 0x201400285f10006 0x13f44d0800c802b 0x2fac45d40218dd2 0x13942418e550b2a)) (q (w 0x2a5c44287a10b9a 0x13f43338da50e92 0xa0c77589468067 0xc9c73d861f133e) (w 0x13f401985cf152e 0x95c34a81cd0dd2 0x32c00640218042 0x13f440186e90042)))) (q (q (q (w 0x640018005002a 0x7842d28bac801b 0x2f1c1ce84070a0a 0x29a40328d590f6a) (w 0x7345e9874b1a76 0x242c46681ef04be 0x3600680ee802b 0x16ec1be80351a35)) (q (w 0x663a287710df2 0x1be4010c37d1a35 0x643a440338ee2 0x10ac71180d48033) (w 0x3824310861d0422 0x64426e89171406 0x217a01bc3790102 0x4c013403f8026))) (q (q (w 0x20401b8027807e 0x2a2a01bc0790322 0xe04712888f0b9a 0x10e7258d6909ba) (w 0x20c013c02700f1 0xde0c880370086 0x3c5a021cb951089 0x1be430f85250e6a)) (q (w 0x43407580650856 0x12e6b48f27020e 0x3b44668df31215 0x2bc45de404d84be) (w 0x1e41cf804d0086 0x52026c4590be2 0xde46b48dcb07b2 0xa0c2808e26802b))))) (q (q (q (q (w 0x389c14240519142 0xe641cd801d0a06 0x346a02cc37900ca 0x1cd4376877100ba) (w 0xec40a405d8e5e 0x18846b6855f14ba 0xde40b082850c3e 0x16402e82fd0077)) (q (w 0x73400a897100a2 0x35a42f8813d009a 0x12c09c803706f2 0x9c4c980a4802b) (w 0x9e03c85f1073e 0x242c27681ef1be9 0x7346b480ed119a 0x35b440a855e8097))) (q (q (w 0xa1c14282fd0c3e 0x40328399003a 0xd2a000c1cd06f2 0x17401d82fd093a) (w 0x73402589710002 0x9a000cd6906f2 0xdc2f88001002a 0x10bc59c85d28003)) (q (w 0x1bbc44789cd07b2 0xde40768dcb11de 0x7ec2e940159ad2 0x273430e842f07c2) (w 0x35a41bc888f14ba 0xb45528cee804f 0x33400a802701d6 0xde42f880370002)))) (q (q (q (w 0x60018005001a 0x9841058bcf0ebd 0x55c5158b05050e 0x154c74d400d9fea) (w 0x54400ac0910ebe 0x98c53d80ad0506 0x3534084800d0e2e 0xdf47fa806d0306)) (q (w 0x6f42ac8a96801b 0x7340f28b5f1b4a 0x1b40c18d4d001a 0x3ab4141400d8352) (w 0x17c2748b5f0c3e 0x1f14756875e806f 0x2f3c5824037806e 0x7346dc403b82a2))) (q (q (w 0x344aa8503006e 0x4244ce8ff50352 0x1b40c18d4d0076 0x6f42ac8b92801b) (w 0x34b45af8da50f42 0xddc0068a1d05ea 0x60c01d837d0f8a 0x1c5a01bcd4d00da)) (q (w 0x9845158015015a 0x1f1408480370ebe 0x1b40c1803b06fa 0x187c27440159a9a) (w 0x2c1201bc7c50506 0x34b45af8771043a 0xec01b8a1d05ea 0x25541d8806d0212)))))) (q (q (q (q (q (w 0x2540de404b92d2 0x188c39685550286 0x22e45d7848d0ee6 0x98416e8ead1456) (w 0x12c048875f0b9a 0xdc0068349133a 0x42401d8d4d0306 0x25a44aa83b100da)) (q (w 0x48c72a4015802a 0x1e842e684e50742 0x1d246d286a90d4e 0xdc00a82f70cce) (w 0x35340c18349001a 0x5c01d806d0212 0xc00280790be2 0x2dfc121400d8002))) (q (q (w 0x104402f803500fa 0x984119871701e2 0x60c18f80191c9e 0x5604c8d4d00da) (w 0x188a00ccabd04e9 0x155c35280358f0a 0x1d3c12181bd0ab2 0x9841be8aa5000e)) (q (w 0x3140c180190cde 0x17a003c06d019a 0x1dcc37687570486 0x3ab44808d1b0eda) (w 0x98400389550a06 0xc400a81410032 0x60c06280cb019a 0xca003cd4d00da)))) (q (q (q (w 0x1b455e8749134e 0x201200ac0c5019a 0x1c060880f00c2 0x1dc401040078be2) (w 0x2b743d687b30dda 0x1c17b821b1202 0x3342f8801504c2 0x1e0368183018a)) (q (w 0x186c68d8559172d 0x2a9414087730ec6 0x6ec3ae81e91472 0x54455b8b051ab6) (w 0x3534066800703ae 0x1e400b806d0306 0x40018005001a 0x1ba464e8010800f))) (q (q (w 0x5ec01f84950272 0x13741d28083082e 0xff403685f11c96 0x14541d884c509aa) (w 0x1e41bc89550ca6 0x1cb411a82b2801b 0x1ed458281cd0246 0x36f4553864f179a)) (q (w 0xec1d880790be2 0xec281834909ce 0xec42628fdd133a 0xde44aa86530a2a) (w 0x15a40164011801a 0x340138011019a 0x14544aa86530762 0xc000800706f2))))) (q (q (q (q (w 0x1dfa000c0050be2 0x12ac5758b890f26 0x3d41398ea08007 0x81402940058c9a) (w 0x2f6c2bb84190f6e 0x2e443440078da2 0x1e3401a400d90ae 0x560ec88488023)) (q (w 0x54011812d10c1 0x8c43c40198206 0x3a7c3fe4021909e 0xc60098014804f) (w 0xce3fd80230fd9 0x19f201ac4a9105d 0x3f540f180378002 0x27441f784c9044a))) (q (q (w 0xee00086490a52 0xde4085801b0059 0xb60368515133a 0xfe46c89db001d) (w 0xcd446b8a3f001d 0x5bc2c983c91956 0x1924294857b0266 0x12e00082cd02da)) (q (w 0x122026c64d137d 0x193413582bd1c2a 0x2b2419781748093 0x113414c40518986) (w 0x1660cc822a80a7 0xf8c00080530d39 0x323c2a7862d0c6a 0x14e0b685ab0b0a)))) (q (q (q (w 0x4d43f2405d8002 0xb3416f829b0182 0x17e000816d07c6 0x17c030c0391009) (w 0x1c0c0e4405f901e 0x95403884d501c6 0x1f8c0078919020e 0x9406080df027a)) (q (w 0xb7c489829b0066 0x641f182cd055e 0x4c02e805f0042 0x8c21b816d101e) (w 0x4026405d8002 0x17602e8801009b 0x14e0008053101d 0x252442a84a11179))) (q (q (w 0x1fb4060813d026a 0xf8c16682df0536 0x4c029884f0062 0x402e816d101e) (w 0x14c418804280a7 0x4407816d00ba 0x17606f898280a7 0x53c5808ab50fe5)) (q (w 0x28ec38c862d1356 0x1b7c1f188e3119e 0x17e40880010b56 0x1e44308841d0fa5) (w 0x26ac0b881e30bc2 0x18943168aff004a 0x2da451d87190d3e 0x10dc36f8c5907c6)))))))) (q (q (q (q (q (q (q (w 0x4ac02f80010b56 0x17e0298023101e 0x26dc1b28ab31015 0x1b455a87e50002) (w 0x26dc063884080c7 0xaf2032c0011c9a 0x43f585890c9a 0x58c5a0871680cf)) (q (w 0x267418f8735014e 0x19c09e8ad10006 0x14b403183e300ca 0xe000806d0026) (w 0x252401e83db1d11 0x12ac4ce831f1232 0x26dc019813d15a2 0x844a98ab306ca))) (q (q (w 0x203c009805f0006 0xe000805300da 0x1c6434f862d1355 0x53c36f83e31476) (w 0x8600085ab1602 0xf8c70a811906b5 0x8441d86df18b2 0xc059812b10b2)) (q (w 0x86000880f00a6 0x203a01ec0010b59 0x24ca029c00300c2 0x176000883b00ba) (w 0x14c02e81c70015 0xe010880f0006 0x20340018b87101d 0xc1478c368007)))) (q (q (q (w 0x73a005c001101e 0x25041cd817d00ae 0xa436b82148043 0x852029c0010b0e) (w 0x436b8583051e 0x3bf41468a5880bb 0x2bfa02fc001140a 0x3314111899707ea)) (q (w 0x18ec2d5858312ca 0xde44b040618d86 0x21b2031c4dd0bd2 0xd0409e80631232) (w 0x2012031c6a109ba 0x2c401805d068e 0x176407800300be 0x1841768ae110e5))) (q (q (w 0x7c36b858300a6 0x103c01040538002 0xa42c388f310f2 0xde40298fdd02da) (w 0x150440040218002 0x203c02e80211022 0x4001800b1006 0x3f7401481668043)) (q (w 0x18ec36185411076 0x17402f802110c2 0xc0058803101e 0xc00f88090002) (w 0x74c0a580728007 0x107c41681cb035a 0xec2c282570dd2 0x2e00082cd02da))))) (q (q (q (q (w 0x15ec09989c50a95 0x40b680030d02 0x7241228da88043 0x321c6c58d891226) (w 0x372415540538002 0x5cc4cc405d9bfe 0x344028405f8002 0x1b544e1814b01ba)) (q (w 0x35c14b40518002 0x66401f406184de 0x95c41681cb035a 0x5b414e8585059a) (w 0x1544405803f8002 0x19e166845a80cb 0x21b201dc03b007d 0xc340803b0096))) (q (q (w 0xf14527403b80ca 0x4cc2ca82cd08b6 0x19401d8849109a 0x5c000800302da) (w 0x4a472181a88077 0xca40f680010e0e 0x315c44a85c300ea 0xfe333840f0e1a)) (q (w 0x19600080670fe5 0x103c62b803f0096 0x17c4001816d0d02 0x1fb201fc8050002) (w 0x21242078c5700ce 0xec001816d007e 0x4033403f8002 0x103c62b803300cf)))) (q (q (q (w 0x5b401d803f0082 0xf7201dc0010006 0x2bca01fc0ed0492 0x5f46b982a90182) (w 0x95c0e981cb00ae 0xb34076816d0b0a 0x30c49240738002 0x32457286cb131e)) (q (w 0x1cc3fa813d1fda 0xc0b683c300ce 0x1d6000803b01da 0xec03a807310b5) (w 0x30c731897680eb 0x2a7c7f680c90216 0x1e600080ed027a 0x5b403c80670fc9))) (q (q (w 0x1ee00080750076 0x15ec0be8fb910b1 0x95403881d30392 0x13c3f782890fae) (w 0x1d403d82cd00ce 0x5b4001803b01da 0x2c405403b8002 0x2e01d829d1006)) (q (w 0x13e00082510525 0x64470c830b10d9 0x1c6000816d0006 0x1c443c8ee51125) (w 0x1f740a5804f05e6 0xb3403387f50512 0x5b400580ed00e6 0x2e000803b09fa)))))) (q (q (q (q (q (w 0x128402988d908a1 0x1114166843708f2 0x13e00080670fda 0x914126826d03c5) (w 0x2c2417983590526 0x4ec1208acd1dbe 0x1d04074874f0272 0xc9c52b859f0e92)) (q (w 0x199c733832b0652 0x13540278001059a 0x170c521832b130a 0x13f4001816d112a) (w 0x12c3f6404f8002 0x12e00186810fe6 0x386479a8dbf15c5 0x20240998595149e))) (q (q (w 0xc333804f0096 0x40b680670be2 0x15ec50f404b802e 0x12c0c888090afa) (w 0x36ec0f9404f8006 0x33cc21785c51dbe 0x57c52e853708c6 0x112029c379111e)) (q (w 0x10ec0ef81f9059a 0x164c1e482af0b7a 0x14a42bd81330042 0x17c40b680030d02) (w 0x14c03240218002 0x10bc2e284e680a7 0x297429b846319e6 0x3b41bc888f02be)))) (q (q (q (w 0x1b5416689c280cb 0xa2403288730fb6 0x3b4027802100a6 0xec27e800b0096) (w 0x2034000816d0006 0x8600080608017 0x2e3201dc6590fe5 0x2a1a025c7e50002)) (q (w 0x15dc43086430bae 0x1e94008404f8002 0x2a5c44285d10f72 0x24c008c66713ee) (w 0xa8c150818702fe 0x267408580a70116 0x2d8a029c00100da 0x2c046ed818303ce))) (q (q (w 0x2024030c06d030e 0x14b400180530282 0x58c766836a80cb 0x2543cb801d12de) (w 0x61c5808ddb00c2 0x76000866700da 0x201400e803b1099 0x14b4001805300ca)) (q (w 0x216200ec0170002 0x10201dc84d0342 0xec03088030342 0x4e400e813d0276) (w 0x76001852d00a6 0xa8c1508011002d 0x42c053808b02fe 0x1b4001852d133a))))) (q (q (q (q (w 0x46000801d0aa2 0x4540f181a5001d 0x23ac1298131006e 0x17c4e880dd01a2) (w 0x19241f785290aee 0x200c09c87e50002 0x200c0d08804806f 0x4409c8037027a)) (q (w 0x1572008c80b003a 0x170c0a78a57106a 0x4440481871602 0x442f885910006) (w 0x38fc5c8401d8016 0x22ac64684450316 0x2243a540378002 0x35fc01b8501006a))) (q (q (w 0xac2078953027a 0x199c390805513ee 0x17cc72a402b80da 0x221426a88b916a2) (w 0x42c04582a3152e 0x199c39089f7133a 0x1f9201bc00100da 0x27c402403b807a)) (q (w 0xec67d810901c6 0x10dc324802b006e 0xc008806d0a5a 0x2c00e88030aa2) (w 0x288c6b94011802e 0x25bc784401d81da 0x25bc3cb402b9b76 0x293c0f98077076a)))) (q (q (q (w 0x7401f802b0cce 0x199c296806d13ee 0xae00180ed1e26 0xde2ce84af149d) (w 0xee623840f1b19 0xec0a187470e49 0x1ac0858721003a 0x3c4c01582bf00da)) (q (w 0x44076800b0cce 0x190c408402b8006 0x15e425e8f970ad6 0x1fea01dc5770a52) (w 0x202c22c803b14e2 0x13f409e84811012 0x37540608fdd08b2 0x2c015806d0216))) (q (q (w 0x204201dc01101da 0x202c22c804f000e 0x2c01d8fdd1012 0x2cca003c02b0022) (w 0x8dc32b84a10b3a 0x99c1b2801b08ae 0x103c55984811afe 0x116427e83c300f2)) (q (w 0x2ec7ee806d01da 0x6e0008dd50182 0x2c0088007100a 0x1f3201dc52d0006) (w 0x202440887e500a2 0x1ac7ee802b0076 0xae0058011000e 0x2d2439a860902c5))))))) (q (q (q (q (q (q (w 0x3240908b130602 0x3754085802b0186 0x3b4003806d0aca 0x2c001852d0022) (w 0x270a003c80d0002 0x241a005c0010daa 0xd4251873f00b6 0x338428486cb1a16)) (q (w 0x4633384dd1a4e 0x2002015c0011c99 0x148c3e3403b800e 0x2a742c8836514ae) (w 0xf62a885150b86 0x109a027c2691339 0x65474689b9043a 0x3a4c0278cfb1d02))) (q (q (w 0x1e5439e876d05f2 0x2ec3bf87430f06 0x1b43338055006e 0x73c10f8e38806f) (w 0x40ce82c30396 0x136026880280a3 0x20241528a151021 0xc05b804d1016)) (q (w 0x8400780510b0a 0x11bc13582c304ee 0x2caa026c00102da 0xb440f5800504ee) (w 0x413587ed1c2a 0x200c0008048800b 0x12ac6e140498076 0x13e5c1813d009e)))) (q (q (q (w 0x124028c02b0fca 0x14e001803b009a 0x260440481390059 0x201429680b70002) (w 0x1fea02ac80b0002 0x1f2c01e8e150016 0x17c405b87f30fde 0x201201ec00100d6)) (q (w 0xc04170405b80a6 0xa9401b84a71692 0xac02a803d1c2a 0x134024852d00a6) (w 0x4001803b000e 0x4e449f88108007 0x405b852d005a 0x1f6c0058872800f))) (q (q (w 0x16c0018e15000e 0x124029805500d6 0x401d804d016e 0x1e31f8c148007) (w 0x1a016c0010f7d 0x1e401800308f6 0x244c1a983070089 0x401486610cc6)) (q (w 0x36a41228044806f 0x3c01b844b060e 0xa42c38021105a 0x86000800302da) (w 0x2014001847b053d 0x1c0008003135e 0x847ee88030042 0x2004001801f1012))))) (q (q (q (q (w 0x140718f9c800f 0x1343208e4d057a 0x160008003000e 0x89c15b89c71031) (w 0x1422c806d0232 0xc162826b0c82 0x96c0008007009a 0x241a001c003000e)) (q (w 0x4149400593ee 0x860008296800f 0xa3a014c0010529 0x470a40378002) (w 0xf600083128077 0xa6a022c0010531 0x406e40498002 0x14e00080d6809b))) (q (q (w 0x9aa02ac00101bd 0x4136405b8002 0x196000829080bf 0x205a035c00107c5) (w 0x46d440718002 0x1d6000881e80e7 0x208a03bc00114a9 0x4414407b8002)) (q (w 0x206000888c80fb 0x228a041c0011135 0x42b740858002 0x226000870e810f) (w 0xfe2045c0011179 0x424b40918002 0x25600083428127 0x244a04cc00103e9)))) (q (q (q (w 0x4497409b8002 0x28e0008980813f 0x2cc2052c0011191 0x44c440a78002) (w 0x2b600080d28153 0x2cca058c0010cb1 0x418740b38002 0x2f600088d6816f)) (q (w 0x1472062c0011365 0x44da40c78002 0x33600084448197 0xb02067c001139d) (w 0x44ee40d38002 0x35e00089e681ab 0xb1206ec00105bd 0x406840df8002))) (q (q (w 0x386000889281a3 0x23a2072c00114b5 0x416640e78002 0x3be000897481d7) (w 0x5aa078c0011481 0x40b240f58002 0x3f6000861881f3 0x23f2050c0010141)) (q (w 0x428840ff8002 0x40e00081b48203 0x362082c0011285 0x3f7442840018002) (w 0x41e068802881b3 0xd8a020c04110b9 0x3440a488370666 0x93c5c541118daa)))))) (q (q (q (q (q (w 0x30c09a84ab0192 0x24c00740c3826a 0x1540074093817a 0x3e40e4405380a6) (w 0x122064c0eb049a 0x456007811381ea 0x193408181050125 0x30a081c0eb00b6)) (q (w 0x45e3f280c3827a 0x3ac40780dd1002 0x15408941198206 0x227c08a4055801e) (w 0x1bac30581d08227 0x2ca461f806f011a 0x9140cc80250f9a 0x3d402f81e3001e))) (q (q (w 0x2b401480a501f2 0x1f94026806701a2 0x10dc34080eb0d42 0x3c0618800801f) (w 0x41a007c1190206 0x2f402a4025809a 0x244007880480ab 0x43c132400f8006)) (q (w 0x2b0c3a4878305f2 0x38a409d828901d2 0x149403085cf1786 0x285c0c38ad302aa) (w 0x2c0c1be806d13ee 0x3c40240618a4a 0x2f5c5d3400f9006 0x1345ad408d9a0a)))) (q (q (q (w 0x24001843708f6 0xb4c06880ad0226 0x336423940a5801e 0x11ec21b86a1005e) (w 0x13ea017c003011a 0x234350802f17ae 0xb4c61b80a5001e 0x1632017c803001e)) (q (w 0xdc55d894d0dca 0xc017800f003e 0x2360018090801f 0x3c4248091005d) (w 0x2a3402a400f8006 0xbe1638197033a 0x3fcc052c3271c11 0x1ee03d8176815b))) (q (q (w 0x21ba05eca3110e1 0x3b405e80130492 0x10e0218842817b 0x34fc2508d6311c9) (w 0x1fdc00486df027a 0x4c06e805510ea 0xc075880f00d6 0x11846a986be8013)) (q (w 0xc07684dd10d2 0x2f605e855108ea 0x2de2061ce1310e9 0x203c51680d30272) (w 0x30c05e80430076 0x3c22c84810012 0x2f631b8b5a8013 0xfe004803f001d))))) (q (q (q (q (w 0x13401280f50179 0x2f600180eb00ce 0x2f45918011001d 0x3c22c803f0902) (w 0x220448340118012 0x13406b842d155a 0x304403680048187 0x120406187eb0076)) (q (w 0x338406684a10946 0x349c68588851706 0x4433384dd08b2 0x160078009007e) (w 0x1ac06780a506b5 0x2a422480ee8013 0x18ac6be8011806e 0x7c44e81ab07be))) (q (q (w 0x21dc05b8062807f 0xa7400f84dd007e 0x7c252800301da 0x1fca01fc005001e) (w 0x18ac012888f0d5a 0xdc00f84dd113a 0x21b451e895e80c7 0x129403140a588b2)) (q (w 0xfc076801f014a 0x211201fc00f000a 0xf7c31586410022 0x31a008c89d0356) (w 0x210401780a10c82 0x1f2008c01110ee 0x20f4017c0d30892 0x18e00188690372)))) (q (q (q (w 0x13744228009107d 0x137405688708013 0x1904465802f00b6 0x1b9401b801f0012) (w 0x1b6c2a2400980c6 0x2443b858d1082 0x14001801f0022 0x197a004c03f001e)) (q (w 0x46001883d0056 0xff403881ff0c21 0x170404a83451d3e 0x13746938ff30a16) (w 0x4e4320805b006e 0x1fca017c6e500ee 0x2004015802f1706 0xbe00f801109ba))) (q (q (w 0xbc420802b0f51 0x3c002803f0012 0x294c6708766800b 0x199c26e8dbf165e) (w 0x11d440740098b2e 0x17c41a3402f801e 0xbe0078005005e 0x116424080bd022d)) (q (w 0xf44110403f801e 0x11845278dbf0c3a 0x6c2cb866709ba 0x3b401f8c470652) (w 0xfe0078005005e 0x3c01f80090021 0x2022004c02f000a 0x46076801f1182))))))))) (q (q (q (q (q (q (q (w 0x2e0c41f802b0fe5 0x2400f80111486 0x1400784dd005e 0x260608084800b) (w 0x24a002c0051009 0xc403400f80e6 0xf419f80fc8023 0x10dc0438b74805f)) (q (w 0x49c002403f8006 0x16fc28983e680c7 0x31fc22883ad0c56 0x38c06084b501fe) (w 0x1f340348289021a 0x107c01781390296 0x3ac12b843708f2 0x14350804b0dd2))) (q (q (w 0xa7400186670d02 0x2dd40608d32805f 0x202409c8649133a 0x11e40438061083e) (w 0xa7402586e9086e 0x440178003000a 0x40c400402f80c6 0x143c5a989688097)) (q (w 0x38c4e0845106ca 0x4e44ce810b0182 0x1b421b8479083e 0xbc002804b0dd2) (w 0x34412589f8805f 0x95c07586e90292 0x202c01788028097 0x1860588004805f)))) (q (q (q (w 0x203a038c6e315e9 0x116427e80318062 0x23446728b3e80fb 0xf4440080110d32) (w 0x199c2928b8506fe 0x21601780111e26 0xc9c123807306b5 0x742bf853b00ae)) (q (w 0x12c37487e51012 0x2144008257000a 0x25a025c02f1f1e 0xde4725813905e2) (w 0xbc00280a30856 0xdfc0088525053a 0xbc0088667170a 0x1ba43258100810b))) (q (q (w 0x12c00280851012 0xbc00280eb00fa 0x18dc041404b901a 0x25e03e8004812b) (w 0x7f40bb40a1805e 0x18dc000c001008a 0x13406881370106 0x1f9477580458986)) (q (w 0x72041c00309fa 0x2004002808300da 0x244ce401d805e 0x1dc688813900e6) (w 0x21440486e90076 0x2600e805b000a 0xc0268001026d 0x12c00480a08003))))) (q (q (q (q (w 0x5240224009901a 0x1ec010401d8006 0x80400440458006 0x7c252404b800a) (w 0x24017880100ef 0x1400480710096 0xbe03e80da8013 0x34426180950049)) (q (w 0x24405404b8006 0x3401c883c8013 0x3600184fd10d2 0x1ac0ec847906a1) (w 0x18c00188450dc2 0x28240044039800a 0x3dc01e809280c7 0x5f406a803b018e))) (q (q (w 0xe4326805b00c6 0x36002800d03b2 0x21c468880bf001d 0x16c00680b90076) (w 0x3600281d90072 0x2450b80610fc9 0x12a007c00d0022 0x201cc14901d6)) (q (w 0x52401c8001812a 0x12841798a170fda 0x165c0028a4f1c32 0x34004800f1096) (w 0x3e04b800d8006 0x1e54053896f0a79 0x36fc00284fd142e 0x3c2cb86671e6a)))) (q (q (q (w 0x3b47898b7b0012 0x3c00485971c32 0xe43f5400d801a 0x140088a17001a) (w 0x4201cc00f0012 0x524000400d801a 0x12840068a170fd6 0x445978c1705e6)) (q (w 0x3c00480050072 0x192c01340018006 0x67407c804d0fe6 0x16c04980070052) (w 0x285c52b85c3058e 0x442cb8e1905e6 0x1e000800f0012 0x69c4fd8f0b0a71))) (q (q (w 0x2043258093029e 0x16c01587f30076 0x450b8a570b82 0x2cbc17985970362) (w 0x2400780070022 0x2456388088003 0x203c1ae80da800f 0x2032006c001000a)) (q (w 0x2cbc00440018002 0xbcc7f8809a801f 0x27240088597001e 0xb4c00680090dce) (w 0x7c4048001000a 0x1c00840098002 0x2004000801f0012 0x260828054800f)))))) (q (q (q (q (q (w 0x1c0008af70009 0x1192002c8110003 0x220c26a8d2f016a 0x2f62003c0ed0afe) (w 0x3954273400d86ca 0x53c4dd809e801f 0x94033804d0c6e 0x264c404402781d6)) (q (w 0x200440586d3000e 0x1e00280231006 0x18c401cc0f91499 0x3ac01280d100ce) (w 0x1e003880c807b 0x12e1b488891565 0x1284256808b101d 0x4019813d0a1a))) (q (q (w 0x2cc3ab80348067 0x13fc04783e10482 0x24d402585f7041e 0x1e43f885970252) (w 0x4c407880101da 0x8c24080bd0066 0x1c20784fd000a 0x218a019c80d0006)) (q (w 0xd6001883d1326 0x30404f81250779 0x203c01388568097 0x3ac0028c2f0222) (w 0xbc00a40278006 0xda409f80f2802b 0x1f62017cc4900d2 0x3b4005804d8512)))) (q (q (q (w 0xc41e88570fe2 0x18617c8e9280ab 0xbc27f82390165 0x1fbc00587cb14de) (w 0x2c3e6402f8b2e 0x3b40178289100a 0xdd44b5402f81d6 0x17dc27f823906f2)) (q (w 0x1f4c2098a6f13ae 0x1fac41d80610016 0x2bc02a8597005e 0x8c07580270062) (w 0x40038033000a 0x13c4322803e800f 0x104c620402788f2 0x1c406402f80d2))) (q (q (w 0x191c0628008800f 0x140038009858e 0xc60348950800f 0xb4c045844901cd) (w 0xc003802d0c76 0x9402f803c8067 0x1c367863b05a6 0x3c402f8038804b)) (q (w 0x18ec16980290092 0x3112014c0070d9e 0x202a01cc0071f46 0x1c00282d3177e) (w 0x215c6ba87f0807b 0x14012803310d2 0x5f4064403f8006 0x1261ad8a77110e))))) (q (q (q (q (w 0xe6c07280570156 0x18ec29580290886 0x21c41bc802d0d9e 0xb4c6918853003e) (w 0xb60018033000e 0x18bc1bc856708a9 0x19402c839a80ab 0x91400382d300a6)) (q (w 0xde4018405780e6 0x27477981788063 0xf041e780310fc2 0x32c02a81c509a6) (w 0x91401c867900ae 0x3b401680730672 0x2114429887106f2 0x2643678bbf003e))) (q (q (w 0xcc00382d31a46 0x1401f840f004a 0x35d401287e4805b 0xe2016c005005a) (w 0xc60148d39068a 0x21241bc8bc10735 0x7c42c82d31a46 0xc202ac005000e)) (q (w 0x361bc8029001a 0x1c36782d30091 0x1cc03289148063 0xc6029806f0062) (w 0x1f5c12a80e1001a 0x2cf43c180550826 0x3b400f88590d9e 0x165c1698d231092)))) (q (q (q (w 0x1fbc25784a70942 0xcc003880f004a 0x1994347400d800a 0xa417983450072) (w 0x1f5c12a80e10062 0xde42cb800d005e 0x2164424880f01da 0xcc01f802d1076)) (q (w 0x1b3c169801f1a46 0x2401e8007000a 0x312c0024009800a 0x1e003800905a6) (w 0x1fc5584009811a 0x1f945ff80d112fa 0x202406087cd0272 0x3754755831f009e))) (q (q (w 0x20044b3880f1fba 0x120404380070046 0xc00980230ca2 0x360118803100a) (w 0x20344008077000d 0x14402800d0012 0x4c028880e8013 0x14c2d3400d800e)) (q (w 0xac03a80c50112 0x3ea009c331086e 0x120403a80c5010e 0x112012c0030026) (w 0x1d406289df00a6 0x94003805b01be 0x202c00280090026 0x18b4193805c8013))))))) (q (q (q (q (q (w 0x175c3218c610d7a 0x312a009ccfd09aa 0x35944044025806e 0x1b4401a80071002) (w 0x4c00e87ea8053 0x19443688047064e 0x4e003802712ce 0x49c3e68e350d21)) (q (w 0xa24090811f1002 0x259c08581090026 0xa42eb802700da 0x3644374013800e) (w 0x9600380251086 0x4c012801f1019 0x2400280271006 0x13c44ef80448027))) (q (q (w 0x1d4062808900a6 0x14003805b0076 0x2640580090026 0xc00080910081) (w 0x966de8013800e 0x9e001802b0fe1 0x14c04983e50041 0xec01587fb018a)) (q (w 0x9c010c00100b6 0x6c41e40278012 0x6e00180070012 0x6c2cb8b811151) (w 0x474207895306f2 0x1c00480bb00da 0x3c047401b8002 0x3b46b9800f96c2)))) (q (q (q (w 0x215c41d85971702 0x2405d80250036 0x1c000801300da 0x1ac191401b8006) (w 0x443e88bf10f6 0x6e00d880c8053 0x422006c013001a 0xec01080e30096)) (q (w 0x34430885700ea 0x9400984590902 0xc00d806d0012 0x35ea006c0070002) (w 0x24c3fb802905e6 0xac32380c5066e 0x21f442e88670076 0x2400d805b001a))) (q (q (w 0x10a006c0010006 0x13f400c8459024e 0x5a009c001001a 0x743f840178002) (w 0x375200dc003000e 0x743f580ed001e 0x13f400d85971702 0x2405d806d001a)) (q (w 0x1c00080170026 0x375430b810a801f 0x2004003806d01da 0x5c00780110b2e) (w 0x52007c0090026 0x25ec026401189fa 0xec02d886b0016 0x1f52009c0010006))))) (q (q (w 0x8c00580e30512 0xec013800500ea 0x3400784fd0032 0x9c00840018002) (w 0x4006800f08b2 0x424090809e8017 0x3144bd80530216 0x2c01d8013000a)) (q (w 0x1b400084590022 0x34004800f00b6 0x262000c80d000e 0x7c00485f10b1a) (w 0x1400380030002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h12 h15 h28 h44 h52 h58 h59 h64 h79 h96 h100 h106 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u36 := (R (R (R Z3969 u15 15) u79 79) u100 100)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2743073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3965 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1110 85),(R u36 Z2017 36),Z2886⟩,⟨Z288,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2274 u76 76) u100 100),Z3158⟩,⟨(R u12 Z570 12),Z1520,Z2439,Z3372⟩,⟨Z942,Z1785,Z2682,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4031,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),Z2052,(R u57 Z2928 57)⟩,⟨Z404,Z1355,Z2329,Z3211⟩,⟨Z684,Z1544,Z2487,Z3447⟩,⟨Z972,(R u37 Z1875 37),Z2770,Z3755⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4061,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1203 u32 32),(R u121 Z2109 121),(R u121 Z3029 121)⟩,⟨Z459,(R u96 Z1421 96),(R u106 Z2367 106),Z3263⟩,⟨(R u12 Z795 12),(R u96 Z1633 96),Z2580,Z3517⟩,⟨Z1020,(R u101 Z1933 101),Z2806,Z3824⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4140,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u57 Z1242 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3102 u122 122)⟩,⟨(R Z506 u76 76),(R u21 Z1462 21),Z2394,(R u96 Z3306 96)⟩,⟨(R Z906 u17 17),(R u96 Z1657 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3603⟩,⟨(R u85 Z1066 85),(R u37 Z1972 37),Z2842,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3974 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,(R u36 Z2023 36),Z2897⟩,⟨(R Z298 u69 69),Z1317,(R u37 Z2284 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u96 Z1529 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3384⟩,⟨Z946,Z1810,Z2691,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4040,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1168 85),(R Z2062 u100 100),(R u121 Z2937 121)⟩,⟨(R u1 Z414 1),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2343,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z698,Z1566,(R u121 Z2516 121),Z3472⟩,⟨(R Z983 u81 81),(R u101 Z1891 101),(R Z2778 u53 53),Z3769⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4124,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1216 96),(R u106 Z2156 106),(R u121 Z3039 121)⟩,⟨(R u12 Z470 12),(R u96 Z1427 96),Z2371,(R u96 Z3294 96)⟩,⟨(R u96 Z819 96),(R u96 Z1640 96),(R Z2589 u122 122),Z3524⟩,⟨Z1036,(R u101 Z1937 101),Z2814,Z3868⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4146,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,(R Z1256 u17 17),Z2203,(R u57 Z3111 57)⟩,⟨(R u12 Z520 12),(R u85 Z1482 85),(R Z2408 u15 15),(R u96 Z3310 96)⟩,⟨Z922,(R u36 Z1728 36),Z2639,Z3612⟩,⟨(R u21 Z1078 21),(R u101 Z1986 101),Z2852,Z3944⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3980 u15 15) u79 79),Z35,Z35⟩,(R u21 Z1140 21),(R u36 Z2029 36),Z2909⟩,⟨(R (R Z352 u69 69) u79 79),Z1331,(R u37 Z2291 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z640 u5 5) u15 15),Z1536,Z2468,Z3417⟩,⟨(R Z957 u17 17),(R (R Z1815 u97 97) u100 100),(R Z2698 u100 100),Z3703⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1180,(R u57 Z2080 57),(R u121 Z2941 121)⟩,⟨(R u65 Z434 65),Z1375,(R Z2351 u42 42),Z3247⟩,⟨Z720,(R u96 Z1580 96),Z2548,Z3489⟩,⟨Z990,(R u37 Z1906 37),Z2793,Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4130,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1222 96),(R (R u106 Z2166 106) u122 122),Z3052⟩,⟨(R Z484 u42 42),Z1435,Z2375,Z3298⟩,⟨Z894,(R u96 Z1646 96),Z2594,Z3547⟩,⟨Z1040,(R u101 Z1941 101),(R Z2829 u53 53),Z3901⟩⟩,⟨⟨⟨Z179,Z4152,Z179,Z179⟩,(R u121 Z1274 121),Z2219,(R u57 Z3124 57)⟩,⟨Z532,Z1496,Z2414,Z3319⟩,⟨Z927,(R (R Z1761 u97 97) u100 100),Z2644,Z3639⟩,⟨(R u21 Z1083 21),(R u101 Z1996 101),Z2859,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4025,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),Z2045,(R u57 Z2924 57)⟩,⟨Z400,(R Z1339 u122 122),(R u101 Z2316 101),(R Z3206 u122 122)⟩,⟨(R (R Z668 u69 69) u79 79),(R u96 Z1540 96),Z2483,Z3428⟩,⟨Z968,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2765,Z3746⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4055,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1192,(R u121 (R u106 Z2096 106) 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z443 65),Z1390,Z2359,Z3259⟩,⟨Z777,(R u96 Z1588 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3500⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1911 37),Z2797,Z3820⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4134,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u96 Z1228 96),Z2170,Z3097⟩,⟨Z502,(R u21 Z1452 21),Z2385,Z3302⟩,⟨Z898,(R u96 Z1653 96),Z2613,Z3557⟩,⟨(R u21 Z1050 21),(R u37 Z1961 37),Z2838,Z3910⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4164,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1293,(R u106 Z2250 106),(R u121 Z3143 121)⟩,⟨(R (R Z559 u76 76) u79 79),Z1510,(R Z2430 u79 79),Z3325⟩,⟨(R Z933 u81 81),(R u36 Z1773 36),Z2675,Z3645⟩,⟨(R u85 Z1106 85),(R u101 Z2000 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3971 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1111 85),Z2019,Z2889⟩,⟨Z291,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2276,Z3166⟩,⟨(R u12 Z576 12),(R Z1521 u32 32),Z2444,Z3373⟩,⟨Z943,(R Z1791 u33 33),Z2684,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),Z2053,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z405,Z1358,Z2332,Z3231⟩,⟨Z689,Z1545,Z2488,Z3469⟩,⟨Z980,(R u37 Z1879 37),Z2771,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1206 u32 32),(R u106 Z2147 106),(R u121 Z3036 121)⟩,⟨(R u12 Z460 12),Z1422,(R u106 Z2368 106),Z3291⟩,⟨(R (R Z801 u15 15) u32 32),(R u96 Z1634 96),Z2583,Z3519⟩,⟨Z1029,(R u101 Z1934 101),Z2811,Z3825⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4141,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3104 u122 122)⟩,⟨Z512,(R Z1470 u157 157),Z2399,Z3307⟩,⟨(R Z908 u17 17),(R u96 Z1658 96),Z2626,Z3608⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1974 37),Z2849,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3977 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),(R u36 Z2024 36),Z2902⟩,⟨(R (R Z326 u5 5) u15 15),Z1319,(R u37 Z2285 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u96 Z1530 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3412⟩,⟨Z953,Z1811,(R Z2694 u100 100),Z3689⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4041,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1169 85),(R Z2063 u100 100),(R u121 Z2938 121)⟩,⟨(R u1 Z415 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2344,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z709,Z1571,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3473⟩,⟨(R Z985 u81 81),(R u101 Z1895 101),Z2790,Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4125,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1217 96),(R u106 Z2158 106),(R u121 Z3040 121)⟩,⟨(R u12 Z471 12),Z1429,(R u106 Z2372 106),Z3295⟩,⟨(R u96 Z823 96),(R u96 Z1641 96),(R Z2591 u122 122),Z3525⟩,⟨Z1037,(R u101 Z1938 101),Z2815,Z3896⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4147,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u121 Z1265 121),Z2205,(R u57 Z3112 57)⟩,⟨(R u12 Z521 12),(R u85 Z1488 85),Z2409,Z3311⟩,⟨Z923,(R (R Z1737 u33 33) u42 42),Z2641,Z3613⟩,⟨(R u21 Z1079 21),(R u101 Z1987 101),(R Z2855 u117 117),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1141 21),(R u36 Z2030 36),Z2910⟩,⟨Z370,(R Z1336 u122 122),(R u101 Z2304 101),Z3186⟩,⟨(R (R Z642 u5 5) u15 15),(R u96 Z1537 96),Z2476,Z3422⟩,⟨(R Z959 u17 17),(R u36 Z1825 36),(R Z2699 u100 100),Z3706⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4047,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1182,(R u57 Z2083 57),(R u121 Z2942 121)⟩,⟨(R u65 Z437 65),Z1381,(R Z2354 u42 42),Z3251⟩,⟨Z721,(R u96 Z1583 96),Z2551,Z3491⟩,⟨Z992,(R u37 Z1907 37),Z2794,Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1223 96),(R (R u106 Z2167 106) u122 122),Z3088⟩,⟨Z491,(R u96 Z1438 96),Z2379,(R u96 Z3299 96)⟩,⟨Z895,(R u96 Z1647 96),Z2606,Z3548⟩,⟨Z1041,Z1958,(R Z2830 u53 53),Z3902⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4153,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,(R u121 Z1277 121),Z2220,(R u121 Z3132 121)⟩,⟨(R Z538 u15 15),Z1500,Z2416,Z3321⟩,⟨Z929,Z1765,Z2645,Z3641⟩,⟨(R u21 Z1085 21),(R u101 Z1997 101),Z2862,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1154 u151 151),Z2046,(R u57 Z2925 57)⟩,⟨Z401,(R Z1340 u122 122),(R u101 Z2317 101),(R Z3207 u122 122)⟩,⟨(R (R Z670 u69 69) u79 79),(R u96 Z1541 96),Z2484,Z3430⟩,⟨Z969,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2766,Z3747⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1194,(R u121 (R u106 Z2100 106) 121),(R u121 Z3026 121)⟩,⟨(R u65 Z446 65),Z1391,(R u106 Z2361 106),Z3260⟩,⟨(R u12 Z788 12),Z1592,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3501⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1913 37),(R Z2802 u117 117),Z3821⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4137,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1231,Z2181,(R Z3099 u122 122)⟩,⟨(R u106 Z503 106),(R u21 Z1455 21),Z2387,(R u96 Z3303 96)⟩,⟨Z899,(R u96 Z1654 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3598⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1969 37),Z2839,Z3911⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4165,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1294,(R u106 Z2252 106),(R u121 Z3144 121)⟩,⟨(R (R Z560 u76 76) u79 79),Z1517,(R Z2432 u79 79),Z3326⟩,⟨(R Z934 u81 81),(R u36 Z1774 36),Z2677,Z3649⟩,⟨(R u85 Z1107 85),Z2009,(R (R Z2882 u52 52) u184 184),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3972 u15 15) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1112 85),Z2020,Z2892⟩,⟨Z293,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3168⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R Z1524 u32 32),Z2450,Z3375⟩,⟨Z944,Z1808,Z2686,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4033,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),Z2057,(R u121 Z2935 121)⟩,⟨Z406,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2333,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z690,Z1546,(R u57 Z2490 57),Z3470⟩,⟨Z981,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2776 u53 53),Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1213 96),(R u106 Z2152 106),(R u121 Z3037 121)⟩,⟨(R u12 Z462 12),Z1424,Z2369,Z3292⟩,⟨(R u96 Z817 96),(R u96 Z1635 96),Z2586,Z3521⟩,⟨Z1031,(R u101 Z1935 101),Z2812,Z3854⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4144,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,(R u57 Z1248 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3105⟩,⟨(R u12 Z515 12),(R u85 Z1475 85),(R Z2404 u15 15),(R u96 Z3308 96)⟩,⟨Z920,Z1712,Z2630,Z3610⟩,⟨Z1076,(R Z1983 u167 167),Z2850,(R (R Z3940 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3978 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1131 21),Z2025,Z2906⟩,⟨Z332,Z1326,(R u37 Z2287 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1532,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3413⟩,⟨Z954,(R (R Z1813 u97 97) u100 100),(R Z2696 u100 100),Z3697⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4042,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1170 85),Z2064,(R u121 Z2939 121)⟩,⟨(R u1 Z421 1),Z1369,Z2345,Z3245⟩,⟨Z718,(R (R Z1574 u15 15) u32 32),Z2541,Z3475⟩,⟨(R Z988 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2791,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4126,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1219 96),(R u106 Z2161 106),(R u121 Z3041 121)⟩,⟨(R u12 Z473 12),(R u96 Z1431 96),(R u106 Z2373 106),Z3296⟩,⟨(R (R Z825 u76 76) u79 79),(R u96 Z1642 96),(R Z2592 u122 122),Z3545⟩,⟨Z1038,(R u101 Z1939 101),Z2823,(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4150,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,(R u121 Z1268 121),Z2217,(R u57 Z3117 57)⟩,⟨(R u12 Z522 12),(R u85 Z1490 85),Z2411,Z3317⟩,⟨Z924,(R u106 Z1755 106),Z2642,Z3632⟩,⟨(R u21 Z1080 21),(R u101 Z1988 101),(R Z2856 u117 117),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4018,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),Z2031,Z2911⟩,⟨Z373,(R Z1337 u122 122),(R u101 Z2310 101),Z3204⟩,⟨Z651,(R u96 Z1538 96),Z2479,Z3425⟩,⟨(R Z962 u17 17),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2753,Z3742⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4048,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1188,(R (R Z2086 u33 33) u42 42),(R u121 Z2943 121)⟩,⟨(R u65 Z440 65),Z1388,(R u106 Z2356 106),Z3252⟩,⟨Z722,(R u96 Z1584 96),Z2560,Z3495⟩,⟨Z995,(R u37 Z1908 37),Z2795,Z3817⟩⟩,⟨⟨⟨Z139,Z4132,Z139,Z139⟩,(R u96 Z1225 96),(R (R u106 Z2168 106) u122 122),Z3095⟩,⟨(R u106 Z492 106),(R Z1444 u76 76),Z2382,(R u96 Z3300 96)⟩,⟨Z896,(R u96 Z1650 96),Z2607,Z3550⟩,⟨(R u21 Z1044 21),(R u37 Z1959 37),(R Z2832 u53 53),Z3908⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4162,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R Z1282 u81 81),Z2221,(R u121 Z3137 121)⟩,⟨Z554,Z1506,Z2420,Z3322⟩,⟨(R Z930 u81 81),(R u36 Z1770 36),Z2646,Z3642⟩,⟨(R u85 Z1103 85),(R u101 Z1998 101),Z2875,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),Z2047,(R u57 Z2926 57)⟩,⟨Z402,Z1341,(R u101 Z2322 101),(R Z3209 u122 122)⟩,⟨Z671,(R u96 Z1542 96),Z2485,Z3443⟩,⟨Z970,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2767,Z3749⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4057,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1195,(R u121 Z2102 121),(R u121 Z3027 121)⟩,⟨(R u65 Z449 65),Z1392,(R u106 Z2362 106),Z3261⟩,⟨(R u12 Z790 12),Z1597,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3505⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1914 37),(R Z2803 u117 117),Z3822⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4138,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1235,Z2188,(R Z3100 u122 122)⟩,⟨(R u106 Z504 106),(R u21 Z1456 21),Z2388,Z3304⟩,⟨Z901,(R u96 Z1655 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3601⟩,⟨(R u85 Z1060 85),(R u37 Z1970 37),Z2840,Z3914⟩⟩,⟨⟨⟨Z284,Z4166,Z284,Z284⟩,Z1296,Z2255,(R u121 Z3150 121)⟩,⟨(R u12 Z566 12),Z1518,Z2435,Z3327⟩,⟨Z936,(R u36 Z1775 36),Z2678,Z3651⟩,⟨(R u85 Z1108 85),Z2011,(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z3963 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3973 u15 15) u79 79),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1128,(R u36 Z2022 36),Z2896⟩,⟨(R Z296 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3178⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u96 Z1527 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3376⟩,⟨Z945,Z1809,Z2688,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4034,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R Z2058 u100 100),(R u121 Z2936 121)⟩,⟨(R u1 Z408 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2339,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z695 u142 142),Z1553,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3471⟩,⟨Z982,(R u101 Z1889 101),(R Z2777 u53 53),Z3767⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4064,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,(R u106 Z2154 106),(R u121 Z3038 121)⟩,⟨Z465,(R u96 Z1425 96),Z2370,Z3293⟩,⟨Z818,(R u96 Z1638 96),(R Z2588 u122 122),Z3522⟩,⟨Z1035,(R u101 Z1936 101),Z2813,Z3866⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4145,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u57 Z1251 57),Z2201,(R u57 Z3106 57)⟩,⟨(R u12 Z516 12),(R u85 Z1481 85),(R Z2406 u15 15),(R u96 Z3309 96)⟩,⟨Z921,(R u36 Z1724 36),Z2636,Z3611⟩,⟨(R u21 Z1077 21),(R u101 Z1985 101),Z2851,Z3943⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3979 u15 15) u79 79),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1133 21),(R u36 Z2028 36),Z2907⟩,⟨Z336,Z1328,(R u37 Z2290 37),(R (R Z3183 u58 58) u190 190)⟩,⟨Z628,Z1533,Z2465,Z3415⟩,⟨Z956,(R (R Z1814 u97 97) u100 100),(R Z2697 u100 100),Z3701⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4043,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1171 85),(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨(R Z429 u137 137),Z1372,Z2349,Z3246⟩,⟨Z719,(R (R Z1577 u15 15) u32 32),Z2547,Z3488⟩,⟨Z989,Z1905,Z2792,Z3811⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4129,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1221,(R (R u106 Z2164 106) u122 122),Z3050⟩,⟨Z476,(R u96 Z1433 96),(R u106 Z2374 106),(R u96 Z3297 96)⟩,⟨Z883,(R u96 Z1644 96),(R Z2593 u122 122),Z3546⟩,⟨Z1039,(R u101 Z1940 101),Z2824,Z3900⟩⟩,⟨⟨⟨Z173,Z4151,Z173,Z173⟩,(R u121 Z1271 121),Z2218,(R u57 Z3118 57)⟩,⟨Z528,(R u85 Z1493 85),Z2413,Z3318⟩,⟨Z925,(R u106 Z1758 106),Z2643,Z3635⟩,⟨(R u21 Z1081 21),(R u101 Z1995 101),(R Z2858 u117 117),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4024,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1143 21),Z2035,(R u57 Z2923 57)⟩,⟨(R Z375 u136 136),(R Z1338 u122 122),(R u101 Z2311 101),(R Z3205 u122 122)⟩,⟨(R (R Z665 u69 69) u79 79),(R u96 Z1539 96),Z2482,Z3427⟩,⟨Z967,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2764,Z3743⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1189,(R u121 (R u106 Z2093 106) 121),(R u121 Z2944 121)⟩,⟨(R u65 Z441 65),Z1389,Z2358,Z3258⟩,⟨Z723,(R u96 Z1586 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3496⟩,⟨Z1001,(R u37 Z1910 37),Z2796,Z3818⟩⟩,⟨⟨⟨Z141,Z4133,Z141,Z141⟩,(R u96 Z1226 96),(R (R u106 Z2169 106) u122 122),Z3096⟩,⟨(R u106 Z495 106),(R u21 Z1449 21),Z2383,Z3301⟩,⟨Z897,(R u96 Z1651 96),Z2610,Z3551⟩,⟨(R u21 Z1046 21),(R u37 Z1960 37),Z2837,Z3909⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4163,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1288,Z2222,(R u121 Z3138 121)⟩,⟨Z558,Z1507,Z2425,Z3323⟩,⟨(R Z932 u81 81),(R u36 Z1771 36),Z2674,Z3644⟩,⟨(R u85 Z1104 85),(R u101 Z1999 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z3958⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4030,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1157 85),Z2051,(R u57 Z2927 57)⟩,⟨Z403,Z1353,Z2325,(R Z3210 u122 122)⟩,⟨Z683,Z1543,Z2486,Z3445⟩,⟨Z971,(R u37 Z1873 37),Z2768,Z3752⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1201,(R u121 Z2106 121),(R u121 Z3028 121)⟩,⟨Z455,Z1393,(R u106 Z2366 106),Z3262⟩,⟨Z792,(R Z1605 u79 79),Z2579,Z3506⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1932 101),(R Z2804 u117 117),Z3823⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4139,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u57 Z1239 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3101 u122 122)⟩,⟨(R u106 Z505 106),(R u21 Z1458 21),Z2390,(R u96 Z3305 96)⟩,⟨Z903,(R u96 Z1656 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3602⟩,⟨(R u85 Z1062 85),(R u37 Z1971 37),Z2841,Z3915⟩⟩,⟨⟨⟨Z287,Z4167,Z287,Z287⟩,Z1305,(R u106 Z2261 106),(R Z3155 u117 117)⟩,⟨(R u12 Z567 12),Z1519,Z2437,Z3328⟩,⟨Z941,Z1782,Z2680,Z3661⟩,⟨(R u85 Z1109 85),(R u36 Z2016 36),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R Z3964 u15 15) u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
